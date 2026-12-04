module

public import PaperLib.NumberTheory.LocalField.IwahoriSymmetricOrbit
public import PaperLib.NumberTheory.LocalField.WeilConstant

import PaperLib.NumberTheory.LocalField.WeilHilbertCocycle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup

/-!
# Iwahori Character Sums and Local Quadratic Gauss Integrals

Over a nonarchimedean local field $F$ with valuation ring $\mathcal{O}_F$, maximal ideal
$\mathfrak{m}_F$, residue field $\kappa_F$ of cardinality $q = |\kappa_F|$, uniformizer
$\varpi \in F^\times$, order-zero additive character $\psi : F \to \mathbb{C}^\times$, and
normalized matrix additive Haar measure $\mu_{M_n}$, this module evaluates the Iwahori Gauss
character sum
$$\mathscr{G}_{\Gamma_0}(Y, T)
  = \int_{\Gamma_0} \psi\bigl(-\mathrm{tr}(Y \cdot \gamma^{\mathrm{T}} T \gamma)\bigr)\,
    d\mu_{M_n}(\gamma)$$
at an involutive symmetric representative $Y = S(\sigma, h, \varepsilon)$ and a diagonal symmetric
matrix $T = \mathrm{diag}(v_0 \varpi^{\beta_0}, \dots, v_{n-1} \varpi^{\beta_{n-1}})$
($v_k \in \mathcal{O}_F^\times$, $\beta_k \in \mathbb{Z}$) when $2 \in \mathcal{O}_F^\times$,
following Y. Hironaka and F. Sato, *Local densities of representations of quadratic forms over
$p$-adic integers (the non-dyadic case)*, J. Number Theory **83** (2000), 106–136 (Proposition 3.3).

All results are proved under standard Lean axioms.

## Main declarations

* `IsNonarchimedeanLocalField.iwahoriGaussIntegral`: the Iwahori character sum
  $\mathscr{G}_{\Gamma_0}(Y, T)$.
* `IsNonarchimedeanLocalField.iwahoriGaussIntegral_eq_setIntegral_congr`: trace-cycle congruence
  rewriting $\int_{\Gamma_0} \psi(-\mathrm{tr}(T \cdot \gamma Y \gamma^{\mathrm{T}}))\,d\gamma$
  as $\mathscr{G}_{\Gamma_0}(Y, T)$.
* `IsNonarchimedeanLocalField.iwahoriGaussTwoCycleExp`: the two-cycle valuation exponent
  $d(\sigma, h, \beta)$.
* `IsNonarchimedeanLocalField.iwahoriGaussIntegral_eq_zero_of_lt`: vanishing of
  $\mathscr{G}_{\Gamma_0}(S(\sigma, h, \varepsilon), T)$ whenever the integrality threshold fails.
* `IsNonarchimedeanLocalField.iwahoriGaussIntegral_iwahoriRepMat`: explicit closed-form evaluation
  of $\mathscr{G}_{\Gamma_0}(S(\sigma, h, \varepsilon), T)$ in terms of one-dimensional quadratic
  Gauss integrals $I_\psi$, $I_\psi^*$ and $d(\sigma, h, \beta)$.
-/

public section

open Filter IsLocalRing MeasureTheory Measure Multiplicative Set Topology ValuativeRel
open scoped ENNReal Matrix NNReal Pointwise

namespace IsNonarchimedeanLocalField

section Definitions

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

/-- The Iwahori Gauss character sum
$\mathscr{G}_{\Gamma_0}(Y, T) = \int_{\Gamma_0}
\psi(-\mathrm{tr}(Y \cdot \gamma^{\mathrm{T}} T \gamma))\,d\mu_{M_n}(\gamma)$. -/
noncomputable def iwahoriGaussIntegral (ψ : AddChar F ℂ) {n : ℕ}
    (Y T : Matrix (Fin n) (Fin n) F) : ℂ :=
  ∫ γ in iwahoriSet F n, ψ (-(Y * (γᵀ * T * γ)).trace) ∂(matrixAddHaar F n)

theorem iwahoriGaussIntegral_def (ψ : AddChar F ℂ) {n : ℕ}
    (Y T : Matrix (Fin n) (Fin n) F) :
    iwahoriGaussIntegral ψ Y T =
      ∫ γ in iwahoriSet F n, ψ (-(Y * (γᵀ * T * γ)).trace) ∂(matrixAddHaar F n) := by rfl

/-- Cyclic trace invariance rewriting the orbit pullback integral
$\int_{\Gamma_0} \psi(-\mathrm{tr}(T \cdot \gamma Y \gamma^{\mathrm{T}}))\,d\gamma$ as
`iwahoriGaussIntegral ψ Y T`. -/
theorem iwahoriGaussIntegral_eq_setIntegral_congr (ψ : AddChar F ℂ) {n : ℕ}
    (Y T : Matrix (Fin n) (Fin n) F) :
    ∫ γ in iwahoriSet F n, ψ (-(T * (γ * Y * γᵀ)).trace) ∂(matrixAddHaar F n) =
      iwahoriGaussIntegral ψ Y T := by
  rw [iwahoriGaussIntegral_def]
  refine setIntegral_congr_fun (isOpen_iwahoriSet F n).measurableSet fun γ _ ↦ ?_
  congr 2
  calc
    (T * (γ * Y * γᵀ)).trace = ((T * γ) * (Y * γᵀ)).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((Y * γᵀ) * (T * γ)).trace := Matrix.trace_mul_comm _ _
    _ = (Y * (γᵀ * T * γ)).trace := by
      simp only [Matrix.mul_assoc]

end Definitions

/-- The two-cycle valuation exponent $d(\sigma, h, \beta)$ appearing in the Hironaka–Sato
evaluation of the Iwahori Gauss character sum. -/
def iwahoriGaussTwoCycleExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (h β : Fin n → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i),
    ((∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), min (h i + β k) 0) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i), min (h i + β k + 1) 0) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k), min (h i + β k + 2) 0))

theorem iwahoriGaussTwoCycleExp_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (h β : Fin n → ℤ) :
    iwahoriGaussTwoCycleExp σ h β =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i),
        ((∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), min (h i + β k) 0) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i), min (h i + β k + 1) 0) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k), min (h i + β k + 2) 0)) := by
  rfl

section ProductFactorization

private lemma setIntegral_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (S : ∀ i, Set (α i)) (f : ∀ i, α i → ℂ) :
    ∫ x in univ.pi S, (∏ i : ι, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : ι, ∫ y in S i, f i y ∂(μ i) := by
  rw [Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

private def involutionSumEquiv {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    ↥(Finset.univ.filter fun i : Fin n ↦ σ i = i) ⊕
      (↥(Finset.univ.filter fun i : Fin n ↦ i < σ i) ⊕
        ↥(Finset.univ.filter fun i : Fin n ↦ i < σ i)) ≃ Fin n where
  toFun
    | .inl ⟨i, _⟩ => i
    | .inr (.inl ⟨i, _⟩) => i
    | .inr (.inr ⟨i, _⟩) => σ i
  invFun j :=
    if h1 : σ j = j then .inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩
    else if h2 : j < σ j then .inr (.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩⟩)
    else .inr (.inr ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hss : σ (σ j) = j := Equiv.Perm.ext_iff.mp hσ j
      rw [hss]
      exact lt_of_le_of_ne (not_lt.mp h2) h1⟩⟩)
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · have h1 : σ i = i := (Finset.mem_filter.mp hi).2
      simp [h1]
    · have h2 : i < σ i := (Finset.mem_filter.mp hi).2
      simp [h2.ne', h2]
    · have h2 : i < σ i := (Finset.mem_filter.mp hi).2
      have hss : σ (σ i) = i := Equiv.Perm.ext_iff.mp hσ i
      have hne : σ (σ i) ≠ σ i := by rw [hss]; exact h2.ne
      have hnlt : ¬ σ i < σ (σ i) := by rw [hss]; exact not_lt.mpr h2.le
      dsimp only
      split_ifs with h1
      · exact (hne h1).elim
      · simp only [hss]
  right_inv j := by
    by_cases h1 : σ j = j
    · simp [h1]
    · by_cases h2 : j < σ j
      · simp [h1, h2]
      · have hss : σ (σ j) = j := Equiv.Perm.ext_iff.mp hσ j
        simp [h1, h2, hss]

private lemma setIntegral_pi_involution {F : Type*} [MeasurableSpace F]
    (μ : Measure F) [SigmaFinite μ] {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1)
    (D : Fin n → Set F) (f₁ : Fin n → F → ℂ) (f₂ : Fin n → F × F → ℂ) :
    ∫ x in univ.pi D,
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), f₁ i (x i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i), f₂ i (x i, x (σ i)))
        ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), ∫ u in D i, f₁ i u ∂μ) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i),
          ∫ p in D i ×ˢ D (σ i), f₂ i p ∂(μ.prod μ)) := by
  let F₁ := Finset.univ.filter fun i : Fin n ↦ σ i = i
  let F₂ := Finset.univ.filter fun i : Fin n ↦ i < σ i
  let e := involutionSumEquiv hσ
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ F) e
  have hmp₁ := measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) e
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥F₁ ⊕ (↥F₂ ⊕ ↥F₂) ↦ F)
  have hmp₂ := measurePreserving_sumPiEquivProdPi (fun _ : ↥F₁ ⊕ (↥F₂ ⊕ ↥F₂) ↦ μ)
  let e₃ := MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥F₂ ⊕ ↥F₂ ↦ F)
  have hmp₃ := measurePreserving_sumPiEquivProdPi (fun _ : ↥F₂ ⊕ ↥F₂ ↦ μ)
  let e₄ := MeasurableEquiv.arrowProdEquivProdArrow F F ↥F₂
  have hmp₄ := measurePreserving_arrowProdEquivProdArrow F F (↥F₂) (fun _ ↦ μ) (fun _ ↦ μ)
  let ePairs : (↥F₂ → F × F) ≃ᵐ (↥F₂ ⊕ ↥F₂ → F) := e₄.trans e₃.symm
  have hmpPairs : MeasurePreserving ePairs
      (Measure.pi fun _ : ↥F₂ ↦ μ.prod μ) (Measure.pi fun _ : ↥F₂ ⊕ ↥F₂ ↦ μ) :=
    hmp₃.symm.comp hmp₄
  let eProd : (↥F₁ → F) × (↥F₂ → F × F) ≃ᵐ (↥F₁ ⊕ (↥F₂ ⊕ ↥F₂) → F) :=
    ((MeasurableEquiv.refl (↥F₁ → F)).prodCongr ePairs).trans e₂.symm
  have hmpProd : MeasurePreserving eProd
      ((Measure.pi fun _ : ↥F₁ ↦ μ).prod (Measure.pi fun _ : ↥F₂ ↦ μ.prod μ))
      (Measure.pi fun _ : ↥F₁ ⊕ (↥F₂ ⊕ ↥F₂) ↦ μ) :=
    hmp₂.symm.comp ((MeasurePreserving.id _).prod hmpPairs)
  let eAll : (↥F₁ → F) × (↥F₂ → F × F) ≃ᵐ (Fin n → F) := eProd.trans e₁
  have hmpAll : MeasurePreserving eAll
      ((Measure.pi fun _ : ↥F₁ ↦ μ).prod (Measure.pi fun _ : ↥F₂ ↦ μ.prod μ))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    hmp₁.comp hmpProd
  have heAll_inl (y₁ : ↥F₁ → F) (y₂ : ↥F₂ → F × F) (i : ↥F₁) :
      eAll (y₁, y₂) i.1 = y₁ i := by
    change e₁ (eProd (y₁, y₂)) (e (.inl i)) = y₁ i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have heAll_inr_inl (y₁ : ↥F₁ → F) (y₂ : ↥F₂ → F × F) (i : ↥F₂) :
      eAll (y₁, y₂) i.1 = (y₂ i).1 := by
    change e₁ (eProd (y₁, y₂)) (e (.inr (.inl i))) = (y₂ i).1
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have heAll_inr_inr (y₁ : ↥F₁ → F) (y₂ : ↥F₂ → F × F) (i : ↥F₂) :
      eAll (y₁, y₂) (σ i.1) = (y₂ i).2 := by
    change e₁ (eProd (y₁, y₂)) (e (.inr (.inr i))) = (y₂ i).2
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hpre : eAll ⁻¹' (univ.pi D) =
      (univ.pi fun i : ↥F₁ ↦ D i.1) ×ˢ (univ.pi fun i : ↥F₂ ↦ D i.1 ×ˢ D (σ i.1)) := by
    ext ⟨y₁, y₂⟩
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
      · simpa only [heAll_inl] using h i.1
      · simpa only [heAll_inr_inl] using h i.1
      · simpa only [heAll_inr_inr] using h (σ i.1)
    · rintro ⟨h₁, h₂⟩ j
      rw [← e.apply_symm_apply j]
      rcases e.symm j with i | i | i
      · change eAll (y₁, y₂) i.1 ∈ D i.1; rw [heAll_inl]; exact h₁ i
      · change eAll (y₁, y₂) i.1 ∈ D i.1; rw [heAll_inr_inl]; exact (h₂ i).1
      · change eAll (y₁, y₂) (σ i.1) ∈ D (σ i.1); rw [heAll_inr_inr]; exact (h₂ i).2
  have heq := hmpAll.setIntegral_preimage_emb eAll.measurableEmbedding
    (fun x : Fin n → F ↦ (∏ i ∈ F₁, f₁ i (x i)) * (∏ i ∈ F₂, f₂ i (x i, x (σ i))))
    (univ.pi D)
  rw [hpre] at heq
  have hcongr : (fun z : (↥F₁ → F) × (↥F₂ → F × F) ↦
      (∏ i ∈ F₁, f₁ i (eAll z i)) * (∏ i ∈ F₂, f₂ i (eAll z i, eAll z (σ i)))) =
      fun z ↦ (∏ i : ↥F₁, f₁ i.1 (z.1 i)) * (∏ i : ↥F₂, f₂ i.1 (z.2 i)) := by
    ext ⟨y₁, y₂⟩
    congr 1
    · rw [← Finset.prod_coe_sort F₁]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [heAll_inl]
    · rw [← Finset.prod_coe_sort F₂]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [heAll_inr_inl, heAll_inr_inr]
  rw [hcongr, setIntegral_prod_mul (fun y₁ : ↥F₁ → F ↦ ∏ i : ↥F₁, f₁ i.1 (y₁ i))
    (fun y₂ : ↥F₂ → F × F ↦ ∏ i : ↥F₂, f₂ i.1 (y₂ i)),
    setIntegral_pi_prod, setIntegral_pi_prod] at heq
  rw [← heq, Finset.prod_coe_sort F₁ (fun i ↦ ∫ u in D i, f₁ i u ∂μ),
    Finset.prod_coe_sort F₂ (fun i ↦ ∫ p in D i ×ˢ D (σ i), f₂ i p ∂(μ.prod μ))]

end ProductFactorization

section ElementaryIntegrals

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma addChar_map_sum {ι : Type*} (ψ : AddChar F ℂ) (s : Finset ι) (f : ι → F) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, AddChar.map_add_eq_mul, ih]

private lemma valuationBall_antitone {m n : ℤ} (hmn : m ≤ n) :
    TauCeti.valuationBall F n ⊆ TauCeti.valuationBall F m :=
  fun _ hx ↦ (TauCeti.mem_valuationBall_iff.mp hx).imp id
    (WithZero.exp_le_exp.mpr hmn).trans

private lemma valuationBall_inter (a b : ℤ) :
    TauCeti.valuationBall F a ∩ TauCeti.valuationBall F b = TauCeti.valuationBall F (max a b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    exact inter_eq_right.mpr (valuationBall_antitone hab)
  · rw [max_eq_left hba]
    exact inter_eq_left.mpr (valuationBall_antitone hba)

private lemma isOpen_valuationBall (k : ℤ) : IsOpen (TauCeti.valuationBall F k) := by
  have heq : TauCeti.valuationBall F k =
      (fun x : F ↦ fun _ : Fin 1 ↦ x) ⁻¹' (TauCeti.localLatticeBox F 1 k : Set (Fin 1 → F)) := by
    ext x; simp [TauCeti.mem_localLatticeBox_iff]
  rw [heq]
  exact (TauCeti.isOpen_localLatticeBox 1 k).preimage (continuous_pi fun _ ↦ continuous_id)

private lemma isCompact_valuationBall (k : ℤ) : IsCompact (TauCeti.valuationBall F k) := by
  have heq : TauCeti.valuationBall F k =
      (fun f : Fin 1 → F ↦ f 0) '' (TauCeti.localLatticeBox F 1 k : Set (Fin 1 → F)) := by
    ext x; simp only [mem_image, SetLike.mem_coe, TauCeti.mem_localLatticeBox_iff]
    exact ⟨fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩, fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf 0⟩
  rw [heq]
  exact (TauCeti.isCompact_localLatticeBox 1 k).image (continuous_apply 0)

private lemma isOpen_valuationSphere (k : ℤ) : IsOpen (TauCeti.valuationSphere F k) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall k).sdiff (isCompact_valuationBall (k + 1)).isClosed

private lemma isCompact_valuationSphere (k : ℤ) : IsCompact (TauCeti.valuationSphere F k) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (isCompact_valuationBall k).diff (isOpen_valuationBall (k + 1))

private lemma unit_mem_valuationBall_toAdd (w : Fˣ) :
    (w : F) ∈ TauCeti.valuationBall F (TauCeti.normalizedValuation F w).toAdd :=
  TauCeti.mem_valuationBall_iff.mpr <| Or.inr <| by
    rw [TauCeti.normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma not_mem_valuationBall_of_toAdd_lt {x : Fˣ} {m : ℤ}
    (hlt : (TauCeti.normalizedValuation F x).toAdd < m) : (x : F) ∉ TauCeti.valuationBall F m := by
  rw [TauCeti.mem_valuationBall_iff]; push Not
  exact ⟨x.ne_zero, by
    rw [TauCeti.normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd,
      ← ofAdd_toAdd (TauCeti.normalizedValuation F x)]
    exact WithZero.exp_lt_exp.mpr hlt⟩

private lemma mul_unit_mem_valuationBall_iff (w : Fˣ) (m : ℤ) (x : F) :
    (w : F) * x ∈ TauCeti.valuationBall F (m + (TauCeti.normalizedValuation F w).toAdd) ↔
      x ∈ TauCeti.valuationBall F m := by
  refine ⟨fun hwx ↦ ?_, fun hx ↦
    add_comm _ m ▸ TauCeti.mul_mem_valuationBall (unit_mem_valuationBall_toAdd w) hx⟩
  have hinv := unit_mem_valuationBall_toAdd w⁻¹; rw [map_inv, toAdd_inv] at hinv
  have hmul := TauCeti.mul_mem_valuationBall hinv hwx
  rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
    neg_add_cancel_comm_assoc] at hmul

private lemma unit_mul_zpow_valuation {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) (m : ℤ) :
    (TauCeti.normalizedValuation F
      (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u * ϖ ^ m)).toAdd = m := by
  rw [map_mul, toAdd_mul, TauCeti.normalizedValuation_integerUnits, toAdd_one, zero_add,
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]

private lemma unit_mul_zpow_mul_mem_valuationBall_iff {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) (m k : ℤ) (x : F) :
    (((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * x ∈ TauCeti.valuationBall F k ↔
      x ∈ TauCeti.valuationBall F (k - m) := by
  let w : Fˣ := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u * ϖ ^ m
  have hw : (w : F) = ((u : 𝒪[F]) : F) * (ϖ : F) ^ m := by
    simp only [w, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Subring.coe_subtype,
      Units.val_zpow_eq_zpow_val]
  have hvw : (TauCeti.normalizedValuation F w).toAdd = m := unit_mul_zpow_valuation hϖ u m
  rw [← hw]
  have hiff := mul_unit_mem_valuationBall_iff w (k - m) x
  rwa [hvw, sub_add_cancel] at hiff

private lemma mem_valuationBall_of_unit_mul_zpow_mul_sphere {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) (m k : ℤ)
    {x : F} (hx : x ∈ TauCeti.valuationSphere F 0) :
    (((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * x ∈ TauCeti.valuationBall F k ↔ k ≤ m := by
  let w : Fˣ := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u * ϖ ^ m
  have hw : (w : F) = ((u : 𝒪[F]) : F) * (ϖ : F) ^ m := by
    simp only [w, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Subring.coe_subtype,
      Units.val_zpow_eq_zpow_val]
  let x₀ : Fˣ := Units.mk0 x fun h0 ↦ TauCeti.zero_notMem_valuationSphere 0 (h0 ▸ hx)
  have hvx : (TauCeti.normalizedValuation F x₀).toAdd = 0 := by
    have hs := (TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx)
    rw [show x = (x₀ : F) from rfl, TauCeti.normalizedAbsoluteValue_coe, neg_zero, zpow_zero] at hs
    have hq1 : (Nat.card 𝓀[F] : ℚ≥0) ≠ 1 := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F]).ne'
    have hq0 : (0 : ℚ≥0) < Nat.card 𝓀[F] := by
      exact_mod_cast Nat.card_pos
    have hpow := hs.trans (zpow_zero (Nat.card 𝓀[F] : ℚ≥0)).symm
    have heq := zpow_right_injective₀ hq0 hq1 hpow
    omega
  have hv_prod : (TauCeti.normalizedValuation F (w * x₀)).toAdd = m := by
    rw [map_mul, toAdd_mul, unit_mul_zpow_valuation hϖ u m, hvx, add_zero]
  rw [← hw, show (w : F) * x = ((w * x₀ : Fˣ) : F) from rfl]
  constructor
  · intro hmem
    by_contra hlt; push Not at hlt
    exact not_mem_valuationBall_of_toAdd_lt (by omega) hmem
  · intro hkm
    exact valuationBall_antitone (by rw [hv_prod]; exact hkm)
      (unit_mem_valuationBall_toAdd (w * x₀))

private lemma toReal_natCast_zpow (q : ℕ) (m : ℤ) : ((q : ℝ≥0∞) ^ m).toReal = (q : ℝ) ^ m := by
  cases m <;> simp [zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow]

private lemma add_mem_valuationBall_iff {n : ℤ} {u : F} (hu : u ∈ TauCeti.valuationBall F n)
    (z : F) :
    z + u ∈ TauCeti.valuationBall F n ↔ z ∈ TauCeti.valuationBall F n :=
  ⟨fun hzu ↦ by simpa [add_neg_cancel_right] using
      TauCeti.add_mem_valuationBall hzu (TauCeti.neg_mem_valuationBall hu),
    fun hz ↦ TauCeti.add_mem_valuationBall hz hu⟩

private lemma prod_zpow_eq_zpow_sum {G : Type*} [CommGroupWithZero G] {ι : Type*} (s : Finset ι)
    {a : G} (ha : a ≠ 0) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ (f i)) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

private lemma exists_unit_mul_mem_valuationBall_ne_one_orderZero {ψ : AddChar F ℂ}
    (hψ0 : IsOrderZeroAddChar ψ) {r : ℤ} {w : F}
    (hw : w ∉ TauCeti.valuationBall F (-r)) :
    ∃ u ∈ TauCeti.valuationBall F r, ψ (w * u) ≠ 1 := by
  rcases isOrderZeroAddChar_iff.mp hψ0 with ⟨_, _, x₀, hx₀_mem, hx₀_ne⟩
  let wu : Fˣ := Units.mk0 w (fun h0 ↦ hw (h0 ▸ TauCeti.zero_mem_valuationBall _))
  have hvw_lt : (TauCeti.normalizedValuation F wu).toAdd < -r := by
    by_contra hge
    exact hw (valuationBall_antitone (not_lt.mp hge) (unit_mem_valuationBall_toAdd wu))
  have hinv := unit_mem_valuationBall_toAdd wu⁻¹; rw [map_inv, toAdd_inv] at hinv
  refine ⟨((wu⁻¹ : Fˣ) : F) * x₀,
    valuationBall_antitone (by omega) (TauCeti.mul_mem_valuationBall hinv hx₀_mem), ?_⟩
  change ψ ((wu : F) * (((wu⁻¹ : Fˣ) : F) * x₀)) ≠ 1
  simpa [← mul_assoc, ← Units.val_mul] using hx₀_ne

section MeasureIntegrals

variable [MeasurableSpace F] [BorelSpace F]

private lemma localAddHaar_real_valuationBall_cast (r : ℤ) :
    (((TauCeti.localAddHaar F).real (TauCeti.valuationBall F r) : ℝ) : ℂ) =
      (Nat.card 𝓀[F] : ℂ) ^ (-r : ℤ) := by
  rw [Measure.real, TauCeti.localAddHaar_valuationBall, toReal_natCast_zpow]
  push_cast; rfl

private lemma localAddHaar_real_valuationSphere_zero_cast :
    (((TauCeti.localAddHaar F).real (TauCeti.valuationSphere F 0) : ℝ) : ℂ) =
      1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
  have hq1 : (1 : ℝ≥0∞) < Nat.card 𝓀[F] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F])
  rw [Measure.real, TauCeti.localAddHaar_valuationSphere, neg_zero, zpow_zero, mul_one,
    ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hq1.le) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; rfl

private lemma setIntegral_add_right_eq {S T : Set F} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (μ : Measure F) [μ.IsAddLeftInvariant] (u : F)
    (hST : ∀ z, z + u ∈ S ↔ z ∈ T) (f : F → ℂ) :
    ∫ x in S, f x ∂μ = ∫ z in T, f (z + u) ∂μ := by
  rw [← integral_indicator hS, ← integral_indicator hT,
    ← integral_add_right_eq_self (S.indicator f) u]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ T <;> simp [hz, (hST z).mpr, mt (hST z).mp])

private lemma setIntegral_valuationBall_addChar_orderZero {ψ : AddChar F ℂ}
    (hψ0 : IsOrderZeroAddChar ψ) (r : ℤ) (c : F) :
    ∫ y in TauCeti.valuationBall F r, ψ (c * y) ∂(TauCeti.localAddHaar F) =
      (TauCeti.valuationBall F (-r)).indicator (fun _ ↦ (Nat.card 𝓀[F] : ℂ) ^ (-r : ℤ)) c := by
  have htriv := (isOrderZeroAddChar_iff.mp hψ0).2.1
  by_cases hc : c ∈ TauCeti.valuationBall F (-r)
  · rw [Set.indicator_of_mem hc]
    have hfun : ∀ y ∈ TauCeti.valuationBall F r, ψ (c * y) = 1 := fun y hy ↦ by
      apply htriv
      rw [← TauCeti.valuationBall_zero]
      have hmul := TauCeti.mul_mem_valuationBall hc hy
      rwa [neg_add_cancel] at hmul
    rw [setIntegral_congr_fun (isOpen_valuationBall r).measurableSet hfun, setIntegral_const,
      Complex.real_smul, mul_one, localAddHaar_real_valuationBall_cast]
  · rw [Set.indicator_of_notMem hc]
    obtain ⟨u, hu_mem, hcu_ne⟩ := exists_unit_mul_mem_valuationBall_ne_one_orderZero hψ0 hc
    set I : ℂ := ∫ y in TauCeti.valuationBall F r, ψ (c * y) ∂(TauCeti.localAddHaar F)
    have hmeas := (isOpen_valuationBall (F := F) r).measurableSet
    have hshift : ψ (c * u) * I = I := by
      dsimp only [I]; rw [← integral_const_mul]
      simp_rw [show ∀ y : F, ψ (c * u) * ψ (c * y) = ψ (c * (y + u)) from fun y ↦ by
        rw [mul_add, add_comm (c * y), AddChar.map_add_eq_mul]]
      exact (setIntegral_add_right_eq hmeas hmeas (TauCeti.localAddHaar F) u
        (add_mem_valuationBall_iff hu_mem) (fun z ↦ ψ (c * z))).symm
    exact (mul_eq_zero.mp (show (ψ (c * u) - 1) * I = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr hcu_ne)

private lemma setIntegral_smul_units_localAddHaar (t : Fˣ) {s : Set F}
    (hs : MeasurableSet s) (f : F → ℂ) :
    ∫ x in (t : F) • s, f x ∂(TauCeti.localAddHaar F) =
      ((TauCeti.normalizedAbsoluteValue F (t : F) : ℝ) : ℂ) *
        ∫ y in s, f ((t : F) * y) ∂(TauCeti.localAddHaar F) := by
  let e : F ≃ₜ F := Homeomorph.mulLeft₀ ((t⁻¹ : Fˣ) : F) (t⁻¹).ne_zero
  have hpre (u : Set F) : e ⁻¹' u = (t : F) • u := by
    ext x; simp only [mem_preimage, mem_smul_set, smul_eq_mul]
    refine ⟨fun hx ↦ ⟨e x, hx, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · change (t : F) * (((t⁻¹ : Fˣ) : F) * x) = x; simp
    · rw [← hxy]; change (((t⁻¹ : Fˣ) : F) * ((t : F) * y)) ∈ u
      rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hmap : (TauCeti.localAddHaar F).map e.toMeasurableEquiv =
      (TauCeti.normalizedAbsoluteValue F (t : F) : ℝ≥0∞) • (TauCeti.localAddHaar F) := by
    ext u hu
    rw [Measure.map_apply e.toMeasurableEquiv.measurable hu,
      show ⇑e.toMeasurableEquiv = ⇑e from rfl, hpre, TauCeti.addHaar_smul_units,
      smul_apply, smul_eq_mul]
  rw [← integral_indicator (hpre s ▸ hs.preimage e.continuous.measurable), ← integral_indicator hs]
  have hind (x : F) : ((t : F) • s).indicator f x =
      s.indicator (fun y ↦ f ((t : F) * y)) (e.toMeasurableEquiv x) := by
    have hmem : x ∈ (t : F) • s ↔ e.toMeasurableEquiv x ∈ s := by rw [← hpre]; rfl
    by_cases hx : x ∈ (t : F) • s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
      change f x = f ((t : F) * (((t⁻¹ : Fˣ) : F) * x)); simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  simp_rw [hind]
  rw [← integral_map_equiv e.toMeasurableEquiv, hmap, integral_smul_measure, Complex.real_smul]
  congr 1

private lemma setIntegral_valuationBall_one_quad (ψ : AddChar F ℂ)
    (a : F) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) :
    ∫ x in TauCeti.valuationBall F 1, ψ (a * x ^ 2) ∂(TauCeti.localAddHaar F) =
      (Nat.card 𝓀[F] : ℂ)⁻¹ * localQuadGaussIntegral ψ (a * (ϖ : F) ^ 2) := by
  have hball1 : TauCeti.valuationBall F 1 = (ϖ : F) • (𝒪[F] : Set F) := by
    simpa using TauCeti.valuationBall_eq_smul_integer hϖ 1
  have hmeas_int : MeasurableSet (𝒪[F] : Set F) :=
    TauCeti.valuationBall_zero (K := F) ▸ (isOpen_valuationBall (F := F) 0).measurableSet
  rw [hball1, setIntegral_smul_units_localAddHaar ϖ hmeas_int (fun x ↦ ψ (a * x ^ 2)),
    show ((TauCeti.normalizedAbsoluteValue F (ϖ : F) : ℝ) : ℂ) = (Nat.card 𝓀[F] : ℂ)⁻¹ by
      rw [TauCeti.normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd, zpow_neg_one]; push_cast; rfl,
    setIntegral_congr_fun hmeas_int fun y _ ↦ (by ring_nf :
      ψ (a * ((ϖ : F) * y) ^ 2) = ψ (a * (ϖ : F) ^ 2 * y ^ 2)),
    ← localQuadGaussIntegral_def]

private lemma setIntegral_bilinear_ball_ball {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ)
    (m r₁ r₂ : ℤ) :
    ∫ p in TauCeti.valuationBall F r₁ ×ˢ TauCeti.valuationBall F r₂,
        ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * p.1 * p.2)
        ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
      (Nat.card 𝓀[F] : ℂ) ^ (-r₁ - r₂ + min (m + r₁ + r₂) 0) := by
  have hψc : Continuous ψ := (isOrderZeroAddChar_iff.mp hψ0).1.1
  have hint : IntegrableOn
      (fun p : F × F ↦ ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * p.1 * p.2))
      (TauCeti.valuationBall F r₁ ×ˢ TauCeti.valuationBall F r₂)
      ((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) :=
    (hψc.comp ((continuous_const.mul continuous_fst).mul
      continuous_snd)).continuousOn.integrableOn_compact
      ((isCompact_valuationBall r₁).prod (isCompact_valuationBall r₂))
  rw [setIntegral_prod _ hint]
  have hinner : ∀ x ∈ TauCeti.valuationBall F r₁,
      (∫ y in TauCeti.valuationBall F r₂,
        ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * x * y) ∂(TauCeti.localAddHaar F)) =
      (TauCeti.valuationBall F (-r₂ - m)).indicator
        (fun _ ↦ (Nat.card 𝓀[F] : ℂ) ^ (-r₂ : ℤ)) x := by
    intro x _
    rw [setIntegral_valuationBall_addChar_orderZero hψ0 r₂]
    by_cases hx : x ∈ TauCeti.valuationBall F (-r₂ - m)
    · rw [Set.indicator_of_mem ((unit_mul_zpow_mul_mem_valuationBall_iff hϖ u m (-r₂) x).mpr hx),
        Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem
          (fun h ↦ hx ((unit_mul_zpow_mul_mem_valuationBall_iff hϖ u m (-r₂) x).mp h)),
        Set.indicator_of_notMem hx]
  rw [setIntegral_congr_fun (isOpen_valuationBall r₁).measurableSet hinner,
    setIntegral_indicator (isOpen_valuationBall (-r₂ - m)).measurableSet,
    valuationBall_inter r₁ (-r₂ - m), setIntegral_const, Complex.real_smul,
    localAddHaar_real_valuationBall_cast]
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← zpow_add₀ hq_ne]
  congr 1
  omega

private lemma setIntegral_bilinear_sphere_ball {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) (m r : ℤ) :
    ∫ p in TauCeti.valuationSphere F 0 ×ˢ TauCeti.valuationBall F r,
        ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * p.1 * p.2)
        ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
      if -r ≤ m then (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * (Nat.card 𝓀[F] : ℂ) ^ (-r : ℤ) else 0 := by
  have hψc : Continuous ψ := (isOrderZeroAddChar_iff.mp hψ0).1.1
  have hint : IntegrableOn
      (fun p : F × F ↦ ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * p.1 * p.2))
      (TauCeti.valuationSphere F 0 ×ˢ TauCeti.valuationBall F r)
      ((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) :=
    (hψc.comp ((continuous_const.mul continuous_fst).mul
      continuous_snd)).continuousOn.integrableOn_compact
      ((isCompact_valuationSphere 0).prod (isCompact_valuationBall r))
  rw [setIntegral_prod _ hint]
  have hinner : ∀ x ∈ TauCeti.valuationSphere F 0,
      (∫ y in TauCeti.valuationBall F r,
        ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * x * y) ∂(TauCeti.localAddHaar F)) =
      if -r ≤ m then (Nat.card 𝓀[F] : ℂ) ^ (-r : ℤ) else 0 := by
    intro x hx
    rw [setIntegral_valuationBall_addChar_orderZero hψ0 r]
    by_cases hm : -r ≤ m
    · simp only [hm, ↓reduceIte]
      rw [Set.indicator_of_mem
        ((mem_valuationBall_of_unit_mul_zpow_mul_sphere hϖ u m (-r) hx).mpr hm)]
    · simp only [hm, ↓reduceIte]
      rw [Set.indicator_of_notMem
        (fun h ↦ hm ((mem_valuationBall_of_unit_mul_zpow_mul_sphere hϖ u m (-r) hx).mp h))]
  rw [setIntegral_congr_fun (isOpen_valuationSphere 0).measurableSet hinner, setIntegral_const,
    Complex.real_smul, localAddHaar_real_valuationSphere_zero_cast]
  split_ifs <;> simp

private lemma setIntegral_bilinear_ball_sphere {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) (m r : ℤ) :
    ∫ p in TauCeti.valuationBall F r ×ˢ TauCeti.valuationSphere F 0,
        ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * p.1 * p.2)
        ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
      if -r ≤ m then (Nat.card 𝓀[F] : ℂ) ^ (-r : ℤ) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) else 0 := by
  have hswap := setIntegral_prod_swap
    (μ := TauCeti.localAddHaar F) (ν := TauCeti.localAddHaar F)
    (TauCeti.valuationBall F r) (TauCeti.valuationSphere F 0)
    (fun p : F × F ↦ ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * p.1 * p.2))
  rw [← hswap]
  have hmul : (fun z : F × F ↦ ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * z.swap.1 * z.swap.2)) =
      fun z : F × F ↦ ψ ((((u : 𝒪[F]) : F) * (ϖ : F) ^ m) * z.1 * z.2) := by
    ext z; congr 1; simp only [Prod.fst_swap, Prod.snd_swap]; ring
  rw [hmul, setIntegral_bilinear_sphere_ball hψ0 hϖ u m r]
  split_ifs <;> simp [mul_comm]

end MeasureIntegrals

end ElementaryIntegrals

section MainTheorems

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma trace_iwahoriRepMat_diagonal {n : ℕ} {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (t : Fin n → F) (γ : Matrix (Fin n) (Fin n) F) :
    -(iwahoriRepMat ϖ σ h ε * (γᵀ * Matrix.diagonal t * γ)).trace =
      ∑ k : Fin n,
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
            -((ε i : 𝒪[F]) : F) * t k * (ϖ : F) ^ (h i) * γ k i ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i),
            -(2 : F) * t k * (ϖ : F) ^ (h i) * γ k i * γ k (σ i))) := by
  have hidx := isIwahoriRepIndex_iff.mp h_idx
  have hss : ∀ i : Fin n, σ (σ i) = i := Equiv.Perm.ext_iff.mp hidx.1
  have htr : (iwahoriRepMat ϖ σ h ε * (γᵀ * Matrix.diagonal t * γ)).trace =
      ∑ k : Fin n, ∑ i : Fin n,
        ((ε i : 𝒪[F]) : F) * t k * (ϖ : F) ^ (h i) * γ k (σ i) * γ k i := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply]
    have hrow (i : Fin n) :
        (iwahoriRepMat ϖ σ h ε * (γᵀ * Matrix.diagonal t * γ)) i i =
          ∑ k : Fin n, ((ε i : 𝒪[F]) : F) * t k * (ϖ : F) ^ (h i) * γ k (σ i) * γ k i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · rw [iwahoriRepMat_apply, ite_eq_left_iff.mpr (fun hne ↦ (hne (hss i).symm).elim),
          Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        ring
      · intro j _ hj
        have hne : i ≠ σ j := fun heq ↦ hj (by rw [heq, hss j])
        rw [iwahoriRepMat_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hrow]
    exact Finset.sum_comm
  rw [htr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  let F₁ := Finset.univ.filter fun i : Fin n ↦ σ i = i
  let F₂ := Finset.univ.filter fun i : Fin n ↦ i < σ i
  let g : Fin n → F := fun i ↦
    -(((ε i : 𝒪[F]) : F) * t k * (ϖ : F) ^ (h i) * γ k (σ i) * γ k i)
  change (∑ i : Fin n, g i) = _
  rw [(Fintype.sum_equiv (involutionSumEquiv hidx.1)
    (fun x ↦ g (involutionSumEquiv hidx.1 x)) g (fun _ ↦ rfl)).symm]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ i : ↥F₁, g i.1) + ((∑ i : ↥F₂, g i.1) + ∑ i : ↥F₂, g (σ i.1)) = _
  rw [Finset.sum_coe_sort F₁ g, ← Finset.sum_add_distrib,
    Finset.sum_coe_sort F₂ (fun i ↦ g i + g (σ i))]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfi : σ i = i := (Finset.mem_filter.mp hi).2
    dsimp [g]; rw [hfi]; ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < σ i := (Finset.mem_filter.mp hi).2
    have hne : σ i ≠ i := hlt.ne'
    have hne' : σ (σ i) ≠ σ i := by rw [hss i]; exact hlt.ne
    have he1 : ε i = 1 := hidx.2.2.2 i hne
    have he2 : ε (σ i) = 1 := hidx.2.2.2 (σ i) hne'
    dsimp [g]
    rw [he1, he2, hidx.2.1 i, hss i, Units.val_one, OneMemClass.coe_one]
    ring

private lemma prod_univ_lt_eq_gt {n : ℕ} (i : Fin n) {M : Type*} [CommMonoid M]
    (g : Fin n → M) :
    (∏ k : Fin n, g k) =
      g i * (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), g k) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), g k) := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
  have hsplit : Finset.univ.erase i =
      Finset.univ.filter (fun k : Fin n ↦ k < i) ∪
        Finset.univ.filter (fun k : Fin n ↦ i < k) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ k < i)
      (Finset.univ.filter fun k : Fin n ↦ i < k) :=
    Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ (h1.trans h2).false
  rw [hsplit, Finset.prod_union hdisj, mul_assoc]

private lemma prod_univ_five_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) {M : Type*} [CommMonoid M]
    (g : Fin n → M) :
    (∏ k : Fin n, g k) =
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), g k) * g i *
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j), g k) * g j *
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k), g k) := by
  rw [prod_univ_lt_eq_gt i g]
  have heq_gt : Finset.univ.filter (fun k : Fin n ↦ i < k) =
      insert j (Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j) ∪
        Finset.univ.filter (fun k : Fin n ↦ j < k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hik
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · exact Or.inr (Or.inl ⟨hik, hkj⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hjk)
    · rintro (rfl | ⟨hik, _⟩ | hjk)
      · exact hij
      · exact hik
      · exact hij.trans hjk
  have hj_not : j ∉ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j) ∪
      Finset.univ.filter (fun k : Fin n ↦ j < k) := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
    exact ⟨fun _ ↦ lt_irrefl j, lt_irrefl j⟩
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < j)
      (Finset.univ.filter fun k : Fin n ↦ j < k) :=
    Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ (h1.2.trans h2).false
  rw [heq_gt, Finset.prod_insert hj_not, Finset.prod_union hdisj]
  ac_rfl

private lemma card_fin_lt (n : ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.val := by
  trans (Finset.range i.val).card
  · refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  · exact Finset.card_range i.val

private lemma sum_card_gt_eq (n : ℕ) :
    (∑ i : Fin n, (Finset.univ.filter fun k : Fin n ↦ i < k).card) = n * (n - 1) / 2 := by
  have hswap : (∑ i : Fin n, (Finset.univ.filter fun k : Fin n ↦ i < k).card) =
      ∑ k : Fin n, (Finset.univ.filter fun i : Fin n ↦ i < k).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  simp_rw [card_fin_lt]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

private lemma inv_pow_eq_zpow_neg (x : ℂ) (m : ℕ) :
    (x⁻¹) ^ m = x ^ (-(m : ℤ)) := by
  rw [← zpow_natCast, inv_zpow, zpow_neg]

section Evaluations

variable [MeasurableSpace F] [BorelSpace F]

private lemma iwahoriGaussIntegral_factor_product (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (v : Fin n → 𝒪[F]ˣ) (β : Fin n → ℤ) :
    iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε)
        (Matrix.diagonal fun k : Fin n ↦ ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (β k)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
        (unitQuadGaussIntegral ψ
            (-((ε i : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β i)) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
            localQuadGaussIntegral ψ
              (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k))) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
            ((Nat.card 𝓀[F] : ℂ)⁻¹ *
              localQuadGaussIntegral ψ
                (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k + 2)))))) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i),
        ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
            (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k) 0) *
          (if 0 ≤ h i + β i then 1 - (Nat.card 𝓀[F] : ℂ)⁻¹ else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
            (Nat.card 𝓀[F] : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 1) 0) *
          (if -1 ≤ h i + β (σ i) then
            (Nat.card 𝓀[F] : ℂ)⁻¹ * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
            (Nat.card 𝓀[F] : ℂ) ^ (-2 : ℤ) *
              (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 2) 0))) := by
  have hidx := isIwahoriRepIndex_iff.mp h_idx
  let t : Fin n → F := fun k ↦ ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (β k)
  let D : Fin n → Fin n → Set F := fun k i ↦
    if i < k then TauCeti.valuationBall F 1
    else if k = i then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F)
  let F₁ := Finset.univ.filter fun i : Fin n ↦ σ i = i
  let F₂ := Finset.univ.filter fun i : Fin n ↦ i < σ i
  let f₁ : Fin n → Fin n → F → ℂ := fun k i u ↦
    ψ (-((ε i : 𝒪[F]) : F) * t k * (ϖ : F) ^ (h i) * u ^ 2)
  let f₂ : Fin n → Fin n → F × F → ℂ := fun k i p ↦
    ψ (-(2 : F) * t k * (ϖ : F) ^ (h i) * p.1 * p.2)
  rw [iwahoriGaussIntegral_def, matrixAddHaar_eq_pi, iwahoriSet_eq_pi]
  change ∫ γ in univ.pi (fun k : Fin n ↦ univ.pi (D k)),
      ψ (-(iwahoriRepMat ϖ σ h ε * ((Matrix.of γ)ᵀ * Matrix.diagonal t * Matrix.of γ)).trace)
      ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F) = _
  have hintegrand :
      (fun γ : Fin n → Fin n → F ↦
        ψ (-(iwahoriRepMat ϖ σ h ε * ((Matrix.of γ)ᵀ * Matrix.diagonal t * Matrix.of γ)).trace)) =
      fun γ ↦ ∏ k : Fin n,
        ((∏ i ∈ F₁, f₁ k i (γ k i)) * (∏ i ∈ F₂, f₂ k i (γ k i, γ k (σ i)))) := by
    ext γ
    rw [trace_iwahoriRepMat_diagonal h_idx t (Matrix.of γ), addChar_map_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [AddChar.map_add_eq_mul, addChar_map_sum, addChar_map_sum]
    rfl
  rw [hintegrand, setIntegral_pi_prod
    (fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F)
    (fun k ↦ univ.pi (D k))
    (fun k row ↦ (∏ i ∈ F₁, f₁ k i (row i)) * (∏ i ∈ F₂, f₂ k i (row i, row (σ i))))]
  have hrow_eval (k : Fin n) :
      ∫ row in univ.pi (D k),
          (∏ i ∈ F₁, f₁ k i (row i)) * (∏ i ∈ F₂, f₂ k i (row i, row (σ i)))
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F) =
        (∏ i ∈ F₁, ∫ u in D k i, f₁ k i u ∂(TauCeti.localAddHaar F)) *
          (∏ i ∈ F₂, ∫ p in D k i ×ˢ D k (σ i), f₂ k i p
            ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F))) :=
    setIntegral_pi_involution (TauCeti.localAddHaar F) hidx.1 (D k) (f₁ k) (f₂ k)
  simp_rw [hrow_eval]
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := F₁),
    Finset.prod_comm (s := Finset.univ) (t := F₂)]
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [prod_univ_lt_eq_gt i]
    have hdiag : ∫ u in D i i, f₁ i i u ∂(TauCeti.localAddHaar F) =
        unitQuadGaussIntegral ψ
          (-((ε i : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β i)) := by
      have hDi : D i i = TauCeti.valuationSphere F 0 := by simp [D]
      rw [hDi, unitQuadGaussIntegral_def]
      refine setIntegral_congr_fun (isOpen_valuationSphere 0).measurableSet fun u _ ↦ ?_
      dsimp [f₁, t]
      rw [zpow_add₀ ϖ.ne_zero]; congr 1; ring
    have hlt : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
          ∫ u in D k i, f₁ k i u ∂(TauCeti.localAddHaar F) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
          localQuadGaussIntegral ψ
            (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k < i := (Finset.mem_filter.mp hk).2
      have hDk : D k i = (𝒪[F] : Set F) := by simp [D, not_lt.mpr hki.le, hki.ne]
      rw [hDk, localQuadGaussIntegral_def]
      refine setIntegral_congr_fun
        (TauCeti.valuationBall_zero (K := F) ▸ (isOpen_valuationBall (F := F) 0).measurableSet)
        fun u _ ↦ ?_
      dsimp [f₁, t]
      rw [zpow_add₀ ϖ.ne_zero]; congr 1; ring
    have hgt : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
          ∫ u in D k i, f₁ k i u ∂(TauCeti.localAddHaar F) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
          ((Nat.card 𝓀[F] : ℂ)⁻¹ *
            localQuadGaussIntegral ψ
              (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k + 2))) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hik : i < k := (Finset.mem_filter.mp hk).2
      have hDk : D k i = TauCeti.valuationBall F 1 := by simp [D, hik]
      have hf1 : (fun u : F ↦ f₁ k i u) =
          fun u ↦ ψ ((-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k)) *
            u ^ 2) := by
        ext u; dsimp [f₁, t]; rw [zpow_add₀ ϖ.ne_zero]; congr 1; ring
      rw [hDk, hf1, setIntegral_valuationBall_one_quad ψ _ hϖ]
      congr 2; rw [mul_assoc, ← zpow_natCast (ϖ : F) 2, ← zpow_add₀ ϖ.ne_zero]; norm_cast
    rw [hdiag, hlt, hgt]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i < σ i := (Finset.mem_filter.mp hi).2
    rw [prod_univ_five_of_lt hij]
    have hfactor (k : Fin n) :
        (fun p : F × F ↦ f₂ k i p) = fun p : F × F ↦
          ψ ((((-(h2u.unit) * v k : 𝒪[F]ˣ) : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k) * p.1 * p.2) := by
      ext p; dsimp [f₂, t]
      rw [show ((2 : 𝒪[F]) : F) = (2 : F) from rfl, zpow_add₀ ϖ.ne_zero]; congr 1; ring
    have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
          ∫ p in D k i ×ˢ D k (σ i), f₂ k i p
            ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
          (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k) 0 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k < i := (Finset.mem_filter.mp hk).2
      have hkj : k < σ i := hki.trans hij
      have hDi : D k i = TauCeti.valuationBall F 0 := by
        simp [D, not_lt.mpr hki.le, hki.ne, TauCeti.valuationBall_zero]
      have hDj : D k (σ i) = TauCeti.valuationBall F 0 := by
        simp [D, not_lt.mpr hkj.le, hkj.ne, TauCeti.valuationBall_zero]
      rw [hfactor k, hDi, hDj, setIntegral_bilinear_ball_ball hψ0 hϖ (-(h2u.unit) * v k)]
      simp
    have h2 : ∫ p in D i i ×ˢ D i (σ i), f₂ i i p
          ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
        if 0 ≤ h i + β i then 1 - (Nat.card 𝓀[F] : ℂ)⁻¹ else 0 := by
      have hDi : D i i = TauCeti.valuationSphere F 0 := by simp [D]
      have hDj : D i (σ i) = TauCeti.valuationBall F 0 := by
        simp [D, not_lt.mpr hij.le, hij.ne, TauCeti.valuationBall_zero]
      rw [hfactor i, hDi, hDj, setIntegral_bilinear_sphere_ball hψ0 hϖ (-(h2u.unit) * v i)]
      simp
    have h3 : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
          ∫ p in D k i ×ˢ D k (σ i), f₂ k i p
            ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
          (Nat.card 𝓀[F] : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 1) 0 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      obtain ⟨hik, hkj⟩ := (Finset.mem_filter.mp hk).2
      have hDi : D k i = TauCeti.valuationBall F 1 := by simp [D, hik]
      have hDj : D k (σ i) = TauCeti.valuationBall F 0 := by
        simp [D, not_lt.mpr hkj.le, hkj.ne, TauCeti.valuationBall_zero]
      rw [hfactor k, hDi, hDj, setIntegral_bilinear_ball_ball hψ0 hϖ (-(h2u.unit) * v k)]
      rw [show (-1 - 0 + min (h i + β k + 1 + 0) 0 : ℤ) = (-1 : ℤ) + min (h i + β k + 1) 0 by
          ring_nf,
        zpow_add₀ hq_ne, zpow_neg_one]
    have h4 : ∫ p in D (σ i) i ×ˢ D (σ i) (σ i), f₂ (σ i) i p
          ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
        if -1 ≤ h i + β (σ i) then
          (Nat.card 𝓀[F] : ℂ)⁻¹ * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) else 0 := by
      have hDi : D (σ i) i = TauCeti.valuationBall F 1 := by simp [D, hij]
      have hDj : D (σ i) (σ i) = TauCeti.valuationSphere F 0 := by simp [D]
      rw [hfactor (σ i), hDi, hDj, setIntegral_bilinear_ball_sphere hψ0 hϖ (-(h2u.unit) * v (σ i))]
      simp only [zpow_neg_one]
    have h5 : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
          ∫ p in D k i ×ˢ D k (σ i), f₂ k i p
            ∂((TauCeti.localAddHaar F).prod (TauCeti.localAddHaar F)) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
          (Nat.card 𝓀[F] : ℂ) ^ (-2 : ℤ) * (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 2) 0 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hjk : σ i < k := (Finset.mem_filter.mp hk).2
      have hik : i < k := hij.trans hjk
      have hDi : D k i = TauCeti.valuationBall F 1 := by simp [D, hik]
      have hDj : D k (σ i) = TauCeti.valuationBall F 1 := by simp [D, hjk]
      rw [hfactor k, hDi, hDj, setIntegral_bilinear_ball_ball hψ0 hϖ (-(h2u.unit) * v k)]
      rw [show (-1 - 1 + min (h i + β k + 1 + 1) 0 : ℤ) = (-2 : ℤ) + min (h i + β k + 2) 0 by
          ring_nf,
        zpow_add₀ hq_ne]
    rw [h1, h2, h3, h4, h5]

/-- **Vanishing of the Iwahori Gauss sum** (Hironaka–Sato, Proposition 3.3, part 1): if
$h_i < -\beta_i - 1$ for some $i$ with $\sigma(i) \le i$, or $h_i < -\beta_i$ for some $i$ with
$i < \sigma(i)$, then $\mathscr{G}_{\Gamma_0}(S(\sigma, h, \varepsilon), T) = 0$. -/
theorem iwahoriGaussIntegral_eq_zero_of_lt (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (v : Fin n → 𝒪[F]ˣ) (β : Fin n → ℤ)
    (hlt : ∃ i : Fin n, (σ i ≤ i ∧ h i < -β i - 1) ∨ (i < σ i ∧ h i < -β i)) :
    iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε)
      (Matrix.diagonal fun k : Fin n ↦ ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (β k)) = 0 := by
  have hidx := isIwahoriRepIndex_iff.mp h_idx
  rw [iwahoriGaussIntegral_factor_product h2u hψ0 hϖ h_idx v β]
  obtain ⟨hψs, htriv, hx₀⟩ := isOrderZeroAddChar_iff.mp hψ0
  have hc : addCharConductor hψs = 0 :=
    (addCharConductor_eq_iff hψs 0).mpr
      ⟨by rwa [TauCeti.valuationBall_zero], by rwa [zero_sub]⟩
  obtain ⟨i₀, hi₀⟩ := hlt
  rcases hi₀ with ⟨hle, hlt1⟩ | ⟨hilt, hlt2⟩
  · rcases eq_or_lt_of_le hle with heq | hlt_sig
    · have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      let u0 : 𝒪[F]ˣ := -(ε i₀ * v i₀)
      let a0 : Fˣ := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u0 * ϖ ^ (h i₀ + β i₀)
      have ha0_coe : (a0 : F) =
          -((ε i₀ : 𝒪[F]) : F) * ((v i₀ : 𝒪[F]) : F) * (ϖ : F) ^ (h i₀ + β i₀) := by
        dsimp [a0, u0]; push_cast; ring
      have ha0_val : (TauCeti.normalizedValuation F a0).toAdd ≤ -2 := by
        rw [unit_mul_zpow_valuation hϖ u0 (h i₀ + β i₀)]; omega
      have hzero : unitQuadGaussIntegral ψ
          (-((ε i₀ : 𝒪[F]) : F) * ((v i₀ : 𝒪[F]) : F) * (ϖ : F) ^ (h i₀ + β i₀)) = 0 := by
        rw [← ha0_coe]
        exact unitQuadGaussIntegral_of_le_neg_two hψs hc h2u ha0_val
      have hprod0 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
          (unitQuadGaussIntegral ψ
              (-((ε i : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β i)) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
              localQuadGaussIntegral ψ
                (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k))) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
              ((Nat.card 𝓀[F] : ℂ)⁻¹ *
                localQuadGaussIntegral ψ
                  (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) *
                    (ϖ : F) ^ (h i + β k + 2)))))) = 0 := by
        refine Finset.prod_eq_zero hi₀_mem ?_
        rw [hzero, zero_mul, zero_mul]
      rw [hprod0, zero_mul]
    · let p := σ i₀
      have hss : σ p = i₀ := Equiv.Perm.ext_iff.mp hidx.1 i₀
      have hp_mem : p ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hss]; exact hlt_sig⟩
      have hneg : ¬ (-1 ≤ h p + β (σ p)) := by
        dsimp [p]; rw [hss, hidx.2.1 i₀]; omega
      have hprod0 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i),
          ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
              (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k) 0) *
            (if 0 ≤ h i + β i then 1 - (Nat.card 𝓀[F] : ℂ)⁻¹ else 0) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
              (Nat.card 𝓀[F] : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 1) 0) *
            (if -1 ≤ h i + β (σ i) then
              (Nat.card 𝓀[F] : ℂ)⁻¹ * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) else 0) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
              (Nat.card 𝓀[F] : ℂ) ^ (-2 : ℤ) *
                (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 2) 0))) = 0 :=
        Finset.prod_eq_zero hp_mem (by simp [hneg])
      rw [hprod0, mul_zero]
  · have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩
    have hneg : ¬ (0 ≤ h i₀ + β i₀) := by omega
    have hprod0 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < σ i),
        ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
            (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k) 0) *
          (if 0 ≤ h i + β i then 1 - (Nat.card 𝓀[F] : ℂ)⁻¹ else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
            (Nat.card 𝓀[F] : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 1) 0) *
          (if -1 ≤ h i + β (σ i) then
            (Nat.card 𝓀[F] : ℂ)⁻¹ * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
            (Nat.card 𝓀[F] : ℂ) ^ (-2 : ℤ) *
              (Nat.card 𝓀[F] : ℂ) ^ min (h i + β k + 2) 0))) = 0 :=
      Finset.prod_eq_zero hi₀_mem (by simp [hneg])
    rw [hprod0, mul_zero]

/-- **Explicit evaluation of the Iwahori Gauss sum** (Hironaka–Sato, Proposition 3.3, part 2):
whenever $h_i \ge -\beta_i - 1$ for $\sigma(i) \le i$ and $h_i \ge -\beta_i$ for $i < \sigma(i)$,
$\mathscr{G}_{\Gamma_0}(S(\sigma, h, \varepsilon), T)$ is given explicitly in terms of
$1 - q^{-1}$, $q^{-n(n-1)/2 + d(\sigma, h, \beta)}$, and the one-dimensional quadratic Gauss
integrals $I_\psi^*$ and $I_\psi$. -/
theorem iwahoriGaussIntegral_iwahoriRepMat (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (v : Fin n → 𝒪[F]ˣ) (β : Fin n → ℤ)
    (hle : ∀ i : Fin n, (σ i ≤ i → -β i - 1 ≤ h i) ∧ (i < σ i → -β i ≤ h i)) :
    iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε)
        (Matrix.diagonal fun k : Fin n ↦ ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (β k)) =
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ (2 * (Finset.univ.filter fun i : Fin n ↦ i < σ i).card) *
        ((Nat.card 𝓀[F] : ℂ) : ℂ) ^
          (-(↑(n * (n - 1) / 2) : ℤ) + iwahoriGaussTwoCycleExp σ h β) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
          (unitQuadGaussIntegral ψ
              (-((ε i : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β i)) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
              localQuadGaussIntegral ψ
                (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k))) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
              localQuadGaussIntegral ψ
                (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k + 2)))) := by
  have hidx := isIwahoriRepIndex_iff.mp h_idx
  set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hss : ∀ i : Fin n, σ (σ i) = i := Equiv.Perm.ext_iff.mp hidx.1
  rw [iwahoriGaussIntegral_factor_product h2u hψ0 hϖ h_idx v β]
  let F₁ := Finset.univ.filter fun i : Fin n ↦ σ i = i
  let F₂ := Finset.univ.filter fun i : Fin n ↦ i < σ i
  let fixedProd : ℂ := ∏ i ∈ F₁,
    (unitQuadGaussIntegral ψ
        (-((ε i : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β i)) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
        localQuadGaussIntegral ψ
          (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k))) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        localQuadGaussIntegral ψ
          (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k + 2))))
  have hfixed :
      (∏ i ∈ F₁,
        (unitQuadGaussIntegral ψ
            (-((ε i : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β i)) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
            localQuadGaussIntegral ψ
              (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k))) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
            (q⁻¹ *
              localQuadGaussIntegral ψ
                (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k + 2)))))) =
      (∏ i ∈ F₁, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ))) * fixedProd := by
    dsimp only [fixedProd]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, inv_pow_eq_zpow_neg]
    ring
  have htwo :
      (∏ i ∈ F₂,
        ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), q ^ min (h i + β k) 0) *
          (if 0 ≤ h i + β i then 1 - q⁻¹ else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
            q⁻¹ * q ^ min (h i + β k + 1) 0) *
          (if -1 ≤ h i + β (σ i) then q⁻¹ * (1 - q⁻¹) else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
            q ^ (-2 : ℤ) * q ^ min (h i + β k + 2) 0))) =
      (1 - q⁻¹) ^ (2 * F₂.card) *
        (∏ i ∈ F₂, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ)) *
          q ^ (-((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ))) *
        q ^ iwahoriGaussTwoCycleExp σ h β := by
    have hterm (i : Fin n) (hi : i ∈ F₂) :
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), q ^ min (h i + β k) 0) *
          (if 0 ≤ h i + β i then 1 - q⁻¹ else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
            q⁻¹ * q ^ min (h i + β k + 1) 0) *
          (if -1 ≤ h i + β (σ i) then q⁻¹ * (1 - q⁻¹) else 0) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
            q ^ (-2 : ℤ) * q ^ min (h i + β k + 2) 0) =
        (1 - q⁻¹) ^ 2 *
          (q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ)) *
            q ^ (-((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ))) *
          q ^ ((∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), min (h i + β k) 0) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
              min (h i + β k + 1) 0) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k), min (h i + β k + 2) 0)) := by
      have hij : i < σ i := (Finset.mem_filter.mp hi).2
      have hge1 : 0 ≤ h i + β i := by have := (hle i).2 hij; omega
      have hge2 : -1 ≤ h i + β (σ i) := by
        have hσi : σ (σ i) ≤ σ i := by rw [hss i]; exact hij.le
        have := (hle (σ i)).1 hσi
        rw [hidx.2.1 i] at this
        omega
      simp only [hge1, hge2, ↓reduceIte]
      have hp1 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), q ^ min (h i + β k) 0) =
          q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), min (h i + β k) 0) :=
        prod_zpow_eq_zpow_sum _ hq_ne _
      have hp2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
            q⁻¹ * q ^ min (h i + β k + 1) 0) =
          q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < σ i).card : ℤ)) *
            q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
              min (h i + β k + 1) 0) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, inv_pow_eq_zpow_neg,
          prod_zpow_eq_zpow_sum _ hq_ne _]
      have hp3 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
            q ^ (-2 : ℤ) * q ^ min (h i + β k + 2) 0) =
          q ^ (-2 * ((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ)) *
            q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k), min (h i + β k + 2) 0) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← zpow_natCast, ← zpow_mul,
          prod_zpow_eq_zpow_sum _ hq_ne _]
      have hcard_gt : (Finset.univ.filter fun k : Fin n ↦ i < k).card =
          (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < σ i).card + 1 +
            (Finset.univ.filter fun k : Fin n ↦ σ i < k).card := by
        have heq_gt : Finset.univ.filter (fun k : Fin n ↦ i < k) =
            insert (σ i) (Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i) ∪
              Finset.univ.filter (fun k : Fin n ↦ σ i < k)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_union]
          constructor
          · intro hik
            rcases lt_trichotomy k (σ i) with hkj | rfl | hjk
            · exact Or.inr (Or.inl ⟨hik, hkj⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hjk)
          · rintro (rfl | ⟨hik, _⟩ | hjk)
            · exact hij
            · exact hik
            · exact hij.trans hjk
        have hj_not : σ i ∉ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i) ∪
            Finset.univ.filter (fun k : Fin n ↦ σ i < k) := by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
            not_and]
          exact ⟨fun _ ↦ lt_irrefl _, lt_irrefl _⟩
        have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < σ i)
            (Finset.univ.filter fun k : Fin n ↦ σ i < k) :=
          Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ (h1.2.trans h2).false
        rw [heq_gt, Finset.card_insert_of_notMem hj_not, Finset.card_union_of_disjoint hdisj]
        omega
      rw [hp1, hp2, hp3]
      have hq_exp : q⁻¹ *
          (q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < σ i).card : ℤ)) *
            q ^ (-2 * ((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ))) =
          q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ)) *
            q ^ (-((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
        congr 1; omega
      calc
        q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), min (h i + β k) 0) * (1 - q⁻¹) *
            (q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < σ i).card : ℤ)) *
              q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
                min (h i + β k + 1) 0)) *
            (q⁻¹ * (1 - q⁻¹)) *
            (q ^ (-2 * ((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ)) *
              q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k), min (h i + β k + 2) 0))
          = (1 - q⁻¹) ^ 2 *
              (q⁻¹ *
                (q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < σ i).card : ℤ)) *
                  q ^ (-2 * ((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ)))) *
              (q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), min (h i + β k) 0) *
                q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
                  min (h i + β k + 1) 0) *
                q ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
                  min (h i + β k + 2) 0)) := by ring
        _ = (1 - q⁻¹) ^ 2 *
              (q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ)) *
                q ^ (-((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ))) *
              q ^ ((∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), min (h i + β k) 0) +
                (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i),
                  min (h i + β k + 1) 0) +
                (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ i < k),
                  min (h i + β k + 2) 0)) := by
            rw [hq_exp]
            congr 1
            rw [← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, ← pow_mul, iwahoriGaussTwoCycleExp_def,
      prod_zpow_eq_zpow_sum _ hq_ne]
  have hlower :
      (∏ i ∈ F₁, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ))) *
        (∏ i ∈ F₂, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ)) *
          q ^ (-((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ))) =
      q ^ (-(↑(n * (n - 1) / 2) : ℤ)) := by
    let c : Fin n → ℂ := fun i ↦ q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ))
    rw [Finset.prod_mul_distrib, ← Finset.prod_coe_sort F₁ c, ← Finset.prod_coe_sort F₂ c,
      ← Finset.prod_coe_sort F₂ (fun i ↦ c (σ i))]
    have hall : (∏ i : ↥F₁, c i.1) * ((∏ i : ↥F₂, c i.1) * (∏ i : ↥F₂, c (σ i.1))) =
        ∏ i : Fin n, c i := by
      have heq := (Fintype.prod_equiv (involutionSumEquiv hidx.1)
        (fun x ↦ c (involutionSumEquiv hidx.1 x)) c (fun _ ↦ rfl)).symm
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type] at heq
      exact heq.symm
    rw [hall]
    dsimp [c]
    rw [prod_zpow_eq_zpow_sum _ hq_ne]
    congr 1
    rw [Finset.sum_neg_distrib]
    congr 1
    exact_mod_cast sum_card_gt_eq n
  rw [hfixed, htwo]
  calc
    (∏ i ∈ F₁, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ))) * fixedProd *
        ((1 - q⁻¹) ^ (2 * F₂.card) *
          (∏ i ∈ F₂, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ)) *
            q ^ (-((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ))) *
          q ^ iwahoriGaussTwoCycleExp σ h β)
      = (1 - q⁻¹) ^ (2 * F₂.card) *
          (((∏ i ∈ F₁, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ))) *
            (∏ i ∈ F₂, q ^ (-((Finset.univ.filter fun k : Fin n ↦ i < k).card : ℤ)) *
              q ^ (-((Finset.univ.filter fun k : Fin n ↦ σ i < k).card : ℤ)))) *
            q ^ iwahoriGaussTwoCycleExp σ h β) *
          fixedProd := by ring
    _ = (1 - q⁻¹) ^ (2 * F₂.card) *
          q ^ (-(↑(n * (n - 1) / 2) : ℤ) + iwahoriGaussTwoCycleExp σ h β) * fixedProd := by
        rw [hlower, ← zpow_add₀ hq_ne]

end Evaluations

end MainTheorems

end IsNonarchimedeanLocalField
