/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.BernoulliFactorEmbedding
public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
import PaperLib.Analysis.OperatorAlgebraClassification.InjectiveFactors
import TauCeti.Analysis.VonNeumannAlgebra.Density

/-!
# Type II₁ Factor Structure of the Bernoulli Crossed Product

This module establishes the faithful tracial state `bernoulliTrace` and Type $\mathrm{II}_1$
factor theorem `isTypeII1Factor_bernoulliFactor` for the Bernoulli crossed product
`bernoulliFactor A` constructed in `BernoulliFactorEmbedding`.

## Main declarations

* `VonNeumannAlgebra.bernoulliTrace`, `VonNeumannAlgebra.bernoulliTrace_apply`,
  `VonNeumannAlgebra.bernoulliTrace_one`, `VonNeumannAlgebra.isFaithful_bernoulliTrace`,
  `VonNeumannAlgebra.isTracialState_bernoulliTrace`: canonical vacuum functional on
  `bernoulliFactor A` and its unitality, faithfulness, and traciality.
* `VonNeumannAlgebra.bernoulliDim`, `VonNeumannAlgebra.isTypeII1Factor_bernoulliFactor`:
  dimension function induced by `bernoulliTrace A` and proof that `bernoulliFactor A` is a
  Type $\mathrm{II}_1$ factor whenever `A` has a trace-`1/2` projection and `δ₀` is tracial on
  `A` and cyclic for `A'`.
-/

public section

open scoped CStarAlgebra InnerProductSpace ComplexOrder ENNReal
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Faithful Tracial State on the Bernoulli Crossed Product -/

section BernoulliTrace

variable {I : Type*}

/-- Canonical vacuum vector state `x ↦ ⟪crossVacuum I, x (crossVacuum I)⟫_ℂ` on
`bernoulliFactor A`. -/
@[expose] noncomputable def bernoulliTrace
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    bernoulliFactor A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪crossVacuum I, x.1 (crossVacuum I)⟫_ℂ
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
    fun x hx ↦ by
      have hx' : (0 : CrossH I →L[ℂ] CrossH I) ≤ x.1 := hx
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx'
      change 0 ≤ ⟪crossVacuum I, x.1 (crossVacuum I)⟫_ℂ
      rw [hy]
      have hinner : ⟪crossVacuum I, ((star y) * y) (crossVacuum I)⟫_ℂ =
          ⟪y (crossVacuum I), y (crossVacuum I)⟫_ℂ := by
        change ⟪crossVacuum I, ContinuousLinearMap.adjoint y (y (crossVacuum I))⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hinner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.zero_le_real]
      exact sq_nonneg ‖y (crossVacuum I)‖

/-- Evaluation formula for `bernoulliTrace A` as the vacuum vector state. -/
@[simp] lemma bernoulliTrace_apply
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) (x : bernoulliFactor A) :
    bernoulliTrace A x = ⟪crossVacuum I, x.1 (crossVacuum I)⟫_ℂ := rfl

/-- The vacuum functional `bernoulliTrace A` is unital (`bernoulliTrace A 1 = 1`). -/
lemma bernoulliTrace_one (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    bernoulliTrace A 1 = 1 := by
  rw [bernoulliTrace_apply]
  change ⟪crossVacuum I, crossVacuum I⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, norm_crossVacuum]
  simp

/-- The vacuum functional `bernoulliTrace A` is faithful whenever `δ₀` is cyclic for `A'`. -/
lemma isFaithful_bernoulliTrace [DecidableEq I]
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (hcyc : A.commutant.IsCyclicVector (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1)) :
    (bernoulliTrace A).IsFaithful := by
  intro y h0
  have hnorm : ‖y.1 (crossVacuum I)‖ ^ 2 = 0 := by
    have hinner : ⟪crossVacuum I, ((star y.1) * y.1) (crossVacuum I)⟫_ℂ =
        ((‖y.1 (crossVacuum I)‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪crossVacuum I, ContinuousLinearMap.adjoint y.1 (y.1 (crossVacuum I))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    rw [bernoulliTrace_apply] at h0
    have hc : ((‖y.1 (crossVacuum I)‖ ^ 2 : ℝ) : ℂ) = 0 := hinner.symm.trans h0
    exact_mod_cast hc
  have hyvec : y.1 (crossVacuum I) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact Subtype.ext (isSeparatingVector_crossVacuum A hcyc y.2 hyvec)

/-- Commuting product of site operators `piLeftCLM g (T g)` over a finite set `s`. -/
private noncomputable def siteProd (s : Finset (FreeGroup (Fin 2)))
    (T : FreeGroup (Fin 2) → (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)) :
    CrossH I →L[ℂ] CrossH I :=
  s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
    (show (s : Set (FreeGroup (Fin 2))).Pairwise (Function.onFun Commute
      fun g ↦ piLeftCLM (I := I) g (T g)) from
      fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂))

private lemma siteProd_def (s : Finset (FreeGroup (Fin 2)))
    (T : FreeGroup (Fin 2) →
      (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)) :
    siteProd (I := I) s T =
      s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
        (show (s : Set (FreeGroup (Fin 2))).Pairwise (Function.onFun Commute
          fun g ↦ piLeftCLM (I := I) g (T g)) from
          fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂)) := rfl

private lemma siteProd_congr {s : Finset (FreeGroup (Fin 2))}
    {T₁ T₂ : FreeGroup (Fin 2) →
      (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)}
    (h : ∀ g ∈ s, T₁ g = T₂ g) :
    siteProd (I := I) s T₁ = siteProd (I := I) s T₂ := by
  simp only [siteProd_def]
  refine Finset.noncommProd_congr rfl (fun g hg ↦ by rw [h g hg]) _

private lemma siteProd_subset {s t : Finset (FreeGroup (Fin 2))} (hst : s ⊆ t)
    (T : FreeGroup (Fin 2) → (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2))
    (h1 : ∀ g ∈ t, g ∉ s → T g = 1) :
    siteProd (I := I) s T = siteProd (I := I) t T := by
  classical
  have hcard : ∀ (n : ℕ) (u : Finset (FreeGroup (Fin 2))), s ⊆ u → (u \ s).card = n →
      (∀ g ∈ u, g ∉ s → T g = 1) → siteProd (I := I) s T = siteProd (I := I) u T := by
    intro n
    induction n with
    | zero =>
      intro u hsu hc _
      have heq : u = s := by
        ext g; constructor
        · intro hg
          by_contra hns
          have hmem : g ∈ u \ s := Finset.mem_sdiff.mpr ⟨hg, hns⟩
          have hpos : 0 < (u \ s).card := Finset.card_pos.mpr ⟨g, hmem⟩
          omega
        · exact fun hg ↦ hsu hg
      rw [heq]
    | succ n ih =>
      intro u hsu hc hu1
      obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (by omega : 0 < (u \ s).card)
      have hg₀u : g₀ ∈ u := (Finset.mem_sdiff.mp hg₀).1
      have hg₀ns : g₀ ∉ s := (Finset.mem_sdiff.mp hg₀).2
      set u' := u.erase g₀
      have hsu' : s ⊆ u' := fun g hg ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hg₀ns (heq ▸ hg), hsu hg⟩
      have hc' : (u' \ s).card = n := by
        have hsdiff : u' \ s = (u \ s).erase g₀ := by
          ext g; simp only [u', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hsdiff, Finset.card_erase_of_mem hg₀, hc]; simp
      have hu'1 : ∀ g ∈ u', g ∉ s → T g = 1 := fun g hg ↦ hu1 g (Finset.mem_of_mem_erase hg)
      have hstep := ih u' hsu' hc' hu'1
      have hins : insert g₀ u' = u := Finset.insert_erase hg₀u
      have hnot : g₀ ∉ u' := Finset.notMem_erase g₀ u
      have hmul : siteProd (I := I) u T = piLeftCLM g₀ (T g₀) * siteProd (I := I) u' T := by
        rw [← hins, siteProd_def, siteProd_def]
        exact Finset.noncommProd_insert_of_notMem u' g₀ _ _ hnot
      rw [hstep, hmul, hu1 g₀ hg₀u hg₀ns, piLeftCLM_one, one_mul]
  exact hcard (t \ s).card t hst rfl h1

private lemma siteProd_mul (s : Finset (FreeGroup (Fin 2)))
    (T₁ T₂ : FreeGroup (Fin 2) →
      (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)) :
    siteProd (I := I) s T₁ * siteProd (I := I) s T₂ =
      siteProd (I := I) s (fun g ↦ T₁ g * T₂ g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [siteProd_def, Finset.noncommProd_empty, one_mul]
  | @insert g₀ s hg₀ ih =>
    have hins (T : FreeGroup (Fin 2) → _) :
        siteProd (I := I) (insert g₀ s) T = piLeftCLM g₀ (T g₀) * siteProd (I := I) s T := by
      rw [siteProd_def, siteProd_def]; exact Finset.noncommProd_insert_of_notMem s g₀ _ _ hg₀
    have hcomm : siteProd (I := I) s T₁ * piLeftCLM g₀ (T₂ g₀) =
        piLeftCLM g₀ (T₂ g₀) * siteProd (I := I) s T₁ := by
      simp only [siteProd_def]
      exact (Finset.noncommProd_commute s (fun g ↦ piLeftCLM (I := I) g (T₁ g)) _
        (piLeftCLM g₀ (T₂ g₀)) fun g hg ↦
          commute_piLeftCLM_of_ne (g₁ := g₀) (g₂ := g)
            (fun heq ↦ hg₀ (heq ▸ hg)) (T₂ g₀) (T₁ g)).symm
    rw [hins T₁, hins T₂, hins (fun g ↦ T₁ g * T₂ g), mul_assoc, ← mul_assoc (siteProd s T₁),
      hcomm, ← mul_assoc (piLeftCLM g₀ (T₁ g₀)), ← mul_assoc (piLeftCLM g₀ (T₁ g₀)),
      ← piLeftCLM_mul, mul_assoc, ih]

private lemma lambdaCLM_mul_siteProd [DecidableEq (FreeGroup (Fin 2))]
    (h : FreeGroup (Fin 2)) (s : Finset (FreeGroup (Fin 2)))
    (T : FreeGroup (Fin 2) →
      (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)) :
    lambdaCLM (I := I) h * siteProd (I := I) s T =
      siteProd (I := I) (s.image (h * ·)) (fun g ↦ T (h⁻¹ * g)) * lambdaCLM (I := I) h := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [siteProd_def, Finset.image_empty, Finset.noncommProd_empty, mul_one, one_mul]
  | @insert g₀ s hg₀ ih =>
    have hnot : h * g₀ ∉ s.image (h * ·) := by
      rw [Finset.mem_image]; rintro ⟨g, hg, heq⟩
      exact hg₀ ((mul_left_cancel heq) ▸ hg)
    have h1 : siteProd (I := I) (insert g₀ s) T = piLeftCLM g₀ (T g₀) * siteProd (I := I) s T := by
      rw [siteProd_def, siteProd_def]; exact Finset.noncommProd_insert_of_notMem s g₀ _ _ hg₀
    have h2 : siteProd (I := I) ((insert g₀ s).image (h * ·)) (fun g ↦ T (h⁻¹ * g)) =
        piLeftCLM (h * g₀) (T g₀) *
          siteProd (I := I) (s.image (h * ·)) (fun g ↦ T (h⁻¹ * g)) := by
      rw [Finset.image_insert, siteProd_def, siteProd_def]
      rw [Finset.noncommProd_insert_of_notMem (s.image (h * ·)) (h * g₀) _ _ hnot]
      simp [inv_mul_cancel_left]
    rw [h1, h2, ← mul_assoc, lambdaCLM_mul_piLeftCLM, mul_assoc, ih, mul_assoc]

private lemma star_siteProd (s : Finset (FreeGroup (Fin 2)))
    (T : FreeGroup (Fin 2) →
      (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)) :
    star (siteProd (I := I) s T) = siteProd (I := I) s (fun g ↦ star (T g)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [siteProd_def, Finset.noncommProd_empty, star_one]
  | @insert g₀ s hg₀ ih =>
    have hins (U : FreeGroup (Fin 2) → _) :
        siteProd (I := I) (insert g₀ s) U = piLeftCLM g₀ (U g₀) * siteProd (I := I) s U := by
      rw [siteProd_def, siteProd_def]; exact Finset.noncommProd_insert_of_notMem s g₀ _ _ hg₀
    have hcomm : siteProd (I := I) s (fun g ↦ star (T g)) * piLeftCLM g₀ (star (T g₀)) =
        piLeftCLM g₀ (star (T g₀)) * siteProd (I := I) s (fun g ↦ star (T g)) := by
      simp only [siteProd_def]
      exact (Finset.noncommProd_commute s (fun g ↦ piLeftCLM (I := I) g (star (T g))) _
        (piLeftCLM g₀ (star (T g₀))) fun g hg ↦
          commute_piLeftCLM_of_ne (g₁ := g₀) (g₂ := g)
            (fun heq ↦ hg₀ (heq ▸ hg)) (star (T g₀)) (star (T g))).symm
    rw [hins T, hins (fun g ↦ star (T g)), star_mul, ih, ← piLeftCLM_star, hcomm]

/-- Spanning set of elementary monomials `(∏_{g ∈ s} π_g(a_g)) λ_h` in `bernoulliFactor A`. -/
private def bernoulliMonomials
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    Set (CrossH I →L[ℂ] CrossH I) :=
  {X | ∃ (s : Finset (FreeGroup (Fin 2)))
      (T : FreeGroup (Fin 2) → (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2))
      (h : FreeGroup (Fin 2)),
      (∀ g, T g ∈ A) ∧ X = siteProd (I := I) s T * lambdaCLM (I := I) h}

private lemma mul_mem_bernoulliMonomials
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) {X Y : CrossH I →L[ℂ] CrossH I}
    (hX : X ∈ bernoulliMonomials A) (hY : Y ∈ bernoulliMonomials A) :
    X * Y ∈ bernoulliMonomials A := by
  classical
  rcases hX with ⟨s₁, T₁, h₁, hT₁, rfl⟩
  rcases hY with ⟨s₂, T₂, h₂, hT₂, rfl⟩
  set s := s₁ ∪ s₂.image (h₁ * ·)
  let U₁ : FreeGroup (Fin 2) → _ := fun g ↦ if g ∈ s₁ then T₁ g else 1
  let U₂ : FreeGroup (Fin 2) → _ := fun g ↦ if g ∈ s₂.image (h₁ * ·) then T₂ (h₁⁻¹ * g) else 1
  have hU₁ : siteProd (I := I) s₁ T₁ = siteProd (I := I) s U₁ := by
    rw [siteProd_congr (T₂ := U₁) (fun g hg ↦ by simp only [U₁, hg, ↓reduceIte])]
    exact siteProd_subset Finset.subset_union_left U₁
      (fun g _ hns ↦ by simp only [U₁, hns, ↓reduceIte])
  have hU₂ : siteProd (I := I) (s₂.image (h₁ * ·)) (fun g ↦ T₂ (h₁⁻¹ * g)) =
      siteProd (I := I) s U₂ := by
    rw [siteProd_congr (T₂ := U₂) (fun g hg ↦ by simp only [U₂, hg, ↓reduceIte])]
    exact siteProd_subset Finset.subset_union_right U₂
      (fun g _ hns ↦ by simp only [U₂, hns, ↓reduceIte])
  refine ⟨s, fun g ↦ U₁ g * U₂ g, h₁ * h₂, fun g ↦ mul_mem
    (by dsimp [U₁]; split_ifs <;> [exact hT₁ g; exact one_mem A])
    (by dsimp [U₂]; split_ifs <;> [exact hT₂ _; exact one_mem A]), ?_⟩
  calc (siteProd s₁ T₁ * lambdaCLM h₁) * (siteProd s₂ T₂ * lambdaCLM h₂)
      = siteProd s₁ T₁ * ((lambdaCLM h₁ * siteProd s₂ T₂) * lambdaCLM h₂) := by simp [mul_assoc]
    _ = siteProd s₁ T₁ * ((siteProd (s₂.image (h₁ * ·)) (fun g ↦ T₂ (h₁⁻¹ * g)) *
          lambdaCLM h₁) * lambdaCLM h₂) := by rw [lambdaCLM_mul_siteProd]
    _ = (siteProd s U₁ * siteProd s U₂) * (lambdaCLM h₁ * lambdaCLM h₂) := by
          rw [hU₁, hU₂]; simp [mul_assoc]
    _ = siteProd s (fun g ↦ U₁ g * U₂ g) * lambdaCLM (h₁ * h₂) := by
          rw [siteProd_mul, ← lambdaCLM_mul]

private lemma star_mem_bernoulliMonomials
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) {X : CrossH I →L[ℂ] CrossH I}
    (hX : X ∈ bernoulliMonomials A) : star X ∈ bernoulliMonomials A := by
  classical
  rcases hX with ⟨s, T, h, hT, rfl⟩
  refine ⟨s.image (h⁻¹ * ·), fun g ↦ star (T (h * g)), h⁻¹, fun g ↦ star_mem (hT _), ?_⟩
  rw [star_mul, lambdaCLM_star, star_siteProd, lambdaCLM_mul_siteProd]
  simp [inv_inv]

/-- The vacuum functional is tracial on `bernoulliFactor A` whenever `δ₀` is tracial on `A`. -/
lemma isTracialState_bernoulliTrace [DecidableEq I]
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (htr : ∀ a ∈ A, ∀ b ∈ A,
      ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
        (a * b) (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ =
      ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
        (b * a) (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ) :
    (bernoulliTrace A).IsTracialState := by
  classical
  refine ⟨bernoulliTrace_one A, fun x y ↦ ?_⟩
  -- Step 1: traciality on elementary monomials
  have hmono : ∀ X ∈ bernoulliMonomials A, ∀ Y ∈ bernoulliMonomials A,
      ⟪crossVacuum I, (X * Y) (crossVacuum I)⟫_ℂ = ⟪crossVacuum I, (Y * X) (crossVacuum I)⟫_ℂ := by
    rintro X ⟨s₁, T₁, h₁, hT₁, rfl⟩ Y ⟨s₂, T₂, h₂, hT₂, rfl⟩
    set s := s₁ ∪ s₂.image (h₁ * ·)
    let U₁ : FreeGroup (Fin 2) → _ := fun g ↦ if g ∈ s₁ then T₁ g else 1
    let U₂ : FreeGroup (Fin 2) → _ := fun g ↦ if g ∈ s₂.image (h₁ * ·) then T₂ (h₁⁻¹ * g) else 1
    have hU₁_mem (g : FreeGroup (Fin 2)) : U₁ g ∈ A := by
      dsimp [U₁]; split_ifs <;> [exact hT₁ g; exact one_mem A]
    have hU₂_mem (g : FreeGroup (Fin 2)) : U₂ g ∈ A := by
      dsimp [U₂]; split_ifs <;> [exact hT₂ _; exact one_mem A]
    have hXY : (siteProd (I := I) s₁ T₁ * lambdaCLM h₁) * (siteProd s₂ T₂ * lambdaCLM h₂) =
        siteProd s (fun g ↦ U₁ g * U₂ g) * lambdaCLM (h₁ * h₂) := by
      have h1 : siteProd (I := I) s₁ T₁ = siteProd s U₁ := by
        rw [siteProd_congr (T₂ := U₁) (fun g hg ↦ by simp only [U₁, hg, ↓reduceIte])]
        exact siteProd_subset Finset.subset_union_left U₁
          (fun g _ hns ↦ by simp only [U₁, hns, ↓reduceIte])
      have h2 : siteProd (I := I) (s₂.image (h₁ * ·)) (fun g ↦ T₂ (h₁⁻¹ * g)) = siteProd s U₂ := by
        rw [siteProd_congr (T₂ := U₂) (fun g hg ↦ by simp only [U₂, hg, ↓reduceIte])]
        exact siteProd_subset Finset.subset_union_right U₂
          (fun g _ hns ↦ by simp only [U₂, hns, ↓reduceIte])
      calc (siteProd s₁ T₁ * lambdaCLM h₁) * (siteProd s₂ T₂ * lambdaCLM h₂)
          = siteProd s₁ T₁ * ((lambdaCLM h₁ * siteProd s₂ T₂) * lambdaCLM h₂) := by simp [mul_assoc]
        _ = (siteProd s U₁ * siteProd s U₂) * (lambdaCLM h₁ * lambdaCLM h₂) := by
              rw [lambdaCLM_mul_siteProd, h1, h2]; simp [mul_assoc]
        _ = siteProd s (fun g ↦ U₁ g * U₂ g) * lambdaCLM (h₁ * h₂) := by
              rw [siteProd_mul, ← lambdaCLM_mul]
    set t := s₂ ∪ s₁.image (h₂ * ·)
    let V₂ : FreeGroup (Fin 2) → _ := fun g ↦ if g ∈ s₂ then T₂ g else 1
    let V₁ : FreeGroup (Fin 2) → _ := fun g ↦ if g ∈ s₁.image (h₂ * ·) then T₁ (h₂⁻¹ * g) else 1
    have hYX : (siteProd (I := I) s₂ T₂ * lambdaCLM h₂) * (siteProd s₁ T₁ * lambdaCLM h₁) =
        siteProd t (fun g ↦ V₂ g * V₁ g) * lambdaCLM (h₂ * h₁) := by
      have h1 : siteProd (I := I) s₂ T₂ = siteProd t V₂ := by
        rw [siteProd_congr (T₂ := V₂) (fun g hg ↦ by simp only [V₂, hg, ↓reduceIte])]
        exact siteProd_subset Finset.subset_union_left V₂
          (fun g _ hns ↦ by simp only [V₂, hns, ↓reduceIte])
      have h2 : siteProd (I := I) (s₁.image (h₂ * ·)) (fun g ↦ T₁ (h₂⁻¹ * g)) = siteProd t V₁ := by
        rw [siteProd_congr (T₂ := V₁) (fun g hg ↦ by simp only [V₁, hg, ↓reduceIte])]
        exact siteProd_subset Finset.subset_union_right V₁
          (fun g _ hns ↦ by simp only [V₁, hns, ↓reduceIte])
      calc (siteProd s₂ T₂ * lambdaCLM h₂) * (siteProd s₁ T₁ * lambdaCLM h₁)
          = siteProd s₂ T₂ * ((lambdaCLM h₂ * siteProd s₁ T₁) * lambdaCLM h₁) := by simp [mul_assoc]
        _ = (siteProd t V₂ * siteProd t V₁) * (lambdaCLM h₂ * lambdaCLM h₁) := by
              rw [lambdaCLM_mul_siteProd, h1, h2]; simp [mul_assoc]
        _ = siteProd t (fun g ↦ V₂ g * V₁ g) * lambdaCLM (h₂ * h₁) := by
              rw [siteProd_mul, ← lambdaCLM_mul]
    rw [hXY, hYX]
    by_cases hh : h₁ * h₂ = 1
    · have hh2 : h₂ = h₁⁻¹ := eq_inv_of_mul_eq_one_right hh
      have hh' : h₂ * h₁ = 1 := by rw [hh2, inv_mul_cancel]
      rw [hh, hh', lambdaCLM_one, mul_one, mul_one]
      change ⟪crossVacuum I, siteProd s (fun g ↦ U₁ g * U₂ g) (crossVacuum I)⟫_ℂ =
        ⟪crossVacuum I, siteProd t (fun g ↦ V₂ g * V₁ g) (crossVacuum I)⟫_ℂ
      simp only [siteProd_def]
      rw [inner_crossVacuum_noncommProd_piLeftCLM, inner_crossVacuum_noncommProd_piLeftCLM]
      have ht_eq : t = s.image (h₁⁻¹ * ·) := by
        ext g
        simp only [t, s, hh2, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (hg | ⟨k, hk, rfl⟩)
          · exact ⟨h₁ * g, Or.inr ⟨g, hg, rfl⟩, by group⟩
          · exact ⟨k, Or.inl hk, rfl⟩
        · rintro ⟨k, (hk | ⟨j, hj, rfl⟩), rfl⟩
          · exact Or.inr ⟨k, hk, rfl⟩
          · exact Or.inl (by simpa [inv_mul_cancel_left] using hj)
      rw [ht_eq, Finset.prod_image (fun _ _ _ _ h ↦ mul_left_cancel h)]
      refine Finset.prod_congr rfl fun g _ ↦ ?_
      have hV2 : V₂ (h₁⁻¹ * g) = U₂ g := by
        have hmem_iff : h₁⁻¹ * g ∈ s₂ ↔ g ∈ s₂.image (h₁ * ·) := by
          rw [Finset.mem_image]
          exact ⟨fun h ↦ ⟨h₁⁻¹ * g, h, by group⟩, fun ⟨k, hk, heq⟩ ↦ by
            have : k = h₁⁻¹ * g := by rw [← heq]; group
            rwa [← this]⟩
        simp only [V₂, U₂, hmem_iff]
      have hV1 : V₁ (h₁⁻¹ * g) = U₁ g := by
        have hmem_iff : h₁⁻¹ * g ∈ s₁.image (h₂ * ·) ↔ g ∈ s₁ := by
          rw [hh2, Finset.mem_image]
          exact ⟨fun ⟨k, hk, heq⟩ ↦ by
            have : k = g := mul_left_cancel heq
            rwa [← this], fun h ↦ ⟨g, h, rfl⟩⟩
        by_cases hg : g ∈ s₁
        · have hg' : h₁⁻¹ * g ∈ s₁.image (h₂ * ·) := hmem_iff.mpr hg
          simp only [V₁, U₁, hg, hg', ↓reduceIte]
          rw [hh2, inv_inv, mul_inv_cancel_left]
        · have hg' : h₁⁻¹ * g ∉ s₁.image (h₂ * ·) := fun h ↦ hg (hmem_iff.mp h)
          simp only [V₁, U₁, hg, hg', ↓reduceIte]
      rw [hV2, hV1]
      exact htr (U₁ g) (hU₁_mem g) (U₂ g) (hU₂_mem g)
    · have hh' : h₂ * h₁ ≠ 1 := fun h0 ↦ hh (by
        have : h₂ = h₁⁻¹ := eq_inv_of_mul_eq_one_left h0
        rw [this, mul_inv_cancel])
      change ⟪crossVacuum I, (siteProd s (fun g ↦ U₁ g * U₂ g))
          (lambdaCLM (h₁ * h₂) (crossVacuum I))⟫_ℂ =
        ⟪crossVacuum I, (siteProd t (fun g ↦ V₂ g * V₁ g))
          (lambdaCLM (h₂ * h₁) (crossVacuum I))⟫_ℂ
      simp only [siteProd_def]
      rw [inner_crossVacuum_noncommProd_piLeftCLM_lambdaCLM_of_ne_one _ _ hh,
        inner_crossVacuum_noncommProd_piLeftCLM_lambdaCLM_of_ne_one _ _ hh']
  -- Step 2: lift to the *-subalgebra spanned by monomials
  let W : Submodule ℂ (CrossH I →L[ℂ] CrossH I) := Submodule.span ℂ (bernoulliMonomials A)
  have hW_one : (1 : CrossH I →L[ℂ] CrossH I) ∈ W := by
    refine Submodule.subset_span ⟨∅, fun _ ↦ 1, 1, fun _ ↦ one_mem A, ?_⟩
    rw [siteProd_def, Finset.noncommProd_empty, lambdaCLM_one, one_mul]
  have hW_mul : ∀ X ∈ W, ∀ Y ∈ W, X * Y ∈ W := by
    intro X hX
    refine Submodule.span_induction (p := fun X _ ↦ ∀ Y ∈ W, X * Y ∈ W)
      (fun X hXm Y hY ↦ Submodule.span_induction (p := fun Y _ ↦ X * Y ∈ W)
        (fun Y hYm ↦ Submodule.subset_span (mul_mem_bernoulliMonomials A hXm hYm))
        (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
        (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact W.smul_mem c h1) hY)
      (fun Y _ ↦ by simp)
      (fun _ _ _ _ h1 h2 Y hY ↦ by rw [add_mul]; exact add_mem (h1 Y hY) (h2 Y hY))
      (fun c _ _ h1 Y hY ↦ by rw [smul_mul_assoc]; exact W.smul_mem c (h1 Y hY)) hX
  have hW_star : ∀ X ∈ W, star X ∈ W := by
    intro X hX
    refine Submodule.span_induction (p := fun X _ ↦ star X ∈ W)
      (fun X hXm ↦ Submodule.subset_span (star_mem_bernoulliMonomials A hXm))
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [star_add]; exact add_mem h1 h2)
      (fun c _ _ h1 ↦ by rw [star_smul]; exact W.smul_mem (star c) h1) hX
  let WS : StarSubalgebra ℂ (CrossH I →L[ℂ] CrossH I) :=
    { carrier := W
      add_mem' := fun {a b} ha hb ↦ W.add_mem ha hb
      zero_mem' := W.zero_mem
      one_mem' := hW_one
      mul_mem' := fun {a b} ha hb ↦ hW_mul a ha b hb
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact W.smul_mem c hW_one
      star_mem' := fun {a} ha ↦ hW_star a ha }
  have hgen_sub : bernoulliGen A ⊆ WS := by
    rintro T (⟨g, a, rfl⟩ | ⟨h, rfl⟩)
    · refine Submodule.subset_span ⟨{g}, fun _ ↦ a.1, 1, fun _ ↦ a.2, ?_⟩
      simp [siteProd_def]
    · refine Submodule.subset_span ⟨∅, fun _ ↦ 1, h, fun _ ↦ one_mem A, ?_⟩
      rw [siteProd_def, Finset.noncommProd_empty, one_mul]
  have hadj_le : StarAlgebra.adjoin ℂ (bernoulliGen A) ≤ WS :=
    StarAlgebra.adjoin_le hgen_sub
  have hW_tr : ∀ X ∈ W, ∀ Y ∈ W,
      ⟪crossVacuum I, (X * Y) (crossVacuum I)⟫_ℂ = ⟪crossVacuum I, (Y * X) (crossVacuum I)⟫_ℂ := by
    intro X hX
    refine Submodule.span_induction
      (p := fun X _ ↦ ∀ Y ∈ W,
        ⟪crossVacuum I, (X * Y) (crossVacuum I)⟫_ℂ = ⟪crossVacuum I, (Y * X) (crossVacuum I)⟫_ℂ)
      (fun X hXm Y hY ↦ Submodule.span_induction
        (p := fun Y _ ↦
          ⟪crossVacuum I, (X * Y) (crossVacuum I)⟫_ℂ = ⟪crossVacuum I, (Y * X) (crossVacuum I)⟫_ℂ)
        (fun Y hYm ↦ hmono X hXm Y hYm)
        (by simp)
        (fun Y₁ Y₂ _ _ h1 h2 ↦ by
          simp only [mul_add, add_mul, add_apply, inner_add_right, h1, h2])
        (fun c Y _ h1 ↦ by
          simp only [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_right, h1]) hY)
      (fun Y _ ↦ by simp)
      (fun X₁ X₂ _ _ h1 h2 Y hY ↦ by
        simp only [add_mul, mul_add, add_apply, inner_add_right, h1 Y hY, h2 Y hY])
      (fun c X _ h1 Y hY ↦ by
        simp only [smul_mul_assoc, mul_smul_comm, smul_apply, inner_smul_right, h1 Y hY]) hX
  -- Step 3: 2-vector SOT approximation from `StarAlgebra.adjoin ℂ (bernoulliGen A)`
  have hhalf (X : CrossH I →L[ℂ] CrossH I) (hX : X ∈ bernoulliFactor A)
      (Y : CrossH I →L[ℂ] CrossH I) (hY : Y ∈ W) :
      ⟪crossVacuum I, (X * Y) (crossVacuum I)⟫_ℂ = ⟪crossVacuum I, (Y * X) (crossVacuum I)⟫_ℂ := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    set M : ℝ := 1 + ‖(star Y) (crossVacuum I)‖
    have hM : 0 < M := by positivity
    have hx_adj : X ∈ VonNeumannAlgebra.adjoin (bernoulliGen A) :=
      bernoulliFactor_eq_adjoin A ▸ hX
    obtain ⟨T, hT, happrox⟩ := VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin
      hx_adj (fun b : Bool ↦ if b then Y (crossVacuum I) else crossVacuum I)
      (div_pos hε (mul_pos two_pos hM))
    have hT_W : T ∈ W := hadj_le hT
    have h1 : ‖(X - T) (Y (crossVacuum I))‖ < ε / (2 * M) := by
      simpa using happrox true
    have h2 : ‖(X - T) (crossVacuum I)‖ < ε / (2 * M) := by
      simpa using happrox false
    have heq : ⟪crossVacuum I, (X * Y) (crossVacuum I)⟫_ℂ -
        ⟪crossVacuum I, (Y * X) (crossVacuum I)⟫_ℂ =
        ⟪crossVacuum I, (X - T) (Y (crossVacuum I))⟫_ℂ -
          ⟪(star Y) (crossVacuum I), (X - T) (crossVacuum I)⟫_ℂ := by
      have hadj : ⟪crossVacuum I, (Y * X) (crossVacuum I)⟫_ℂ -
          ⟪crossVacuum I, (Y * T) (crossVacuum I)⟫_ℂ =
          ⟪(star Y) (crossVacuum I), (X - T) (crossVacuum I)⟫_ℂ := by
        have hYadj (v : CrossH I) : ⟪crossVacuum I, Y v⟫_ℂ = ⟪(star Y) (crossVacuum I), v⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        change ⟪crossVacuum I, Y (X (crossVacuum I))⟫_ℂ -
          ⟪crossVacuum I, Y (T (crossVacuum I))⟫_ℂ = _
        rw [hYadj, hYadj, ← inner_sub_right]; rfl
      have hTtr := hW_tr T hT_W Y hY
      have hXdiff : ⟪crossVacuum I, (X * Y) (crossVacuum I)⟫_ℂ -
          ⟪crossVacuum I, (T * Y) (crossVacuum I)⟫_ℂ =
          ⟪crossVacuum I, (X - T) (Y (crossVacuum I))⟫_ℂ := by
        rw [← inner_sub_right]; rfl
      linear_combination hXdiff - hadj + hTtr
    rw [heq]
    have hb1 : ‖⟪crossVacuum I, (X - T) (Y (crossVacuum I))⟫_ℂ‖ ≤
        ‖crossVacuum I‖ * ‖(X - T) (Y (crossVacuum I))‖ := norm_inner_le_norm _ _
    have hb2 : ‖⟪(star Y) (crossVacuum I), (X - T) (crossVacuum I)⟫_ℂ‖ ≤
        ‖(star Y) (crossVacuum I)‖ * ‖(X - T) (crossVacuum I)‖ := norm_inner_le_norm _ _
    rw [norm_crossVacuum, one_mul] at hb1
    calc ‖⟪crossVacuum I, (X - T) (Y (crossVacuum I))⟫_ℂ -
            ⟪(star Y) (crossVacuum I), (X - T) (crossVacuum I)⟫_ℂ‖
        ≤ ‖⟪crossVacuum I, (X - T) (Y (crossVacuum I))⟫_ℂ‖ +
            ‖⟪(star Y) (crossVacuum I), (X - T) (crossVacuum I)⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖(X - T) (Y (crossVacuum I))‖ +
            ‖(star Y) (crossVacuum I)‖ * ‖(X - T) (crossVacuum I)‖ := add_le_add hb1 hb2
      _ ≤ 1 * (ε / (2 * M)) + ‖(star Y) (crossVacuum I)‖ * (ε / (2 * M)) := by
            have hle1 : ‖(X - T) (Y (crossVacuum I))‖ ≤ 1 * (ε / (2 * M)) := by linarith
            have hle2 : ‖(star Y) (crossVacuum I)‖ * ‖(X - T) (crossVacuum I)‖ ≤
                ‖(star Y) (crossVacuum I)‖ * (ε / (2 * M)) :=
              mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
            exact add_le_add hle1 hle2
      _ = M * (ε / (2 * M)) := by dsimp [M]; ring
      _ = ε / 2 := by field_simp [hM.ne']
      _ ≤ ε := by linarith
  -- Repeat SOT approximation in the second variable
  rw [bernoulliTrace_apply, bernoulliTrace_apply, ← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  set M : ℝ := 1 + ‖(star x.1) (crossVacuum I)‖
  have hM : 0 < M := by positivity
  have hy_adj : y.1 ∈ VonNeumannAlgebra.adjoin (bernoulliGen A) :=
    bernoulliFactor_eq_adjoin A ▸ y.2
  obtain ⟨S, hS, happrox⟩ := VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin
    hy_adj (fun b : Bool ↦ if b then x.1 (crossVacuum I) else crossVacuum I)
    (div_pos hε (mul_pos two_pos hM))
  have hS_W : S ∈ W := hadj_le hS
  have h1 : ‖(y.1 - S) (x.1 (crossVacuum I))‖ < ε / (2 * M) := by simpa using happrox true
  have h2 : ‖(y.1 - S) (crossVacuum I)‖ < ε / (2 * M) := by simpa using happrox false
  have heq : ⟪crossVacuum I, (x.1 * y.1) (crossVacuum I)⟫_ℂ -
      ⟪crossVacuum I, (y.1 * x.1) (crossVacuum I)⟫_ℂ =
      ⟪(star x.1) (crossVacuum I), (y.1 - S) (crossVacuum I)⟫_ℂ -
        ⟪crossVacuum I, (y.1 - S) (x.1 (crossVacuum I))⟫_ℂ := by
    have hXadj (v : CrossH I) : ⟪crossVacuum I, x.1 v⟫_ℂ = ⟪(star x.1) (crossVacuum I), v⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hdiff1 : ⟪crossVacuum I, (x.1 * y.1) (crossVacuum I)⟫_ℂ -
        ⟪crossVacuum I, (x.1 * S) (crossVacuum I)⟫_ℂ =
        ⟪(star x.1) (crossVacuum I), (y.1 - S) (crossVacuum I)⟫_ℂ := by
      change ⟪crossVacuum I, x.1 (y.1 (crossVacuum I))⟫_ℂ -
        ⟪crossVacuum I, x.1 (S (crossVacuum I))⟫_ℂ = _
      rw [hXadj, hXadj, ← inner_sub_right]; rfl
    have hdiff2 : ⟪crossVacuum I, (y.1 * x.1) (crossVacuum I)⟫_ℂ -
        ⟪crossVacuum I, (S * x.1) (crossVacuum I)⟫_ℂ =
        ⟪crossVacuum I, (y.1 - S) (x.1 (crossVacuum I))⟫_ℂ := by
      rw [← inner_sub_right]; rfl
    have hhalfS := hhalf x.1 x.2 S hS_W
    linear_combination hdiff1 - hdiff2 + hhalfS
  change ‖⟪crossVacuum I, (x.1 * y.1) (crossVacuum I)⟫_ℂ -
    ⟪crossVacuum I, (y.1 * x.1) (crossVacuum I)⟫_ℂ‖ ≤ ε
  rw [heq]
  have hb1 : ‖⟪(star x.1) (crossVacuum I), (y.1 - S) (crossVacuum I)⟫_ℂ‖ ≤
      ‖(star x.1) (crossVacuum I)‖ * ‖(y.1 - S) (crossVacuum I)‖ := norm_inner_le_norm _ _
  have hb2 : ‖⟪crossVacuum I, (y.1 - S) (x.1 (crossVacuum I))⟫_ℂ‖ ≤
      ‖crossVacuum I‖ * ‖(y.1 - S) (x.1 (crossVacuum I))‖ := norm_inner_le_norm _ _
  rw [norm_crossVacuum, one_mul] at hb2
  calc ‖⟪(star x.1) (crossVacuum I), (y.1 - S) (crossVacuum I)⟫_ℂ -
          ⟪crossVacuum I, (y.1 - S) (x.1 (crossVacuum I))⟫_ℂ‖
      ≤ ‖⟪(star x.1) (crossVacuum I), (y.1 - S) (crossVacuum I)⟫_ℂ‖ +
          ‖⟪crossVacuum I, (y.1 - S) (x.1 (crossVacuum I))⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖(star x.1) (crossVacuum I)‖ * ‖(y.1 - S) (crossVacuum I)‖ +
          ‖(y.1 - S) (x.1 (crossVacuum I))‖ := add_le_add hb1 hb2
    _ ≤ ‖(star x.1) (crossVacuum I)‖ * (ε / (2 * M)) + 1 * (ε / (2 * M)) := by
          have hle1 : ‖(star x.1) (crossVacuum I)‖ * ‖(y.1 - S) (crossVacuum I)‖ ≤
              ‖(star x.1) (crossVacuum I)‖ * (ε / (2 * M)) :=
            mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
          have hle2 : ‖(y.1 - S) (x.1 (crossVacuum I))‖ ≤ 1 * (ε / (2 * M)) := by linarith
          exact add_le_add hle1 hle2
    _ = M * (ε / (2 * M)) := by dsimp [M]; ring
    _ = ε / 2 := by field_simp [hM.ne']
    _ ≤ ε := by linarith

end BernoulliTrace

/-! ### Section 2: Type II₁ Factor Verification for `bernoulliFactor A` -/

section TypeII1

variable {I : Type*}

/-- Dimension function on `bernoulliFactor A` induced by `bernoulliTrace A`. -/
noncomputable def bernoulliDim (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    bernoulliFactor A → ℝ≥0∞ :=
  fun x ↦ ENNReal.ofReal (bernoulliTrace A x).re

/-- A faithful tracial state on a von Neumann algebra induces a dimension function. -/
private lemma isDimensionFunction_bernoulliDim [DecidableEq I]
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (hcyc : A.commutant.IsCyclicVector (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1))
    (htr : (bernoulliTrace A).IsTracialState) :
    StarProjection.IsDimensionFunction (bernoulliDim A) := by
  have hfaith := isFaithful_bernoulliTrace A hcyc
  have hnonneg_re : ∀ p : bernoulliFactor A, IsStarProjection p →
      0 ≤ (bernoulliTrace A p).re ∧ (bernoulliTrace A p).im = 0 := by
    intro p hp
    have hpos : 0 ≤ p := by
      change (0 : CrossH I →L[ℂ] CrossH I) ≤ p.1
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
      have hsp : star p.1 = p.1 := congrArg Subtype.val hp.isSelfAdjoint.star_eq
      have hp1 : p.1 * p.1 = p.1 := congrArg Subtype.val hp.1
      exact ⟨p.1, by rw [hsp, hp1]⟩
    have hc : 0 ≤ bernoulliTrace A p := (bernoulliTrace A).map_nonneg hpos
    exact ⟨(Complex.nonneg_iff.mp hc).1, (Complex.nonneg_iff.mp hc).2.symm⟩
  refine ⟨by simp [bernoulliDim], ?_, ?_, ?_⟩
  · intro p hp hp0
    have hne : bernoulliTrace A p ≠ 0 := fun h0 ↦
      hp0 (hfaith p (by rw [hp.isSelfAdjoint.star_eq, hp.1]; exact h0))
    obtain ⟨hre, him⟩ := hnonneg_re p hp
    have hre_pos : 0 < (bernoulliTrace A p).re := lt_of_le_of_ne hre fun h0 ↦
      hne (Complex.ext h0.symm him)
    exact ENNReal.ofReal_pos.mpr hre_pos
  · intro p q hp hq _
    simp only [bernoulliDim, map_add, Complex.add_re]
    exact ENNReal.ofReal_add (hnonneg_re p hp).1 (hnonneg_re q hq).1
  · rintro p q _ _ ⟨v, rfl, rfl⟩
    simp only [bernoulliDim, htr.map_mul_comm (star v) v]

/-- Auxiliary lemma: `FreeGroup.of 0 ^ m ≠ FreeGroup.of 0 ^ n` for distinct `m, n : ℕ`. -/
private lemma freeGroupTwo_of_zero_pow_injective :
    Function.Injective (fun n : ℕ ↦ FreeGroup.of (0 : Fin 2) ^ n) := by
  intro m n hmn
  have hlift := congrArg (FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) hmn
  simp only [map_pow, FreeGroup.lift_apply_of] at hlift
  rw [show Multiplicative.ofAdd (1 : ℤ) ^ m = Multiplicative.ofAdd (m : ℤ) by
      rw [← ofAdd_nsmul]; simp,
    show Multiplicative.ofAdd (1 : ℤ) ^ n = Multiplicative.ofAdd (n : ℤ) by
      rw [← ofAdd_nsmul]; simp] at hlift
  exact Int.ofNat.inj (Multiplicative.ofAdd.injective hlift)

/-- Pairwise orthogonal projections `e n ∈ bernoulliFactor A` of trace `2^{-(n+1)}`. -/
private lemma exists_dyadic_projections_bernoulli [DecidableEq I]
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (e₀ : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
    (he₀_mem : e₀ ∈ A) (he₀_proj : IsStarProjection e₀)
    (he₀_tr : ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
      e₀ (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ = (2 : ℂ)⁻¹) :
    ∃ e : ℕ → bernoulliFactor A,
      (∀ n, IsStarProjection (e n)) ∧
      (∀ {m n}, m ≠ n → (e m).1 * (e n).1 = 0) ∧
      (∀ n, bernoulliTrace A (e n) = ((2 : ℂ)⁻¹ ^ (n + 1))) := by
  classical
  let gpow : ℕ → FreeGroup (Fin 2) := fun n ↦ FreeGroup.of (0 : Fin 2) ^ n
  let q : ℕ → bernoulliFactor A := fun n ↦
    ⟨piLeftCLM (gpow n) e₀, piLeftCLM_mem_bernoulliFactor A (gpow n) he₀_mem⟩
  have hq_comm {m n : ℕ} : Commute (q m) (q n) := by
    by_cases hmn : m = n
    · subst hmn; rfl
    · exact Subtype.ext (commute_piLeftCLM_of_ne
        (fun h ↦ hmn (freeGroupTwo_of_zero_pow_injective h)) e₀ e₀)
  have h1mq_comm (n : ℕ) : (Finset.range n : Set ℕ).Pairwise
      (Function.onFun Commute (fun j : ℕ ↦ 1 - q j)) :=
    fun j₁ _ j₂ _ _ ↦ (Commute.one_right _).sub_right
      ((Commute.one_left _).sub_left (hq_comm (m := j₁) (n := j₂)))
  let e : ℕ → bernoulliFactor A := fun n ↦
    ((Finset.range n).noncommProd (fun j ↦ 1 - q j) (h1mq_comm n)) * q n
  have he_eq_siteProd (n : ℕ) :
      (e n).1 = siteProd (I := I) ((Finset.range (n + 1)).image gpow)
        (fun g ↦ if g = gpow n then e₀ else 1 - e₀) := by
    have hprod_val : ∀ k : ℕ,
        (((Finset.range k).noncommProd (fun j ↦ 1 - q j) (h1mq_comm k)).1 :
          CrossH I →L[ℂ] CrossH I) =
        siteProd (I := I) ((Finset.range k).image gpow) (fun _ ↦ 1 - e₀) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.noncommProd_empty, Finset.image_empty]
        rw [siteProd_def, Finset.noncommProd_empty]; rfl
      | succ k ih =>
        have hstep : (Finset.range (k + 1)).noncommProd (fun j ↦ 1 - q j) (h1mq_comm (k + 1)) =
            (1 - q k) * (Finset.range k).noncommProd (fun j ↦ 1 - q j) (h1mq_comm k) := by
          have hreq : Finset.range (k + 1) = insert k (Finset.range k) := Finset.range_add_one
          have hpair : ((insert k (Finset.range k) : Finset ℕ) : Set ℕ).Pairwise
              (Function.onFun Commute (fun j : ℕ ↦ 1 - q j)) := by
            rw [← hreq]; exact h1mq_comm (k + 1)
          calc (Finset.range (k + 1)).noncommProd (fun j ↦ 1 - q j) (h1mq_comm (k + 1))
              = (insert k (Finset.range k)).noncommProd (fun j ↦ 1 - q j) hpair :=
                  Finset.noncommProd_congr hreq (fun _ _ ↦ rfl) _
            _ = (1 - q k) * (Finset.range k).noncommProd (fun j ↦ 1 - q j) (h1mq_comm k) :=
                  Finset.noncommProd_insert_of_notMem _ k _ _ Finset.notMem_range_self
        rw [hstep]
        have hnot : gpow k ∉ (Finset.range k).image gpow := by
          rw [Finset.mem_image]; rintro ⟨j, hj, heq⟩
          have := freeGroupTwo_of_zero_pow_injective heq
          rw [Finset.mem_range] at hj; omega
        rw [Finset.range_add_one, Finset.image_insert]
        have hsite : siteProd (I := I) (insert (gpow k) ((Finset.range k).image gpow))
            (fun _ ↦ 1 - e₀) =
            piLeftCLM (gpow k) (1 - e₀) *
              siteProd (I := I) ((Finset.range k).image gpow) (fun _ ↦ 1 - e₀) := by
          rw [siteProd_def, siteProd_def]
          exact Finset.noncommProd_insert_of_notMem _ (gpow k) _ _ hnot
        rw [hsite, ← ih]
        change (1 - piLeftCLM (gpow k) e₀) * _ = piLeftCLM (gpow k) (1 - e₀) * _
        congr 1
        rw [sub_eq_add_neg, sub_eq_add_neg, piLeftCLM_add, piLeftCLM_one,
          ← neg_one_smul ℂ e₀, piLeftCLM_smul, neg_one_smul]
    have hnot : gpow n ∉ (Finset.range n).image gpow := by
      rw [Finset.mem_image]; rintro ⟨j, hj, heq⟩
      have := freeGroupTwo_of_zero_pow_injective heq
      rw [Finset.mem_range] at hj; omega
    have hsite_ins : siteProd (I := I) ((Finset.range (n + 1)).image gpow)
        (fun g ↦ if g = gpow n then e₀ else 1 - e₀) =
        piLeftCLM (gpow n) e₀ *
          siteProd (I := I) ((Finset.range n).image gpow) (fun _ ↦ 1 - e₀) := by
      rw [Finset.range_add_one, Finset.image_insert]
      have h1 : siteProd (I := I) (insert (gpow n) ((Finset.range n).image gpow))
          (fun g ↦ if g = gpow n then e₀ else 1 - e₀) =
          piLeftCLM (gpow n) e₀ *
            siteProd (I := I) ((Finset.range n).image gpow)
              (fun g ↦ if g = gpow n then e₀ else 1 - e₀) := by
        rw [siteProd_def, siteProd_def]
        rw [Finset.noncommProd_insert_of_notMem _ (gpow n) _ _ hnot]; simp
      rw [h1]; congr 1
      refine siteProd_congr fun g hg ↦ ?_
      have hne : g ≠ gpow n := fun heq ↦ hnot (by rwa [← heq])
      simp [hne]
    have hcomm_n : siteProd (I := I) ((Finset.range n).image gpow) (fun _ ↦ 1 - e₀) *
        piLeftCLM (gpow n) e₀ =
        piLeftCLM (gpow n) e₀ *
          siteProd (I := I) ((Finset.range n).image gpow) (fun _ ↦ 1 - e₀) := by
      simp only [siteProd_def]
      exact (Finset.noncommProd_commute ((Finset.range n).image gpow)
        (fun g ↦ piLeftCLM (I := I) g (1 - e₀)) _ (piLeftCLM (gpow n) e₀) fun g hg ↦
          commute_piLeftCLM_of_ne (g₁ := gpow n) (g₂ := g)
            (fun heq ↦ hnot (heq ▸ hg)) e₀ (1 - e₀)).symm
    change (((Finset.range n).noncommProd (fun j ↦ 1 - q j) _).1) * (q n).1 = _
    rw [hprod_val n, hsite_ins, hcomm_n]
  have he_proj (n : ℕ) : IsStarProjection (e n) := by
    have h1me₀ : IsStarProjection (1 - e₀) := by
      refine ⟨?_, ?_⟩
      · calc (1 - e₀) * (1 - e₀) = 1 - e₀ - e₀ + e₀ * e₀ := by noncomm_ring
          _ = 1 - e₀ := by rw [he₀_proj.1]; abel
      · rw [IsSelfAdjoint, star_sub, star_one, he₀_proj.2.star_eq]
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change (e n).1 * (e n).1 = (e n).1
      rw [he_eq_siteProd n, siteProd_mul]
      refine siteProd_congr fun g _ ↦ ?_
      split_ifs
      · exact he₀_proj.1
      · exact h1me₀.1
    · change star (e n).1 = (e n).1
      rw [he_eq_siteProd n, star_siteProd]
      refine siteProd_congr fun g _ ↦ ?_
      split_ifs
      · exact he₀_proj.2.star_eq
      · exact h1me₀.2.star_eq
  have he_orth {m n : ℕ} (hmn : m ≠ n) : (e m).1 * (e n).1 = 0 := by
    wlog hlt : m < n generalizing m n
    · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
      have h0 := this hmn.symm hgt
      have hst := congrArg star h0
      have hsm : star (e m).1 = (e m).1 := congrArg Subtype.val (he_proj m).2.star_eq
      have hsn : star (e n).1 = (e n).1 := congrArg Subtype.val (he_proj n).2.star_eq
      rw [star_mul, star_zero, hsm, hsn] at hst
      exact hst
    have hm_mem : gpow m ∈ (Finset.range (n + 1)).image gpow :=
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
    have hsub : (Finset.range (m + 1)).image gpow ⊆ (Finset.range (n + 1)).image gpow :=
      Finset.image_subset_image (Finset.range_mono (by omega))
    let T_m : FreeGroup (Fin 2) → _ := fun g ↦
      if g ∈ (Finset.range (m + 1)).image gpow then
        (if g = gpow m then e₀ else 1 - e₀)
      else 1
    let T_n : FreeGroup (Fin 2) → _ := fun g ↦ if g = gpow n then e₀ else 1 - e₀
    have hem : (e m).1 = siteProd (I := I) ((Finset.range (n + 1)).image gpow) T_m := by
      rw [he_eq_siteProd m]
      rw [siteProd_congr (T₂ := T_m) (fun g hg ↦ by simp only [T_m, hg, ↓reduceIte])]
      exact siteProd_subset hsub T_m (fun g _ hns ↦ by simp only [T_m, hns, ↓reduceIte])
    rw [hem, he_eq_siteProd n, siteProd_mul]
    have hzero_at_m : T_m (gpow m) * T_n (gpow m) = 0 := by
      have hne_g : gpow m ≠ gpow n := fun h ↦ hmn (freeGroupTwo_of_zero_pow_injective h)
      have hm_in_m : gpow m ∈ (Finset.range (m + 1)).image gpow :=
        Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
      simp only [T_m, T_n, hm_in_m, ↓reduceIte, hne_g]
      calc e₀ * (1 - e₀) = e₀ - e₀ * e₀ := by noncomm_ring
        _ = 0 := by rw [he₀_proj.1, sub_self]
    have hins := Finset.insert_erase hm_mem
    have hnot := Finset.notMem_erase (gpow m) ((Finset.range (n + 1)).image gpow)
    have hsplit : siteProd (I := I) ((Finset.range (n + 1)).image gpow) (fun g ↦ T_m g * T_n g) =
        piLeftCLM (gpow m) (T_m (gpow m) * T_n (gpow m)) *
          siteProd (I := I) (((Finset.range (n + 1)).image gpow).erase (gpow m))
            (fun g ↦ T_m g * T_n g) := by
      have h0 : siteProd (I := I)
          (insert (gpow m) (((Finset.range (n + 1)).image gpow).erase (gpow m)))
          (fun g ↦ T_m g * T_n g) =
          piLeftCLM (gpow m) (T_m (gpow m) * T_n (gpow m)) *
            siteProd (I := I) (((Finset.range (n + 1)).image gpow).erase (gpow m))
              (fun g ↦ T_m g * T_n g) := by
        rw [siteProd_def, siteProd_def]
        exact Finset.noncommProd_insert_of_notMem _ (gpow m) _ _ hnot
      rwa [hins] at h0
    change siteProd (I := I) ((Finset.range (n + 1)).image gpow) (fun g ↦ T_m g * T_n g) = 0
    rw [hsplit, hzero_at_m]
    have hpi0 : piLeftCLM (I := I) (gpow m) 0 = 0 := by
      have := piLeftCLM_smul (I := I) (gpow m) (0 : ℂ) (0 : _)
      simpa using this
    rw [hpi0, zero_mul]
  have he_trace (n : ℕ) : bernoulliTrace A (e n) = ((2 : ℂ)⁻¹ ^ (n + 1)) := by
    rw [bernoulliTrace_apply, he_eq_siteProd n, siteProd_def,
      inner_crossVacuum_noncommProd_piLeftCLM]
    have hval : ∀ g ∈ (Finset.range (n + 1)).image gpow,
        ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
          (if g = gpow n then e₀ else 1 - e₀)
            (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ = (2 : ℂ)⁻¹ := by
      intro g _
      split_ifs
      · exact he₀_tr
      · rw [sub_apply, one_apply_eq_self, inner_sub_right,
          inner_self_eq_norm_sq_to_K, lp.norm_single (by norm_num), norm_one, he₀_tr]
        norm_num
    rw [Finset.prod_congr rfl hval, Finset.prod_const,
      Finset.card_image_of_injective _ freeGroupTwo_of_zero_pow_injective, Finset.card_range]
  exact ⟨e, he_proj, he_orth, he_trace⟩

/-- From pairwise orthogonal projections `e n ∈ bernoulliFactor A` of trace `2^{-(n+1)}` and a
binary expansion `b` of `t`, form the orthogonal projection onto `⋁_{b n} ran(e n)` of trace `t`. -/
private lemma exists_proj_of_dyadic_series
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (e : ℕ → bernoulliFactor A)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ {m n}, m ≠ n → (e m).1 * (e n).1 = 0)
    (he_trace : ∀ n, bernoulliTrace A (e n) = ((2 : ℂ)⁻¹ ^ (n + 1)))
    (b : ℕ → Bool) {t : ℝ}
    (hb : HasSum (fun n : ℕ ↦ if b n then ((2 : ℝ)⁻¹ ^ (n + 1)) else 0) t) :
    ∃ p : bernoulliFactor A, IsStarProjection p ∧ (bernoulliTrace A p).re = t := by
  let V₀ : Submodule ℂ (CrossH I) :=
    ⨆ n : {n : ℕ // b n = true}, LinearMap.range (e n.1).1.toLinearMap
  let V : Submodule ℂ (CrossH I) := V₀.topologicalClosure
  have hVclosed : IsClosed (V : Set (CrossH I)) := V₀.isClosed_topologicalClosure
  have _ : CompleteSpace V := hVclosed.completeSpace_coe
  let PV : CrossH I →L[ℂ] CrossH I := V.starProjection
  have hPV_proj : IsStarProjection PV := by
    refine ⟨?_, ?_⟩
    · exact ContinuousLinearMap.ext fun ξ ↦
        V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem ξ)
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      exact ((ContinuousLinearMap.eq_adjoint_iff PV PV).mpr fun x y ↦ by
        have h1 := V.starProjection_inner_eq_zero y (PV x) (V.starProjection_apply_mem x)
        have h2 := V.starProjection_inner_eq_zero x (PV y) (V.starProjection_apply_mem y)
        rw [inner_sub_left, sub_eq_zero] at h1 h2
        rw [← inner_conj_symm (PV x) y, h1, inner_conj_symm, h2]).symm
  have hcomm_inv : ∀ R ∈ (bernoulliFactor A).commutant, ∀ v ∈ V, R v ∈ V := by
    intro R hR
    have hR_sub : ∀ (n : {n : ℕ // b n = true}),
        ∀ v ∈ LinearMap.range (e n.1).1.toLinearMap, R v ∈ V := by
      rintro n _ ⟨w, rfl⟩
      have hcomm : R * (e n.1).1 = (e n.1).1 * R :=
        (VonNeumannAlgebra.mem_commutant_iff.mp hR (e n.1).1 (e n.1).2).symm
      have hRw : R ((e n.1).1 w) = (e n.1).1 (R w) :=
        congrArg (fun T : CrossH I →L[ℂ] CrossH I ↦ T w) hcomm
      change R ((e n.1).1 w) ∈ V
      rw [hRw]
      exact Submodule.le_topologicalClosure V₀ (Submodule.mem_iSup_of_mem n ⟨R w, rfl⟩)
    have hsup : Submodule.map R.toLinearMap V₀ ≤ V := by
      rw [Submodule.map_le_iff_le_comap, iSup_le_iff]
      intro n v hv; exact hR_sub n v hv
    intro v hv
    have hmem : R v ∈ closure (R '' (V₀ : Set (CrossH I))) :=
      image_closure_subset_closure_image R.continuous ⟨v, hv, rfl⟩
    have hsub : R '' (V₀ : Set (CrossH I)) ⊆ (V : Set (CrossH I)) := by
      rintro _ ⟨w, hw, rfl⟩; exact hsup ⟨w, hw, rfl⟩
    exact (closure_minimal hsub hVclosed) hmem
  have hPV_mem : PV ∈ bernoulliFactor A := by
    rw [← VonNeumannAlgebra.commutant_commutant (bernoulliFactor A),
      VonNeumannAlgebra.mem_commutant_iff]
    intro R hR
    have hPV_R_PV : PV * R * PV = R * PV :=
      ContinuousLinearMap.ext fun ξ ↦
        V.starProjection_eq_self_iff.mpr (hcomm_inv R hR _ (V.starProjection_apply_mem ξ))
    have hPV_Rstar_PV : PV * (star R) * PV = (star R) * PV :=
      ContinuousLinearMap.ext fun ξ ↦
        V.starProjection_eq_self_iff.mpr
          (hcomm_inv (star R) (star_mem hR) _ (V.starProjection_apply_mem ξ))
    have hPV_R : PV * R = PV * R * PV := by
      have := congrArg star hPV_Rstar_PV
      simp only [star_mul, star_star, hPV_proj.2.star_eq, mul_assoc] at this
      exact this.symm
    exact (hPV_R.trans hPV_R_PV).symm
  have hen_mem (n : ℕ) (hbn : b n = true) (ξ : CrossH I) : (e n).1 ξ ∈ V :=
    Submodule.le_topologicalClosure V₀ (Submodule.mem_iSup_of_mem ⟨n, hbn⟩ ⟨ξ, rfl⟩)
  let f : ℕ → CrossH I := fun n ↦ if b n then (e n).1 (crossVacuum I) else 0
  have hf_orth : Pairwise fun m n ↦ ⟪f m, f n⟫_ℂ = 0 := by
    intro m n hmn
    dsimp [f]; split_ifs
    · have hsm : star (e m).1 = (e m).1 := congrArg Subtype.val (he_proj m).2.star_eq
      calc ⟪(e m).1 (crossVacuum I), (e n).1 (crossVacuum I)⟫_ℂ
          = ⟪crossVacuum I, (star (e m).1 * (e n).1) (crossVacuum I)⟫_ℂ := by
              change ⟪(e m).1 (crossVacuum I), (e n).1 (crossVacuum I)⟫_ℂ =
                ⟪crossVacuum I, ContinuousLinearMap.adjoint (e m).1 ((e n).1 (crossVacuum I))⟫_ℂ
              rw [ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪crossVacuum I, ((e m).1 * (e n).1) (crossVacuum I)⟫_ℂ := by rw [hsm]
        _ = 0 := by rw [he_orth hmn, zero_apply, inner_zero_right]
    · simp
    · simp
    · simp
  have hf_norm_sq (n : ℕ) :
      ‖f n‖ ^ 2 = if b n then ((2 : ℝ)⁻¹ ^ (n + 1)) else 0 := by
    dsimp [f]; split_ifs
    · have h1 : ((‖(e n).1 (crossVacuum I)‖ ^ 2 : ℝ) : ℂ) = bernoulliTrace A (e n) := by
        rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
          bernoulliTrace_apply]
        have hstar : star (e n).1 = (e n).1 := congrArg Subtype.val (he_proj n).2.star_eq
        have hidem : (e n).1 * (e n).1 = (e n).1 := congrArg Subtype.val (he_proj n).1
        calc ⟪(e n).1 (crossVacuum I), (e n).1 (crossVacuum I)⟫_ℂ
            = ⟪crossVacuum I, ((star (e n).1) * (e n).1) (crossVacuum I)⟫_ℂ := by
                change ⟪(e n).1 (crossVacuum I), (e n).1 (crossVacuum I)⟫_ℂ =
                  ⟪crossVacuum I, ContinuousLinearMap.adjoint (e n).1 ((e n).1 (crossVacuum I))⟫_ℂ
                rw [ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪crossVacuum I, (e n).1 (crossVacuum I)⟫_ℂ := by rw [hstar, hidem]
      rw [he_trace n] at h1
      have h1' : (((‖(e n).1 (crossVacuum I)‖ ^ 2 : ℝ) : ℂ)) =
          ((((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ)) := by
        rw [h1]; push_cast; rfl
      exact Complex.ofReal_injective h1'
    · simp
  have hf_sum : HasSum f (PV (crossVacuum I)) := by
    have hsumm_sq : Summable (fun n ↦ ‖f n‖ ^ 2) := by
      simpa [hf_norm_sq] using hb.summable
    let S : ℕ → CrossH I := fun N ↦ ∑ n ∈ Finset.range N, f n
    have hS_orth_norm (M N : ℕ) (hMN : M ≤ N) :
        ‖S N - S M‖ ^ 2 = ∑ n ∈ Finset.Ico M N, ‖f n‖ ^ 2 := by
      have hsub : S N - S M = ∑ n ∈ Finset.Ico M N, f n := by
        dsimp [S]
        rw [← Finset.sum_range_add_sum_Ico f hMN, add_sub_cancel_left]
      rw [hsub]
      have h_ip : ((‖∑ n ∈ Finset.Ico M N, f n‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ Finset.Ico M N, ((‖f n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
          sum_inner]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [inner_sum, Finset.sum_eq_single m]
        · rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        · intro k _ hkm; exact hf_orth (Ne.symm hkm)
        · intro hnm; exact absurd hm hnm
      exact_mod_cast h_ip
    have hCauchy : CauchySeq S := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htend : Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ‖f n‖ ^ 2) Filter.atTop
          (nhds (∑' n, ‖f n‖ ^ 2)) := hsumm_sq.hasSum.tendsto_sum_nat
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      wlog hle : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hle)
      rw [dist_eq_norm, norm_sub_rev]
      have hdist_sq : ‖S n - S m‖ ^ 2 < ε ^ 2 := by
        rw [hS_orth_norm m n hle]
        have hdiff := hN₀ n hn m hm
        rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico (fun k ↦ ‖f k‖ ^ 2) hle,
          add_sub_cancel_left,
          abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at hdiff
        exact hdiff
      nlinarith [norm_nonneg (S n - S m), hε]
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hv_mem : v ∈ V := by
      refine hVclosed.mem_of_tendsto hv (Filter.Eventually.of_forall fun N ↦ ?_)
      refine Submodule.sum_mem V fun n _ ↦ ?_
      dsimp [f]; split_ifs with hbn
      · exact hen_mem n hbn (crossVacuum I)
      · exact zero_mem V
    have hdiff_orth : crossVacuum I - v ∈ Vᗮ := by
      have hgen_orth : ∀ n : {n : ℕ // b n = true}, ∀ w : CrossH I,
          ⟪(e n.1).1 w, crossVacuum I - v⟫_ℂ = 0 := by
        intro ⟨n, hbn⟩ w
        have hseq : Filter.Tendsto (fun N ↦ ⟪(e n).1 w, crossVacuum I - S N⟫_ℂ) Filter.atTop
            (nhds ⟪(e n).1 w, crossVacuum I - v⟫_ℂ) :=
          tendsto_const_nhds.inner (tendsto_const_nhds.sub hv)
        have hev : ∀ N, n < N → ⟪(e n).1 w, crossVacuum I - S N⟫_ℂ = 0 := by
          intro N hN
          rw [inner_sub_right, inner_sum]
          have hsn : star (e n).1 = (e n).1 := congrArg Subtype.val (he_proj n).2.star_eq
          have hid : (e n).1 * (e n).1 = (e n).1 := congrArg Subtype.val (he_proj n).1
          have hsum_eq : ∑ k ∈ Finset.range N, ⟪(e n).1 w, f k⟫_ℂ =
              ⟪(e n).1 w, (e n).1 (crossVacuum I)⟫_ℂ := by
            rw [Finset.sum_eq_single n]
            · simp [f, hbn]
            · intro k _ hkn
              dsimp [f]; split_ifs
              · calc ⟪(e n).1 w, (e k).1 (crossVacuum I)⟫_ℂ
                    = ⟪w, (star (e n).1 * (e k).1) (crossVacuum I)⟫_ℂ := by
                        change ⟪(e n).1 w, (e k).1 (crossVacuum I)⟫_ℂ =
                          ⟪w, ContinuousLinearMap.adjoint (e n).1 ((e k).1 (crossVacuum I))⟫_ℂ
                        rw [ContinuousLinearMap.adjoint_inner_right]
                  _ = ⟪w, ((e n).1 * (e k).1) (crossVacuum I)⟫_ℂ := by rw [hsn]
                  _ = 0 := by rw [he_orth hkn.symm, zero_apply, inner_zero_right]
              · simp
            · intro hnot; exact absurd (Finset.mem_range.mpr hN) hnot
          rw [hsum_eq]
          have hproj_eq : ⟪(e n).1 w, (e n).1 (crossVacuum I)⟫_ℂ =
              ⟪(e n).1 w, crossVacuum I⟫_ℂ := by
            calc ⟪(e n).1 w, (e n).1 (crossVacuum I)⟫_ℂ
                = ⟪(star (e n).1 * (e n).1) w, crossVacuum I⟫_ℂ := by
                    change ⟪(e n).1 w, (e n).1 (crossVacuum I)⟫_ℂ =
                      ⟪ContinuousLinearMap.adjoint (e n).1 ((e n).1 w), crossVacuum I⟫_ℂ
                    rw [ContinuousLinearMap.adjoint_inner_left]
              _ = ⟪(e n).1 w, crossVacuum I⟫_ℂ := by rw [hsn, hid]
          rw [hproj_eq, sub_self]
        have hzero : Filter.Tendsto (fun N ↦ ⟪(e n).1 w, crossVacuum I - S N⟫_ℂ)
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n + 1, fun N hN ↦
            (hev N (by omega)).symm⟩)
        exact tendsto_nhds_unique hseq hzero
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hsub : V₀ ≤ (Submodule.span ℂ ({crossVacuum I - v} : Set (CrossH I)))ᗮ := by
        rw [iSup_le_iff]
        rintro n _ ⟨w, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_zero_symm]
        exact hgen_orth n w
      have hle : V ≤ (Submodule.span ℂ ({crossVacuum I - v} : Set (CrossH I)))ᗮ :=
        Submodule.topologicalClosure_minimal V₀ hsub (Submodule.isClosed_orthogonal _)
      exact inner_eq_zero_symm.mp
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu))
    have hv_eq : v = PV (crossVacuum I) := by
      have h1 := V.starProjection_eq_self_iff.mpr hv_mem
      have h2 : PV (crossVacuum I - v) = 0 := V.starProjection_apply_eq_zero_iff.mpr hdiff_orth
      rw [map_sub, sub_eq_zero] at h2
      exact h1.symm.trans h2.symm
    rw [← hv_eq, HasSum, Metric.tendsto_nhds]
    intro ε hε
    have htend_sq : Filter.Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, ‖f n‖ ^ 2) Filter.atTop
        (nhds (∑' n, ‖f n‖ ^ 2)) := hsumm_sq.hasSum
    have hNorm_v : ‖v‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
      have h1 : Filter.Tendsto (fun N ↦ ‖S N‖ ^ 2) Filter.atTop (nhds (‖v‖ ^ 2)) :=
        (hv.norm).pow 2
      have h2 : ∀ N, ‖S N‖ ^ 2 = ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 := fun N ↦ by
        simpa [S] using hS_orth_norm 0 N (Nat.zero_le N)
      have h3 : Filter.Tendsto (fun N ↦ ‖S N‖ ^ 2) Filter.atTop (nhds (∑' n, ‖f n‖ ^ 2)) := by
        simp_rw [h2]; exact hsumm_sq.hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique h1 h3
    have hinner_fn (k : ℕ) : ⟪f k, v⟫_ℂ = ((‖f k‖ ^ 2 : ℝ) : ℂ) := by
      have hseq : Filter.Tendsto (fun N ↦ ⟪f k, S N⟫_ℂ) Filter.atTop (nhds ⟪f k, v⟫_ℂ) :=
        tendsto_const_nhds.inner hv
      have hev : ∀ N, k < N → ⟪f k, S N⟫_ℂ = ((‖f k‖ ^ 2 : ℝ) : ℂ) := by
        intro N hN
        dsimp [S]
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        · intro j _ hjk; exact hf_orth (Ne.symm hjk)
        · intro hnot; exact absurd (Finset.mem_range.mpr hN) hnot
      have hconst : Filter.Tendsto (fun N ↦ ⟪f k, S N⟫_ℂ) Filter.atTop
          (nhds ((‖f k‖ ^ 2 : ℝ) : ℂ)) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦
          (hev N (by omega)).symm⟩)
      exact tendsto_nhds_unique hseq hconst
    have hdist_s (s : Finset ℕ) :
        ‖(∑ n ∈ s, f n) - v‖ ^ 2 = (∑' n, ‖f n‖ ^ 2) - ∑ n ∈ s, ‖f n‖ ^ 2 := by
      have hsum_sq : ((‖∑ n ∈ s, f n‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ s, ((‖f n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
          sum_inner]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [inner_sum, Finset.sum_eq_single m]
        · rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        · intro k _ hkm; exact hf_orth (Ne.symm hkm)
        · intro hnm; exact absurd hm hnm
      have hsum_sq_r : ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by exact_mod_cast hsum_sq
      have hip : ⟪∑ n ∈ s, f n, v⟫_ℂ = ∑ n ∈ s, ((‖f n‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ hinner_fn k
      have hre : RCLike.re ⟪∑ n ∈ s, f n, v⟫_ℂ = ∑ n ∈ s, ‖f n‖ ^ 2 := by
        rw [hip]; simp only [RCLike.re_to_complex, map_sum, Complex.ofReal_re]
      rw [norm_sub_sq (𝕜 := ℂ), hsum_sq_r, hNorm_v, hre]; ring
    have hev := (Metric.tendsto_nhds.mp htend_sq) (ε ^ 2) (sq_pos_of_pos hε)
    refine hev.mono fun s hs ↦ ?_
    rw [dist_eq_norm]
    have hsq : ‖(∑ n ∈ s, f n) - v‖ ^ 2 < ε ^ 2 := by
      rw [hdist_s s]
      rw [Real.dist_eq, abs_sub_comm] at hs
      exact lt_of_le_of_lt (le_abs_self _) hs
    nlinarith [norm_nonneg ((∑ n ∈ s, f n) - v), hε]
  refine ⟨⟨PV, hPV_mem⟩, ⟨Subtype.ext hPV_proj.1, Subtype.ext hPV_proj.2⟩, ?_⟩
  have hsum_ip : HasSum (fun n ↦ ⟪crossVacuum I, f n⟫_ℂ)
      ⟪crossVacuum I, PV (crossVacuum I)⟫_ℂ :=
    hf_sum.map (innerSL ℂ (crossVacuum I)) (innerSL ℂ (crossVacuum I)).continuous
  have hterm (n : ℕ) : (⟪crossVacuum I, f n⟫_ℂ).re =
      if b n then ((2 : ℝ)⁻¹ ^ (n + 1)) else 0 := by
    dsimp [f]; split_ifs
    · have htr := he_trace n
      rw [bernoulliTrace_apply] at htr
      have htr' : ⟪crossVacuum I, (e n).1 (crossVacuum I)⟫_ℂ =
          ((((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ)) := by
        rw [htr]; push_cast; rfl
      rw [htr', Complex.ofReal_re]
    · simp
  have hsum_re : HasSum (fun n ↦ (⟪crossVacuum I, f n⟫_ℂ).re)
      (⟪crossVacuum I, PV (crossVacuum I)⟫_ℂ).re :=
    hsum_ip.map Complex.reCLM Complex.reCLM.continuous
  simp_rw [hterm] at hsum_re
  simpa [bernoulliTrace_apply] using hsum_re.unique hb

/-- A projection-central von Neumann algebra with dimension range `[0, 1]` is diffuse. -/
private lemma isDiffuse_of_dimensionRange_typeII1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (D : M → ℝ≥0∞)
    (hcent : StarProjection.IsProjectionCentral M) (hdim : StarProjection.IsDimensionFunction D)
    (hrange : StarProjection.dimensionRange M D = StarProjection.typeII1Range) :
    StarProjection.IsDiffuse M := by
  intro p hp
  have hD_pos : 0 < D p := hdim.2.1 p hp.2.1 hp.1
  have hD_le : D p ≤ 1 := by
    have hmem : D p ∈ StarProjection.dimensionRange M D := ⟨p, hp.2.1, rfl⟩
    rw [hrange, StarProjection.mem_typeII1Range_iff] at hmem
    exact hmem
  have hD_ne_top : D p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hD_le
  set half := D p / 2
  have hhalf_pos : 0 < half := ENNReal.div_pos hD_pos.ne' ENNReal.ofNat_ne_top
  have hhalf_lt : half < D p := ENNReal.half_lt_self hD_pos.ne' hD_ne_top
  have hhalf_mem : half ∈ StarProjection.dimensionRange M D := by
    rw [hrange, StarProjection.mem_typeII1Range_iff]
    exact hhalf_lt.le.trans hD_le
  obtain ⟨q, hq_proj, hq_dim⟩ := hhalf_mem
  rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hcent hq_proj hp.2.1 with hqp | hpq
  · obtain ⟨q', hq'_proj, hq'_le, hq'_eq⟩ := hqp
    rcases hp.2.2 q' hq'_proj hq'_le with hq'0 | hq'p
    · subst hq'0
      have h0 : D q = 0 :=
        (hdim.2.2.2 q 0 hq_proj ⟨zero_mul 0, by simp [IsSelfAdjoint]⟩ hq'_eq).trans hdim.1
      rw [hq_dim] at h0; exact hhalf_pos.ne' h0
    · rw [hq'p] at hq'_eq
      have heq : D q = D p := hdim.2.2.2 q p hq_proj hp.2.1 hq'_eq
      rw [hq_dim] at heq; exact hhalf_lt.ne heq
  · obtain ⟨p', hp'_proj, hp'_le, hp'_eq⟩ := hpq
    have hD_p' : D p = D p' := hdim.2.2.2 p p' hp.2.1 hp'_proj hp'_eq
    have hcompl : IsStarProjection (q - p') := by
      refine ⟨?_, hq_proj.2.sub hp'_proj.2⟩
      have hmul1 : p' * q = p' := hp'_le
      have hmul2 : q * p' = p' := by
        have hst := congrArg star hp'_le
        rw [star_mul, hq_proj.2.star_eq, hp'_proj.2.star_eq] at hst
        exact hst
      calc (q - p') * (q - p') = q * q - q * p' - p' * q + p' * p' := by noncomm_ring
        _ = q - p' := by rw [hq_proj.1, hp'_proj.1, hmul1, hmul2]; abel
    have horth : p' * (q - p') = 0 := by
      calc p' * (q - p') = p' * q - p' * p' := by noncomm_ring
        _ = 0 := by rw [hp'_le, hp'_proj.1, sub_self]
    have hadd := hdim.2.2.1 p' (q - p') hp'_proj hcompl horth
    rw [add_sub_cancel] at hadd
    have hle_q : D p ≤ D q := by
      rw [hD_p', hadd]; exact le_self_add
    rw [hq_dim] at hle_q
    exact not_lt_of_ge hle_q hhalf_lt

/-- If `A` has a trace-`1/2` projection and `δ₀` is tracial on `A` and cyclic for `A'`, then
`bernoulliFactor A` is a Type $\mathrm{II}_1$ factor with dimension function `bernoulliDim A`. -/
theorem isTypeII1Factor_bernoulliFactor [DecidableEq I]
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (hcyc : A.commutant.IsCyclicVector (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1))
    (htr : ∀ a ∈ A, ∀ b ∈ A,
      ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
        (a * b) (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ =
      ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
        (b * a) (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ)
    (e₀ : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
    (he₀_mem : e₀ ∈ A) (he₀_proj : IsStarProjection e₀)
    (he₀_tr : ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
      e₀ (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ = (2 : ℂ)⁻¹) :
    StarProjection.IsTypeII1Factor (bernoulliFactor A) (bernoulliDim A) := by
  have htrB : (bernoulliTrace A).IsTracialState := isTracialState_bernoulliTrace A htr
  have hfac : (bernoulliFactor A).IsFactor := isFactor_bernoulliFactor A hcyc
  have _ : Nontrivial (CrossH I) := ⟨⟨crossVacuum I, 0, fun h ↦ by
    have := congrArg norm h; rw [norm_crossVacuum, norm_zero] at this; norm_num at this⟩⟩
  have hcent : StarProjection.IsProjectionCentral (bernoulliFactor A) :=
    isProjectionCentral_of_isFactor hfac
  have hdim : StarProjection.IsDimensionFunction (bernoulliDim A) :=
    isDimensionFunction_bernoulliDim A hcyc htrB
  obtain ⟨e, he_proj, he_orth, he_trace⟩ :=
    exists_dyadic_projections_bernoulli A e₀ he₀_mem he₀_proj he₀_tr
  have hrange : StarProjection.dimensionRange (bernoulliFactor A) (bernoulliDim A) =
      StarProjection.typeII1Range := by
    ext x
    rw [StarProjection.mem_dimensionRange_iff, StarProjection.mem_typeII1Range_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hle : p ≤ 1 := by
        change p.1 ≤ (1 : CrossH I →L[ℂ] CrossH I)
        rw [← sub_nonneg, CStarAlgebra.nonneg_iff_eq_star_mul_self]
        have hsp : star p.1 = p.1 := congrArg Subtype.val hp.2.star_eq
        have hp1 : p.1 * p.1 = p.1 := congrArg Subtype.val hp.1
        refine ⟨1 - p.1, ?_⟩
        rw [star_sub, star_one, hsp]
        calc (1 : CrossH I →L[ℂ] CrossH I) - p.1 = 1 - p.1 - p.1 + p.1 * p.1 := by
              rw [hp1]; abel
          _ = (1 - p.1) * (1 - p.1) := by noncomm_ring
      have h1 : bernoulliTrace A p ≤ bernoulliTrace A 1 := (bernoulliTrace A).mono hle
      rw [bernoulliTrace_one] at h1
      have hre : (bernoulliTrace A p).re ≤ 1 := by
        have := (Complex.le_def.mp h1).1; simpa using this
      exact ENNReal.ofReal_le_one.mpr hre
    · intro hx
      have hne_top : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
      have ht0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
      have ht1 : x.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx
      obtain ⟨b, hb⟩ := exists_dyadic_series_eq ht0 ht1
      obtain ⟨p, hp_proj, hp_re⟩ :=
        exists_proj_of_dyadic_series A e he_proj he_orth he_trace b hb
      exact ⟨p, hp_proj, by simp only [bernoulliDim, hp_re, ENNReal.ofReal_toReal hne_top]⟩
  exact ⟨hcent, isDiffuse_of_dimensionRange_typeII1 _ _ hcent hdim hrange, hdim, hrange⟩

end TypeII1

end VonNeumannAlgebra
