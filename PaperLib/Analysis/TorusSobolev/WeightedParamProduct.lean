module

public import PaperLib.Analysis.TorusSobolev.FracSobolevProduct
public import PaperLib.Analysis.TorusSobolev.PeriodicDifferenceQuotient
public import PaperLib.Analysis.TorusSobolev.WeightedParamSpace

import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Weighted Parameter Algebra, Sobolev Tame Products, and Difference Quotients

Develops multiplicative algebra structures on the weighted parameter spaces `W^{q,∞,γ}(O, E)` and
`W^{q,∞,γ}(O, H^s)`, including normed-algebra products, tame Sobolev product inequalities,
complex scalar multiplication by `W^{q,∞,γ}(O, ℂ)` functions, and weighted parameter bounds for the
angular derivative `angleDerivCLM` and periodic sine difference-quotient slices `sinDiffQuotSlice`.

## Main declarations

* `UnitAddTorus.HasParamBound.ofReal`, `UnitAddTorus.paramNorm_ofReal`,
  `UnitAddTorus.HasParamBound.mul`, `UnitAddTorus.paramNorm_mul_le`.
* `UnitAddTorus.HasParamSobolevBound.mul`, `UnitAddTorus.paramSobolevNorm_mul_le`,
  `UnitAddTorus.HasParamSobolevBound.smulFun`, `UnitAddTorus.paramSobolevNorm_smulFun_le`.
* `UnitAddTorus.FracSobolev.toLower_angleDerivCLM`,
  `UnitAddTorus.FracSobolev.toLower_sinDiffQuotSlice`,
  `UnitAddTorus.FracSobolev.splitNorm_angleDerivCLM_le`,
  `UnitAddTorus.FracSobolev.splitNorm_sinDiffQuotSlice_le`,
  `UnitAddTorus.FracSobolev.splitNorm_sinDiffQuotSlice_le_angleDeriv`.
* `UnitAddTorus.HasParamSobolevBound.angleDerivCLM`,
  `UnitAddTorus.paramSobolevNorm_angleDerivCLM_le`,
  `UnitAddTorus.HasParamSobolevBound.sinDiffQuotSlice`,
  `UnitAddTorus.paramSobolevNorm_sinDiffQuotSlice_le`,
  `UnitAddTorus.paramSobolevNorm_sinDiffQuotSlice_le_angleDeriv`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace UnitAddTorus

/-! ### 1. Multi-Index Combinatorial Helpers and `W^{q,∞,γ}(O, E)` Algebra -/

section BanachAlgebra

private theorem multiIdxOrder_sub_of_le {p : ℕ} {α β : Fin p → ℕ} (hβ : β ≤ α) :
    multiIdxOrder (α - β) = multiIdxOrder α - multiIdxOrder β := by
  simp only [multiIdxOrder_apply, Pi.sub_apply]
  exact (Nat.sub_eq_of_eq_add (by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Nat.sub_add_cancel (hβ i)).symm)).symm

private theorem multiIdxOrder_add_sub_of_le {p : ℕ} {α β : Fin p → ℕ} (hβ : β ≤ α) :
    multiIdxOrder β + multiIdxOrder (α - β) = multiIdxOrder α := by
  rw [multiIdxOrder_sub_of_le hβ]
  simp only [multiIdxOrder_apply]
  exact Nat.add_sub_of_le (Finset.sum_le_sum fun i _ ↦ hβ i)

private theorem multiIdxOrder_le_of_le {p : ℕ} {α β : Fin p → ℕ} (hβ : β ≤ α) :
    multiIdxOrder β ≤ multiIdxOrder α := by
  simp only [multiIdxOrder_apply]
  exact Finset.sum_le_sum fun i _ ↦ hβ i

private theorem multiIdxOrder_sub_le {p : ℕ} (α β : Fin p → ℕ) :
    multiIdxOrder (α - β) ≤ multiIdxOrder α := by
  simp only [multiIdxOrder_apply, Pi.sub_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le (α i) (β i)

private theorem multiIdxChooseSum_pos (p q : ℕ) :
    0 < ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ) := by
  have h0_mem : (0 : Fin p → ℕ) ∈ multiIdxSet q := by
    rw [mem_multiIdxSet, multiIdxOrder_zero]; exact Nat.zero_le q
  have h00_mem : (0 : Fin p → ℕ) ∈ multiIdxLe (0 : Fin p → ℕ) := by
    rw [mem_multiIdxLe]
  have hterm : (1 : ℝ) ≤ ∑ β ∈ multiIdxLe (0 : Fin p → ℕ), (multiIdxChoose 0 β : ℝ) := by
    have hle := Finset.single_le_sum
      (f := fun β : Fin p → ℕ ↦ (multiIdxChoose (0 : Fin p → ℕ) β : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) h00_mem
    simpa only [multiIdxChoose_apply, Nat.choose_self, Finset.prod_const_one, Nat.cast_one]
      using hle
  exact lt_of_lt_of_le zero_lt_one (hterm.trans (Finset.single_le_sum
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) h0_mem))

private theorem mul_sSup_image_le {p : ℕ} {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ}
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (hle : ∀ μ ∈ O, c * f μ ≤ D) :
    c * sSup (f '' O) ≤ D := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa only [zero_mul] using hD
  · rw [mul_comm, ← le_div_iff₀ hcpos]
    exact Real.sSup_le (fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ (le_div_iff₀ hcpos).2
      (by rw [mul_comm]; exact hle μ hμ)) (div_nonneg hD hcpos.le)

private theorem term_le_paramNorm {p q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → E}
    (hf : HasParamBound q O f) {β : Fin p → ℕ} (hβ : multiIdxOrder β ≤ q) {μ : Fin p → ℝ}
    (hμ : μ ∈ O) :
    γ ^ multiIdxOrder β * ‖multiIdxDeriv O β f μ‖ ≤ paramNorm q γ O f := by
  obtain ⟨_, hfb⟩ := (hasParamBound_iff q O f).1 hf
  rw [paramNorm_apply]
  refine (mul_le_mul_of_nonneg_left
    (le_csSup (hfb β hβ) (mem_image_of_mem _ hμ)) (pow_nonneg hγ _)).trans ?_
  exact Finset.single_le_sum
    (f := fun α ↦ γ ^ multiIdxOrder α * sSup ((fun ν ↦ ‖multiIdxDeriv O α f ν‖) '' O))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _))
    (mem_multiIdxSet.2 hβ)

private theorem norm_multiIdxDeriv_le_paramNorm_one {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → E}
    (hf : HasParamBound q O f) {β : Fin p → ℕ} (hβ : multiIdxOrder β ≤ q) {μ : Fin p → ℝ}
    (hμ : μ ∈ O) :
    ‖multiIdxDeriv O β f μ‖ ≤ paramNorm q 1 O f := by
  simpa only [one_pow, one_mul] using term_le_paramNorm zero_le_one hf hβ hμ

/-- Real-to-complex lifting preserves `HasParamBound`. -/
theorem HasParamBound.ofReal {p q : ℕ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {f : (Fin p → ℝ) → ℝ} (hf : HasParamBound q O f) :
    HasParamBound q O (fun μ ↦ (f μ : ℂ)) := by
  obtain ⟨hfc, hfb⟩ := (hasParamBound_iff q O f).1 hf
  refine (hasParamBound_iff q O _).2 ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hfc,
    fun α hα ↦ ?_⟩
  obtain ⟨B, hB⟩ := hfb α hα
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [show (fun ν ↦ (f ν : ℂ)) = ⇑Complex.ofRealLI ∘ f from rfl,
    Complex.ofRealLI.norm_multiIdxDeriv_comp_left hO (hfc.of_le (by exact_mod_cast hα)) hμ]
  exact hB (mem_image_of_mem _ hμ)

/-- Real-to-complex lifting preserves `paramNorm` identically. -/
theorem paramNorm_ofReal {p q : ℕ} (γ : ℝ) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {f : (Fin p → ℝ) → ℝ} (hf : HasParamBound q O f) :
    paramNorm q γ O (fun μ ↦ (f μ : ℂ)) = paramNorm q γ O f := by
  obtain ⟨hfc, _⟩ := (hasParamBound_iff q O f).1 hf
  rw [paramNorm_apply, paramNorm_apply]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have himg : (fun μ ↦ ‖multiIdxDeriv O α (fun ν ↦ (f ν : ℂ)) μ‖) '' O =
      (fun μ ↦ ‖multiIdxDeriv O α f μ‖) '' O := by
    ext y; constructor <;> rintro ⟨μ, hμ, rfl⟩ <;> refine ⟨μ, hμ, ?_⟩ <;> dsimp only
    · rw [show (fun ν ↦ (f ν : ℂ)) = ⇑Complex.ofRealLI ∘ f from rfl,
        Complex.ofRealLI.norm_multiIdxDeriv_comp_left hO
          (hfc.of_le (by exact_mod_cast mem_multiIdxSet.1 hα)) hμ]
    · rw [show (fun ν ↦ (f ν : ℂ)) = ⇑Complex.ofRealLI ∘ f from rfl,
        Complex.ofRealLI.norm_multiIdxDeriv_comp_left hO
          (hfc.of_le (by exact_mod_cast mem_multiIdxSet.1 hα)) hμ]
  rw [himg]

/-- Closure of `W^{q,∞}(O, E)` under pointwise multiplication in a normed `ℝ`-algebra `E`. -/
theorem HasParamBound.mul {p q : ℕ} {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {f g : (Fin p → ℝ) → E}
    (hf : HasParamBound q O f) (hg : HasParamBound q O g) :
    HasParamBound q O (fun μ ↦ f μ * g μ) := by
  obtain ⟨hfc, _⟩ := (hasParamBound_iff q O f).1 hf
  obtain ⟨hgc, _⟩ := (hasParamBound_iff q O g).1 hg
  let B : E →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.mul ℝ E
  refine (hasParamBound_iff q O _).2
    ⟨B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hfc hgc, fun α hα ↦ ?_⟩
  refine ⟨(∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)) *
      ‖B‖ * paramNorm q 1 O f * paramNorm q 1 O g, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [show (fun ν ↦ f ν * g ν) = fun ν ↦ B (f ν) (g ν) from rfl,
    B.multiIdxDeriv_bilinear hO (hfc.of_le (by exact_mod_cast hα))
      (hgc.of_le (by exact_mod_cast hα)) hμ]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  have hβ_le : β ≤ α := mem_multiIdxLe.1 hβ
  have hβ_ord : multiIdxOrder β ≤ q := (multiIdxOrder_le_of_le hβ_le).trans hα
  have hδ_ord : multiIdxOrder (α - β) ≤ q := (multiIdxOrder_sub_le α β).trans hα
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hbd : ‖B (multiIdxDeriv O β f μ) (multiIdxDeriv O (α - β) g μ)‖ ≤
      ‖B‖ * paramNorm q 1 O f * paramNorm q 1 O g :=
    (B.le_opNorm₂ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_multiIdxDeriv_le_paramNorm_one hf hβ_ord hμ)
        (norm_nonneg _))
      (norm_multiIdxDeriv_le_paramNorm_one hg hδ_ord hμ)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (paramNorm_nonneg zero_le_one O f)))
  exact (mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Submultiplicative algebra inequality in `W^{q,∞,γ}(O, E)` for normed `ℝ`-algebras `E`. -/
theorem paramNorm_mul_le (p q : ℕ) (E : Type*) [NormedRing E] [NormedAlgebra ℝ E] :
    ∃ C > 0, ∀ {γ : ℝ}, 0 ≤ γ → ∀ {O : Set (Fin p → ℝ)}, IsOpen O →
      ∀ {f g : (Fin p → ℝ) → E}, HasParamBound q O f → HasParamBound q O g →
      paramNorm q γ O (fun μ ↦ f μ * g μ) ≤
        C * paramNorm q γ O f * paramNorm q γ O g := by
  let B : E →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.mul ℝ E
  let S : ℝ := ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)
  have hS_pos : 0 < S := multiIdxChooseSum_pos p q
  refine ⟨(1 + ‖B‖) * S, mul_pos (by positivity) hS_pos,
    fun {γ} hγ {O} hO {f g} hf hg ↦ ?_⟩
  obtain ⟨hfc, _⟩ := (hasParamBound_iff q O f).1 hf
  obtain ⟨hgc, _⟩ := (hasParamBound_iff q O g).1 hg
  have hnf : 0 ≤ paramNorm q γ O f := paramNorm_nonneg hγ O f
  have hng : 0 ≤ paramNorm q γ O g := paramNorm_nonneg hγ O g
  rw [paramNorm_apply, show (1 + ‖B‖) * S * paramNorm q γ O f * paramNorm q γ O g =
      ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α,
        (multiIdxChoose α β : ℝ) * (1 + ‖B‖) * paramNorm q γ O f * paramNorm q γ O g by
      simp only [S, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hα_ord : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  have hrhs_nn : 0 ≤ ∑ β ∈ multiIdxLe α,
      (multiIdxChoose α β : ℝ) * (1 + ‖B‖) * paramNorm q γ O f * paramNorm q γ O g :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine mul_sSup_image_le (pow_nonneg hγ _) hrhs_nn fun μ hμ ↦ ?_
  rw [show (fun ν ↦ f ν * g ν) = fun ν ↦ B (f ν) (g ν) from rfl,
    B.multiIdxDeriv_bilinear hO (hfc.of_le (by exact_mod_cast hα_ord))
      (hgc.of_le (by exact_mod_cast hα_ord)) hμ]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hγ _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  have hβ_le : β ≤ α := mem_multiIdxLe.1 hβ
  have hβ_ord : multiIdxOrder β ≤ q := (multiIdxOrder_le_of_le hβ_le).trans hα_ord
  have hδ_ord : multiIdxOrder (α - β) ≤ q := (multiIdxOrder_sub_le α β).trans hα_ord
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← multiIdxOrder_add_sub_of_le hβ_le, pow_add]
  have h1 := term_le_paramNorm hγ hf hβ_ord hμ
  have h2 := term_le_paramNorm hγ hg hδ_ord hμ
  have hB : ‖B‖ ≤ 1 + ‖B‖ := le_add_of_nonneg_left zero_le_one
  calc (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
        ((multiIdxChoose α β : ℝ) *
          ‖B (multiIdxDeriv O β f μ) (multiIdxDeriv O (α - β) g μ)‖)
      ≤ (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
          ((multiIdxChoose α β : ℝ) *
            (‖B‖ * ‖multiIdxDeriv O β f μ‖ * ‖multiIdxDeriv O (α - β) g μ‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (B.le_opNorm₂ _ _) (Nat.cast_nonneg _)) (mul_nonneg (pow_nonneg hγ _)
          (pow_nonneg hγ _))
    _ = (multiIdxChoose α β : ℝ) * ‖B‖ *
          (γ ^ multiIdxOrder β * ‖multiIdxDeriv O β f μ‖) *
          (γ ^ multiIdxOrder (α - β) * ‖multiIdxDeriv O (α - β) g μ‖) := by ring
    _ ≤ (multiIdxChoose α β : ℝ) * (1 + ‖B‖) * paramNorm q γ O f * paramNorm q γ O g := by
        refine mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) h1
            (mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)) (by positivity))
          h2 (mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)) (by positivity)

end BanachAlgebra

/-! ### 2. Sobolev Parameter Tame Product and Scalar Multiplication -/

section SobolevAlgebra

open FracSobolev

private theorem splitNorm_sum_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {κ : Type*}
    (s : ℝ) (S : Finset κ) (f : κ → FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, splitNorm s (f i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, splitNorm_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (splitNorm_add_le s _ _).trans (add_le_add (le_refl _) ih)

private theorem term_le_paramSobolevNorm {p q : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {γ s : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)} {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (hρ : HasParamSobolevBound q s O ρ) {β : Fin p → ℕ} (hβ : multiIdxOrder β ≤ q)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    γ ^ multiIdxOrder β * splitNorm (s - multiIdxOrder β) (multiIdxDeriv O β
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder β))) (ρ ν)) μ) ≤
      paramSobolevNorm q γ s O ρ := by
  rw [paramSobolevNorm_apply]
  obtain ⟨_, hb⟩ := (hasParamSobolevBound_iff q s O ρ).1 hρ (multiIdxOrder β) hβ
  refine (mul_le_mul_of_nonneg_left
    (le_csSup (hb β rfl) (mem_image_of_mem _ hμ)) (pow_nonneg hγ _)).trans ?_
  exact Finset.single_le_sum
    (f := fun α ↦ γ ^ multiIdxOrder α * sSup ((fun ν ↦ splitNorm (s - multiIdxOrder α)
      (multiIdxDeriv O α
        (fun ν' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) (ρ ν')) ν)) '' O))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
      h ▸ splitNorm_nonneg _ _))
    (mem_multiIdxSet.2 hβ)

private theorem splitNorm_multiIdxDeriv_le_one {p q : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {s : ℝ} {O : Set (Fin p → ℝ)} {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (hρ : HasParamSobolevBound q s O ρ) {β : Fin p → ℕ} (hβ : multiIdxOrder β ≤ q)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    splitNorm (s - multiIdxOrder β) (multiIdxDeriv O β
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder β))) (ρ ν)) μ) ≤
      paramSobolevNorm q 1 s O ρ := by
  simpa only [one_pow, one_mul] using term_le_paramSobolevNorm zero_le_one hρ hβ hμ

private theorem multiIdxDeriv_toLower_eq {p : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {O : Set (Fin p → ℝ)} (hO : IsOpen O) {β : Fin p → ℕ}
    {f : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s₂}
    (hf : ContDiffOn ℝ (multiIdxOrder β) f O) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    multiIdxDeriv O β (fun ν ↦ toLower h (f ν)) μ = toLower h (multiIdxDeriv O β f μ) := by
  have heq : (fun ν ↦ toLower h (f ν)) = ⇑((toLower h).restrictScalars ℝ) ∘ f := rfl
  rw [heq, ((toLower h).restrictScalars ℝ).multiIdxDeriv_comp_left hO hf hμ]
  rfl

private def sobolevMulBilinR {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) :
    FracSobolev d s →L[ℝ] FracSobolev d s →L[ℝ] FracSobolev d s :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ (FracSobolev d s) (FracSobolev d s) ℝ ℝ
    ).toContinuousLinearMap.comp ((sobolevMulCLM hs).restrictScalars ℝ)

private theorem sobolevMulBilinR_apply {d : Type*} [Fintype d] {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s) (u v : FracSobolev d s) :
    sobolevMulBilinR hs u v = sobolevMul hs u v := by
  change (ContinuousLinearMap.restrictScalarsIsometry ℂ (FracSobolev d s) (FracSobolev d s) ℝ ℝ
    (((sobolevMulCLM hs).restrictScalars ℝ) u)) v = sobolevMul hs u v
  rw [ContinuousLinearMap.coe_restrictScalarsIsometry, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.coe_restrictScalars', sobolevMulCLM_apply]

/-- Closure of `W^{q,∞}(O, H^s)` under supercritical pointwise Sobolev multiplication when
`(Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s`. -/
theorem HasParamSobolevBound.mul {p q : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {s : ℝ} (hs : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ₁ ρ₂ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (h₁ : HasParamSobolevBound q s O ρ₁) (h₂ : HasParamSobolevBound q s O ρ₂) :
    HasParamSobolevBound q s O (fun μ ↦ sobolevMul
      (by rw [Fintype.card_sum, Nat.cast_add]; linarith) (ρ₁ μ) (ρ₂ μ)) := by
  have hs_alg : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < s := by
    rw [Fintype.card_sum, Nat.cast_add]; linarith
  refine (hasParamSobolevBound_iff q s O _).2 fun k hk ↦ ?_
  have hk_dim : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < s - k := by
    rw [Fintype.card_sum, Nat.cast_add]
    have hkr : (k : ℝ) ≤ q := by exact_mod_cast hk
    linarith
  have hk_sum : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s - k := by
    simpa [Fintype.card_sum, Nat.cast_add] using hk_dim
  let B := sobolevMulBilinR hk_dim
  obtain ⟨hc1, _⟩ := (hasParamSobolevBound_iff q s O ρ₁).1 h₁ k hk
  obtain ⟨hc2, _⟩ := (hasParamSobolevBound_iff q s O ρ₂).1 h₂ k hk
  have hfn : (fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg k))
      (sobolevMul hs_alg (ρ₁ μ) (ρ₂ μ))) =
      fun μ ↦ B (toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ μ))
        (toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ μ)) := funext fun μ ↦ by
    rw [show B _ _ = sobolevMul hk_dim _ _ from sobolevMulBilinR_apply hk_dim _ _]
    exact toLower_sobolevMul hk_dim (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ μ) (ρ₂ μ)
  refine ⟨hfn ▸ B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hc1 hc2, fun α hα ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := splitNorm_sobolevMul_le hk_sum (le_refl (s - k))
  refine ⟨(∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)) * (2 * C) *
      paramSobolevNorm q 1 s O ρ₁ * paramSobolevNorm q 1 s O ρ₂, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [hfn, B.multiIdxDeriv_bilinear hO (by rw [hα]; exact hc1) (by rw [hα]; exact hc2) hμ]
  refine (splitNorm_sum_le _ _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  have hβ_le : β ≤ α := mem_multiIdxLe.1 hβ
  have hβ_ord : multiIdxOrder β ≤ k := hα ▸ multiIdxOrder_le_of_le hβ_le
  have hδ_ord : multiIdxOrder (α - β) ≤ k := hα ▸ multiIdxOrder_sub_le α β
  have hβ_q : multiIdxOrder β ≤ q := hβ_ord.trans hk
  have hδ_q : multiIdxOrder (α - β) ≤ q := hδ_ord.trans hk
  have hsβ : s - k ≤ s - multiIdxOrder β := sub_le_sub_left (Nat.cast_le.2 hβ_ord) s
  have hsδ : s - k ≤ s - multiIdxOrder (α - β) := sub_le_sub_left (Nat.cast_le.2 hδ_ord) s
  obtain ⟨hc1β, _⟩ := (hasParamSobolevBound_iff q s O ρ₁).1 h₁ (multiIdxOrder β) hβ_q
  obtain ⟨hc2δ, _⟩ := (hasParamSobolevBound_iff q s O ρ₂).1 h₂ (multiIdxOrder (α - β)) hδ_q
  have hu_eq : multiIdxDeriv O β
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν)) μ =
      toLower hsβ (multiIdxDeriv O β
        (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder β))) (ρ₁ ν)) μ) := by
    have hfun : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν)) =
        fun ν ↦ toLower hsβ
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder β))) (ρ₁ ν)) :=
      funext fun ν ↦ (toLower_toLower hsβ _ (ρ₁ ν)).symm
    rw [hfun]; exact multiIdxDeriv_toLower_eq hsβ hO hc1β hμ
  have hv_eq : multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) μ =
      toLower hsδ (multiIdxDeriv O (α - β)
        (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ₂ ν)) μ) := by
    have hfun : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) =
        fun ν ↦ toLower hsδ
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ₂ ν)) :=
      funext fun ν ↦ (toLower_toLower hsδ _ (ρ₂ ν)).symm
    rw [hfun]; exact multiIdxDeriv_toLower_eq hsδ hO hc2δ hμ
  have hnorm_u : splitNorm (s - k) (multiIdxDeriv O β
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν)) μ) ≤
      paramSobolevNorm q 1 s O ρ₁ := by
    rw [hu_eq]
    exact (splitNorm_toLower_le hsβ _).trans (splitNorm_multiIdxDeriv_le_one h₁ hβ_q hμ)
  have hnorm_v : splitNorm (s - k) (multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) μ) ≤
      paramSobolevNorm q 1 s O ρ₂ := by
    rw [hv_eq]
    exact (splitNorm_toLower_le hsδ _).trans (splitNorm_multiIdxDeriv_le_one h₂ hδ_q hμ)
  rw [show ((multiIdxChoose α β : ℝ) • _) = ((multiIdxChoose α β : ℝ) : ℂ) • _ from
      (algebraMap_smul ℂ (multiIdxChoose α β : ℝ) _).symm,
    splitNorm_smul, Complex.norm_real, Real.norm_natCast]
  have hmul_bd := hC (multiIdxDeriv O β
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν)) μ)
    (multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) μ)
  simp only [toLower_refl] at hmul_bd
  have hmul_bd' : splitNorm (s - k) (B (multiIdxDeriv O β
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν)) μ)
    (multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) μ)) ≤
      (2 * C) * paramSobolevNorm q 1 s O ρ₁ * paramSobolevNorm q 1 s O ρ₂ := by
    rw [show B _ _ = sobolevMul hk_dim _ _ from sobolevMulBilinR_apply hk_dim _ _]
    have h12 := mul_le_mul hnorm_u hnorm_v (splitNorm_nonneg _ _)
      (paramSobolevNorm_nonneg zero_le_one s O ρ₁)
    exact hmul_bd.trans ((mul_le_mul_of_nonneg_left (add_le_add h12 h12) hC0.le).trans_eq
      (by ring))
  exact (mul_le_mul_of_nonneg_left hmul_bd' (Nat.cast_nonneg _)).trans_eq (by ring)

/-- **Tame Sobolev parameter product inequality** in `W^{q,∞,γ}(O, H^s)` when
`(Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s₀` and `s₀ ≤ s`. -/
theorem paramSobolevNorm_mul_le {p q : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {s₀ s : ℝ} (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s₀) (hs : s₀ ≤ s) :
    ∃ C > 0, ∀ {γ : ℝ}, 0 ≤ γ → ∀ {O : Set (Fin p → ℝ)}, IsOpen O →
      ∀ {ρ₁ ρ₂ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s},
      HasParamSobolevBound q s O ρ₁ → HasParamSobolevBound q s O ρ₂ →
      paramSobolevNorm q γ s O (fun μ ↦ sobolevMul
        (lt_of_lt_of_le (by rw [Fintype.card_sum, Nat.cast_add]; linarith) hs) (ρ₁ μ) (ρ₂ μ)) ≤
        C * (paramSobolevNorm q γ s₀ O (fun μ ↦ toLower hs (ρ₁ μ)) *
            paramSobolevNorm q γ s O ρ₂ +
          paramSobolevNorm q γ s O ρ₁ *
            paramSobolevNorm q γ s₀ O (fun μ ↦ toLower hs (ρ₂ μ))) := by
  have hs₀_q : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀ - q := by linarith
  have hle_k (k : ℕ) (hk : k ≤ q) : s₀ - q ≤ s - k := by
    have hkr : (k : ℝ) ≤ q := by exact_mod_cast hk
    linarith
  let Ck : ℕ → ℝ := fun k ↦
    if hk : k ≤ q then (splitNorm_sobolevMul_le hs₀_q (hle_k k hk)).choose else 0
  have hCk_nn (k : ℕ) : 0 ≤ Ck k := by
    by_cases hk : k ≤ q
    · simpa only [Ck, hk, ↓reduceDIte] using
        (splitNorm_sobolevMul_le hs₀_q (hle_k k hk)).choose_spec.1.le
    · simp only [Ck, hk, ↓reduceDIte, le_refl]
  let K : ℝ := 1 + ∑ k ∈ Finset.range (q + 1), Ck k
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ ↦ hCk_nn k))
  let S : ℝ := ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)
  have hS_pos : 0 < S := multiIdxChooseSum_pos p q
  refine ⟨K * S, mul_pos hK_pos hS_pos, fun {γ} hγ {O} hO {ρ₁ ρ₂} h₁ h₂ ↦ ?_⟩
  have hs_q : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s := lt_of_lt_of_le hs₀ hs
  have hs_alg : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < s := by
    rw [Fintype.card_sum, Nat.cast_add]; linarith
  have h₁0 : HasParamSobolevBound q s₀ O (fun μ ↦ toLower hs (ρ₁ μ)) := h₁.mono_s hs hO
  have h₂0 : HasParamSobolevBound q s₀ O (fun μ ↦ toLower hs (ρ₂ μ)) := h₂.mono_s hs hO
  let A₁ := paramSobolevNorm q γ s₀ O (fun μ ↦ toLower hs (ρ₁ μ))
  let A₂ := paramSobolevNorm q γ s₀ O (fun μ ↦ toLower hs (ρ₂ μ))
  let B₁ := paramSobolevNorm q γ s O ρ₁
  let B₂ := paramSobolevNorm q γ s O ρ₂
  have hA₁0 : 0 ≤ A₁ := paramSobolevNorm_nonneg hγ s₀ O _
  have hA₂0 : 0 ≤ A₂ := paramSobolevNorm_nonneg hγ s₀ O _
  have hB₁0 : 0 ≤ B₁ := paramSobolevNorm_nonneg hγ s O _
  have hB₂0 : 0 ≤ B₂ := paramSobolevNorm_nonneg hγ s O _
  rw [paramSobolevNorm_apply, show K * S * (A₁ * B₂ + B₁ * A₂) =
      ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α,
        (multiIdxChoose α β : ℝ) * K * (A₁ * B₂ + B₁ * A₂) by
      simp only [S, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hα_q : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  let k : ℕ := multiIdxOrder α
  have hk_dim : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2 < s - k := by
    rw [Fintype.card_sum, Nat.cast_add]
    have hkr : (k : ℝ) ≤ q := by exact_mod_cast hα_q
    linarith
  have hCk_bd : Ck k ≤ K :=
    (Finset.single_le_sum (fun j _ ↦ hCk_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hα_q))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hrhs_nn : 0 ≤ ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ) * K * (A₁ * B₂ + B₁ * A₂) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine mul_sSup_image_le (pow_nonneg hγ _) hrhs_nn fun μ hμ ↦ ?_
  let B := sobolevMulBilinR hk_dim
  obtain ⟨hc1k, _⟩ := (hasParamSobolevBound_iff q s O ρ₁).1 h₁ k hα_q
  obtain ⟨hc2k, _⟩ := (hasParamSobolevBound_iff q s O ρ₂).1 h₂ k hα_q
  have hfn : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k))
      (sobolevMul hs_alg (ρ₁ ν) (ρ₂ ν))) =
      fun ν ↦ B (toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν))
        (toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) := funext fun ν ↦ by
    rw [show B _ _ = sobolevMul hk_dim _ _ from sobolevMulBilinR_apply hk_dim _ _]
    exact toLower_sobolevMul hk_dim (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν) (ρ₂ ν)
  rw [hfn, B.multiIdxDeriv_bilinear hO hc1k hc2k hμ]
  refine (mul_le_mul_of_nonneg_left (splitNorm_sum_le _ _ _) (pow_nonneg hγ _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  have hβ_le : β ≤ α := mem_multiIdxLe.1 hβ
  have hβ_ord : multiIdxOrder β ≤ k := multiIdxOrder_le_of_le hβ_le
  have hδ_ord : multiIdxOrder (α - β) ≤ k := multiIdxOrder_sub_le α β
  have hβ_q : multiIdxOrder β ≤ q := hβ_ord.trans hα_q
  have hδ_q : multiIdxOrder (α - β) ≤ q := hδ_ord.trans hα_q
  have hsβ : s - k ≤ s - multiIdxOrder β := sub_le_sub_left (Nat.cast_le.2 hβ_ord) s
  have hsδ : s - k ≤ s - multiIdxOrder (α - β) := sub_le_sub_left (Nat.cast_le.2 hδ_ord) s
  have hs0β : s₀ - q ≤ s₀ - multiIdxOrder β := sub_le_sub_left (Nat.cast_le.2 hβ_q) s₀
  have hs0δ : s₀ - q ≤ s₀ - multiIdxOrder (α - β) := sub_le_sub_left (Nat.cast_le.2 hδ_q) s₀
  obtain ⟨hc1β, _⟩ := (hasParamSobolevBound_iff q s O ρ₁).1 h₁ (multiIdxOrder β) hβ_q
  obtain ⟨hc2δ, _⟩ := (hasParamSobolevBound_iff q s O ρ₂).1 h₂ (multiIdxOrder (α - β)) hδ_q
  let u_k := multiIdxDeriv O β
    (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν)) μ
  let v_k := multiIdxDeriv O (α - β)
    (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) μ
  let u_β := multiIdxDeriv O β
    (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder β))) (ρ₁ ν)) μ
  let v_δ := multiIdxDeriv O (α - β)
    (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ₂ ν)) μ
  let u_0β := multiIdxDeriv O β
    (fun ν ↦ toLower (sub_le_self s₀ (Nat.cast_nonneg (multiIdxOrder β))) (toLower hs (ρ₁ ν))) μ
  let v_0δ := multiIdxDeriv O (α - β)
    (fun ν ↦ toLower (sub_le_self s₀ (Nat.cast_nonneg (multiIdxOrder (α - β))))
      (toLower hs (ρ₂ ν))) μ
  have hu_k_eq : u_k = toLower hsβ u_β := by
    have hfun : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ ν)) =
        fun ν ↦ toLower hsβ
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder β))) (ρ₁ ν)) :=
      funext fun ν ↦ (toLower_toLower hsβ _ (ρ₁ ν)).symm
    dsimp only [u_k, u_β]; rw [hfun]; exact multiIdxDeriv_toLower_eq hsβ hO hc1β hμ
  have hv_k_eq : v_k = toLower hsδ v_δ := by
    have hfun : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ ν)) =
        fun ν ↦ toLower hsδ
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ₂ ν)) :=
      funext fun ν ↦ (toLower_toLower hsδ _ (ρ₂ ν)).symm
    dsimp only [v_k, v_δ]; rw [hfun]; exact multiIdxDeriv_toLower_eq hsδ hO hc2δ hμ
  have hu_0β_eq : u_0β = toLower (sub_le_sub_right hs _) u_β := by
    have hfun : (fun ν ↦ toLower (sub_le_self s₀ (Nat.cast_nonneg (multiIdxOrder β)))
        (toLower hs (ρ₁ ν))) = fun ν ↦ toLower (sub_le_sub_right hs _)
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder β))) (ρ₁ ν)) :=
      funext fun ν ↦ by simp only [toLower_toLower]
    dsimp only [u_0β, u_β]
    rw [hfun]
    exact multiIdxDeriv_toLower_eq (sub_le_sub_right hs _) hO hc1β hμ
  have hv_0δ_eq : v_0δ = toLower (sub_le_sub_right hs _) v_δ := by
    have hfun : (fun ν ↦ toLower (sub_le_self s₀ (Nat.cast_nonneg (multiIdxOrder (α - β))))
        (toLower hs (ρ₂ ν))) = fun ν ↦ toLower (sub_le_sub_right hs _)
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ₂ ν)) :=
      funext fun ν ↦ by simp only [toLower_toLower]
    dsimp only [v_0δ, v_δ]
    rw [hfun]
    exact multiIdxDeriv_toLower_eq (sub_le_sub_right hs _) hO hc2δ hμ
  have hu_low_eq : toLower (hle_k k hα_q) u_k = toLower hs0β u_0β := by
    rw [hu_k_eq, hu_0β_eq, toLower_toLower, toLower_toLower]
  have hv_low_eq : toLower (hle_k k hα_q) v_k = toLower hs0δ v_0δ := by
    rw [hv_k_eq, hv_0δ_eq, toLower_toLower, toLower_toLower]
  have hnu_low : splitNorm (s₀ - q) (toLower (hle_k k hα_q) u_k) ≤
      splitNorm (s₀ - multiIdxOrder β) u_0β := by
    rw [hu_low_eq]; exact splitNorm_toLower_le hs0β u_0β
  have hnv_low : splitNorm (s₀ - q) (toLower (hle_k k hα_q) v_k) ≤
      splitNorm (s₀ - multiIdxOrder (α - β)) v_0δ := by
    rw [hv_low_eq]; exact splitNorm_toLower_le hs0δ v_0δ
  have hnu_hi : splitNorm (s - k) u_k ≤ splitNorm (s - multiIdxOrder β) u_β := by
    rw [hu_k_eq]; exact splitNorm_toLower_le hsβ u_β
  have hnv_hi : splitNorm (s - k) v_k ≤ splitNorm (s - multiIdxOrder (α - β)) v_δ := by
    rw [hv_k_eq]; exact splitNorm_toLower_le hsδ v_δ
  have htame := (splitNorm_sobolevMul_le hs₀_q (hle_k k hα_q)).choose_spec.2 u_k v_k
  rw [← sobolevMulBilinR_apply hk_dim] at htame
  have htame' : splitNorm (s - k) (B u_k v_k) ≤
      K * (splitNorm (s₀ - multiIdxOrder β) u_0β * splitNorm (s - multiIdxOrder (α - β)) v_δ +
        splitNorm (s - multiIdxOrder β) u_β * splitNorm (s₀ - multiIdxOrder (α - β)) v_0δ) := by
    have hCk_eq : (splitNorm_sobolevMul_le hs₀_q (hle_k k hα_q)).choose = Ck k := by
      dsimp only [Ck]
      split_ifs with h
      · rfl
      · exact absurd hα_q h
    rw [hCk_eq] at htame
    exact htame.trans (mul_le_mul hCk_bd (add_le_add
      (mul_le_mul hnu_low hnv_hi (splitNorm_nonneg _ _) (splitNorm_nonneg _ _))
      (mul_le_mul hnu_hi hnv_low (splitNorm_nonneg _ _) (splitNorm_nonneg _ _)))
      (add_nonneg (mul_nonneg (splitNorm_nonneg _ _) (splitNorm_nonneg _ _))
        (mul_nonneg (splitNorm_nonneg _ _) (splitNorm_nonneg _ _))) hK_pos.le)
  have hpow : γ ^ multiIdxOrder α = γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β) := by
    rw [← multiIdxOrder_add_sub_of_le hβ_le, pow_add]
  rw [show ((multiIdxChoose α β : ℝ) • B u_k v_k) = ((multiIdxChoose α β : ℝ) : ℂ) • B u_k v_k from
      (algebraMap_smul ℂ (multiIdxChoose α β : ℝ) _).symm,
    splitNorm_smul, Complex.norm_real, Real.norm_natCast, hpow]
  have hA1 := term_le_paramSobolevNorm hγ h₁0 hβ_q hμ
  have hA2 := term_le_paramSobolevNorm hγ h₂0 hδ_q hμ
  have hB1 := term_le_paramSobolevNorm hγ h₁ hβ_q hμ
  have hB2 := term_le_paramSobolevNorm hγ h₂ hδ_q hμ
  have hpow_bd : (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
      splitNorm (s - k) (B u_k v_k) ≤ K * (A₁ * B₂ + B₁ * A₂) := by
    refine (mul_le_mul_of_nonneg_left htame' (mul_nonneg (pow_nonneg hγ _)
      (pow_nonneg hγ _))).trans ?_
    calc (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
          (K * (splitNorm (s₀ - multiIdxOrder β) u_0β * splitNorm (s - multiIdxOrder (α - β)) v_δ +
            splitNorm (s - multiIdxOrder β) u_β * splitNorm (s₀ - multiIdxOrder (α - β)) v_0δ))
        = K * ((γ ^ multiIdxOrder β * splitNorm (s₀ - multiIdxOrder β) u_0β) *
              (γ ^ multiIdxOrder (α - β) * splitNorm (s - multiIdxOrder (α - β)) v_δ) +
            (γ ^ multiIdxOrder β * splitNorm (s - multiIdxOrder β) u_β) *
              (γ ^ multiIdxOrder (α - β) * splitNorm (s₀ - multiIdxOrder (α - β)) v_0δ)) := by
          ring
      _ ≤ K * (A₁ * B₂ + B₁ * A₂) := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hA1 hB2 (mul_nonneg (pow_nonneg hγ _) (splitNorm_nonneg _ _)) hA₁0)
          (mul_le_mul hB1 hA2 (mul_nonneg (pow_nonneg hγ _) (splitNorm_nonneg _ _)) hB₁0))
          hK_pos.le
  calc (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
        ((multiIdxChoose α β : ℝ) * splitNorm (s - k) (B u_k v_k))
      = (multiIdxChoose α β : ℝ) * ((γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
          splitNorm (s - k) (B u_k v_k)) := by ring
    _ ≤ (multiIdxChoose α β : ℝ) * (K * (A₁ * B₂ + B₁ * A₂)) :=
        mul_le_mul_of_nonneg_left hpow_bd (Nat.cast_nonneg _)
    _ = (multiIdxChoose α β : ℝ) * K * (A₁ * B₂ + B₁ * A₂) := by ring

/-- Closure of `W^{q,∞}(O, H^s)` under pointwise scalar multiplication by `W^{q,∞}(O, ℂ)`. -/
theorem HasParamSobolevBound.smulFun {p q : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O) {a : (Fin p → ℝ) → ℂ}
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (ha : HasParamBound q O a) (hρ : HasParamSobolevBound q s O ρ) :
    HasParamSobolevBound q s O (fun μ ↦ a μ • ρ μ) := by
  obtain ⟨hac, _⟩ := (hasParamBound_iff q O a).1 ha
  refine (hasParamSobolevBound_iff q s O _).2 fun k hk ↦ ?_
  let B : ℂ →L[ℝ] FracSobolev (ι₁ ⊕ ι₂) (s - k) →L[ℝ] FracSobolev (ι₁ ⊕ ι₂) (s - k) :=
    ContinuousLinearMap.lsmul ℝ ℂ
  obtain ⟨hcρ, _⟩ := (hasParamSobolevBound_iff q s O ρ).1 hρ k hk
  have hfn : (fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (a μ • ρ μ)) =
      fun μ ↦ B (a μ) (toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ μ)) := funext fun μ ↦
    (toLower (sub_le_self s (Nat.cast_nonneg k))).map_smul (a μ) (ρ μ)
  refine ⟨hfn ▸ B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn
    (hac.of_le (by exact_mod_cast hk)) hcρ, fun α hα ↦ ?_⟩
  refine ⟨(∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)) *
      paramNorm q 1 O a * paramSobolevNorm q 1 s O ρ, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [hfn, B.multiIdxDeriv_bilinear hO (hac.of_le (by exact_mod_cast hα.le.trans hk))
    (by rw [hα]; exact hcρ) hμ]
  refine (splitNorm_sum_le _ _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  have hβ_le : β ≤ α := mem_multiIdxLe.1 hβ
  have hβ_ord : multiIdxOrder β ≤ k := hα ▸ multiIdxOrder_le_of_le hβ_le
  have hδ_ord : multiIdxOrder (α - β) ≤ k := hα ▸ multiIdxOrder_sub_le α β
  have hβ_q : multiIdxOrder β ≤ q := hβ_ord.trans hk
  have hδ_q : multiIdxOrder (α - β) ≤ q := hδ_ord.trans hk
  have hsδ : s - k ≤ s - multiIdxOrder (α - β) := sub_le_sub_left (Nat.cast_le.2 hδ_ord) s
  obtain ⟨hcρδ, _⟩ := (hasParamSobolevBound_iff q s O ρ).1 hρ (multiIdxOrder (α - β)) hδ_q
  have hv_eq : multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ =
      toLower hsδ (multiIdxDeriv O (α - β)
        (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ ν)) μ) := by
    have hfun : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) =
        fun ν ↦ toLower hsδ
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ ν)) :=
      funext fun ν ↦ (toLower_toLower hsδ _ (ρ ν)).symm
    exact hfun ▸ multiIdxDeriv_toLower_eq hsδ hO hcρδ hμ
  have hB_eq : ∀ (c : ℂ) (v : FracSobolev (ι₁ ⊕ ι₂) (s - k)), B c v = c • v := fun _ _ ↦ rfl
  rw [show ((multiIdxChoose α β : ℝ) • B (multiIdxDeriv O β a μ) _) =
      (((multiIdxChoose α β : ℝ) : ℂ) * multiIdxDeriv O β a μ) •
        multiIdxDeriv O (α - β)
          (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ by
      rw [hB_eq, ← algebraMap_smul ℂ (multiIdxChoose α β : ℝ), smul_smul]; rfl,
    splitNorm_smul, norm_mul, Complex.norm_real, Real.norm_natCast]
  have ha_bd := norm_multiIdxDeriv_le_paramNorm_one ha hβ_q hμ
  have hρ_bd : splitNorm (s - k) (multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ) ≤
      paramSobolevNorm q 1 s O ρ := by
    rw [hv_eq]
    exact (splitNorm_toLower_le hsδ _).trans (splitNorm_multiIdxDeriv_le_one hρ hδ_q hμ)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha_bd (Nat.cast_nonneg _)) hρ_bd
    (splitNorm_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _)
      (paramNorm_nonneg zero_le_one O a))).trans_eq (by ring)

/-- Weighted parameter bound for pointwise complex scalar multiplication `a μ • ρ μ`. -/
theorem paramSobolevNorm_smulFun_le (p q : ℕ) :
    ∃ C > 0, ∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {γ s : ℝ}, 0 ≤ γ →
      ∀ {O : Set (Fin p → ℝ)}, IsOpen O → ∀ {a : (Fin p → ℝ) → ℂ}
      {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s},
      HasParamBound q O a → HasParamSobolevBound q s O ρ →
      paramSobolevNorm q γ s O (fun μ ↦ a μ • ρ μ) ≤
        C * paramNorm q γ O a * paramSobolevNorm q γ s O ρ := by
  let S : ℝ := ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)
  have hS_pos : 0 < S := multiIdxChooseSum_pos p q
  refine ⟨S, hS_pos, fun {ι₁ ι₂} _ _ {γ s} hγ {O} hO {a ρ} ha hρ ↦ ?_⟩
  obtain ⟨hac, _⟩ := (hasParamBound_iff q O a).1 ha
  have hna : 0 ≤ paramNorm q γ O a := paramNorm_nonneg hγ O a
  have hnρ : 0 ≤ paramSobolevNorm q γ s O ρ := paramSobolevNorm_nonneg hγ s O ρ
  rw [paramSobolevNorm_apply, show S * paramNorm q γ O a * paramSobolevNorm q γ s O ρ =
      ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α,
        (multiIdxChoose α β : ℝ) * paramNorm q γ O a * paramSobolevNorm q γ s O ρ by
      simp only [S, Finset.sum_mul]]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hα_q : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  let k : ℕ := multiIdxOrder α
  let B : ℂ →L[ℝ] FracSobolev (ι₁ ⊕ ι₂) (s - k) →L[ℝ] FracSobolev (ι₁ ⊕ ι₂) (s - k) :=
    ContinuousLinearMap.lsmul ℝ ℂ
  obtain ⟨hcρk, _⟩ := (hasParamSobolevBound_iff q s O ρ).1 hρ k hα_q
  have hfn : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (a ν • ρ ν)) =
      fun ν ↦ B (a ν) (toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) := funext fun ν ↦
    (toLower (sub_le_self s (Nat.cast_nonneg k))).map_smul (a ν) (ρ ν)
  have hrhs_nn : 0 ≤ ∑ β ∈ multiIdxLe α,
      (multiIdxChoose α β : ℝ) * paramNorm q γ O a * paramSobolevNorm q γ s O ρ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine mul_sSup_image_le (pow_nonneg hγ _) hrhs_nn fun μ hμ ↦ ?_
  rw [hfn, B.multiIdxDeriv_bilinear hO (hac.of_le (by exact_mod_cast hα_q)) hcρk hμ]
  refine (mul_le_mul_of_nonneg_left (splitNorm_sum_le _ _ _) (pow_nonneg hγ _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  have hβ_le : β ≤ α := mem_multiIdxLe.1 hβ
  have hβ_ord : multiIdxOrder β ≤ k := multiIdxOrder_le_of_le hβ_le
  have hδ_ord : multiIdxOrder (α - β) ≤ k := multiIdxOrder_sub_le α β
  have hβ_q : multiIdxOrder β ≤ q := hβ_ord.trans hα_q
  have hδ_q : multiIdxOrder (α - β) ≤ q := hδ_ord.trans hα_q
  have hsδ : s - k ≤ s - multiIdxOrder (α - β) := sub_le_sub_left (Nat.cast_le.2 hδ_ord) s
  obtain ⟨hcρδ, _⟩ := (hasParamSobolevBound_iff q s O ρ).1 hρ (multiIdxOrder (α - β)) hδ_q
  have hv_eq : multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ =
      toLower hsδ (multiIdxDeriv O (α - β)
        (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ ν)) μ) := by
    have hfun : (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) =
        fun ν ↦ toLower hsδ
          (toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder (α - β)))) (ρ ν)) :=
      funext fun ν ↦ (toLower_toLower hsδ _ (ρ ν)).symm
    exact hfun ▸ multiIdxDeriv_toLower_eq hsδ hO hcρδ hμ
  have hpow : γ ^ multiIdxOrder α = γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β) := by
    rw [← multiIdxOrder_add_sub_of_le hβ_le, pow_add]
  have hB_eq : ∀ (c : ℂ) (v : FracSobolev (ι₁ ⊕ ι₂) (s - k)), B c v = c • v := fun _ _ ↦ rfl
  rw [show ((multiIdxChoose α β : ℝ) • B (multiIdxDeriv O β a μ) _) =
      (((multiIdxChoose α β : ℝ) : ℂ) * multiIdxDeriv O β a μ) •
        multiIdxDeriv O (α - β)
          (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ by
      rw [hB_eq, ← algebraMap_smul ℂ (multiIdxChoose α β : ℝ), smul_smul]; rfl,
    splitNorm_smul, norm_mul, Complex.norm_real, Real.norm_natCast, hpow]
  have ha_bd := term_le_paramNorm hγ ha hβ_q hμ
  have hρ_bd : γ ^ multiIdxOrder (α - β) * splitNorm (s - k) (multiIdxDeriv O (α - β)
      (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ) ≤
      paramSobolevNorm q γ s O ρ := by
    rw [hv_eq]
    exact (mul_le_mul_of_nonneg_left (splitNorm_toLower_le hsδ _) (pow_nonneg hγ _)).trans
      (term_le_paramSobolevNorm hγ hρ hδ_q hμ)
  calc (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
        ((multiIdxChoose α β : ℝ) * ‖multiIdxDeriv O β a μ‖ *
          splitNorm (s - k) (multiIdxDeriv O (α - β)
            (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ))
      = (multiIdxChoose α β : ℝ) * (γ ^ multiIdxOrder β * ‖multiIdxDeriv O β a μ‖) *
          (γ ^ multiIdxOrder (α - β) * splitNorm (s - k) (multiIdxDeriv O (α - β)
            (fun ν ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ ν)) μ)) := by ring
    _ ≤ (multiIdxChoose α β : ℝ) * paramNorm q γ O a * paramSobolevNorm q γ s O ρ :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha_bd (Nat.cast_nonneg _)) hρ_bd
          (mul_nonneg (pow_nonneg hγ _) (splitNorm_nonneg _ _))
          (mul_nonneg (Nat.cast_nonneg _) hna)

end SobolevAlgebra

/-! ### 3. Periodic Difference Quotients and Angular Derivatives in `W^{q,∞,γ}` -/

section PeriodicDiffQuotParam

namespace FracSobolev

private theorem abs_inr_le_torusSplitBracket {ι₁ : Type*} [Fintype ι₁]
    (p : ι₁ ⊕ Unit → ℤ) : |(p (.inr ()) : ℝ)| ≤ torusSplitBracket p := by
  have hr : |(p (.inr ()) : ℝ)| = ∑ j : Unit, |(p (Sum.inr j) : ℝ)| := by simp
  rw [hr, torusSplitBracket_apply]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Compatibility of `angleDerivCLM` with canonical inclusions `toLower`. -/
theorem toLower_angleDerivCLM {ι₁ : Type*} [Fintype ι₁] {r₁ r₂ : ℝ} (h : r₁ ≤ r₂)
    (hr₁ : 0 ≤ r₁) (f : FracSobolev (ι₁ ⊕ Unit) (r₂ + 1)) :
    toLower h (angleDerivCLM (hr₁.trans h) f) =
      angleDerivCLM hr₁ (toLower (by linarith : r₁ + 1 ≤ r₂ + 1) f) :=
  eq_of_mFourierCoeff_eq fun p ↦ by
    simp only [val_toLower, mFourierCoeff_angleDerivCLM]

/-- Compatibility of `sinDiffQuotSlice` with canonical inclusions `toLower`. -/
theorem toLower_sinDiffQuotSlice {ι₁ : Type*} [Fintype ι₁] (k : ℕ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂)
    (hr₁ : 0 ≤ r₁) (f : FracSobolev (ι₁ ⊕ Unit) (r₂ + k + 1)) (η : ℝ) :
    toLower h (sinDiffQuotSlice k (hr₁.trans h) f η) =
      sinDiffQuotSlice k hr₁ (toLower (by linarith : r₁ + k + 1 ≤ r₂ + k + 1) f) η :=
  eq_of_mFourierCoeff_eq fun p ↦ by
    simp only [val_toLower, mFourierCoeff_sinDiffQuotSlice, sinDiffQuotCoeff_apply]

/-- Constant-1 `splitNorm` bound for `angleDerivCLM`. -/
theorem splitNorm_angleDerivCLM_le {ι₁ : Type*} [Fintype ι₁] {r : ℝ} (hr : 0 ≤ r)
    (f : FracSobolev (ι₁ ⊕ Unit) (r + 1)) :
    splitNorm r (angleDerivCLM hr f) ≤ splitNorm (r + 1) f := by
  rw [splitNorm_apply, splitNorm_apply]
  refine Real.sqrt_le_sqrt ((summable_torusSplitBracket_mul_norm_sq _).tsum_le_tsum
    (fun p ↦ ?_) (summable_torusSplitBracket_mul_norm_sq f))
  rw [mFourierCoeff_angleDerivCLM, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow]
  have hsq : |(p (.inr ()) : ℝ)| ^ 2 ≤ torusSplitBracket p ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_inr_le_torusSplitBracket p) 2
  have hpow : torusSplitBracket p ^ (2 * r) * torusSplitBracket p ^ 2 =
      torusSplitBracket p ^ (2 * (r + 1)) := by
    rw [← Real.rpow_natCast (torusSplitBracket p) 2, ← torusSplitBracket_rpow_add]
    congr 1; push_cast; ring
  calc torusSplitBracket p ^ (2 * r) * (|(p (.inr ()) : ℝ)| ^ 2 * ‖mFourierCoeff f.val p‖ ^ 2)
      ≤ torusSplitBracket p ^ (2 * r) *
          (torusSplitBracket p ^ 2 * ‖mFourierCoeff f.val p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
          (torusSplitBracket_rpow_nonneg _ p)
    _ = torusSplitBracket p ^ (2 * (r + 1)) * ‖mFourierCoeff f.val p‖ ^ 2 := by
        rw [← mul_assoc, hpow]

/-- Uniform `splitNorm` bound for `sinDiffQuotSlice` on `FracSobolev (ι₁ ⊕ Unit) (r + k + 1)`. -/
theorem splitNorm_sinDiffQuotSlice_le {ι₁ : Type*} [Fintype ι₁] (k : ℕ) :
    ∃ C > 0, ∀ {r : ℝ} (hr : 0 ≤ r) (f : FracSobolev (ι₁ ⊕ Unit) (r + k + 1)) (η : ℝ),
      splitNorm r (sinDiffQuotSlice k hr f η) ≤ C * splitNorm (r + k + 1) f := by
  obtain ⟨C, _, hC⟩ := exists_norm_sinDiffQuotSymbol_le (ι := ι₁) k
  let C' : ℝ := max 1 C
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  refine ⟨C', hC'pos, fun {r} hr f η ↦ ?_⟩
  rw [splitNorm_apply, splitNorm_apply, ← Real.sqrt_sq hC'pos.le,
    ← Real.sqrt_mul (sq_nonneg C'), ← tsum_mul_left]
  refine Real.sqrt_le_sqrt ((summable_torusSplitBracket_mul_norm_sq _).tsum_le_tsum
    (fun p ↦ ?_) ((summable_torusSplitBracket_mul_norm_sq f).mul_left (C' ^ 2)))
  rw [mFourierCoeff_sinDiffQuotSlice, sinDiffQuotCoeff_apply, norm_mul]
  have hsym : ‖sinDiffQuotSymbol k η p‖ ≤ C' * torusSplitBracket p ^ (k + 1) :=
    (hC η p).trans (mul_le_mul (le_max_right 1 C)
      (pow_le_pow_left₀ (abs_nonneg _) (abs_inr_le_torusSplitBracket p) (k + 1))
      (pow_nonneg (abs_nonneg _) _) (le_trans zero_le_one (le_max_left 1 C)))
  have hsq : (‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖) ^ 2 ≤
      C' ^ 2 * ((torusSplitBracket p ^ (k + 1)) ^ 2 * ‖mFourierCoeff f.val p‖ ^ 2) := by
    have h1 := pow_le_pow_left₀
      (mul_nonneg (norm_nonneg (sinDiffQuotSymbol k η p)) (norm_nonneg (mFourierCoeff f.val p)))
      (mul_le_mul_of_nonneg_right hsym (norm_nonneg _)) 2
    exact h1.trans_eq (by ring)
  have hpow : torusSplitBracket p ^ (2 * r) * (torusSplitBracket p ^ (k + 1)) ^ 2 =
      torusSplitBracket p ^ (2 * (r + k + 1)) := by
    rw [← pow_mul, ← Real.rpow_natCast (torusSplitBracket p) ((k + 1) * 2),
      ← torusSplitBracket_rpow_add]
    congr 1; push_cast; ring
  calc torusSplitBracket p ^ (2 * r) *
        (‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖) ^ 2
      ≤ torusSplitBracket p ^ (2 * r) *
          (C' ^ 2 * ((torusSplitBracket p ^ (k + 1)) ^ 2 * ‖mFourierCoeff f.val p‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (torusSplitBracket_rpow_nonneg _ p)
    _ = C' ^ 2 * ((torusSplitBracket p ^ (2 * r) * (torusSplitBracket p ^ (k + 1)) ^ 2) *
          ‖mFourierCoeff f.val p‖ ^ 2) := by ring
    _ = C' ^ 2 * (torusSplitBracket p ^ (2 * (r + k + 1)) * ‖mFourierCoeff f.val p‖ ^ 2) := by
        rw [hpow]

/-- Uniform `splitNorm` bound for `sinDiffQuotSlice` controlled by `angleDerivCLM`. -/
theorem splitNorm_sinDiffQuotSlice_le_angleDeriv {ι₁ : Type*} [Fintype ι₁] (k : ℕ) :
    ∃ C > 0, ∀ {r : ℝ} (hr : 0 ≤ r) (f : FracSobolev (ι₁ ⊕ Unit) (r + k + 1)) (η : ℝ),
      splitNorm r (sinDiffQuotSlice k hr f η) ≤
        C * splitNorm (r + k) (angleDerivCLM (add_nonneg hr (Nat.cast_nonneg k)) f) := by
  obtain ⟨C, _, hC⟩ := exists_norm_sinDiffQuotSymbol_le (ι := ι₁) k
  let C' : ℝ := max 1 C
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  refine ⟨C', hC'pos, fun {r} hr f η ↦ ?_⟩
  let df := angleDerivCLM (add_nonneg hr (Nat.cast_nonneg k)) f
  rw [splitNorm_apply, splitNorm_apply, ← Real.sqrt_sq hC'pos.le,
    ← Real.sqrt_mul (sq_nonneg C'), ← tsum_mul_left]
  refine Real.sqrt_le_sqrt ((summable_torusSplitBracket_mul_norm_sq _).tsum_le_tsum
    (fun p ↦ ?_) ((summable_torusSplitBracket_mul_norm_sq df).mul_left (C' ^ 2)))
  rw [mFourierCoeff_sinDiffQuotSlice, sinDiffQuotCoeff_apply, norm_mul]
  by_cases hp : p (.inr ()) = 0
  · rw [sinDiffQuotSymbol_apply, ite_eq_left hp, norm_zero, zero_mul, sq, zero_mul, mul_zero]
    exact mul_nonneg (sq_nonneg C') (mul_nonneg (torusSplitBracket_rpow_nonneg _ p) (sq_nonneg _))
  · have hdf : ‖mFourierCoeff df.val p‖ = |(p (.inr ()) : ℝ)| * ‖mFourierCoeff f.val p‖ := by
      simp only [df, mFourierCoeff_angleDerivCLM, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast]
    have hsym : ‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖ ≤
        C' * (torusSplitBracket p ^ k * ‖mFourierCoeff df.val p‖) := by
      have h1 : ‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖ ≤
          C' * |(p (.inr ()) : ℝ)| ^ (k + 1) * ‖mFourierCoeff f.val p‖ :=
        mul_le_mul_of_nonneg_right ((hC η p).trans (mul_le_mul_of_nonneg_right
          (le_max_right 1 C) (pow_nonneg (abs_nonneg _) _))) (norm_nonneg _)
      have heq : C' * |(p (.inr ()) : ℝ)| ^ (k + 1) * ‖mFourierCoeff f.val p‖ =
          C' * (|(p (.inr ()) : ℝ)| ^ k * ‖mFourierCoeff df.val p‖) := by
        rw [pow_succ, hdf]; ring
      rw [heq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (abs_inr_le_torusSplitBracket p) k)
        (norm_nonneg _)) hC'pos.le)
    have hsq : (‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖) ^ 2 ≤
        C' ^ 2 * ((torusSplitBracket p ^ k) ^ 2 * ‖mFourierCoeff df.val p‖ ^ 2) :=
      (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsym 2).trans_eq (by ring)
    have hpow : torusSplitBracket p ^ (2 * r) * (torusSplitBracket p ^ k) ^ 2 =
        torusSplitBracket p ^ (2 * (r + k)) := by
      rw [← pow_mul, ← Real.rpow_natCast (torusSplitBracket p) (k * 2),
        ← torusSplitBracket_rpow_add]
      congr 1; push_cast; ring
    calc torusSplitBracket p ^ (2 * r) *
          (‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖) ^ 2
        ≤ torusSplitBracket p ^ (2 * r) *
            (C' ^ 2 * ((torusSplitBracket p ^ k) ^ 2 * ‖mFourierCoeff df.val p‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (torusSplitBracket_rpow_nonneg _ p)
      _ = C' ^ 2 * ((torusSplitBracket p ^ (2 * r) * (torusSplitBracket p ^ k) ^ 2) *
            ‖mFourierCoeff df.val p‖ ^ 2) := by ring
      _ = C' ^ 2 * (torusSplitBracket p ^ (2 * (r + k)) * ‖mFourierCoeff df.val p‖ ^ 2) := by
          rw [hpow]

end FracSobolev

open FracSobolev

/-- Closure of `W^{q,∞}(O, H^s)` under the angular derivative operator `angleDerivCLM`. -/
theorem HasParamSobolevBound.angleDerivCLM {p q : ℕ} {ι₁ : Type*} [Fintype ι₁]
    {s : ℝ} (hq : (q : ℝ) ≤ s) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ Unit) (s + 1)}
    (hρ : HasParamSobolevBound q (s + 1) O ρ) :
    HasParamSobolevBound q s O
      (fun μ ↦ UnitAddTorus.angleDerivCLM (le_trans (Nat.cast_nonneg q) hq) (ρ μ)) := by
  refine (hasParamSobolevBound_iff q s O _).2 fun m hm ↦ ?_
  have hmr : (m : ℝ) ≤ q := by exact_mod_cast hm
  have hsm : 0 ≤ s - m := by linarith
  let L : FracSobolev (ι₁ ⊕ Unit) (s + 1 - m) →L[ℂ] FracSobolev (ι₁ ⊕ Unit) (s - m) :=
    (UnitAddTorus.angleDerivCLM hsm).comp (toLower (by linarith : (s - m) + 1 ≤ s + 1 - m))
  obtain ⟨hc, hb⟩ := (hasParamSobolevBound_iff q (s + 1) O ρ).1 hρ m hm
  have hfn : (fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg m))
      (UnitAddTorus.angleDerivCLM (le_trans (Nat.cast_nonneg q) hq) (ρ μ))) =
      ⇑(L.restrictScalars ℝ) ∘
        fun μ ↦ toLower (sub_le_self (s + 1) (Nat.cast_nonneg m)) (ρ μ) := funext fun μ ↦ by
    dsimp only [Function.comp_apply, L]
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      toLower_angleDerivCLM (sub_le_self s (Nat.cast_nonneg m)) hsm, toLower_toLower]
  refine ⟨hfn ▸ hc.continuousLinearMap_comp (L.restrictScalars ℝ), fun α hα ↦ ?_⟩
  obtain ⟨B, hB⟩ := hb α hα
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [hfn, (L.restrictScalars ℝ).multiIdxDeriv_comp_left hO (by rw [hα]; exact hc) hμ]
  dsimp only [L]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply]
  refine (splitNorm_angleDerivCLM_le hsm _).trans ?_
  refine (splitNorm_toLower_le (by linarith : (s - m) + 1 ≤ s + 1 - m) _).trans ?_
  exact hB (mem_image_of_mem _ hμ)

/-- Constant-1 weighted parameter bound for `angleDerivCLM`. -/
theorem paramSobolevNorm_angleDerivCLM_le {p q : ℕ} {ι₁ : Type*} [Fintype ι₁]
    {γ s : ℝ} (hγ : 0 ≤ γ) (hq : (q : ℝ) ≤ s) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ Unit) (s + 1)}
    (hρ : HasParamSobolevBound q (s + 1) O ρ) :
    paramSobolevNorm q γ s O
        (fun μ ↦ UnitAddTorus.angleDerivCLM (le_trans (Nat.cast_nonneg q) hq) (ρ μ)) ≤
      paramSobolevNorm q γ (s + 1) O ρ := by
  rw [paramSobolevNorm_apply, paramSobolevNorm_apply]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hα_q : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  have hαr : (multiIdxOrder α : ℝ) ≤ q := by exact_mod_cast hα_q
  have hsm : 0 ≤ s - multiIdxOrder α := by linarith
  let L : FracSobolev (ι₁ ⊕ Unit) (s + 1 - multiIdxOrder α) →L[ℂ]
      FracSobolev (ι₁ ⊕ Unit) (s - multiIdxOrder α) :=
    (UnitAddTorus.angleDerivCLM hsm).comp
      (toLower (by linarith : (s - multiIdxOrder α) + 1 ≤ s + 1 - multiIdxOrder α))
  obtain ⟨hc, hb⟩ := (hasParamSobolevBound_iff q (s + 1) O ρ).1 hρ (multiIdxOrder α) hα_q
  have hfn : (fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
      (UnitAddTorus.angleDerivCLM (le_trans (Nat.cast_nonneg q) hq) (ρ μ))) =
      ⇑(L.restrictScalars ℝ) ∘
        fun μ ↦ toLower (sub_le_self (s + 1) (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ) :=
    funext fun μ ↦ by
      dsimp only [Function.comp_apply, L]
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        toLower_angleDerivCLM (sub_le_self s (Nat.cast_nonneg _)) hsm, toLower_toLower]
  refine mul_le_mul_of_nonneg_left (Real.sSup_le ?_ (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
    h ▸ splitNorm_nonneg _ _)) (pow_nonneg hγ _)
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [hfn, (L.restrictScalars ℝ).multiIdxDeriv_comp_left hO hc hμ]
  dsimp only [L]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply]
  refine ((splitNorm_angleDerivCLM_le hsm _).trans
    (splitNorm_toLower_le (by linarith : (s - multiIdxOrder α) + 1 ≤ s + 1 - multiIdxOrder α)
      _)).trans (le_csSup (hb α rfl) (mem_image_of_mem _ hμ))

/-- Closure of `W^{q,∞}(O, H^s)` under periodic sine difference-quotient slices
`sinDiffQuotSlice k`. -/
theorem HasParamSobolevBound.sinDiffQuotSlice {p q : ℕ} {ι₁ : Type*} [Fintype ι₁]
    (k : ℕ) {s : ℝ} (hq : (q : ℝ) ≤ s) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ Unit) (s + k + 1)}
    (hρ : HasParamSobolevBound q (s + k + 1) O ρ) (η : ℝ) :
    HasParamSobolevBound q s O
      (fun μ ↦ UnitAddTorus.sinDiffQuotSlice k (le_trans (Nat.cast_nonneg q) hq) (ρ μ) η) := by
  obtain ⟨C, hC0, hC⟩ := splitNorm_sinDiffQuotSlice_le (ι₁ := ι₁) k
  refine (hasParamSobolevBound_iff q s O _).2 fun m hm ↦ ?_
  have hmr : (m : ℝ) ≤ q := by exact_mod_cast hm
  have hsm : 0 ≤ s - m := by linarith
  let L : FracSobolev (ι₁ ⊕ Unit) (s + k + 1 - m) →L[ℂ] FracSobolev (ι₁ ⊕ Unit) (s - m) :=
    (sinDiffQuotSliceCLM k hsm η).comp
      (toLower (by linarith : (s - m) + k + 1 ≤ s + k + 1 - m))
  obtain ⟨hc, hb⟩ := (hasParamSobolevBound_iff q (s + k + 1) O ρ).1 hρ m hm
  have hfn : (fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg m))
      (UnitAddTorus.sinDiffQuotSlice k (le_trans (Nat.cast_nonneg q) hq) (ρ μ) η)) =
      ⇑(L.restrictScalars ℝ) ∘
        fun μ ↦ toLower (sub_le_self (s + k + 1) (Nat.cast_nonneg m)) (ρ μ) := funext fun μ ↦ by
    dsimp only [Function.comp_apply, L]
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      ← sinDiffQuotSlice_apply,
      toLower_sinDiffQuotSlice k (sub_le_self s (Nat.cast_nonneg m)) hsm, toLower_toLower]
  refine ⟨hfn ▸ hc.continuousLinearMap_comp (L.restrictScalars ℝ), fun α hα ↦ ?_⟩
  obtain ⟨B, hB⟩ := hb α hα
  refine ⟨C * max 0 B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [hfn, (L.restrictScalars ℝ).multiIdxDeriv_comp_left hO (by rw [hα]; exact hc) hμ]
  dsimp only [L]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
    ← sinDiffQuotSlice_apply]
  refine (hC hsm _ η).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  refine (splitNorm_toLower_le (by linarith : (s - m) + k + 1 ≤ s + k + 1 - m) _).trans ?_
  exact (hB (mem_image_of_mem _ hμ)).trans (le_max_right 0 B)

/-- Weighted parameter bound for periodic sine difference-quotient slices `sinDiffQuotSlice`. -/
theorem paramSobolevNorm_sinDiffQuotSlice_le {p : ℕ} {ι₁ : Type*} [Fintype ι₁] (k : ℕ) :
    ∃ C > 0, ∀ {q : ℕ} {γ s : ℝ} (hq : (q : ℝ) ≤ s), 0 ≤ γ → ∀ {O : Set (Fin p → ℝ)},
      IsOpen O → ∀ {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ Unit) (s + k + 1)} (η : ℝ),
      HasParamSobolevBound q (s + k + 1) O ρ →
      paramSobolevNorm q γ s O
          (fun μ ↦ UnitAddTorus.sinDiffQuotSlice k (le_trans (Nat.cast_nonneg q) hq) (ρ μ) η) ≤
        C * paramSobolevNorm q γ (s + k + 1) O ρ := by
  obtain ⟨C, hC0, hC⟩ := splitNorm_sinDiffQuotSlice_le (ι₁ := ι₁) k
  refine ⟨C, hC0, fun {q γ s} hq hγ {O} hO {ρ} η hρ ↦ ?_⟩
  rw [paramSobolevNorm_apply, paramSobolevNorm_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hα_q : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  have hαr : (multiIdxOrder α : ℝ) ≤ q := by exact_mod_cast hα_q
  have hsm : 0 ≤ s - multiIdxOrder α := by linarith
  let L : FracSobolev (ι₁ ⊕ Unit) (s + k + 1 - multiIdxOrder α) →L[ℂ]
      FracSobolev (ι₁ ⊕ Unit) (s - multiIdxOrder α) :=
    (sinDiffQuotSliceCLM k hsm η).comp
      (toLower (by linarith : (s - multiIdxOrder α) + k + 1 ≤ s + k + 1 - multiIdxOrder α))
  obtain ⟨hc, hb⟩ :=
    (hasParamSobolevBound_iff q (s + k + 1) O ρ).1 hρ (multiIdxOrder α) hα_q
  have hfn : (fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
      (UnitAddTorus.sinDiffQuotSlice k (le_trans (Nat.cast_nonneg q) hq) (ρ μ) η)) =
      ⇑(L.restrictScalars ℝ) ∘
        fun μ ↦ toLower (sub_le_self (s + k + 1) (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ) :=
    funext fun μ ↦ by
      dsimp only [Function.comp_apply, L]
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        ← sinDiffQuotSlice_apply,
        toLower_sinDiffQuotSlice k (sub_le_self s (Nat.cast_nonneg _)) hsm, toLower_toLower]
  rw [← mul_assoc, mul_comm C (γ ^ multiIdxOrder α), mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.sSup_le ?_ (mul_nonneg hC0.le
    (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _))) (pow_nonneg hγ _)
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [hfn, (L.restrictScalars ℝ).multiIdxDeriv_comp_left hO hc hμ]
  dsimp only [L]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
    ← sinDiffQuotSlice_apply]
  refine (hC hsm _ η).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  exact (splitNorm_toLower_le (by linarith : (s - multiIdxOrder α) + k + 1 ≤
    s + k + 1 - multiIdxOrder α) _).trans (le_csSup (hb α rfl) (mem_image_of_mem _ hμ))

/-- Weighted parameter bound for `sinDiffQuotSlice` controlled by the angular derivative
`angleDerivCLM`. -/
theorem paramSobolevNorm_sinDiffQuotSlice_le_angleDeriv {p : ℕ} {ι₁ : Type*} [Fintype ι₁]
    (k : ℕ) :
    ∃ C > 0, ∀ {q : ℕ} {γ s : ℝ} (hq : (q : ℝ) ≤ s), 0 ≤ γ → ∀ {O : Set (Fin p → ℝ)},
      IsOpen O → ∀ {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ Unit) (s + k + 1)} (η : ℝ),
      HasParamSobolevBound q (s + k + 1) O ρ →
      paramSobolevNorm q γ s O
          (fun μ ↦ UnitAddTorus.sinDiffQuotSlice k (le_trans (Nat.cast_nonneg q) hq) (ρ μ) η) ≤
        C * paramSobolevNorm q γ (s + k) O (fun μ ↦ UnitAddTorus.angleDerivCLM
          (add_nonneg (le_trans (Nat.cast_nonneg q) hq) (Nat.cast_nonneg k)) (ρ μ)) := by
  obtain ⟨C, hC0, hC⟩ := splitNorm_sinDiffQuotSlice_le_angleDeriv (ι₁ := ι₁) k
  refine ⟨C, hC0, fun {q γ s} hq hγ {O} hO {ρ} η hρ ↦ ?_⟩
  have hqsk : (q : ℝ) ≤ s + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg q) hq
  have hsk0 : 0 ≤ s + k := add_nonneg hs0 (Nat.cast_nonneg k)
  have had := hρ.angleDerivCLM hqsk hO
  rw [paramSobolevNorm_apply, paramSobolevNorm_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hα_q : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  have hαr : (multiIdxOrder α : ℝ) ≤ q := by exact_mod_cast hα_q
  have hsm : 0 ≤ s - multiIdxOrder α := by linarith
  let L : FracSobolev (ι₁ ⊕ Unit) (s + k + 1 - multiIdxOrder α) →L[ℂ]
      FracSobolev (ι₁ ⊕ Unit) (s - multiIdxOrder α) :=
    (sinDiffQuotSliceCLM k hsm η).comp
      (toLower (by linarith : (s - multiIdxOrder α) + k + 1 ≤ s + k + 1 - multiIdxOrder α))
  let L_ad : FracSobolev (ι₁ ⊕ Unit) (s + k - multiIdxOrder α) →L[ℂ]
      FracSobolev (ι₁ ⊕ Unit) ((s - multiIdxOrder α) + k) :=
    toLower (by linarith : (s - multiIdxOrder α) + k ≤ s + k - multiIdxOrder α)
  obtain ⟨hc, _⟩ := (hasParamSobolevBound_iff q (s + k + 1) O ρ).1 hρ (multiIdxOrder α) hα_q
  obtain ⟨hc_ad, hb_ad⟩ :=
    (hasParamSobolevBound_iff q (s + k) O _).1 had (multiIdxOrder α) hα_q
  have hfn : (fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
      (UnitAddTorus.sinDiffQuotSlice k hs0 (ρ μ) η)) =
      ⇑(L.restrictScalars ℝ) ∘
        fun μ ↦ toLower (sub_le_self (s + k + 1) (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ) :=
    funext fun μ ↦ by
      dsimp only [Function.comp_apply, L]
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        ← sinDiffQuotSlice_apply,
        toLower_sinDiffQuotSlice k (sub_le_self s (Nat.cast_nonneg _)) hsm, toLower_toLower]
  have hfn_ad : ⇑(L_ad.restrictScalars ℝ) ∘ (fun μ ↦ toLower (sub_le_self (s + k)
      (Nat.cast_nonneg (multiIdxOrder α))) (UnitAddTorus.angleDerivCLM hsk0 (ρ μ))) =
      ⇑(((UnitAddTorus.angleDerivCLM (add_nonneg hsm (Nat.cast_nonneg k))).comp
        (toLower (by linarith : (s - multiIdxOrder α) + k + 1 ≤
          s + k + 1 - multiIdxOrder α))).restrictScalars ℝ) ∘
        fun μ ↦ toLower (sub_le_self (s + k + 1) (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ) :=
    funext fun μ ↦ by
      dsimp only [Function.comp_apply, L_ad]
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.comp_apply, toLower_toLower,
        toLower_angleDerivCLM _ (add_nonneg hsm (Nat.cast_nonneg k)), toLower_toLower]
  rw [← mul_assoc, mul_comm C (γ ^ multiIdxOrder α), mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.sSup_le ?_ (mul_nonneg hC0.le
    (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _))) (pow_nonneg hγ _)
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [hfn, (L.restrictScalars ℝ).multiIdxDeriv_comp_left hO hc hμ]
  dsimp only [L]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
    ← sinDiffQuotSlice_apply]
  refine (hC hsm _ η).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  have heq_ad : UnitAddTorus.angleDerivCLM (add_nonneg hsm (Nat.cast_nonneg k))
      (toLower (by linarith : (s - multiIdxOrder α) + k + 1 ≤ s + k + 1 - multiIdxOrder α)
        (multiIdxDeriv O α (fun μ' ↦ toLower (sub_le_self (s + k + 1)
          (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ')) μ)) =
      L_ad (multiIdxDeriv O α (fun μ' ↦ toLower (sub_le_self (s + k)
        (Nat.cast_nonneg (multiIdxOrder α))) (UnitAddTorus.angleDerivCLM hsk0 (ρ μ'))) μ) := by
    have h1 := ((UnitAddTorus.angleDerivCLM (add_nonneg hsm (Nat.cast_nonneg k))).comp
      (toLower (by linarith : (s - multiIdxOrder α) + k + 1 ≤
        s + k + 1 - multiIdxOrder α))).restrictScalars ℝ |>.multiIdxDeriv_comp_left hO hc hμ
    have h2 := (L_ad.restrictScalars ℝ).multiIdxDeriv_comp_left hO hc_ad hμ
    change _ = _ at h1 h2
    rw [← ContinuousLinearMap.coe_restrictScalars' (R := ℝ) L_ad, ← h2, hfn_ad, h1,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply]
  rw [heq_ad]
  exact (splitNorm_toLower_le (by linarith : (s - multiIdxOrder α) + k ≤
    s + k - multiIdxOrder α) _).trans (le_csSup (hb_ad α rfl) (mem_image_of_mem _ hμ))

end PeriodicDiffQuotParam

end UnitAddTorus
