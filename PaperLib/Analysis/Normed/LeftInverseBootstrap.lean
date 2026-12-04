module

public import PaperLib.Analysis.Normed.NeumannExpansion
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Perturbed Bounded Left Inverses and Two-Space Regularity Bootstrap

This module develops quantitative perturbation theory for bounded left inverses of continuous
linear operators between normed and Banach spaces, together with a two-space regularity bootstrap
principle (the abstract Banach-space mechanism underlying Schauder, elliptic, and Sobolev upgrade
arguments).

Given Banach/normed spaces `E` and `F` over a nontrivially normed field `𝕜`, operators
`D₀ K : E →L[𝕜] F`, and a bounded left inverse `P₀ : F →L[𝕜] E` satisfying `P₀.comp D₀ = 1`
and `‖P₀.comp K‖ < 1`, the Neumann inverse `Ring.inverse (1 + P₀.comp K)` yields an explicit
bounded left inverse `perturbedLeftInverse P₀ K := (Ring.inverse (1 + P₀.comp K)).comp P₀` of
`D₀ + K`, together with explicit operator-norm bounds, quantitative lower bounds, injectivity,
and a pointwise subset/submodule retraction variant.

When two scales `(E_high, F_high)` and `(E_low, F_low)` are linked by continuous injective linear
embeddings `ιE : E_high →L[𝕜] E_low` and `ιF : F_high →L[𝕜] F_low` intertwining compatible
operators and left inverses with contraction norm `< 1` at both scales, every low-regularity
solution `b : E_low` whose right-hand side lies in the image of `ιF` lifts uniquely to a
high-regularity solution `c : E_high` satisfying `ιE c = b` and the corresponding high-scale
equation, with explicit high-scale norm control.

## Main declarations

- `ContinuousLinearMap.perturbedLeftInverse`: explicit Neumann-series perturbed left inverse
  `(Ring.inverse (1 + P₀.comp K)).comp P₀`.
- `ContinuousLinearMap.perturbedLeftInverse_def`,
  `ContinuousLinearMap.perturbedLeftInverse_apply`,
  `ContinuousLinearMap.perturbedLeftInverse_zero_right`,
  `ContinuousLinearMap.norm_perturbedLeftInverse_le`: definitional, evaluation, unperturbed, and
  quantitative operator-norm API for `perturbedLeftInverse`.
- `ContinuousLinearMap.perturbedLeftInverse_comp_add`,
  `ContinuousLinearMap.perturbedLeftInverse_apply_add`,
  `ContinuousLinearMap.hasLeftInverse_add_of_norm_comp_lt_one`,
  `ContinuousLinearMap.norm_le_of_leftInverse_add`,
  `ContinuousLinearMap.injective_add_of_norm_comp_lt_one`: left-invertibility, quantitative
  coercivity lower bound, and injectivity of `D₀ + K`.
- `ContinuousLinearMap.perturbedLeftInverse_apply_add_of_mem`,
  `ContinuousLinearMap.norm_le_of_mem_leftInverse_add`,
  `ContinuousLinearMap.injOn_add_of_norm_comp_lt_one`: pointwise subset/submodule retraction,
  coercivity, and injectivity on a subset `S : Set E`.
- `ContinuousLinearMap.comp_one_add_comp_eq`,
  `ContinuousLinearMap.comp_eq_id_of_intertwining`,
  `ContinuousLinearMap.existsUnique_lift_of_add_comp_eq`,
  `ContinuousLinearMap.eq_inverse_one_add_of_lift_add_comp_eq`,
  `ContinuousLinearMap.norm_le_of_lift_add_comp_eq`: two-space regularity bootstrap for
  compatibility-intertwined perturbation equations `(1 + P ∘ N) b = P (ιF f)`.
- `ContinuousLinearMap.existsUnique_lift_of_add_apply_eq`,
  `ContinuousLinearMap.eq_perturbedLeftInverse_of_lift_add_apply_eq`,
  `ContinuousLinearMap.norm_le_of_lift_add_apply_eq`: direct two-space regularity bootstrap for
  perturbed operator equations `(D₀_low + K_low) b = ιF f`.
- `ContinuousLinearMap.euclideanFinTwo_perturbedLeftInverse_witness`,
  `ContinuousLinearMap.real_to_euclideanFinTwo_bootstrap_witness`,
  `ContinuousLinearMap.not_hasLeftInverse_euclideanFinTwo_norm_eq_one`: domain-authentic
  nontrivial positive witnesses and sharpness counterexample at `‖P₀.comp K‖ = 1`.
-/

@[expose] public section

namespace ContinuousLinearMap

/-! ### Perturbed Bounded Left Inverses via Neumann Expansion -/

section PerturbedLeftInverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Neumann-series perturbed left inverse `(1 + P₀ ∘ K)⁻¹ ∘ P₀` associated with a bounded
operator `P₀ : F →L[𝕜] E` and perturbation `K : E →L[𝕜] F`. When `P₀ ∘ D₀ = 1` and
`‖P₀ ∘ K‖ < 1`, this operator is a bounded left inverse of `D₀ + K`. -/
noncomputable def perturbedLeftInverse (P₀ : F →L[𝕜] E) (K : E →L[𝕜] F) : F →L[𝕜] E :=
  (Ring.inverse (1 + P₀.comp K)).comp P₀

/-- Definitional unfolding of `perturbedLeftInverse`. -/
theorem perturbedLeftInverse_def (P₀ : F →L[𝕜] E) (K : E →L[𝕜] F) :
    perturbedLeftInverse P₀ K = (Ring.inverse (1 + P₀.comp K)).comp P₀ :=
  rfl

@[simp, grind =]
theorem perturbedLeftInverse_apply (P₀ : F →L[𝕜] E) (K : E →L[𝕜] F) (y : F) :
    perturbedLeftInverse P₀ K y = Ring.inverse (1 + P₀.comp K) (P₀ y) :=
  rfl

@[simp, grind =]
theorem perturbedLeftInverse_zero_right (P₀ : F →L[𝕜] E) :
    perturbedLeftInverse P₀ 0 = P₀ := by
  rw [perturbedLeftInverse_def, comp_zero, add_zero, Ring.inverse_one]
  exact id_comp P₀

section CompleteDomain

variable [CompleteSpace E]

/-- Quantitative operator-norm bound for `perturbedLeftInverse P₀ K`: whenever `‖P₀.comp K‖ < 1`,
`‖perturbedLeftInverse P₀ K‖ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖`. -/
theorem norm_perturbedLeftInverse_le {P₀ : F →L[𝕜] E} {K : E →L[𝕜] F}
    (hK : ‖P₀.comp K‖ < 1) :
    ‖perturbedLeftInverse P₀ K‖ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ := by
  by_cases hE : Subsingleton E
  · have hzero : perturbedLeftInverse P₀ K = 0 := by
      ext y
      exact Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hK.le)) (norm_nonneg P₀)
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    rw [perturbedLeftInverse_def]
    calc ‖(Ring.inverse (1 + P₀.comp K)).comp P₀‖
        ≤ ‖Ring.inverse (1 + P₀.comp K)‖ * ‖P₀‖ := opNorm_comp_le _ _
      _ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ := by
          gcongr
          exact NormedRing.norm_inverse_one_add_le hK

/-- If `P₀.comp D₀ = 1` and `‖P₀.comp K‖ < 1`, then `perturbedLeftInverse P₀ K` is a bounded left
inverse of `D₀ + K`. -/
theorem perturbedLeftInverse_comp_add {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    (hP₀ : P₀.comp D₀ = ContinuousLinearMap.id 𝕜 E) (hK : ‖P₀.comp K‖ < 1) :
    (perturbedLeftInverse P₀ K).comp (D₀ + K) = ContinuousLinearMap.id 𝕜 E := by
  have hunit : IsUnit (1 + P₀.comp K) := NormedRing.isUnit_one_add_of_norm_lt_one hK
  have hmul : Ring.inverse (1 + P₀.comp K) * (1 + P₀.comp K) = 1 :=
    Ring.inverse_mul_cancel (1 + P₀.comp K) hunit
  have hfactor : P₀.comp (D₀ + K) = 1 + P₀.comp K := by
    rw [comp_add, hP₀]
    rfl
  rw [perturbedLeftInverse_def, comp_assoc, hfactor]
  exact hmul

/-- Pointwise left-inverse identity: if `P₀.comp D₀ = 1` and `‖P₀.comp K‖ < 1`, then
`perturbedLeftInverse P₀ K ((D₀ + K) a) = a` for all `a : E`. -/
theorem perturbedLeftInverse_apply_add {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    (hP₀ : P₀.comp D₀ = ContinuousLinearMap.id 𝕜 E) (hK : ‖P₀.comp K‖ < 1) (a : E) :
    perturbedLeftInverse P₀ K ((D₀ + K) a) = a := by
  have h := DFunLike.congr_fun (perturbedLeftInverse_comp_add hP₀ hK) a
  simpa only [comp_apply, id_apply] using h

/-- If `P₀.comp D₀ = 1` and `‖P₀.comp K‖ < 1`, then `D₀ + K` admits a continuous left inverse. -/
theorem hasLeftInverse_add_of_norm_comp_lt_one {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    (hP₀ : P₀.comp D₀ = ContinuousLinearMap.id 𝕜 E) (hK : ‖P₀.comp K‖ < 1) :
    (D₀ + K).HasLeftInverse :=
  ⟨perturbedLeftInverse P₀ K, perturbedLeftInverse_apply_add hP₀ hK⟩

/-- Quantitative coercivity lower bound for `D₀ + K`: if `P₀.comp D₀ = 1` and `‖P₀.comp K‖ < 1`,
then `‖a‖ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ * ‖(D₀ + K) a‖` for every `a : E`. -/
theorem norm_le_of_leftInverse_add {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    (hP₀ : P₀.comp D₀ = ContinuousLinearMap.id 𝕜 E) (hK : ‖P₀.comp K‖ < 1) (a : E) :
    ‖a‖ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ * ‖(D₀ + K) a‖ := by
  calc ‖a‖ = ‖perturbedLeftInverse P₀ K ((D₀ + K) a)‖ := by
        rw [perturbedLeftInverse_apply_add hP₀ hK a]
    _ ≤ ‖perturbedLeftInverse P₀ K‖ * ‖(D₀ + K) a‖ := le_opNorm _ _
    _ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ * ‖(D₀ + K) a‖ := by
        gcongr
        exact norm_perturbedLeftInverse_le hK

/-- If `P₀.comp D₀ = 1` and `‖P₀.comp K‖ < 1`, then `D₀ + K` is injective. -/
theorem injective_add_of_norm_comp_lt_one {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    (hP₀ : P₀.comp D₀ = ContinuousLinearMap.id 𝕜 E) (hK : ‖P₀.comp K‖ < 1) :
    Function.Injective (D₀ + K) :=
  Function.LeftInverse.injective (perturbedLeftInverse_apply_add hP₀ hK)

/-- Subset/submodule retraction identity: if `P₀ (D₀ a) = a` for every `a ∈ S` and
`‖P₀.comp K‖ < 1`, then `perturbedLeftInverse P₀ K ((D₀ + K) a) = a` for every `a ∈ S`. -/
theorem perturbedLeftInverse_apply_add_of_mem {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    {S : Set E} (hP₀ : ∀ a ∈ S, P₀ (D₀ a) = a) (hK : ‖P₀.comp K‖ < 1) {a : E} (ha : a ∈ S) :
    perturbedLeftInverse P₀ K ((D₀ + K) a) = a := by
  have hunit : IsUnit (1 + P₀.comp K) := NormedRing.isUnit_one_add_of_norm_lt_one hK
  have hmul : Ring.inverse (1 + P₀.comp K) * (1 + P₀.comp K) = 1 :=
    Ring.inverse_mul_cancel (1 + P₀.comp K) hunit
  have harg : P₀ ((D₀ + K) a) = (1 + P₀.comp K) a := by
    rw [add_apply, map_add, hP₀ a ha]
    rfl
  rw [perturbedLeftInverse_apply, harg]
  change (Ring.inverse (1 + P₀.comp K) * (1 + P₀.comp K)) a = a
  rw [hmul]
  rfl

/-- Subset/submodule quantitative coercivity bound: if `P₀ (D₀ a) = a` for all `a ∈ S` and
`‖P₀.comp K‖ < 1`, then `‖a‖ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ * ‖(D₀ + K) a‖` for every `a ∈ S`. -/
theorem norm_le_of_mem_leftInverse_add {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    {S : Set E} (hP₀ : ∀ a ∈ S, P₀ (D₀ a) = a) (hK : ‖P₀.comp K‖ < 1) {a : E} (ha : a ∈ S) :
    ‖a‖ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ * ‖(D₀ + K) a‖ := by
  calc ‖a‖ = ‖perturbedLeftInverse P₀ K ((D₀ + K) a)‖ := by
        rw [perturbedLeftInverse_apply_add_of_mem hP₀ hK ha]
    _ ≤ ‖perturbedLeftInverse P₀ K‖ * ‖(D₀ + K) a‖ := le_opNorm _ _
    _ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ * ‖(D₀ + K) a‖ := by
        gcongr
        exact norm_perturbedLeftInverse_le hK

/-- Subset/submodule injectivity: if `P₀ (D₀ a) = a` for all `a ∈ S` and `‖P₀.comp K‖ < 1`, then
`D₀ + K` is injective on `S`. -/
theorem injOn_add_of_norm_comp_lt_one {D₀ K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    {S : Set E} (hP₀ : ∀ a ∈ S, P₀ (D₀ a) = a) (hK : ‖P₀.comp K‖ < 1) :
    Set.InjOn (D₀ + K) S := by
  intro a ha b hb hab
  have h1 := perturbedLeftInverse_apply_add_of_mem hP₀ hK ha
  have h2 := perturbedLeftInverse_apply_add_of_mem hP₀ hK hb
  rw [hab] at h1
  exact h1.symm.trans h2

end CompleteDomain

end PerturbedLeftInverse

/-! ### Two-Space Regularity Bootstrap -/

section TwoSpaceBootstrap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E_high : Type*} [NormedAddCommGroup E_high] [NormedSpace 𝕜 E_high]
variable {E_low : Type*} [NormedAddCommGroup E_low] [NormedSpace 𝕜 E_low]
variable {F_high : Type*} [NormedAddCommGroup F_high] [NormedSpace 𝕜 F_high]
variable {F_low : Type*} [NormedAddCommGroup F_low] [NormedSpace 𝕜 F_low]

/-- Intertwining identity for Neumann perturbations across two scales: if `ιE.comp P_high =
P_low.comp ιF` and `ιF.comp N_high = N_low.comp ιE`, then
`ιE.comp (1 + P_high.comp N_high) = (1 + P_low.comp N_low).comp ιE`. -/
theorem comp_one_add_comp_eq {ιE : E_high →L[𝕜] E_low} {ιF : F_high →L[𝕜] F_low}
    {P_high : F_high →L[𝕜] E_high} {N_high : E_high →L[𝕜] F_high}
    {P_low : F_low →L[𝕜] E_low} {N_low : E_low →L[𝕜] F_low}
    (hP : ιE.comp P_high = P_low.comp ιF) (hN : ιF.comp N_high = N_low.comp ιE) :
    ιE.comp (1 + P_high.comp N_high) = (1 + P_low.comp N_low).comp ιE := by
  calc ιE.comp (1 + P_high.comp N_high)
      = ιE + ιE.comp (P_high.comp N_high) := by rw [comp_add]; rfl
    _ = ιE + (ιE.comp P_high).comp N_high := by rw [comp_assoc]
    _ = ιE + (P_low.comp ιF).comp N_high := by rw [hP]
    _ = ιE + P_low.comp (ιF.comp N_high) := by rw [comp_assoc]
    _ = ιE + P_low.comp (N_low.comp ιE) := by rw [hN]
    _ = ιE + (P_low.comp N_low).comp ιE := by rw [comp_assoc]
    _ = (1 + P_low.comp N_low).comp ιE := by rw [add_comp]; rfl

/-- Compatibility inheritance of left inverses: if `ιE` is injective, `P_low.comp D₀_low = id`,
`ιE.comp P_high = P_low.comp ιF`, and `ιF.comp D₀_high = D₀_low.comp ιE`, then automatically
`P_high.comp D₀_high = id`. -/
theorem comp_eq_id_of_intertwining {ιE : E_high →L[𝕜] E_low} {ιF : F_high →L[𝕜] F_low}
    {D₀_high : E_high →L[𝕜] F_high} {D₀_low : E_low →L[𝕜] F_low}
    {P_high : F_high →L[𝕜] E_high} {P_low : F_low →L[𝕜] E_low}
    (hιE : Function.Injective ιE)
    (hP_low : P_low.comp D₀_low = ContinuousLinearMap.id 𝕜 E_low)
    (hP : ιE.comp P_high = P_low.comp ιF) (hD : ιF.comp D₀_high = D₀_low.comp ιE) :
    P_high.comp D₀_high = ContinuousLinearMap.id 𝕜 E_high := by
  ext x
  apply hιE
  have h1 := DFunLike.congr_fun hP (D₀_high x)
  have h2 := DFunLike.congr_fun hD x
  have h3 := DFunLike.congr_fun hP_low (ιE x)
  simp only [comp_apply, id_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

section CompleteScales

variable [CompleteSpace E_high]

/-- Explicit Neumann-inverse formula for a high-regularity solution `c : E_high` to
`(1 + P_high.comp N_high) c = P_high f` when `‖P_high.comp N_high‖ < 1`. -/
theorem eq_inverse_one_add_of_lift_add_comp_eq {P_high : F_high →L[𝕜] E_high}
    {N_high : E_high →L[𝕜] F_high} (hhigh : ‖P_high.comp N_high‖ < 1)
    {f : F_high} {c : E_high} (hc : (1 + P_high.comp N_high) c = P_high f) :
    c = Ring.inverse (1 + P_high.comp N_high) (P_high f) :=
  eq_inverse_one_add_of_add_eq hhigh hc

/-- Quantitative high-scale norm bound for any high-regularity solution `c : E_high` to
`(1 + P_high.comp N_high) c = P_high f` when `‖P_high.comp N_high‖ < 1`. -/
theorem norm_le_of_lift_add_comp_eq {P_high : F_high →L[𝕜] E_high}
    {N_high : E_high →L[𝕜] F_high} (hhigh : ‖P_high.comp N_high‖ < 1)
    {f : F_high} {c : E_high} (hc : (1 + P_high.comp N_high) c = P_high f) :
    ‖c‖ ≤ (1 - ‖P_high.comp N_high‖)⁻¹ * ‖P_high‖ * ‖f‖ := by
  have hce : c = perturbedLeftInverse P_high N_high f :=
    eq_inverse_one_add_of_add_eq hhigh hc
  rw [hce]
  calc ‖perturbedLeftInverse P_high N_high f‖
      ≤ ‖perturbedLeftInverse P_high N_high‖ * ‖f‖ := le_opNorm _ f
    _ ≤ (1 - ‖P_high.comp N_high‖)⁻¹ * ‖P_high‖ * ‖f‖ := by
        gcongr
        exact norm_perturbedLeftInverse_le hhigh

/-- Explicit `perturbedLeftInverse` formula for any high-regularity lift solving
`(D₀_high + K_high) c = f` under `P_high.comp D₀_high = 1` and `‖P_high.comp K_high‖ < 1`. -/
theorem eq_perturbedLeftInverse_of_lift_add_apply_eq
    {D₀_high K_high : E_high →L[𝕜] F_high} {P_high : F_high →L[𝕜] E_high}
    (hP_high : P_high.comp D₀_high = ContinuousLinearMap.id 𝕜 E_high)
    (hK_high : ‖P_high.comp K_high‖ < 1) {f : F_high} {c : E_high}
    (hc : (D₀_high + K_high) c = f) :
    c = perturbedLeftInverse P_high K_high f := by
  rw [← hc, perturbedLeftInverse_apply_add hP_high hK_high c]

/-- Quantitative high-scale norm bound for any high-regularity solution `c : E_high` to
`(D₀_high + K_high) c = f` when `P_high.comp D₀_high = 1` and `‖P_high.comp K_high‖ < 1`. -/
theorem norm_le_of_lift_add_apply_eq
    {D₀_high K_high : E_high →L[𝕜] F_high} {P_high : F_high →L[𝕜] E_high}
    (hP_high : P_high.comp D₀_high = ContinuousLinearMap.id 𝕜 E_high)
    (hK_high : ‖P_high.comp K_high‖ < 1) {f : F_high} {c : E_high}
    (hc : (D₀_high + K_high) c = f) :
    ‖c‖ ≤ (1 - ‖P_high.comp K_high‖)⁻¹ * ‖P_high‖ * ‖f‖ := by
  simpa only [hc] using norm_le_of_leftInverse_add hP_high hK_high c

variable [CompleteSpace E_low]

/-- Two-space regularity bootstrap for Neumann equations: given continuous linear maps
`ιE : E_high →L[𝕜] E_low` (injective) and `ιF : F_high →L[𝕜] F_low` intertwining compatible
operators `P_high, N_high` and `P_low, N_low` with `‖P_high.comp N_high‖ < 1` and
`‖P_low.comp N_low‖ < 1`, any low-regularity solution `b : E_low` to
`(1 + P_low.comp N_low) b = P_low (ιF f)` lifts uniquely to a high-regularity solution
`c : E_high` satisfying `(1 + P_high.comp N_high) c = P_high f` and `ιE c = b`. -/
theorem existsUnique_lift_of_add_comp_eq {ιE : E_high →L[𝕜] E_low} {ιF : F_high →L[𝕜] F_low}
    {P_high : F_high →L[𝕜] E_high} {N_high : E_high →L[𝕜] F_high}
    {P_low : F_low →L[𝕜] E_low} {N_low : E_low →L[𝕜] F_low}
    (hιE : Function.Injective ιE)
    (hhigh : ‖P_high.comp N_high‖ < 1) (hlow : ‖P_low.comp N_low‖ < 1)
    (hP : ιE.comp P_high = P_low.comp ιF) (hN : ιF.comp N_high = N_low.comp ιE)
    {f : F_high} {b : E_low} (hb : (1 + P_low.comp N_low) b = P_low (ιF f)) :
    ∃! c : E_high, (1 + P_high.comp N_high) c = P_high f ∧ ιE c = b := by
  obtain ⟨c, hc, _⟩ := existsUnique_add_comp_eq hhigh (P_high f)
  have hιc_eq : (1 + P_low.comp N_low) (ιE c) = P_low (ιF f) := by
    have h1 := DFunLike.congr_fun (comp_one_add_comp_eq hP hN) c
    have h2 := DFunLike.congr_fun hP f
    simp only [comp_apply] at h1 h2
    rw [← h1, hc, h2]
  have hιc : ιE c = b :=
    (existsUnique_add_comp_eq hlow (P_low (ιF f))).unique hιc_eq hb
  refine ⟨c, ⟨hc, hιc⟩, fun c' hc' ↦ hιE (hc'.2.trans hιc.symm)⟩

/-- Two-space regularity bootstrap for perturbed operator equations: given continuous injective
linear embeddings `ιE : E_high →L[𝕜] E_low` and `ιF : F_high →L[𝕜] F_low` intertwining compatible
operators `D₀_high, K_high, P_high` and `D₀_low, K_low, P_low` with `P_low.comp D₀_low = 1`
(which automatically implies `P_high.comp D₀_high = 1` by `comp_eq_id_of_intertwining`),
`‖P_high.comp K_high‖ < 1`, and `‖P_low.comp K_low‖ < 1`, any low-regularity solution `b : E_low`
to `(D₀_low + K_low) b = ιF f` lifts uniquely to a high-regularity solution `c : E_high`
satisfying `ιE c = b` and `(D₀_high + K_high) c = f`. -/
theorem existsUnique_lift_of_add_apply_eq {ιE : E_high →L[𝕜] E_low} {ιF : F_high →L[𝕜] F_low}
    {D₀_high K_high : E_high →L[𝕜] F_high} {D₀_low K_low : E_low →L[𝕜] F_low}
    {P_high : F_high →L[𝕜] E_high} {P_low : F_low →L[𝕜] E_low}
    (hιE : Function.Injective ιE) (hιF : Function.Injective ιF)
    (hP_low : P_low.comp D₀_low = ContinuousLinearMap.id 𝕜 E_low)
    (hK_high : ‖P_high.comp K_high‖ < 1) (hK_low : ‖P_low.comp K_low‖ < 1)
    (hP : ιE.comp P_high = P_low.comp ιF)
    (hD : ιF.comp D₀_high = D₀_low.comp ιE) (hK : ιF.comp K_high = K_low.comp ιE)
    {f : F_high} {b : E_low} (hb : (D₀_low + K_low) b = ιF f) :
    ∃! c : E_high, ιE c = b ∧ (D₀_high + K_high) c = f := by
  have hb_neumann : (1 + P_low.comp K_low) b = P_low (ιF f) := by
    have hP_low_b : P_low (D₀_low b) = b := by
      simpa only [comp_apply, id_apply] using DFunLike.congr_fun hP_low b
    calc (1 + P_low.comp K_low) b
        = b + P_low (K_low b) := rfl
      _ = P_low (D₀_low b) + P_low (K_low b) := by rw [hP_low_b]
      _ = P_low ((D₀_low + K_low) b) := by rw [add_apply, map_add]
      _ = P_low (ιF f) := by rw [hb]
  obtain ⟨c, ⟨_, hιc⟩, _⟩ :=
    existsUnique_lift_of_add_comp_eq hιE hK_high hK_low hP hK hb_neumann
  have hιF_eq : ιF ((D₀_high + K_high) c) = ιF f := by
    have h1 := DFunLike.congr_fun hD c
    have h2 := DFunLike.congr_fun hK c
    simp only [comp_apply] at h1 h2
    calc ιF ((D₀_high + K_high) c)
        = ιF (D₀_high c) + ιF (K_high c) := by rw [add_apply, map_add]
      _ = D₀_low (ιE c) + K_low (ιE c) := by rw [h1, h2]
      _ = (D₀_low + K_low) b := by rw [hιc, add_apply]
      _ = ιF f := hb
  have hc_eq : (D₀_high + K_high) c = f := hιF hιF_eq
  refine ⟨c, ⟨hιc, hc_eq⟩, fun c' hc' ↦ hιE (hc'.1.trans hιc.symm)⟩

end CompleteScales

end TwoSpaceBootstrap

/-! ### Domain-Authentic Nontrivial Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: perturbing `D₀ = id` by
`K = (1 / 2) • id` with `P₀ = id` satisfies `‖P₀.comp K‖ = 1 / 2 < 1`, yields an explicit bounded
left inverse `perturbedLeftInverse P₀ K` satisfying `(perturbedLeftInverse P₀ K) ∘ (D₀ + K) = id`,
and obeys the quantitative coercivity bound at `a = EuclideanSpace.single 0 1`. -/
theorem euclideanFinTwo_perturbedLeftInverse_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let D₀ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let P₀ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let K : E →L[ℝ] E := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E
    let a : E := EuclideanSpace.single 0 1
    P₀.comp D₀ = ContinuousLinearMap.id ℝ E ∧
      ‖P₀.comp K‖ < 1 ∧
      (perturbedLeftInverse P₀ K).comp (D₀ + K) = ContinuousLinearMap.id ℝ E ∧
      Function.Injective (D₀ + K) ∧
      ‖a‖ ≤ (1 - ‖P₀.comp K‖)⁻¹ * ‖P₀‖ * ‖(D₀ + K) a‖ := by
  intro E D₀ P₀ K a
  have hP₀ : P₀.comp D₀ = ContinuousLinearMap.id ℝ E := comp_id _
  have hK : ‖P₀.comp K‖ < 1 := by
    change ‖(ContinuousLinearMap.id ℝ E).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)‖ < 1
    rw [id_comp, norm_smul, norm_id]
    norm_num
  exact ⟨hP₀, hK, perturbedLeftInverse_comp_add hP₀ hK,
    injective_add_of_norm_comp_lt_one hP₀ hK,
    norm_le_of_leftInverse_add hP₀ hK a⟩

/-- Concrete two-space regularity bootstrap witness embedding `E_high = ℝ` into
`E_low = EuclideanSpace ℝ (Fin 2)` via the first coordinate: for `D₀ = id`, `P = id`, and
`K = (1 / 2) • id` at both scales, the low-regularity solution `b = (2 / 3) • e₀` to
`(D₀_low + K_low) b = ι e₀` lifts uniquely to `c = 2 / 3 : ℝ` with `ι c = b` and
`(D₀_high + K_high) c = 1`. -/
theorem real_to_euclideanFinTwo_bootstrap_witness :
    let E_low := EuclideanSpace ℝ (Fin 2)
    let ι : ℝ →L[ℝ] E_low :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 1)
    let D₀_high : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let K_high : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let D₀_low : E_low →L[ℝ] E_low := ContinuousLinearMap.id ℝ E_low
    let K_low : E_low →L[ℝ] E_low := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E_low
    let b : E_low := (2 / 3 : ℝ) • EuclideanSpace.single 0 1
    Function.Injective ι ∧
      (D₀_low + K_low) b = ι 1 ∧
      (∃! c : ℝ, ι c = b ∧ (D₀_high + K_high) c = 1) ∧
      (ι (2 / 3 : ℝ) = b ∧ (D₀_high + K_high) (2 / 3 : ℝ) = 1) := by
  intro E_low ι D₀_high K_high D₀_low K_low b
  have he0_ne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : E_low ↦ v 0) h
    simp only [EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ↓reduceIte,
      PiLp.zero_apply] at h0
    norm_num at h0
  have hι : Function.Injective ι := by
    intro x y hxy
    have hsub : (x - y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa only [ι, smulRight_apply, id_apply] using hxy
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h he0_ne
  have hP_low : D₀_low.comp D₀_low = ContinuousLinearMap.id ℝ E_low := comp_id _
  have hK_high : ‖D₀_high.comp K_high‖ < 1 := by
    dsimp only [D₀_high, K_high]
    rw [id_comp, norm_smul, norm_id]
    norm_num
  have hK_low : ‖D₀_low.comp K_low‖ < 1 := by
    dsimp only [D₀_low, K_low]
    rw [id_comp, norm_smul, norm_id]
    norm_num
  have hP : ι.comp D₀_high = D₀_low.comp ι := by
    dsimp only [D₀_high, D₀_low]
    rw [comp_id, id_comp]
  have hK : ι.comp K_high = K_low.comp ι := by
    ext x
    simp only [comp_apply, K_high, K_low, smul_apply, id_apply, map_smul]
  have hb : (D₀_low + K_low) b = ι 1 := by
    dsimp only [D₀_low, K_low, ι, b]
    rw [add_apply, id_apply, smul_apply, id_apply, smulRight_apply, id_apply,
      smul_smul, ← add_smul]
    norm_num
  have hc_eval : ι (2 / 3 : ℝ) = b ∧ (D₀_high + K_high) (2 / 3 : ℝ) = 1 := by
    constructor
    · simp only [ι, b, smulRight_apply, id_apply]
    · dsimp only [D₀_high, K_high]
      rw [add_apply, id_apply, smul_apply, id_apply, smul_eq_mul]
      norm_num
  exact ⟨hι, hb,
    existsUnique_lift_of_add_apply_eq hι hι hP_low hK_high hK_low hP hP hK hb,
    hc_eval⟩

/-- Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`: when `D₀ = id`, `P₀ = id`, and
`K = -id`, one has `P₀.comp D₀ = id` and `‖P₀.comp K‖ = 1`, yet `D₀ + K = 0` is neither injective
nor left-invertible, demonstrating that `‖P₀.comp K‖ < 1` cannot be relaxed to `≤ 1`. -/
theorem not_hasLeftInverse_euclideanFinTwo_norm_eq_one :
    let E := EuclideanSpace ℝ (Fin 2)
    let D₀ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let P₀ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let K : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
    P₀.comp D₀ = ContinuousLinearMap.id ℝ E ∧
      ‖P₀.comp K‖ = 1 ∧
      ¬ (D₀ + K).HasLeftInverse ∧
      ¬ Function.Injective (D₀ + K) := by
  intro E D₀ P₀ K
  have hP₀ : P₀.comp D₀ = ContinuousLinearMap.id ℝ E := comp_id _
  have hK : ‖P₀.comp K‖ = 1 := by
    dsimp only [P₀, K]
    rw [id_comp, norm_neg, norm_id]
  have hsum : D₀ + K = 0 := add_neg_cancel _
  have hne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : E ↦ v 0) h
    simp only [EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ↓reduceIte,
      PiLp.zero_apply] at h0
    norm_num at h0
  have hnotinj : ¬ Function.Injective (D₀ + K) := by
    intro hinj
    have h0 : (D₀ + K) (EuclideanSpace.single 0 1) = (D₀ + K) 0 := by
      rw [hsum, zero_apply, zero_apply]
    exact hne (hinj h0)
  have hnotli : ¬ (D₀ + K).HasLeftInverse := by
    rintro ⟨L, hL⟩
    exact hnotinj hL.injective
  exact ⟨hP₀, hK, hnotli, hnotinj⟩

end Witnesses

end ContinuousLinearMap
