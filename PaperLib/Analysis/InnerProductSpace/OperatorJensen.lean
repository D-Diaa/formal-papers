module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Operator Jensen Inequality, McCarthy's Power Inequalities, and Positive Congruences

This module establishes the convex continuous functional calculus form inequality, Charles A.
McCarthy's (1967) operator power inequalities, their strict-convexity and eigenvector equality
characterizations, and positive-congruence numerical radius power identities on Hilbert spaces over
`RCLike 𝕜` (`𝕜 ∈ {ℝ, ℂ}`):

1. **Convex and concave operator Jensen form inequalities (`re_inner_cfc_ge_of_convexOn`,
   `re_inner_cfc_le_of_concaveOn`)**: for any self-adjoint operator `A : H →L[𝕜] H`, convex set
   `I ⊆ ℝ` containing `spectrum ℝ A`, continuous `f` on `spectrum ℝ A` that is convex (resp.
   concave) on `I`, and unit vector `x : H` (`‖x‖ = 1`),
   `RCLike.re ⟪A x, x⟫_𝕜 ∈ I` and `f (RCLike.re ⟪A x, x⟫_𝕜) ≤ RCLike.re ⟪cfc f A x, x⟫_𝕜`
   (resp. `≥`), proved via supporting lines on `[inf σ(A), sup σ(A)]` and positivity of `cfc`.
2. **Strict convexity and eigenvector equality characterization
   (`re_inner_cfc_eq_iff_of_strictConvexOn`, `re_inner_cfc_eq_iff_of_strictConcaveOn`)**: when `f`
   is strictly convex (resp. strictly concave) on `I`, equality holds at unit `x` if and only if
   `A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x`.
3. **McCarthy's operator power inequalities (`rpow_re_inner_le_re_inner_cfc_rpow`,
   `re_inner_cfc_rpow_le_rpow_re_inner`, `re_inner_sqrt_le_sqrt_re_inner`)**: for `0 ≤ A` and unit
   `x`, `(re ⟪A x, x⟫) ^ p ≤ re ⟪A ^ p x, x⟫` for `1 ≤ p` and
   `re ⟪A ^ p x, x⟫ ≤ (re ⟪A x, x⟫) ^ p` for `0 < p ≤ 1` (with strict inequality for `1 < p` and
   `0 < p < 1` whenever `x` is not an eigenvector of `A`), plus homogeneous unnormalized forms valid
   for all `x : H`.
4. **Positive-congruence numerical radius power identities
   (`numericalRadius_rpow_sum_adjoint_comp`, `numericalRadius_sqrt_sum_adjoint_comp`)**: for
   `0 ≤ X`, finite families `A : ι → H →L[𝕜] H`, and `0 < r`,
   `0 ≤ ∑ i ∈ s, (A i)† ∘L X ∘L A i` and
   `w((∑ i ∈ s, (A i)† ∘L X ∘L A i) ^ r) = w(∑ i ∈ s, (A i)† ∘L X ∘L A i) ^ r`.
5. **Concrete `EuclideanSpace ℂ (Fin 2)` witness (`exists_strict_and_eq_mccarthy_finTwo`)**: strict
   separation at non-eigenvectors and exact equality at eigenvectors for `diag(1, 4)` at `p = 2`
   and `p = 1 / 2`.

## Main declarations

- `ContinuousLinearMap.re_inner_mem_convex_of_spectrum_subset`,
  `ContinuousLinearMap.re_inner_cfc_ge_of_convexOn`,
  `ContinuousLinearMap.re_inner_cfc_le_of_concaveOn`,
  `ContinuousLinearMap.re_inner_cfc_eq_iff_of_strictConvexOn`,
  `ContinuousLinearMap.re_inner_cfc_eq_iff_of_strictConcaveOn`: spectral convex-hull membership,
  convex/concave operator Jensen form inequalities, and strict-convexity equality characterizations.
- `ContinuousLinearMap.rpow_re_inner_le_re_inner_cfc_rpow`,
  `ContinuousLinearMap.rpow_re_inner_eq_re_inner_cfc_rpow_iff`,
  `ContinuousLinearMap.rpow_re_inner_lt_re_inner_cfc_rpow_of_not_eigenvector`,
  `ContinuousLinearMap.re_inner_cfc_rpow_le_rpow_re_inner`,
  `ContinuousLinearMap.re_inner_cfc_rpow_eq_rpow_re_inner_iff`,
  `ContinuousLinearMap.re_inner_cfc_rpow_lt_rpow_re_inner_of_not_eigenvector`,
  `ContinuousLinearMap.re_inner_sqrt_le_sqrt_re_inner`,
  `ContinuousLinearMap.re_inner_sqrt_eq_sqrt_re_inner_iff`,
  `ContinuousLinearMap.rpow_re_inner_le_norm_rpow_mul_re_inner_rpow`,
  `ContinuousLinearMap.re_inner_rpow_le_norm_rpow_mul_rpow_re_inner`: McCarthy's inequalities,
  eigenvector equality criteria, square-root specialization, and homogeneous forms.
- `ContinuousLinearMap.adjoint_comp_nonneg`, `ContinuousLinearMap.sum_adjoint_comp_nonneg`,
  `ContinuousLinearMap.numericalRadius_rpow_of_nonneg`,
  `ContinuousLinearMap.numericalRadius_sqrt_of_nonneg`,
  `ContinuousLinearMap.numericalRadius_rpow_sum_adjoint_comp`,
  `ContinuousLinearMap.numericalRadius_sqrt_sum_adjoint_comp`: positive-congruence numerical radius
  power and square-root identities.
- `ContinuousLinearMap.exists_strict_and_eq_mccarthy_finTwo`: `EuclideanSpace ℂ (Fin 2)` witness.
-/

public section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

/-! ### Part 1: Supporting Lines and Operator Jensen Inequality via CFC -/

private lemma exists_supporting_line_of_convexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {m μ M : ℝ} (hmI : m ∈ I) (hMI : M ∈ I) (hmμ : m < μ) (hμM : μ < M) :
    ∃ s : ℝ, (∀ t ∈ Set.Icc m M, f μ + s * (t - μ) ≤ f t) ∧
      (StrictConvexOn ℝ I f → ∀ t ∈ Set.Icc m M, t ≠ μ → f μ + s * (t - μ) < f t) := by
  have hsubI : Set.Icc m M ⊆ I := hf.1.ordConnected.out hmI hMI
  have hμI : μ ∈ I := hsubI ⟨hmμ.le, hμM.le⟩
  set L : Set ℝ := (fun t₁ : ℝ ↦ (f μ - f t₁) / (μ - t₁)) '' Set.Ico m μ
  have hLne : L.Nonempty := ⟨(f μ - f m) / (μ - m), m, ⟨le_rfl, hmμ⟩, rfl⟩
  have hslope_le : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Ico m μ → t₂ ∈ Set.Icc m M → μ < t₂ →
      (f μ - f t₁) / (μ - t₁) ≤ (f t₂ - f μ) / (t₂ - μ) :=
    fun ht₁ ht₂ hlt ↦ hf.slope_mono_adjacent (hsubI ⟨ht₁.1, ht₁.2.le.trans hμM.le⟩)
      (hsubI ht₂) ht₁.2 hlt
  have hLbdd : BddAbove L := ⟨(f M - f μ) / (M - μ), by
    rintro _ ⟨t₁, ht₁, rfl⟩
    exact hslope_le ht₁ ⟨hmμ.le.trans hμM.le, le_rfl⟩ hμM⟩
  set s : ℝ := sSup L
  refine ⟨s, fun t ht ↦ ?_, fun hstrict t ht hne ↦ ?_⟩
  · rcases lt_trichotomy t μ with htlt | rfl | htgt
    · have hle : (f μ - f t) / (μ - t) ≤ s := le_csSup hLbdd ⟨t, ⟨ht.1, htlt⟩, rfl⟩
      linarith [(div_le_iff₀ (sub_pos.mpr htlt)).mp hle]
    · simp
    · have hle : s ≤ (f t - f μ) / (t - μ) :=
        csSup_le hLne (by rintro _ ⟨t₁, ht₁, rfl⟩; exact hslope_le ht₁ ht htgt)
      linarith [(le_div_iff₀ (sub_pos.mpr htgt)).mp hle]
  · rcases lt_or_gt_of_ne hne with htlt | htgt
    · set t' : ℝ := (t + μ) / 2 with ht'_def
      have htt' : t < t' := by linarith [ht'_def]
      have ht'μ : t' < μ := by linarith [ht'_def]
      have ht'Ico : t' ∈ Set.Ico m μ := ⟨by linarith [ht.1, ht'_def], ht'μ⟩
      have hsec := hstrict.secant_strict_mono hμI (hsubI ht)
        (hsubI ⟨ht'Ico.1, ht'μ.le.trans hμM.le⟩) (by linarith) (by linarith) htt'
      have heq : (f t' - f μ) / (t' - μ) = (f μ - f t') / (μ - t') := by
        rw [← neg_div_neg_eq]; ring_nf
      have hlt_s : (f t - f μ) / (t - μ) < s :=
        (hsec.trans_eq heq).trans_le (le_csSup hLbdd ⟨t', ht'Ico, rfl⟩)
      linarith [(div_lt_iff_of_neg (sub_neg.mpr htlt)).mp hlt_s]
    · set t' : ℝ := (μ + t) / 2 with ht'_def
      have hμt' : μ < t' := by linarith [ht'_def]
      have ht't : t' < t := by linarith [ht'_def]
      have ht'Icc : t' ∈ Set.Icc m M := ⟨by linarith [hmμ, ht'_def], by linarith [ht.2, ht'_def]⟩
      have hs_le : s ≤ (f t' - f μ) / (t' - μ) :=
        csSup_le hLne (by rintro _ ⟨t₁, ht₁, rfl⟩; exact hslope_le ht₁ ht'Icc hμt')
      have hsec := hstrict.secant_strict_mono hμI (hsubI ht'Icc) (hsubI ht)
        (by linarith) (by linarith) ht't
      linarith [(lt_div_iff₀ (sub_pos.mpr htgt)).mp (hs_le.trans_lt hsec)]

section BasicQuadHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma re_inner_nonneg_of_nonneg {B : H →L[𝕜] H} (hB : 0 ≤ B) (x : H) :
    0 ≤ RCLike.re ⟪B x, x⟫_𝕜 :=
  (nonneg_iff_isPositive.mp hB).re_inner_nonneg_left x

private lemma re_inner_mono {B₁ B₂ : H →L[𝕜] H} (hle : B₁ ≤ B₂) (x : H) :
    RCLike.re ⟪B₁ x, x⟫_𝕜 ≤ RCLike.re ⟪B₂ x, x⟫_𝕜 := by
  have h0 := re_inner_nonneg_of_nonneg (sub_nonneg.mpr hle) x
  rw [sub_apply, inner_sub_left, map_sub] at h0
  linarith

private lemma re_inner_eq_norm_sq_mul_re_inner_unit {x : H} (hx : x ≠ 0) (B : H →L[𝕜] H) :
    ‖(((‖x‖ : 𝕜)⁻¹) • x)‖ = 1 ∧
      RCLike.re ⟪B x, x⟫_𝕜 =
        ‖x‖ ^ 2 * RCLike.re ⟪B (((‖x‖ : 𝕜)⁻¹) • x), ((‖x‖ : 𝕜)⁻¹) • x⟫_𝕜 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : H := ((‖x‖ : 𝕜)⁻¹) • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hx_pos.ne']
  have hx_eq : (‖x‖ : 𝕜) • u = x := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hx_pos.ne'), one_smul]
  refine ⟨hu, ?_⟩
  conv_lhs => rw [← hx_eq]
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  have hmul : (‖x‖ : 𝕜) * ((‖x‖ : 𝕜) * ⟪B u, u⟫_𝕜) = ((‖x‖ ^ 2 : ℝ) : 𝕜) * ⟪B u, u⟫_𝕜 := by
    push_cast; ring
  rw [hmul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private lemma algebraMap_real_apply (r : ℝ) (x : H) :
    algebraMap ℝ (H →L[𝕜] H) r x = (r : 𝕜) • x := by
  rw [IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H), Algebra.algebraMap_eq_smul_one,
    RCLike.algebraMap_eq_ofReal, smul_apply, one_apply_eq_self]

private lemma re_inner_algebraMap_real (r : ℝ) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪algebraMap ℝ (H →L[𝕜] H) r x, x⟫_𝕜 = r := by
  rw [algebraMap_real_apply, inner_smul_left, RCLike.conj_ofReal,
    inner_self_eq_norm_sq_to_K, hx]
  simp

end BasicQuadHelpers

section ConvexCFC

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private lemma apply_eq_zero_of_nonneg_of_re_inner_eq_zero {B : H →L[𝕜] H} (hB : 0 ≤ B) {x : H}
    (hx : RCLike.re ⟪B x, x⟫_𝕜 = 0) : B x = 0 := by
  set S : H →L[𝕜] H := CFC.sqrt B
  have hS_sa : IsSelfAdjoint S :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)).isSelfAdjoint
  have hSS : S ∘L S = B := CFC.sqrt_mul_sqrt_self B hB
  have hSx_sq : ‖S x‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜) (S x), ← adjoint_inner_left, hS_sa.adjoint_eq, ← comp_apply,
      hSS, hx]
  have hSx : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hSx_sq)
  rw [← hSS, comp_apply, hSx, map_zero]

private lemma cfc_apply_eigenvector {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) {μ : ℝ} {x : H} (hx : A x = (μ : 𝕜) • x) :
    cfc f A x = (f μ : 𝕜) • x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hμ : μ ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff]
      rintro ⟨u, hu_eq⟩
      have hkill : (u : H →L[𝕜] H) x = 0 := by
        rw [hu_eq, sub_apply, algebraMap_real_apply, hx, sub_self]
      have hx_eq : x = 0 := by
        calc x = (((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) * (u : H →L[𝕜] H)) x := by
              rw [u.inv_mul, one_apply_eq_self]
          _ = ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) ((u : H →L[𝕜] H) x) := rfl
          _ = 0 := by rw [hkill, map_zero]
      exact hx0 hx_eq
    have : CompactSpace (spectrum ℝ A) := ContinuousFunctionalCalculus.compactSpace_spectrum A
    let μpt : spectrum ℝ A := ⟨μ, hμ⟩
    let S : Set C(spectrum ℝ A, ℝ) := {g | cfcHom hA g x = (g μpt : 𝕜) • x}
    have hS_closed : IsClosed S := isClosed_eq
      ((ContinuousLinearMap.apply 𝕜 H x).continuous.comp (cfcHom_continuous hA))
      ((continuous_id.smul continuous_const).comp
        (RCLike.continuous_ofReal.comp (continuous_eval_const μpt)))
    have hhom : ∀ g : C(spectrum ℝ A, ℝ), g ∈ S := fun g ↦ by
      induction g using ContinuousMap.induction_on_of_compact with
      | const r =>
        change cfcHom hA (algebraMap ℝ C(spectrum ℝ A, ℝ) r) x = (r : 𝕜) • x
        rw [AlgHomClass.commutes, algebraMap_real_apply]
      | id =>
        change cfcHom hA (ContinuousMap.restrict (spectrum ℝ A) (.id ℝ)) x = (μ : 𝕜) • x
        rw [cfcHom_id hA]; exact hx
      | star_id =>
        change cfcHom hA (star (ContinuousMap.restrict (spectrum ℝ A) (.id ℝ))) x = (μ : 𝕜) • x
        rw [star_trivial, cfcHom_id hA]; exact hx
      | add g₁ g₂ h₁ h₂ =>
        change cfcHom hA (g₁ + g₂) x = ((g₁ + g₂) μpt : 𝕜) • x
        rw [map_add, add_apply, h₁, h₂, ContinuousMap.add_apply, RCLike.ofReal_add, add_smul]
      | mul g₁ g₂ h₁ h₂ =>
        change cfcHom hA (g₁ * g₂) x = ((g₁ * g₂) μpt : 𝕜) • x
        rw [map_mul, mul_def, comp_apply, h₂, map_smul, h₁, smul_smul, ContinuousMap.mul_apply,
          RCLike.ofReal_mul, mul_comm]
      | frequently g hg => exact hg.mem_of_closed hS_closed
    rw [cfc_apply f A hA hf]
    exact hhom ⟨(spectrum ℝ A).domRestrict f, hf.domRestrict⟩

private lemma exists_spectrum_bounds {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {x : H}
    (hx : ‖x‖ = 1) :
    ∃ m ∈ spectrum ℝ A, ∃ M ∈ spectrum ℝ A,
      (∀ t ∈ spectrum ℝ A, m ≤ t ∧ t ≤ M) ∧
      algebraMap ℝ (H →L[𝕜] H) m ≤ A ∧ A ≤ algebraMap ℝ (H →L[𝕜] H) M ∧
      m ≤ RCLike.re ⟪A x, x⟫_𝕜 ∧ RCLike.re ⟪A x, x⟫_𝕜 ≤ M := by
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx
  have : Nontrivial H := ⟨⟨x, 0, hx_ne⟩⟩
  have : Nontrivial (H →L[𝕜] H) := ⟨⟨1, 0, fun h ↦ hx_ne (by simpa using congrArg (· x) h)⟩⟩
  have hK : IsCompact (spectrum ℝ A) :=
    isCompact_iff_compactSpace.mpr (ContinuousFunctionalCalculus.compactSpace_spectrum A)
  have hKne : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
  set m : ℝ := sInf (spectrum ℝ A)
  set M : ℝ := sSup (spectrum ℝ A)
  have hm_mem : m ∈ spectrum ℝ A := hK.sInf_mem hKne
  have hM_mem : M ∈ spectrum ℝ A := hK.sSup_mem hKne
  have hbounds : ∀ t ∈ spectrum ℝ A, m ≤ t ∧ t ≤ M :=
    fun t ht ↦ ⟨csInf_le hK.bddBelow ht, le_csSup hK.bddAbove ht⟩
  have hm_le_A : algebraMap ℝ (H →L[𝕜] H) m ≤ A :=
    algebraMap_le_of_le_spectrum (fun t ht ↦ (hbounds t ht).1) hA
  have hA_le_M : A ≤ algebraMap ℝ (H →L[𝕜] H) M :=
    le_algebraMap_of_spectrum_le (fun t ht ↦ (hbounds t ht).2) hA
  refine ⟨m, hm_mem, M, hM_mem, hbounds, hm_le_A, hA_le_M, ?_, ?_⟩
  · simpa [re_inner_algebraMap_real m hx] using re_inner_mono hm_le_A x
  · simpa [re_inner_algebraMap_real M hx] using re_inner_mono hA_le_M x

private lemma cfc_sub_affine {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (spectrum ℝ A)) (c s : ℝ) :
    cfc (fun t ↦ f t - (c + s * t)) A =
      cfc f A - (algebraMap ℝ (H →L[𝕜] H) c + s • A) := by
  have hlin_cont : ContinuousOn (fun t : ℝ ↦ c + s * t) (spectrum ℝ A) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  rw [cfc_sub (hf := hf_cont) (hg := hlin_cont),
    cfc_add (f := fun _ ↦ c) (g := fun t ↦ s * t)
      (hf := continuousOn_const) (hg := continuousOn_const.mul continuousOn_id),
    cfc_const c A, cfc_const_mul s (fun t ↦ t) A (hf := continuousOn_id), cfc_id' ℝ A]

private lemma re_inner_real_smul_self {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (s : ℝ) (x : H) :
    RCLike.re ⟪(s • A) x, x⟫_𝕜 = s * RCLike.re ⟪A x, x⟫_𝕜 := by
  have h1 : (s • A) x = (s : 𝕜) • (A x) := by
    rw [← algebraMap_smul 𝕜 s A, RCLike.algebraMap_eq_ofReal, smul_apply]
  have hsym : ⟪A x, x⟫_𝕜 = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (by rw [inner_conj_symm, hA.isSymmetric.apply_clm x x])).symm
  conv_lhs =>
    rw [h1, inner_smul_left, RCLike.conj_ofReal, hsym, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- If `A : H →L[𝕜] H` is self-adjoint, `I ⊆ ℝ` is convex with `spectrum ℝ A ⊆ I`, and `‖x‖ = 1`,
then `RCLike.re ⟪A x, x⟫_𝕜 ∈ I`. -/
theorem re_inner_mem_convex_of_spectrum_subset {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {I : Set ℝ}
    (hI : Convex ℝ I) (hspec : spectrum ℝ A ⊆ I) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪A x, x⟫_𝕜 ∈ I := by
  obtain ⟨m, hm, M, hM, -, -, -, hm_re, hre_M⟩ := exists_spectrum_bounds hA hx
  exact hI.ordConnected.out (hspec hm) (hspec hM) ⟨hm_re, hre_M⟩

/-- **Convex operator Jensen form inequality**: if `A : H →L[𝕜] H` is self-adjoint, `I ⊆ ℝ` is
convex with `spectrum ℝ A ⊆ I`, `f : ℝ → ℝ` is continuous on `spectrum ℝ A` and convex on `I`, and
`‖x‖ = 1`, then `f (RCLike.re ⟪A x, x⟫_𝕜) ≤ RCLike.re ⟪cfc f A x, x⟫_𝕜`. -/
theorem re_inner_cfc_ge_of_convexOn {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {I : Set ℝ}
    (hspec : spectrum ℝ A ⊆ I) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (spectrum ℝ A))
    (hf : ConvexOn ℝ I f) {x : H} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪A x, x⟫_𝕜) ≤ RCLike.re ⟪cfc f A x, x⟫_𝕜 := by
  obtain ⟨m, hm, M, hM, hbounds, hm_le_A, hA_le_M, hm_re, hre_M⟩ := exists_spectrum_bounds hA hx
  set μ : ℝ := RCLike.re ⟪A x, x⟫_𝕜
  rcases eq_or_lt_of_le hm_re with hm_eq | hm_lt
  · have hBx : (A - algebraMap ℝ (H →L[𝕜] H) m) x = 0 :=
      apply_eq_zero_of_nonneg_of_re_inner_eq_zero (sub_nonneg.mpr hm_le_A) (by
        rw [sub_apply, inner_sub_left, map_sub, re_inner_algebraMap_real m hx]; linarith)
    have hAx : A x = (m : 𝕜) • x := by rw [← algebraMap_real_apply]; exact sub_eq_zero.mp hBx
    rw [← hm_eq, cfc_apply_eigenvector hA hf_cont hAx, ← algebraMap_real_apply,
      re_inner_algebraMap_real (f m) hx]
  · rcases eq_or_lt_of_le hre_M with hM_eq | hM_lt
    · have hBx : (algebraMap ℝ (H →L[𝕜] H) M - A) x = 0 :=
        apply_eq_zero_of_nonneg_of_re_inner_eq_zero (sub_nonneg.mpr hA_le_M) (by
          rw [sub_apply, inner_sub_left, map_sub, re_inner_algebraMap_real M hx]; linarith)
      have hAx : A x = (M : 𝕜) • x := by
        rw [← algebraMap_real_apply]; exact (sub_eq_zero.mp hBx).symm
      rw [hM_eq, cfc_apply_eigenvector hA hf_cont hAx, ← algebraMap_real_apply,
        re_inner_algebraMap_real (f M) hx]
    · obtain ⟨s, hsupp, -⟩ := exists_supporting_line_of_convexOn hf (hspec hm) (hspec hM)
        hm_lt hM_lt
      let g : ℝ → ℝ := fun t ↦ f t - ((f μ - s * μ) + s * t)
      have hg_nonneg : ∀ t ∈ spectrum ℝ A, 0 ≤ g t := fun t ht ↦ by
        have h1 := hsupp t (hbounds t ht); dsimp only [g]; linarith
      have hre := re_inner_nonneg_of_nonneg (cfc_nonneg hg_nonneg : 0 ≤ cfc g A) x
      rw [show cfc g A = _ from cfc_sub_affine hA hf_cont (f μ - s * μ) s,
        sub_apply, add_apply, inner_sub_left, inner_add_left, map_sub, map_add,
        re_inner_algebraMap_real (f μ - s * μ) hx, re_inner_real_smul_self hA s x] at hre
      linarith

/-- **Concave operator Jensen form inequality**: if `A : H →L[𝕜] H` is self-adjoint, `I ⊆ ℝ` is
convex with `spectrum ℝ A ⊆ I`, `f : ℝ → ℝ` is continuous on `spectrum ℝ A` and concave on `I`, and
`‖x‖ = 1`, then `RCLike.re ⟪cfc f A x, x⟫_𝕜 ≤ f (RCLike.re ⟪A x, x⟫_𝕜)`. -/
theorem re_inner_cfc_le_of_concaveOn {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {I : Set ℝ}
    (hspec : spectrum ℝ A ⊆ I) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (spectrum ℝ A))
    (hf : ConcaveOn ℝ I f) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪cfc f A x, x⟫_𝕜 ≤ f (RCLike.re ⟪A x, x⟫_𝕜) := by
  have h := re_inner_cfc_ge_of_convexOn hA hspec hf_cont.neg hf.neg hx
  rw [Pi.neg_def, cfc_neg f A, neg_apply, inner_neg_left, map_neg] at h
  linarith

/-- **Strict-convexity equality characterization**: if `A : H →L[𝕜] H` is self-adjoint, `I ⊆ ℝ` is
convex with `spectrum ℝ A ⊆ I`, `f : ℝ → ℝ` is continuous on `spectrum ℝ A` and strictly convex on
`I`, and `‖x‖ = 1`, then `RCLike.re ⟪cfc f A x, x⟫_𝕜 = f (RCLike.re ⟪A x, x⟫_𝕜)` if and only if
`A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x`. -/
theorem re_inner_cfc_eq_iff_of_strictConvexOn {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {I : Set ℝ}
    (hspec : spectrum ℝ A ⊆ I) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (spectrum ℝ A))
    (hf : StrictConvexOn ℝ I f) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪cfc f A x, x⟫_𝕜 = f (RCLike.re ⟪A x, x⟫_𝕜) ↔
      A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x := by
  set μ : ℝ := RCLike.re ⟪A x, x⟫_𝕜
  refine ⟨fun heq ↦ ?_, fun hAx ↦ ?_⟩
  · obtain ⟨m, hm, M, hM, hbounds, hm_le_A, hA_le_M, hm_re, hre_M⟩ :=
      exists_spectrum_bounds hA hx
    change m ≤ μ at hm_re
    change μ ≤ M at hre_M
    rcases eq_or_lt_of_le hm_re with hm_eq | hm_lt
    · have hBx : (A - algebraMap ℝ (H →L[𝕜] H) m) x = 0 :=
        apply_eq_zero_of_nonneg_of_re_inner_eq_zero (sub_nonneg.mpr hm_le_A) (by
          rw [sub_apply, inner_sub_left, map_sub, re_inner_algebraMap_real m hx]; linarith)
      rw [← hm_eq, ← algebraMap_real_apply]; exact sub_eq_zero.mp hBx
    · rcases eq_or_lt_of_le hre_M with hM_eq | hM_lt
      · have hBx : (algebraMap ℝ (H →L[𝕜] H) M - A) x = 0 :=
          apply_eq_zero_of_nonneg_of_re_inner_eq_zero (sub_nonneg.mpr hA_le_M) (by
            rw [sub_apply, inner_sub_left, map_sub, re_inner_algebraMap_real M hx]; linarith)
        rw [hM_eq, ← algebraMap_real_apply]; exact (sub_eq_zero.mp hBx).symm
      · obtain ⟨s, hsupp, hstrict_supp⟩ := exists_supporting_line_of_convexOn hf.convexOn
          (hspec hm) (hspec hM) hm_lt hM_lt
        let g : ℝ → ℝ := fun t ↦ f t - ((f μ - s * μ) + s * t)
        have hg_cont : ContinuousOn g (spectrum ℝ A) :=
          hf_cont.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        have hg_nonneg : ∀ t ∈ spectrum ℝ A, 0 ≤ g t := fun t ht ↦ by
          have h1 := hsupp t (hbounds t ht); dsimp only [g]; linarith
        have hg_pos : ∀ t ∈ spectrum ℝ A, t ≠ μ → 0 < g t := fun t ht hne ↦ by
          have h1 := hstrict_supp hf t (hbounds t ht) hne; dsimp only [g]; linarith
        have hgx0 : cfc g A x = 0 :=
          apply_eq_zero_of_nonneg_of_re_inner_eq_zero (cfc_nonneg hg_nonneg) (by
            rw [show cfc g A = _ from cfc_sub_affine hA hf_cont (f μ - s * μ) s,
              sub_apply, add_apply, inner_sub_left, inner_add_left, map_sub, map_add,
              re_inner_algebraMap_real (f μ - s * μ) hx, re_inner_real_smul_self hA s x, heq]
            ring)
        set D : H →L[𝕜] H := A - algebraMap ℝ (H →L[𝕜] H) μ
        have hμ_sa : IsSelfAdjoint (algebraMap ℝ (H →L[𝕜] H) μ) := by
          rw [isSelfAdjoint_iff', IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
            Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal, map_smulₛₗ,
            RCLike.conj_ofReal, adjoint_one]
        have hD_sa : IsSelfAdjoint D := hA.sub hμ_sa
        have hD_cfc : cfc (fun t : ℝ ↦ (t - μ) ^ 2) A = D ∘L D := by
          have h1 : cfc (fun t : ℝ ↦ t - μ) A = D := by
            change cfc (fun t ↦ id t - μ) A = D
            rw [cfc_sub (hf := continuousOn_id) (hg := continuousOn_const),
              cfc_id ℝ A, cfc_const μ A]
          rw [cfc_pow (fun t : ℝ ↦ t - μ) 2 A
            (hf := continuousOn_id.sub continuousOn_const), h1, sq, mul_def]
        have hDx_sq_le : ∀ ε : ℝ, 0 < ε → ‖D x‖ ^ 2 ≤ ε ^ 2 := fun ε hε ↦ by
          have hK : IsCompact (spectrum ℝ A) :=
            isCompact_iff_compactSpace.mpr (ContinuousFunctionalCalculus.compactSpace_spectrum A)
          let Kε : Set ℝ := spectrum ℝ A ∩ {t : ℝ | ε ≤ |t - μ|}
          have hKε : IsCompact Kε := hK.inter_right
            (isClosed_le continuous_const
              (continuous_abs.comp (continuous_id.sub continuous_const)))
          obtain ⟨C, -, hdom⟩ :
              ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ spectrum ℝ A, (t - μ) ^ 2 ≤ ε ^ 2 + C * g t := by
            rcases Kε.eq_empty_or_nonempty with hemp | hne
            · refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
              have hlt : |t - μ| < ε := by
                by_contra hge
                push Not at hge
                have hmem : t ∈ Kε := ⟨ht, hge⟩
                rw [hemp] at hmem; exact hmem
              have hsq : (t - μ) ^ 2 ≤ ε ^ 2 :=
                sq_le_sq.mpr (hlt.le.trans_eq (abs_of_pos hε).symm)
              linarith
            · obtain ⟨t₀, ht₀, hmin⟩ :=
                hKε.exists_isMinOn hne (hg_cont.mono inter_subset_left)
              have ht₀_ne : t₀ ≠ μ := fun h ↦ by
                have hmem : ε ≤ |μ - μ| := h ▸ ht₀.2
                rw [sub_self, abs_zero] at hmem; linarith
              have hδ : 0 < g t₀ := hg_pos t₀ ht₀.1 ht₀_ne
              refine ⟨(M - m) ^ 2 / g t₀, div_nonneg (sq_nonneg _) hδ.le, fun t ht ↦ ?_⟩
              by_cases hfar : ε ≤ |t - μ|
              · have hgt : g t₀ ≤ g t := isMinOn_iff.mp hmin t ⟨ht, hfar⟩
                have ht_bd := hbounds t ht
                have hsq_le : (t - μ) ^ 2 ≤ (M - m) ^ 2 := by
                  nlinarith [ht_bd.1, ht_bd.2, hm_lt, hM_lt]
                have hmul : (M - m) ^ 2 ≤ ((M - m) ^ 2 / g t₀) * g t := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
                  exact mul_le_mul_of_nonneg_left hgt (sq_nonneg _)
                linarith [sq_nonneg ε]
              · push Not at hfar
                have hsq_le : (t - μ) ^ 2 ≤ ε ^ 2 :=
                  sq_le_sq.mpr (hfar.le.trans_eq (abs_of_pos hε).symm)
                have hgt_nn : 0 ≤ ((M - m) ^ 2 / g t₀) * g t :=
                  mul_nonneg (div_nonneg (sq_nonneg _) hδ.le) (hg_nonneg t ht)
                linarith
          have hfun_cont : ContinuousOn (fun t : ℝ ↦ ε ^ 2 + C * g t) (spectrum ℝ A) :=
            continuousOn_const.add (continuousOn_const.mul hg_cont)
          have hle_op : cfc (fun t : ℝ ↦ (t - μ) ^ 2) A ≤
              cfc (fun t : ℝ ↦ ε ^ 2 + C * g t) A :=
            (cfc_le_iff (fun t : ℝ ↦ (t - μ) ^ 2) (fun t : ℝ ↦ ε ^ 2 + C * g t) A
              ((continuousOn_id.sub continuousOn_const).pow 2) hfun_cont hA).mpr hdom
          have hrhs : cfc (fun t : ℝ ↦ ε ^ 2 + C * g t) A =
              algebraMap ℝ (H →L[𝕜] H) (ε ^ 2) + C • cfc g A := by
            rw [cfc_add (f := fun _ ↦ ε ^ 2) (g := fun t ↦ C * g t)
              (hf := continuousOn_const) (hg := continuousOn_const.mul hg_cont),
              cfc_const (ε ^ 2) A, cfc_const_mul C g A (hf := hg_cont)]
          rw [hD_cfc, hrhs] at hle_op
          have hquad := re_inner_mono hle_op x
          have hDx_re : RCLike.re ⟪(D ∘L D) x, x⟫_𝕜 = ‖D x‖ ^ 2 := by
            rw [comp_apply, ← adjoint_inner_right, hD_sa.adjoint_eq,
              norm_sq_eq_re_inner (𝕜 := 𝕜) (D x)]
          have hC_zero : (C • cfc g A) x = 0 := by
            rw [← algebraMap_smul 𝕜 C (cfc g A), smul_apply, hgx0, smul_zero]
          rw [hDx_re, add_apply, hC_zero, add_zero, re_inner_algebraMap_real (ε ^ 2) hx] at hquad
          exact hquad
        have hDx_zero : D x = 0 := by
          refine norm_le_zero_iff.mp (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun n ↦ ?_))
          have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp (hDx_sq_le _ hε)
        rw [← algebraMap_real_apply]
        exact sub_eq_zero.mp hDx_zero
  · rw [cfc_apply_eigenvector hA hf_cont hAx, ← algebraMap_real_apply,
      re_inner_algebraMap_real (f μ) hx]

/-- **Strict-concavity equality characterization**: if `A : H →L[𝕜] H` is self-adjoint, `I ⊆ ℝ` is
convex with `spectrum ℝ A ⊆ I`, `f : ℝ → ℝ` is continuous on `spectrum ℝ A` and strictly concave on
`I`, and `‖x‖ = 1`, then `RCLike.re ⟪cfc f A x, x⟫_𝕜 = f (RCLike.re ⟪A x, x⟫_𝕜)` if and only if
`A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x`. -/
theorem re_inner_cfc_eq_iff_of_strictConcaveOn {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {I : Set ℝ}
    (hspec : spectrum ℝ A ⊆ I) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (spectrum ℝ A))
    (hf : StrictConcaveOn ℝ I f) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪cfc f A x, x⟫_𝕜 = f (RCLike.re ⟪A x, x⟫_𝕜) ↔
      A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x := by
  rw [← re_inner_cfc_eq_iff_of_strictConvexOn hA hspec hf_cont.neg hf.neg hx,
    Pi.neg_def, cfc_neg f A, neg_apply, inner_neg_left, map_neg, neg_inj]

/-! ### Part 2: McCarthy's Operator Power Inequalities -/

/-- **McCarthy's superlinear inequality (`1 ≤ p`)**: for `0 ≤ A`, `1 ≤ p`, and `‖x‖ = 1`,
`(RCLike.re ⟪A x, x⟫_𝕜) ^ p ≤ RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜`. -/
theorem rpow_re_inner_le_re_inner_cfc_rpow {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ} (hp : 1 ≤ p)
    {x : H} (hx : ‖x‖ = 1) :
    (RCLike.re ⟪A x, x⟫_𝕜) ^ p ≤ RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 := by
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hspec : spectrum ℝ A ⊆ Set.Ici 0 := spectrum_nonneg_of_nonneg hA
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hp)
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA]
  exact re_inner_cfc_ge_of_convexOn hAsa hspec hcont (convexOn_rpow hp) hx

/-- Equality characterization in McCarthy's superlinear inequality (`1 < p`): for `0 ≤ A`, `1 < p`,
and `‖x‖ = 1`, `RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 = (RCLike.re ⟪A x, x⟫_𝕜) ^ p` iff
`A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x`. -/
theorem rpow_re_inner_eq_re_inner_cfc_rpow_iff {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ} (hp : 1 < p)
    {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 = (RCLike.re ⟪A x, x⟫_𝕜) ^ p ↔
      A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x := by
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hspec : spectrum ℝ A ⊆ Set.Ici 0 := spectrum_nonneg_of_nonneg hA
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA]
  exact re_inner_cfc_eq_iff_of_strictConvexOn hAsa hspec hcont (strictConvexOn_rpow hp) hx

/-- Strict McCarthy inequality (`1 < p`) at non-eigenvectors: if `0 ≤ A`, `1 < p`, `‖x‖ = 1`, and
`A x ≠ (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x`, then
`(RCLike.re ⟪A x, x⟫_𝕜) ^ p < RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜`. -/
theorem rpow_re_inner_lt_re_inner_cfc_rpow_of_not_eigenvector {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ}
    (hp : 1 < p) {x : H} (hx : ‖x‖ = 1) (hne : A x ≠ (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x) :
    (RCLike.re ⟪A x, x⟫_𝕜) ^ p < RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 :=
  lt_of_le_of_ne (rpow_re_inner_le_re_inner_cfc_rpow hA hp.le hx) fun heq ↦
    hne ((rpow_re_inner_eq_re_inner_cfc_rpow_iff hA hp hx).mp heq.symm)

/-- **McCarthy's sublinear inequality (`0 < p ≤ 1`)**: for `0 ≤ A`, `0 < p`, `p ≤ 1`, and `‖x‖ = 1`,
`RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 ≤ (RCLike.re ⟪A x, x⟫_𝕜) ^ p`. -/
theorem re_inner_cfc_rpow_le_rpow_re_inner {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 ≤ (RCLike.re ⟪A x, x⟫_𝕜) ^ p := by
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hspec : spectrum ℝ A ⊆ Set.Ici 0 := spectrum_nonneg_of_nonneg hA
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp₀.le
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA]
  exact re_inner_cfc_le_of_concaveOn hAsa hspec hcont (Real.concaveOn_rpow hp₀.le hp₁) hx

/-- Equality characterization in McCarthy's sublinear inequality (`0 < p < 1`): for `0 ≤ A`,
`0 < p`, `p < 1`, and `‖x‖ = 1`,
`RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 = (RCLike.re ⟪A x, x⟫_𝕜) ^ p` iff
`A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x`. -/
theorem re_inner_cfc_rpow_eq_rpow_re_inner_iff {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 = (RCLike.re ⟪A x, x⟫_𝕜) ^ p ↔
      A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x := by
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hspec : spectrum ℝ A ⊆ Set.Ici 0 := spectrum_nonneg_of_nonneg hA
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp₀.le
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA]
  exact re_inner_cfc_eq_iff_of_strictConcaveOn hAsa hspec hcont
    (Real.strictConcaveOn_rpow hp₀ hp₁) hx

/-- Strict McCarthy inequality (`0 < p < 1`) at non-eigenvectors: if `0 ≤ A`, `0 < p`, `p < 1`,
`‖x‖ = 1`, and `A x ≠ (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x`, then
`RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 < (RCLike.re ⟪A x, x⟫_𝕜) ^ p`. -/
theorem re_inner_cfc_rpow_lt_rpow_re_inner_of_not_eigenvector {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {x : H} (hx : ‖x‖ = 1)
    (hne : A x ≠ (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x) :
    RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 < (RCLike.re ⟪A x, x⟫_𝕜) ^ p :=
  lt_of_le_of_ne (re_inner_cfc_rpow_le_rpow_re_inner hA hp₀ hp₁.le hx) fun heq ↦
    hne ((re_inner_cfc_rpow_eq_rpow_re_inner_iff hA hp₀ hp₁ hx).mp heq)

/-- Square-root specialization (`p = 1 / 2`) of McCarthy's inequality: for `0 ≤ A` and `‖x‖ = 1`,
`RCLike.re ⟪CFC.sqrt A x, x⟫_𝕜 ≤ √(RCLike.re ⟪A x, x⟫_𝕜)`. -/
theorem re_inner_sqrt_le_sqrt_re_inner {A : H →L[𝕜] H} (hA : 0 ≤ A) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪CFC.sqrt A x, x⟫_𝕜 ≤ √(RCLike.re ⟪A x, x⟫_𝕜) := by
  rw [CFC.sqrt_eq_rpow (a := A), ← CFC.rpow_eq_pow, Real.sqrt_eq_rpow]
  exact re_inner_cfc_rpow_le_rpow_re_inner hA (by norm_num) (by norm_num) hx

/-- Equality characterization for the square-root McCarthy inequality (`p = 1 / 2`). -/
theorem re_inner_sqrt_eq_sqrt_re_inner_iff {A : H →L[𝕜] H} (hA : 0 ≤ A) {x : H} (hx : ‖x‖ = 1) :
    RCLike.re ⟪CFC.sqrt A x, x⟫_𝕜 = √(RCLike.re ⟪A x, x⟫_𝕜) ↔
      A x = (RCLike.re ⟪A x, x⟫_𝕜 : 𝕜) • x := by
  rw [CFC.sqrt_eq_rpow (a := A), ← CFC.rpow_eq_pow, Real.sqrt_eq_rpow]
  exact re_inner_cfc_rpow_eq_rpow_re_inner_iff hA (by norm_num) (by norm_num) hx

/-- Homogeneous unnormalized superlinear McCarthy inequality (`1 ≤ p`), valid for all `x : H`:
`(RCLike.re ⟪A x, x⟫_𝕜) ^ p ≤ ‖x‖ ^ (2 * (p - 1)) * RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜`. -/
theorem rpow_re_inner_le_norm_rpow_mul_re_inner_rpow {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ}
    (hp : 1 ≤ p) (x : H) :
    (RCLike.re ⟪A x, x⟫_𝕜) ^ p ≤ ‖x‖ ^ (2 * (p - 1)) * RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 := by
  by_cases hx0 : x = 0
  · simp [hx0, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨hu, hscaleA⟩ := re_inner_eq_norm_sq_mul_re_inner_unit hx0 A
    obtain ⟨-, hscaleAp⟩ := re_inner_eq_norm_sq_mul_re_inner_unit hx0 (CFC.rpow A p)
    have hu_nn := re_inner_nonneg_of_nonneg hA (((‖x‖ : 𝕜)⁻¹) • x)
    have hexp : (‖x‖ ^ 2) ^ p = ‖x‖ ^ (2 * (p - 1)) * ‖x‖ ^ 2 := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; ring
    rw [hscaleA, Real.mul_rpow (sq_nonneg ‖x‖) hu_nn, hexp, hscaleAp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_re_inner_le_re_inner_cfc_rpow hA hp hu)
      (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (sq_nonneg ‖x‖))

/-- Homogeneous unnormalized sublinear McCarthy inequality (`0 < p ≤ 1`), valid for all `x : H`:
`RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 ≤ ‖x‖ ^ (2 * (1 - p)) * (RCLike.re ⟪A x, x⟫_𝕜) ^ p`. -/
theorem re_inner_rpow_le_norm_rpow_mul_rpow_re_inner {A : H →L[𝕜] H} (hA : 0 ≤ A) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (x : H) :
    RCLike.re ⟪CFC.rpow A p x, x⟫_𝕜 ≤ ‖x‖ ^ (2 * (1 - p)) * (RCLike.re ⟪A x, x⟫_𝕜) ^ p := by
  by_cases hx0 : x = 0
  · simp [hx0, Real.zero_rpow hp₀.ne']
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨hu, hscaleA⟩ := re_inner_eq_norm_sq_mul_re_inner_unit hx0 A
    obtain ⟨-, hscaleAp⟩ := re_inner_eq_norm_sq_mul_re_inner_unit hx0 (CFC.rpow A p)
    have hu_nn := re_inner_nonneg_of_nonneg hA (((‖x‖ : 𝕜)⁻¹) • x)
    have hexp : ‖x‖ ^ (2 * (1 - p)) * (‖x‖ ^ 2) ^ p = ‖x‖ ^ 2 := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; ring
    rw [hscaleAp, hscaleA, Real.mul_rpow (sq_nonneg ‖x‖) hu_nn, ← mul_assoc, hexp]
    exact mul_le_mul_of_nonneg_left (re_inner_cfc_rpow_le_rpow_re_inner hA hp₀ hp₁ hu)
      (sq_nonneg ‖x‖)

end ConvexCFC

/-! ### Part 3: Positive-Congruence Numerical Radius Power Identities -/

section PositiveCongruence

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Congruence `A.adjoint ∘L X ∘L A` of a positive operator `0 ≤ X` is positive. -/
theorem adjoint_comp_nonneg {X : H →L[𝕜] H} (hX : 0 ≤ X) (A : H →L[𝕜] H) :
    0 ≤ A.adjoint ∘L X ∘L A := by
  rw [nonneg_iff_isPositive] at hX ⊢
  simpa only [adjoint_adjoint, comp_assoc] using hX.conj_adjoint A.adjoint

/-- Any finite sum of positive congruences `∑ i ∈ s, (A i).adjoint ∘L X ∘L A i` (`0 ≤ X`) is
positive. -/
theorem sum_adjoint_comp_nonneg {ι : Type*} (s : Finset ι) (A : ι → H →L[𝕜] H) {X : H →L[𝕜] H}
    (hX : 0 ≤ X) :
    0 ≤ ∑ i ∈ s, (A i).adjoint ∘L X ∘L A i :=
  Finset.sum_nonneg fun i _ ↦ adjoint_comp_nonneg hX (A i)

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- For any positive operator `B : H →L[𝕜] H` (`0 ≤ B`) and `0 < r`,
`(CFC.rpow B r).numericalRadius = B.numericalRadius ^ r`. -/
theorem numericalRadius_rpow_of_nonneg {B : H →L[𝕜] H} (hB : 0 ≤ B) {r : ℝ} (hr : 0 < r) :
    (CFC.rpow B r).numericalRadius = B.numericalRadius ^ r := by
  have hBsa : IsSelfAdjoint B := (nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have hBr_sa : IsSelfAdjoint (CFC.rpow B r) :=
    (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := B) (y := r))).isSelfAdjoint
  have hrcfc := restrictScalars_cfc (fun x : ℝ ↦ x ^ r) B
  let := InnerProductSpace.rclikeToReal 𝕜 H
  let Φ := restrictScalarsStarAlgHom 𝕜 H
  have hiso := isometry_restrictScalarsStarAlgHom 𝕜 H
  have hnormΦ : ∀ S : H →L[𝕜] H, ‖Φ S‖ = ‖S‖ :=
    fun S ↦ hiso.norm_map_of_map_zero (map_zero Φ) S
  have hΦB : 0 ≤ Φ B := map_nonneg Φ hB
  rw [hBr_sa.numericalRadius_eq_opNorm, hBsa.numericalRadius_eq_opNorm,
    CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hB, ← hnormΦ (cfc (fun x : ℝ ↦ x ^ r) B),
    restrictScalarsStarAlgHom_apply, hrcfc, ← restrictScalarsStarAlgHom_apply,
    ← CFC.rpow_eq_cfc_real hΦB, CFC.norm_rpow (Φ B) hr hΦB, hnormΦ B]

/-- For any positive operator `B : H →L[𝕜] H` (`0 ≤ B`),
`(CFC.sqrt B).numericalRadius = √B.numericalRadius`. -/
theorem numericalRadius_sqrt_of_nonneg {B : H →L[𝕜] H} (hB : 0 ≤ B) :
    (CFC.sqrt B).numericalRadius = √B.numericalRadius := by
  rw [CFC.sqrt_eq_rpow (a := B), ← CFC.rpow_eq_pow, Real.sqrt_eq_rpow]
  exact numericalRadius_rpow_of_nonneg hB (by norm_num)

/-- **Positive-congruence numerical radius power identity**: for `0 ≤ X`, a finite family
`A : ι → H →L[𝕜] H`, `s : Finset ι`, and `0 < r`,
`(CFC.rpow (∑ i ∈ s, (A i).adjoint ∘L X ∘L A i) r).numericalRadius =
  (∑ i ∈ s, (A i).adjoint ∘L X ∘L A i).numericalRadius ^ r`. -/
theorem numericalRadius_rpow_sum_adjoint_comp {ι : Type*} (s : Finset ι) (A : ι → H →L[𝕜] H)
    {X : H →L[𝕜] H} (hX : 0 ≤ X) {r : ℝ} (hr : 0 < r) :
    (CFC.rpow (∑ i ∈ s, (A i).adjoint ∘L X ∘L A i) r).numericalRadius =
      (∑ i ∈ s, (A i).adjoint ∘L X ∘L A i).numericalRadius ^ r :=
  numericalRadius_rpow_of_nonneg (sum_adjoint_comp_nonneg s A hX) hr

/-- **Positive-congruence numerical radius square-root identity**: for `0 ≤ X`, a finite family
`A : ι → H →L[𝕜] H`, and `s : Finset ι`,
`(CFC.sqrt (∑ i ∈ s, (A i).adjoint ∘L X ∘L A i)).numericalRadius =
  √(∑ i ∈ s, (A i).adjoint ∘L X ∘L A i).numericalRadius`. -/
theorem numericalRadius_sqrt_sum_adjoint_comp {ι : Type*} (s : Finset ι) (A : ι → H →L[𝕜] H)
    {X : H →L[𝕜] H} (hX : 0 ≤ X) :
    (CFC.sqrt (∑ i ∈ s, (A i).adjoint ∘L X ∘L A i)).numericalRadius =
      √(∑ i ∈ s, (A i).adjoint ∘L X ∘L A i).numericalRadius :=
  numericalRadius_sqrt_of_nonneg (sum_adjoint_comp_nonneg s A hX)

end PositiveCongruence

/-! ### Part 4: Concrete `EuclideanSpace ℂ (Fin 2)` Strict-Separation and Equality Example -/

section Witnesses

/-- Explicit witness on `EuclideanSpace ℂ (Fin 2)`: the positive operator `A = diag(1, 4)`
satisfies simultaneously:
1. Strict McCarthy inequalities at the non-eigenvector `u = (e₀ + e₁) / √2` (`‖u‖ = 1`):
   `(re ⟪A u, u⟫) ^ 2 < re ⟪A ^ (2 : ℝ) u, u⟫` and `re ⟪√A u, u⟫ < √(re ⟪A u, u⟫)`;
2. Exact McCarthy equalities at the unit eigenvector `e₀` (`A e₀ = e₀`):
   `(re ⟪A e₀, e₀⟫) ^ 2 = re ⟪A ^ (2 : ℝ) e₀, e₀⟫` and `re ⟪√A e₀, e₀⟫ = √(re ⟪A e₀, e₀⟫)`. -/
theorem exists_strict_and_eq_mccarthy_finTwo :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (u v : EuclideanSpace ℂ (Fin 2)),
      0 ≤ A ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (RCLike.re ⟪A u, u⟫_ℂ) ^ (2 : ℝ) < RCLike.re ⟪CFC.rpow A 2 u, u⟫_ℂ ∧
      RCLike.re ⟪CFC.sqrt A u, u⟫_ℂ < √(RCLike.re ⟪A u, u⟫_ℂ) ∧
      RCLike.re ⟪CFC.rpow A 2 v, v⟫_ℂ = (RCLike.re ⟪A v, v⟫_ℂ) ^ (2 : ℝ) ∧
      RCLike.re ⟪CFC.sqrt A v, v⟫_ℂ = √(RCLike.re ⟪A v, v⟫_ℂ) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀_norm : ‖e₀‖ = 1 := horth.1 0
  have he₁_norm : ‖e₁‖ = 1 := horth.1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; simp
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁_norm]; simp
  let P₁ := InnerProductSpace.rankOne ℂ e₁ e₁
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 + (3 : ℝ) • P₁
  have hP₁_nn : 0 ≤ P₁ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
  have hA_nn : 0 ≤ A := add_nonneg zero_le_one (smul_nonneg (by norm_num) hP₁_nn)
  let u : EuclideanSpace ℂ (Fin 2) := (((√2)⁻¹ : ℝ) : ℂ) • (e₀ + e₁)
  have hu_norm : ‖u‖ = 1 := by
    have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ), h01, map_zero, he₀_norm, he₁_norm]; norm_num
    have hsum_norm : ‖e₀ + e₁‖ = √2 := by rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsum_norm,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hP₁_e₀ : P₁ e₀ = 0 := by rw [InnerProductSpace.rankOne_apply, h10, zero_smul]
  have hP₁_e₁ : P₁ e₁ = e₁ := by rw [InnerProductSpace.rankOne_apply, h11, one_smul]
  have hAe₀ : A e₀ = (1 : ℂ) • e₀ := by simp [A, hP₁_e₀]
  have hAe₁ : A e₁ = (4 : ℂ) • e₁ := by
    change e₁ + (3 : ℂ) • P₁ e₁ = (4 : ℂ) • e₁
    rw [hP₁_e₁]; module
  have hre_Ae₀ : RCLike.re ⟪A e₀, e₀⟫_ℂ = 1 := by
    rw [hAe₀, one_smul, h00, RCLike.one_re]
  have hAu_not_eig : A u ≠ (RCLike.re ⟪A u, u⟫_ℂ : ℂ) • u := fun heig ↦ by
    have hc : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two))
    set μu : ℂ := (RCLike.re ⟪A u, u⟫_ℂ : ℂ)
    have hAu : A (e₀ + e₁) = μu • (e₀ + e₁) := by
      apply smul_right_injective _ hc
      change A ((((√2)⁻¹ : ℝ) : ℂ) • (e₀ + e₁)) = μu • ((((√2)⁻¹ : ℝ) : ℂ) • (e₀ + e₁)) at heig
      rwa [map_smul, smul_comm] at heig
    rw [map_add, hAe₀, hAe₁, smul_add] at hAu
    have hin0 : ⟪e₀, (1 : ℂ) • e₀ + (4 : ℂ) • e₁⟫_ℂ =
        ⟪e₀, (RCLike.re ⟪A u, u⟫_ℂ : ℂ) • e₀ + (RCLike.re ⟪A u, u⟫_ℂ : ℂ) • e₁⟫_ℂ :=
      congrArg (⟪e₀, ·⟫_ℂ) hAu
    have hin1 : ⟪e₁, (1 : ℂ) • e₀ + (4 : ℂ) • e₁⟫_ℂ =
        ⟪e₁, (RCLike.re ⟪A u, u⟫_ℂ : ℂ) • e₀ + (RCLike.re ⟪A u, u⟫_ℂ : ℂ) • e₁⟫_ℂ :=
      congrArg (⟪e₁, ·⟫_ℂ) hAu
    simp only [inner_add_right, inner_smul_right, h00, h01, h10, h11, mul_one, mul_zero,
      add_zero, zero_add] at hin0 hin1
    have h14 : (1 : ℂ) = 4 := hin0.trans hin1.symm
    norm_num at h14
  refine ⟨A, u, e₀, hA_nn, hu_norm, he₀_norm,
    rpow_re_inner_lt_re_inner_cfc_rpow_of_not_eigenvector hA_nn one_lt_two hu_norm hAu_not_eig,
    re_inner_sqrt_le_sqrt_re_inner hA_nn hu_norm |>.lt_of_ne fun heq ↦
      hAu_not_eig ((re_inner_sqrt_eq_sqrt_re_inner_iff hA_nn hu_norm).mp heq),
    (rpow_re_inner_eq_re_inner_cfc_rpow_iff hA_nn one_lt_two he₀_norm).mpr
      (by simpa [hre_Ae₀] using hAe₀),
    (re_inner_sqrt_eq_sqrt_re_inner_iff hA_nn he₀_norm).mpr
      (by simpa [hre_Ae₀] using hAe₀)⟩

end Witnesses

end ContinuousLinearMap
