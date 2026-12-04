module

public import PaperLib.Analysis.Normed.InjectiveBanach.Basic
public import PaperLib.Analysis.Normed.InjectiveBanach.SingularDual

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Hyperplane Projections and Minimal Projections in `ℓ_∞(ℕ, 𝕜)`

This module develops the operator-norm theory of projections onto closed hyperplanes and establishes
the **Baronti–Franchetti (1990)** and **Blatter–Cheney (1974)** theorems for closed hyperplanes of
`ℓ_∞(ℕ, 𝕜)` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Rank-one hyperplane projections (`PaperLib.Submodule.hyperplaneProj`)**: For a nonzero
   continuous linear functional `f : StrongDual 𝕜 X` on a normed `𝕜`-space `X`, the endomorphism
   projections onto `ker f` are precisely the rank-one operators `x ↦ x - f x • y` with
   `f y = 1`, and when `[RCLike 𝕜]`, the projection-norm infimum
   `sInf ((‖·‖) '' PaperLib.Submodule.projectionsOnto (LinearMap.ker f.toLinearMap))` is always at
   most `2`.
2. **Diagonal sign-clearing self-isometries (`PaperLib.lp.unimodularSign`,
   `PaperLib.lp.diagSignIsometry`)**: Coordinatewise multiplication by a unimodular sequence
   `a : ℕ → 𝕜` (`∀ j, ‖a j‖ = 1`) is a surjective `𝕜`-linear isometry of `ℓ_∞(ℕ, 𝕜)` preserving
   `c₀(ℕ, 𝕜)^⊥` and norm attainment, allowing any `ℓ₁(ℕ, 𝕜)` sequence `h` to be phase-cleared to
   `(‖h j‖ : 𝕜)`.
3. **Exact coordinate supremum norm formula (`PaperLib.lp.norm_hyperplaneProj_eq_iSup`)**: For
   `f = l1ToStrongDualInfty 𝕜 h + g` (`g ∈ c0Annihilator 𝕜`) of norm `1` and `y ∈ ℓ_∞(ℕ, 𝕜)` with
   `f y = 1`, `‖PaperLib.Submodule.hyperplaneProj f y‖` equals
   `⨆ j : ℕ, (‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖))`.
4. **Baronti–Franchetti and Blatter–Cheney theorems**: When `‖h k‖ < 1 / 2` for all `k : ℕ`, the
   series `∑' k, ‖h k‖ / (1 - 2 * ‖h k‖)` converges, its sum plus `‖g‖` is at least `1`, and the
   infimum projection norm onto `ker f` equals `1 + (‖g‖ + ∑' k, ‖h k‖ / (1 - 2 * ‖h k‖))⁻¹`.
   Minimal projections fail to exist whenever `g ≠ 0` is not norm-attaining and exist whenever
   `g = 0`; for `g ∈ c0Annihilator 𝕜` with `‖g‖ = 1`, `ker g` has relative projection constant `2`
   and is `2`-injective if and only if `g` is norm-attaining.

## Main declarations

- `PaperLib.Submodule.hyperplaneProj`,
  `PaperLib.Submodule.mem_projectionsOnto_ker_iff_exists_hyperplaneProj`,
  `PaperLib.Submodule.hyperplaneProj_mem_projectionsOnto_iff`,
  `PaperLib.Submodule.sInf_norm_projectionsOnto_ker_le_two`: rank-one parameterization and
  universal norm bound `2` for hyperplane projections.
- `PaperLib.lp.unimodularSign`, `PaperLib.lp.diagSignIsometry`,
  `PaperLib.lp.phaseClearingSequence`, `PaperLib.lp.absSeqLpOne`,
  `PaperLib.lp.comp_diagSignIsometry_phaseClearing`: unimodular diagonal self-isometries of
  `ℓ_∞(ℕ, 𝕜)` and phase clearing on `ℓ_∞(ℕ, 𝕜)^*`.
- `PaperLib.lp.norm_hyperplaneProj_eq_iSup`: exact coordinate supremum formula for the operator
  norm of a hyperplane projection on `ℓ_∞(ℕ, 𝕜)`.
- `PaperLib.lp.summable_barontiFranchettiTerm`,
  `PaperLib.lp.one_le_norm_add_tsum_barontiFranchettiTerm`,
  `PaperLib.lp.sInf_norm_projectionsOnto_ker_eq`,
  `PaperLib.lp.not_exists_isMinimalProjection_ker_of_not_isNormAttaining`,
  `PaperLib.lp.exists_isMinimalProjection_ker_of_c0Annihilator_eq_zero`,
  `PaperLib.lp.uniformSumSeq`, `PaperLib.lp.sInf_norm_projectionsOnto_ker_uniformSum`:
  Baronti–Franchetti projection constant and minimal projection existence/non-existence theorems.
- `PaperLib.lp.sInf_norm_projectionsOnto_ker_c0Annihilator_eq_two`,
  `PaperLib.lp.isLambdaInjective_two_ker_c0Annihilator_iff`: Blatter–Cheney characterization of
  `2`-injective singular hyperplanes in `ℓ_∞(ℕ, 𝕜)`.
-/

public section

open Filter Metric Topology
open scoped ENNReal NNReal ComplexConjugate

universe u v

namespace PaperLib

/-! ### Rank-one parameterization and universal bound for hyperplane projections -/

namespace Submodule

section HyperplaneProj

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The rank-one hyperplane projection `x ↦ x - f x • y` along `y` onto `ker f`. -/
def hyperplaneProj (f : StrongDual 𝕜 X) (y : X) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X - f.smulRight y

/-- Defining formula for `PaperLib.Submodule.hyperplaneProj`. -/
theorem hyperplaneProj_def (f : StrongDual 𝕜 X) (y : X) :
    hyperplaneProj f y = ContinuousLinearMap.id 𝕜 X - f.smulRight y :=
  (rfl)

/-- Pointwise evaluation formula for `PaperLib.Submodule.hyperplaneProj`. -/
@[simp, grind =]
theorem hyperplaneProj_apply (f : StrongDual 𝕜 X) (y x : X) :
    hyperplaneProj f y x = x - f x • y :=
  (rfl)

/-- For a nonzero continuous linear functional `f : StrongDual 𝕜 X`, the endomorphism projections
onto `ker f` are precisely the rank-one operators `hyperplaneProj f y` with `f y = 1`. -/
theorem mem_projectionsOnto_ker_iff_exists_hyperplaneProj
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) {P : X →L[𝕜] X} :
    P ∈ projectionsOnto (LinearMap.ker f.toLinearMap) ↔
      ∃ y : X, f y = 1 ∧ P = hyperplaneProj f y := by
  rw [mem_projectionsOnto_iff]
  constructor
  · rintro ⟨hrange, hfix⟩
    have hex : ∃ x₀ : X, f x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (ContinuousLinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hex
    let z₀ : X := (f x₀)⁻¹ • x₀
    have hfz₀ : f z₀ = 1 := by simp [z₀, inv_mul_cancel₀ hx₀]
    let y : X := z₀ - P z₀
    have hPz₀ : f (P z₀) = 0 := hrange ⟨z₀, rfl⟩
    refine ⟨y, ?_, ?_⟩
    · simp [y, hfz₀, hPz₀]
    · ext x
      have hker : x - f x • z₀ ∈ LinearMap.ker f.toLinearMap := by
        simp [LinearMap.mem_ker, hfz₀]
      have hPx := hfix (x - f x • z₀) hker
      rw [map_sub, map_smul] at hPx
      rw [hyperplaneProj_apply]
      have hsub : P x = x - f x • z₀ + f x • P z₀ := eq_add_of_sub_eq hPx
      rw [hsub]
      simp only [y, smul_sub]
      abel
  · rintro ⟨y, hfy, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      simp [LinearMap.mem_ker, hfy]
    · intro x hx
      have hfx : f x = 0 := LinearMap.mem_ker.mp hx
      simp [hfx]

/-- For `f ≠ 0`, `hyperplaneProj f y` belongs to `projectionsOnto (LinearMap.ker f.toLinearMap)`
if and only if `f y = 1`. -/
theorem hyperplaneProj_mem_projectionsOnto_iff
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) (y : X) :
    hyperplaneProj f y ∈ projectionsOnto (LinearMap.ker f.toLinearMap) ↔ f y = 1 := by
  constructor
  · intro hP
    rw [mem_projectionsOnto_iff] at hP
    have hex : ∃ x₀ : X, f x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (ContinuousLinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hex
    have hker : f (hyperplaneProj f y x₀) = 0 := hP.1 ⟨x₀, rfl⟩
    rw [hyperplaneProj_apply, map_sub, map_smul, smul_eq_mul] at hker
    have hmul : f x₀ * (1 - f y) = 0 := by linear_combination hker
    have hsub : 1 - f y = 0 := (mul_eq_zero.mp hmul).resolve_left hx₀
    exact (sub_eq_zero.mp hsub).symm
  · intro hfy
    exact (mem_projectionsOnto_ker_iff_exists_hyperplaneProj hf).mpr ⟨y, hfy, rfl⟩

end HyperplaneProj

section HyperplaneBound

/-- Over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), every closed hyperplane `ker f` (`f ≠ 0`) in a normed
`𝕜`-space `X` admits projections of operator norm arbitrarily close to `2`, so
`sInf ((‖·‖) '' PaperLib.Submodule.projectionsOnto (LinearMap.ker f.toLinearMap)) ≤ 2`. -/
theorem sInf_norm_projectionsOnto_ker_le_two {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    sInf ((‖·‖) '' projectionsOnto (LinearMap.ker f.toLinearMap)) ≤ 2 := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hbdd : BddBelow ((‖·‖) '' projectionsOnto (LinearMap.ker f.toLinearMap)) :=
    ⟨0, by rintro _ ⟨P, -, rfl⟩; exact norm_nonneg P⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min (‖f‖ / 2) (ε * ‖f‖ / (2 * (1 + ε)))
  have hδ_pos : 0 < δ := lt_min (half_pos hf_pos) (by positivity)
  have hδ_le_half : δ ≤ ‖f‖ / 2 := min_le_left _ _
  have hsub_pos : 0 < ‖f‖ - δ := by linarith
  have hex : ∃ x : X, ‖x‖ ≤ 1 ∧ ‖f‖ - δ < ‖f x‖ := by
    by_contra h
    push Not at h
    have hle : ‖f‖ ≤ ‖f‖ - δ := f.opNorm_le_bound hsub_pos.le fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set z : X := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
      have hz : ‖z‖ ≤ 1 := by simp [z, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hfz : ‖w‖⁻¹ * ‖f w‖ ≤ ‖f‖ - δ := by
        simpa [z, map_smul, norm_smul] using h z hz
      rwa [inv_mul_le_iff₀ hw_pos, mul_comm] at hfz
    linarith
  obtain ⟨x, hx_le, hfx_gt⟩ := hex
  have hfx_pos : 0 < ‖f x‖ := hsub_pos.trans hfx_gt
  have hfx_ne : f x ≠ 0 := norm_pos_iff.mp hfx_pos
  set y : X := (f x)⁻¹ • x
  have hfy : f y = 1 := by simp [y, inv_mul_cancel₀ hfx_ne]
  have hy_norm : ‖y‖ ≤ (‖f‖ - δ)⁻¹ := by
    calc ‖y‖ = ‖f x‖⁻¹ * ‖x‖ := by simp [y, norm_smul]
      _ ≤ ‖f x‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hx_le (by positivity)
      _ = ‖f x‖⁻¹ := mul_one _
      _ ≤ (‖f‖ - δ)⁻¹ := inv_anti₀ hsub_pos hfx_gt.le
  let P : X →L[𝕜] X := hyperplaneProj f y
  have hP_mem : P ∈ projectionsOnto (LinearMap.ker f.toLinearMap) :=
    (hyperplaneProj_mem_projectionsOnto_iff hf y).mpr hfy
  have hfrac_le : ‖f‖ * (‖f‖ - δ)⁻¹ ≤ 1 + ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hsub_pos]
    have h1 : δ ≤ ε * ‖f‖ / (2 * (1 + ε)) := min_le_right _ _
    have h2 : δ * (2 * (1 + ε)) ≤ ε * ‖f‖ := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hP_norm : ‖P‖ ≤ 2 + ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    calc ‖P z‖ = ‖z - f z • y‖ := rfl
      _ ≤ ‖z‖ + ‖f z • y‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖f z‖ * ‖y‖ := by rw [norm_smul]
      _ ≤ ‖z‖ + (‖f‖ * ‖z‖) * (‖f‖ - δ)⁻¹ :=
          add_le_add_right (mul_le_mul (f.le_opNorm z) hy_norm (norm_nonneg y) (by positivity)) _
      _ = (1 + ‖f‖ * (‖f‖ - δ)⁻¹) * ‖z‖ := by ring
      _ ≤ (2 + ε) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  exact (csInf_le hbdd ⟨P, hP_mem, rfl⟩).trans hP_norm

end HyperplaneBound

end Submodule

/-! ### Diagonal sign-clearing self-isometries of `ℓ_∞(ℕ, 𝕜)` -/

namespace lp

section DiagSignIsometry

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Unimodular sign `z / ‖z‖` for `z ≠ 0`, extended by `1` at `z = 0`. -/
noncomputable def unimodularSign (z : 𝕜) : 𝕜 :=
  if z = 0 then 1 else z / (‖z‖ : 𝕜)

/-- Every value of `PaperLib.lp.unimodularSign` has modulus `1`. -/
@[simp, grind =]
theorem norm_unimodularSign (z : 𝕜) : ‖unimodularSign z‖ = 1 := by
  rw [unimodularSign]
  split_ifs with hz
  · exact norm_one
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hz_pos, div_self hz_pos.ne']

/-- Multiplying `z` on the left by `star (unimodularSign z)` clears its phase to `(‖z‖ : 𝕜)`. -/
theorem star_unimodularSign_mul (z : 𝕜) :
    star (unimodularSign z) * z = (‖z‖ : 𝕜) := by
  rw [unimodularSign]
  split_ifs with hz
  · simp [hz]
  · have hz_ne : (‖z‖ : 𝕜) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr hz).ne'
    rw [star_div₀, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_mul,
      sq, mul_div_cancel_left₀ _ hz_ne]

private lemma star_mul_self_of_norm_eq_one {z : 𝕜} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, hz]
  norm_num

private lemma mul_star_self_of_norm_eq_one {z : 𝕜} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one hz]

/-- Coordinatewise multiplication by a unimodular sequence `a : ℕ → 𝕜` (`∀ j, ‖a j‖ = 1`) defines a
surjective `𝕜`-linear self-isometry of `ℓ_∞(ℕ, 𝕜)`. -/
noncomputable def diagSignIsometry (a : ℕ → 𝕜) (ha : ∀ j : ℕ, ‖a j‖ = 1) :
    lp (fun _ : ℕ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  let mulSeq (b : ℕ → 𝕜) (hb : ∀ j : ℕ, ‖b j‖ = 1)
      (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun j ↦ b j * x j, memℓp_infty ⟨‖x‖, by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [norm_mul, hb j, one_mul]
      exact _root_.lp.norm_apply_le_norm (by simp) x j⟩⟩
  { toFun := mulSeq a ha
    invFun := mulSeq (fun j ↦ star (a j)) (fun j ↦ by rw [norm_star, ha j])
    left_inv := fun x ↦ by
      ext j
      change star (a j) * (a j * x j) = x j
      rw [← mul_assoc, star_mul_self_of_norm_eq_one (ha j), one_mul]
    right_inv := fun x ↦ by
      ext j
      change a j * (star (a j) * x j) = x j
      rw [← mul_assoc, mul_star_self_of_norm_eq_one (ha j), one_mul]
    map_add' := fun x y ↦ by
      ext j
      change a j * (x j + y j) = a j * x j + a j * y j
      ring
    map_smul' := fun c x ↦ by
      ext j
      change a j * (c * x j) = c * (a j * x j)
      ring
    norm_map' := fun x ↦ by
      refine le_antisymm ?_ ?_
      · refine _root_.lp.norm_le_of_forall_le (norm_nonneg x) fun j ↦ ?_
        change ‖a j * x j‖ ≤ ‖x‖
        rw [norm_mul, ha j, one_mul]
        exact _root_.lp.norm_apply_le_norm (by simp) x j
      · refine _root_.lp.norm_le_of_forall_le (norm_nonneg _) fun j ↦ ?_
        have hj : ‖x j‖ = ‖a j * x j‖ := by rw [norm_mul, ha j, one_mul]
        rw [hj]
        exact _root_.lp.norm_apply_le_norm (by simp) (mulSeq a ha x) j }

/-- Coordinate evaluation of `PaperLib.lp.diagSignIsometry`. -/
@[simp, grind =]
theorem diagSignIsometry_apply (a : ℕ → 𝕜) (ha : ∀ j : ℕ, ‖a j‖ = 1)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (j : ℕ) :
    diagSignIsometry a ha x j = a j * x j :=
  (rfl)

/-- Coordinate evaluation of `(PaperLib.lp.diagSignIsometry a ha).symm`. -/
@[simp, grind =]
theorem diagSignIsometry_symm_apply (a : ℕ → 𝕜) (ha : ∀ j : ℕ, ‖a j‖ = 1)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (j : ℕ) :
    (diagSignIsometry a ha).symm x j = star (a j) * x j :=
  (rfl)

/-- Coordinatewise conjugate unimodular phase sequence `j ↦ star (unimodularSign (h j))`. -/
noncomputable def phaseClearingSequence (h : lp (fun _ : ℕ ↦ 𝕜) 1) : ℕ → 𝕜 :=
  fun j ↦ star (unimodularSign (h j))

/-- Every entry of `PaperLib.lp.phaseClearingSequence h` has modulus `1`. -/
theorem norm_phaseClearingSequence (h : lp (fun _ : ℕ ↦ 𝕜) 1) (j : ℕ) :
    ‖phaseClearingSequence h j‖ = 1 := by
  rw [phaseClearingSequence, norm_star, norm_unimodularSign]

/-- Coordinatewise modulus sequence `j ↦ (‖h j‖ : 𝕜)` in `ℓ_1(ℕ, 𝕜)`. -/
noncomputable def absSeqLpOne (h : lp (fun _ : ℕ ↦ 𝕜) 1) : lp (fun _ : ℕ ↦ 𝕜) 1 :=
  ⟨fun j ↦ (‖h j‖ : 𝕜), by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num)]
    simpa [RCLike.norm_ofReal] using (_root_.lp.hasSum_norm_one h).summable⟩

/-- Coordinate evaluation of `PaperLib.lp.absSeqLpOne`. -/
@[simp, grind =]
theorem absSeqLpOne_apply (h : lp (fun _ : ℕ ↦ 𝕜) 1) (j : ℕ) :
    absSeqLpOne h j = (‖h j‖ : 𝕜) :=
  (rfl)

/-- `PaperLib.lp.absSeqLpOne h` has the same `ℓ_1` norm as `h`. -/
@[simp, grind =]
theorem norm_absSeqLpOne (h : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖absSeqLpOne h‖ = ‖h‖ :=
  (_root_.lp.hasSum_norm_one (absSeqLpOne h)).unique
    (by simpa [absSeqLpOne_apply, RCLike.norm_ofReal] using _root_.lp.hasSum_norm_one h)

/-- Precomposing `l1ToStrongDualInfty 𝕜 h + g` with the phase-clearing diagonal self-isometry
replaces `h` by the nonnegative real sequence `absSeqLpOne h`. -/
theorem comp_diagSignIsometry_phaseClearing
    (h : lp (fun _ : ℕ ↦ 𝕜) 1) (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    (l1ToStrongDualInfty 𝕜 h + g).comp
        (diagSignIsometry (phaseClearingSequence h)
          (norm_phaseClearingSequence h)).toLinearIsometry.toContinuousLinearMap =
      l1ToStrongDualInfty 𝕜 (absSeqLpOne h) +
        g.comp (diagSignIsometry (phaseClearingSequence h)
          (norm_phaseClearingSequence h)).toLinearIsometry.toContinuousLinearMap := by
  rw [ContinuousLinearMap.add_comp]
  congr 1
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, l1ToStrongDualInfty_apply, diagSignIsometry_apply,
    phaseClearingSequence, absSeqLpOne_apply]
  refine tsum_congr fun j ↦ ?_
  calc h j * (star (unimodularSign (h j)) * x j)
      = (star (unimodularSign (h j)) * h j) * x j := by ring
    _ = (‖h j‖ : 𝕜) * x j := by rw [star_unimodularSign_mul]

/-- Precomposing a singular functional `g ∈ c₀(ℕ, 𝕜)^⊥` with `PaperLib.lp.diagSignIsometry`
preserves membership in `c₀(ℕ, 𝕜)^⊥`. -/
theorem comp_diagSignIsometry_mem_c0Annihilator
    {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hg : g ∈ c0Annihilator 𝕜)
    (a : ℕ → 𝕜) (ha : ∀ j : ℕ, ‖a j‖ = 1) :
    g.comp (diagSignIsometry a ha).toLinearIsometry.toContinuousLinearMap ∈ c0Annihilator 𝕜 := by
  rw [mem_c0Annihilator_iff] at hg ⊢
  intro x hx
  apply hg
  rw [mem_c0Submodule_iff, tendsto_zero_iff_norm_tendsto_zero] at hx ⊢
  simpa [diagSignIsometry_apply, norm_mul, ha] using hx

/-- Precomposing a functional `φ` with `PaperLib.lp.diagSignIsometry` preserves its operator
norm. -/
theorem norm_comp_diagSignIsometry
    (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    (a : ℕ → 𝕜) (ha : ∀ j : ℕ, ‖a j‖ = 1) :
    ‖φ.comp (diagSignIsometry a ha).toLinearIsometry.toContinuousLinearMap‖ = ‖φ‖ := by
  let U := diagSignIsometry a ha
  refine le_antisymm ?_ ?_
  · exact (φ.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg φ) U.toLinearIsometry.norm_toContinuousLinearMap_le)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    calc ‖φ x‖ = ‖φ (U (U.symm x))‖ := by rw [U.apply_symm_apply]
      _ ≤ ‖φ.comp U.toLinearIsometry.toContinuousLinearMap‖ * ‖U.symm x‖ :=
          (φ.comp U.toLinearIsometry.toContinuousLinearMap).le_opNorm (U.symm x)
      _ = ‖φ.comp U.toLinearIsometry.toContinuousLinearMap‖ * ‖x‖ := by rw [U.symm.norm_map]

/-- Precomposing a functional `φ` with `PaperLib.lp.diagSignIsometry` preserves and reflects norm
attainment. -/
theorem isNormAttaining_comp_diagSignIsometry_iff
    (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    (a : ℕ → 𝕜) (ha : ∀ j : ℕ, ‖a j‖ = 1) :
    _root_.PaperLib.ContinuousLinearMap.IsNormAttaining
        (φ.comp (diagSignIsometry a ha).toLinearIsometry.toContinuousLinearMap) ↔
      _root_.PaperLib.ContinuousLinearMap.IsNormAttaining φ := by
  let U := diagSignIsometry a ha
  rw [_root_.PaperLib.ContinuousLinearMap.isNormAttaining_iff,
    _root_.PaperLib.ContinuousLinearMap.isNormAttaining_iff,
    norm_comp_diagSignIsometry]
  constructor
  · rintro ⟨x, hx, hval⟩
    exact ⟨U x, by simpa [U.norm_map] using hx, hval⟩
  · rintro ⟨y, hy, hval⟩
    refine ⟨U.symm y, by simpa [U.symm.norm_map] using hy, ?_⟩
    have h1 : (φ.comp U.toLinearIsometry.toContinuousLinearMap) (U.symm y) = φ (U (U.symm y)) := rfl
    rw [h1, U.apply_symm_apply]
    exact hval

end DiagSignIsometry

/-! ### Exact coordinate supremum formula for hyperplane projection norms on `ℓ_∞(ℕ, 𝕜)` -/

section HyperplaneNormFormula

variable {𝕜 : Type u} [RCLike 𝕜]

private lemma mul_star_unimodularSign (z : 𝕜) :
    z * star (unimodularSign z) = (‖z‖ : 𝕜) := by
  rw [mul_comm, star_unimodularSign_mul]

private lemma exists_norm_le_one_and_apply_eq_real_aux
    (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, ∃ v : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖v‖ ≤ 1 ∧ ‖g‖ - δ ≤ r ∧ 0 ≤ r ∧ g v = (r : 𝕜) := by
  rcases (norm_nonneg g).eq_or_lt with hg0 | hg_pos
  · exact ⟨0, 0, by simp, by linarith, le_rfl, by simp⟩
  have hex : ∃ z : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖z‖ ≤ 1 ∧ ‖g‖ - δ ≤ ‖g z‖ := by
    by_contra h
    push Not at h
    have hle : ‖g‖ ≤ max (‖g‖ - δ) 0 := g.opNorm_le_bound (le_max_right _ _) fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set z : lp (fun _ : ℕ ↦ 𝕜) ∞ := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
      have hz : ‖z‖ ≤ 1 := by simp [z, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hgz : ‖w‖⁻¹ * ‖g w‖ ≤ max (‖g‖ - δ) 0 := by
        simpa [z, map_smul, norm_smul] using (h z hz).le.trans (le_max_left _ _)
      rwa [inv_mul_le_iff₀ hw_pos, mul_comm] at hgz
    rcases le_max_iff.mp hle with h1 | h2 <;> linarith
  obtain ⟨z, hz, hgz⟩ := hex
  set u : 𝕜 := star (unimodularSign (g z))
  have hu : ‖u‖ = 1 := by simp [u]
  have hgu : g (u • z) = (‖g z‖ : 𝕜) := by
    rw [map_smul, smul_eq_mul]
    exact star_unimodularSign_mul (g z)
  refine ⟨‖g z‖, u • z, ?_, hgz, norm_nonneg _, hgu⟩
  rw [norm_smul, hu, one_mul]
  exact hz

private lemma summable_l1_mul_lpInfty
    (h : lp (fun _ : ℕ ↦ 𝕜) 1) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    Summable (fun k : ℕ ↦ h k * x k) := by
  refine Summable.of_norm_bounded ((_root_.lp.hasSum_norm_one h).summable.mul_right ‖x‖) fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (_root_.lp.norm_apply_le_norm (by simp) x k) (norm_nonneg _)

private lemma summable_ite_not_lt {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} (hf : Summable f) (N : ℕ) :
    Summable (fun k : ℕ ↦ if k < N then 0 else f k) := by
  have hs1 : Summable (fun k : ℕ ↦ if k < N then f k else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦
      ite_eq_right (Finset.mem_range.not.mp hk)
  have heq : (fun k : ℕ ↦ if k < N then 0 else f k) =
      fun k ↦ f k - (if k < N then f k else 0) := by
    ext k; split_ifs <;> simp
  exact heq ▸ hf.sub hs1

private lemma summable_ite_ne {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} (hf : Summable f) (j : ℕ) :
    Summable (fun k : ℕ ↦ if k = j then 0 else f k) := by
  have hs1 : Summable (fun k : ℕ ↦ if k = j then f j else 0) :=
    summable_of_ne_finset_zero (s := {j}) fun k hk ↦
      ite_eq_right (Finset.notMem_singleton.mp hk)
  have heq : (fun k : ℕ ↦ if k = j then 0 else f k) =
      fun k ↦ f k - (if k = j then f j else 0) := by
    ext k; split_ifs with hkj <;> simp [hkj]
  exact heq ▸ hf.sub hs1

private lemma tsum_split_range {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} (hf : Summable f) (N : ℕ) :
    ∑' k : ℕ, f k = (∑ k ∈ Finset.range N, f k) + ∑' k : ℕ, if k < N then 0 else f k := by
  have hdecomp : f = fun k ↦ (if k < N then f k else 0) + (if k < N then 0 else f k) := by
    ext k; split_ifs <;> simp
  have hs1 : Summable (fun k : ℕ ↦ if k < N then f k else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦
      ite_eq_right (Finset.mem_range.not.mp hk)
  conv_lhs => rw [hdecomp]
  rw [hs1.tsum_add (summable_ite_not_lt hf N),
    tsum_eq_sum (s := Finset.range N) fun k hk ↦ ite_eq_right (Finset.mem_range.not.mp hk),
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)]

private lemma norm_tsum_tail_mul_le
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {w : lp (fun _ : ℕ ↦ 𝕜) ∞} (hw : ‖w‖ ≤ 1)
    {N : ℕ} {δ : ℝ} (hsum : ‖h‖ - δ ≤ ∑ k ∈ Finset.range N, ‖h k‖) :
    ‖∑' k : ℕ, if k < N then (0 : 𝕜) else h k * w k‖ ≤ δ := by
  have hs_inf := summable_ite_not_lt (_root_.lp.hasSum_norm_one h).summable N
  have htot := (_root_.lp.hasSum_norm_one h).tsum_eq
  rw [tsum_split_range (_root_.lp.hasSum_norm_one h).summable N] at htot
  have htail_h : (∑' k : ℕ, if k < N then (0 : ℝ) else ‖h k‖) ≤ δ := by linarith only [hsum, htot]
  have hs_lhs := summable_ite_not_lt (summable_l1_mul_lpInfty h w) N
  calc ‖∑' k : ℕ, if k < N then (0 : 𝕜) else h k * w k‖
      ≤ ∑' k : ℕ, ‖if k < N then (0 : 𝕜) else h k * w k‖ := norm_tsum_le_tsum_norm hs_lhs.norm
    _ ≤ ∑' k : ℕ, if k < N then (0 : ℝ) else ‖h k‖ := by
        refine hs_lhs.norm.tsum_le_tsum (fun k ↦ ?_) hs_inf
        split_ifs
        · simp
        · rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left
            ((_root_.lp.norm_apply_le_norm (by simp) w k).trans hw) (norm_nonneg (h k))).trans_eq
            (mul_one _)
    _ ≤ δ := htail_h

private lemma bddAbove_barontiFranchettiCoord
    (h : lp (fun _ : ℕ ↦ 𝕜) 1) (y : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    BddAbove (Set.range fun j : ℕ ↦ ‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖)) := by
  refine ⟨1 + ‖y‖ + ‖y‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  have hyj : ‖y j‖ ≤ ‖y‖ := _root_.lp.norm_apply_le_norm (by simp) y j
  have h1 : ‖(1 : 𝕜) - h j * y j‖ ≤ 1 + ‖h j‖ * ‖y j‖ :=
    (norm_sub_le _ _).trans (by simp [norm_mul])
  have hring : ‖y j‖ * (1 - ‖h j‖) = ‖y j‖ - ‖h j‖ * ‖y j‖ := by ring
  calc ‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖)
      ≤ (1 + ‖h j‖ * ‖y j‖) + (‖y j‖ - ‖h j‖ * ‖y j‖) := by linarith only [h1, hring]
    _ = 1 + ‖y j‖ := by ring
    _ ≤ 1 + ‖y‖ + ‖y‖ := by linarith only [hyj, norm_nonneg y]

/-- **Exact coordinate supremum norm formula for hyperplane projections on `ℓ_∞(ℕ, 𝕜)`**:
if `f = l1ToStrongDualInfty 𝕜 h + g` (`g ∈ c₀(ℕ, 𝕜)^⊥`) has `‖f‖ = 1` and `f y = 1`, then
`‖PaperLib.Submodule.hyperplaneProj f y‖` equals
`⨆ j : ℕ, (‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖))`. -/
theorem norm_hyperplaneProj_eq_iSup
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hf1 : ‖l1ToStrongDualInfty 𝕜 h + g‖ = 1)
    {y : lp (fun _ : ℕ ↦ 𝕜) ∞} (_hy : (l1ToStrongDualInfty 𝕜 h + g) y = 1) :
    ‖PaperLib.Submodule.hyperplaneProj (l1ToStrongDualInfty 𝕜 h + g) y‖ =
      ⨆ j : ℕ, (‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖)) := by
  have hsum_norm : ‖h‖ + ‖g‖ = 1 := by
    rwa [norm_l1ToStrongDualInfty_add_c0Annihilator hg] at hf1
  have hhj_le (j : ℕ) : ‖h j‖ ≤ 1 := by
    have h1 : ‖h j‖ ≤ ‖h‖ := _root_.lp.norm_apply_le_norm (by norm_num) h j
    linarith [norm_nonneg g]
  let a : ℕ → ℝ := fun j ↦ ‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖)
  have ha_nonneg (j : ℕ) : 0 ≤ a j :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hhj_le j)))
  have ha_bdd : BddAbove (Set.range a) := bddAbove_barontiFranchettiCoord h y
  let P := PaperLib.Submodule.hyperplaneProj (l1ToStrongDualInfty 𝕜 h + g) y
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.iSup_nonneg ha_nonneg) fun x ↦ ?_
    refine _root_.lp.norm_le_of_forall_le
      (mul_nonneg (Real.iSup_nonneg ha_nonneg) (norm_nonneg x)) fun j ↦ ?_
    have hsplit : P x j =
        ((1 : 𝕜) - h j * y j) * x j -
          y j * ((∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k) + g x) := by
      have htsum : (∑' k : ℕ, h k * x k) =
          h j * x j + ∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k := by
        have hdecomp : (fun k : ℕ ↦ h k * x k) =
            fun k ↦ (if k = j then h j * x j else 0) + (if k = j then 0 else h k * x k) := by
          ext k; split_ifs with hkj <;> simp [hkj]
        have hs1 : Summable (fun k : ℕ ↦ if k = j then h j * x j else (0 : 𝕜)) :=
          summable_of_ne_finset_zero (s := {j}) fun k hk ↦
            ite_eq_right (Finset.notMem_singleton.mp hk)
        conv_lhs => rw [hdecomp]
        rw [hs1.tsum_add (summable_ite_ne (summable_l1_mul_lpInfty h x) j),
          tsum_eq_single j (fun k hkj ↦ ite_eq_right hkj), ite_eq_left rfl]
      have hPx : P x j = x j - ((∑' k : ℕ, h k * x k) + g x) * y j := by
        rw [PaperLib.Submodule.hyperplaneProj_apply, _root_.lp.coeFn_sub, Pi.sub_apply,
          _root_.lp.coeFn_smul, Pi.smul_apply, add_apply, l1ToStrongDualInfty_apply, smul_eq_mul]
      rw [hPx, htsum]
      ring
    have htail_sum :
        ‖∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k‖ ≤ (‖h‖ - ‖h j‖) * ‖x‖ := by
      have hs_lhs := summable_ite_ne (summable_l1_mul_lpInfty h x) j
      have hs_notj := summable_ite_ne (_root_.lp.hasSum_norm_one h).summable j
      have h_eq : (∑' k : ℕ, if k = j then (0 : ℝ) else ‖h k‖) = ‖h‖ - ‖h j‖ := by
        have hdecomp : (fun k : ℕ ↦ ‖h k‖) =
            fun k ↦ (if k = j then ‖h j‖ else 0) + (if k = j then 0 else ‖h k‖) := by
          ext k; split_ifs with hkj <;> simp [hkj]
        have hs1 : Summable (fun k : ℕ ↦ if k = j then ‖h j‖ else (0 : ℝ)) :=
          summable_of_ne_finset_zero (s := {j}) fun k hk ↦
            ite_eq_right (Finset.notMem_singleton.mp hk)
        have htot := (_root_.lp.hasSum_norm_one h).tsum_eq
        conv_lhs at htot => rw [hdecomp]
        rw [hs1.tsum_add hs_notj, tsum_eq_single j (fun k hkj ↦ ite_eq_right hkj)] at htot
        simp only [↓reduceIte] at htot
        linarith
      calc ‖∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k‖
          ≤ ∑' k : ℕ, ‖if k = j then (0 : 𝕜) else h k * x k‖ :=
            norm_tsum_le_tsum_norm hs_lhs.norm
        _ ≤ ∑' k : ℕ, (if k = j then (0 : ℝ) else ‖h k‖) * ‖x‖ := by
            refine hs_lhs.norm.tsum_le_tsum (fun k ↦ ?_) (hs_notj.mul_right ‖x‖)
            split_ifs
            · simp
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (_root_.lp.norm_apply_le_norm (by simp) x k) (norm_nonneg _)
        _ = (∑' k : ℕ, if k = j then (0 : ℝ) else ‖h k‖) * ‖x‖ := tsum_mul_right
        _ = (‖h‖ - ‖h j‖) * ‖x‖ := by rw [h_eq]
    have hcoord : ‖P x j‖ ≤ a j * ‖x‖ := by
      rw [hsplit]
      have h1 : ‖((1 : 𝕜) - h j * y j) * x j‖ ≤ ‖(1 : 𝕜) - h j * y j‖ * ‖x‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (_root_.lp.norm_apply_le_norm (by simp) x j) (norm_nonneg _)
      have h2 : ‖y j * ((∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k) + g x)‖ ≤
          ‖y j‖ * ((‖h‖ - ‖h j‖ + ‖g‖) * ‖x‖) := by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖(∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k) + g x‖
            ≤ ‖∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k‖ + ‖g x‖ := norm_add_le _ _
          _ ≤ (‖h‖ - ‖h j‖) * ‖x‖ + ‖g‖ * ‖x‖ := add_le_add htail_sum (g.le_opNorm x)
          _ = (‖h‖ - ‖h j‖ + ‖g‖) * ‖x‖ := by ring
      have h3 : ‖h‖ - ‖h j‖ + ‖g‖ = 1 - ‖h j‖ := by linarith
      calc ‖((1 : 𝕜) - h j * y j) * x j -
              y j * ((∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k) + g x)‖
          ≤ ‖((1 : 𝕜) - h j * y j) * x j‖ +
              ‖y j * ((∑' k : ℕ, if k = j then (0 : 𝕜) else h k * x k) + g x)‖ :=
            norm_sub_le _ _
        _ ≤ ‖(1 : 𝕜) - h j * y j‖ * ‖x‖ + ‖y j‖ * ((‖h‖ - ‖h j‖ + ‖g‖) * ‖x‖) :=
            add_le_add h1 h2
        _ = (‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖)) * ‖x‖ := by rw [h3]; ring
    exact hcoord.trans (mul_le_mul_of_nonneg_right (le_ciSup ha_bdd j) (norm_nonneg x))
  · refine ciSup_le fun j ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (3 * (‖y j‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨r, v, hv_norm, hr_ge, hr_nn, hgv⟩ := exists_norm_le_one_and_apply_eq_real_aux g hδ_pos
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
      (_root_.lp.hasSum_norm_one h).tendsto_sum_nat.eventually
        (Ioi_mem_nhds (sub_lt_self ‖h‖ hδ_pos))
    set N : ℕ := max N₀ (j + 1)
    have hj_lt : j < N := Nat.lt_of_succ_le (le_max_right _ _)
    have hsum_gt : ‖h‖ - δ < ∑ k ∈ Finset.range N, ‖h k‖ := hN₀ N (le_max_left _ _)
    let α : 𝕜 := star (unimodularSign ((1 : 𝕜) - h j * y j))
    let β : 𝕜 := -star (unimodularSign (y j))
    have hα_norm : ‖α‖ = 1 := by simp [α]
    have hβ_norm : ‖β‖ = 1 := by simp [β]
    have hα_prod : ((1 : 𝕜) - h j * y j) * α = (‖(1 : 𝕜) - h j * y j‖ : 𝕜) :=
      mul_star_unimodularSign _
    have hβ_prod : -y j * β = (‖y j‖ : 𝕜) := by
      calc -y j * β = y j * star (unimodularSign (y j)) := by simp [β]
        _ = (‖y j‖ : 𝕜) := mul_star_unimodularSign _
    let xFun : ℕ → 𝕜 := fun k ↦
      if k = j then α else if k < N then β * star (unimodularSign (h k)) else β * v k
    have hx_le (k : ℕ) : ‖xFun k‖ ≤ 1 := by
      dsimp only [xFun]
      split_ifs
      · exact hα_norm.le
      · rw [norm_mul, hβ_norm, one_mul, norm_star, norm_unimodularSign]
      · rw [norm_mul, hβ_norm, one_mul]
        exact (_root_.lp.norm_apply_le_norm (by simp) v k).trans hv_norm
    let x : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
      ⟨xFun, memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; exact hx_le k⟩⟩
    have hx_apply (k : ℕ) : x k = xFun k := rfl
    have hx_norm : ‖x‖ ≤ 1 := _root_.lp.norm_le_of_forall_le zero_le_one hx_le
    have hgx : g x = β * (r : 𝕜) := by
      have hev : g x = g (β • v) := apply_eq_of_mem_c0Annihilator_of_eventually_eq hg (N := N)
        fun k hk ↦ by
          rw [hx_apply k, _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          dsimp only [xFun]
          rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hk)]
      rw [hev, map_smul, smul_eq_mul, hgv]
    let tailSer : 𝕜 := ∑' k : ℕ, if k < N then (0 : 𝕜) else h k * (β * v k)
    have hβv_norm : ‖β • v‖ ≤ 1 := by
      rw [norm_smul, hβ_norm, one_mul]
      exact hv_norm
    have htail_norm : ‖tailSer‖ ≤ δ := by
      simpa only [tailSer, _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using
        norm_tsum_tail_mul_le hβv_norm hsum_gt.le
    have hl1_x : (∑' k : ℕ, h k * x k) =
        h j * α + β * ((∑ k ∈ (Finset.range N).erase j, ‖h k‖ : ℝ) : 𝕜) + tailSer := by
      rw [tsum_split_range (summable_l1_mul_lpInfty h x) N,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj_lt)]
      have htail_eq : (∑' k : ℕ, if k < N then (0 : 𝕜) else h k * x k) = tailSer := by
        refine tsum_congr fun k ↦ ?_
        by_cases hk : k < N
        · rw [ite_eq_left hk, ite_eq_left hk]
        · rw [ite_eq_right hk, ite_eq_right hk, hx_apply k]
          dsimp only [xFun]
          rw [ite_eq_right (show k ≠ j by omega), ite_eq_right hk]
      have herase : (∑ k ∈ (Finset.range N).erase j, h k * x k) =
          β * ((∑ k ∈ (Finset.range N).erase j, ‖h k‖ : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hkj, hkN⟩ := Finset.mem_erase.mp hk
        rw [hx_apply k]
        dsimp only [xFun]
        rw [ite_eq_right hkj, ite_eq_left (Finset.mem_range.mp hkN)]
        calc h k * (β * star (unimodularSign (h k)))
            = β * (star (unimodularSign (h k)) * h k) := by ring
          _ = β * (‖h k‖ : 𝕜) := by rw [star_unimodularSign_mul]
      have hxj_eq : x j = α := by simp [hx_apply, xFun]
      rw [hxj_eq, herase, htail_eq]
    set M₀ : ℝ :=
      ‖(1 : 𝕜) - h j * y j‖ +
        ‖y j‖ * ((∑ k ∈ (Finset.range N).erase j, ‖h k‖) + r)
    have hM₀_nn : 0 ≤ M₀ :=
      add_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _)
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hr_nn))
    have hPxj_eq : P x j = (M₀ : 𝕜) - y j * tailSer := by
      rw [PaperLib.Submodule.hyperplaneProj_apply, _root_.lp.coeFn_sub, Pi.sub_apply,
        _root_.lp.coeFn_smul, Pi.smul_apply, add_apply, l1ToStrongDualInfty_apply,
        smul_eq_mul, hx_apply j, hl1_x, hgx]
      have hxj : xFun j = α := by simp [xFun]
      rw [hxj]
      calc α - ((h j * α + β * ((∑ k ∈ (Finset.range N).erase j, ‖h k‖ : ℝ) : 𝕜) +
              tailSer + β * (r : 𝕜)) * y j)
          = ((1 : 𝕜) - h j * y j) * α +
              (-y j * β) * (((∑ k ∈ (Finset.range N).erase j, ‖h k‖ : ℝ) : 𝕜) + (r : 𝕜)) -
              y j * tailSer := by ring
        _ = (M₀ : 𝕜) - y j * tailSer := by
            rw [hα_prod, hβ_prod]
            dsimp only [M₀]
            push_cast
            ring
    have htri2 := norm_sub_norm_le ((M₀ : 𝕜)) (y j * tailSer)
    rw [← hPxj_eq, RCLike.norm_ofReal, abs_of_nonneg hM₀_nn] at htri2
    have hM₀_ge : a j - 2 * ‖y j‖ * δ ≤ M₀ := by
      have herase_sum : (∑ k ∈ (Finset.range N).erase j, ‖h k‖) =
          (∑ k ∈ Finset.range N, ‖h k‖) - ‖h j‖ :=
        Finset.sum_erase_eq_sub (Finset.mem_range.mpr hj_lt)
      have hinner : 1 - ‖h j‖ - 2 * δ ≤ (∑ k ∈ (Finset.range N).erase j, ‖h k‖) + r := by
        linarith
      dsimp only [M₀, a]
      nlinarith [norm_nonneg (y j)]
    have hPx_le_P : ‖P x j‖ ≤ ‖P‖ :=
      (_root_.lp.norm_apply_le_norm (by simp) (P x) j).trans
        ((P.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg P) hx_norm))
    have hyt : ‖y j * tailSer‖ ≤ ‖y j‖ * δ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left htail_norm (norm_nonneg _)
    have h3δ : 3 * ‖y j‖ * δ ≤ ε := by
      dsimp only [δ]
      have hpos : 0 < 3 * (‖y j‖ + 1) := by positivity
      calc 3 * ‖y j‖ * (ε / (3 * (‖y j‖ + 1)))
          ≤ 3 * (‖y j‖ + 1) * (ε / (3 * (‖y j‖ + 1))) := by gcongr; linarith
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    linarith

end HyperplaneNormFormula

/-! ### Baronti–Franchetti (1990) and Blatter–Cheney (1974) theorems -/

section BarontiFranchetti

variable {𝕜 : Type u} [RCLike 𝕜]

/-- When `h ∈ ℓ_1(ℕ, 𝕜)` satisfies `‖h k‖ < 1 / 2` for every `k : ℕ`, the Baronti–Franchetti
series `∑' k, ‖h k‖ / (1 - 2 * ‖h k‖)` is summable. -/
theorem summable_barontiFranchettiTerm
    (h : lp (fun _ : ℕ ↦ 𝕜) 1) (hh : ∀ k : ℕ, ‖h k‖ < 1 / 2) :
    Summable (fun k : ℕ ↦ ‖h k‖ / (1 - 2 * ‖h k‖)) := by
  have ht : Tendsto (fun k : ℕ ↦ ‖h k‖) atTop (𝓝 0) :=
    (_root_.lp.hasSum_norm_one h).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    (((_root_.lp.hasSum_norm_one h).summable.comp_injective (add_left_injective N)).mul_left 2)
  · have hpos : 0 < 1 - 2 * ‖h (m + N)‖ := by linarith [hh (m + N)]
    exact div_nonneg (norm_nonneg _) hpos.le
  · have hlt : ‖h (m + N)‖ < 1 / 4 := hN (m + N) (Nat.le_add_left N m)
    have hden : (1 / 2 : ℝ) ≤ 1 - 2 * ‖h (m + N)‖ := by linarith
    calc ‖h (m + N)‖ / (1 - 2 * ‖h (m + N)‖)
        ≤ ‖h (m + N)‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
      _ = 2 * ‖h (m + N)‖ := by ring

/-- Under `‖l1ToStrongDualInfty 𝕜 h + g‖ = 1` (`g ∈ c₀(ℕ, 𝕜)^⊥`) and `∀ k, ‖h k‖ < 1 / 2`, the
Baronti–Franchetti denominator `‖g‖ + ∑' k, ‖h k‖ / (1 - 2 * ‖h k‖)` is at least `1`. -/
theorem one_le_norm_add_tsum_barontiFranchettiTerm
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hf1 : ‖l1ToStrongDualInfty 𝕜 h + g‖ = 1)
    (hh : ∀ k : ℕ, ‖h k‖ < 1 / 2) :
    1 ≤ ‖g‖ + ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖) := by
  have hsum_norm : ‖h‖ + ‖g‖ = 1 := by
    rwa [norm_l1ToStrongDualInfty_add_c0Annihilator hg] at hf1
  have hle_tsum : ‖h‖ ≤ ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖) := by
    rw [← (_root_.lp.hasSum_norm_one h).tsum_eq]
    refine (_root_.lp.hasSum_norm_one h).summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_barontiFranchettiTerm h hh)
    have hpos : 0 < 1 - 2 * ‖h k‖ := by linarith [hh k]
    have hle1 : 1 - 2 * ‖h k‖ ≤ 1 := by linarith [norm_nonneg (h k)]
    exact (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (norm_nonneg _) hle1)
  linarith

private lemma barontiFranchetti_lower_bound_params
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hf1 : ‖l1ToStrongDualInfty 𝕜 h + g‖ = 1)
    (hh : ∀ k : ℕ, ‖h k‖ < 1 / 2)
    {y : lp (fun _ : ℕ ↦ 𝕜) ∞} (hy : (l1ToStrongDualInfty 𝕜 h + g) y = 1) :
    let D := ‖g‖ + ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖)
    let P := PaperLib.Submodule.hyperplaneProj (l1ToStrongDualInfty 𝕜 h + g) y
    1 + D⁻¹ ≤ ‖P‖ ∧
      (‖P‖ = 1 + D⁻¹ → g ≠ 0 →
        limsup (fun k : ℕ ↦ ‖y k‖) atTop = D⁻¹ ∧ ‖g y‖ = ‖g‖ * D⁻¹) := by
  intro D P
  have hD_ge : 1 ≤ D := one_le_norm_add_tsum_barontiFranchettiTerm hg hf1 hh
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  have hP_iSup : ‖P‖ = ⨆ j : ℕ, (‖(1 : 𝕜) - h j * y j‖ + ‖y j‖ * (1 - ‖h j‖)) :=
    norm_hyperplaneProj_eq_iSup hg hf1 hy
  have hcoord_le (k : ℕ) : 1 + (1 - 2 * ‖h k‖) * ‖y k‖ ≤ ‖P‖ := by
    have htri : 1 - ‖h k‖ * ‖y k‖ ≤ ‖(1 : 𝕜) - h k * y k‖ := by
      simpa [norm_mul] using norm_sub_norm_le (1 : 𝕜) (h k * y k)
    have hle_sup := le_ciSup (bddAbove_barontiFranchettiCoord h y) k
    rw [← hP_iSup] at hle_sup
    linarith
  have hyk_le (k : ℕ) : ‖y k‖ ≤ (‖P‖ - 1) / (1 - 2 * ‖h k‖) := by
    rw [le_div_iff₀ (by linarith [hh k] : 0 < 1 - 2 * ‖h k‖), mul_comm]
    linarith [hcoord_le k]
  have hlim_le : limsup (fun k : ℕ ↦ ‖y k‖) atTop ≤ ‖P‖ - 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht : Tendsto (fun k : ℕ ↦ ‖h k‖) atTop (𝓝 0) :=
      (_root_.lp.hasSum_norm_one h).summable.tendsto_atTop_zero
    have ht_quot : Tendsto (fun k : ℕ ↦ (‖P‖ - 1) / (1 - 2 * ‖h k‖)) atTop (𝓝 (‖P‖ - 1)) := by
      have hden : Tendsto (fun k : ℕ ↦ 1 - 2 * ‖h k‖) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (ht.const_mul 2)
      have hdiv : Tendsto (fun k : ℕ ↦ (‖P‖ - 1) / (1 - 2 * ‖h k‖)) atTop (𝓝 ((‖P‖ - 1) / 1)) :=
        tendsto_const_nhds.div hden one_ne_zero
      simpa only [div_one] using hdiv
    refine limsup_le_of_le (isCoboundedUnder_norm_atTop y) ?_
    filter_upwards [ht_quot.eventually (Iio_mem_nhds (lt_add_of_pos_right (‖P‖ - 1) hε))] with k hk
    exact (hyk_le k).trans hk.le
  have hs_hy : Summable (fun k : ℕ ↦ ‖h k‖ * ‖y k‖) := by
    refine Summable.of_norm_bounded
      ((_root_.lp.hasSum_norm_one h).summable.mul_right ‖y‖) fun k ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (_root_.lp.norm_apply_le_norm (by simp) y k) (norm_nonneg _)
  have htsum_hy_le :
      (∑' k : ℕ, ‖h k‖ * ‖y k‖) ≤ (‖P‖ - 1) * ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖) := by
    rw [← tsum_mul_left]
    refine hs_hy.tsum_le_tsum (fun k ↦ ?_) ((summable_barontiFranchettiTerm h hh).mul_left _)
    calc ‖h k‖ * ‖y k‖ ≤ ‖h k‖ * ((‖P‖ - 1) / (1 - 2 * ‖h k‖)) :=
          mul_le_mul_of_nonneg_left (hyk_le k) (norm_nonneg _)
      _ = (‖P‖ - 1) * (‖h k‖ / (1 - 2 * ‖h k‖)) := by ring
  have hone_le_fy : 1 ≤ (∑' k : ℕ, ‖h k‖ * ‖y k‖) + ‖g y‖ := by
    have hnorm1 : ‖(∑' k : ℕ, h k * y k) + g y‖ = 1 := by
      have h1 : (l1ToStrongDualInfty 𝕜 h + g) y = 1 := hy
      rw [add_apply, l1ToStrongDualInfty_apply] at h1
      rw [h1, norm_one]
    have htri := norm_add_le (∑' k : ℕ, h k * y k) (g y)
    have htsum_norm : ‖∑' k : ℕ, h k * y k‖ ≤ ∑' k : ℕ, ‖h k‖ * ‖y k‖ := by
      simpa only [norm_mul] using norm_tsum_le_tsum_norm (summable_l1_mul_lpInfty h y).norm
    linarith
  have hgy_le : ‖g y‖ ≤ ‖g‖ * limsup (fun k : ℕ ↦ ‖y k‖) atTop :=
    norm_apply_le_mul_limsup_of_mem_c0Annihilator hg y
  have hprod_ge : 1 ≤ (‖P‖ - 1) * D := by
    have h1 := mul_le_mul_of_nonneg_left hlim_le (norm_nonneg g)
    have h2 : (‖P‖ - 1) * D =
        ‖g‖ * (‖P‖ - 1) + (‖P‖ - 1) * ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖) := by
      dsimp only [D]; ring
    linarith
  have hP_sub_pos : 0 < ‖P‖ - 1 := by
    by_contra hle0
    push Not at hle0
    have hnonpos : (‖P‖ - 1) * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 hD_pos.le
    linarith
  have hDinv_le : D⁻¹ ≤ ‖P‖ - 1 := by
    rw [inv_le_comm₀ hD_pos hP_sub_pos, inv_eq_one_div, div_le_iff₀ hP_sub_pos]
    linarith
  refine ⟨by linarith, fun hP_eq hg0 ↦ ?_⟩
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hP_sub : ‖P‖ - 1 = D⁻¹ := by linarith
  have hlim_le' : limsup (fun k : ℕ ↦ ‖y k‖) atTop ≤ D⁻¹ := by rwa [hP_sub] at hlim_le
  have htsum_hy_le' :
      (∑' k : ℕ, ‖h k‖ * ‖y k‖) ≤ D⁻¹ * ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖) := by
    rwa [hP_sub] at htsum_hy_le
  have hD_id : ‖g‖ * D⁻¹ + D⁻¹ * ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖) = 1 := by
    have hmul : D * D⁻¹ = 1 := mul_inv_cancel₀ hD_pos.ne'
    dsimp only [D] at hmul; linarith
  have hgy_le' : ‖g y‖ ≤ ‖g‖ * D⁻¹ :=
    hgy_le.trans (mul_le_mul_of_nonneg_left hlim_le' (norm_nonneg g))
  have hgy_ge : ‖g‖ * D⁻¹ ≤ ‖g y‖ := by linarith
  have hlim_ge : D⁻¹ ≤ limsup (fun k : ℕ ↦ ‖y k‖) atTop :=
    (mul_le_mul_iff_of_pos_left hg_pos).mp (hgy_ge.trans hgy_le)
  exact ⟨le_antisymm hlim_le' hlim_ge, le_antisymm hgy_le' hgy_ge⟩

private lemma ker_map_diagSignIsometry
    (f₁ f₂ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    (a : ℕ → 𝕜) (ha : ∀ j : ℕ, ‖a j‖ = 1)
    (hcomp : f₁.comp (diagSignIsometry a ha).toLinearIsometry.toContinuousLinearMap = f₂) :
    (LinearMap.ker f₂.toLinearMap).map
        (diagSignIsometry a ha).toLinearEquiv.toLinearMap =
      LinearMap.ker f₁.toLinearMap := by
  let U := diagSignIsometry a ha
  ext x
  simp only [_root_.Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨z, hz, rfl⟩
    change f₂ z = 0 at hz
    rw [← hcomp, ContinuousLinearMap.comp_apply] at hz
    exact hz
  · intro hx
    refine ⟨U.symm x, ?_, U.apply_symm_apply x⟩
    change f₂ (U.symm x) = 0
    rw [← hcomp, ContinuousLinearMap.comp_apply]
    change f₁ (U (U.symm x)) = 0
    rw [U.apply_symm_apply]
    exact hx

private lemma sInf_norm_projectionsOnto_ker_eq_of_nonneg
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hf1 : ‖l1ToStrongDualInfty 𝕜 h + g‖ = 1)
    (hh : ∀ k : ℕ, ‖h k‖ < 1 / 2) (hh_eq : ∀ k : ℕ, h k = (‖h k‖ : 𝕜)) :
    sInf ((‖·‖) '' PaperLib.Submodule.projectionsOnto
        (LinearMap.ker (l1ToStrongDualInfty 𝕜 h + g).toLinearMap)) =
      1 + (‖g‖ + ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖))⁻¹ := by
  set f := l1ToStrongDualInfty 𝕜 h + g
  set D := ‖g‖ + ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖)
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, _root_.norm_zero] at hf1; norm_num at hf1
  have hD_ge : 1 ≤ D := one_le_norm_add_tsum_barontiFranchettiTerm hg hf1 hh
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  have hne_proj : (PaperLib.Submodule.projectionsOnto (LinearMap.ker f.toLinearMap)).Nonempty := by
    have hex : ∃ x₀ : lp (fun _ : ℕ ↦ 𝕜) ∞, f x₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hf_ne (ContinuousLinearMap.ext h0)
    obtain ⟨x₀, hx₀⟩ := hex
    exact ⟨PaperLib.Submodule.hyperplaneProj f ((f x₀)⁻¹ • x₀),
      (PaperLib.Submodule.hyperplaneProj_mem_projectionsOnto_iff hf_ne _).mpr
        (by simp [inv_mul_cancel₀ hx₀])⟩
  have hbdd : BddBelow ((‖·‖) ''
      PaperLib.Submodule.projectionsOnto (LinearMap.ker f.toLinearMap)) :=
    ⟨0, by rintro _ ⟨P, -, rfl⟩; exact norm_nonneg P⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min (D / 6) (ε * D / (5 + 3 * ε))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have h3δ_lt : 3 * δ < D := by
      have h1 : δ ≤ D / 6 := min_le_left _ _
      linarith only [h1, hD_pos]
    have hD3δ_pos : 0 < D - 3 * δ := by linarith only [h3δ_lt]
    obtain ⟨r, v, hv_norm, hr_ge, hr_nn, hgv⟩ := exists_norm_le_one_and_apply_eq_real_aux g hδ_pos
    have hsum_bf := summable_barontiFranchettiTerm h hh
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
      hsum_bf.hasSum.tendsto_sum_nat.eventually
        (Ioi_mem_nhds (sub_lt_self (∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖)) hδ_pos))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <|
      (_root_.lp.hasSum_norm_one h).tendsto_sum_nat.eventually
        (Ioi_mem_nhds (sub_lt_self ‖h‖ hδ_pos))
    set N : ℕ := max N₁ N₂
    have hbf_fin : (∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖)) - δ <
        ∑ k ∈ Finset.range N, ‖h k‖ / (1 - 2 * ‖h k‖) := hN₁ N (le_max_left _ _)
    have hnorm_fin : ‖h‖ - δ < ∑ k ∈ Finset.range N, ‖h k‖ := hN₂ N (le_max_right _ _)
    let bFun : ℕ → ℝ := fun k ↦ (1 - 2 * ‖h k‖)⁻¹
    have hb_pos (k : ℕ) : 0 < bFun k := inv_pos.mpr (by linarith only [hh k])
    let M_fin : ℝ := Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one bFun
    let B : ℝ := max 1 M_fin
    let yFun : ℕ → 𝕜 := fun k ↦ if k < N then ((bFun k : ℝ) : 𝕜) else v k
    have hy_le (k : ℕ) : ‖yFun k‖ ≤ B := by
      dsimp only [yFun]
      split_ifs with hk
      · rw [RCLike.norm_ofReal, abs_of_pos (hb_pos k)]
        exact (Finset.le_sup' (f := bFun)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)
      · exact ((_root_.lp.norm_apply_le_norm (by simp) v k).trans hv_norm).trans (le_max_left _ _)
    let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨yFun, memℓp_infty ⟨B, by rintro _ ⟨k, rfl⟩; exact hy_le k⟩⟩
    have hy_apply (k : ℕ) : y k = yFun k := rfl
    have hgy : g y = (r : 𝕜) := by
      have hev : g y = g v := apply_eq_of_mem_c0Annihilator_of_eventually_eq hg (N := N)
        fun k hk ↦ by rw [hy_apply k]; dsimp only [yFun]; exact ite_eq_right (not_lt.mpr hk)
      rw [hev, hgv]
    set r₀ : ℝ := (∑ k ∈ Finset.range N, ‖h k‖ / (1 - 2 * ‖h k‖)) + r
    have hr₀_ge : D - 2 * δ ≤ r₀ := by dsimp only [r₀, D]; linarith only [hbf_fin, hr_ge]
    have hr₀_pos : 0 < r₀ := by linarith only [h3δ_lt, hr₀_ge, hδ_pos]
    let η : 𝕜 := ∑' k : ℕ, if k < N then (0 : 𝕜) else h k * v k
    have hη_norm : ‖η‖ ≤ δ := norm_tsum_tail_mul_le hv_norm hnorm_fin.le
    set w : 𝕜 := f y
    have hw_eq : w = (r₀ : 𝕜) + η := by
      have hl1 : (∑' k : ℕ, h k * y k) =
          ((∑ k ∈ Finset.range N, ‖h k‖ / (1 - 2 * ‖h k‖) : ℝ) : 𝕜) + η := by
        rw [tsum_split_range (summable_l1_mul_lpInfty h y) N]
        have hfin : (∑ k ∈ Finset.range N, h k * y k) =
            ((∑ k ∈ Finset.range N, ‖h k‖ / (1 - 2 * ‖h k‖) : ℝ) : 𝕜) := by
          rw [RCLike.ofReal_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hy_apply k]
          dsimp only [yFun, bFun]
          rw [ite_eq_left (Finset.mem_range.mp hk)]
          conv_lhs => arg 1; rw [hh_eq k]
          rw [← RCLike.ofReal_mul, ← div_eq_mul_inv]
        have htail : (∑' k : ℕ, if k < N then (0 : 𝕜) else h k * y k) = η := by
          refine tsum_congr fun k ↦ ?_
          by_cases hk : k < N
          · rw [ite_eq_left hk, ite_eq_left hk]
          · rw [ite_eq_right hk, ite_eq_right hk, hy_apply k]
            dsimp only [yFun]
            rw [ite_eq_right hk]
        rw [hfin, htail]
      have hfy_def : w = (∑' k : ℕ, h k * y k) + g y := by
        dsimp only [w, f]; rw [add_apply, l1ToStrongDualInfty_apply]
      rw [hfy_def, hl1, hgy]
      dsimp only [r₀]; push_cast; ring
    have hw_norm_ge : r₀ - δ ≤ ‖w‖ := by
      have htri : ‖(r₀ : 𝕜)‖ - ‖-η‖ ≤ ‖(r₀ : 𝕜) - -η‖ := norm_sub_norm_le _ _
      have hneg : ‖-η‖ = ‖η‖ := _root_.norm_neg η
      rw [sub_neg_eq_add, ← hw_eq, hneg, RCLike.norm_ofReal, abs_of_pos hr₀_pos] at htri
      linarith only [htri, hη_norm]
    have hw_norm_pos : 0 < ‖w‖ := by linarith only [hr₀_ge, h3δ_lt, hδ_pos, hw_norm_ge]
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_norm_pos
    let y' : lp (fun _ : ℕ ↦ 𝕜) ∞ := w⁻¹ • y
    have hfy' : f y' = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw_ne]
    let P := PaperLib.Submodule.hyperplaneProj f y'
    have hP_mem : P ∈ PaperLib.Submodule.projectionsOnto (LinearMap.ker f.toLinearMap) :=
      (PaperLib.Submodule.hyperplaneProj_mem_projectionsOnto_iff hf_ne y').mpr hfy'
    have hP_iSup : ‖P‖ = ⨆ j : ℕ, (‖(1 : 𝕜) - h j * y' j‖ + ‖y' j‖ * (1 - ‖h j‖)) :=
      norm_hyperplaneProj_eq_iSup hg hf1 hfy'
    have hwinv_diff : ‖w‖⁻¹ - D⁻¹ ≤ 3 * δ / ((D - 3 * δ) * D) := by
      have hw_inv_le_D : ‖w‖⁻¹ ≤ (D - 3 * δ)⁻¹ :=
        inv_anti₀ hD3δ_pos (by linarith only [hr₀_ge, hδ_pos, hw_norm_ge])
      have hsub : (D - 3 * δ)⁻¹ - D⁻¹ = 3 * δ / ((D - 3 * δ) * D) := by
        have h1 : D - 3 * δ ≠ 0 := hD3δ_pos.ne'
        have h2 : D ≠ 0 := hD_pos.ne'
        field_simp; ring
      linarith only [hw_inv_le_D, hsub]
    have h5δ_le_ε : 5 * δ / (D - 3 * δ) ≤ ε := by
      rw [div_le_iff₀ hD3δ_pos]
      have h1 : δ ≤ ε * D / (5 + 3 * ε) := min_le_right _ _
      have h2 : δ * (5 + 3 * ε) ≤ ε * D := (le_div_iff₀ (by positivity)).mp h1
      nlinarith only [h2, hδ_pos, hε]
    have hdiv_D : 3 * δ / ((D - 3 * δ) * D) ≤ 3 * δ / (D - 3 * δ) :=
      div_le_div_of_nonneg_left (by positivity) hD3δ_pos (le_mul_of_one_le_right hD3δ_pos.le hD_ge)
    have hP_le : ‖P‖ ≤ 1 + D⁻¹ + ε := by
      rw [hP_iSup]
      refine ciSup_le fun k ↦ ?_
      have hw_inv_le_r0 : ‖w‖⁻¹ ≤ (r₀ - δ)⁻¹ :=
        inv_anti₀ (by linarith only [hr₀_ge, h3δ_lt, hδ_pos]) hw_norm_ge
      have hw_inv_le_D : ‖w‖⁻¹ ≤ (D - 3 * δ)⁻¹ :=
        inv_anti₀ hD3δ_pos (by linarith only [hr₀_ge, hδ_pos, hw_norm_ge])
      by_cases hk : k < N
      · set ak : ℝ := ‖h k‖ / (1 - 2 * ‖h k‖)
        have hak_le_r0 : ak ≤ r₀ := by
          have hmem : ak ≤ ∑ j ∈ Finset.range N, ‖h j‖ / (1 - 2 * ‖h j‖) :=
            Finset.single_le_sum (f := fun j ↦ ‖h j‖ / (1 - 2 * ‖h j‖))
              (fun j _ ↦ div_nonneg (norm_nonneg _) (by linarith only [hh j]))
              (Finset.mem_range.mpr hk)
          dsimp only [r₀]; linarith only [hmem, hr_nn]
        have hy'k : y' k = w⁻¹ * ((bFun k : ℝ) : 𝕜) := by
          rw [_root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hy_apply k]
          dsimp only [yFun]; rw [ite_eq_left hk]
        have hy'k_norm : ‖y' k‖ = ‖w‖⁻¹ * bFun k := by
          rw [hy'k, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hb_pos k)]
        have h1_eq : (1 : 𝕜) - h k * y' k = w⁻¹ * (((r₀ - ak : ℝ) : 𝕜) + η) := by
          rw [hy'k, hh_eq k]
          dsimp only [ak, bFun]; push_cast
          have hmul_w : w⁻¹ * w = 1 := inv_mul_cancel₀ hw_ne
          calc (1 : 𝕜) - (‖h k‖ : 𝕜) * (w⁻¹ * ((1 - 2 * (‖h k‖ : 𝕜))⁻¹))
              = w⁻¹ * w - w⁻¹ * ((‖h k‖ : 𝕜) / (1 - 2 * (‖h k‖ : 𝕜))) := by
                rw [hmul_w, div_eq_mul_inv]; ring
            _ = w⁻¹ * (((r₀ : 𝕜) - ((‖h k‖ : 𝕜) / (1 - 2 * (‖h k‖ : 𝕜)))) + η) := by
                rw [hw_eq]; ring
        have h1_norm : ‖(1 : 𝕜) - h k * y' k‖ ≤ ‖w‖⁻¹ * (r₀ - ak + δ) := by
          rw [h1_eq, norm_mul, norm_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖((r₀ - ak : ℝ) : 𝕜) + η‖ ≤ ‖((r₀ - ak : ℝ) : 𝕜)‖ + ‖η‖ := norm_add_le _ _
            _ = r₀ - ak + ‖η‖ := by
                rw [RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr hak_le_r0)]
            _ ≤ r₀ - ak + δ := by linarith only [hη_norm]
        have hsum_term : -ak + bFun k * (1 - ‖h k‖) = 1 := by
          dsimp only [ak, bFun]
          have hden : 1 - 2 * ‖h k‖ ≠ 0 := by linarith only [hh k]
          calc -(‖h k‖ / (1 - 2 * ‖h k‖)) + (1 - 2 * ‖h k‖)⁻¹ * (1 - ‖h k‖)
              = (1 - 2 * ‖h k‖) / (1 - 2 * ‖h k‖) := by rw [div_eq_mul_inv]; ring
            _ = 1 := div_self hden
        have hcoord : ‖(1 : 𝕜) - h k * y' k‖ + ‖y' k‖ * (1 - ‖h k‖) ≤
            ‖w‖⁻¹ * (r₀ + 1 + δ) := by
          rw [hy'k_norm]
          calc ‖(1 : 𝕜) - h k * y' k‖ + ‖w‖⁻¹ * bFun k * (1 - ‖h k‖)
              ≤ ‖w‖⁻¹ * (r₀ - ak + δ) + ‖w‖⁻¹ * (bFun k * (1 - ‖h k‖)) := by
                linarith only [h1_norm,
                  show ‖w‖⁻¹ * bFun k * (1 - ‖h k‖) = ‖w‖⁻¹ * (bFun k * (1 - ‖h k‖)) by ring]
            _ = ‖w‖⁻¹ * (r₀ + (-ak + bFun k * (1 - ‖h k‖)) + δ) := by ring
            _ = ‖w‖⁻¹ * (r₀ + 1 + δ) := by rw [hsum_term]
        have hr0_frac : ‖w‖⁻¹ * r₀ ≤ 1 + δ / (D - 3 * δ) := by
          have hstep1 : ‖w‖⁻¹ * r₀ ≤ (r₀ - δ)⁻¹ * r₀ :=
            mul_le_mul_of_nonneg_right hw_inv_le_r0 hr₀_pos.le
          have hstep2 : (r₀ - δ)⁻¹ * r₀ ≤ 1 + δ / (D - 3 * δ) := by
            have hr0_sub_pos : 0 < r₀ - δ := by linarith only [hr₀_ge, h3δ_lt, hδ_pos]
            rw [← div_eq_inv_mul, div_le_iff₀ hr0_sub_pos]
            have h1 : δ * (D - 3 * δ) ≤ δ * (r₀ - δ) :=
              mul_le_mul_of_nonneg_left (by linarith only [hr₀_ge, hδ_pos]) hδ_pos.le
            have h2 : δ / (D - 3 * δ) * (D - 3 * δ) = δ := div_mul_cancel₀ δ hD3δ_pos.ne'
            have h3 : 0 ≤ δ / (D - 3 * δ) := div_nonneg hδ_pos.le hD3δ_pos.le
            nlinarith only [h1, h2, h3, hr₀_ge, hδ_pos]
          exact hstep1.trans hstep2
        have hδ_frac : ‖w‖⁻¹ * δ ≤ δ / (D - 3 * δ) := by
          rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hw_inv_le_D hδ_pos.le
        have hsum_eps : δ / (D - 3 * δ) + 3 * δ / ((D - 3 * δ) * D) + δ / (D - 3 * δ) ≤ ε := by
          have h5 : δ / (D - 3 * δ) + 3 * δ / (D - 3 * δ) + δ / (D - 3 * δ) =
              5 * δ / (D - 3 * δ) := by ring
          linarith only [hdiv_D, h5, h5δ_le_ε]
        have hexp : ‖w‖⁻¹ * (r₀ + 1 + δ) = ‖w‖⁻¹ * r₀ + ‖w‖⁻¹ + ‖w‖⁻¹ * δ := by ring
        linarith only [hcoord, hexp, hr0_frac, hwinv_diff, hδ_frac, hsum_eps]
      · have hy'k : y' k = w⁻¹ * v k := by
          rw [_root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hy_apply k]
          dsimp only [yFun]; rw [ite_eq_right hk]
        have hy'k_le : ‖y' k‖ ≤ ‖w‖⁻¹ := by
          rw [hy'k, norm_mul, norm_inv]
          exact mul_le_of_le_one_right (by positivity)
            ((_root_.lp.norm_apply_le_norm (by simp) v k).trans hv_norm)
        have h1_le : ‖(1 : 𝕜) - h k * y' k‖ ≤ 1 + ‖h k‖ * ‖y' k‖ :=
          (norm_sub_le _ _).trans (by simp [norm_mul])
        have halg : 1 + ‖h k‖ * ‖y' k‖ + ‖y' k‖ * (1 - ‖h k‖) = 1 + ‖y' k‖ := by ring
        have hsum_k : ‖(1 : 𝕜) - h k * y' k‖ + ‖y' k‖ * (1 - ‖h k‖) ≤ 1 + ‖w‖⁻¹ := by
          linarith only [h1_le, halg, hy'k_le]
        have h2 : 3 * δ / (D - 3 * δ) ≤ 5 * δ / (D - 3 * δ) :=
          div_le_div_of_nonneg_right (by linarith only [hδ_pos]) hD3δ_pos.le
        linarith only [hsum_k, hwinv_diff, hdiv_D, h2, h5δ_le_ε]
    exact (csInf_le hbdd ⟨P, hP_mem, rfl⟩).trans hP_le
  · refine le_csInf (hne_proj.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨y, hfy, rfl⟩ :=
      (PaperLib.Submodule.mem_projectionsOnto_ker_iff_exists_hyperplaneProj hf_ne).mp hP
    exact (barontiFranchetti_lower_bound_params hg hf1 hh hfy).1

/-- **Baronti–Franchetti projection constant formula**: for `f = l1ToStrongDualInfty 𝕜 h + g`
(`g ∈ c₀(ℕ, 𝕜)^⊥`) with `‖f‖ = 1` and `∀ k, ‖h k‖ < 1 / 2`, the infimum operator norm of
projections onto `ker f` is `1 + (‖g‖ + ∑' k, ‖h k‖ / (1 - 2 * ‖h k‖))⁻¹`. -/
theorem sInf_norm_projectionsOnto_ker_eq
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hf1 : ‖l1ToStrongDualInfty 𝕜 h + g‖ = 1)
    (hh : ∀ k : ℕ, ‖h k‖ < 1 / 2) :
    sInf ((‖·‖) '' PaperLib.Submodule.projectionsOnto
        (LinearMap.ker (l1ToStrongDualInfty 𝕜 h + g).toLinearMap)) =
      1 + (‖g‖ + ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖))⁻¹ := by
  let U := diagSignIsometry (phaseClearingSequence h) (norm_phaseClearingSequence h)
  let h' := absSeqLpOne h
  let g' := g.comp U.toLinearIsometry.toContinuousLinearMap
  have hf_comp : (l1ToStrongDualInfty 𝕜 h + g).comp U.toLinearIsometry.toContinuousLinearMap =
      l1ToStrongDualInfty 𝕜 h' + g' := comp_diagSignIsometry_phaseClearing h g
  have hker_map := ker_map_diagSignIsometry (l1ToStrongDualInfty 𝕜 h + g)
    (l1ToStrongDualInfty 𝕜 h' + g') (phaseClearingSequence h) (norm_phaseClearingSequence h) hf_comp
  have hg' : g' ∈ c0Annihilator 𝕜 :=
    comp_diagSignIsometry_mem_c0Annihilator hg _ (norm_phaseClearingSequence h)
  have hf'1 : ‖l1ToStrongDualInfty 𝕜 h' + g'‖ = 1 := by
    rw [← hf_comp, norm_comp_diagSignIsometry, hf1]
  have hh'_norm (k : ℕ) : ‖h' k‖ = ‖h k‖ := by
    rw [absSeqLpOne_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [← hker_map, PaperLib.Submodule.sInf_norm_projectionsOnto_map,
    sInf_norm_projectionsOnto_ker_eq_of_nonneg hg' hf'1 (fun k ↦ by rw [hh'_norm k]; exact hh k)
      (fun k ↦ by rw [hh'_norm k]; rfl),
    norm_comp_diagSignIsometry g _ (norm_phaseClearingSequence h)]
  simp only [hh'_norm]

/-- **Baronti–Franchetti non-existence of minimal projections**: if
`f = l1ToStrongDualInfty 𝕜 h + g` (`g ∈ c₀(ℕ, 𝕜)^⊥`) satisfies `‖f‖ = 1`, `∀ k, ‖h k‖ < 1 / 2`,
`g ≠ 0`, and `¬ _root_.PaperLib.ContinuousLinearMap.IsNormAttaining g`, then `ker f` admits no
minimal projection in `ℓ_∞(ℕ, 𝕜)`. -/
theorem not_exists_isMinimalProjection_ker_of_not_isNormAttaining
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hf1 : ‖l1ToStrongDualInfty 𝕜 h + g‖ = 1)
    (hh : ∀ k : ℕ, ‖h k‖ < 1 / 2) (hg0 : g ≠ 0)
    (hg_not : ¬ _root_.PaperLib.ContinuousLinearMap.IsNormAttaining g) :
    ¬ ∃ P, PaperLib.Submodule.IsMinimalProjection
      (LinearMap.ker (l1ToStrongDualInfty 𝕜 h + g).toLinearMap) P := by
  rintro ⟨P, hP_min⟩
  set f := l1ToStrongDualInfty 𝕜 h + g
  set D := ‖g‖ + ∑' k : ℕ, ‖h k‖ / (1 - 2 * ‖h k‖)
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, _root_.norm_zero] at hf1; norm_num at hf1
  rw [PaperLib.Submodule.isMinimalProjection_iff_norm_eq_sInf,
    sInf_norm_projectionsOnto_ker_eq hg hf1 hh] at hP_min
  obtain ⟨y, hfy, rfl⟩ :=
    (PaperLib.Submodule.mem_projectionsOnto_ker_iff_exists_hyperplaneProj hf_ne).mp hP_min.1
  obtain ⟨hlim_eq, hgy_eq⟩ :=
    (barontiFranchetti_lower_bound_params hg hf1 hh hfy).2 hP_min.2 hg0
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hD_ge : 1 ≤ D := one_le_norm_add_tsum_barontiFranchettiTerm hg hf1 hh
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  let g₁ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := ((‖g‖⁻¹ : ℝ) : 𝕜) • g
  have hg₁_mem : g₁ ∈ c0Annihilator 𝕜 := (c0Annihilator 𝕜).smul_mem _ hg
  have hg₁_norm : ‖g₁‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne']
  let y₁ : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    (((D : ℝ) : 𝕜) * star (unimodularSign (g y))) • y
  have hg₁_y₁ : g₁ y₁ = 1 := by
    have hstep1 : g₁ y₁ =
        ((‖g‖⁻¹ : ℝ) : 𝕜) * (((D : ℝ) : 𝕜) * star (unimodularSign (g y)) * g y) := by
      simp only [g₁, y₁, smul_apply, map_smul, smul_eq_mul]; ring
    rw [hstep1]
    calc ((‖g‖⁻¹ : ℝ) : 𝕜) * (((D : ℝ) : 𝕜) * star (unimodularSign (g y)) * g y)
        = ((‖g‖⁻¹ : ℝ) : 𝕜) * (((D : ℝ) : 𝕜) * (star (unimodularSign (g y)) * g y)) := by ring
      _ = ((‖g‖⁻¹ : ℝ) : 𝕜) * (((D : ℝ) : 𝕜) * (‖g y‖ : 𝕜)) := by rw [star_unimodularSign_mul]
      _ = ((‖g‖⁻¹ * (D * (‖g‖ * D⁻¹)) : ℝ) : 𝕜) := by
          rw [hgy_eq]; dsimp only [D]; push_cast; rfl
      _ = 1 := by
          have hreal : ‖g‖⁻¹ * (D * (‖g‖ * D⁻¹)) = 1 := by field_simp
          rw [hreal, RCLike.ofReal_one]
  have hlim_y₁ : limsup (fun k : ℕ ↦ ‖y₁ k‖) atTop = 1 := by
    have hpt : (fun k : ℕ ↦ ‖y₁ k‖) = fun k : ℕ ↦ D * ‖y k‖ := by
      ext k
      rw [_root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
        RCLike.norm_ofReal, abs_of_pos hD_pos, norm_star, norm_unimodularSign, mul_one]
    rw [hpt]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hεD : 0 < ε / D := div_pos hε hD_pos
      refine limsup_le_of_le
        (IsCoboundedUnder.of_frequently_ge <| Frequently.of_forall fun k ↦ by positivity) ?_
      filter_upwards [eventually_lt_of_limsup_lt
        (hlim_eq.trans_lt (lt_add_of_pos_right D⁻¹ hεD)) (isBoundedUnder_norm_atTop y)] with k hk
      calc D * ‖y k‖ ≤ D * (D⁻¹ + ε / D) := mul_le_mul_of_nonneg_left hk.le hD_pos.le
        _ = 1 + ε := by rw [mul_add, mul_inv_cancel₀ hD_pos.ne', mul_div_cancel₀ ε hD_pos.ne']
    · refine le_of_forall_sub_le fun ε hε ↦ ?_
      have hεD : 0 < ε / D := div_pos hε hD_pos
      refine le_limsup_of_frequently_le ?_
        (isBoundedUnder_of ⟨D * ‖y‖, fun k ↦
          mul_le_mul_of_nonneg_left (_root_.lp.norm_apply_le_norm (by simp) y k) hD_pos.le⟩)
      have hlt_lim : D⁻¹ - ε / D < limsup (fun k : ℕ ↦ ‖y k‖) atTop := by
        rw [hlim_eq]; exact sub_lt_self D⁻¹ hεD
      have hfreq := frequently_lt_of_lt_limsup (isCoboundedUnder_norm_atTop y) hlt_lim
      refine hfreq.mono fun k hk ↦ ?_
      calc 1 - ε = D * (D⁻¹ - ε / D) := by
              rw [mul_sub, mul_inv_cancel₀ hD_pos.ne', mul_div_cancel₀ ε hD_pos.ne']
        _ ≤ D * ‖y k‖ := mul_le_mul_of_nonneg_left hk.le hD_pos.le
  have hg₁_na : _root_.PaperLib.ContinuousLinearMap.IsNormAttaining g₁ :=
    (isNormAttaining_iff_exists_limsup_eq_one hg₁_mem hg₁_norm).mpr ⟨y₁, hg₁_y₁, hlim_y₁⟩
  obtain ⟨x, hx_le, hgx⟩ := (_root_.PaperLib.ContinuousLinearMap.isNormAttaining_iff g₁).mp hg₁_na
  refine hg_not ((_root_.PaperLib.ContinuousLinearMap.isNormAttaining_iff g).mpr ⟨x, hx_le, ?_⟩)
  have h1 : ‖g₁ x‖ = ‖g₁‖ := hgx
  rw [hg₁_norm, smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hg_pos), inv_mul_eq_one₀ hg_pos.ne'] at h1
  exact h1.symm

/-- **Baronti–Franchetti existence of minimal projections for `g = 0`**: if `h ∈ ℓ_1(ℕ, 𝕜)` has
`‖h‖ = 1` and `∀ k, ‖h k‖ < 1 / 2`, then `ker (l1ToStrongDualInfty 𝕜 h)` admits a minimal
projection in `ℓ_∞(ℕ, 𝕜)`. -/
theorem exists_isMinimalProjection_ker_of_c0Annihilator_eq_zero
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} (hh1 : ‖h‖ = 1) (hh : ∀ k : ℕ, ‖h k‖ < 1 / 2) :
    ∃ P, PaperLib.Submodule.IsMinimalProjection
      (LinearMap.ker (l1ToStrongDualInfty 𝕜 h).toLinearMap) P := by
  let U := diagSignIsometry (phaseClearingSequence h) (norm_phaseClearingSequence h)
  let h' := absSeqLpOne h
  have hf_comp : (l1ToStrongDualInfty 𝕜 h).comp U.toLinearIsometry.toContinuousLinearMap =
      l1ToStrongDualInfty 𝕜 h' := by
    have h0 := comp_diagSignIsometry_phaseClearing h (0 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    simpa only [add_zero, ContinuousLinearMap.zero_comp] using h0
  have hker_map := ker_map_diagSignIsometry (l1ToStrongDualInfty 𝕜 h)
    (l1ToStrongDualInfty 𝕜 h') (phaseClearingSequence h)
    (norm_phaseClearingSequence h) hf_comp
  rw [← hker_map, ← PaperLib.Submodule.exists_isMinimalProjection_iff_map]
  have hh'_norm (k : ℕ) : ‖h' k‖ = ‖h k‖ := by
    rw [absSeqLpOne_apply, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hh'_one : ‖h'‖ = 1 := by rw [norm_absSeqLpOne, hh1]
  have hh' (k : ℕ) : ‖h' k‖ < 1 / 2 := by rw [hh'_norm k]; exact hh k
  have hh'_eq (k : ℕ) : h' k = (‖h' k‖ : 𝕜) := by rw [hh'_norm k]; rfl
  have hf'1 : ‖l1ToStrongDualInfty 𝕜 h' + (0 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))‖ = 1 := by
    rw [add_zero, (l1ToStrongDualInfty 𝕜).norm_map, hh'_one]
  have hf'_ne : l1ToStrongDualInfty 𝕜 h' ≠ 0 := by
    intro h0; rw [h0, add_zero, _root_.norm_zero] at hf'1; norm_num at hf'1
  set D : ℝ := ∑' k : ℕ, ‖h' k‖ / (1 - 2 * ‖h' k‖)
  have hD_ge : 1 ≤ D := by
    have h0 := one_le_norm_add_tsum_barontiFranchettiTerm (c0Annihilator 𝕜).zero_mem hf'1 hh'
    simpa only [_root_.norm_zero, zero_add] using h0
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  have hsum_bf := summable_barontiFranchettiTerm h' hh'
  have ht : Tendsto (fun k : ℕ ↦ ‖h' k‖) atTop (𝓝 0) :=
    (_root_.lp.hasSum_norm_one h').summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  let yFun : ℕ → 𝕜 := fun k ↦ (((D * (1 - 2 * ‖h' k‖))⁻¹ : ℝ) : 𝕜)
  have hden_pos (k : ℕ) : 0 < D * (1 - 2 * ‖h' k‖) := mul_pos hD_pos (by linarith only [hh' k])
  let M_fin : ℝ := Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one
    fun k ↦ (D * (1 - 2 * ‖h' k‖))⁻¹
  let B : ℝ := max (2 * D⁻¹) M_fin
  have hy_bound (k : ℕ) : ‖yFun k‖ ≤ B := by
    dsimp only [yFun]
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hden_pos k))]
    by_cases hk : k < N
    · exact (Finset.le_sup' (f := fun j ↦ (D * (1 - 2 * ‖h' j‖))⁻¹)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)
    · have hlt : ‖h' k‖ < 1 / 4 := hN k (not_lt.mp hk)
      have hge : D * (1 / 2) ≤ D * (1 - 2 * ‖h' k‖) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlt]) hD_pos.le
      have hinv : (D * (1 - 2 * ‖h' k‖))⁻¹ ≤ 2 * D⁻¹ := by
        calc (D * (1 - 2 * ‖h' k‖))⁻¹ ≤ (D * (1 / 2))⁻¹ := inv_anti₀ (by positivity) hge
          _ = 2 * D⁻¹ := by field_simp
      exact hinv.trans (le_max_left _ _)
  let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨yFun, memℓp_infty ⟨B, by rintro _ ⟨k, rfl⟩; exact hy_bound k⟩⟩
  have hy_apply (k : ℕ) : y k = yFun k := rfl
  have hfy : l1ToStrongDualInfty 𝕜 h' y = 1 := by
    rw [l1ToStrongDualInfty_apply]
    have hpt : (fun k : ℕ ↦ h' k * y k) =
        fun k ↦ ((D⁻¹ * (‖h' k‖ / (1 - 2 * ‖h' k‖)) : ℝ) : 𝕜) := by
      ext k
      rw [hy_apply k]; dsimp only [yFun]
      conv_lhs => arg 1; rw [hh'_eq k]
      rw [← RCLike.ofReal_mul]; congr 1; rw [div_eq_mul_inv, mul_inv]; ring
    rw [hpt]
    have hs_real : Summable (fun k : ℕ ↦ D⁻¹ * (‖h' k‖ / (1 - 2 * ‖h' k‖))) :=
      hsum_bf.mul_left D⁻¹
    have htsum_eq := ((RCLike.ofRealCLM (K := 𝕜)).hasSum hs_real.hasSum).tsum_eq
    change (∑' k : ℕ, ((D⁻¹ * (‖h' k‖ / (1 - 2 * ‖h' k‖)) : ℝ) : 𝕜)) =
      ((∑' k : ℕ, D⁻¹ * (‖h' k‖ / (1 - 2 * ‖h' k‖)) : ℝ) : 𝕜) at htsum_eq
    rw [htsum_eq, tsum_mul_left, inv_mul_cancel₀ hD_pos.ne', RCLike.ofReal_one]
  let P := PaperLib.Submodule.hyperplaneProj (l1ToStrongDualInfty 𝕜 h') y
  refine ⟨P, (PaperLib.Submodule.isMinimalProjection_iff_norm_eq_sInf).mpr ⟨?_, ?_⟩⟩
  · exact (PaperLib.Submodule.hyperplaneProj_mem_projectionsOnto_iff hf'_ne y).mpr hfy
  · have hsInf_eq :
        sInf ((‖·‖) '' PaperLib.Submodule.projectionsOnto
            (LinearMap.ker (l1ToStrongDualInfty 𝕜 h').toLinearMap)) =
          1 + D⁻¹ := by
      have h0 := sInf_norm_projectionsOnto_ker_eq (c0Annihilator 𝕜).zero_mem hf'1 hh'
      simpa only [add_zero, _root_.norm_zero, zero_add] using h0
    rw [hsInf_eq]
    have hP_norm : ‖P‖ = ⨆ j : ℕ, (‖(1 : 𝕜) - h' j * y j‖ + ‖y j‖ * (1 - ‖h' j‖)) := by
      have h0 := norm_hyperplaneProj_eq_iSup (c0Annihilator 𝕜).zero_mem hf'1
        (by simpa only [add_zero] using hfy)
      simpa only [add_zero] using h0
    rw [hP_norm]
    have hconst (j : ℕ) : ‖(1 : 𝕜) - h' j * y j‖ + ‖y j‖ * (1 - ‖h' j‖) = 1 + D⁻¹ := by
      have hprod : h' j * y j = ((‖h' j‖ / (D * (1 - 2 * ‖h' j‖)) : ℝ) : 𝕜) := by
        rw [hy_apply j]; dsimp only [yFun]
        conv_lhs => arg 1; rw [hh'_eq j]
        rw [← RCLike.ofReal_mul, ← div_eq_mul_inv]
      have hle1 : ‖h' j‖ / (D * (1 - 2 * ‖h' j‖)) ≤ 1 := by
        rw [div_le_one (hden_pos j)]
        have hterm_le : ‖h' j‖ / (1 - 2 * ‖h' j‖) ≤ D :=
          hsum_bf.le_tsum j fun k _ ↦ div_nonneg (norm_nonneg _) (by linarith only [hh' k])
        have hden_j : 0 < 1 - 2 * ‖h' j‖ := by linarith only [hh' j]
        have hmul := (div_le_iff₀ hden_j).mp hterm_le
        linarith only [hmul]
      have h1_sub : ‖(1 : 𝕜) - h' j * y j‖ = 1 - ‖h' j‖ / (D * (1 - 2 * ‖h' j‖)) := by
        rw [hprod]
        have heq : (1 : 𝕜) - ((‖h' j‖ / (D * (1 - 2 * ‖h' j‖)) : ℝ) : 𝕜) =
            ((1 - ‖h' j‖ / (D * (1 - 2 * ‖h' j‖)) : ℝ) : 𝕜) := by
          rw [RCLike.ofReal_sub, RCLike.ofReal_one]
        rw [heq, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr hle1)]
      have hyj_norm : ‖y j‖ = (D * (1 - 2 * ‖h' j‖))⁻¹ := by
        rw [hy_apply j]; dsimp only [yFun]
        rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hden_pos j))]
      rw [h1_sub, hyj_norm]
      have hden_j : 1 - 2 * ‖h' j‖ ≠ 0 := by linarith only [hh' j]
      calc 1 - ‖h' j‖ / (D * (1 - 2 * ‖h' j‖)) + (D * (1 - 2 * ‖h' j‖))⁻¹ * (1 - ‖h' j‖)
          = 1 + (1 - 2 * ‖h' j‖) / (D * (1 - 2 * ‖h' j‖)) := by rw [div_eq_mul_inv]; ring
        _ = 1 + D⁻¹ := by
            rw [mul_comm D (1 - 2 * ‖h' j‖), div_mul_eq_div_div, div_self hden_j, one_div]
    simp_rw [hconst]
    exact ciSup_const

variable (𝕜) in
/-- The finite uniform sequence in `ℓ_1(ℕ, 𝕜)` equal to `(n : 𝕜)⁻¹` for `k < n` and `0` for
`k ≥ n`. -/
noncomputable def uniformSumSeq (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 1 :=
  ⟨fun k ↦ if k < n then (n : 𝕜)⁻¹ else 0, by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num)]
    exact summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
      simp [Finset.mem_range.not.mp hk]⟩

/-- Coordinate evaluation of `PaperLib.lp.uniformSumSeq`. -/
@[simp, grind =]
theorem uniformSumSeq_apply (n k : ℕ) :
    uniformSumSeq 𝕜 n k = if k < n then (n : 𝕜)⁻¹ else 0 :=
  (rfl)

/-- For `1 ≤ n`, `PaperLib.lp.uniformSumSeq 𝕜 n` has `ℓ_1` norm `1`. -/
theorem norm_uniformSumSeq {n : ℕ} (hn : 1 ≤ n) :
    ‖uniformSumSeq 𝕜 n‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
  have hsum := (_root_.lp.hasSum_norm_one (uniformSumSeq 𝕜 n)).tsum_eq
  rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
    rw [uniformSumSeq_apply, ite_eq_right (Finset.mem_range.not.mp hk), _root_.norm_zero]] at hsum
  have hfin : (∑ k ∈ Finset.range n, ‖uniformSumSeq 𝕜 n k‖) = 1 := by
    have hpt : ∀ k ∈ Finset.range n, ‖uniformSumSeq 𝕜 n k‖ = (n : ℝ)⁻¹ := by
      intro k hk
      rw [uniformSumSeq_apply, ite_eq_left (Finset.mem_range.mp hk), norm_inv, RCLike.norm_natCast]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  linarith

/-- **Baronti–Franchetti finite uniform hyperplane projection constant**: for `n ≥ 3`, the
infimum projection norm onto `ker (l1ToStrongDualInfty 𝕜 (uniformSumSeq 𝕜 n))` is
`2 - 2 / (n : ℝ)`. -/
theorem sInf_norm_projectionsOnto_ker_uniformSum {n : ℕ} (hn : 3 ≤ n) :
    sInf ((‖·‖) '' PaperLib.Submodule.projectionsOnto
        (LinearMap.ker (l1ToStrongDualInfty 𝕜 (uniformSumSeq 𝕜 n)).toLinearMap)) =
      2 - 2 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hnorm_u : ‖uniformSumSeq 𝕜 n‖ = 1 := norm_uniformSumSeq hn1
  have hf1 : ‖l1ToStrongDualInfty 𝕜 (uniformSumSeq 𝕜 n) +
      (0 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))‖ = 1 := by
    rw [add_zero, (l1ToStrongDualInfty 𝕜).norm_map, hnorm_u]
  have hh (k : ℕ) : ‖uniformSumSeq 𝕜 n k‖ < 1 / 2 := by
    rw [uniformSumSeq_apply]
    split_ifs with hk
    · rw [norm_inv, RCLike.norm_natCast]
      have h1 : (n : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn_ge3
      linarith
    · rw [_root_.norm_zero]; norm_num
  have h0 := sInf_norm_projectionsOnto_ker_eq (c0Annihilator 𝕜).zero_mem hf1 hh
  simp only [add_zero, _root_.norm_zero, zero_add] at h0
  rw [h0]
  have htsum : (∑' k : ℕ, ‖uniformSumSeq 𝕜 n k‖ / (1 - 2 * ‖uniformSumSeq 𝕜 n k‖)) =
      (n : ℝ) / ((n : ℝ) - 2) := by
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
      rw [uniformSumSeq_apply, ite_eq_right (Finset.mem_range.not.mp hk),
        _root_.norm_zero, zero_div]]
    have hpt : ∀ k ∈ Finset.range n,
        ‖uniformSumSeq 𝕜 n k‖ / (1 - 2 * ‖uniformSumSeq 𝕜 n k‖) = ((n : ℝ) - 2)⁻¹ := by
      intro k hk
      rw [uniformSumSeq_apply, ite_eq_left (Finset.mem_range.mp hk), norm_inv, RCLike.norm_natCast]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
      field_simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_eq_mul_inv]
  rw [htsum]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- **Blatter–Cheney projection constant of singular hyperplanes**: every norm-one singular
functional `g ∈ c₀(ℕ, 𝕜)^⊥` (`‖g‖ = 1`) defines a closed hyperplane `ker g` with relative
projection constant `2`. -/
theorem sInf_norm_projectionsOnto_ker_c0Annihilator_eq_two
    {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hg1 : ‖g‖ = 1) :
    sInf ((‖·‖) '' PaperLib.Submodule.projectionsOnto (LinearMap.ker g.toLinearMap)) = 2 := by
  have hf1 : ‖l1ToStrongDualInfty 𝕜 (0 : lp (fun _ : ℕ ↦ 𝕜) 1) + g‖ = 1 := by
    simpa only [map_zero, zero_add] using hg1
  have hh (k : ℕ) : ‖(0 : lp (fun _ : ℕ ↦ 𝕜) 1) k‖ < 1 / 2 := by simp
  have h0 := sInf_norm_projectionsOnto_ker_eq hg hf1 hh
  simp only [map_zero, zero_add, _root_.lp.coeFn_zero, Pi.zero_apply, _root_.norm_zero,
    zero_div, tsum_zero, add_zero, hg1, inv_one, one_add_one_eq_two] at h0
  exact h0

/-- **Blatter–Cheney characterization of `2`-injective singular hyperplanes**: for
`g ∈ c₀(ℕ, 𝕜)^⊥` with `‖g‖ = 1`, the hyperplane `ker g ⊆ ℓ_∞(ℕ, 𝕜)` is `2`-injective if and
only if `g` attains its norm on `ℓ_∞(ℕ, 𝕜)`. -/
theorem isLambdaInjective_two_ker_c0Annihilator_iff
    {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) (hg1 : ‖g‖ = 1) :
    PaperLib.NormedSpace.IsLambdaInjective 𝕜 2 (LinearMap.ker g.toLinearMap) ↔
      _root_.PaperLib.ContinuousLinearMap.IsNormAttaining g := by
  have hg_ne : g ≠ 0 := by intro h0; rw [h0, _root_.norm_zero] at hg1; norm_num at hg1
  have hclosed : IsClosed (LinearMap.ker g.toLinearMap : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) :=
    isClosed_eq g.continuous continuous_const
  have : CompleteSpace (LinearMap.ker g.toLinearMap) := hclosed.completeSpace_coe
  have hf1 : ‖l1ToStrongDualInfty 𝕜 (0 : lp (fun _ : ℕ ↦ 𝕜) 1) + g‖ = 1 := by
    simpa only [map_zero, zero_add] using hg1
  rw [PaperLib.Submodule.isLambdaInjective_iff_exists_projectionOnto _
    (PaperLib.NormedSpace.isLambdaInjective_lp_infty 𝕜 ℕ) (by norm_num)]
  constructor
  · rintro ⟨P, hP_mem, hP_norm⟩
    have hsInf := sInf_norm_projectionsOnto_ker_c0Annihilator_eq_two hg hg1
    have hbdd : BddBelow ((‖·‖) ''
        PaperLib.Submodule.projectionsOnto (LinearMap.ker g.toLinearMap)) :=
      ⟨0, by rintro _ ⟨Q, -, rfl⟩; exact norm_nonneg Q⟩
    have hge2 : 2 ≤ ‖P‖ := by rw [← hsInf]; exact csInf_le hbdd ⟨P, hP_mem, rfl⟩
    have hP_min : PaperLib.Submodule.IsMinimalProjection (LinearMap.ker g.toLinearMap) P :=
      (PaperLib.Submodule.isMinimalProjection_iff_norm_eq_sInf).mpr ⟨hP_mem, by linarith⟩
    by_contra hg_not
    have hmin_zero : PaperLib.Submodule.IsMinimalProjection
        (LinearMap.ker (l1ToStrongDualInfty 𝕜 (0 : lp (fun _ : ℕ ↦ 𝕜) 1) + g).toLinearMap)
        P := by simpa only [map_zero, zero_add] using hP_min
    exact not_exists_isMinimalProjection_ker_of_not_isNormAttaining hg hf1 (fun _ ↦ by simp) hg_ne
      hg_not ⟨P, hmin_zero⟩
  · intro hna
    obtain ⟨x, hx_le, hgx⟩ := (_root_.PaperLib.ContinuousLinearMap.isNormAttaining_iff g).mp hna
    rw [hg1] at hgx
    let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := star (unimodularSign (g x)) • x
    have hy_norm : ‖y‖ ≤ 1 := by
      rw [norm_smul, norm_star, norm_unimodularSign, one_mul]; exact hx_le
    have hgy : g y = 1 := by
      rw [map_smul, smul_eq_mul, star_unimodularSign_mul, hgx, RCLike.ofReal_one]
    refine ⟨PaperLib.Submodule.hyperplaneProj g y,
      (PaperLib.Submodule.hyperplaneProj_mem_projectionsOnto_iff hg_ne y).mpr hgy, ?_⟩
    have hfy : (l1ToStrongDualInfty 𝕜 (0 : lp (fun _ : ℕ ↦ 𝕜) 1) + g) y = 1 := by
      simpa only [map_zero, zero_add] using hgy
    have hP_norm : ‖PaperLib.Submodule.hyperplaneProj g y‖ = ⨆ j : ℕ, (‖(1 : 𝕜)‖ + ‖y j‖) := by
      have h0 := norm_hyperplaneProj_eq_iSup hg hf1 hfy
      simpa only [map_zero, zero_add, _root_.lp.coeFn_zero, Pi.zero_apply, zero_mul, sub_zero,
        _root_.norm_zero, mul_one] using h0
    rw [hP_norm]
    refine ciSup_le fun j ↦ ?_
    have hyj : ‖y j‖ ≤ 1 := (_root_.lp.norm_apply_le_norm (by simp) y j).trans hy_norm
    rw [norm_one]; linarith

end BarontiFranchetti

end lp

end PaperLib
