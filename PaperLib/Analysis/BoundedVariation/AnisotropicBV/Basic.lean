module

public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicWulff
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Function.IncreasingRearrangement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Symmetric Anisotropic Norms, Bipolar Wulff Duality, Eikonal Calculus, and Symmetrization

Let `E` be a finite-dimensional real inner product space of dimension `n = Module.finrank ℝ E`.
Given an anisotropic norm (positively `1`-homogeneous sublinear gauge) `H : E → ℝ` and its dual
norm `HypersurfaceRigidity.dualNorm H`, this module develops the foundational bipolar duality,
open and symmetrized Wulff-ball volume geometry, Rademacher eikonal and Cahn–Hoffman gradient
inversion identities, and decreasing and increasing anisotropic Wulff symmetrizations.

## Main declarations

* `PaperLib.AnisotropicBV.IsSymmetricAnisotropicNorm`, `PaperLib.AnisotropicBV.dualNorm_dualNorm`,
  `PaperLib.AnisotropicBV.dualNorm_eq_iSup_div`,
  `PaperLib.AnisotropicBV.apply_eq_iSup_div_dualNorm`,
  `PaperLib.AnisotropicBV.IsSymmetricAnisotropicNorm.dualNorm`,
  `PaperLib.AnisotropicBV.norm_bounds_iff_dualNorm_bounds`: symmetric anisotropic norms, the
  finite-dimensional bipolar identity `(H°)° = H`, homogeneous ratio characterizations, Lipschitz
  continuity, and dual Euclidean sandwich bounds.
* `PaperLib.AnisotropicBV.openWulffBall`, `PaperLib.AnisotropicBV.unitWulffVolume`,
  `PaperLib.AnisotropicBV.symmetrizedWulffRadius`, `PaperLib.AnisotropicBV.symmetrizedWulffBall`,
  `PaperLib.AnisotropicBV.volume_setOf_dualNorm_eq_zero`,
  `PaperLib.AnisotropicBV.volume_wulffShape`,
  `PaperLib.AnisotropicBV.measurePreserving_unitWulffVolume_mul_dualNorm_pow`,
  `PaperLib.AnisotropicBV.measurePreserving_symmetrizedWulffBall`: open Wulff balls, scaling of Haar
  volume, dual-norm sphere nullity, symmetrized Wulff balls, and radial volume pushforward.
* `PaperLib.AnisotropicBV.inner_gradient_dualNorm_self`,
  `PaperLib.AnisotropicBV.apply_gradient_dualNorm`,
  `PaperLib.AnisotropicBV.dualNorm_smul_gradient_gradient_dualNorm`,
  `PaperLib.AnisotropicBV.apply_smul_gradient_dualNorm_gradient`,
  `PaperLib.AnisotropicBV.ae_differentiableAt_dualNorm`,
  `PaperLib.AnisotropicBV.ae_apply_gradient_dualNorm_eq_one`: Euler's homogeneous relation, the
  Rademacher eikonal identity `H(∇H°(x)) = 1` almost everywhere, and Cahn–Hoffman gradient
  inversion.
* `PaperLib.AnisotropicBV.anisotropicDecreasingSymmetrization`,
  `PaperLib.AnisotropicBV.anisotropicIncreasingSymmetrization`,
  `PaperLib.AnisotropicBV.equimeasurable_anisotropicDecreasingSymmetrization`,
  `PaperLib.AnisotropicBV.equimeasurable_anisotropicIncreasingSymmetrization`,
  `PaperLib.AnisotropicBV.lintegral_anisotropicDecreasingSymmetrization`,
  `PaperLib.AnisotropicBV.lintegral_anisotropicIncreasingSymmetrization`,
  `PaperLib.AnisotropicBV.eLpNorm_anisotropicDecreasingSymmetrization`,
  `PaperLib.AnisotropicBV.eLpNorm_anisotropicIncreasingSymmetrization`,
  `PaperLib.AnisotropicBV.setLIntegral_mul_le_setLIntegral_anisotropicDecreasingSymmetrization`,
  `PaperLib.AnisotropicBV.setLIntegral_anisotropicDecreasing_mul_increasing_eq`: anisotropic
  decreasing and increasing Wulff symmetrizations, equimeasurability on `symmetrizedWulffBall`,
  `Lᵖ` and lower integral preservation, and Hardy–Littlewood product inequalities and
  one-dimensional reduction.
-/

public section

namespace PaperLib.AnisotropicBV

open TauCeti MeasureTheory Filter Metric Set Module
open scoped Topology ENNReal NNReal RealInnerProductSpace Pointwise

/-! ### 1. Symmetric anisotropic norms and bipolar duality -/

section SymmetricAnisotropicNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric anisotropic norm on a real inner product space `E`: an anisotropic norm `H : E → ℝ`
satisfying `H (-x) = H x` for every `x : E`. -/
def IsSymmetricAnisotropicNorm (H : E → ℝ) : Prop :=
  HypersurfaceRigidity.IsAnisotropicNorm H ∧ ∀ x, H (-x) = H x

/-- Definitional unfolding of `PaperLib.AnisotropicBV.IsSymmetricAnisotropicNorm`. -/
theorem isSymmetricAnisotropicNorm_def (H : E → ℝ) :
    IsSymmetricAnisotropicNorm H ↔
      HypersurfaceRigidity.IsAnisotropicNorm H ∧ ∀ x, H (-x) = H x := Iff.rfl

@[grind =]
theorem isSymmetricAnisotropicNorm_iff (H : E → ℝ) :
    IsSymmetricAnisotropicNorm H ↔
      HypersurfaceRigidity.IsAnisotropicNorm H ∧ ∀ x, H (-x) = H x := Iff.rfl

/-- Every symmetric anisotropic norm is an anisotropic norm. -/
theorem IsSymmetricAnisotropicNorm.toIsAnisotropicNorm {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) : HypersurfaceRigidity.IsAnisotropicNorm H := hH.1

/-- Symmetry `H (-x) = H x` of a symmetric anisotropic norm. -/
theorem IsSymmetricAnisotropicNorm.map_neg {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) (x : E) : H (-x) = H x := hH.2 x

/-- Absolute `1`-homogeneity `H (t • x) = |t| * H x` for all `t : ℝ` and `x : E`. -/
theorem IsSymmetricAnisotropicNorm.map_smul {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) (t : ℝ) (x : E) : H (t • x) = |t| * H x := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, hH.toIsAnisotropicNorm.map_smul_of_nonneg ht]
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [abs_of_nonpos ht, show t • x = -((-t) • x) by simp [neg_smul], hH.map_neg,
      hH.toIsAnisotropicNorm.map_smul_of_nonneg hnt]

/-- The Euclidean norm on `E` is a symmetric anisotropic norm. -/
theorem isSymmetricAnisotropicNorm_norm : IsSymmetricAnisotropicNorm (norm : E → ℝ) :=
  ⟨HypersurfaceRigidity.isAnisotropicNorm_norm, norm_neg⟩

/-- The two-dimensional ellipsoidal gauge `anisotropicEllipsoidNorm` is a symmetric anisotropic
norm. -/
theorem isSymmetricAnisotropicNorm_anisotropicEllipsoidNorm :
    IsSymmetricAnisotropicNorm HypersurfaceRigidity.anisotropicEllipsoidNorm := by
  refine ⟨HypersurfaceRigidity.isAnisotropicNorm_anisotropicEllipsoidNorm, fun x ↦ ?_⟩
  simp [HypersurfaceRigidity.anisotropicEllipsoidNorm_def]

/-- On a nontrivial space, the zero function is not a symmetric anisotropic norm. -/
theorem not_isSymmetricAnisotropicNorm_zero [Nontrivial E] :
    ¬ IsSymmetricAnisotropicNorm (fun _ : E ↦ (0 : ℝ)) :=
  fun h ↦ HypersurfaceRigidity.not_isAnisotropicNorm_zero h.toIsAnisotropicNorm

/-- Every anisotropic norm on a finite-dimensional real inner product space is globally Lipschitz
continuous. -/
theorem exists_lipschitzWith_of_isAnisotropicNorm [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    ∃ L : ℝ≥0, LipschitzWith L H := by
  obtain ⟨_, C, _, hCpos, hbounds⟩ := hH.exists_bounds
  refine ⟨⟨C, hCpos.le⟩, LipschitzWith.of_dist_le_mul (K := ⟨C, hCpos.le⟩) fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  change |H x - H y| ≤ C * ‖x - y‖
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : H y ≤ H (y - x) + H x := by simpa [sub_add_cancel] using hH.map_add_le (y - x) x
    have h2 : H (y - x) ≤ C * ‖x - y‖ := by simpa [norm_sub_rev] using (hbounds (y - x)).2
    linarith
  · have h1 : H x ≤ H (x - y) + H y := by simpa [sub_add_cancel] using hH.map_add_le (x - y) y
    linarith [(hbounds (x - y)).2]

/-- Pointwise bipolar identity `(H°)°(ξ) = H(ξ)` for any anisotropic norm `H` on a
finite-dimensional real inner product space `E`. -/
@[simp]
theorem dualNorm_dualNorm_apply [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (ξ : E) :
    HypersurfaceRigidity.dualNorm (HypersurfaceRigidity.dualNorm H) ξ = H ξ := by
  have hH₀ := HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH
  refine le_antisymm ?_ ?_
  · rw [HypersurfaceRigidity.dualNorm_def]
    refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH₀ ξ) ?_
    rintro _ ⟨x, hx, rfl⟩
    calc ⟪ξ, x⟫ = ⟪x, ξ⟫ := real_inner_comm x ξ
      _ ≤ HypersurfaceRigidity.dualNorm H x * H ξ :=
        HypersurfaceRigidity.inner_le_dualNorm_mul hH x ξ
      _ ≤ 1 * H ξ := mul_le_mul_of_nonneg_right hx (hH.nonneg ξ)
      _ = H ξ := one_mul _
  · by_cases hξ : ξ = 0
    · simp [hξ, hH.map_zero]
    · have hHξ : 0 < H ξ := hH.pos_of_ne_zero hξ
      let K : Set E := {η : E | H η ≤ 1}
      have hK_conv : Convex ℝ K := by simpa [K] using hH.convexOn.convex_le 1
      have hK_closed : IsClosed K := isClosed_le hH.continuous continuous_const
      have h0K : (0 : E) ∈ K := by simp [K, hH.map_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hc_pos : 0 < (1 + δ / H ξ) * (H ξ)⁻¹ :=
        mul_pos (by positivity) (inv_pos.mpr hHξ)
      have hcξ_notMem : ((1 + δ / H ξ) * (H ξ)⁻¹) • ξ ∉ K := by
        simp only [K, mem_ofPred_eq, not_le]
        rw [hH.map_smul_of_nonneg hc_pos.le, mul_assoc, inv_mul_cancel₀ hHξ.ne', mul_one]
        linarith [div_pos hδ hHξ]
      obtain ⟨g, u, hgK, hgcξ⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hcξ_notMem
      have hu_pos : 0 < u := by simpa using hgK 0 h0K
      let y : E := (InnerProductSpace.toDual ℝ E).symm (u⁻¹ • g)
      have hy_apply (w : E) : ⟪y, w⟫ = u⁻¹ * g w := by
        have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := w) (y := u⁻¹ • g)
        simpa [y, real_inner_comm, smul_eq_mul] using this
      have hy_dual : HypersurfaceRigidity.dualNorm H y ≤ 1 := by
        rw [HypersurfaceRigidity.dualNorm_def]
        refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH y) ?_
        rintro _ ⟨η, hη, rfl⟩
        dsimp only
        rw [hy_apply]
        exact ((mul_lt_mul_of_pos_left (hgK η hη) (inv_pos.mpr hu_pos)).trans_eq
          (inv_mul_cancel₀ hu_pos.ne')).le
      have h1 : 1 < ⟪y, ((1 + δ / H ξ) * (H ξ)⁻¹) • ξ⟫ := by
        rw [hy_apply]
        simpa [inv_mul_cancel₀ hu_pos.ne'] using
          mul_lt_mul_of_pos_left hgcξ (inv_pos.mpr hu_pos)
      rw [real_inner_smul_right, real_inner_comm] at h1
      have h2 : ⟪ξ, y⟫ ≤ HypersurfaceRigidity.dualNorm (HypersurfaceRigidity.dualNorm H) ξ :=
        le_csSup (HypersurfaceRigidity.dualNorm_set_bddAbove hH₀ ξ) ⟨y, hy_dual, rfl⟩
      have h3 : H ξ < (1 + δ / H ξ) * ⟪ξ, y⟫ := by
        have hmul := mul_lt_mul_of_pos_left h1 hHξ
        have hId : H ξ * (((1 + δ / H ξ) * (H ξ)⁻¹) * ⟪ξ, y⟫) = (1 + δ / H ξ) * ⟪ξ, y⟫ := by
          field_simp [hHξ.ne']
        linarith
      have hxy_nn : 0 ≤ ⟪ξ, y⟫ := le_of_lt (pos_of_mul_pos_right (hHξ.trans h3) (by positivity))
      have hxy_le : ⟪ξ, y⟫ ≤ H ξ :=
        (real_inner_comm y ξ ▸ HypersurfaceRigidity.inner_le_dualNorm_mul hH y ξ).trans
          (by nlinarith [hH.nonneg ξ])
      have h4 : (1 + δ / H ξ) * ⟪ξ, y⟫ ≤ ⟪ξ, y⟫ + δ := by
        rw [add_mul, one_mul, div_mul_eq_mul_div]
        gcongr
        exact (div_le_iff₀ hHξ).mpr (by nlinarith)
      linarith

/-- Function-level bipolar identity `(H°)° = H` on a finite-dimensional real inner product space. -/
theorem dualNorm_dualNorm [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    HypersurfaceRigidity.dualNorm (HypersurfaceRigidity.dualNorm H) = H :=
  funext (dualNorm_dualNorm_apply hH)

/-- Homogeneous ratio characterization of `dualNorm H` on a nontrivial real inner product space:
`dualNorm H x = ⨆ ξ ≠ 0, ⟪x, ξ⟫ / H ξ`. -/
theorem dualNorm_eq_iSup_div [Nontrivial E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x : E) :
    HypersurfaceRigidity.dualNorm H x =
      ⨆ ξ : {ξ : E // ξ ≠ 0}, ⟪x, (ξ : E)⟫ / H (ξ : E) := by
  rw [HypersurfaceRigidity.dualNorm_def, iSup]
  let S₁ : Set ℝ := (fun v ↦ ⟪x, v⟫) '' {v : E | H v ≤ 1}
  let S₂ : Set ℝ := range fun ξ : {ξ : E // ξ ≠ 0} ↦ ⟪x, (ξ : E)⟫ / H (ξ : E)
  change sSup S₁ = sSup S₂
  have hsub : S₂ ⊆ S₁ := by
    rintro _ ⟨⟨ξ, hξ⟩, rfl⟩
    have hpos : 0 < H ξ := hH.pos_of_ne_zero hξ
    refine ⟨(H ξ)⁻¹ • ξ, ?_, ?_⟩
    · change H ((H ξ)⁻¹ • ξ) ≤ 1
      rw [hH.map_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · dsimp only
      rw [real_inner_smul_right, inv_mul_eq_div]
  have hdom : ∀ r ∈ S₁, ∃ s ∈ S₂, r ≤ s := by
    rintro _ ⟨v, hv, rfl⟩
    rcases le_or_gt ⟪x, v⟫ 0 with hle | hgt
    · obtain ⟨η, hη⟩ := exists_ne (0 : E)
      rcases le_total 0 ⟪x, η⟫ with hη0 | hη0
      · refine ⟨_, ⟨⟨η, hη⟩, rfl⟩, hle.trans (div_nonneg hη0 (hH.nonneg η))⟩
      · have hnη : -η ≠ 0 := neg_ne_zero.mpr hη
        refine ⟨_, ⟨⟨-η, hnη⟩, rfl⟩, hle.trans ?_⟩
        dsimp only
        rw [inner_neg_right]
        exact div_nonneg (neg_nonneg.mpr hη0) (hH.nonneg (-η))
    · have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      have hHv : 0 < H v := hH.pos_of_ne_zero hv0
      refine ⟨_, ⟨⟨v, hv0⟩, rfl⟩, ?_⟩
      exact (le_div_iff₀ hHv).mpr ((mul_le_mul_of_nonneg_left hv hgt.le).trans_eq (mul_one _))
  by_cases hbdd₁ : BddAbove S₁
  · have hbdd₂ : BddAbove S₂ := hbdd₁.mono hsub
    obtain ⟨η, hη⟩ := exists_ne (0 : E)
    have hne₂ : S₂.Nonempty := ⟨_, ⟨⟨η, hη⟩, rfl⟩⟩
    refine le_antisymm ?_ (csSup_le_csSup hbdd₁ hne₂ hsub)
    refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH x) fun r hr ↦ ?_
    obtain ⟨s, hs, hrs⟩ := hdom r hr
    exact hrs.trans (le_csSup hbdd₂ hs)
  · have hbdd₂ : ¬ BddAbove S₂ := fun ⟨M, hM⟩ ↦ hbdd₁ ⟨M, fun r hr ↦ by
      obtain ⟨s, hs, hrs⟩ := hdom r hr
      exact hrs.trans (hM hs)⟩
    rw [Real.sSup_of_not_bddAbove hbdd₁, Real.sSup_of_not_bddAbove hbdd₂]

/-- Homogeneous ratio characterization of an anisotropic norm `H` via `dualNorm H` on a nontrivial
finite-dimensional real inner product space: `H x = ⨆ ξ ≠ 0, ⟪x, ξ⟫ / dualNorm H ξ`. -/
theorem apply_eq_iSup_div_dualNorm [FiniteDimensional ℝ E] [Nontrivial E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x : E) :
    H x = ⨆ ξ : {ξ : E // ξ ≠ 0}, ⟪x, (ξ : E)⟫ / HypersurfaceRigidity.dualNorm H (ξ : E) := by
  rw [← dualNorm_dualNorm_apply hH x]
  exact dualNorm_eq_iSup_div (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH) x

/-- If `H (-x) = H x` everywhere, then `(H°)(-z) = H°(z)` everywhere. -/
theorem dualNorm_neg_of_even {H : E → ℝ} (hEven : ∀ x, H (-x) = H x) (z : E) :
    HypersurfaceRigidity.dualNorm H (-z) = HypersurfaceRigidity.dualNorm H z := by
  rw [HypersurfaceRigidity.dualNorm_def, HypersurfaceRigidity.dualNorm_def]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨v, hv, hr⟩ ↦ ⟨-v, by rwa [hEven], by rw [inner_neg_right, ← inner_neg_left, hr]⟩,
    fun ⟨v, hv, hr⟩ ↦ ⟨-v, by rwa [hEven], by rw [inner_neg_left, inner_neg_right, neg_neg, hr]⟩⟩

/-- In finite dimensions, the dual norm of a symmetric anisotropic norm is again a symmetric
anisotropic norm. -/
theorem IsSymmetricAnisotropicNorm.dualNorm [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) :
    IsSymmetricAnisotropicNorm (HypersurfaceRigidity.dualNorm H) :=
  ⟨HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH.toIsAnisotropicNorm,
    dualNorm_neg_of_even hH.map_neg⟩

/-- Absolute `1`-homogeneity `(H°)(t • z) = |t| * H°(z)` for a symmetric anisotropic norm `H`. -/
theorem IsSymmetricAnisotropicNorm.dualNorm_smul {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) (t : ℝ) (z : E) :
    HypersurfaceRigidity.dualNorm H (t • z) = |t| * HypersurfaceRigidity.dualNorm H z := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, HypersurfaceRigidity.dualNorm_smul_of_nonneg H ht]
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [abs_of_nonpos ht, show t • z = -((-t) • z) by simp [neg_smul],
      dualNorm_neg_of_even hH.map_neg, HypersurfaceRigidity.dualNorm_smul_of_nonneg H hnt]

private lemma dualNorm_bounds_of_bounds {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : ∀ v, α * ‖v‖ ≤ H v ∧ H v ≤ β * ‖v‖) :
    ∀ z, β⁻¹ * ‖z‖ ≤ HypersurfaceRigidity.dualNorm H z ∧
      HypersurfaceRigidity.dualNorm H z ≤ α⁻¹ * ‖z‖ := by
  intro z
  have hvn_le {v : E} (hv : H v ≤ 1) : ‖v‖ ≤ α⁻¹ := by
    have h1 : α * ‖v‖ ≤ 1 := (h v).1.trans hv
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)
    rwa [inv_mul_cancel_left₀ hα.ne', mul_one] at hm
  have hbdd : BddAbove ((fun v ↦ ⟪z, v⟫) '' {v : E | H v ≤ 1}) := by
    refine ⟨α⁻¹ * ‖z‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    calc ⟪z, v⟫ ≤ ‖z‖ * ‖v‖ := real_inner_le_norm z v
      _ ≤ ‖z‖ * α⁻¹ := mul_le_mul_of_nonneg_left (hvn_le hv) (norm_nonneg z)
      _ = α⁻¹ * ‖z‖ := mul_comm _ _
  refine ⟨?_, ?_⟩
  · by_cases hz : z = 0
    · simp [hz]
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let w : E := (β * ‖z‖)⁻¹ • z
      have hw : H w ≤ 1 := by
        calc H w ≤ β * ‖w‖ := (h w).2
          _ = β * ((β * ‖z‖)⁻¹ * ‖z‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hβ hnz))]
          _ = 1 := by field_simp [hβ.ne', hnz.ne']
      have hle : ⟪z, w⟫ ≤ HypersurfaceRigidity.dualNorm H z :=
        le_csSup hbdd ⟨w, hw, rfl⟩
      have hzw : ⟪z, w⟫ = β⁻¹ * ‖z‖ := by
        dsimp [w]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hβ.ne', hnz.ne']
      linarith
  · rw [HypersurfaceRigidity.dualNorm_def]
    refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH z) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    calc ⟪z, v⟫ ≤ ‖z‖ * ‖v‖ := real_inner_le_norm z v
      _ ≤ ‖z‖ * α⁻¹ := mul_le_mul_of_nonneg_left (hvn_le hv) (norm_nonneg z)
      _ = α⁻¹ * ‖z‖ := mul_comm _ _

/-- Equivalence between Euclidean sandwich bounds on an anisotropic norm `H` and reciprocal
Euclidean sandwich bounds on its dual norm `H°`. -/
theorem norm_bounds_iff_dualNorm_bounds [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ v, α * ‖v‖ ≤ H v ∧ H v ≤ β * ‖v‖) ↔
      (∀ z, β⁻¹ * ‖z‖ ≤ HypersurfaceRigidity.dualNorm H z ∧
        HypersurfaceRigidity.dualNorm H z ≤ α⁻¹ * ‖z‖) := by
  refine ⟨dualNorm_bounds_of_bounds hH hα hβ, fun hd v ↦ ?_⟩
  have h2 := dualNorm_bounds_of_bounds (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH)
    (inv_pos.mpr hβ) (inv_pos.mpr hα) hd v
  simpa [dualNorm_dualNorm_apply hH, inv_inv] using h2

end SymmetricAnisotropicNorm

/-! ### 2. Open Wulff balls, symmetrized Wulff ball, and radial volume pushforward -/

section WulffBalls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open Wulff ball `W_R(x₀) = {x : E | dualNorm H (x - x₀) < R}` centered at `x₀` of radius
`R` associated to an anisotropic norm `H`. -/
def openWulffBall (H : E → ℝ) (x₀ : E) (R : ℝ) : Set E :=
  {x : E | HypersurfaceRigidity.dualNorm H (x - x₀) < R}

/-- Definitional unfolding of `PaperLib.AnisotropicBV.openWulffBall`. -/
theorem openWulffBall_def (H : E → ℝ) (x₀ : E) (R : ℝ) :
    openWulffBall H x₀ R = {x : E | HypersurfaceRigidity.dualNorm H (x - x₀) < R} := (rfl)

@[simp, grind =]
theorem mem_openWulffBall {H : E → ℝ} {x₀ : E} {R : ℝ} {x : E} :
    x ∈ openWulffBall H x₀ R ↔ HypersurfaceRigidity.dualNorm H (x - x₀) < R := Iff.rfl

/-- For the Euclidean norm, `openWulffBall` coincides with `Metric.ball`. -/
@[simp]
theorem openWulffBall_norm (x₀ : E) (R : ℝ) :
    openWulffBall (norm : E → ℝ) x₀ R = Metric.ball x₀ R := by
  ext x; simp [Metric.mem_ball, dist_eq_norm]

/-- For nonpositive radius `R ≤ 0`, the open Wulff ball of an anisotropic norm is empty. -/
theorem openWulffBall_of_nonpos {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (x₀ : E) {R : ℝ} (hR : R ≤ 0) : openWulffBall H x₀ R = ∅ := by
  ext x
  simp only [mem_openWulffBall, mem_empty_iff_false, iff_false, not_lt]
  exact hR.trans (HypersurfaceRigidity.dualNorm_nonneg hH _)

/-- Every open Wulff ball of positive radius contains its center and is therefore nonempty. -/
theorem nonempty_openWulffBall (H : E → ℝ) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    (openWulffBall H x₀ R).Nonempty :=
  ⟨x₀, by simp [hR]⟩

/-- Every open Wulff ball of an anisotropic norm in finite dimensions is open. -/
theorem isOpen_openWulffBall [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : E) (R : ℝ) :
    IsOpen (openWulffBall H x₀ R) :=
  isOpen_Iio.preimage ((HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH).continuous.comp
    (continuous_id.sub continuous_const))

/-- Every open Wulff ball of an anisotropic norm in finite dimensions is bounded. -/
theorem isBounded_openWulffBall [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : E) (R : ℝ) :
    Bornology.IsBounded (openWulffBall H x₀ R) :=
  (HypersurfaceRigidity.isCompact_wulffShape hH x₀ R).isBounded.subset fun _ hx ↦
    HypersurfaceRigidity.mem_wulffShape.mpr (le_of_lt hx)

/-- Every open Wulff ball of an anisotropic norm in finite dimensions is convex. -/
theorem convex_openWulffBall [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : E) (R : ℝ) :
    Convex ℝ (openWulffBall H x₀ R) := by
  have hH₀ := HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH
  intro x hx y hy a b ha hb hab
  rw [mem_openWulffBall] at hx hy ⊢
  have hsub : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]
    conv_lhs => rw [← h1]
    abel
  rw [hsub]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add]
    have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · calc HypersurfaceRigidity.dualNorm H (a • (x - x₀) + b • (y - x₀))
        ≤ HypersurfaceRigidity.dualNorm H (a • (x - x₀)) +
            HypersurfaceRigidity.dualNorm H (b • (y - x₀)) := hH₀.map_add_le _ _
      _ = a * HypersurfaceRigidity.dualNorm H (x - x₀) +
            b * HypersurfaceRigidity.dualNorm H (y - x₀) := by
          rw [hH₀.map_smul_of_nonneg ha_pos.le, hH₀.map_smul_of_nonneg hb]
      _ < a * R + b * R :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
            (mul_le_mul_of_nonneg_left hy.le hb)
      _ = R := by rw [← add_mul, hab, one_mul]

/-- For `R > 0`, the closure of `openWulffBall H x₀ R` is the closed Wulff shape
`wulffShape H x₀ R`. -/
theorem closure_openWulffBall [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    closure (openWulffBall H x₀ R) = HypersurfaceRigidity.wulffShape H x₀ R := by
  refine Subset.antisymm
    (closure_minimal (fun _ hx ↦ HypersurfaceRigidity.mem_wulffShape.mpr (le_of_lt hx))
      (HypersurfaceRigidity.isClosed_wulffShape hH x₀ R))
    fun x hx ↦ ?_
  rw [HypersurfaceRigidity.mem_wulffShape] at hx
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact subset_closure hlt
  · refine mem_closure_iff_seq_limit.mpr
      ⟨fun k : ℕ ↦ x₀ + (1 - ((k : ℝ) + 2)⁻¹) • (x - x₀), fun k ↦ ?_, ?_⟩
    · rw [mem_openWulffBall, add_sub_cancel_left]
      have h1 : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
      rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H h1, heq]
      have hpos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      nlinarith
    · have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (2 : ℝ)))))
      simpa [one_smul] using (tendsto_const_nhds (x := x₀)).add (htend.smul_const (x - x₀))

/-- For `R > 0`, the topological frontier of `openWulffBall H x₀ R` is the dual-norm sphere
`{x | dualNorm H (x - x₀) = R}`. -/
theorem frontier_openWulffBall [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    frontier (openWulffBall H x₀ R) = {x : E | HypersurfaceRigidity.dualNorm H (x - x₀) = R} := by
  rw [frontier, closure_openWulffBall hH x₀ hR, (isOpen_openWulffBall hH x₀ R).interior_eq]
  ext x
  simp only [Set.mem_sdiff, HypersurfaceRigidity.mem_wulffShape, mem_openWulffBall, not_lt,
    mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

private lemma openWulffBall_eq_vadd_smul {H : E → ℝ} (x₀ : E) {R : ℝ} (hR : 0 < R) :
    openWulffBall H x₀ R = x₀ +ᵥ (R • openWulffBall H 0 1) := by
  ext x
  simp only [mem_openWulffBall, sub_zero, mem_vadd_set, vadd_eq_add, mem_smul_set]
  refine ⟨fun hx ↦ ⟨R • (R⁻¹ • (x - x₀)), ⟨R⁻¹ • (x - x₀), ?_, rfl⟩,
      by rw [smul_inv_smul₀ hR.ne', add_sub_cancel]⟩, ?_⟩
  · rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H (inv_nonneg.mpr hR.le)]
    exact (inv_mul_lt_iff₀ hR).mpr (by simpa using hx)
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [add_sub_cancel_left, HypersurfaceRigidity.dualNorm_smul_of_nonneg H hR.le]
    simpa using mul_lt_mul_of_pos_left hy hR

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The unit Wulff volume `κ_H = |W_1(0)|` in `ℝ`, defined as the Lebesgue real measure of the unit
open Wulff ball centered at the origin. -/
noncomputable def unitWulffVolume (H : E → ℝ) : ℝ :=
  (volume : Measure E).real (openWulffBall H 0 1)

/-- Definitional unfolding of `PaperLib.AnisotropicBV.unitWulffVolume`. -/
theorem unitWulffVolume_def (H : E → ℝ) :
    unitWulffVolume H = (volume : Measure E).real (openWulffBall H 0 1) := (rfl)

/-- For the Euclidean norm, `unitWulffVolume` equals the real volume of the Euclidean unit ball. -/
@[simp]
theorem unitWulffVolume_norm :
    unitWulffVolume (norm : E → ℝ) = (volume : Measure E).real (Metric.ball (0 : E) 1) := by
  rw [unitWulffVolume_def, openWulffBall_norm]

/-- For every anisotropic norm `H`, the unit Wulff volume `unitWulffVolume H` is strictly
positive. -/
theorem unitWulffVolume_pos {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    0 < unitWulffVolume H := by
  rw [unitWulffVolume_def, Measure.real_def]
  exact ENNReal.toReal_pos
    ((isOpen_openWulffBall hH 0 1).measure_pos volume (nonempty_openWulffBall H 0 one_pos)).ne'
    (isBounded_openWulffBall hH 0 1).measure_lt_top.ne

/-- Lebesgue volume of an open Wulff ball of positive radius `R > 0` in `[0, ∞]` (in any finite
dimension, including dimension `0`). -/
theorem volume_openWulffBall_of_pos {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    (volume : Measure E) (openWulffBall H x₀ R) =
      ENNReal.ofReal (unitWulffVolume H * R ^ finrank ℝ E) := by
  rw [openWulffBall_eq_vadd_smul x₀ hR, measure_vadd, Measure.addHaar_smul,
    abs_of_pos (pow_pos hR _), ENNReal.ofReal_mul (unitWulffVolume_pos hH).le, unitWulffVolume_def,
    ofReal_measureReal (isBounded_openWulffBall hH 0 1).measure_lt_top.ne, mul_comm]

/-- Real Lebesgue volume of an open Wulff ball of positive radius `R > 0` (in any finite dimension,
including dimension `0`). -/
theorem volume_real_openWulffBall_of_pos {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    (volume : Measure E).real (openWulffBall H x₀ R) = unitWulffVolume H * R ^ finrank ℝ E := by
  rw [Measure.real_def, volume_openWulffBall_of_pos hH x₀ hR,
    ENNReal.toReal_ofReal (mul_nonneg (unitWulffVolume_pos hH).le (pow_nonneg hR.le _))]

/-- Lebesgue volume of an open Wulff ball of nonnegative radius `R ≥ 0` on a nontrivial space. -/
theorem volume_openWulffBall [Nontrivial E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure E) (openWulffBall H x₀ R) =
      ENNReal.ofReal (unitWulffVolume H * R ^ finrank ℝ E) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · rw [openWulffBall_of_nonpos hH x₀ le_rfl, measure_empty, zero_pow finrank_pos.ne', mul_zero,
      ENNReal.ofReal_zero]
  · exact volume_openWulffBall_of_pos hH x₀ hRpos

/-- Real Lebesgue volume of an open Wulff ball of nonnegative radius `R ≥ 0` on a nontrivial
space. -/
theorem volume_real_openWulffBall [Nontrivial E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure E).real (openWulffBall H x₀ R) = unitWulffVolume H * R ^ finrank ℝ E := by
  rw [Measure.real_def, volume_openWulffBall hH x₀ hR,
    ENNReal.toReal_ofReal (mul_nonneg (unitWulffVolume_pos hH).le (pow_nonneg hR _))]

/-- On a space of positive dimension (`finrank ℝ E ≠ 0`), every dual-norm sphere
`{x | dualNorm H (x - x₀) = R}` has zero Lebesgue volume. -/
theorem volume_setOf_dualNorm_eq_zero {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (hn : finrank ℝ E ≠ 0) (x₀ : E) (R : ℝ) :
    (volume : Measure E) {x : E | HypersurfaceRigidity.dualNorm H (x - x₀) = R} = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  rcases lt_trichotomy R 0 with hneg | rfl | hpos
  · have hempty : {x : E | HypersurfaceRigidity.dualNorm H (x - x₀) = R} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ (hneg.trans_le (HypersurfaceRigidity.dualNorm_nonneg hH _)).ne' h
    rw [hempty, measure_empty]
  · have hset : {x : E | HypersurfaceRigidity.dualNorm H (x - x₀) = 0} = {x₀} := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff,
        (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH).map_eq_zero_iff, sub_eq_zero]
    rw [hset, measure_singleton]
  · rw [← frontier_openWulffBall hH x₀ hpos]
    exact (convex_openWulffBall hH x₀ R).addHaar_frontier volume

/-- For `finrank ℝ E ≠ 0` and `R ≥ 0`, the closed Wulff shape `wulffShape H x₀ R` has the same
Lebesgue volume as `openWulffBall H x₀ R`. -/
theorem volume_wulffShape {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (hn : finrank ℝ E ≠ 0) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure E) (HypersurfaceRigidity.wulffShape H x₀ R) =
      ENNReal.ofReal (unitWulffVolume H * R ^ finrank ℝ E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have hunion : HypersurfaceRigidity.wulffShape H x₀ R =
      openWulffBall H x₀ R ∪ {x : E | HypersurfaceRigidity.dualNorm H (x - x₀) = R} := by
    ext x
    simp [HypersurfaceRigidity.mem_wulffShape, mem_openWulffBall, le_iff_lt_or_eq]
  rw [hunion, measure_congr (union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.mpr (volume_setOf_dualNorm_eq_zero hH hn x₀ R))),
    volume_openWulffBall hH x₀ hR]

/-- The symmetrized Wulff radius `R_H(Ω)` of a subset `Ω ⊆ E`: `(volume.real Ω / unitWulffVolume H)`
raised to `(finrank ℝ E)⁻¹` when `finrank ℝ E ≠ 0`, and `0` in dimension `0`. -/
noncomputable def symmetrizedWulffRadius (H : E → ℝ) (Ω : Set E) : ℝ :=
  if finrank ℝ E = 0 then 0 else ((volume : Measure E).real Ω / unitWulffVolume H) ^
    (finrank ℝ E : ℝ)⁻¹

/-- Definitional unfolding of `PaperLib.AnisotropicBV.symmetrizedWulffRadius`. -/
theorem symmetrizedWulffRadius_def (H : E → ℝ) (Ω : Set E) :
    symmetrizedWulffRadius H Ω =
      if finrank ℝ E = 0 then 0 else ((volume : Measure E).real Ω / unitWulffVolume H) ^
        (finrank ℝ E : ℝ)⁻¹ := (rfl)

/-- The symmetrized Wulff ball `Ω* = openWulffBall H 0 (symmetrizedWulffRadius H Ω)` centered at the
origin with the same finite volume as `Ω` in positive dimension. -/
noncomputable def symmetrizedWulffBall (H : E → ℝ) (Ω : Set E) : Set E :=
  openWulffBall H 0 (symmetrizedWulffRadius H Ω)

/-- Definitional unfolding of `PaperLib.AnisotropicBV.symmetrizedWulffBall`. -/
theorem symmetrizedWulffBall_def (H : E → ℝ) (Ω : Set E) :
    symmetrizedWulffBall H Ω = openWulffBall H 0 (symmetrizedWulffRadius H Ω) := (rfl)

/-- The symmetrized Wulff radius is nonnegative for every anisotropic norm `H` and set `Ω`. -/
theorem symmetrizedWulffRadius_nonneg {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (Ω : Set E) : 0 ≤ symmetrizedWulffRadius H Ω := by
  rw [symmetrizedWulffRadius_def]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (div_nonneg measureReal_nonneg (unitWulffVolume_pos hH).le) _

/-- When `finrank ℝ E ≠ 0` and `0 < volume Ω < ∞`, `symmetrizedWulffRadius H Ω` is strictly
positive. -/
theorem symmetrizedWulffRadius_pos {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    {Ω : Set E} (hn : finrank ℝ E ≠ 0) (h0 : volume Ω ≠ 0) (htop : volume Ω ≠ ∞) :
    0 < symmetrizedWulffRadius H Ω := by
  rw [symmetrizedWulffRadius_def, ite_eq_right hn]
  exact Real.rpow_pos_of_pos
    (div_pos (ENNReal.toReal_pos h0 htop) (unitWulffVolume_pos hH)) _

/-- In positive dimension, for every subset `Ω ⊆ E`, the real Lebesgue volume of
`symmetrizedWulffBall H Ω` equals `(volume : Measure E).real Ω`. -/
theorem volume_real_symmetrizedWulffBall {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    {Ω : Set E} (hn : finrank ℝ E ≠ 0) :
    (volume : Measure E).real (symmetrizedWulffBall H Ω) = (volume : Measure E).real Ω := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have hκ : 0 < unitWulffVolume H := unitWulffVolume_pos hH
  have hnR : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [symmetrizedWulffBall_def, volume_real_openWulffBall hH 0 (symmetrizedWulffRadius_nonneg hH Ω),
    symmetrizedWulffRadius_def, ite_eq_right hn, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_nonneg measureReal_nonneg hκ.le), inv_mul_cancel₀ hnR, Real.rpow_one,
    mul_div_cancel₀ _ hκ.ne']

/-- In positive dimension, for every subset `Ω ⊆ E` of finite volume (`volume Ω ≠ ∞`), the Lebesgue
volume of `symmetrizedWulffBall H Ω` equals `volume Ω`. -/
theorem volume_symmetrizedWulffBall {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    {Ω : Set E} (hn : finrank ℝ E ≠ 0) (htop : volume Ω ≠ ∞) :
    volume (symmetrizedWulffBall H Ω) = volume Ω := by
  have hfin : volume (symmetrizedWulffBall H Ω) ≠ ∞ := by
    rw [symmetrizedWulffBall_def]
    exact (isBounded_openWulffBall hH 0 _).measure_lt_top.ne
  rw [← ofReal_measureReal hfin, ← ofReal_measureReal htop, volume_real_symmetrizedWulffBall hH hn]

/-- **Radial volume pushforward on open Wulff balls.** In dimension `n = finrank ℝ E ≠ 0`, the map
`x ↦ unitWulffVolume H * dualNorm H x ^ n` pushes Lebesgue measure restricted to
`openWulffBall H 0 R` (`R ≥ 0`) forward to one-dimensional Lebesgue measure restricted to
`Ioo 0 (unitWulffVolume H * R ^ n)`. -/
theorem measurePreserving_unitWulffVolume_mul_dualNorm_pow {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (hn : finrank ℝ E ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    MeasurePreserving
      (fun x : E ↦ unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E)
      ((volume : Measure E).restrict (openWulffBall H 0 R))
      ((volume : Measure ℝ).restrict (Ioo 0 (unitWulffVolume H * R ^ finrank ℝ E))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  set n := finrank ℝ E
  set κ := unitWulffVolume H
  have hκ : 0 < κ := unitWulffVolume_pos hH
  let Φ : E → ℝ := fun x ↦ κ * HypersurfaceRigidity.dualNorm H x ^ n
  have hΦ_meas : Measurable Φ :=
    measurable_const.mul
      ((HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH).continuous.measurable.pow_const n)
  refine ⟨hΦ_meas, ?_⟩
  have : IsFiniteMeasure ((volume : Measure E).restrict (openWulffBall H 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_openWulffBall hH 0 R).measure_lt_top⟩
  have : IsFiniteMeasure (Measure.map Φ ((volume : Measure E).restrict (openWulffBall H 0 R))) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hΦ_meas measurableSet_Iic,
    Measure.restrict_apply (hΦ_meas measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt a 0 with ha0 | hapos
  · have hIoo : Iic a ∩ Ioo 0 (κ * R ^ n) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _⟩; linarith
    rw [hIoo, measure_empty]
    refine measure_mono_null (t := {0}) (fun x ⟨hx1, _⟩ ↦ ?_) (measure_singleton 0)
    rw [mem_preimage, mem_Iic] at hx1
    have hnn : 0 ≤ HypersurfaceRigidity.dualNorm H x ^ n :=
      pow_nonneg (HypersurfaceRigidity.dualNorm_nonneg hH x) n
    have hzero : HypersurfaceRigidity.dualNorm H x ^ n = 0 := by nlinarith
    exact (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH).eq_zero_of_map_eq_zero
      ((pow_eq_zero_iff hn).mp hzero)
  · rcases le_or_gt (κ * R ^ n) a with haR | haR
    · have hIoo : Iic a ∩ Ioo 0 (κ * R ^ n) = Ioo 0 (κ * R ^ n) :=
        inter_eq_right.mpr fun t ht ↦ ht.2.le.trans haR
      have hpre : Φ ⁻¹' Iic a ∩ openWulffBall H 0 R = openWulffBall H 0 R := by
        refine inter_eq_right.mpr fun x hx ↦ ?_
        rw [mem_openWulffBall, sub_zero] at hx
        rw [mem_preimage, mem_Iic]
        have hpow : HypersurfaceRigidity.dualNorm H x ^ n ≤ R ^ n :=
          pow_le_pow_left₀ (HypersurfaceRigidity.dualNorm_nonneg hH x) hx.le n
        exact (mul_le_mul_of_nonneg_left hpow hκ.le).trans haR
      rw [hIoo, hpre, Real.volume_Ioo, sub_zero, volume_openWulffBall hH 0 hR]
    · set r : ℝ := (a / κ) ^ (n : ℝ)⁻¹
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hapos hκ) _
      have hr_pow : r ^ n = a / κ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hapos.le hκ.le),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
      have hκr : κ * r ^ n = a := by rw [hr_pow, mul_div_cancel₀ _ hκ.ne']
      have hr_lt_R : r < R := by
        by_contra hge
        have hle : R ^ n ≤ r ^ n := pow_le_pow_left₀ hR (not_lt.mp hge) n
        linarith [mul_le_mul_of_nonneg_left hle hκ.le]
      have hIoo : Iic a ∩ Ioo 0 (κ * R ^ n) = Ioc 0 a := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt haR⟩⟩
      have hpre : Φ ⁻¹' Iic a ∩ openWulffBall H 0 R = HypersurfaceRigidity.wulffShape H 0 r := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_openWulffBall,
          HypersurfaceRigidity.mem_wulffShape, sub_zero, Φ]
        have hd_nn : 0 ≤ HypersurfaceRigidity.dualNorm H x :=
          HypersurfaceRigidity.dualNorm_nonneg hH x
        have hiff : κ * HypersurfaceRigidity.dualNorm H x ^ n ≤ a ↔
            HypersurfaceRigidity.dualNorm H x ≤ r := by
          rw [← hκr, mul_le_mul_iff_right₀ hκ]
          exact pow_le_pow_iff_left₀ hd_nn hr_pos.le hn
        rw [hiff]
        exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, h1.trans_lt hr_lt_R⟩⟩
      rw [hIoo, hpre, Real.volume_Ioc, sub_zero, volume_wulffShape hH hn 0 hr_pos.le, hκr]

/-- **Radial volume pushforward on the symmetrized Wulff ball.** For `finrank ℝ E ≠ 0` and any
`Ω ⊆ E`, `x ↦ unitWulffVolume H * dualNorm H x ^ finrank ℝ E` pushes Lebesgue measure on
`symmetrizedWulffBall H Ω` forward to Lebesgue measure on `Ioo 0 (volume.real Ω)`. -/
theorem measurePreserving_symmetrizedWulffBall {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0) :
    MeasurePreserving
      (fun x : E ↦ unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E)
      ((volume : Measure E).restrict (symmetrizedWulffBall H Ω))
      ((volume : Measure ℝ).restrict (Ioo 0 ((volume : Measure E).real Ω))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have h1 := measurePreserving_unitWulffVolume_mul_dualNorm_pow hH hn
    (R := symmetrizedWulffRadius H Ω) (symmetrizedWulffRadius_nonneg hH Ω)
  have hvol : unitWulffVolume H * symmetrizedWulffRadius H Ω ^ finrank ℝ E =
      (volume : Measure E).real Ω := by
    rw [← volume_real_openWulffBall hH 0 (symmetrizedWulffRadius_nonneg hH Ω),
      ← symmetrizedWulffBall_def, volume_real_symmetrizedWulffBall hH hn]
  rwa [← symmetrizedWulffBall_def, hvol] at h1

end Volume

end WulffBalls

/-! ### 3. Rademacher eikonal identity -/

section Eikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Euler's homogeneous relation for an anisotropic norm.** At every point `ξ : E` where an
anisotropic norm `H` is Fréchet differentiable (`CompleteSpace E`), `⟪gradient H ξ, ξ⟫ = H ξ`. -/
theorem inner_gradient_self [CompleteSpace E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {ξ : E} (hdiff : DifferentiableAt ℝ H ξ) :
    ⟪gradient H ξ, ξ⟫ = H ξ := by
  have hg : HasFDerivAt H (fderiv ℝ H ξ) ((1 : ℝ) • ξ) := by simpa using hdiff.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ t • ξ) ξ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξ
  have hcomp : HasDerivAt (fun t : ℝ ↦ H (t • ξ)) ⟪gradient H ξ, ξ⟫ 1 := by
    have hc := HasFDerivAt.comp_hasDerivAt (1 : ℝ) hg hl
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hc
    exact hc
  have hlin : (fun t : ℝ ↦ H (t • ξ)) =ᶠ[𝓝 1] fun t : ℝ ↦ t * H ξ := by
    filter_upwards [Ioi_mem_nhds one_pos] with t (ht : 0 < t)
    exact hH.map_smul_of_nonneg ht.le ξ
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * H ξ) (H ξ) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (H ξ)
  exact hcomp.unique (hd2.congr_of_eventuallyEq hlin)

/-- **Eikonal identity for the gradient of an anisotropic norm.** At every nonzero point `ξ ≠ 0`
where an anisotropic norm `H` on a finite-dimensional real inner product space is Fréchet
differentiable, `dualNorm H (gradient H ξ) = 1`. -/
theorem dualNorm_gradient [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {ξ : E} (hξ : ξ ≠ 0)
    (hdiff : DifferentiableAt ℝ H ξ) :
    HypersurfaceRigidity.dualNorm H (gradient H ξ) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [HypersurfaceRigidity.dualNorm_def]
    refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH _) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have hg : HasFDerivAt H (fderiv ℝ H ξ) (ξ + (0 : ℝ) • v) := by simpa using hdiff.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
    have hd : HasDerivAt (fun t : ℝ ↦ H (ξ + t • v)) ⟪gradient H ξ, v⟫ 0 := by
      have hc := HasFDerivAt.comp_hasDerivAt 0 hg hl
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hc
      exact hc
    have hslope := hd.tendsto_slope_zero_right
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (H (ξ + t • v) - H ξ) ≤ H v := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsub : H (ξ + t • v) - H ξ ≤ t * H v := by
        linarith [hH.map_add_le ξ (t • v), hH.map_smul_of_nonneg ht.le v]
      calc t⁻¹ * (H (ξ + t • v) - H ξ) ≤ t⁻¹ * (t * H v) :=
            mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.le)
        _ = H v := inv_mul_cancel_left₀ ht.ne' _
    have hle_Hv : ⟪gradient H ξ, v⟫ ≤ H v :=
      le_of_tendsto hslope (hbound.mono fun t ht ↦ by simpa [smul_eq_mul] using ht)
    exact hle_Hv.trans hv
  · have hpos : 0 < H ξ := hH.pos_of_ne_zero hξ
    have heuler := inner_gradient_self hH hdiff
    have hcs := HypersurfaceRigidity.inner_le_dualNorm_mul hH (gradient H ξ) ξ
    nlinarith

/-- **Euler's homogeneous relation for the dual norm.** At every point `x : E` where `dualNorm H` is
Fréchet differentiable, `⟪gradient (dualNorm H) x, x⟫ = dualNorm H x`. -/
theorem inner_gradient_dualNorm_self [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {x : E}
    (hdiff : DifferentiableAt ℝ (HypersurfaceRigidity.dualNorm H) x) :
    ⟪gradient (HypersurfaceRigidity.dualNorm H) x, x⟫ = HypersurfaceRigidity.dualNorm H x :=
  inner_gradient_self (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH) hdiff

/-- **Pointwise eikonal identity for the dual norm.** At every `x ≠ 0` where `dualNorm H` is Fréchet
differentiable, `H (gradient (dualNorm H) x) = 1`. -/
theorem apply_gradient_dualNorm [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {x : E} (hx : x ≠ 0)
    (hdiff : DifferentiableAt ℝ (HypersurfaceRigidity.dualNorm H) x) :
    H (gradient (HypersurfaceRigidity.dualNorm H) x) = 1 := by
  rw [← dualNorm_dualNorm_apply hH]
  exact dualNorm_gradient (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH) hx hdiff

/-- **Cahn–Hoffman gradient inversion for the dual norm.** At every nonzero point `x ≠ 0` where
`dualNorm H` is Fréchet differentiable and `H` is Fréchet differentiable at
`gradient (dualNorm H) x`, `dualNorm H x • gradient H (gradient (dualNorm H) x) = x`. -/
theorem dualNorm_smul_gradient_gradient_dualNorm [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {x : E} (hx : x ≠ 0)
    (hdiff₀ : DifferentiableAt ℝ (HypersurfaceRigidity.dualNorm H) x)
    (hdiffH : DifferentiableAt ℝ H (gradient (HypersurfaceRigidity.dualNorm H) x)) :
    HypersurfaceRigidity.dualNorm H x •
      gradient H (gradient (HypersurfaceRigidity.dualNorm H) x) = x := by
  set v : E := gradient (HypersurfaceRigidity.dualNorm H) x
  set d : ℝ := HypersurfaceRigidity.dualNorm H x
  have hd_pos : 0 < d := (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH).pos_of_ne_zero hx
  let w : E := d⁻¹ • x
  have hHv : H v = 1 := apply_gradient_dualNorm hH hx hdiff₀
  have hwv : ⟪w, v⟫ = 1 := by
    rw [show w = d⁻¹ • x from rfl, real_inner_smul_left, real_inner_comm,
      inner_gradient_dualNorm_self hH hdiff₀, inv_mul_cancel₀ hd_pos.ne']
  have hdw : HypersurfaceRigidity.dualNorm H w = 1 := by
    rw [show w = d⁻¹ • x from rfl,
      HypersurfaceRigidity.dualNorm_smul_of_nonneg H (inv_nonneg.mpr hd_pos.le),
      inv_mul_cancel₀ hd_pos.ne']
  have hw_le (y : E) : ⟪w, y⟫ ≤ H y := by
    calc ⟪w, y⟫ ≤ HypersurfaceRigidity.dualNorm H w * H y :=
          HypersurfaceRigidity.inner_le_dualNorm_mul hH w y
      _ = H y := by rw [hdw, one_mul]
  have hle (u : E) : ⟪w, u⟫ ≤ ⟪gradient H v, u⟫ := by
    have hg : HasFDerivAt H (fderiv ℝ H v) (v + (0 : ℝ) • u) := by simpa using hdiffH.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ ↦ v + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
    have hd : HasDerivAt (fun t : ℝ ↦ H (v + t • u)) ⟪gradient H v, u⟫ 0 := by
      have hc := HasFDerivAt.comp_hasDerivAt 0 hg hl
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hc
      exact hc
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪w, u⟫ ≤ t⁻¹ * (H (v + t • u) - H v) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsub : t * ⟪w, u⟫ ≤ H (v + t • u) - H v := by
        have h1 := hw_le (v + t • u)
        rw [inner_add_right, real_inner_smul_right, hwv] at h1
        linarith [hHv]
      calc ⟪w, u⟫ = t⁻¹ * (t * ⟪w, u⟫) := (inv_mul_cancel_left₀ ht.ne' _).symm
        _ ≤ t⁻¹ * (H (v + t • u) - H v) :=
            mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.le)
    exact ge_of_tendsto hd.tendsto_slope_zero_right
      (hbound.mono fun t ht ↦ by simpa [smul_eq_mul] using ht)
  have heq_inner (u : E) : ⟪gradient H v, u⟫ = ⟪w, u⟫ := by
    refine le_antisymm ?_ (hle u)
    have hneg := hle (-u)
    rw [inner_neg_right, inner_neg_right] at hneg
    linarith
  have hgrad_eq : gradient H v = w := by
    refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    rw [inner_sub_left, heq_inner, sub_self]
  rw [hgrad_eq]
  exact smul_inv_smul₀ hd_pos.ne' x

/-- **Dual Cahn–Hoffman gradient inversion.** At every nonzero point `ξ ≠ 0` where `H` is Fréchet
differentiable and `dualNorm H` is Fréchet differentiable at `gradient H ξ`,
`H ξ • gradient (dualNorm H) (gradient H ξ) = ξ`. -/
theorem apply_smul_gradient_dualNorm_gradient [FiniteDimensional ℝ E] {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {ξ : E} (hξ : ξ ≠ 0)
    (hdiffH : DifferentiableAt ℝ H ξ)
    (hdiff₀ : DifferentiableAt ℝ (HypersurfaceRigidity.dualNorm H) (gradient H ξ)) :
    H ξ • gradient (HypersurfaceRigidity.dualNorm H) (gradient H ξ) = ξ := by
  have hdd := dualNorm_dualNorm hH
  have h := dualNorm_smul_gradient_gradient_dualNorm
    (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH) hξ
    (by rwa [hdd]) (by rwa [hdd])
  rwa [hdd] at h

/-- **Rademacher differentiability of the dual norm.** On a finite-dimensional real inner product
space, `dualNorm H` is Fréchet differentiable Lebesgue-almost everywhere. -/
theorem ae_differentiableAt_dualNorm [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ (HypersurfaceRigidity.dualNorm H) x := by
  obtain ⟨L, hL⟩ :=
    exists_lipschitzWith_of_isAnisotropicNorm (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH)
  exact hL.ae_differentiableAt

/-- **Almost-everywhere eikonal identity for the dual norm.** When `finrank ℝ E ≠ 0` and `H` is an
anisotropic norm on `E`, `H (gradient (dualNorm H) x) = 1` for Lebesgue-almost every `x ∈ E`. -/
theorem ae_apply_gradient_dualNorm_eq_one [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (hn : finrank ℝ E ≠ 0) :
    ∀ᵐ x ∂(volume : Measure E), H (gradient (HypersurfaceRigidity.dualNorm H) x) = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  filter_upwards [ae_differentiableAt_dualNorm hH, (volume : Measure E).ae_ne 0] with x hdiff hx
  exact apply_gradient_dualNorm hH hx hdiff

end Eikonal

/-! ### 4. Anisotropic Wulff decreasing and increasing symmetrizations -/

section AnisotropicSymmetrization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **anisotropic decreasing symmetrization** of `f : E → ℝ≥0∞` from `Ω ⊆ E` with respect to an
anisotropic norm `H`, evaluating the one-dimensional decreasing rearrangement of `f` under
`volume.restrict Ω` at the Wulff volume coordinate
`unitWulffVolume H * dualNorm H x ^ finrank ℝ E`. -/
noncomputable def anisotropicDecreasingSymmetrization (H : E → ℝ) (Ω : Set E) (f : E → ℝ≥0∞)
    (x : E) : ℝ≥0∞ :=
  ((volume : Measure E).restrict Ω).decreasingRearrangement f
    (unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E)

/-- Function-level definitional unfolding of
`PaperLib.AnisotropicBV.anisotropicDecreasingSymmetrization`. -/
theorem anisotropicDecreasingSymmetrization_def (H : E → ℝ) (Ω : Set E) (f : E → ℝ≥0∞) :
    anisotropicDecreasingSymmetrization H Ω f = fun x ↦
      ((volume : Measure E).restrict Ω).decreasingRearrangement f
        (unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E) := (rfl)

/-- Pointwise evaluation of `PaperLib.AnisotropicBV.anisotropicDecreasingSymmetrization`. -/
@[simp, grind =]
theorem anisotropicDecreasingSymmetrization_apply (H : E → ℝ) (Ω : Set E) (f : E → ℝ≥0∞) (x : E) :
    anisotropicDecreasingSymmetrization H Ω f x =
      ((volume : Measure E).restrict Ω).decreasingRearrangement f
        (unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E) := (rfl)

/-- The **anisotropic increasing symmetrization** of `f : E → ℝ≥0∞` from `Ω ⊆ E` with respect to an
anisotropic norm `H`, evaluating the one-dimensional increasing rearrangement of `f` under
`volume.restrict Ω` at `unitWulffVolume H * dualNorm H x ^ finrank ℝ E`. -/
noncomputable def anisotropicIncreasingSymmetrization (H : E → ℝ) (Ω : Set E) (f : E → ℝ≥0∞)
    (x : E) : ℝ≥0∞ :=
  ((volume : Measure E).restrict Ω).increasingRearrangement f
    (unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E)

/-- Function-level definitional unfolding of
`PaperLib.AnisotropicBV.anisotropicIncreasingSymmetrization`. -/
theorem anisotropicIncreasingSymmetrization_def (H : E → ℝ) (Ω : Set E) (f : E → ℝ≥0∞) :
    anisotropicIncreasingSymmetrization H Ω f = fun x ↦
      ((volume : Measure E).restrict Ω).increasingRearrangement f
        (unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E) := (rfl)

/-- Pointwise evaluation of `PaperLib.AnisotropicBV.anisotropicIncreasingSymmetrization`. -/
@[simp, grind =]
theorem anisotropicIncreasingSymmetrization_apply (H : E → ℝ) (Ω : Set E) (f : E → ℝ≥0∞) (x : E) :
    anisotropicIncreasingSymmetrization H Ω f x =
      ((volume : Measure E).restrict Ω).increasingRearrangement f
        (unitWulffVolume H * HypersurfaceRigidity.dualNorm H x ^ finrank ℝ E) := (rfl)

/-- Borel measurability of `anisotropicDecreasingSymmetrization` for any anisotropic norm `H` and
any function `f : E → ℝ≥0∞`. -/
theorem measurable_anisotropicDecreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (Ω : Set E) (f : E → ℝ≥0∞) :
    Measurable (anisotropicDecreasingSymmetrization H Ω f) :=
  (((volume : Measure E).restrict Ω).measurable_decreasingRearrangement f).comp
    (measurable_const.mul
      ((HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH).continuous.measurable.pow_const _))

/-- Borel measurability of `anisotropicIncreasingSymmetrization` for any anisotropic norm `H` and
any function `f : E → ℝ≥0∞`. -/
theorem measurable_anisotropicIncreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (Ω : Set E) (f : E → ℝ≥0∞) :
    Measurable (anisotropicIncreasingSymmetrization H Ω f) :=
  (((volume : Measure E).restrict Ω).measurable_increasingRearrangement f).comp
    (measurable_const.mul
      ((HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH).continuous.measurable.pow_const _))

/-- Almost-everywhere monotonicity of `anisotropicDecreasingSymmetrization`. -/
theorem anisotropicDecreasingSymmetrization_mono_ae {H : E → ℝ} {Ω : Set E} {f g : E → ℝ≥0∞}
    (h : f ≤ᵐ[(volume : Measure E).restrict Ω] g) :
    anisotropicDecreasingSymmetrization H Ω f ≤ anisotropicDecreasingSymmetrization H Ω g :=
  fun _ ↦ ((volume : Measure E).restrict Ω).decreasingRearrangement_mono_ae h _

/-- Almost-everywhere monotonicity of `anisotropicIncreasingSymmetrization`. -/
theorem anisotropicIncreasingSymmetrization_mono_ae {H : E → ℝ} {Ω : Set E} {f g : E → ℝ≥0∞}
    (h : f ≤ᵐ[(volume : Measure E).restrict Ω] g) :
    anisotropicIncreasingSymmetrization H Ω f ≤ anisotropicIncreasingSymmetrization H Ω g :=
  fun _ ↦ ((volume : Measure E).restrict Ω).increasingRearrangement_mono_ae h _

/-- Almost-everywhere congruence of `anisotropicDecreasingSymmetrization` on `Ω`. -/
theorem anisotropicDecreasingSymmetrization_congr_ae {H : E → ℝ} {Ω : Set E} {f g : E → ℝ≥0∞}
    (h : f =ᵐ[(volume : Measure E).restrict Ω] g) :
    anisotropicDecreasingSymmetrization H Ω f = anisotropicDecreasingSymmetrization H Ω g := by
  rw [anisotropicDecreasingSymmetrization_def, anisotropicDecreasingSymmetrization_def,
    ((volume : Measure E).restrict Ω).decreasingRearrangement_congr_ae h]

/-- Almost-everywhere congruence of `anisotropicIncreasingSymmetrization` on `Ω`. -/
theorem anisotropicIncreasingSymmetrization_congr_ae {H : E → ℝ} {Ω : Set E} {f g : E → ℝ≥0∞}
    (h : f =ᵐ[(volume : Measure E).restrict Ω] g) :
    anisotropicIncreasingSymmetrization H Ω f = anisotropicIncreasingSymmetrization H Ω g := by
  rw [anisotropicIncreasingSymmetrization_def, anisotropicIncreasingSymmetrization_def,
    ((volume : Measure E).restrict Ω).increasingRearrangement_congr_ae h]

/-- In positive dimension, for any finite-volume set `Ω ⊆ E`, `symmetrizedWulffBall` for the
Euclidean norm coincides with `MeasureTheory.symmetrizedBall volume Ω`. -/
theorem symmetrizedWulffBall_norm {Ω : Set E} (hn : finrank ℝ E ≠ 0) (hΩ : volume Ω ≠ ∞) :
    symmetrizedWulffBall (norm : E → ℝ) Ω =
      MeasureTheory.symmetrizedBall (volume : Measure E) Ω := by
  have hvol : (volume : Measure E) (ball (0 : E) (symmetrizedWulffRadius (norm : E → ℝ) Ω)) =
      volume Ω := by
    rw [← openWulffBall_norm, ← symmetrizedWulffBall_def]
    exact volume_symmetrizedWulffBall HypersurfaceRigidity.isAnisotropicNorm_norm hn hΩ
  rw [symmetrizedWulffBall_def, openWulffBall_norm,
    MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq (volume : Measure E) hvol]

/-- For the Euclidean norm on a nontrivial space and a null-measurable set `Ω`,
`anisotropicDecreasingSymmetrization` coincides everywhere with
`MeasureTheory.symmDecreasingRearr`. -/
theorem anisotropicDecreasingSymmetrization_norm_eq_symmDecreasingRearr [Nontrivial E] {Ω : Set E}
    (hΩ : NullMeasurableSet Ω (volume : Measure E)) (f : E → ℝ≥0∞) (x : E) :
    anisotropicDecreasingSymmetrization (norm : E → ℝ) Ω f x =
      MeasureTheory.symmDecreasingRearr (volume : Measure E) Ω f x := by
  have hball_fin : (volume : Measure E) (ball (0 : E) ‖x‖) ≠ ∞ :=
    isBounded_ball.measure_lt_top.ne
  rw [(volume : Measure E).symmDecreasingRearr_eq_decreasingRearrangement hΩ f hball_fin,
    anisotropicDecreasingSymmetrization_apply, HypersurfaceRigidity.dualNorm_norm]
  congr 1
  rw [← Measure.real_def, ← openWulffBall_norm]
  exact (volume_real_openWulffBall HypersurfaceRigidity.isAnisotropicNorm_norm 0
    (norm_nonneg x)).symm

/-- For the Euclidean norm in positive dimension, on `symmetrizedWulffBall (norm : E → ℝ) Ω` for any
finite-volume `Ω`, `anisotropicIncreasingSymmetrization` coincides with
`MeasureTheory.symmIncreasingRearr`. -/
theorem anisotropicIncreasingSymmetrization_norm_eq_symmIncreasingRearr {Ω : Set E}
    (hn : finrank ℝ E ≠ 0) (hΩ : volume Ω ≠ ∞) (f : E → ℝ≥0∞) {x : E}
    (hx : x ∈ symmetrizedWulffBall (norm : E → ℝ) Ω) :
    anisotropicIncreasingSymmetrization (norm : E → ℝ) Ω f x =
      MeasureTheory.symmIncreasingRearr (volume : Measure E) Ω f x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have hx' : x ∈ MeasureTheory.symmetrizedBall (volume : Measure E) Ω := by
    rwa [← symmetrizedWulffBall_norm hn hΩ]
  rw [(volume : Measure E).symmIncreasingRearr_eq_increasingRearrangement hΩ f hx',
    anisotropicIncreasingSymmetrization_apply, HypersurfaceRigidity.dualNorm_norm]
  congr 1
  rw [← Measure.real_def, ← openWulffBall_norm]
  exact (volume_real_openWulffBall HypersurfaceRigidity.isAnisotropicNorm_norm 0
    (norm_nonneg x)).symm

private lemma decreasingRearrangement_restrict_of_ge_volume_real {Ω : Set E} (hΩ : volume Ω ≠ ∞)
    (f : E → ℝ≥0∞) {s : ℝ} (hs : (volume : Measure E).real Ω ≤ s) :
    ((volume : Measure E).restrict Ω).decreasingRearrangement f s = 0 := by
  refine nonpos_iff_eq_zero.mp ((((volume : Measure E).restrict Ω).decreasingRearrangement_le_iff
    (f := f) (s := s) (c := 0)).mpr ?_)
  calc ((volume : Measure E).restrict Ω) {y | 0 < f y}
      ≤ ((volume : Measure E).restrict Ω) univ := measure_mono (subset_univ _)
    _ = ENNReal.ofReal ((volume : Measure E).real Ω) := by
        rw [Measure.restrict_apply_univ, ofReal_measureReal hΩ]
    _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hs

private lemma equimeasurable_decreasingRearrangement_Ioo_volume_real {Ω : Set E}
    (hΩ : volume Ω ≠ ∞) (f : E → ℝ≥0∞) :
    MeasureTheory.Equimeasurable (((volume : Measure E).restrict Ω).decreasingRearrangement f)
      ((volume : Measure ℝ).restrict (Ioo 0 ((volume : Measure E).real Ω)))
      f ((volume : Measure E).restrict Ω) := by
  set μ' := (volume : Measure E).restrict Ω
  set M := (volume : Measure E).real Ω
  refine MeasureTheory.equimeasurable_iff.mpr fun c ↦ ?_
  have hmeas : MeasurableSet {u | c < μ'.decreasingRearrangement f u} :=
    measurableSet_lt measurable_const (μ'.measurable_decreasingRearrangement f)
  have htrunc : {u | c < μ'.decreasingRearrangement f u} ∩ Ioo 0 M =
      {u | c < μ'.decreasingRearrangement f u} ∩ Ioi 0 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioi]
    refine ⟨fun ⟨hc, h0, _⟩ ↦ ⟨hc, h0⟩, fun ⟨hc, h0⟩ ↦ ⟨hc, h0, ?_⟩⟩
    by_contra hge
    push Not at hge
    rw [decreasingRearrangement_restrict_of_ge_volume_real hΩ f hge] at hc
    exact not_lt_zero hc
  rw [Measure.restrict_apply hmeas, htrunc, ← Measure.restrict_apply hmeas,
    μ'.volume_restrict_setOf_lt_decreasingRearrangement]

/-- **Equimeasurability of the anisotropic decreasing symmetrization.** In positive dimension, for
every finite-volume subset `Ω ⊆ E` and every `f : E → ℝ≥0∞`, `anisotropicDecreasingSymmetrization`
on `symmetrizedWulffBall H Ω` is equimeasurable with `f` on `Ω`. -/
theorem equimeasurable_anisotropicDecreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) (f : E → ℝ≥0∞) :
    MeasureTheory.Equimeasurable (anisotropicDecreasingSymmetrization H Ω f)
      ((volume : Measure E).restrict (symmetrizedWulffBall H Ω))
      f ((volume : Measure E).restrict Ω) :=
  ((measurePreserving_symmetrizedWulffBall hH hn).equimeasurable_comp
    (((volume : Measure E).restrict Ω).measurable_decreasingRearrangement f).aemeasurable).trans
    (equimeasurable_decreasingRearrangement_Ioo_volume_real hΩ f)

/-- **Equimeasurability of the anisotropic increasing symmetrization.** In positive dimension, for
every finite-volume subset `Ω ⊆ E` and every `f : E → ℝ≥0∞`, `anisotropicIncreasingSymmetrization`
on `symmetrizedWulffBall H Ω` is equimeasurable with `f` on `Ω`. -/
theorem equimeasurable_anisotropicIncreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) (f : E → ℝ≥0∞) :
    MeasureTheory.Equimeasurable (anisotropicIncreasingSymmetrization H Ω f)
      ((volume : Measure E).restrict (symmetrizedWulffBall H Ω))
      f ((volume : Measure E).restrict Ω) := by
  have hμ' : ((volume : Measure E).restrict Ω) univ ≠ ∞ := by rwa [Measure.restrict_apply_univ]
  have heq : (((volume : Measure E).restrict Ω) univ).toReal = (volume : Measure E).real Ω := by
    rw [Measure.restrict_apply_univ, Measure.real_def]
  have hinc := ((volume : Measure E).restrict Ω).equimeasurable_increasingRearrangement hμ' f
  rw [heq] at hinc
  exact ((measurePreserving_symmetrizedWulffBall hH hn).equimeasurable_comp
    (((volume : Measure E).restrict Ω).measurable_increasingRearrangement f).aemeasurable).trans
    hinc

/-- Lower integral preservation on `symmetrizedWulffBall H Ω` for
`anisotropicDecreasingSymmetrization`. -/
theorem lintegral_anisotropicDecreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω)) :
    ∫⁻ x in symmetrizedWulffBall H Ω, anisotropicDecreasingSymmetrization H Ω f x =
      ∫⁻ x in Ω, f x :=
  (equimeasurable_anisotropicDecreasingSymmetrization hH hn hΩ f).lintegral_eq
    (measurable_anisotropicDecreasingSymmetrization hH Ω f).aemeasurable hf

/-- Lower integral preservation on `symmetrizedWulffBall H Ω` for
`anisotropicIncreasingSymmetrization`. -/
theorem lintegral_anisotropicIncreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω)) :
    ∫⁻ x in symmetrizedWulffBall H Ω, anisotropicIncreasingSymmetrization H Ω f x =
      ∫⁻ x in Ω, f x :=
  (equimeasurable_anisotropicIncreasingSymmetrization hH hn hΩ f).lintegral_eq
    (measurable_anisotropicIncreasingSymmetrization hH Ω f).aemeasurable hf

/-- `Lᵖ` seminorm (`eLpNorm`) preservation for `anisotropicDecreasingSymmetrization` across all
`p ∈ [0, ∞]`. -/
theorem eLpNorm_anisotropicDecreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω)) (p : ℝ≥0∞) :
    eLpNorm (anisotropicDecreasingSymmetrization H Ω f) p
      ((volume : Measure E).restrict (symmetrizedWulffBall H Ω)) =
      eLpNorm f p ((volume : Measure E).restrict Ω) :=
  (equimeasurable_anisotropicDecreasingSymmetrization hH hn hΩ f).eLpNorm_eq
    (measurable_anisotropicDecreasingSymmetrization hH Ω f).aemeasurable hf p

/-- `Lᵖ` seminorm (`eLpNorm`) preservation for `anisotropicIncreasingSymmetrization` across all
`p ∈ [0, ∞]`. -/
theorem eLpNorm_anisotropicIncreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω)) (p : ℝ≥0∞) :
    eLpNorm (anisotropicIncreasingSymmetrization H Ω f) p
      ((volume : Measure E).restrict (symmetrizedWulffBall H Ω)) =
      eLpNorm f p ((volume : Measure E).restrict Ω) :=
  (equimeasurable_anisotropicIncreasingSymmetrization hH hn hΩ f).eLpNorm_eq
    (measurable_anisotropicIncreasingSymmetrization hH Ω f).aemeasurable hf p

/-- Cavalieri invariance of `∫⁻ Φ ∘ f` under `anisotropicDecreasingSymmetrization` for any
measurable `Φ : ℝ≥0∞ → ℝ≥0∞`. -/
theorem lintegral_comp_anisotropicDecreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω))
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x in symmetrizedWulffBall H Ω, Φ (anisotropicDecreasingSymmetrization H Ω f x) =
      ∫⁻ x in Ω, Φ (f x) := by
  have huniv : ((volume : Measure E).restrict (symmetrizedWulffBall H Ω)) univ =
      ((volume : Measure E).restrict Ω) univ := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      volume_symmetrizedWulffBall hH hn hΩ]
  exact (equimeasurable_anisotropicDecreasingSymmetrization hH hn hΩ
    f).lintegral_comp_eq_of_measure_univ_eq huniv
    (huniv.trans_ne (by rwa [Measure.restrict_apply_univ]))
    (measurable_anisotropicDecreasingSymmetrization hH Ω f).aemeasurable hf hΦ

/-- Cavalieri invariance of `∫⁻ Φ ∘ f` under `anisotropicIncreasingSymmetrization` for any
measurable `Φ : ℝ≥0∞ → ℝ≥0∞`. -/
theorem lintegral_comp_anisotropicIncreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω))
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x in symmetrizedWulffBall H Ω, Φ (anisotropicIncreasingSymmetrization H Ω f x) =
      ∫⁻ x in Ω, Φ (f x) := by
  have huniv : ((volume : Measure E).restrict (symmetrizedWulffBall H Ω)) univ =
      ((volume : Measure E).restrict Ω) univ := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      volume_symmetrizedWulffBall hH hn hΩ]
  exact (equimeasurable_anisotropicIncreasingSymmetrization hH hn hΩ
    f).lintegral_comp_eq_of_measure_univ_eq huniv
    (huniv.trans_ne (by rwa [Measure.restrict_apply_univ]))
    (measurable_anisotropicIncreasingSymmetrization hH Ω f).aemeasurable hf hΦ

/-- **One-dimensional radial reduction of the decreasing–decreasing product integral.** In positive
dimension, integrating the product of two anisotropic decreasing symmetrizations over
`symmetrizedWulffBall H Ω` equals the one-dimensional integral over `Ioo 0 (volume.real Ω)` of the
product of their decreasing rearrangements. -/
theorem setLIntegral_anisotropicDecreasing_mul_decreasing_eq {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (f g : E → ℝ≥0∞) :
    ∫⁻ x in symmetrizedWulffBall H Ω,
        anisotropicDecreasingSymmetrization H Ω f x *
          anisotropicDecreasingSymmetrization H Ω g x =
      ∫⁻ s in Ioo 0 ((volume : Measure E).real Ω),
        ((volume : Measure E).restrict Ω).decreasingRearrangement f s *
          ((volume : Measure E).restrict Ω).decreasingRearrangement g s := by
  have hmp := measurePreserving_symmetrizedWulffBall hH (Ω := Ω) hn
  have hmeas : Measurable fun s : ℝ ↦
      ((volume : Measure E).restrict Ω).decreasingRearrangement f s *
        ((volume : Measure E).restrict Ω).decreasingRearrangement g s :=
    (((volume : Measure E).restrict Ω).measurable_decreasingRearrangement f).mul
      (((volume : Measure E).restrict Ω).measurable_decreasingRearrangement g)
  simpa only [Function.comp_def, anisotropicDecreasingSymmetrization_apply] using
    hmp.lintegral_comp hmeas

/-- **One-dimensional radial reduction of the decreasing–increasing product integral.** In positive
dimension, integrating `anisotropicDecreasingSymmetrization H Ω f *
anisotropicIncreasingSymmetrization H Ω g` over `symmetrizedWulffBall H Ω` equals the
one-dimensional integral over `Ioo 0 (volume.real Ω)` of `f* s * g_* s`. -/
theorem setLIntegral_anisotropicDecreasing_mul_increasing_eq {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (f g : E → ℝ≥0∞) :
    ∫⁻ x in symmetrizedWulffBall H Ω,
        anisotropicDecreasingSymmetrization H Ω f x *
          anisotropicIncreasingSymmetrization H Ω g x =
      ∫⁻ s in Ioo 0 ((volume : Measure E).real Ω),
        ((volume : Measure E).restrict Ω).decreasingRearrangement f s *
          ((volume : Measure E).restrict Ω).increasingRearrangement g s := by
  have hmp := measurePreserving_symmetrizedWulffBall hH (Ω := Ω) hn
  have hmeas : Measurable fun s : ℝ ↦
      ((volume : Measure E).restrict Ω).decreasingRearrangement f s *
        ((volume : Measure E).restrict Ω).increasingRearrangement g s :=
    (((volume : Measure E).restrict Ω).measurable_decreasingRearrangement f).mul
      (((volume : Measure E).restrict Ω).measurable_increasingRearrangement g)
  simpa only [Function.comp_def, anisotropicDecreasingSymmetrization_apply,
    anisotropicIncreasingSymmetrization_apply] using hmp.lintegral_comp hmeas

/-- **Anisotropic Hardy–Littlewood rearrangement inequality.** In positive dimension, for any
finite-volume subset `Ω ⊆ E` and any `(volume.restrict Ω)`-almost everywhere measurable functions
`f, g : E → ℝ≥0∞`, replacing `f` and `g` by their anisotropic decreasing symmetrizations on
`symmetrizedWulffBall H Ω` does not decrease the product lower integral. -/
theorem setLIntegral_mul_le_setLIntegral_anisotropicDecreasingSymmetrization {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω))
    (hg : AEMeasurable g ((volume : Measure E).restrict Ω)) :
    ∫⁻ x in Ω, f x * g x ≤
      ∫⁻ x in symmetrizedWulffBall H Ω,
        anisotropicDecreasingSymmetrization H Ω f x *
          anisotropicDecreasingSymmetrization H Ω g x := by
  set μ' := (volume : Measure E).restrict Ω
  set M := (volume : Measure E).real Ω
  let P : ℝ → ℝ≥0∞ := fun s ↦ μ'.decreasingRearrangement f s * μ'.decreasingRearrangement g s
  have hind : EqOn P ((Ioo (0 : ℝ) M).indicator P) (Ioi 0) := fun s (hs : 0 < s) ↦ by
    by_cases hsM : s < M
    · exact (indicator_of_mem (s := Ioo (0 : ℝ) M) ⟨hs, hsM⟩ P).symm
    · rw [indicator_of_notMem (s := Ioo (0 : ℝ) M) (fun h ↦ hsM h.2)]
      dsimp only [P, μ']
      rw [decreasingRearrangement_restrict_of_ge_volume_real hΩ f (not_lt.mp hsM), zero_mul]
  calc ∫⁻ x in Ω, f x * g x
      ≤ ∫⁻ s in Ioi 0, P s :=
        MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul hf hg
    _ = ∫⁻ s in Ioo 0 M, P s := by
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr Ioo_subset_Ioi_self]
    _ = ∫⁻ x in symmetrizedWulffBall H Ω,
          anisotropicDecreasingSymmetrization H Ω f x *
            anisotropicDecreasingSymmetrization H Ω g x :=
        (setLIntegral_anisotropicDecreasing_mul_decreasing_eq hH hn f g).symm

/-- **Lower anisotropic Hardy–Littlewood rearrangement inequality.** In positive dimension, for any
finite-volume subset `Ω ⊆ E` and any `(volume.restrict Ω)`-almost everywhere measurable functions
`f, g : E → ℝ≥0∞`, pairing `anisotropicDecreasingSymmetrization H Ω f` with
`anisotropicIncreasingSymmetrization H Ω g` on `symmetrizedWulffBall H Ω` bounds `∫⁻ x in Ω, f * g`
from below. -/
theorem setLIntegral_anisotropicDecreasing_mul_increasing_le {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set E} (hn : finrank ℝ E ≠ 0)
    (hΩ : volume Ω ≠ ∞) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).restrict Ω))
    (hg : AEMeasurable g ((volume : Measure E).restrict Ω)) :
    ∫⁻ x in symmetrizedWulffBall H Ω,
        anisotropicDecreasingSymmetrization H Ω f x *
          anisotropicIncreasingSymmetrization H Ω g x ≤
      ∫⁻ x in Ω, f x * g x := by
  set μ' := (volume : Measure E).restrict Ω
  set M := (volume : Measure E).real Ω
  have hμ' : μ' univ ≠ ∞ := by rwa [Measure.restrict_apply_univ]
  rw [setLIntegral_anisotropicDecreasing_mul_increasing_eq hH hn f g,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter
      ((volume : Measure ℝ).restrict (Ioo 0 M))
      (μ'.measurable_decreasingRearrangement f).aemeasurable
      (μ'.measurable_increasingRearrangement g).aemeasurable,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ' hf hg]
  refine lintegral_mono fun b ↦ lintegral_mono fun a ↦ ?_
  let a' : ℝ≥0∞ := ENNReal.ofReal a
  let b' : ℝ≥0∞ := ENNReal.ofReal b
  set A := μ' {y | a' < f y}
  set B := μ' {y | b' < g y}
  set C := μ' ({y | a' < f y} ∩ {y | b' < g y})
  set U := μ' ({y | a' < f y} ∪ {y | b' < g y})
  have hle_univ (S : Set E) : μ' S ≤ volume Ω :=
    (measure_mono (subset_univ S)).trans_eq (Measure.restrict_apply_univ Ω)
  have hA_fin : A ≠ ∞ := ne_top_of_le_ne_top hΩ (hle_univ _)
  have hB_fin : B ≠ ∞ := ne_top_of_le_ne_top hΩ (hle_univ _)
  have hC_fin : C ≠ ∞ := ne_top_of_le_ne_top hΩ (hle_univ _)
  have hU_fin : U ≠ ∞ := ne_top_of_le_ne_top hΩ (hle_univ _)
  have hmeas_inter : MeasurableSet
      ({s | a' < μ'.decreasingRearrangement f s} ∩ {s | b' < μ'.increasingRearrangement g s}) :=
    (measurableSet_lt measurable_const (μ'.measurable_decreasingRearrangement f)).inter
      (measurableSet_lt measurable_const (μ'.measurable_increasingRearrangement g))
  have hsub : ({s | a' < μ'.decreasingRearrangement f s} ∩
      {s | b' < μ'.increasingRearrangement g s}) ∩ Ioo 0 M ⊆
        Ioo (M - B.toReal) A.toReal := by
    rintro s ⟨⟨ha, hb⟩, hs0, hsM⟩
    rw [mem_ofPred_eq, Measure.lt_decreasingRearrangement_iff] at ha
    rw [mem_ofPred_eq, μ'.lt_increasingRearrangement_iff hμ', Measure.restrict_apply_univ,
      ← ofReal_measureReal hΩ, ← ENNReal.ofReal_sub M hs0.le] at hb
    have hsA : s < A.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hs0.le hA_fin).mp ha
    have hsB : M - s < B.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hsM.le) hB_fin).mp hb
    exact ⟨by linarith, hsA⟩
  have hadd_real : U.toReal + C.toReal = A.toReal + B.toReal := by
    have hadd : U + C = A + B :=
      measure_union_add_inter₀ {y | a' < f y} (hg.nullMeasurable measurableSet_Ioi)
    rw [← ENNReal.toReal_add hU_fin hC_fin, hadd, ENNReal.toReal_add hA_fin hB_fin]
  have hU_le_M : U.toReal ≤ M := ENNReal.toReal_mono hΩ (hle_univ _)
  calc ((volume : Measure ℝ).restrict (Ioo 0 M))
        ({s | a' < μ'.decreasingRearrangement f s} ∩ {s | b' < μ'.increasingRearrangement g s})
      = volume (({s | a' < μ'.decreasingRearrangement f s} ∩
          {s | b' < μ'.increasingRearrangement g s}) ∩ Ioo 0 M) :=
        Measure.restrict_apply hmeas_inter
    _ ≤ volume (Ioo (M - B.toReal) A.toReal) := measure_mono hsub
    _ = ENNReal.ofReal (A.toReal - (M - B.toReal)) := Real.volume_Ioo
    _ ≤ ENNReal.ofReal C.toReal := ENNReal.ofReal_le_ofReal (by linarith)
    _ = C := ENNReal.ofReal_toReal hC_fin

end AnisotropicSymmetrization

end PaperLib.AnisotropicBV
