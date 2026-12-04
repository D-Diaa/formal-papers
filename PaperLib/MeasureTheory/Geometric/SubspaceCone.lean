module

public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Open and Closed Cones Around Linear Subspaces

Open and closed metric-algebraic cones around a linear subspace $V \le E$ centered at $z \in E$
with aperture angle $s \in \mathbb{R}$, together with scaling invariance, Bouligand tangent-cone
containment, Hilbert-space orthogonal-projection characterizations, closure and non-containment
theorems, and planar witnesses on $\mathbb{R}^2$:

1. **Metric definitions and basic properties (`MeasureTheory.openCone`,
   `MeasureTheory.closedCone`)**:
   definitional unfolding, membership characterizations, containment of `openCone` in
   `closedCone`, vertex and subspace inclusions, degeneration around `⊥`, openness, closedness,
   Borel measurability, monotonicity in angle and subspace, and translation invariance.
2. **Scaling invariance and Bouligand tangent cones**:
   homogeneity of `infDist` to a linear subspace, nonzero scaling invariance of centered cones,
   and Bouligand tangent-cone inclusion `tangentConeAt_subset_closedCone` from local cone bounds.
3. **Inner-product projection characterizations, closure, and non-containment**:
   public distance identity `norm_orth_starProjection_eq_infDist`, orthogonal-projection, cosine,
   and tangent characterizations of `openCone` and `closedCone`, closure identity
   `closure_openCone_eq_closedCone` for `0 < s ≤ π / 2` and `1 ≤ finrank ℝ V`, and
   non-containment of half-spaces and strictly higher-dimensional subspaces
   (`not_halfSpace_subset_closedCone`, `not_submodule_subset_closedCone_of_finrank_lt'`,
   `not_submodule_subset_closedCone_of_finrank_lt`).
4. **Planar witnesses and sharpness (`EuclideanSpace ℝ (Fin 2)`)**:
   public horizontal axis `planarConeAxis` with dimension, membership, and projection API, plus
   explicit interior, boundary, exterior, and half-plane sharpness witnesses.

## Main declarations

- `MeasureTheory.openCone`, `MeasureTheory.closedCone`, `MeasureTheory.openCone_def`,
  `MeasureTheory.closedCone_def`, `MeasureTheory.mem_openCone_iff`,
  `MeasureTheory.mem_closedCone_iff`
- `MeasureTheory.isOpen_openCone`, `MeasureTheory.isClosed_closedCone`,
  `MeasureTheory.measurableSet_openCone`, `MeasureTheory.measurableSet_closedCone`,
  `MeasureTheory.closedCone_mono`, `MeasureTheory.openCone_mono`,
  `MeasureTheory.closedCone_mono_submodule`, `MeasureTheory.openCone_mono_submodule`
- `MeasureTheory.smul_mem_closedCone`, `MeasureTheory.smul_mem_closedCone_iff`,
  `MeasureTheory.smul_mem_openCone_iff`, `MeasureTheory.tangentConeAt_subset_closedCone`,
  `MeasureTheory.subset_closedCone_of_tangentConeAt`
- `MeasureTheory.norm_orth_starProjection_eq_infDist`,
  `MeasureTheory.mem_closedCone_iff_norm_starProjection`,
  `MeasureTheory.mem_openCone_iff_norm_starProjection`,
  `MeasureTheory.mem_closedCone_iff_cos_le_norm_starProjection`,
  `MeasureTheory.mem_openCone_iff_cos_lt_norm_starProjection`,
  `MeasureTheory.mem_closedCone_iff_norm_starProjection_le_tan`,
  `MeasureTheory.mem_openCone_iff_norm_starProjection_lt_tan`,
  `MeasureTheory.closure_openCone_eq_closedCone`, `MeasureTheory.not_halfSpace_subset_closedCone`,
  `MeasureTheory.not_submodule_subset_closedCone_of_finrank_lt'`,
  `MeasureTheory.not_submodule_subset_closedCone_of_finrank_lt`
- `MeasureTheory.planarConeAxis`, `MeasureTheory.planarConeAxis_def`,
  `MeasureTheory.finrank_planarConeAxis`, `MeasureTheory.mem_planarConeAxis_iff`,
  `MeasureTheory.starProjection_planarConeAxis`,
  `MeasureTheory.starProjection_orth_planarConeAxis`,
  `MeasureTheory.mem_openCone_planar_witness`,
  `MeasureTheory.mem_closedCone_and_notMem_openCone_planar_witness`,
  `MeasureTheory.notMem_closedCone_planar_witness`,
  `MeasureTheory.planarHalfPlane_not_subset_closedCone_sharpness`
-/

public section

open Filter Function Metric Module Set Topology
open scoped InnerProductSpace

namespace MeasureTheory

section ConeDefs

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Open cone around a linear subspace `V` centered at `z` with aperture angle `s`:
`openCone z V s = {y | infDist (y - z) (V : Set E) < Real.sin s * dist y z}`. -/
def openCone (z : E) (V : Submodule ℝ E) (s : ℝ) : Set E :=
  {y | infDist (y - z) (V : Set E) < Real.sin s * dist y z}

/-- Closed cone around a linear subspace `V` centered at `z` with aperture angle `s`:
`closedCone z V s = {y | infDist (y - z) (V : Set E) ≤ Real.sin s * dist y z}`. -/
def closedCone (z : E) (V : Submodule ℝ E) (s : ℝ) : Set E :=
  {y | infDist (y - z) (V : Set E) ≤ Real.sin s * dist y z}

/-- Definitional unfolding of `MeasureTheory.openCone`. -/
theorem openCone_def (z : E) (V : Submodule ℝ E) (s : ℝ) :
    openCone z V s = {y | infDist (y - z) (V : Set E) < Real.sin s * dist y z} := by rfl

/-- Definitional unfolding of `MeasureTheory.closedCone`. -/
theorem closedCone_def (z : E) (V : Submodule ℝ E) (s : ℝ) :
    closedCone z V s = {y | infDist (y - z) (V : Set E) ≤ Real.sin s * dist y z} := by rfl

/-- Membership characterization for `MeasureTheory.openCone`. -/
@[simp, grind =]
theorem mem_openCone_iff {z y : E} {V : Submodule ℝ E} {s : ℝ} :
    y ∈ openCone z V s ↔ infDist (y - z) (V : Set E) < Real.sin s * dist y z := Iff.rfl

/-- Membership characterization for `MeasureTheory.closedCone`. -/
@[simp, grind =]
theorem mem_closedCone_iff {z y : E} {V : Submodule ℝ E} {s : ℝ} :
    y ∈ closedCone z V s ↔ infDist (y - z) (V : Set E) ≤ Real.sin s * dist y z := Iff.rfl

/-- The vertex `z` always lies in `closedCone z V s`. -/
theorem self_mem_closedCone (z : E) (V : Submodule ℝ E) (s : ℝ) :
    z ∈ closedCone z V s := by
  simp [mem_closedCone_iff, infDist_zero_of_mem V.zero_mem]

/-- The vertex `z` never lies in `openCone z V s`. -/
theorem notMem_openCone_self (z : E) (V : Submodule ℝ E) (s : ℝ) :
    z ∉ openCone z V s := by
  simp [mem_openCone_iff, infDist_zero_of_mem V.zero_mem]

/-- Every open cone is contained in the corresponding closed cone. -/
theorem openCone_subset_closedCone (z : E) (V : Submodule ℝ E) (s : ℝ) :
    openCone z V s ⊆ closedCone z V s :=
  fun _ hy ↦ le_of_lt (mem_openCone_iff.mp hy)

/-- Every point `y` with `y - z ∈ V` lies in `closedCone z V s` whenever `0 ≤ Real.sin s`. -/
theorem mem_closedCone_of_sub_mem {z y : E} {V : Submodule ℝ E} {s : ℝ}
    (hy : y - z ∈ V) (hs : 0 ≤ Real.sin s) : y ∈ closedCone z V s := by
  rw [mem_closedCone_iff, infDist_zero_of_mem hy]
  exact mul_nonneg hs dist_nonneg

/-- Every subspace `V` lies in `closedCone 0 V s` whenever `0 ≤ Real.sin s`. -/
theorem submodule_subset_closedCone {V : Submodule ℝ E} {s : ℝ} (hs : 0 ≤ Real.sin s) :
    (V : Set E) ⊆ closedCone 0 V s :=
  fun _ hy ↦ mem_closedCone_of_sub_mem (by simpa using hy) hs

/-- Every point `y ≠ z` with `y - z ∈ V` lies in `openCone z V s` whenever `0 < Real.sin s`. -/
theorem mem_openCone_of_sub_mem {z y : E} {V : Submodule ℝ E} {s : ℝ}
    (hy : y - z ∈ V) (hyz : y ≠ z) (hs : 0 < Real.sin s) : y ∈ openCone z V s := by
  rw [mem_openCone_iff, infDist_zero_of_mem hy]
  exact mul_pos hs (dist_pos.mpr hyz)

/-- The open cone around the trivial subspace `⊥` is always empty. -/
@[simp]
theorem openCone_bot (z : E) (s : ℝ) : openCone z (⊥ : Submodule ℝ E) s = ∅ := by
  ext y
  have hinf : infDist (y - z) ((⊥ : Submodule ℝ E) : Set E) = dist y z := by
    rw [Submodule.bot_coe, infDist_singleton, dist_zero_right, dist_eq_norm]
  rw [mem_openCone_iff, hinf, mem_empty_iff_false, iff_false]
  nlinarith [Real.sin_le_one s, dist_nonneg (x := y) (y := z)]

/-- When `Real.sin s < 1`, the closed cone around `⊥` reduces to `{z}`. -/
theorem closedCone_bot_of_sin_lt_one (z : E) {s : ℝ} (hs : Real.sin s < 1) :
    closedCone z (⊥ : Submodule ℝ E) s = {z} := by
  ext y
  have hinf : infDist (y - z) ((⊥ : Submodule ℝ E) : Set E) = dist y z := by
    rw [Submodule.bot_coe, infDist_singleton, dist_zero_right, dist_eq_norm]
  rw [mem_closedCone_iff, hinf, mem_singleton_iff]
  refine ⟨fun h ↦ dist_eq_zero.mp (le_antisymm ?_ dist_nonneg), fun h ↦ by simp [h]⟩
  nlinarith [dist_nonneg (x := y) (y := z)]

/-- `openCone z V s` is an open subset of `E`. -/
theorem isOpen_openCone (z : E) (V : Submodule ℝ E) (s : ℝ) : IsOpen (openCone z V s) :=
  isOpen_lt ((continuous_infDist_pt (s := (V : Set E))).comp (continuous_sub_right z))
    (continuous_const.mul (continuous_id.dist continuous_const))

/-- `closedCone z V s` is a closed subset of `E`. -/
theorem isClosed_closedCone (z : E) (V : Submodule ℝ E) (s : ℝ) :
    IsClosed (closedCone z V s) :=
  isClosed_le ((continuous_infDist_pt (s := (V : Set E))).comp (continuous_sub_right z))
    (continuous_const.mul (continuous_id.dist continuous_const))

/-- `openCone z V s` is Borel measurable in `E`. -/
theorem measurableSet_openCone [MeasurableSpace E] [BorelSpace E] (z : E)
    (V : Submodule ℝ E) (s : ℝ) : MeasurableSet (openCone z V s) :=
  (isOpen_openCone z V s).measurableSet

/-- `closedCone z V s` is Borel measurable in `E`. -/
theorem measurableSet_closedCone [MeasurableSpace E] [BorelSpace E] (z : E)
    (V : Submodule ℝ E) (s : ℝ) : MeasurableSet (closedCone z V s) :=
  (isClosed_closedCone z V s).measurableSet

/-- Angle monotonicity of `closedCone` via `Real.sin s₁ ≤ Real.sin s₂`. -/
theorem closedCone_mono_of_sin_le {z : E} {V : Submodule ℝ E} {s₁ s₂ : ℝ}
    (hs : Real.sin s₁ ≤ Real.sin s₂) : closedCone z V s₁ ⊆ closedCone z V s₂ :=
  fun _ hy ↦ le_trans hy (mul_le_mul_of_nonneg_right hs dist_nonneg)

/-- Angle monotonicity of `closedCone` on `[-(π / 2), π / 2]`. -/
theorem closedCone_mono {z : E} {V : Submodule ℝ E} {s₁ s₂ : ℝ}
    (hs₁ : -(Real.pi / 2) ≤ s₁) (hs₂ : s₂ ≤ Real.pi / 2) (h : s₁ ≤ s₂) :
    closedCone z V s₁ ⊆ closedCone z V s₂ :=
  closedCone_mono_of_sin_le
    (Real.strictMonoOn_sin.monotoneOn ⟨hs₁, h.trans hs₂⟩ ⟨hs₁.trans h, hs₂⟩ h)

/-- Angle monotonicity of `openCone` via `Real.sin s₁ ≤ Real.sin s₂`. -/
theorem openCone_mono_of_sin_le {z : E} {V : Submodule ℝ E} {s₁ s₂ : ℝ}
    (hs : Real.sin s₁ ≤ Real.sin s₂) : openCone z V s₁ ⊆ openCone z V s₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right hs dist_nonneg)

/-- Angle monotonicity of `openCone` on `[-(π / 2), π / 2]`. -/
theorem openCone_mono {z : E} {V : Submodule ℝ E} {s₁ s₂ : ℝ}
    (hs₁ : -(Real.pi / 2) ≤ s₁) (hs₂ : s₂ ≤ Real.pi / 2) (h : s₁ ≤ s₂) :
    openCone z V s₁ ⊆ openCone z V s₂ :=
  openCone_mono_of_sin_le
    (Real.strictMonoOn_sin.monotoneOn ⟨hs₁, h.trans hs₂⟩ ⟨hs₁.trans h, hs₂⟩ h)

/-- Subspace monotonicity of `closedCone`. -/
theorem closedCone_mono_submodule {z : E} {V₁ V₂ : Submodule ℝ E} (hV : V₁ ≤ V₂) (s : ℝ) :
    closedCone z V₁ s ⊆ closedCone z V₂ s :=
  fun _ hy ↦ (infDist_le_infDist_of_subset hV ⟨0, V₁.zero_mem⟩).trans hy

/-- Subspace monotonicity of `openCone`. -/
theorem openCone_mono_submodule {z : E} {V₁ V₂ : Submodule ℝ E} (hV : V₁ ≤ V₂) (s : ℝ) :
    openCone z V₁ s ⊆ openCone z V₂ s :=
  fun _ hy ↦ (infDist_le_infDist_of_subset hV ⟨0, V₁.zero_mem⟩).trans_lt hy

/-- Translation invariance (`+ᵥ`) of `closedCone`. -/
theorem vadd_mem_closedCone_iff (c z y : E) (V : Submodule ℝ E) (s : ℝ) :
    c +ᵥ y ∈ closedCone (c +ᵥ z) V s ↔ y ∈ closedCone z V s := by
  simp [mem_closedCone_iff, vadd_eq_add, add_sub_add_left_eq_sub, dist_add_left]

/-- Translation invariance (`+ᵥ`) of `openCone`. -/
theorem vadd_mem_openCone_iff (c z y : E) (V : Submodule ℝ E) (s : ℝ) :
    c +ᵥ y ∈ openCone (c +ᵥ z) V s ↔ y ∈ openCone z V s := by
  simp [mem_openCone_iff, vadd_eq_add, add_sub_add_left_eq_sub, dist_add_left]

/-- Shifting the cone vertex to `0` for `closedCone`. -/
theorem mem_closedCone_iff_sub {z y : E} {V : Submodule ℝ E} {s : ℝ} :
    y ∈ closedCone z V s ↔ y - z ∈ closedCone 0 V s := by
  simp [mem_closedCone_iff, dist_eq_norm]

/-- Shifting the cone vertex to `0` for `openCone`. -/
theorem mem_openCone_iff_sub {z y : E} {V : Submodule ℝ E} {s : ℝ} :
    y ∈ openCone z V s ↔ y - z ∈ openCone 0 V s := by
  simp [mem_openCone_iff, dist_eq_norm]

end ConeDefs

section ConeNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma infDist_smul_submodule (c : ℝ) (y : E) (V : Submodule ℝ E) :
    infDist (c • y) (V : Set E) = |c| * infDist y (V : Set E) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [infDist_zero_of_mem V.zero_mem]
  have hscale (a : ℝ) (ha : a ≠ 0) (u : E) :
      infDist (a • u) (V : Set E) ≤ |a| * infDist u (V : Set E) := by
    have hap : 0 < |a| := abs_pos.mpr ha
    rw [← div_le_iff₀' hap]
    conv_rhs => rw [infDist_eq_iInf]
    exact le_ciInf fun (v : V) ↦ (div_le_iff₀' hap).mpr
      ((infDist_le_dist_of_mem (V.smul_mem a v.2)).trans_eq
        (by rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]))
  refine le_antisymm (hscale c hc y) ?_
  have h2 := hscale c⁻¹ (inv_ne_zero hc) (c • y)
  rw [inv_smul_smul₀ hc, abs_inv] at h2
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  calc |c| * infDist y (V : Set E)
      ≤ |c| * (|c|⁻¹ * infDist (c • y) (V : Set E)) :=
        mul_le_mul_of_nonneg_left h2 hc_pos.le
    _ = infDist (c • y) (V : Set E) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Scalar-multiplication invariance of `closedCone 0 V s` for all `c : ℝ`. -/
theorem smul_mem_closedCone {y : E} {V : Submodule ℝ E} {s : ℝ} (c : ℝ)
    (hy : y ∈ closedCone 0 V s) : c • y ∈ closedCone 0 V s := by
  rw [mem_closedCone_iff, sub_zero, infDist_smul_submodule, dist_zero_right, norm_smul,
    Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa [mem_closedCone_iff, dist_zero_right] using hy) (abs_nonneg c)

/-- Nonzero scalar-multiplication characterization for `closedCone 0 V s`. -/
theorem smul_mem_closedCone_iff {c : ℝ} (hc : c ≠ 0) (y : E) (V : Submodule ℝ E) (s : ℝ) :
    c • y ∈ closedCone 0 V s ↔ y ∈ closedCone 0 V s :=
  ⟨fun h ↦ by simpa [smul_smul, hc] using smul_mem_closedCone c⁻¹ h, smul_mem_closedCone c⟩

/-- Nonzero scalar-multiplication characterization for `openCone 0 V s`. -/
theorem smul_mem_openCone_iff {c : ℝ} (hc : c ≠ 0) (y : E) (V : Submodule ℝ E) (s : ℝ) :
    c • y ∈ openCone 0 V s ↔ y ∈ openCone 0 V s := by
  rw [mem_openCone_iff, mem_openCone_iff, sub_zero, sub_zero, infDist_smul_submodule,
    dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_lt_mul_iff_right₀ (abs_pos.mpr hc)

/-- Every local cone bound `M ∩ Metric.ball x r ⊆ closedCone x W s` (`r > 0`) forces the
Bouligand tangent cone `tangentConeAt ℝ M x` to lie in `closedCone 0 W s`. -/
theorem tangentConeAt_subset_closedCone {M : Set E} {x : E} {W : Submodule ℝ E} {s r : ℝ}
    (hr : 0 < r) (hM : M ∩ Metric.ball x r ⊆ closedCone x W s) :
    tangentConeAt ℝ M x ⊆ closedCone 0 W s := by
  intro y hy
  rw [← tangentConeAt_inter_nhds (Metric.ball_mem_nhds x hr)] at hy
  obtain ⟨α, l, hl, c, d, _, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  refine (isClosed_closedCone 0 W s).mem_of_tendsto hcd (hds.mono fun n hn ↦ ?_)
  have hxn : x + d n ∈ closedCone x W s := hM hn
  rw [mem_closedCone_iff_sub, add_sub_cancel_left] at hxn
  exact smul_mem_closedCone (c n) hxn

/-- If `(P : Set E) ⊆ tangentConeAt ℝ M x` and
`M ∩ Metric.ball x r ⊆ closedCone x W s` (`r > 0`), then `(P : Set E) ⊆ closedCone 0 W s`. -/
theorem subset_closedCone_of_tangentConeAt {M : Set E} {x : E} {P W : Submodule ℝ E}
    {s r : ℝ} (hP : (P : Set E) ⊆ tangentConeAt ℝ M x) (hr : 0 < r)
    (hM : M ∩ Metric.ball x r ⊆ closedCone x W s) :
    (P : Set E) ⊆ closedCone 0 W s :=
  hP.trans (tangentConeAt_subset_closedCone hr hM)

end ConeNormedSpace

section ConeInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm of the orthogonal projection onto `Vᗮ` equals the metric distance to `V`. -/
theorem norm_orth_starProjection_eq_infDist (V : Submodule ℝ E) (v : E) :
    ‖Vᗮ.starProjection v‖ = infDist v (V : Set E) := by
  rw [Vᗮ.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal]

/-- Orthogonal-projection characterization of `closedCone`. -/
theorem mem_closedCone_iff_norm_starProjection {z y : E} {V : Submodule ℝ E} {s : ℝ} :
    y ∈ closedCone z V s ↔ ‖Vᗮ.starProjection (y - z)‖ ≤ Real.sin s * ‖y - z‖ := by
  rw [mem_closedCone_iff, norm_orth_starProjection_eq_infDist, dist_eq_norm]

/-- Orthogonal-projection characterization of `openCone`. -/
theorem mem_openCone_iff_norm_starProjection {z y : E} {V : Submodule ℝ E} {s : ℝ} :
    y ∈ openCone z V s ↔ ‖Vᗮ.starProjection (y - z)‖ < Real.sin s * ‖y - z‖ := by
  rw [mem_openCone_iff, norm_orth_starProjection_eq_infDist, dist_eq_norm]

private lemma cone_sin_le_iff_cos {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpyth : c ^ 2 = a ^ 2 + b ^ 2) (hs0 : 0 ≤ s) (hs : s ≤ Real.pi / 2) :
    b ≤ Real.sin s * c ↔ Real.cos s * c ≤ a := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs.trans (by linarith [Real.pi_pos]))
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs⟩
  have hsc := Real.sin_sq_add_cos_sq s
  rw [← sq_le_sq₀ hb (by positivity), ← sq_le_sq₀ (by positivity) ha, mul_pow, mul_pow]
  constructor <;> intro h <;> nlinarith

private lemma cone_sin_lt_iff_cos {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpyth : c ^ 2 = a ^ 2 + b ^ 2) (hs0 : 0 ≤ s) (hs : s ≤ Real.pi / 2) :
    b < Real.sin s * c ↔ Real.cos s * c < a := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs.trans (by linarith [Real.pi_pos]))
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs⟩
  have hsc := Real.sin_sq_add_cos_sq s
  rw [← sq_lt_sq₀ hb (by positivity), ← sq_lt_sq₀ (by positivity) ha, mul_pow, mul_pow]
  constructor <;> intro h <;> nlinarith

private lemma cone_cos_le_iff_tan {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpyth : c ^ 2 = a ^ 2 + b ^ 2) (hs0 : 0 ≤ s) (hs : s < Real.pi / 2) :
    Real.cos s * c ≤ a ↔ b ≤ Real.tan s * a := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs⟩
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs.le.trans (by linarith [Real.pi_pos]))
  have htan : 0 ≤ Real.tan s := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin hcos.le
  have hsc := Real.sin_sq_add_cos_sq s
  rw [← sq_le_sq₀ (mul_nonneg hcos.le hc) ha, ← sq_le_sq₀ hb (mul_nonneg htan ha),
    Real.tan_eq_sin_div_cos, mul_pow, mul_pow, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (sq_pos_of_pos hcos)]
  constructor <;> intro h <;> nlinarith

private lemma cone_cos_lt_iff_tan {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpyth : c ^ 2 = a ^ 2 + b ^ 2) (hs0 : 0 ≤ s) (hs : s < Real.pi / 2) :
    Real.cos s * c < a ↔ b < Real.tan s * a := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs⟩
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs.le.trans (by linarith [Real.pi_pos]))
  have htan : 0 ≤ Real.tan s := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin hcos.le
  have hsc := Real.sin_sq_add_cos_sq s
  rw [← sq_lt_sq₀ (mul_nonneg hcos.le hc) ha, ← sq_lt_sq₀ hb (mul_nonneg htan ha),
    Real.tan_eq_sin_div_cos, mul_pow, mul_pow, div_pow, div_mul_eq_mul_div,
    lt_div_iff₀ (sq_pos_of_pos hcos)]
  constructor <;> intro h <;> nlinarith

/-- Cosine characterization of `closedCone` for `0 ≤ s ≤ π / 2`:
`y ∈ closedCone z V s ↔ Real.cos s * ‖y - z‖ ≤ ‖V.starProjection (y - z)‖`. -/
theorem mem_closedCone_iff_cos_le_norm_starProjection {z y : E} {V : Submodule ℝ E} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ Real.pi / 2) :
    y ∈ closedCone z V s ↔ Real.cos s * ‖y - z‖ ≤ ‖V.starProjection (y - z)‖ :=
  mem_closedCone_iff_norm_starProjection.trans (cone_sin_le_iff_cos (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (V.norm_sq_eq_add_norm_sq_starProjection (y - z)) hs0 hs)

/-- Cosine characterization of `openCone` for `0 ≤ s ≤ π / 2`:
`y ∈ openCone z V s ↔ Real.cos s * ‖y - z‖ < ‖V.starProjection (y - z)‖`. -/
theorem mem_openCone_iff_cos_lt_norm_starProjection {z y : E} {V : Submodule ℝ E} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ Real.pi / 2) :
    y ∈ openCone z V s ↔ Real.cos s * ‖y - z‖ < ‖V.starProjection (y - z)‖ :=
  mem_openCone_iff_norm_starProjection.trans (cone_sin_lt_iff_cos (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (V.norm_sq_eq_add_norm_sq_starProjection (y - z)) hs0 hs)

/-- Tangent characterization of `closedCone` for `0 ≤ s < π / 2`:
`y ∈ closedCone z V s ↔ ‖Vᗮ.starProjection (y - z)‖ ≤ Real.tan s * ‖V.starProjection (y - z)‖`.
-/
theorem mem_closedCone_iff_norm_starProjection_le_tan {z y : E} {V : Submodule ℝ E} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < Real.pi / 2) :
    y ∈ closedCone z V s ↔
      ‖Vᗮ.starProjection (y - z)‖ ≤ Real.tan s * ‖V.starProjection (y - z)‖ :=
  (mem_closedCone_iff_cos_le_norm_starProjection hs0 hs.le).trans (cone_cos_le_iff_tan
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (V.norm_sq_eq_add_norm_sq_starProjection (y - z)) hs0 hs)

/-- Tangent characterization of `openCone` for `0 ≤ s < π / 2`:
`y ∈ openCone z V s ↔ ‖Vᗮ.starProjection (y - z)‖ < Real.tan s * ‖V.starProjection (y - z)‖`.
-/
theorem mem_openCone_iff_norm_starProjection_lt_tan {z y : E} {V : Submodule ℝ E} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < Real.pi / 2) :
    y ∈ openCone z V s ↔
      ‖Vᗮ.starProjection (y - z)‖ < Real.tan s * ‖V.starProjection (y - z)‖ :=
  (mem_openCone_iff_cos_lt_norm_starProjection hs0 hs.le).trans (cone_cos_lt_iff_tan
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (V.norm_sq_eq_add_norm_sq_starProjection (y - z)) hs0 hs)

/-- Whenever `0 < s ≤ π / 2` and `1 ≤ Module.finrank ℝ V`, the closure of `openCone z V s`
equals `closedCone z V s`. -/
theorem closure_openCone_eq_closedCone (z : E) {V : Submodule ℝ E} {s : ℝ}
    (hs0 : 0 < s) (hs : s ≤ Real.pi / 2) (hV : 1 ≤ Module.finrank ℝ V) :
    closure (openCone z V s) = closedCone z V s := by
  refine subset_antisymm
    (closure_minimal (openCone_subset_closedCone z V s) (isClosed_closedCone z V s))
    fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hs0 (hs.trans_lt (by linarith [Real.pi_pos]))
  have hV_ne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hV; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
  have hdist_step (u : E) (hu : u ≠ 0) : dist y (y + (ε / (2 * ‖u‖)) • u) < ε := by
    have hpos : 0 < ε / (2 * ‖u‖) := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hu))
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hpos.le,
      show ε / (2 * ‖u‖) * ‖u‖ = ε / 2 by
        have : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        field_simp]
    linarith
  rcases eq_or_ne (V.starProjection (y - z)) 0 with hp0 | hp_ne
  · let t : ℝ := ε / (2 * ‖v₀‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hv₀_ne))
    rcases eq_or_ne y z with rfl | hyz
    · exact ⟨y + t • v₀, mem_openCone_of_sub_mem (by simpa using V.smul_mem t hv₀_mem)
        (by simp [ht_pos.ne', hv₀_ne]) hsin_pos, hdist_step v₀ hv₀_ne⟩
    · have hy_orth : y - z ∈ Vᗮ := (V.starProjection_apply_eq_zero_iff).mp hp0
      have hV_orth_eq : Vᗮ.starProjection (y - z) = y - z :=
        Submodule.starProjection_eq_self_iff.mpr hy_orth
      have hsin_eq_one : Real.sin s = 1 := by
        rw [mem_closedCone_iff_norm_starProjection, hV_orth_eq] at hy
        exact le_antisymm (Real.sin_le_one s)
          (by nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hyz)])
      have htv0_orth : Vᗮ.starProjection (t • v₀) = 0 :=
        (Vᗮ.starProjection_apply_eq_zero_iff).mpr
          (by rw [Submodule.orthogonal_orthogonal]; exact V.smul_mem t hv₀_mem)
      refine ⟨y + t • v₀, ?_, hdist_step v₀ hv₀_ne⟩
      rw [mem_openCone_iff_norm_starProjection, hsin_eq_one, one_mul,
        show y + t • v₀ - z = (y - z) + t • v₀ by abel, map_add, htv0_orth, add_zero,
        hV_orth_eq]
      have horth_uv : ⟪y - z, t • v₀⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal V (y - z)).mp hy_orth (t • v₀) (V.smul_mem t hv₀_mem)
      have hpyth : ‖(y - z) + t • v₀‖ ^ 2 = ‖y - z‖ ^ 2 + ‖t • v₀‖ ^ 2 := by
        rw [norm_add_sq_real, horth_uv, mul_zero, add_zero]
      have htv_pos : 0 < ‖t • v₀‖ := norm_pos_iff.mpr (smul_ne_zero ht_pos.ne' hv₀_ne)
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hpyth]
      nlinarith
  · let p : E := V.starProjection (y - z)
    let t : ℝ := ε / (2 * ‖p‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hp_ne))
    have hp_mem : p ∈ V := V.starProjection_apply_mem (y - z)
    have htp_orth : Vᗮ.starProjection (t • p) = 0 :=
      (Vᗮ.starProjection_apply_eq_zero_iff).mpr
        (by rw [Submodule.orthogonal_orthogonal]; exact V.smul_mem t hp_mem)
    refine ⟨y + t • p, ?_, hdist_step p hp_ne⟩
    rw [mem_openCone_iff_norm_starProjection, show y + t • p - z = (y - z) + t • p by abel,
      map_add, htp_orth, add_zero]
    have hnorm_lt : ‖y - z‖ < ‖(y - z) + t • p‖ := by
      have h1 : Vᗮ.starProjection ((y - z) + t • p) = Vᗮ.starProjection (y - z) := by
        rw [map_add, htp_orth, add_zero]
      have h2 : V.starProjection ((y - z) + t • p) = (1 + t) • p := by
        rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hp_mem, add_smul,
          one_smul]
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
        V.norm_sq_eq_add_norm_sq_starProjection (y - z),
        V.norm_sq_eq_add_norm_sq_starProjection ((y - z) + t • p), h1, h2, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hp_sq_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
      nlinarith [sq_pos_of_pos ht_pos]
    exact (mem_closedCone_iff_norm_starProjection.mp hy).trans_lt
      (mul_lt_mul_of_pos_left hnorm_lt hsin_pos)

/-- No half-space `{y | ∃ a : ℝ, 0 < a ∧ ∃ w ∈ V, y = z + a • v₀ + w}` (`v₀ ∉ V`) can be
contained in `closedCone z V s` when `Real.sin s < 1` (in particular when `0 ≤ s < π / 2`). -/
theorem not_halfSpace_subset_closedCone {z v₀ : E} {V : Submodule ℝ E} {s : ℝ}
    (hv₀ : v₀ ∉ V) (hs : Real.sin s < 1) :
    ¬ {y : E | ∃ a : ℝ, 0 < a ∧ ∃ w ∈ V, y = z + a • v₀ + w} ⊆ closedCone z V s := by
  intro hsub
  let y : E := z + (1 : ℝ) • v₀ + (-(V.starProjection v₀))
  have hy_cone := mem_closedCone_iff_norm_starProjection.mp
    (hsub ⟨1, zero_lt_one, -(V.starProjection v₀), V.neg_mem (V.starProjection_apply_mem v₀),
      rfl⟩)
  have hdiff : y - z = Vᗮ.starProjection v₀ := by
    simp only [y, one_smul]
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have hne : Vᗮ.starProjection v₀ ≠ 0 := fun h0 ↦
    hv₀ (Submodule.orthogonal_orthogonal V ▸ (Vᗮ.starProjection_apply_eq_zero_iff).mp h0)
  rw [hdiff, Submodule.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem v₀)]
    at hy_cone
  nlinarith [norm_pos_iff.mpr hne]

/-- General-center subspace non-containment: if `Module.finrank ℝ V < Module.finrank ℝ W` and
`Real.sin s < 1`, then `¬ (W : Set E) ⊆ closedCone z V s` for every `z : E`. -/
theorem not_submodule_subset_closedCone_of_finrank_lt' (z : E) {V W : Submodule ℝ E} {s : ℝ}
    (hdim : Module.finrank ℝ V < Module.finrank ℝ W) (hs : Real.sin s < 1) :
    ¬ (W : Set E) ⊆ closedCone z V s := by
  intro hsub
  let f : W →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap.comp W.subtype
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hdim
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hnot_inj)
  have hw_orth : (w : E) ∈ Vᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hw_ker
  have hnw_pos : 0 < ‖(w : E)‖ := norm_pos_iff.mpr fun h0 ↦ hw_ne (Subtype.ext h0)
  have h1m : 0 < 1 - Real.sin s := sub_pos.mpr hs
  let t : ℝ := (2 * ‖z‖ + 1) / ((1 - Real.sin s) * ‖(w : E)‖)
  have ht_pos : 0 < t := div_pos (by positivity) (mul_pos h1m hnw_pos)
  have htw_cone := mem_closedCone_iff_norm_starProjection.mp (hsub (W.smul_mem t w.2))
  have hproj_tw : ‖Vᗮ.starProjection (t • (w : E))‖ = t * ‖(w : E)‖ := by
    rw [map_smul, Submodule.starProjection_eq_self_iff.mpr hw_orth, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
  have hproj_sub : t * ‖(w : E)‖ - ‖Vᗮ.starProjection z‖ ≤
      ‖Vᗮ.starProjection (t • (w : E) - z)‖ := by
    rw [← hproj_tw, map_sub]
    exact norm_sub_norm_le _ _
  have hproj_z : ‖Vᗮ.starProjection z‖ ≤ ‖z‖ :=
    (Vᗮ.starProjection.le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) Vᗮ.starProjection_norm_le)
  have hnorm_twz : ‖t • (w : E) - z‖ ≤ t * ‖(w : E)‖ + ‖z‖ :=
    (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le])
  have hmul : t * ‖(w : E)‖ - Real.sin s * (t * ‖(w : E)‖) = 2 * ‖z‖ + 1 := by
    have heq : t * ((1 - Real.sin s) * ‖(w : E)‖) = 2 * ‖z‖ + 1 :=
      div_mul_cancel₀ _ (mul_pos h1m hnw_pos).ne'
    linarith
  rcases le_total 0 (Real.sin s) with hnn | hnp
  · have hsin_bound := mul_le_mul_of_nonneg_left hnorm_twz hnn
    have hsz := mul_le_of_le_one_left (norm_nonneg z) (Real.sin_le_one s)
    linarith
  · have hsin_bound : Real.sin s * ‖t • (w : E) - z‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnp (norm_nonneg _)
    have hneg_sin : -(Real.sin s * (t * ‖(w : E)‖)) ≤ t * ‖(w : E)‖ := by
      nlinarith [Real.neg_one_le_sin s, mul_nonneg ht_pos.le hnw_pos.le]
    linarith

/-- If `Module.finrank ℝ V < Module.finrank ℝ W` and `Real.sin s < 1` (in particular
`0 ≤ s < π / 2`), then `(W : Set E)` cannot be contained in `closedCone 0 V s`. -/
theorem not_submodule_subset_closedCone_of_finrank_lt {V W : Submodule ℝ E} {s : ℝ}
    (hdim : Module.finrank ℝ V < Module.finrank ℝ W) (hs : Real.sin s < 1) :
    ¬ (W : Set E) ⊆ closedCone 0 V s :=
  not_submodule_subset_closedCone_of_finrank_lt' 0 hdim hs

end ConeInnerProduct

section PlanarWitnesses

/-- The horizontal axis `ℝ ∙ e₀` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarConeAxis : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `MeasureTheory.planarConeAxis`. -/
theorem planarConeAxis_def :
    planarConeAxis = ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- The horizontal axis `planarConeAxis` in `EuclideanSpace ℝ (Fin 2)` has dimension `1`. -/
theorem finrank_planarConeAxis : Module.finrank ℝ planarConeAxis = 1 :=
  finrank_span_singleton (by simp)

/-- Membership in `planarConeAxis` holds if and only if the second coordinate vanishes. -/
theorem mem_planarConeAxis_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarConeAxis ↔ p 1 = 0 := by
  rw [planarConeAxis_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by rw [← hc]; simp, fun hp1 ↦ ⟨p 0, ?_⟩⟩
  ext i
  fin_cases i <;> simp [hp1]

/-- Orthogonal projection onto `planarConeAxis` zeroes the second coordinate. -/
theorem starProjection_planarConeAxis (p : EuclideanSpace ℝ (Fin 2)) :
    planarConeAxis.starProjection p = EuclideanSpace.single 0 (p 0) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_planarConeAxis_iff _).mpr (by simp)) fun w hw ↦ ?_
  rw [mem_planarConeAxis_iff] at hw
  simp [PiLp.inner_apply, Fin.sum_univ_two, hw]

/-- Orthogonal projection onto `planarConeAxisᗮ` zeroes the first coordinate. -/
theorem starProjection_orth_planarConeAxis (p : EuclideanSpace ℝ (Fin 2)) :
    planarConeAxisᗮ.starProjection p = EuclideanSpace.single 1 (p 1) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_planarConeAxis]
  ext i
  fin_cases i <;> simp

/-- Positive planar witness: `(1, 1/2)` lies in `openCone 0 planarConeAxis (π / 4)`. -/
theorem mem_openCone_planar_witness :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
        openCone 0 planarConeAxis (Real.pi / 4) := by
  rw [mem_openCone_iff_norm_starProjection_lt_tan (by positivity) (by linarith [Real.pi_pos]),
    sub_zero, Real.tan_pi_div_four, one_mul, starProjection_planarConeAxis,
    starProjection_orth_planarConeAxis]
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
    smul_eq_mul, Fin.isValue, PiLp.norm_single]
  norm_num

/-- Boundary witness separating `closedCone` from `openCone`: `(1, 1)` lies in
`closedCone 0 planarConeAxis (π / 4) \ openCone 0 planarConeAxis (π / 4)`. -/
theorem mem_closedCone_and_notMem_openCone_planar_witness :
    let v :=
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    v ∈ closedCone 0 planarConeAxis (Real.pi / 4) ∧
      v ∉ openCone 0 planarConeAxis (Real.pi / 4) := by
  intro v
  rw [mem_closedCone_iff_norm_starProjection_le_tan (by positivity) (by linarith [Real.pi_pos]),
    mem_openCone_iff_norm_starProjection_lt_tan (by positivity) (by linarith [Real.pi_pos]),
    sub_zero, Real.tan_pi_div_four, one_mul, starProjection_planarConeAxis,
    starProjection_orth_planarConeAxis]
  simp [v, PiLp.norm_single]

/-- Negative planar witness: `(0, 1)` lies outside `closedCone 0 planarConeAxis (π / 4)`. -/
theorem notMem_closedCone_planar_witness :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉
      closedCone 0 planarConeAxis (Real.pi / 4) := by
  rw [mem_closedCone_iff_norm_starProjection_le_tan (by positivity) (by linarith [Real.pi_pos]),
    sub_zero, Real.tan_pi_div_four, one_mul, starProjection_planarConeAxis,
    starProjection_orth_planarConeAxis]
  simp [PiLp.norm_single]

/-- Sharpness witness for higher-dimensional subspaces and open half-planes: neither `⊤` nor
the open upper half-plane `{y : EuclideanSpace ℝ (Fin 2) | 0 < y 1}` lies in
`closedCone 0 planarConeAxis (π / 4)`. -/
theorem planarHalfPlane_not_subset_closedCone_sharpness :
    ¬ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        closedCone 0 planarConeAxis (Real.pi / 4) ∧
      ¬ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} ⊆
        closedCone 0 planarConeAxis (Real.pi / 4) := by
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have htop : ¬ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedCone 0 planarConeAxis (Real.pi / 4) := by
    refine not_submodule_subset_closedCone_of_finrank_lt ?_ ?_
    · rw [finrank_planarConeAxis, finrank_top, finrank_euclideanSpace_fin]; decide
    · rw [Real.sin_pi_div_four]; linarith
  exact ⟨htop, fun h ↦ notMem_closedCone_planar_witness (h (by simp))⟩

end PlanarWitnesses

end MeasureTheory
