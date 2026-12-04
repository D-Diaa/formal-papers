module

public import PaperLib.Geometry.WeakFinsler.FunkGeodesics

/-!
# Funk Balls, Spheres, Homotheties, and Boundary Reconstruction

This module develops the metric-ball and sphere geometry of the Funk weak metric
(`Metric.funkDist`, `Metric.funkSubDist`, `Metric.funkEDist`) on open convex domains
$\Omega \subseteq E$:

1. **Affine dilate formulas and convexity of Funk balls**: explicit affine-dilate descriptions
   and Euclidean convexity of all four Funk ball families (`Metric.funkForwardOpenBall`,
   `Metric.funkBackwardOpenBall`, `Metric.funkForwardClosedBall`,
   `Metric.funkBackwardClosedBall`), together with non-convexity benchmarks for unit-disk Funk
   spheres (`Metric.not_convex_funkForwardSphere_unitDisk`,
   `Metric.not_convex_funkBackwardSphere_unitDisk`).
2. **Right-sphere homothety, compactness, and boundary reconstruction**: affine dilate and
   homothety formulas for forward and backward Funk spheres, compactness characterizations,
   non-compactness of balls on unbounded domains, local boundary and domain reconstruction from
   any positive-radius forward Funk sphere, and positive affine dilatations
   (`Metric.funkSphereDilatation`) mapping any right sphere bijectively onto any other.
3. **Geodesic convexity of Funk balls**: weak geodesic convexity of all four Funk ball families
   on bounded strictly convex domains.

## Main declarations

- `Metric.funkForwardOpenBall_eq_empty_of_nonpos`, `Metric.funkBackwardOpenBall_eq_empty_of_nonpos`,
  `Metric.funkForwardClosedBall_zero`, `Metric.funkBackwardClosedBall_zero`,
  `Metric.funkForwardOpenBall_eq_vadd_smul`, `Metric.funkForwardClosedBall_eq_vadd_smul`,
  `Metric.funkBackwardOpenBall_eq_inter_vadd_smul`,
  `Metric.funkBackwardClosedBall_eq_inter_vadd_smul`, `Metric.convex_funkForwardOpenBall`,
  `Metric.convex_funkForwardClosedBall`, `Metric.convex_funkBackwardOpenBall`,
  `Metric.convex_funkBackwardClosedBall`, `Metric.not_convex_funkForwardSphere_unitDisk`,
  `Metric.not_convex_funkBackwardSphere_unitDisk`: ball formulas, ball convexity, and sphere
  non-convexity witnesses.
- `Metric.funkForwardSphere_eq_vadd_smul_of_pos`, `Metric.funkBackwardSphere_zero`,
  `Metric.funkBackwardSphere_eq_inter_vadd_smul`, `Metric.isCompact_funkForwardSphere`,
  `Metric.isCompact_funkForwardClosedBall`, `Metric.isCompact_preimage_val_funkForwardSphere`,
  `Metric.isCompact_preimage_val_funkForwardClosedBall`,
  `Metric.not_isCompact_funkForwardOpenBall_of_not_isBounded`,
  `Metric.not_isCompact_funkForwardClosedBall_of_not_isBounded`,
  `Metric.not_isCompact_funkBackwardOpenBall_of_not_isBounded`,
  `Metric.isClosed_funkBackwardSphere_of_subset`, `Metric.isCompact_funkBackwardSphere_of_subset`,
  `Metric.not_isCompact_funkBackwardSphere_unitDisk`: sphere formulas and compactness results.
- `Metric.frontier_eq_vadd_inv_smul_funkForwardSphere`,
  `Metric.funkSphereDilatation`, `Metric.bijOn_funkSphereDilatation`,
  `Metric.funkSphereDilatation_eq_translation`, `Metric.funkSphereDilatation_apply_ne_of_ne`:
  boundary reconstruction and positive affine dilatations between right Funk spheres.
- `Metric.isWeakGeodesicallyConvex_funkForwardOpenBall`,
  `Metric.isWeakGeodesicallyConvex_funkBackwardOpenBall`,
  `Metric.isWeakGeodesicallyConvex_funkForwardClosedBall`,
  `Metric.isWeakGeodesicallyConvex_funkBackwardClosedBall`: geodesic convexity of Funk balls.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace

namespace Metric
/-! ### 5. Funk Balls, Affine Dilate Formulas, and Convexity -/

section FunkBallsAndConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $\rho \le 0$, the forward Funk open ball $B^+_\Omega(x, \rho)$ is empty. -/
theorem funkForwardOpenBall_eq_empty_of_nonpos {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : ρ ≤ 0) :
    funkForwardOpenBall Ω x ρ = ∅ := by
  ext y
  simp only [mem_funkForwardOpenBall, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun hy ↦ hρ.trans (funkDist_nonneg hopen hconv hx hy)

/-- For $\rho \le 0$, the backward Funk open ball $B^-_\Omega(x, \rho)$ is empty. -/
theorem funkBackwardOpenBall_eq_empty_of_nonpos {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : ρ ≤ 0) :
    funkBackwardOpenBall Ω x ρ = ∅ := by
  ext y
  simp only [mem_funkBackwardOpenBall, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun hy ↦ hρ.trans (funkDist_nonneg hopen hconv hy hx)

/-- Radius-zero forward Funk closed ball:
$\overline{B}^+_\Omega(x, 0) = \{y \in \Omega \mid y = x \vee R(x, y) \subseteq \Omega\}$. -/
theorem funkForwardClosedBall_zero {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) :
    funkForwardClosedBall Ω x 0 = {y ∈ Ω | y = x ∨ Convex.euclideanRay x y ⊆ Ω} := by
  ext y
  simp only [mem_funkForwardClosedBall, Set.mem_ofPred_eq]
  refine and_congr_right fun hy ↦ ?_
  rw [eq_comm (a := y), ← funkDist_eq_zero_iff hopen hconv hx hy]
  exact ⟨fun h ↦ le_antisymm h (funkDist_nonneg hopen hconv hx hy), fun h ↦ h.le⟩

/-- Radius-zero backward Funk closed ball:
$\overline{B}^-_\Omega(x, 0) = \{y \in \Omega \mid y = x \vee R(y, x) \subseteq \Omega\}$. -/
theorem funkBackwardClosedBall_zero {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) :
    funkBackwardClosedBall Ω x 0 = {y ∈ Ω | y = x ∨ Convex.euclideanRay y x ⊆ Ω} := by
  ext y
  simp only [mem_funkBackwardClosedBall, Set.mem_ofPred_eq]
  refine and_congr_right fun hy ↦ ?_
  rw [← funkDist_eq_zero_iff hopen hconv hy hx]
  exact ⟨fun h ↦ le_antisymm h (funkDist_nonneg hopen hconv hy hx), fun h ↦ h.le⟩

private lemma minkowskiFun_sub_lt_iff_mem_vadd_smul {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {c : ℝ} (hc : 0 < c) {y : E} :
    Convex.minkowskiFun Ω x (y - x) < ENNReal.ofReal c ↔ y ∈ x +ᵥ (c • ((-x) +ᵥ Ω)) := by
  have hlt1 := Set.ext_iff.mp (Convex.setOf_minkowskiFun_lt_one_eq_of_isOpen hconv hopen hx)
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
    ← hlt1 (x + c⁻¹ • (y - x)), Set.mem_ofPred_eq, add_sub_cancel_left,
    Convex.minkowskiFun_smul_of_pos Ω x (y - x) (inv_pos.mpr hc),
    ENNReal.ofReal_inv_of_pos hc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (ENNReal.ofReal c)⁻¹ * Convex.minkowskiFun Ω x (y - x)
        < (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c :=
          ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
            (ENNReal.inv_ne_top.mpr hc0) h
      _ = 1 := ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top
  · calc Convex.minkowskiFun Ω x (y - x)
        = ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * Convex.minkowskiFun Ω x (y - x)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ < ENNReal.ofReal c * 1 := ENNReal.mul_lt_mul_right hc0 ENNReal.ofReal_ne_top h
      _ = ENNReal.ofReal c := mul_one _

private lemma minkowskiFun_sub_le_iff_mem_vadd_smul_closure {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {c : ℝ} (hc : 0 < c) {y : E} :
    Convex.minkowskiFun Ω x (y - x) ≤ ENNReal.ofReal c ↔
      y ∈ x +ᵥ (c • ((-x) +ᵥ closure Ω)) := by
  have hx_int : x ∈ interior Ω := hopen.interior_eq.symm ▸ hx
  have hcl_eq := Convex.minkowskiFun_closure_of_mem_interior hconv hx_int
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
    ← Convex.minkowskiFun_sub_le_one_iff hconv.closure isClosed_closure (subset_closure hx),
    add_sub_cancel_left, hcl_eq,
    Convex.minkowskiFun_smul_of_pos Ω x (y - x) (inv_pos.mpr hc),
    ENNReal.ofReal_inv_of_pos hc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (ENNReal.ofReal c)⁻¹ * Convex.minkowskiFun Ω x (y - x)
        ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c := mul_le_mul_right h _
      _ = 1 := ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top
  · calc Convex.minkowskiFun Ω x (y - x)
        = ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * Convex.minkowskiFun Ω x (y - x)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ ENNReal.ofReal c * 1 := mul_le_mul_right h _
      _ = ENNReal.ofReal c := mul_one _

private lemma vadd_smul_closure_subset_of_lt_one {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    x +ᵥ (c • ((-x) +ᵥ closure Ω)) ⊆ Ω := by
  rintro y ⟨_, ⟨_, ⟨w, hw_cl, rfl⟩, rfl⟩, rfl⟩
  have hseg : x +ᵥ c • (-x +ᵥ w) ∈ openSegment ℝ x w := by
    refine ⟨1 - c, c, sub_pos.mpr hc1, hc0, sub_add_cancel 1 c, ?_⟩
    simp only [vadd_eq_add]; module
  exact interior_subset (hconv.openSegment_interior_closure_subset_interior
    (hopen.interior_eq.symm ▸ hx) hw_cl hseg)

private lemma funkDist_lt_iff_minkowskiFun_lt {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkDist Ω x y < ρ ↔
      Convex.minkowskiFun Ω x (y - x) < ENNReal.ofReal (1 - Real.exp (-ρ)) := by
  have hm_ne_top : Convex.minkowskiFun Ω x (y - x) ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
  have hm_lt1 : (Convex.minkowskiFun Ω x (y - x)).toReal < 1 :=
    Convex.toReal_minkowskiFun_sub_lt_one hopen hconv hx hy
  have hlam : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [funkDist_eq_neg_log_one_sub hopen hconv hx hy, neg_lt,
    ← Real.exp_lt_exp, Real.exp_log (sub_pos.mpr hm_lt1), ← ENNReal.ofReal_toReal hm_ne_top,
    ENNReal.ofReal_lt_ofReal_iff hlam, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  constructor <;> intro h <;> linarith

private lemma funkDist_le_iff_minkowskiFun_le {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkDist Ω x y ≤ ρ ↔
      Convex.minkowskiFun Ω x (y - x) ≤ ENNReal.ofReal (1 - Real.exp (-ρ)) := by
  have hm_ne_top : Convex.minkowskiFun Ω x (y - x) ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
  have hm_lt1 : (Convex.minkowskiFun Ω x (y - x)).toReal < 1 :=
    Convex.toReal_minkowskiFun_sub_lt_one hopen hconv hx hy
  have hlam : 0 ≤ 1 - Real.exp (-ρ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  rw [funkDist_eq_neg_log_one_sub hopen hconv hx hy, neg_le,
    ← Real.exp_le_exp, Real.exp_log (sub_pos.mpr hm_lt1), ← ENNReal.ofReal_toReal hm_ne_top,
    ENNReal.ofReal_le_ofReal_iff hlam, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  constructor <;> intro h <;> linarith

private lemma funkDist_rev_lt_iff_minkowskiFun_lt {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkDist Ω y x < ρ ↔
      Convex.minkowskiFun Ω x (x - y) < ENNReal.ofReal (Real.exp ρ - 1) := by
  have hm_ne_top : Convex.minkowskiFun Ω x (x - y) ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
  have hlam : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)
  rw [funkDist_eq_log_one_add hopen hconv hx hy,
    ← Real.exp_lt_exp, Real.exp_log (add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_toReal hm_ne_top, ENNReal.ofReal_lt_ofReal_iff hlam,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  constructor <;> intro h <;> linarith

private lemma funkDist_rev_le_iff_minkowskiFun_le {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkDist Ω y x ≤ ρ ↔
      Convex.minkowskiFun Ω x (x - y) ≤ ENNReal.ofReal (Real.exp ρ - 1) := by
  have hm_ne_top : Convex.minkowskiFun Ω x (x - y) ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
  have hlam : 0 ≤ Real.exp ρ - 1 := sub_nonneg.mpr (Real.one_le_exp hρ.le)
  rw [funkDist_eq_log_one_add hopen hconv hx hy,
    ← Real.exp_le_exp, Real.exp_log (add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_toReal hm_ne_top, ENNReal.ofReal_le_ofReal_iff hlam,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  constructor <;> intro h <;> linarith

/-- Explicit affine-dilate formula for the forward Funk open ball when $\rho > 0$:
$B^+_\Omega(x, \rho) = x + (1 - e^{-\rho})(\Omega - x)$. -/
theorem funkForwardOpenBall_eq_vadd_smul {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkForwardOpenBall Ω x ρ = x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ Ω)) := by
  have hlam0 : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlam1 : 1 - Real.exp (-ρ) < 1 := sub_lt_self 1 (Real.exp_pos (-ρ))
  have hsub : x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ Ω)) ⊆ Ω :=
    (Set.vadd_set_mono (Set.smul_set_mono (Set.vadd_set_mono subset_closure))).trans
      (vadd_smul_closure_subset_of_lt_one hopen hconv hx hlam0 hlam1)
  ext y
  rw [mem_funkForwardOpenBall]
  refine ⟨fun ⟨hy, hlt⟩ ↦ (minkowskiFun_sub_lt_iff_mem_vadd_smul hopen hconv hx hlam0).mp
      ((funkDist_lt_iff_minkowskiFun_lt hopen hconv hx hy hρ).mp hlt),
    fun hy_im ↦ ⟨hsub hy_im, (funkDist_lt_iff_minkowskiFun_lt hopen hconv hx (hsub hy_im) hρ).mpr
      ((minkowskiFun_sub_lt_iff_mem_vadd_smul hopen hconv hx hlam0).mpr hy_im)⟩⟩

/-- Explicit affine-dilate formula for the forward Funk closed ball when $\rho > 0$:
$\overline{B}^+_\Omega(x, \rho) = x + (1 - e^{-\rho})(\overline{\Omega} - x)$. -/
theorem funkForwardClosedBall_eq_vadd_smul {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkForwardClosedBall Ω x ρ = x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ closure Ω)) := by
  have hlam0 : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlam1 : 1 - Real.exp (-ρ) < 1 := sub_lt_self 1 (Real.exp_pos (-ρ))
  have hsub : x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ closure Ω)) ⊆ Ω :=
    vadd_smul_closure_subset_of_lt_one hopen hconv hx hlam0 hlam1
  ext y
  rw [mem_funkForwardClosedBall]
  refine ⟨fun ⟨hy, hle⟩ ↦ (minkowskiFun_sub_le_iff_mem_vadd_smul_closure hopen hconv hx hlam0).mp
      ((funkDist_le_iff_minkowskiFun_le hopen hconv hx hy hρ).mp hle),
    fun hy_im ↦ ⟨hsub hy_im, (funkDist_le_iff_minkowskiFun_le hopen hconv hx (hsub hy_im) hρ).mpr
      ((minkowskiFun_sub_le_iff_mem_vadd_smul_closure hopen hconv hx hlam0).mpr hy_im)⟩⟩

private lemma neg_smul_vadd_mem_iff {S : Set E} {x y : E} {c : ℝ} (hc : 0 < c) :
    y ∈ x +ᵥ (-(c) • ((-x) +ᵥ S)) ↔ (2 : ℝ) • x - y ∈ x +ᵥ (c • ((-x) +ᵥ S)) := by
  rw [mem_vadd_set_iff_neg_vadd_mem, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, vadd_eq_add,
    neg_add_eq_sub, show -x + ((2 : ℝ) • x - y) = -(y - x) by module,
    Set.mem_smul_set_iff_inv_smul_mem₀ (neg_ne_zero.mpr hc.ne'),
    Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', inv_neg, neg_smul, smul_neg]

/-- Explicit affine-dilate formula for the backward Funk open ball when $\rho > 0$:
$B^-_\Omega(x, \rho) = \Omega \cap (x - (e^\rho - 1)(\Omega - x))$. -/
theorem funkBackwardOpenBall_eq_inter_vadd_smul {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkBackwardOpenBall Ω x ρ = Ω ∩ (x +ᵥ (-(Real.exp ρ - 1) • ((-x) +ᵥ Ω))) := by
  have hlam : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)
  ext y
  rw [mem_funkBackwardOpenBall, mem_inter_iff]
  refine and_congr_right fun hy ↦ ?_
  rw [funkDist_rev_lt_iff_minkowskiFun_lt hopen hconv hx hy hρ, neg_smul_vadd_mem_iff hlam,
    ← minkowskiFun_sub_lt_iff_mem_vadd_smul hopen hconv hx hlam]
  have hsub : (2 : ℝ) • x - y - x = x - y := by module
  rw [hsub]

/-- Explicit affine-dilate formula for the backward Funk closed ball when $\rho > 0$:
$\overline{B}^-_\Omega(x, \rho) = \Omega \cap (x - (e^\rho - 1)(\overline{\Omega} - x))$. -/
theorem funkBackwardClosedBall_eq_inter_vadd_smul {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkBackwardClosedBall Ω x ρ = Ω ∩ (x +ᵥ (-(Real.exp ρ - 1) • ((-x) +ᵥ closure Ω))) := by
  have hlam : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)
  ext y
  rw [mem_funkBackwardClosedBall, mem_inter_iff]
  refine and_congr_right fun hy ↦ ?_
  rw [funkDist_rev_le_iff_minkowskiFun_le hopen hconv hx hy hρ, neg_smul_vadd_mem_iff hlam,
    ← minkowskiFun_sub_le_iff_mem_vadd_smul_closure hopen hconv hx hlam]
  have hsub : (2 : ℝ) • x - y - x = x - y := by module
  rw [hsub]

/-- Every forward Funk open ball $B^+_\Omega(x, \rho)$ is convex in $E$ for all
$\rho \in \mathbb{R}$. -/
theorem convex_funkForwardOpenBall {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) : Convex ℝ (funkForwardOpenBall Ω x ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [funkForwardOpenBall_eq_empty_of_nonpos hopen hconv hx hρ]; exact convex_empty
  · rw [funkForwardOpenBall_eq_vadd_smul hopen hconv hx hρ]
    exact ((hconv.vadd (-x)).smul (1 - Real.exp (-ρ))).vadd x

/-- Every backward Funk open ball $B^-_\Omega(x, \rho)$ is convex in $E$ for all
$\rho \in \mathbb{R}$. -/
theorem convex_funkBackwardOpenBall {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) : Convex ℝ (funkBackwardOpenBall Ω x ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [funkBackwardOpenBall_eq_empty_of_nonpos hopen hconv hx hρ]; exact convex_empty
  · rw [funkBackwardOpenBall_eq_inter_vadd_smul hopen hconv hx hρ]
    exact hconv.inter (((hconv.vadd (-x)).smul (-(Real.exp ρ - 1))).vadd x)

private lemma funkClosedBall_eq_empty_of_neg {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : ρ < 0) :
    funkForwardClosedBall Ω x ρ = ∅ ∧ funkBackwardClosedBall Ω x ρ = ∅ := by
  refine ⟨?_, ?_⟩ <;> ext y
  · simp only [mem_funkForwardClosedBall, mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun hy ↦ hρ.trans_le (funkDist_nonneg hopen hconv hx hy)
  · simp only [mem_funkBackwardClosedBall, mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun hy ↦ hρ.trans_le (funkDist_nonneg hopen hconv hy hx)

/-- Every forward Funk closed ball $\overline{B}^+_\Omega(x, \rho)$ is convex in $E$ for all
$\rho \in \mathbb{R}$. -/
theorem convex_funkForwardClosedBall {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) : Convex ℝ (funkForwardClosedBall Ω x ρ) := by
  rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
  · rw [(funkClosedBall_eq_empty_of_neg hopen hconv hx hρ).1]; exact convex_empty
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rw [mem_funkForwardClosedBall] at hy₁ hy₂ ⊢
    have hy_mem : a • y₁ + b • y₂ ∈ Ω := hconv hy₁.1 hy₂.1 ha hb hab
    refine ⟨hy_mem, ?_⟩
    have hm1 : Convex.minkowskiFun Ω x (y₁ - x) = 0 := by
      have h0 := (funkDist_eq_zero_iff hopen hconv hx hy₁.1).mp
        (le_antisymm hy₁.2 (funkDist_nonneg hopen hconv hx hy₁.1))
      rcases h0 with rfl | hray
      · exact Convex.minkowskiFun_zero hx |> fun h ↦ by simpa using h
      · exact (Convex.minkowskiFun_eq_zero_iff hconv hx).mpr
          (Convex.euclideanRay_subset_iff.mp hray)
    have hm2 : Convex.minkowskiFun Ω x (y₂ - x) = 0 := by
      have h0 := (funkDist_eq_zero_iff hopen hconv hx hy₂.1).mp
        (le_antisymm hy₂.2 (funkDist_nonneg hopen hconv hx hy₂.1))
      rcases h0 with rfl | hray
      · exact Convex.minkowskiFun_zero hx |> fun h ↦ by simpa using h
      · exact (Convex.minkowskiFun_eq_zero_iff hconv hx).mpr
          (Convex.euclideanRay_subset_iff.mp hray)
    have hsub : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
      calc
        a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
        _ = a • (y₁ - x) + b • (y₂ - x) := by module
    have hm_zero : Convex.minkowskiFun Ω x ((a • y₁ + b • y₂) - x) = 0 := by
      refine le_antisymm ?_ zero_le
      rw [hsub]
      exact (Convex.minkowskiFun_convex_ineq hconv x (y₁ - x) (y₂ - x) ha hb hab).trans_eq
        (by simp [hm1, hm2])
    rw [funkDist_eq_neg_log_one_sub hopen hconv hx hy_mem, hm_zero]; simp
  · rw [funkForwardClosedBall_eq_vadd_smul hopen hconv hx hρ]
    exact ((hconv.closure.vadd (-x)).smul (1 - Real.exp (-ρ))).vadd x

/-- Every backward Funk closed ball $\overline{B}^-_\Omega(x, \rho)$ is convex in $E$ for all
$\rho \in \mathbb{R}$. -/
theorem convex_funkBackwardClosedBall {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) : Convex ℝ (funkBackwardClosedBall Ω x ρ) := by
  rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
  · rw [(funkClosedBall_eq_empty_of_neg hopen hconv hx hρ).2]; exact convex_empty
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rw [mem_funkBackwardClosedBall] at hy₁ hy₂ ⊢
    have hy_mem : a • y₁ + b • y₂ ∈ Ω := hconv hy₁.1 hy₂.1 ha hb hab
    refine ⟨hy_mem, ?_⟩
    have hm1 : Convex.minkowskiFun Ω x (x - y₁) = 0 := by
      have h0 : funkDist Ω y₁ x = 0 := le_antisymm hy₁.2 (funkDist_nonneg hopen hconv hy₁.1 hx)
      rw [funkDist_eq_log_one_add hopen hconv hx hy₁.1] at h0
      have h1 : 1 + (Convex.minkowskiFun Ω x (x - y₁)).toReal = 1 := by
        have hexp := congr_arg Real.exp h0
        rwa [Real.exp_log (add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg),
          Real.exp_zero] at hexp
      have htr : (Convex.minkowskiFun Ω x (x - y₁)).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right
        (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
    have hm2 : Convex.minkowskiFun Ω x (x - y₂) = 0 := by
      have h0 : funkDist Ω y₂ x = 0 := le_antisymm hy₂.2 (funkDist_nonneg hopen hconv hy₂.1 hx)
      rw [funkDist_eq_log_one_add hopen hconv hx hy₂.1] at h0
      have h1 : 1 + (Convex.minkowskiFun Ω x (x - y₂)).toReal = 1 := by
        have hexp := congr_arg Real.exp h0
        rwa [Real.exp_log (add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg),
          Real.exp_zero] at hexp
      have htr : (Convex.minkowskiFun Ω x (x - y₂)).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right
        (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
    have hsub : x - (a • y₁ + b • y₂) = a • (x - y₁) + b • (x - y₂) := by
      calc
        x - (a • y₁ + b • y₂) = (a + b) • x - (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = a • (x - y₁) + b • (x - y₂) := by module
    have hm_zero : Convex.minkowskiFun Ω x (x - (a • y₁ + b • y₂)) = 0 := by
      refine le_antisymm ?_ zero_le
      rw [hsub]
      exact (Convex.minkowskiFun_convex_ineq hconv x (x - y₁) (x - y₂) ha hb hab).trans_eq
        (by simp [hm1, hm2])
    rw [funkDist_eq_log_one_add hopen hconv hx hy_mem, hm_zero]; simp
  · rw [funkBackwardClosedBall_eq_inter_vadd_smul hopen hconv hx hρ]
    exact hconv.inter (((hconv.closure.vadd (-x)).smul (-(Real.exp ρ - 1))).vadd x)

end FunkBallsAndConvexity

section SphereNonConvexityBenchmarks

private lemma norm_toLp_pair (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

/-- Negative benchmark: on the open unit disk $B(0, 1) \subseteq \mathbb{R}^2$, the forward Funk
sphere $S^+_{B(0, 1)}(0, \log 2)$ is not convex. -/
theorem not_convex_funkForwardSphere_unitDisk :
    ¬ Convex ℝ
      (funkForwardSphere (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 (Real.log 2)) := by
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hp_norm : ‖p‖ = 1 / 2 := by
    have hsq : ‖p‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by simpa [p] using norm_toLp_pair (1 / 2) 0
    nlinarith [norm_nonneg p]
  have hmem : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 / 2 →
      w ∈ funkForwardSphere D 0 (Real.log 2) := fun w hw ↦ by
    have hwD : w ∈ D := by rw [Metric.mem_ball, dist_zero_right, hw]; norm_num
    refine ⟨hwD, ?_⟩
    rw [funkDist_eq_neg_log_one_sub Metric.isOpen_ball (convex_ball 0 1)
        (Metric.mem_ball_self zero_lt_one) hwD,
      Convex.minkowskiFun_ball_center 0 zero_lt_one, sub_zero, div_one, hw,
      ENNReal.toReal_ofReal (by norm_num), show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
      Real.log_inv, neg_neg]
  have hp_mem : p ∈ funkForwardSphere D 0 (Real.log 2) := hmem p hp_norm
  have hnp_mem : -p ∈ funkForwardSphere D 0 (Real.log 2) := hmem (-p) (by rw [norm_neg, hp_norm])
  have hmid := hconv hp_mem hnp_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) = 0 := by module
  rw [hzero, mem_funkForwardSphere, funkDist_self] at hmid
  exact (Real.log_pos one_lt_two).ne hmid.2

/-- Negative benchmark: on the open unit disk $B(0, 1) \subseteq \mathbb{R}^2$, the backward Funk
sphere $S^-_{B(0, 1)}(0, \log (3 / 2))$ is not convex. -/
theorem not_convex_funkBackwardSphere_unitDisk :
    ¬ Convex ℝ
      (funkBackwardSphere (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 (Real.log (3 / 2))) := by
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hp_norm : ‖p‖ = 1 / 2 := by
    have hsq : ‖p‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by simpa [p] using norm_toLp_pair (1 / 2) 0
    nlinarith [norm_nonneg p]
  have hmem : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 / 2 →
      w ∈ funkBackwardSphere D 0 (Real.log (3 / 2)) := fun w hw ↦ by
    have hwD : w ∈ D := by rw [Metric.mem_ball, dist_zero_right, hw]; norm_num
    refine ⟨hwD, ?_⟩
    rw [funkDist_eq_log_one_add Metric.isOpen_ball (convex_ball 0 1)
        (Metric.mem_ball_self zero_lt_one) hwD,
      Convex.minkowskiFun_ball_center 0 zero_lt_one, zero_sub, norm_neg, hw,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hp_mem : p ∈ funkBackwardSphere D 0 (Real.log (3 / 2)) := hmem p hp_norm
  have hnp_mem : -p ∈ funkBackwardSphere D 0 (Real.log (3 / 2)) :=
    hmem (-p) (by rw [norm_neg, hp_norm])
  have hmid := hconv hp_mem hnp_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) = 0 := by module
  rw [hzero, mem_funkBackwardSphere, funkDist_self] at hmid
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne hmid.2

end SphereNonConvexityBenchmarks

/-! ### 6. Funk Spheres, Homotheties, Compactness, and Boundary Reconstruction -/

section FunkSpheresAndHomotheties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma minkowskiFun_sub_eq_one_iff_mem_frontier {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {z : E} :
    Convex.minkowskiFun Ω x (z - x) = 1 ↔ z ∈ frontier Ω := by
  have hx0 : (0 : E) ∈ (-x) +ᵥ Ω := by
    rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero]; exact hx
  have hsph := forwardESphere_minkowskiWeakMetric_one_eq_frontier_of_isOpen
    (hconv.vadd (-x)) (hopen.vadd (-x)) hx0
  have hfr_vadd : frontier ((-x) +ᵥ Ω) = (-x) +ᵥ frontier Ω := by
    have h := (Homeomorph.vadd (-x)).image_frontier Ω
    ext w
    have hw := Set.ext_iff.mp h w
    simp only [Homeomorph.vadd_apply, mem_image,
      mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hw ⊢
    exact hw.symm.trans ⟨fun ⟨u, hu, huw⟩ ↦ by subst huw; simpa using hu,
      fun hxw ↦ ⟨x + w, hxw, by abel⟩⟩
  have hz_mem : z - x ∈ frontier ((-x) +ᵥ Ω) ↔ z ∈ frontier Ω := by
    rw [hfr_vadd, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_sub_cancel]
  rw [← hz_mem, ← hsph, mem_forwardESphere, minkowskiWeakMetric_apply, sub_zero]
  have hvadd : Convex.minkowskiFun ((-x) +ᵥ Ω) 0 (z - x) = Convex.minkowskiFun Ω x (z - x) := by
    simp [Convex.minkowskiFun_eq_sInf_pos, vadd_vadd]
  rw [hvadd]

private lemma minkowskiFun_sub_eq_iff_mem_vadd_smul_frontier {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {c : ℝ} (hc : 0 < c) {y : E} :
    Convex.minkowskiFun Ω x (y - x) = ENNReal.ofReal c ↔
      y ∈ x +ᵥ (c • ((-x) +ᵥ frontier Ω)) := by
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
    ← minkowskiFun_sub_eq_one_iff_mem_frontier hopen hconv hx, add_sub_cancel_left,
    Convex.minkowskiFun_smul_of_pos Ω x (y - x) (inv_pos.mpr hc), ENNReal.ofReal_inv_of_pos hc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, ENNReal.inv_mul_cancel hc_ne ENNReal.ofReal_ne_top]
  · calc
      Convex.minkowskiFun Ω x (y - x) =
          ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * Convex.minkowskiFun Ω x (y - x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal c := by rw [h, mul_one]

private lemma funkDist_eq_iff_minkowskiFun_eq {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkDist Ω x y = ρ ↔
      Convex.minkowskiFun Ω x (y - x) = ENNReal.ofReal (1 - Real.exp (-ρ)) := by
  have hm_ne_top : Convex.minkowskiFun Ω x (y - x) ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
  have hm_lt1 : (Convex.minkowskiFun Ω x (y - x)).toReal < 1 :=
    Convex.toReal_minkowskiFun_sub_lt_one hopen hconv hx hy
  have hlam : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [funkDist_eq_neg_log_one_sub hopen hconv hx hy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hexp : Real.exp (Real.log (1 - (Convex.minkowskiFun Ω x (y - x)).toReal)) =
        Real.exp (-ρ) := by
      rw [← h, neg_neg]
    rw [Real.exp_log (sub_pos.mpr hm_lt1)] at hexp
    rw [← ENNReal.ofReal_toReal hm_ne_top]
    congr 1; linarith
  · have htr : (Convex.minkowskiFun Ω x (y - x)).toReal = 1 - Real.exp (-ρ) := by
      have ht := congr_arg ENNReal.toReal h
      rwa [ENNReal.toReal_ofReal hlam.le] at ht
    rw [htr, sub_sub_cancel, Real.log_exp, neg_neg]

private lemma funkDist_rev_eq_iff_minkowskiFun_eq {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkDist Ω y x = ρ ↔
      Convex.minkowskiFun Ω x (x - y) = ENNReal.ofReal (Real.exp ρ - 1) := by
  have hm_ne_top : Convex.minkowskiFun Ω x (x - y) ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
  have hlam : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)
  rw [funkDist_eq_log_one_add hopen hconv hx hy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hexp : Real.exp (Real.log (1 + (Convex.minkowskiFun Ω x (x - y)).toReal)) =
        Real.exp ρ := by
      rw [h]
    rw [Real.exp_log (add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg)] at hexp
    rw [← ENNReal.ofReal_toReal hm_ne_top]
    congr 1; linarith
  · have htr : (Convex.minkowskiFun Ω x (x - y)).toReal = Real.exp ρ - 1 := by
      have ht := congr_arg ENNReal.toReal h
      rwa [ENNReal.toReal_ofReal hlam.le] at ht
    rw [htr, add_sub_cancel, Real.log_exp]

private lemma vadd_smul_frontier_subset_of_lt_one {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    x +ᵥ (c • ((-x) +ᵥ frontier Ω)) ⊆ Ω :=
  (Set.vadd_set_mono (Set.smul_set_mono (Set.vadd_set_mono frontier_subset_closure))).trans
    (vadd_smul_closure_subset_of_lt_one hopen hconv hx hc0 hc1)

/-- Explicit Euclidean homothety formula for the forward Funk sphere when $\rho > 0$:
$S^+_\Omega(x, \rho) = x + (1 - e^{-\rho})(\partial\Omega - x)$. -/
theorem funkForwardSphere_eq_vadd_smul_of_pos {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkForwardSphere Ω x ρ = x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ frontier Ω)) := by
  have hlam0 : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlam1 : 1 - Real.exp (-ρ) < 1 := sub_lt_self 1 (Real.exp_pos (-ρ))
  have hsub : x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ frontier Ω)) ⊆ Ω :=
    vadd_smul_frontier_subset_of_lt_one hopen hconv hx hlam0 hlam1
  ext y
  rw [mem_funkForwardSphere]
  refine ⟨fun ⟨hy, heq⟩ ↦ (minkowskiFun_sub_eq_iff_mem_vadd_smul_frontier hopen hconv hx hlam0).mp
      ((funkDist_eq_iff_minkowskiFun_eq hopen hconv hx hy hρ).mp heq),
    fun hy_im ↦ ⟨hsub hy_im, (funkDist_eq_iff_minkowskiFun_eq hopen hconv hx (hsub hy_im) hρ).mpr
      ((minkowskiFun_sub_eq_iff_mem_vadd_smul_frontier hopen hconv hx hlam0).mpr hy_im)⟩⟩

/-- Radius-zero backward Funk sphere:
$S^-_\Omega(x, 0) = \{y \in \Omega \mid y = x \vee R(y, x) \subseteq \Omega\}$. -/
theorem funkBackwardSphere_zero {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) :
    funkBackwardSphere Ω x 0 = {y ∈ Ω | y = x ∨ Convex.euclideanRay y x ⊆ Ω} := by
  ext y
  simp only [mem_funkBackwardSphere, Set.mem_ofPred_eq]
  exact and_congr_right fun hy ↦ funkDist_eq_zero_iff hopen hconv hy hx

/-- Explicit affine-dilate formula for the backward Funk sphere when $\rho > 0$:
$S^-_\Omega(x, \rho) = \Omega \cap (x - (e^\rho - 1)(\partial\Omega - x))$. -/
theorem funkBackwardSphere_eq_inter_vadd_smul {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    funkBackwardSphere Ω x ρ = Ω ∩ (x +ᵥ (-(Real.exp ρ - 1) • ((-x) +ᵥ frontier Ω))) := by
  have hlam : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)
  ext y
  rw [mem_funkBackwardSphere, mem_inter_iff]
  refine and_congr_right fun hy ↦ ?_
  rw [funkDist_rev_eq_iff_minkowskiFun_eq hopen hconv hx hy hρ, neg_smul_vadd_mem_iff hlam,
    ← minkowskiFun_sub_eq_iff_mem_vadd_smul_frontier hopen hconv hx hlam]
  have hsub : (2 : ℝ) • x - y - x = x - y := by module
  rw [hsub]

/-- When $\Omega \subseteq E$ is open, convex, and bounded in a proper normed space (such as any
finite-dimensional normed space), every positive-radius forward Funk sphere $S^+_\Omega(x, \rho)$
is compact. -/
theorem isCompact_funkForwardSphere [ProperSpace E] {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsCompact (funkForwardSphere Ω x ρ) := by
  rw [funkForwardSphere_eq_vadd_smul_of_pos hopen hconv hx hρ]
  have hfront : IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded
    isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  exact ((hfront.vadd (-x)).smul (1 - Real.exp (-ρ))).vadd x

/-- When $\Omega \subseteq E$ is open, convex, and bounded in a proper normed space, every
nonnegative-radius forward Funk closed ball $\overline{B}^+_\Omega(x, \rho)$ is compact. -/
theorem isCompact_funkForwardClosedBall [ProperSpace E] {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsCompact (funkForwardClosedBall Ω x ρ) := by
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · have hzero : funkForwardClosedBall Ω x 0 = {x} := by
      ext y
      simp only [mem_funkForwardClosedBall, mem_singleton_iff]
      refine ⟨fun ⟨hy, hle⟩ ↦ ?_, fun h ↦ h.symm ▸ ⟨hx, by simp [funkDist_self]⟩⟩
      have h0 : funkEDist Ω ⟨x, hx⟩ ⟨y, hy⟩ = 0 := by
        rw [funkEDist_apply, ENNReal.ofReal_eq_zero]; exact hle
      have hmin : min (funkEDist Ω ⟨x, hx⟩ ⟨y, hy⟩) (funkEDist Ω ⟨y, hy⟩ ⟨x, hx⟩) = 0 := by
        rw [h0, zero_min]
      have hss : (⟨x, hx⟩ : Ω) = ⟨y, hy⟩ :=
        (isStronglySeparating_funkEDist hopen hconv hbdd).mp hmin
      exact (congr_arg Subtype.val hss).symm
    rw [hzero]; exact isCompact_singleton
  · rw [funkForwardClosedBall_eq_vadd_smul hopen hconv hx hpos]
    have hcl : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    exact ((hcl.vadd (-x)).smul (1 - Real.exp (-ρ))).vadd x

/-- Subtype-preimage compactness of positive-radius forward Funk spheres in $\Omega$. -/
theorem isCompact_preimage_val_funkForwardSphere [ProperSpace E] {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsCompact ((Subtype.val : Ω → E) ⁻¹' funkForwardSphere Ω x ρ) :=
  (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
    rw [Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right (fun _ hy ↦ (mem_funkForwardSphere.mp hy).1)]
    exact isCompact_funkForwardSphere hopen hconv hbdd hx hρ)

/-- Subtype-preimage compactness of nonnegative-radius forward Funk closed balls in $\Omega$. -/
theorem isCompact_preimage_val_funkForwardClosedBall [ProperSpace E] {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsCompact ((Subtype.val : Ω → E) ⁻¹' funkForwardClosedBall Ω x ρ) :=
  (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
    rw [Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right (fun _ hy ↦ (mem_funkForwardClosedBall.mp hy).1)]
    exact isCompact_funkForwardClosedBall hopen hconv hbdd hx hρ)

/-- When $\Omega$ is unbounded, every positive-radius forward Funk open ball $B^+_\Omega(x, \rho)$
is unbounded and hence non-compact. -/
theorem not_isCompact_funkForwardOpenBall_of_not_isBounded {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hunbdd : ¬ Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsCompact (funkForwardOpenBall Ω x ρ) := by
  intro hcomp
  apply hunbdd
  have hlam0 : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hball := hcomp.isBounded
  rw [funkForwardOpenBall_eq_vadd_smul hopen hconv hx hρ] at hball
  obtain ⟨r, hr⟩ := hball.subset_closedBall x
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max r 0 / (1 - Real.exp (-ρ)) + ‖x‖, fun y hy ↦ ?_⟩
  have hmem : x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ y)) ∈
      x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ Ω)) :=
    Set.vadd_mem_vadd_set (Set.smul_mem_smul_set (Set.vadd_mem_vadd_set hy))
  have hdist := hr hmem
  rw [Metric.mem_closedBall, dist_eq_norm, vadd_eq_add, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hlam0.le, vadd_eq_add, neg_add_eq_sub] at hdist
  have hyx : ‖y - x‖ ≤ max r 0 / (1 - Real.exp (-ρ)) := by
    rw [le_div_iff₀' hlam0]
    exact hdist.trans (le_max_left r 0)
  calc
    ‖y‖ = ‖(y - x) + x‖ := by abel_nf
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ max r 0 / (1 - Real.exp (-ρ)) + ‖x‖ := add_le_add_left hyx _

/-- When $\Omega$ is unbounded, every positive-radius forward Funk closed ball
$\overline{B}^+_\Omega(x, \rho)$ is unbounded and hence non-compact. -/
theorem not_isCompact_funkForwardClosedBall_of_not_isBounded {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hunbdd : ¬ Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsCompact (funkForwardClosedBall Ω x ρ) := by
  intro hcomp
  apply hunbdd
  have hlam0 : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hball := hcomp.isBounded
  rw [funkForwardClosedBall_eq_vadd_smul hopen hconv hx hρ] at hball
  obtain ⟨r, hr⟩ := hball.subset_closedBall x
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max r 0 / (1 - Real.exp (-ρ)) + ‖x‖, fun y hy ↦ ?_⟩
  have hmem : x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ y)) ∈
      x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ closure Ω)) :=
    Set.vadd_mem_vadd_set (Set.smul_mem_smul_set (Set.vadd_mem_vadd_set (subset_closure hy)))
  have hdist := hr hmem
  rw [Metric.mem_closedBall, dist_eq_norm, vadd_eq_add, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hlam0.le, vadd_eq_add, neg_add_eq_sub] at hdist
  have hyx : ‖y - x‖ ≤ max r 0 / (1 - Real.exp (-ρ)) := by
    rw [le_div_iff₀' hlam0]
    exact hdist.trans (le_max_left r 0)
  calc
    ‖y‖ = ‖(y - x) + x‖ := by abel_nf
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ max r 0 / (1 - Real.exp (-ρ)) + ‖x‖ := add_le_add_left hyx _

/-- When $\Omega$ is unbounded, every positive-radius backward Funk open ball
$B^-_\Omega(x, \rho)$ is non-compact. -/
theorem not_isCompact_funkBackwardOpenBall_of_not_isBounded {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hunbdd : ¬ Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsCompact (funkBackwardOpenBall Ω x ρ) := by
  intro hcomp
  have hcl_ball : IsClosed (funkBackwardOpenBall Ω x ρ) := hcomp.isClosed
  obtain ⟨r, hr⟩ := hcomp.isBounded.subset_closedBall x
  have hlam : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)
  have hex_z : ∃ z ∈ Ω, max r 0 < ‖z - x‖ := by
    by_contra hall
    push Not at hall
    apply hunbdd
    refine isBounded_iff_forall_norm_le.mpr ⟨max r 0 + ‖x‖, fun z hz ↦ ?_⟩
    calc
      ‖z‖ = ‖(z - x) + x‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ max r 0 + ‖x‖ := add_le_add_left (hall z hz) _
  obtain ⟨z, hz, hz_norm⟩ := hex_z
  have hz_not_ball : z ∉ funkBackwardOpenBall Ω x ρ := fun hz_mem ↦ by
    have hdist := hr hz_mem
    rw [Metric.mem_closedBall, dist_eq_norm] at hdist
    linarith [le_max_left r 0]
  set S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | x + s • (z - x) ∈ funkBackwardOpenBall Ω x ρ}
  have hx_ball : x ∈ funkBackwardOpenBall Ω x ρ := by
    rw [mem_funkBackwardOpenBall]
    exact ⟨hx, by simpa [funkDist_self] using hρ⟩
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hx_ball⟩
  have hbddS : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup S
  have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hbddS h0S, csSup_le ⟨0, h0S⟩ fun _ hs ↦ hs.1.2⟩
  have hs₀_mem : x + s₀ • (z - x) ∈ funkBackwardOpenBall Ω x ρ := by
    have hcl_pt : x + s₀ • (z - x) ∈ closure (funkBackwardOpenBall Ω x ρ) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hzu : ‖z - x‖ = 0
      · refine ⟨x, hx_ball, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hzu, mul_zero]
        exact hε
      · have hnorm_pos : 0 < ‖z - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzu)
        obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
          (sub_lt_self s₀ (div_pos hε hnorm_pos))
        refine ⟨x + s • (z - x), hsS.2, ?_⟩
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (le_csSup hbddS hsS))]
        have hlt_mul : (s₀ - s) * ‖z - x‖ < ε := by
          rw [← lt_div_iff₀ hnorm_pos]; linarith
        exact hlt_mul
    rwa [hcl_ball.closure_eq] at hcl_pt
  have hs₀_lt_one : s₀ < 1 := lt_of_le_of_ne hs₀_Icc.2 fun h1 ↦ by
    have hz_eq : x + (1 : ℝ) • (z - x) = z := by simp
    exact hz_not_ball (hz_eq ▸ (h1 ▸ hs₀_mem))
  have hcont_map : Continuous (fun s : ℝ ↦ x + s • (z - x)) := by fun_prop
  have hopen_ball : IsOpen (funkBackwardOpenBall Ω x ρ) := by
    rw [funkBackwardOpenBall_eq_inter_vadd_smul hopen hconv hx hρ]
    exact hopen.inter
      ((isOpenMap_smul₀ (neg_ne_zero.mpr hlam.ne') _ (hopen.vadd (-x))).vadd x)
  have hnhds : {s : ℝ | x + s • (z - x) ∈ funkBackwardOpenBall Ω x ρ} ∈ nhds s₀ :=
    hcont_map.continuousAt.preimage_mem_nhds (hopen_ball.mem_nhds hs₀_mem)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
  set s₁ : ℝ := min 1 (s₀ + δ / 2)
  have hs₀_lt_s₁ : s₀ < s₁ := lt_min hs₀_lt_one (by linarith)
  have hs₁_S : s₁ ∈ S := by
    refine ⟨⟨hs₀_Icc.1.trans hs₀_lt_s₁.le, min_le_left 1 _⟩, hδ_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀_lt_s₁)]
    have : s₁ ≤ s₀ + δ / 2 := min_le_right 1 _
    linarith
  exact (le_csSup hbddS hs₁_S).not_gt hs₀_lt_s₁

/-- Sufficient condition for closedness of a positive-radius backward Funk sphere in $E$:
if $x - (e^\rho - 1)(\partial\Omega - x) \subseteq \Omega$, then $S^-_\Omega(x, \rho)$ is
closed in $E$. -/
theorem isClosed_funkBackwardSphere_of_subset {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : x +ᵥ (-(Real.exp ρ - 1) • ((-x) +ᵥ frontier Ω)) ⊆ Ω) :
    IsClosed (funkBackwardSphere Ω x ρ) := by
  have hlam : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)
  rw [funkBackwardSphere_eq_inter_vadd_smul hopen hconv hx hρ, inter_eq_self_of_subset_right hsub]
  exact (((Homeomorph.smulOfNeZero _ (neg_ne_zero.mpr hlam.ne')).isClosed_image.mpr
    (isClosed_frontier.vadd (-x)))).vadd x

/-- Sufficient condition for compactness of a positive-radius backward Funk sphere in a proper
normed space: if $\Omega$ is bounded and $x - (e^\rho - 1)(\partial\Omega - x) \subseteq \Omega$,
then $S^-_\Omega(x, \rho)$ is compact. -/
theorem isCompact_funkBackwardSphere_of_subset [ProperSpace E] {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : x +ᵥ (-(Real.exp ρ - 1) • ((-x) +ᵥ frontier Ω)) ⊆ Ω) :
    IsCompact (funkBackwardSphere Ω x ρ) := by
  rw [funkBackwardSphere_eq_inter_vadd_smul hopen hconv hx hρ, inter_eq_self_of_subset_right hsub]
  have hfront : IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded
    isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  exact ((hfront.vadd (-x)).smul (-(Real.exp ρ - 1))).vadd x

/-- Non-compact backward Funk sphere witness: on the open unit disk $D = B(0, 1) \subseteq
\mathbb{R}^2$ centered at $x = (1/2, 0)$ with radius $\rho = \log 2$, the backward Funk sphere
$S^-_D(x, \log 2)$ is not closed in $\mathbb{R}^2$ and hence not compact. -/
theorem not_isCompact_funkBackwardSphere_unitDisk :
    ¬ IsCompact (funkBackwardSphere (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (WithLp.toLp 2 ![1 / 2, 0]) (Real.log 2)) := by
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  intro hcomp
  have hcl : IsClosed (funkBackwardSphere D x (Real.log 2)) := hcomp.isClosed
  have hp_norm : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 ^ 2 := by
      have h0 := norm_toLp_pair (1 / 2) (Real.sqrt 3 / 2)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      dsimp [p] at h0 ⊢; linarith
    nlinarith [norm_nonneg p]
  have hp_not_D : p ∉ D := by
    rw [Metric.mem_ball, dist_zero_right, hp_norm]; exact lt_irrefl 1
  have hxD : x ∈ D := by
    rw [Metric.mem_ball, dist_zero_right]
    have h0 := norm_toLp_pair (1 / 2) 0
    dsimp [x] at h0 ⊢; nlinarith [norm_nonneg x]
  have hp_cl : p ∈ closure (funkBackwardSphere D x (Real.log 2)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (1 / 4) (ε ^ 2 / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ ε ^ 2 / 4 := min_le_right _ _
    set u : ℝ := 1 / 2 + δ
    set v : ℝ := Real.sqrt (1 - u ^ 2)
    have hu_gt : 1 / 2 < u := by dsimp [u]; linarith
    have hu_lt : u < 1 := by dsimp [u]; linarith
    have hv_sq : v ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by nlinarith)
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - u, v]
    have hw_sq : ‖w‖ ^ 2 = 2 - 2 * u := by
      have h0 := norm_toLp_pair (1 - u) v
      dsimp [w] at h0 ⊢; linarith
    have hwD : w ∈ D := by
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg w]
    have hsph_eq := funkBackwardSphere_eq_inter_vadd_smul
      Metric.isOpen_ball (convex_ball 0 1) hxD (Real.log_pos one_lt_two)
    have hexp2 : Real.exp (Real.log 2) - 1 = 1 := by
      rw [Real.exp_log zero_lt_two]; norm_num
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, -v]
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by
        have h0 := norm_toLp_pair u (-v)
        dsimp [z] at h0 ⊢; linarith
      nlinarith [norm_nonneg z]
    have hz_fr : z ∈ frontier D := by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
        dist_zero_right]
      exact hz_norm
    have hw_sph : w ∈ funkBackwardSphere D x (Real.log 2) := by
      rw [hsph_eq, hexp2]
      refine ⟨hwD, ⟨-(1 : ℝ) • ((-x) +ᵥ z), ⟨(-x) +ᵥ z, ⟨z, hz_fr, rfl⟩, rfl⟩, ?_⟩⟩
      ext i; fin_cases i
      · simp [x, w, z]; ring
      · simp [x, w, z]
    have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hv_diff_sq : (Real.sqrt 3 / 2 - v) ^ 2 ≤ δ := by
      have hsum_ge : Real.sqrt 3 / 2 + v ≥ 1 := by
        have h3 : Real.sqrt 3 > 1 := by nlinarith [h3_sq, Real.sqrt_nonneg 3]
        have hv_half : v > 1 / 2 := by
          have hv4 : (1 / 2 : ℝ) ^ 2 < v ^ 2 := by dsimp [u] at hv_sq; nlinarith
          nlinarith
        linarith
      have hprod : (Real.sqrt 3 / 2 - v) * (Real.sqrt 3 / 2 + v) = 3 / 4 - v ^ 2 := by
        calc
          (Real.sqrt 3 / 2 - v) * (Real.sqrt 3 / 2 + v) = Real.sqrt 3 ^ 2 / 4 - v ^ 2 := by ring
          _ = 3 / 4 - v ^ 2 := by rw [h3_sq]
      have h34 : 3 / 4 - v ^ 2 = u ^ 2 - 1 / 4 := by linarith
      have hu2 : u ^ 2 - 1 / 4 = δ + δ ^ 2 := by dsimp [u]; ring
      have hnonneg : 0 ≤ Real.sqrt 3 / 2 - v := by
        have hle : v ≤ Real.sqrt 3 / 2 := by
          have : v ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by nlinarith
          nlinarith [Real.sqrt_nonneg 3]
        linarith
      nlinarith
    have hpw_sq : ‖p - w‖ ^ 2 < ε ^ 2 := by
      have hsub : p - w = WithLp.toLp 2 ![δ, Real.sqrt 3 / 2 - v] := by
        ext i; fin_cases i
        · simp [p, w, u]; ring
        · simp [p, w, u]
      rw [hsub]
      have h0 := norm_toLp_pair δ (Real.sqrt 3 / 2 - v)
      nlinarith
    refine ⟨w, hw_sph, ?_⟩
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (p - w)]
  have hp_mem : p ∈ funkBackwardSphere D x (Real.log 2) := by
    rwa [hcl.closure_eq] at hp_cl
  exact hp_not_D hp_mem.1

/-- Local boundary reconstruction: for any $x \in \Omega$ and any $\rho > 0$, the boundary
$\partial\Omega$ is reconstructed from the forward Funk sphere $S^+_\Omega(x, \rho)$ by the
Euclidean homothety of center $x$ and factor $(1 - e^{-\rho})^{-1}$. -/
theorem frontier_eq_vadd_inv_smul_funkForwardSphere {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    frontier Ω = x +ᵥ ((1 - Real.exp (-ρ))⁻¹ • ((-x) +ᵥ funkForwardSphere Ω x ρ)) := by
  have hlam0 : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [funkForwardSphere_eq_vadd_smul_of_pos hopen hconv hx hρ]
  ext z
  simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_smul_set_iff_inv_smul_mem₀ hlam0.ne',
    mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hlam0.ne'),
    inv_inv, neg_neg, add_sub_cancel_left, inv_smul_smul₀ hlam0.ne', add_sub_cancel]

/-- Positive affine dilatation
$\Psi(z) = e^{-\rho'} x' + \frac{1 - e^{-\rho'}}{1 - e^{-\rho}}(z - e^{-\rho} x)$
sending the forward Funk sphere $S^+_\Omega(x, \rho)$ onto $S^+_\Omega(x', \rho')$. -/
noncomputable def funkSphereDilatation (x x' : E) (ρ ρ' : ℝ) (z : E) : E :=
  Real.exp (-ρ') • x' + ((1 - Real.exp (-ρ')) / (1 - Real.exp (-ρ))) • (z - Real.exp (-ρ) • x)

lemma funkSphereDilatation_def (x x' : E) (ρ ρ' : ℝ) (z : E) :
    funkSphereDilatation x x' ρ ρ' z =
      Real.exp (-ρ') • x' +
        ((1 - Real.exp (-ρ')) / (1 - Real.exp (-ρ))) • (z - Real.exp (-ρ) • x) := rfl

/-- For any $x, x' \in \Omega$ and $\rho, \rho' > 0$, `funkSphereDilatation x x' ρ ρ'` maps
$S^+_\Omega(x, \rho)$ bijectively onto $S^+_\Omega(x', \rho')$. -/
theorem bijOn_funkSphereDilatation {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x x' : E} (hx : x ∈ Ω) (hx' : x' ∈ Ω) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    Set.BijOn (funkSphereDilatation x x' ρ ρ')
      (funkForwardSphere Ω x ρ) (funkForwardSphere Ω x' ρ') := by
  have hlam : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlam' : 0 < 1 - Real.exp (-ρ') := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hratio : (1 - Real.exp (-ρ')) / (1 - Real.exp (-ρ)) ≠ 0 :=
    div_ne_zero hlam'.ne' hlam.ne'
  rw [funkForwardSphere_eq_vadd_smul_of_pos hopen hconv hx hρ,
    funkForwardSphere_eq_vadd_smul_of_pos hopen hconv hx' hρ']
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(1 - Real.exp (-ρ')) • ((-x') +ᵥ w),
      ⟨(-x') +ᵥ w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    simp only [funkSphereDilatation_def, vadd_eq_add]
    have h1 : x + (1 - Real.exp (-ρ)) • (-x + w) - Real.exp (-ρ) • x =
        (1 - Real.exp (-ρ)) • w := by module
    rw [h1, smul_smul, div_mul_cancel₀ _ hlam.ne']
    module
  · intro z₁ _ z₂ _ heq
    simp only [funkSphereDilatation_def, add_right_inj] at heq
    exact sub_left_injective (smul_right_injective E hratio heq)
  · rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x +ᵥ ((1 - Real.exp (-ρ)) • ((-x) +ᵥ w)),
      ⟨(1 - Real.exp (-ρ)) • ((-x) +ᵥ w), ⟨(-x) +ᵥ w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    simp only [funkSphereDilatation_def, vadd_eq_add]
    have h1 : x + (1 - Real.exp (-ρ)) • (-x + w) - Real.exp (-ρ) • x =
        (1 - Real.exp (-ρ)) • w := by module
    rw [h1, smul_smul, div_mul_cancel₀ _ hlam.ne']
    module

/-- When $\rho = \rho'$, `funkSphereDilatation x x' ρ ρ` reduces to the translation
$z \mapsto z + e^{-\rho}(x' - x)$. -/
theorem funkSphereDilatation_eq_translation (x x' : E) {ρ : ℝ} (hρ : 0 < ρ) (z : E) :
    funkSphereDilatation x x' ρ ρ z = z + Real.exp (-ρ) • (x' - x) := by
  have hlam : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [funkSphereDilatation_def, div_self hlam.ne', one_smul]
  module

/-- Center non-preservation: for $x' \ne 0$ and $\rho > 0$, the positive affine dilatation
sending $S^+_\Omega(0, \rho)$ onto $S^+_\Omega(x', \rho)$ maps $0$ to $e^{-\rho} x' \ne x'$. -/
theorem funkSphereDilatation_zero_ne_of_ne {x' : E} (hx' : x' ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    funkSphereDilatation 0 x' ρ ρ 0 ≠ x' := by
  have hlam : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [funkSphereDilatation_eq_translation 0 x' hρ, sub_zero, zero_add]
  intro heq
  have hsmul : (1 - Real.exp (-ρ)) • x' = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsmul with h0 | h0
  · exact hlam.ne' h0
  · exact hx' h0

end FunkSpheresAndHomotheties

/-! ### 7. Geodesic Convexity of Funk Balls on Bounded Strictly Convex Domains -/

section GeodesicConvexityOfBalls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a bounded strictly convex open domain $\Omega \subseteq E$, every forward Funk open ball
$B^+_\Omega(x, \rho)$ is weakly geodesically convex for `funkEDist Ω`. -/
theorem isWeakGeodesicallyConvex_funkForwardOpenBall {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    IsWeakGeodesicallyConvex (funkEDist Ω)
      ((Subtype.val : Ω → E) ⁻¹' funkForwardOpenBall Ω x ρ) :=
  (convex_iff_isWeakGeodesicallyConvex_preimage_funkEDist hsc hbdd
    (fun _ hy ↦ (mem_funkForwardOpenBall.mp hy).1)).mp
    (convex_funkForwardOpenBall hsc.isOpen hsc.convex hx ρ)

/-- On a bounded strictly convex open domain $\Omega \subseteq E$, every backward Funk open ball
$B^-_\Omega(x, \rho)$ is weakly geodesically convex for `funkEDist Ω`. -/
theorem isWeakGeodesicallyConvex_funkBackwardOpenBall {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    IsWeakGeodesicallyConvex (funkEDist Ω)
      ((Subtype.val : Ω → E) ⁻¹' funkBackwardOpenBall Ω x ρ) :=
  (convex_iff_isWeakGeodesicallyConvex_preimage_funkEDist hsc hbdd
    (fun _ hy ↦ (mem_funkBackwardOpenBall.mp hy).1)).mp
    (convex_funkBackwardOpenBall hsc.isOpen hsc.convex hx ρ)

/-- On a bounded strictly convex open domain $\Omega \subseteq E$, every forward Funk closed ball
$\overline{B}^+_\Omega(x, \rho)$ is weakly geodesically convex for `funkEDist Ω`. -/
theorem isWeakGeodesicallyConvex_funkForwardClosedBall {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    IsWeakGeodesicallyConvex (funkEDist Ω)
      ((Subtype.val : Ω → E) ⁻¹' funkForwardClosedBall Ω x ρ) :=
  (convex_iff_isWeakGeodesicallyConvex_preimage_funkEDist hsc hbdd
    (fun _ hy ↦ (mem_funkForwardClosedBall.mp hy).1)).mp
    (convex_funkForwardClosedBall hsc.isOpen hsc.convex hx ρ)

/-- On a bounded strictly convex open domain $\Omega \subseteq E$, every backward Funk closed ball
$\overline{B}^-_\Omega(x, \rho)$ is weakly geodesically convex for `funkEDist Ω`. -/
theorem isWeakGeodesicallyConvex_funkBackwardClosedBall {Ω : Set E}
    (hsc : Convex.IsStrictlyConvexDomain Ω) (hbdd : Bornology.IsBounded Ω)
    {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    IsWeakGeodesicallyConvex (funkEDist Ω)
      ((Subtype.val : Ω → E) ⁻¹' funkBackwardClosedBall Ω x ρ) :=
  (convex_iff_isWeakGeodesicallyConvex_preimage_funkEDist hsc hbdd
    (fun _ hy ↦ (mem_funkBackwardClosedBall.mp hy).1)).mp
    (convex_funkBackwardClosedBall hsc.isOpen hsc.convex hx ρ)

end GeodesicConvexityOfBalls

end Metric

end
