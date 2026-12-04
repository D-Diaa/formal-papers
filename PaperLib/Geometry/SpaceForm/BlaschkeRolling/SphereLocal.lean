module

public import PaperLib.Geometry.SpaceForm.LambdaBall

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Local $\lambda$-Convexity and Local Support Geometry on Spherical Space Forms

Local and global $\lambda$-convexity definitions, unit-sphere coordinate and curvature-rescaling
helpers, equivalence between local frontier support and local body support, and local quadratic
support convexity on `SpaceForm.SphereSpace n c` ($n \ge 2$, $c > 0$, $\lambda > 0$).

## Main declarations

* `SpaceForm.IsLocallyLambdaConvexSphere`, `SpaceForm.isLocallyLambdaConvexSphere_def`,
  `SpaceForm.isLocallyLambdaConvexSphere_iff`: local $\lambda$-convexity on `SphereSpace n c`.
* `SpaceForm.IsGloballyLambdaConvexSphere`, `SpaceForm.isGloballyLambdaConvexSphere_def`,
  `SpaceForm.isGloballyLambdaConvexSphere_iff`,
  `SpaceForm.IsGloballyLambdaConvexSphere.isLocallyLambdaConvex`: global $\lambda$-convexity
  and its implication to local $\lambda$-convexity.
* `SpaceForm.projSphere`, `SpaceForm.coe_val_projSphere`, `SpaceForm.continuous_mkSphere`,
  `SpaceForm.continuous_sphereSpace_coe_val`, `SpaceForm.tendsto_sphereSpace_of_val`:
  unit-sphere projection and continuity helpers.
* `SpaceForm.toUnitSphere`, `SpaceForm.dist_toUnitSphere`,
  `SpaceForm.sphereLambdaRadius_one_div_sqrt`, `SpaceForm.toUnitSphere_sphereLambdaBall`,
  `SpaceForm.isSphereConvexBody_toUnitSphere_image`,
  `SpaceForm.isLocallyLambdaConvexSphere_toUnitSphere_image`: curvature rescaling to
  `SphereSpace n 1`.
* `SpaceForm.isLocallyLambdaConvexSphere_iff_local_body`: equivalence between local frontier
  and local body containment in a supporting spherical $\lambda$-ball.
* `SpaceForm.closure_interior_eq_of_isSphereConvexBody`: every spherical convex body equals
  the closure of its interior.
* `SpaceForm.inner_ge_cos_mul_of_local_sphereBall`: linearized support inequality implied by
  local containment in a supporting spherical $\lambda$-ball.
* `SpaceForm.convexOn_of_local_quadratic_support`,
  `SpaceForm.antitoneOn_of_convexOn_bddAbove_Ici`: convexity from local quadratic lower
  support and asymptotic monotonicity.
-/

public section
noncomputable section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Local and global $\lambda$-convexity definitions -/

section LambdaConvexDefs

variable {n : ℕ}

/-- A subset `K` of `SphereSpace n c` ($c > 0$) is *locally $\lambda$-convex* if every boundary
point $p \in \partial K$ admits a supporting spherical $\lambda$-ball of radius
`sphereLambdaRadius c lam` passing through $p$ and containing $U \cap \partial K$ for some
neighborhood $U$ of $p$. -/
def IsLocallyLambdaConvexSphere (c lam : ℝ) (K : Set (SphereSpace n c)) : Prop :=
  ∀ p ∈ frontier K, ∃ z : SphereSpace n c, ∃ U ∈ 𝓝 p,
    p ∈ Metric.sphere z (sphereLambdaRadius c lam) ∧
      U ∩ frontier K ⊆ sphereLambdaBall c lam z

/-- Definitional unfolding of `SpaceForm.IsLocallyLambdaConvexSphere`. -/
theorem isLocallyLambdaConvexSphere_def (c lam : ℝ) (K : Set (SphereSpace n c)) :
    IsLocallyLambdaConvexSphere c lam K = ∀ p ∈ frontier K, ∃ z : SphereSpace n c, ∃ U ∈ 𝓝 p,
      p ∈ Metric.sphere z (sphereLambdaRadius c lam) ∧
        U ∩ frontier K ⊆ sphereLambdaBall c lam z := by rfl

/-- Characterization of `SpaceForm.IsLocallyLambdaConvexSphere`. -/
@[simp, grind =]
theorem isLocallyLambdaConvexSphere_iff {c lam : ℝ} {K : Set (SphereSpace n c)} :
    IsLocallyLambdaConvexSphere c lam K ↔ ∀ p ∈ frontier K, ∃ z : SphereSpace n c, ∃ U ∈ 𝓝 p,
      p ∈ Metric.sphere z (sphereLambdaRadius c lam) ∧
        U ∩ frontier K ⊆ sphereLambdaBall c lam z := Iff.rfl

/-- A subset `K` of `SphereSpace n c` ($c > 0$) is *globally $\lambda$-convex* if every boundary
point $p \in \partial K$ admits a supporting spherical $\lambda$-ball of radius
`sphereLambdaRadius c lam` passing through $p$ and containing all of $K$. -/
def IsGloballyLambdaConvexSphere (c lam : ℝ) (K : Set (SphereSpace n c)) : Prop :=
  ∀ p ∈ frontier K, ∃ z : SphereSpace n c,
    p ∈ Metric.sphere z (sphereLambdaRadius c lam) ∧ K ⊆ sphereLambdaBall c lam z

/-- Definitional unfolding of `SpaceForm.IsGloballyLambdaConvexSphere`. -/
theorem isGloballyLambdaConvexSphere_def (c lam : ℝ) (K : Set (SphereSpace n c)) :
    IsGloballyLambdaConvexSphere c lam K = ∀ p ∈ frontier K, ∃ z : SphereSpace n c,
      p ∈ Metric.sphere z (sphereLambdaRadius c lam) ∧ K ⊆ sphereLambdaBall c lam z := by rfl

/-- Characterization of `SpaceForm.IsGloballyLambdaConvexSphere`. -/
@[simp, grind =]
theorem isGloballyLambdaConvexSphere_iff {c lam : ℝ} {K : Set (SphereSpace n c)} :
    IsGloballyLambdaConvexSphere c lam K ↔ ∀ p ∈ frontier K, ∃ z : SphereSpace n c,
      p ∈ Metric.sphere z (sphereLambdaRadius c lam) ∧
        K ⊆ sphereLambdaBall c lam z := Iff.rfl

/-- Every closed globally $\lambda$-convex set in `SphereSpace n c` is locally $\lambda$-convex. -/
theorem IsGloballyLambdaConvexSphere.isLocallyLambdaConvex {c lam : ℝ} {K : Set (SphereSpace n c)}
    (hK_closed : IsClosed K) (h : IsGloballyLambdaConvexSphere c lam K) :
    IsLocallyLambdaConvexSphere c lam K := fun p hp ↦
  let ⟨z, hpz, hKz⟩ := h p hp
  ⟨z, univ, univ_mem, hpz, by
    rw [univ_inter]; exact (frontier_subset_iff_isClosed.mpr hK_closed).trans hKz⟩

end LambdaConvexDefs

/-! ### Unit-sphere helpers, curvature rescaling, and local-body equivalence -/

section LocalBodyEquiv

private abbrev En (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- Every nonzero Euclidean vector normalizes onto the unit sphere. -/
theorem unit_sphere_mem_of_ne_zero {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Radial projection of a nonzero vector in `ℝ^{n+1}` onto `SphereSpace n c`. -/
def projSphere {n : ℕ} {c : ℝ} (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    SphereSpace n c :=
  ⟨⟨‖v‖⁻¹ • v, unit_sphere_mem_of_ne_zero hv⟩⟩

/-- Ambient vector formula for `SpaceForm.projSphere`. -/
@[simp, grind =]
theorem coe_val_projSphere {n : ℕ} {c : ℝ} (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    ((projSphere (n := n) (c := c) v hv).val : EuclideanSpace ℝ (Fin (n + 1))) = ‖v‖⁻¹ • v := by
  rfl

/-- Constructing a point in `SphereSpace n c` from a continuous unit-norm map is continuous. -/
theorem continuous_mkSphere {α : Type*} [TopologicalSpace α] {n : ℕ} {c : ℝ}
    {f : α → EuclideanSpace ℝ (Fin (n + 1))} (hf : Continuous f)
    (h1 : ∀ a, f a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Continuous (fun a ↦ (⟨⟨f a, h1 a⟩⟩ : SphereSpace n c)) := by
  simpa only [comp_def, SphereSpace.toSphereHomeomorph_symm_apply] using
    (SphereSpace.toSphereHomeomorph n c).symm.continuous.comp (Continuous.subtype_mk hf h1)

/-- The ambient vector inclusion `SphereSpace n c → ℝ^{n+1}` is continuous. -/
theorem continuous_sphereSpace_coe_val (n : ℕ) (c : ℝ) :
    Continuous (fun x : SphereSpace n c ↦ (x.val : EuclideanSpace ℝ (Fin (n + 1)))) := by
  simpa only [comp_def, SphereSpace.toSphereHomeomorph_apply] using
    continuous_subtype_val.comp (SphereSpace.toSphereHomeomorph n c).continuous

/-- Convergence in `SphereSpace n c` follows from convergence of ambient unit vectors. -/
theorem tendsto_sphereSpace_of_val {α : Type*} {l : Filter α} {n : ℕ} {c : ℝ}
    {f : α → SphereSpace n c} {y : SphereSpace n c}
    (hf : Tendsto (fun a ↦ ((f a).val : EuclideanSpace ℝ (Fin (n + 1)))) l (𝓝 (y.val : _))) :
    Tendsto f l (𝓝 y) := by
  simpa only [comp_def, SphereSpace.toSphereHomeomorph_symm_apply] using
    ((SphereSpace.toSphereHomeomorph n c).symm.continuous.tendsto y.val).comp
      (tendsto_subtype_rng.mpr hf)

private lemma tendsto_projSphere_if {α : Type*} {l : Filter α} {n : ℕ} {c : ℝ} {v : α → En n}
    {y z₀ : SphereSpace n c} (hv : Tendsto v l (𝓝 (y.val : En n))) (hne : ∀ᶠ a in l, v a ≠ 0) :
    Tendsto (fun a ↦ if h : v a ≠ 0 then projSphere (c := c) (v a) h else z₀) l (𝓝 y) := by
  refine tendsto_sphereSpace_of_val (Tendsto.congr' ?_
    (by simpa only [y.norm_val, inv_one, one_smul] using
      (hv.norm.inv₀ (by rw [y.norm_val]; exact one_ne_zero)).smul hv))
  filter_upwards [hne] with a ha; simp [ha]

private lemma eventually_projSphere_mem_interior {n : ℕ} {c : ℝ} {K : Set (SphereSpace n c)}
    {p q : SphereSpace n c} (hq : q ∈ interior K) {g : SphereSpace n c → En n}
    (hg_cont : Continuous g) (hg_p : g p = q.val) :
    ∀ᶠ x in 𝓝 p, ∃ hx : g x ≠ 0, projSphere (c := c) (g x) hx ∈ interior K := by
  have hg_ne : g p ≠ 0 := hg_p ▸ q.val_ne_zero
  have hopen : IsOpen {x : SphereSpace n c | g x ≠ 0} := isOpen_ne.preimage hg_cont
  have hnorm_cont : ContinuousOn (fun x ↦ ‖g x‖⁻¹ • g x) {x | g x ≠ 0} :=
    (hg_cont.continuousOn.norm.inv₀ fun _ ↦ norm_ne_zero_iff.mpr).smul hg_cont.continuousOn
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ :=
    isOpen_induced_iff.mp ((SphereSpace.toSphereHomeomorph n c).isOpenMap _ isOpen_interior)
  have hp_in : ‖g p‖⁻¹ • g p ∈ W₀ := by
    simpa [hg_p, q.norm_val] using (hW₀_eq ▸
      ⟨q, hq, SphereSpace.toSphereHomeomorph_apply _⟩ : q.val ∈ Subtype.val ⁻¹' W₀)
  filter_upwards [(hnorm_cont.continuousAt (hopen.mem_nhds hg_ne)).preimage_mem_nhds
      (hW₀_open.mem_nhds hp_in), hopen.mem_nhds hg_ne] with x hxW₀ hxne
  rcases (hW₀_eq ▸ hxW₀ : (projSphere (c := c) (g x) hxne).val ∈
      (SphereSpace.toSphereHomeomorph n c) '' interior K) with ⟨y', hy', hy'eq⟩
  rw [SphereSpace.toSphereHomeomorph_apply] at hy'eq; exact ⟨hxne, SphereSpace.ext hy'eq ▸ hy'⟩

/-- Positivity, acute-angle bound, trigonometric positivity, and cotangent identity for
`sphereLambdaRadius 1 lam` when `0 < lam`. -/
theorem sphereLambdaRadius_one_props {lam : ℝ} (hlam : 0 < lam) :
    0 < sphereLambdaRadius 1 lam ∧ sphereLambdaRadius 1 lam < Real.pi / 2 ∧
      0 < Real.sin (sphereLambdaRadius 1 lam) ∧ 0 < Real.cos (sphereLambdaRadius 1 lam) ∧
      Real.cos (sphereLambdaRadius 1 lam) / Real.sin (sphereLambdaRadius 1 lam) = lam := by
  have hR0 := sphereLambdaRadius_pos zero_lt_one hlam
  have hRpi : sphereLambdaRadius 1 lam < Real.pi / 2 := by
    simpa [Real.sqrt_one] using sphereLambdaRadius_lt_pi_div_two_sqrt (c := 1) (lam := lam) one_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi hR0 (by linarith [Real.pi_pos])
  have h := curvatureCosine_sphereLambdaRadius zero_lt_one hlam
  rw [TauCeti.curvatureCosine_of_pos zero_lt_one, TauCeti.curvatureSine_of_pos zero_lt_one,
    Real.sqrt_one, one_mul, div_one] at h
  exact ⟨hR0, hRpi, hsin, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi⟩,
    (div_eq_iff hsin.ne').mpr h⟩

/-- In `ℝ^m` with `3 ≤ m`, any two vectors admit a common orthogonal unit vector. -/
theorem exists_unit_orth_two {m : ℕ} (hm : 3 ≤ m) (u v : EuclideanSpace ℝ (Fin m)) :
    ∃ e : EuclideanSpace ℝ (Fin m), ‖e‖ = 1 ∧ ⟪e, u⟫ = 0 ∧ ⟪e, v⟫ = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ {u, v}
  have hle : Module.finrank ℝ S ≤ 2 :=
    (finrank_span_le_card (R := ℝ) ({u, v} : Set (EuclideanSpace ℝ (Fin m)))).trans (by
      rw [show ({u, v} : Set (EuclideanSpace ℝ (Fin m))).toFinset = {u, v} by ext; simp]
      simpa using Finset.card_le_two)
  have hne : S ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hle; simp at hle; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hne (Submodule.orthogonal_eq_bot_iff.mp hbot))
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  exact ⟨‖w‖⁻¹ • w,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne'],
    by rw [real_inner_smul_left, real_inner_comm, hw u (Submodule.subset_span (by simp)), mul_zero],
    by rw [real_inner_smul_left, real_inner_comm,
        hw v (Submodule.subset_span (by simp)), mul_zero]⟩

/-- On the unit sphere `SphereSpace n 1`, `⟪x, y⟫ = cos r` with `r ∈ [0, π]` implies
`dist x y = r`. -/
theorem unit_dist_eq_of_inner {n : ℕ} {x y : SphereSpace n 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (h : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = Real.cos r) :
    dist x y = r := by
  have h1 := SphereSpace.cos_sqrt_mul_dist zero_lt_one x y; rw [Real.sqrt_one, one_mul, h] at h1
  have hd := SphereSpace.dist_le_pi_div_sqrt zero_lt_one x y; rw [Real.sqrt_one, div_one] at hd
  exact Real.strictAntiOn_cos.injOn ⟨dist_nonneg, hd⟩ ⟨hr0, hrpi⟩ h1

/-- If `x ∈ Metric.sphere z r` on `SphereSpace n 1`, then `⟪x, z⟫ = cos r`. -/
theorem unit_inner_of_mem_sphere {n : ℕ} {x z : SphereSpace n 1} {r : ℝ}
    (h : x ∈ Metric.sphere z r) :
    ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), z.val⟫ = Real.cos r := by
  have h1 := SphereSpace.cos_sqrt_mul_dist zero_lt_one x z
  rw [Real.sqrt_one, one_mul, Metric.mem_sphere.mp h] at h1; exact h1.symm

/-- Inner-product characterization of `Metric.closedBall z r` on `SphereSpace n 1` for
`r ∈ [0, π]`. -/
theorem unit_mem_closedBall_iff {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi)
    (z x : SphereSpace n 1) :
    x ∈ Metric.closedBall z r ↔
      Real.cos r ≤ ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), z.val⟫ := by
  have hd := SphereSpace.dist_le_pi_div_sqrt zero_lt_one x z; rw [Real.sqrt_one, div_one] at hd
  have hc := SphereSpace.cos_sqrt_mul_dist zero_lt_one x z; rw [Real.sqrt_one, one_mul] at hc
  rw [Metric.mem_closedBall, ← hc,
    Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hr⟩ ⟨dist_nonneg, hd⟩]

/-- Inner-product characterization of `Metric.ball z r` on `SphereSpace n 1` for `r ∈ [0, π]`. -/
theorem unit_mem_ball_iff {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi)
    (z x : SphereSpace n 1) :
    x ∈ Metric.ball z r ↔ Real.cos r < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), z.val⟫ := by
  have hd := SphereSpace.dist_le_pi_div_sqrt zero_lt_one x z; rw [Real.sqrt_one, div_one] at hd
  have hc := SphereSpace.cos_sqrt_mul_dist zero_lt_one x z; rw [Real.sqrt_one, one_mul] at hc
  rw [Metric.mem_ball, ← hc, Real.strictAntiOn_cos.lt_iff_gt ⟨hr0, hr⟩ ⟨dist_nonneg, hd⟩]

/-- An orthogonal trigonometric combination of unit vectors lies on the unit sphere. -/
theorem mem_unitSphere_cos_sin {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (r : ℝ) :
    Real.cos r • u + Real.sin r • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  rw [mem_sphere_zero_iff_norm]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv,
    mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, huv]
  linarith [Real.cos_sq_add_sin_sq r]

private lemma inner_lincomb_lincomb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : ℝ) (u v x y : E) : ⟪a • u + b • v, c • x - d • y⟫ =
      a * c * ⟪u, x⟫ - a * d * ⟪u, y⟫ + b * c * ⟪v, x⟫ - b * d * ⟪v, y⟫ := by
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]; ring

/-- Orthonormal tangent-vector decomposition from `⟪u, w⟫ = cos R` for unit vectors `u, w`. -/
theorem unit_orth_of_inner_cos {m : ℕ} {R : ℝ} (hsin : 0 < Real.sin R) (hcos : 0 ≤ Real.cos R)
    {u w : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫ = Real.cos R) :
    ‖(Real.sin R)⁻¹ • (Real.cos R • u - w)‖ = 1 ∧
      ⟪u, (Real.sin R)⁻¹ • (Real.cos R • u - w)⟫ = 0 ∧
      w = Real.cos R • u - Real.sin R • ((Real.sin R)⁻¹ • (Real.cos R • u - w)) := by
  have hsq : ‖Real.cos R • u - w‖ ^ 2 = Real.sin R ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hcos, hu, hw, mul_one,
      real_inner_smul_left, huw]; nlinarith [Real.sin_sq_add_cos_sq R]
  refine ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin.le),
      (sq_eq_sq₀ (norm_nonneg _) hsin.le).mp hsq, inv_mul_cancel₀ hsin.ne'],
    by rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huw]; ring,
    by rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; abel⟩

/-- Homeomorphism identifying `SphereSpace n c` with the unit-curvature sphere `SphereSpace n 1`
via the underlying Euclidean unit sphere. -/
def toUnitSphere (n : ℕ) (c : ℝ) : SphereSpace n c ≃ₜ SphereSpace n 1 :=
  (SphereSpace.toSphereHomeomorph n c).trans (SphereSpace.toSphereHomeomorph n 1).symm

/-- Ambient vector preservation under `SpaceForm.toUnitSphere`. -/
@[simp, grind =]
theorem coe_val_toUnitSphere {n : ℕ} {c : ℝ} (x : SphereSpace n c) :
    ((toUnitSphere n c x).val : EuclideanSpace ℝ (Fin (n + 1))) = x.val := by
  simp [toUnitSphere, SphereSpace.toSphereHomeomorph_apply,
    SphereSpace.toSphereHomeomorph_symm_apply]

/-- Ambient vector preservation under `(SpaceForm.toUnitSphere n c).symm`. -/
@[simp, grind =]
theorem coe_val_toUnitSphere_symm {n : ℕ} {c : ℝ} (x : SphereSpace n 1) :
    (((toUnitSphere n c).symm x).val : EuclideanSpace ℝ (Fin (n + 1))) = x.val := by
  simp [toUnitSphere, SphereSpace.toSphereHomeomorph_apply,
    SphereSpace.toSphereHomeomorph_symm_apply]

/-- Distance rescaling `dist (toUnitSphere n c x) (toUnitSphere n c y) = √c * dist x y` for
`0 < c`. -/
theorem dist_toUnitSphere {n : ℕ} {c : ℝ} (hc : 0 < c) (x y : SphereSpace n c) :
    dist (toUnitSphere n c x) (toUnitSphere n c y) = Real.sqrt c * dist x y := by
  have hs := Real.sqrt_pos.mpr hc
  refine unit_dist_eq_of_inner (mul_nonneg hs.le dist_nonneg) ?_ ?_
  · have := SphereSpace.dist_le_pi_div_sqrt hc x y; rwa [le_div_iff₀ hs, mul_comm] at this
  · rw [coe_val_toUnitSphere, coe_val_toUnitSphere, SphereSpace.cos_sqrt_mul_dist hc x y]

/-- Curvature rescaling formula for `sphereLambdaRadius`. -/
theorem sphereLambdaRadius_one_div_sqrt {c lam : ℝ} (hc : 0 < c) :
    sphereLambdaRadius 1 (lam / Real.sqrt c) = Real.sqrt c * sphereLambdaRadius c lam := by
  have hs := Real.sqrt_pos.mpr hc
  rw [sphereLambdaRadius_def, sphereLambdaRadius_def, Real.sqrt_one, div_one,
    show 1 / (lam / Real.sqrt c) = Real.sqrt c / lam by field_simp [hs.ne'],
    mul_div_cancel₀ _ hs.ne']

/-- Image of `sphereLambdaBall c lam z` under `toUnitSphere n c`. -/
theorem toUnitSphere_sphereLambdaBall {n : ℕ} {c lam : ℝ} (hc : 0 < c)
    (z : SphereSpace n c) : toUnitSphere n c '' sphereLambdaBall c lam z =
      sphereLambdaBall 1 (lam / Real.sqrt c) (toUnitSphere n c z) := by
  have hs := Real.sqrt_pos.mpr hc; ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_sphereLambdaBall, dist_toUnitSphere hc, sphereLambdaRadius_one_div_sqrt hc]
    exact mul_le_mul_of_nonneg_left (mem_sphereLambdaBall.mp hy) hs.le
  · refine ⟨(toUnitSphere n c).symm x, mem_sphereLambdaBall.mpr ?_,
      (toUnitSphere n c).apply_symm_apply x⟩
    have h1 := mem_sphereLambdaBall.mp hx
    rwa [← (toUnitSphere n c).apply_symm_apply x, dist_toUnitSphere hc,
      sphereLambdaRadius_one_div_sqrt hc, mul_le_mul_iff_right₀ hs] at h1

private lemma isSphereConvex_toUnitSphere_image {n : ℕ} {c : ℝ} {K : Set (SphereSpace n c)}
    (hK : IsSphereConvex K) : IsSphereConvex (toUnitSphere n c '' K) := by
  rw [isSphereConvex_iff] at hK ⊢; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ w hw
  rcases mem_sphereGeodesicSegment.mp hw with ⟨α, β, hα, hβ, hw_eq⟩
  refine ⟨(toUnitSphere n c).symm w, hK a ha b hb (mem_sphereGeodesicSegment.mpr ⟨α, β, hα, hβ,
    by rw [coe_val_toUnitSphere_symm, hw_eq, coe_val_toUnitSphere, coe_val_toUnitSphere]⟩),
    (toUnitSphere n c).apply_symm_apply w⟩

/-- `toUnitSphere n c` maps spherical convex bodies to spherical convex bodies. -/
theorem isSphereConvexBody_toUnitSphere_image {n : ℕ} {c : ℝ} {K : Set (SphereSpace n c)}
    (hK : IsSphereConvexBody K) : IsSphereConvexBody (toUnitSphere n c '' K) := by
  let φ := toUnitSphere n c
  rcases isSphereConvexBody_iff.mp hK with ⟨hKc, hKv, ⟨o, ho⟩, u, hu⟩
  refine isSphereConvexBody_iff.mpr ⟨hKc.image φ.continuous,
    isSphereConvex_toUnitSphere_image hKv,
    ⟨φ o, by rw [← φ.image_interior]; exact mem_image_of_mem _ ho⟩, φ u, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only [φ]
  rw [coe_val_toUnitSphere, coe_val_toUnitSphere]; exact hu x hx

/-- `toUnitSphere n c` maps locally $\lambda$-convex sets in curvature `c > 0` to locally
$(\lambda / \sqrt{c})$-convex sets on the unit sphere. -/
theorem isLocallyLambdaConvexSphere_toUnitSphere_image {n : ℕ} {c lam : ℝ} (hc : 0 < c)
    {K : Set (SphereSpace n c)} (hloc : IsLocallyLambdaConvexSphere c lam K) :
    IsLocallyLambdaConvexSphere 1 (lam / Real.sqrt c) (toUnitSphere n c '' K) := by
  let φ := toUnitSphere n c; rw [isLocallyLambdaConvexSphere_iff] at hloc ⊢
  intro q hq; rw [← φ.image_frontier] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
  obtain ⟨w₀, W₀, hW₀, hq₀w₀, hW₀_sub⟩ := hloc q₀ hq₀
  refine ⟨φ w₀, φ '' W₀, φ.isOpenMap.image_mem_nhds hW₀, by
    rw [Metric.mem_sphere, dist_toUnitSphere hc, sphereLambdaRadius_one_div_sqrt hc,
      Metric.mem_sphere.mp hq₀w₀], ?_⟩
  rintro x ⟨⟨v, hvW, rfl⟩, hxfr⟩
  rw [← φ.image_frontier] at hxfr; rcases hxfr with ⟨v', hv'fr, hv'eq⟩
  obtain rfl : v' = v := φ.injective hv'eq
  rw [← toUnitSphere_sphereLambdaBall hc]; exact mem_image_of_mem _ (hW₀_sub ⟨hvW, hv'fr⟩)

private lemma isPreconnected_unit_ball_diff_closedBall {n : ℕ} {R ρ : ℝ}
    (hR0 : 0 < R) (hRpi : R < Real.pi / 2) (hρ0 : 0 < ρ) (hρR : ρ ≤ R)
    {p z : SphereSpace n 1} (hpz : p ∈ Metric.sphere z R) :
    IsPreconnected (Metric.ball p ρ \ Metric.closedBall z R) := by
  have hcosR := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi⟩
  have hsinR := Real.sin_pos_of_pos_of_lt_pi hR0 (by linarith [Real.pi_pos])
  obtain ⟨hu₀_norm, hu₀_orth, hzv_eq⟩ :=
    unit_orth_of_inner_cos hsinR hcosR.le p.norm_val z.norm_val (unit_inner_of_mem_sphere hpz)
  let u₀ : En n := (Real.sin R)⁻¹ • (Real.cos R • (p.val : En n) - z.val)
  set W : Set (SphereSpace n 1) := Metric.ball p ρ \ Metric.closedBall z R
  have hmem_W : ∀ {r : ℝ} {d : En n} (hd : ‖d‖ = 1) (hdp : ⟪(p.val : En n), d⟫ = 0),
      0 < r → r < ρ → Real.cos r * Real.cos R - Real.sin r * Real.sin R * ⟪d, u₀⟫ < Real.cos R →
      (⟨⟨Real.cos r • (p.val : En n) + Real.sin r • d,
        mem_unitSphere_cos_sin p.norm_val hd hdp r⟩⟩ : SphereSpace n 1) ∈ W :=
    fun {r d} hd hdp hr0 hrρ hlt ↦
      ⟨(unit_mem_ball_iff hρ0.le (by linarith) p _).mpr <| by
        change Real.cos ρ < ⟪Real.cos r • (p.val : En n) + Real.sin r • d, p.val⟫
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, p.norm_val, real_inner_comm (p.val : En n) d, hdp]
        simpa using Real.strictAntiOn_cos ⟨hr0.le, by linarith⟩ ⟨hρ0.le, by linarith⟩ hrρ,
       fun hB ↦ not_le_of_gt hlt <| (unit_mem_closedBall_iff hR0.le (by linarith) z _).mp hB
        |>.trans_eq <| by
          change ⟪Real.cos r • (p.val : En n) + Real.sin r • d, z.val⟫ = _
          rw [hzv_eq, inner_lincomb_lincomb, real_inner_self_eq_norm_sq, p.norm_val,
            hu₀_orth, real_inner_comm (p.val : En n) d, hdp]; ring⟩
  let ray : ℝ → SphereSpace n 1 := fun r ↦ ⟨⟨Real.cos r • (p.val : En n) + Real.sin r • u₀,
    mem_unitSphere_cos_sin p.norm_val hu₀_norm hu₀_orth r⟩⟩
  have hray_W : ∀ r, 0 < r → r < ρ → ray r ∈ W := fun r hr0 hrρ ↦
    hmem_W hu₀_norm hu₀_orth hr0 hrρ <| by
      rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, ← Real.cos_add]
      exact Real.strictAntiOn_cos ⟨hR0.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  let r₀ : ℝ := ρ / 2
  have hray_cont : Continuous ray := continuous_mkSphere (by fun_prop) _
  have hray_join : ∀ r, 0 < r → r < ρ → JoinedIn W (ray r) (ray r₀) := fun r hr0 hrρ ↦
    ⟨⟨⟨fun t ↦ ray ((1 - (t : ℝ)) * r + (t : ℝ) * r₀),
      hray_cont.comp (by fun_prop)⟩, by simp, by simp⟩, fun t ↦ by
      have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hr₀_pos : 0 < r₀ := half_pos hρ0; have hr₀_lt : r₀ < ρ := half_lt_self hρ0
      refine hray_W _ ?_ ?_
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hr0.le, mul_nonneg ht0 hr₀_pos.le]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr hrρ).le,
          mul_nonneg ht0 (sub_pos.mpr hr₀_lt).le]⟩
  refine (IsPathConnected.isConnected ⟨ray r₀, hray_W r₀ (half_pos hρ0) (half_lt_self hρ0),
    fun w hw ↦ (?_ : JoinedIn W w (ray r₀)).symm⟩).isPreconnected
  set r : ℝ := dist w p; have hwp_lt : r < ρ := Metric.mem_ball.mp hw.1
  have hwp_pos : 0 < r := dist_pos.mpr fun h ↦ hw.2 (h ▸ Metric.sphere_subset_closedBall hpz)
  have hsinr := Real.sin_pos_of_pos_of_lt_pi hwp_pos (by linarith [Real.pi_pos])
  have hcosr := Real.cos_pos_of_mem_Ioo (x := r) ⟨by linarith [Real.pi_pos], by linarith⟩
  have hwp_in : ⟪(p.val : En n), w.val⟫ = Real.cos r := by
    rw [real_inner_comm]; exact unit_inner_of_mem_sphere (Metric.mem_sphere.mpr rfl)
  obtain ⟨hn_vt, ho_vt, _⟩ := unit_orth_of_inner_cos hsinr hcosr.le p.norm_val w.norm_val hwp_in
  let vtan : En n := (Real.sin r)⁻¹ • ((w.val : En n) - Real.cos r • (p.val : En n))
  have hvtan_neg : vtan = -((Real.sin r)⁻¹ • (Real.cos r • (p.val : En n) - w.val)) := by
    simp [vtan, smul_sub]
  have hvtan_norm : ‖vtan‖ = 1 := by rw [hvtan_neg, norm_neg]; exact hn_vt
  have hvtan_orth : ⟪(p.val : En n), vtan⟫ = 0 := by
    rw [hvtan_neg, inner_neg_right, ho_vt, neg_zero]
  have hwv_eq : (w.val : En n) = Real.cos r • (p.val : En n) + Real.sin r • vtan := by
    simp only [vtan, smul_smul, mul_inv_cancel₀ hsinr.ne', one_smul]; abel
  have hwz_lt : ⟪(w.val : En n), z.val⟫ < Real.cos R :=
    not_le.mp fun h ↦ hw.2 ((unit_mem_closedBall_iff hR0.le (by linarith) z w).mpr h)
  let a : ℝ := ⟪vtan, u₀⟫; let v₂ : En n := vtan - a • u₀
  have hv₂_u₀ : ⟪v₂, u₀⟫ = 0 := by
    change ⟪vtan - a • u₀, u₀⟫ = 0
    rw [inner_sub_left, real_inner_smul_left u₀ u₀ a, real_inner_self_eq_norm_sq, hu₀_norm]; ring
  have hv₂_p : ⟪(p.val : En n), v₂⟫ = 0 := by
    change ⟪(p.val : En n), vtan - a • u₀⟫ = 0
    rw [inner_sub_right, real_inner_smul_right (p.val : En n) u₀ a, hvtan_orth, hu₀_orth]; ring
  have hpyth : a ^ 2 + ‖v₂‖ ^ 2 = 1 := by
    have h1 : ‖vtan‖ ^ 2 = ‖a • u₀ + v₂‖ ^ 2 := by congr 1; simp [v₂]
    rw [hvtan_norm, one_pow, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one,
      sq_abs, real_inner_smul_left, real_inner_comm v₂ u₀, hv₂_u₀] at h1; linarith
  have hwz_form : ⟪(w.val : En n), z.val⟫ =
      Real.cos r * Real.cos R - Real.sin r * Real.sin R * a := by
    rw [hwv_eq, hzv_eq, inner_lincomb_lincomb, real_inner_self_eq_norm_sq, p.norm_val,
      hu₀_orth, real_inner_comm (p.val : En n) vtan, hvtan_orth]; ring
  by_cases hv₂0 : v₂ = 0
  · rcases sq_eq_one_iff.mp (by simpa [hv₂0] using hpyth : a ^ 2 = 1) with ha | ha
    · have hw_eq : w = ray r := SphereSpace.ext <| Subtype.ext <| by
        change (w.val : En n) = Real.cos r • (p.val : En n) + Real.sin r • u₀
        rw [hwv_eq, show vtan = u₀ by have := sub_eq_zero.mp hv₂0; simpa [ha] using this]
      exact hw_eq ▸ hray_join r hwp_pos hwp_lt
    · exfalso; rw [ha, mul_neg_one, sub_neg_eq_add, ← Real.cos_sub] at hwz_form
      have hsub : Real.cos R ≤ Real.cos (r - R) := Real.cos_abs (r - R) ▸
        Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          ⟨hR0.le, by linarith⟩ (abs_le.mpr ⟨by linarith, by linarith⟩)
      linarith
  · have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂0; let e₂ : En n := ‖v₂‖⁻¹ • v₂
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₂_pos.le), inv_mul_cancel₀ hv₂_pos.ne']
    have he₂_u₀ : ⟪e₂, u₀⟫ = 0 := by rw [real_inner_smul_left, hv₂_u₀, mul_zero]
    have he₂_p : ⟪(p.val : En n), e₂⟫ = 0 := by rw [real_inner_smul_right, hv₂_p, mul_zero]
    have ha_le : |a| ≤ 1 := by nlinarith [sq_abs a, sq_nonneg ‖v₂‖]
    let θ : ℝ := Real.arccos a
    have hcosθ : Real.cos θ = a := Real.cos_arccos (abs_le.mp ha_le).1 (abs_le.mp ha_le).2
    have hsinθ : Real.sin θ = ‖v₂‖ := by
      rw [Real.sin_arccos, show 1 - a ^ 2 = ‖v₂‖ ^ 2 by linarith, Real.sqrt_sq hv₂_pos.le]
    let dir : ℝ → En n := fun φ ↦ Real.cos φ • u₀ + Real.sin φ • e₂
    have hdir_norm : ∀ φ, ‖dir φ‖ = 1 := fun φ ↦ mem_sphere_zero_iff_norm.mp
      (mem_unitSphere_cos_sin hu₀_norm he₂_norm (by rw [real_inner_comm]; exact he₂_u₀) φ)
    have hdir_p : ∀ φ, ⟪(p.val : En n), dir φ⟫ = 0 := fun φ ↦ by
      change ⟪(p.val : En n), Real.cos φ • u₀ + Real.sin φ • e₂⟫ = 0
      rw [inner_add_right, real_inner_smul_right (p.val : En n) u₀,
        real_inner_smul_right (p.val : En n) e₂, hu₀_orth, he₂_p]; ring
    let α : unitInterval → SphereSpace n 1 := fun t ↦
      ⟨⟨Real.cos r • (p.val : En n) + Real.sin r • dir ((1 - (t : ℝ)) * θ),
        mem_unitSphere_cos_sin p.norm_val (hdir_norm _) (hdir_p _) r⟩⟩
    refine JoinedIn.trans ⟨⟨⟨α, continuous_mkSphere (by dsimp only [dir]; fun_prop) _⟩,
      SphereSpace.ext <| Subtype.ext <| by
        change Real.cos r • (p.val : En n) + Real.sin r • dir ((1 - (0 : ℝ)) * θ) = w.val
        rw [sub_zero, one_mul, hwv_eq]; congr 2
        simp [dir, hcosθ, hsinθ, e₂, smul_smul, mul_inv_cancel₀ hv₂_pos.ne', v₂],
      SphereSpace.ext <| Subtype.ext <| by
        change Real.cos r • (p.val : En n) + Real.sin r • dir ((1 - (1 : ℝ)) * θ) =
          Real.cos r • (p.val : En n) + Real.sin r • u₀; simp [dir]⟩, fun t ↦ ?_⟩
      (hray_join r hwp_pos hwp_lt)
    set φ : ℝ := (1 - (t : ℝ)) * θ
    refine hmem_W (hdir_norm φ) (hdir_p φ) hwp_pos hwp_lt ?_
    have hdu : ⟪dir φ, u₀⟫ = Real.cos φ := by
      change ⟪Real.cos φ • u₀ + Real.sin φ • e₂, u₀⟫ = Real.cos φ
      rw [inner_add_left, real_inner_smul_left u₀ u₀, real_inner_smul_left e₂ u₀,
        real_inner_self_eq_norm_sq, hu₀_norm, he₂_u₀]; ring
    have hcos_ge : a ≤ Real.cos φ := hcosθ ▸ Real.cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg (sub_nonneg.mpr t.2.2) (Real.arccos_nonneg _)) (Real.arccos_le_pi _)
      (mul_le_of_le_one_left (Real.arccos_nonneg _) (by linarith [t.2.1]))
    rw [hdu]; linarith [mul_le_mul_of_nonneg_left hcos_ge (mul_pos hsinr hsinR).le]

private lemma isLocallyLambdaConvexSphere_iff_local_body_unit {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (SphereSpace n 1)} (hK_closed : IsClosed K)
    (hK_conv : IsSphereConvex K) {p z : SphereSpace n 1} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (sphereLambdaRadius 1 lam)) :
    (∃ U ∈ 𝓝 p, U ∩ frontier K ⊆ sphereLambdaBall 1 lam z) ↔
      (∃ U ∈ 𝓝 p, U ∩ K ⊆ sphereLambdaBall 1 lam z) := by
  obtain ⟨hR0, hRpi, _, hcosR, _⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam; simp only [sphereLambdaBall_def]
  refine ⟨?_, fun ⟨U, hU, hU_sub⟩ ↦ ⟨U, hU, fun x ⟨hxU, hxfr⟩ ↦
    hU_sub ⟨hxU, frontier_subset_iff_isClosed.mpr hK_closed hxfr⟩⟩⟩
  rintro ⟨U, hU, hU_sub⟩; obtain ⟨ρ₀, hρ₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
  set ρ : ℝ := min ρ₀ R; have hρ : 0 < ρ := lt_min hρ₀ hR0
  set W : Set (SphereSpace n 1) := Metric.ball p ρ \ Metric.closedBall z R
  have hW_cov : W ⊆ interior K ∪ (closure K)ᶜ := fun w hw ↦
    (em (w ∈ closure K)).imp (fun hcl ↦ by_contra fun hint ↦ hw.2 (hU_sub
      ⟨hball_sub (Metric.ball_subset_ball (min_le_left _ _) hw.1), hcl, hint⟩)) id
  rcases (isPreconnected_unit_ball_diff_closedBall hR0 hRpi hρ (min_le_right _ _)
    hpz).subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) hW_cov with hW_int | hW_compl
  · exfalso
    obtain ⟨v, hv_norm, hvp, hvz⟩ := exists_unit_orth_two (by omega : 3 ≤ n + 1) p.val z.val
    set θ : ℝ := ρ / 2; have hθ0 : 0 < θ := half_pos hρ
    have hθpi : θ < Real.pi / 2 := by dsimp only [θ]; linarith [min_le_right ρ₀ R]
    have hcosθ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    have hpm_mem : ∀ sgn : ℝ, |sgn| = 1 →
        Real.cos θ • (p.val : En n) + (sgn * Real.sin θ) • v ∈ Metric.sphere (0 : En n) 1 :=
      fun sgn hsgn ↦ by
        rw [show (sgn * Real.sin θ) • v = Real.sin θ • (sgn • v) by rw [mul_comm, mul_smul]]
        exact mem_unitSphere_cos_sin p.norm_val
          (by rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul, hv_norm])
          (by rw [real_inner_smul_right, real_inner_comm, hvp, mul_zero]) θ
    let q : ℝ → SphereSpace n 1 := fun sgn ↦ if h : |sgn| = 1 then ⟨⟨_, hpm_mem sgn h⟩⟩ else p
    have hq_W : ∀ sgn : ℝ, |sgn| = 1 → q sgn ∈ W := fun sgn hsgn ↦ by
      have hval : ((q sgn).val : En n) =
          Real.cos θ • (p.val : En n) + (sgn * Real.sin θ) • v := by simp [q, hsgn]
      refine ⟨(unit_mem_ball_iff hρ.le (by linarith [min_le_right ρ₀ R]) p (q sgn)).mpr ?_,
        fun hB ↦ not_le_of_gt (α := ℝ) ?_
          ((unit_mem_closedBall_iff hR0.le (by linarith) z (q sgn)).mp hB)⟩
      · rw [hval, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, p.norm_val, hvp]
        simpa using Real.strictAntiOn_cos ⟨hθ0.le, by linarith⟩
          ⟨hρ.le, by linarith [min_le_right ρ₀ R]⟩ (half_lt_self hρ)
      · rw [hval, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvz, mul_zero,
          add_zero, unit_inner_of_mem_sphere hpz]
        have hcos_lt : Real.cos θ < 1 := Real.cos_zero ▸
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, by linarith⟩ hθ0
        nlinarith [hcosR]
    let f : ℝ → SphereSpace n 1 → En n :=
      fun sgn x ↦ Real.cos θ • (x.val : En n) + (sgn * Real.sin θ) • v
    have hev : ∀ sgn : ℝ, |sgn| = 1 → ∀ᶠ x in 𝓝 p,
        ∃ hx : f sgn x ≠ 0, projSphere (c := 1) (f sgn x) hx ∈ interior K := fun sgn hsgn ↦
      eventually_projSphere_mem_interior (hW_int (hq_W sgn hsgn))
        (by have := continuous_sphereSpace_coe_val n 1; dsimp only [f]; fun_prop)
        (by simp [f, q, hsgn])
    refine hp.2 (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [hev 1 (by norm_num), hev (-1) (by norm_num)] with x ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    refine (isSphereConvex_iff.mp hK_conv) _ (interior_subset hy1) _ (interior_subset hy2)
      (mem_sphereGeodesicSegment.mpr ⟨‖f 1 x‖ / (2 * Real.cos θ),
        ‖f (-1) x‖ / (2 * Real.cos θ), by positivity, by positivity, ?_⟩)
    have hsum : f 1 x + f (-1) x = (2 * Real.cos θ) • (x.val : En n) := by simp only [f]; module
    rw [coe_val_projSphere, coe_val_projSphere, smul_smul, smul_smul,
      show ‖f 1 x‖ / (2 * Real.cos θ) * ‖f 1 x‖⁻¹ = (2 * Real.cos θ)⁻¹ by
        field_simp [hcosθ.ne', norm_ne_zero_iff.mpr hx1],
      show ‖f (-1) x‖ / (2 * Real.cos θ) * ‖f (-1) x‖⁻¹ = (2 * Real.cos θ)⁻¹ by
        field_simp [hcosθ.ne', norm_ne_zero_iff.mpr hx2],
      ← smul_add, hsum, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · exact ⟨Metric.ball p ρ, Metric.ball_mem_nhds p hρ, fun x ⟨hx_ball, hxK⟩ ↦
      by_contra fun hxB ↦ hW_compl ⟨hx_ball, hxB⟩ (subset_closure hxK)⟩

/-- For a closed spherically convex set `K` in `SphereSpace n c` ($n \ge 2$, $c > 0$) and a
boundary point $p \in \partial K$ on the supporting $\lambda$-sphere around $z$ ($\lambda > 0$),
local containment of $\partial K$ inside `sphereLambdaBall c lam z` near $p$ is equivalent to
local containment of $K$ inside `sphereLambdaBall c lam z` near $p$. -/
theorem isLocallyLambdaConvexSphere_iff_local_body {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) {K : Set (SphereSpace n c)} (hK_closed : IsClosed K)
    (hK_conv : IsSphereConvex K) {p z : SphereSpace n c} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (sphereLambdaRadius c lam)) :
    (∃ U ∈ 𝓝 p, U ∩ frontier K ⊆ sphereLambdaBall c lam z) ↔
      (∃ U ∈ 𝓝 p, U ∩ K ⊆ sphereLambdaBall c lam z) := by
  let φ := toUnitSphere n c
  have h1 := isLocallyLambdaConvexSphere_iff_local_body_unit hn
    (div_pos hlam (Real.sqrt_pos.mpr hc)) (φ.isClosedMap _ hK_closed)
    (isSphereConvex_toUnitSphere_image hK_conv) (p := φ p) (z := φ z)
    (by rw [← φ.image_frontier]; exact mem_image_of_mem _ hp)
    (by rw [Metric.mem_sphere, dist_toUnitSphere hc, sphereLambdaRadius_one_div_sqrt hc,
        Metric.mem_sphere.mp hpz])
  refine ⟨fun ⟨U, hU, hU_fr⟩ ↦ ?_, fun ⟨U, hU, hUK⟩ ↦ ⟨U, hU, fun x ⟨hxU, hxfr⟩ ↦
    hUK ⟨hxU, frontier_subset_iff_isClosed.mpr hK_closed hxfr⟩⟩⟩
  obtain ⟨V, hV, hVK⟩ := h1.mp ⟨φ '' U, φ.isOpenMap.image_mem_nhds hU, by
    rintro x ⟨⟨u, huU, rfl⟩, hxfr⟩
    rw [← φ.image_frontier] at hxfr; rcases hxfr with ⟨u', hu'fr, hu'eq⟩
    obtain rfl : u' = u := φ.injective hu'eq
    rw [← toUnitSphere_sphereLambdaBall hc]; exact mem_image_of_mem _ (hU_fr ⟨huU, hu'fr⟩)⟩
  refine ⟨φ ⁻¹' V, φ.continuous.continuousAt.preimage_mem_nhds hV, fun x ⟨hxV, hxK⟩ ↦ ?_⟩
  have hmem := hVK ⟨hxV, mem_image_of_mem φ hxK⟩
  rw [← toUnitSphere_sphereLambdaBall hc] at hmem
  rcases hmem with ⟨x', hx', hx'eq⟩; exact φ.injective hx'eq ▸ hx'

private lemma seg_ne_zero {n : ℕ} {c : ℝ} {u₀ x y : SphereSpace n c}
    (hx : 0 < ⟪(x.val : En n), u₀.val⟫) (hy : 0 < ⟪(y.val : En n), u₀.val⟫) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • (x.val : En n) + t • (y.val : En n) ≠ 0 := fun h0 ↦ by
  have h1 : ⟪(1 - t) • (x.val : En n) + t • (y.val : En n), u₀.val⟫ = 0 := by
    rw [h0, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
  rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> [linarith; nlinarith [ht.2]]

/-- Every spherical convex body equals the closure of its interior. -/
theorem closure_interior_eq_of_isSphereConvexBody {n : ℕ} {c : ℝ}
    {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K) : closure (interior K) = K := by
  rcases isSphereConvexBody_iff.mp hK with ⟨hK_cpt, hK_conv, ⟨o, ho⟩, u₀, hu₀⟩
  refine subset_antisymm (closure_minimal interior_subset hK_cpt.isClosed) fun y hy ↦ ?_
  let v : ℝ → En n := fun t ↦ (1 - t) • (y.val : En n) + t • (o.val : En n)
  have hv_ne : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 :=
    fun t ht ↦ seg_ne_zero (hu₀ y hy) (hu₀ o (interior_subset ho)) ht
  let γ : ℝ → SphereSpace n c := fun t ↦ if h : v t ≠ 0 then projSphere (c := c) (v t) h else o
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) := tendsto_projSphere_if
    (by have hc : Continuous v := by dsimp only [v]; fun_prop
        simpa [v] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact hv_ne t ⟨ht.1.le, ht.2.le⟩)
  refine mem_closure_of_tendsto hγ_tend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hvt : v t ≠ 0 := hv_ne t ⟨ht.1.le, ht.2.le⟩
  have hvt_pos : 0 < ‖v t‖ := norm_pos_iff.mpr hvt
  let g : SphereSpace n c → En n := fun x ↦ t⁻¹ • (‖v t‖ • (x.val : En n) - (1 - t) • y.val)
  have hg_at : g (γ t) = o.val := by
    have hγ_val : ((γ t).val : En n) = ‖v t‖⁻¹ • v t := by simp [γ, hvt]
    dsimp only [g]; rw [hγ_val, smul_smul, mul_inv_cancel₀ hvt_pos.ne', one_smul]
    dsimp only [v]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [eventually_projSphere_mem_interior ho
    (by have := continuous_sphereSpace_coe_val n c; dsimp only [g]; fun_prop) hg_at] with
      x ⟨hxne, hwx⟩
  refine (isSphereConvex_iff.mp hK_conv) y hy _ (interior_subset hwx)
    (mem_sphereGeodesicSegment.mpr ⟨(1 - t) / ‖v t‖, t * ‖g x‖ / ‖v t‖,
      by positivity [sub_nonneg.mpr ht.2.le], by positivity [ht.1.le], ?_⟩)
  rw [coe_val_projSphere, smul_smul, show t * ‖g x‖ / ‖v t‖ * ‖g x‖⁻¹ = t / ‖v t‖ by
    field_simp [hvt_pos.ne', norm_ne_zero_iff.mpr hxne]]
  dsimp only [g]; rw [smul_smul, show t / ‖v t‖ * t⁻¹ = ‖v t‖⁻¹ by
    field_simp [hvt_pos.ne', ht.1.ne'], smul_sub, smul_smul, inv_mul_cancel₀ hvt_pos.ne',
    one_smul, smul_smul, div_eq_inv_mul]; abel

/-- First-order support inequality implied by local containment of a spherically convex set in
a supporting spherical $\lambda$-ball at `p`. -/
theorem inner_ge_cos_mul_of_local_sphereBall {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {K : Set (SphereSpace n 1)} (hK_conv : IsSphereConvex K) {u₀ : SphereSpace n 1}
    (hu₀ : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), u₀.val⟫)
    {p z : SphereSpace n 1} (hpK : p ∈ K)
    (hpz : p ∈ Metric.sphere z (sphereLambdaRadius 1 lam)) {U : Set (SphereSpace n 1)}
    (hU : U ∈ 𝓝 p) (hUK : U ∩ K ⊆ sphereLambdaBall 1 lam z) {y : SphereSpace n 1} (hy : y ∈ K) :
    Real.cos (sphereLambdaRadius 1 lam) * ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))), p.val⟫ ≤
      ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))), z.val⟫ := by
  obtain ⟨hR0, hRpi, _, hcosR, _⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam
  have hpz_in : ⟪(p.val : En n), z.val⟫ = Real.cos R := unit_inner_of_mem_sphere hpz
  let v : ℝ → En n := fun t ↦ (1 - t) • (p.val : En n) + t • (y.val : En n)
  have hv_ne : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 := fun t ht ↦ seg_ne_zero (hu₀ p hpK) (hu₀ y hy) ht
  let γ : ℝ → SphereSpace n 1 := fun t ↦ if h : v t ≠ 0 then projSphere (c := 1) (v t) h else p
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 p) := tendsto_projSphere_if
    (by have hc : Continuous v := by dsimp only [v]; fun_prop
        simpa [v] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact hv_ne t ⟨ht.1.le, ht.2.le⟩)
  by_contra hlt; push Not at hlt
  set a : ℝ := ⟪(y.val : En n), z.val⟫; set b : ℝ := ⟪(y.val : En n), p.val⟫
  let C : ℝ := a ^ 2 - 2 * a * Real.cos R + Real.cos R ^ 2 * (2 * b - 1)
  have hlin : Tendsto (fun t : ℝ ↦ 2 * Real.cos R * (Real.cos R * b - a) - t * C)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.cos R * (Real.cos R * b - a))) := by
    have hc : Continuous fun t : ℝ ↦ 2 * Real.cos R * (Real.cos R * b - a) - t * C := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hquad_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((1 - t) * Real.cos R + t * a) ^ 2 <
        Real.cos R ^ 2 * ((1 - t) ^ 2 + 2 * t * (1 - t) * b + t ^ 2) := by
    filter_upwards [hlin.eventually (Ioi_mem_nhds (mul_pos (by positivity) (sub_pos.mpr hlt))),
      Ioo_mem_nhdsGT zero_lt_one] with t hpos ht
    have hid : Real.cos R ^ 2 * ((1 - t) ^ 2 + 2 * t * (1 - t) * b + t ^ 2) -
        ((1 - t) * Real.cos R + t * a) ^ 2 =
        t * (2 * Real.cos R * (Real.cos R * b - a) - t * C) := by dsimp only [C]; ring
    nlinarith [mul_pos ht.1 hpos]
  obtain ⟨t, ⟨ht, htU⟩, hq⟩ :=
    ((Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (hγ_tend.eventually hU)).and
      hquad_ev).exists
  have hvt : v t ≠ 0 := hv_ne t ⟨ht.1.le, ht.2.le⟩
  have hvt_pos : 0 < ‖v t‖ := norm_pos_iff.mpr hvt
  have hγK : γ t ∈ K := (isSphereConvex_iff.mp hK_conv) p hpK y hy
    (mem_sphereGeodesicSegment.mpr ⟨‖v t‖⁻¹ * (1 - t), ‖v t‖⁻¹ * t,
      by positivity [sub_nonneg.mpr ht.2.le], by positivity [ht.1.le], by
        simp [γ, hvt, v, smul_add, smul_smul]⟩)
  have hγB := (unit_mem_closedBall_iff hR0.le (by linarith) z (γ t)).mp
    (by simpa only [sphereLambdaBall_def] using hUK ⟨htU, hγK⟩)
  have hγ_in : ⟪((γ t).val : En n), z.val⟫ = ‖v t‖⁻¹ * ((1 - t) * Real.cos R + t * a) := by
    have hval : ((γ t).val : En n) = ‖v t‖⁻¹ • v t := by simp [γ, hvt]
    rw [hval, real_inner_smul_left]
    simp only [v, inner_add_left, real_inner_smul_left, hpz_in]
    rfl
  rw [hγ_in, le_inv_mul_iff₀ hvt_pos] at hγB
  have hvsq : ‖v t‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * b + t ^ 2 := by
    dsimp only [v]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
      Real.norm_of_nonneg ht.1.le, p.norm_val, y.norm_val, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm]; ring
  nlinarith [mul_pos hvt_pos hcosR, hvsq]

end LocalBodyEquiv

/-! ### Convexity from local quadratic support and asymptotic monotonicity -/

section QuadraticConvexity

/-- A continuous real function on a convex set admitting a local quadratic lower support with
arbitrarily small negative curvature error at every point is convex. -/
theorem convexOn_of_local_quadratic_support {I : Set ℝ} (hI_conv : Convex ℝ I) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I)
    (hsupp : ∀ t₀ ∈ I, ∃ m₀ : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ →
      g t₀ + m₀ * (t - t₀) - ε * (t - t₀) ^ 2 ≤ g t) : ConvexOn ℝ I g := by
  suffices hseg : ∀ {u v : ℝ}, u ∈ I → v ∈ I → u < v → ∀ t ∈ Icc u v,
      g t ≤ ((v - t) / (v - u)) * g u + ((t - u) / (v - u)) * g v by
    have hord : ∀ {x y a b : ℝ}, x ∈ I → y ∈ I → x < y → 0 ≤ a → 0 ≤ b → a + b = 1 →
        g (a * x + b * y) ≤ a * g x + b * g y := fun {x y a b} hx hy hxy ha hb hab ↦ by
      have h1 := hseg hx hy hxy (a * x + b * y)
        ⟨by nlinarith [show x = (a + b) * x by rw [hab, one_mul]],
         by nlinarith [show y = (a + b) * y by rw [hab, one_mul]]⟩
      have hsub : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
      have ha' : (y - (a * x + b * y)) / (y - x) = a := by
        rw [div_eq_iff hsub]; linear_combination -y * hab
      have hb' : ((a * x + b * y) - x) / (y - x) = b := by
        rw [div_eq_iff hsub]; linear_combination x * hab
      rwa [ha', hb'] at h1
    refine ⟨hI_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · simpa only [smul_eq_mul] using hord hx hy hxy ha hb hab
    · simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]
    · simpa only [smul_eq_mul, add_comm (b * y) (a * x), add_comm (b * g y) (a * g x)] using
        hord hy hx hyx hb ha (add_comm a b ▸ hab)
  intro u v hu hv huv t ht; have hsubI : Icc u v ⊆ I := hI_conv.ordConnected.out hu hv
  let L : ℝ → ℝ := fun s ↦ ((v - s) / (v - u)) * g u + ((s - u) / (v - u)) * g v
  suffices hε : ∀ ε > 0, g t ≤ L t + ε * (t - u) * (v - t) by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hprod : 0 ≤ (t - u) * (v - t) := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    have hden : 0 < (t - u) * (v - t) + 1 := by linarith
    have h1 := hε (η / ((t - u) * (v - t) + 1)) (div_pos hη hden)
    have h2 : η / ((t - u) * (v - t) + 1) * (t - u) * (v - t) ≤ η := by
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
    linarith
  intro ε hε; let h : ℝ → ℝ := fun s ↦ g s - L s - ε * (s - u) * (v - s)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨u, le_rfl, huv.le⟩
    ((hg_cont.mono hsubI).sub (by dsimp only [L]; fun_prop) |>.sub (by fun_prop) :
      ContinuousOn h (Icc u v))
  have hhu : h u = 0 := by simp [h, L, div_self (sub_pos.mpr huv).ne']
  have hhv : h v = 0 := by simp [h, L, div_self (sub_pos.mpr huv).ne']
  have ht₀_bd : t₀ = u ∨ t₀ = v := by
    by_contra hnot; push Not at hnot
    have ht₀_gt : u < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hnot.1)
    have ht₀_lt : t₀ < v := lt_of_le_of_ne ht₀_mem.2 hnot.2
    obtain ⟨m₀, hm₀⟩ := hsupp t₀ (hsubI ht₀_mem)
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := hm₀ (ε / 2) (half_pos hε)
    let s : ℝ := min (min (t₀ - u) (v - t₀)) δ₁ / 2
    have hs_pos : 0 < s :=
      half_pos (lt_min (lt_min (sub_pos.mpr ht₀_gt) (sub_pos.mpr ht₀_lt)) hδ₁)
    have hs_ltδ : s < δ₁ :=
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hδ₁)
    have hs_leu : s ≤ t₀ - u :=
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two).trans
        (half_le_self (sub_pos.mpr ht₀_gt).le)
    have hs_lev : s ≤ v - t₀ :=
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two).trans
        (half_le_self (sub_pos.mpr ht₀_lt).le)
    have hplus : g t₀ + m₀ * s - (ε / 2) * s ^ 2 ≤ g (t₀ + s) := by
      simpa [add_sub_cancel_left] using
        hδ₁_sub (t₀ + s) (by rw [add_sub_cancel_left, abs_of_pos hs_pos]; exact hs_ltδ)
    have hminus : g t₀ + m₀ * (-s) - (ε / 2) * (-s) ^ 2 ≤ g (t₀ - s) := by
      simpa [sub_sub_cancel_left] using hδ₁_sub (t₀ - s)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]; exact hs_ltδ)
    have hmax1 : h (t₀ + s) ≤ h t₀ := ht₀_max ⟨by linarith, by linarith⟩
    have hmax2 : h (t₀ - s) ≤ h t₀ := ht₀_max ⟨by linarith, by linarith⟩
    have hsum : h (t₀ + s) + h (t₀ - s) - 2 * h t₀ =
        (g (t₀ + s) + g (t₀ - s) - 2 * g t₀) + 2 * ε * s ^ 2 := by dsimp only [h, L]; ring
    nlinarith [sq_pos_of_pos hs_pos]
  have hle : h t ≤ h t₀ := ht₀_max ht
  have hht_le : h t ≤ 0 := by rcases ht₀_bd with rfl | rfl <;> linarith
  dsimp only [h] at hht_le; linarith

/-- A convex function on a set containing `[M, ∞)` that is bounded above on `[M, ∞)` is antitone
on its entire domain. -/
theorem antitoneOn_of_convexOn_bddAbove_Ici {I : Set ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ I g) {M C : ℝ} (hIci : Ici M ⊆ I) (hbdd : ∀ t ≥ M, g t ≤ C) :
    AntitoneOn g I := fun x hx y _ hxy ↦ by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  by_contra hgt; push Not at hgt; set d : ℝ := (g y - g x) / (y - x)
  have hd_pos : 0 < d := div_pos (sub_pos.mpr hgt) (sub_pos.mpr hlt)
  let T : ℝ := max (max y M + 1) (y + (C - g y + 1) / d)
  have hyT : y < T := lt_of_lt_of_le (by linarith [le_max_left y M]) (le_max_left _ _)
  have hMT : M ≤ T := le_trans (by linarith [le_max_right y M]) (le_max_left _ _)
  have h1 := (le_div_iff₀ (sub_pos.mpr hyT)).mp (hg.slope_mono_adjacent hx (hIci hMT) hlt hyT)
  have h2 := mul_le_mul_of_nonneg_left (show (C - g y + 1) / d ≤ T - y by
    linarith [le_max_right (max y M + 1) (y + (C - g y + 1) / d)]) hd_pos.le
  rw [mul_div_cancel₀ _ hd_pos.ne'] at h2; linarith [hbdd T hMT]

end QuadraticConvexity

end SpaceForm
