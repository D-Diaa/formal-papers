module

public import PaperLib.Dynamics.FixedPoints.EuclideanDegree

/-!
# Radial Cone Extension and Spherical Topological Degree

This module constructs the radial cone extension `Dynamics.radialConeExtension` of self-maps of the
unit sphere `Metric.sphere (0 : E) 1` on any real normed space `E` and the spherical topological
degree `Dynamics.sphericalDegree` via `Dynamics.brouwerDegree` on `[BrouwerDegreeTheory E]`
(including `EuclideanSpace ℝ (Fin d)` via `instBrouwerDegreeTheoryEuclideanSpace`).

We establish norm preservation, nonnegative-scalar homogeneity, sphere restriction, identity and
composition functoriality, global continuity on `E`, admissibility and positive-radius invariance on
open balls `Metric.ball 0 r`, sphere homotopy invariance, non-antipodal invariance, evaluations on
the identity map (`1`) and constant maps (`0`), and concrete `[Nontrivial]` witnesses on the
Euclidean unit sphere.

## Main declarations

- `Dynamics.radialConeExtension`, `Dynamics.radialConeExtension_def`,
  `Dynamics.radialConeExtension_zero`, `Dynamics.radialConeExtension_of_ne_zero`,
  `Dynamics.radialConeExtension_smul_of_nonneg`, `Dynamics.radialConeExtension_mem_sphere`,
  `Dynamics.radialConeExtension_coe_sphere`, `Dynamics.radialConeExtension_id`,
  `Dynamics.radialConeExtension_comp`, `Dynamics.continuous_radialConeExtension`.
- `Dynamics.sphericalDegree`, `Dynamics.sphericalDegree_def`,
  `Dynamics.isAdmissiblePair_radialConeExtension_ball`,
  `Dynamics.brouwerDegree_radialConeExtension_ball`.
- `Dynamics.sphericalDegree_homotopy_invariant`, `Dynamics.sphericalDegree_eq_of_forall_ne_neg`,
  `Dynamics.sphericalDegree_id`, `Dynamics.sphericalDegree_const`.
- `Dynamics.exists_continuous_sphere_sphericalDegree_eq_one_and_zero`: concrete `[Nontrivial]`
  witnesses distinguishing `id` (degree `1`) and constant maps (degree `0`) on `S^{d}`.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section RadialConeExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial projection of any nonzero vector `x ≠ 0` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem norm_inv_smul_mem_sphere {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)

/-- Radial cone extension of a self-map `g` of the unit sphere `Metric.sphere (0 : E) 1` to `E`,
mapping `0` to `0` and `x ≠ 0` to `‖x‖ • g (‖x‖⁻¹ • x)`. -/
noncomputable def radialConeExtension
    (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (x : E) : E :=
  @dite E (x = 0) (Classical.propDecidable (x = 0)) (fun _ ↦ 0)
    fun hx ↦ ‖x‖ • (g ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : E)

/-- Definitional characterization of `Dynamics.radialConeExtension`. -/
theorem radialConeExtension_def (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :
    radialConeExtension g = fun x ↦ @dite E (x = 0) (Classical.propDecidable (x = 0)) (fun _ ↦ 0)
      fun hx ↦ ‖x‖ • (g ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : E) :=
  rfl

/-- Evaluating `radialConeExtension g` at `0` yields `0`. -/
@[simp, grind =]
theorem radialConeExtension_zero (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :
    radialConeExtension g 0 = 0 := by
  simp [radialConeExtension]

/-- Evaluating `radialConeExtension g` at `x ≠ 0` equals `‖x‖ • g (‖x‖⁻¹ • x)`. -/
theorem radialConeExtension_of_ne_zero (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {x : E} (hx : x ≠ 0) (hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := norm_inv_smul_mem_sphere hx) :
    radialConeExtension g x = ‖x‖ • (g ⟨‖x‖⁻¹ • x, hu⟩ : E) := by
  simp [radialConeExtension, hx]

/-- `radialConeExtension g` preserves the norm at every vector `x : E`. -/
@[simp, grind =]
theorem norm_radialConeExtension (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (x : E) :
    ‖radialConeExtension g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [radialConeExtension_of_ne_zero g hx, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
      mem_sphere_zero_iff_norm.mp (g _).2, mul_one]

/-- `radialConeExtension g x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem radialConeExtension_eq_zero_iff (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (x : E) : radialConeExtension g x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_radialConeExtension, norm_eq_zero]

/-- `radialConeExtension g x` lies on `Metric.sphere (0 : E) r` if and only if `x` does. -/
@[grind =]
theorem radialConeExtension_mem_sphere_iff (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (x : E) (r : ℝ) :
    radialConeExtension g x ∈ Metric.sphere (0 : E) r ↔ x ∈ Metric.sphere 0 r := by
  simp

/-- `radialConeExtension g` maps the unit sphere `Metric.sphere (0 : E) 1` into itself. -/
theorem radialConeExtension_mem_sphere (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    radialConeExtension g x ∈ Metric.sphere (0 : E) 1 :=
  (radialConeExtension_mem_sphere_iff g x 1).mpr hx

/-- On the unit sphere `Metric.sphere (0 : E) 1`, `radialConeExtension g` agrees with `g`. -/
@[simp, grind =]
theorem radialConeExtension_coe_sphere (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) : radialConeExtension g (u : E) = (g u : E) := by
  have hu_norm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : (u : E) ≠ 0 := norm_ne_zero_iff.mp (hu_norm.trans_ne one_ne_zero)
  rw [radialConeExtension_of_ne_zero g hu_ne]
  have hsub : (⟨‖(u : E)‖⁻¹ • (u : E), norm_inv_smul_mem_sphere hu_ne⟩ : Metric.sphere (0 : E) 1) =
      u := Subtype.ext (by rw [Subtype.coe_mk, hu_norm, inv_one, one_smul])
  rw [hsub, hu_norm, one_smul]

/-- Nonnegative-scalar homogeneity: `radialConeExtension g (c • x) = c • radialConeExtension g x`
for every `0 ≤ c` and `x : E`. -/
theorem radialConeExtension_smul_of_nonneg (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {c : ℝ} (hc : 0 ≤ c) (x : E) :
    radialConeExtension g (c • x) = c • radialConeExtension g x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hx : x = 0
    · subst hx; simp
    · have hcx : c • x ≠ 0 := smul_ne_zero hc_pos.ne' hx
      rw [radialConeExtension_of_ne_zero g hcx, radialConeExtension_of_ne_zero g hx]
      have hsub : (⟨‖c • x‖⁻¹ • (c • x), norm_inv_smul_mem_sphere hcx⟩ : Metric.sphere (0 : E) 1) =
          ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩ := Subtype.ext (by
        rw [Subtype.coe_mk, Subtype.coe_mk, norm_smul, Real.norm_of_nonneg hc, mul_inv_rev,
          smul_smul, inv_mul_cancel_right₀ hc_pos.ne'])
      rw [hsub, norm_smul, Real.norm_of_nonneg hc, mul_smul]

/-- Evaluating `radialConeExtension id` at `x` returns `x`. -/
@[simp, grind =]
theorem radialConeExtension_id_apply (x : E) :
    radialConeExtension (id : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) x = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [radialConeExtension_of_ne_zero _ hx]; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

/-- Functoriality on identity: `radialConeExtension id = id` on `E`. -/
theorem radialConeExtension_id :
    radialConeExtension (id : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) = id :=
  funext radialConeExtension_id_apply

/-- Pointwise composition functoriality of `radialConeExtension`. -/
@[simp, grind =]
theorem radialConeExtension_comp_apply
    (g₁ g₂ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (x : E) :
    radialConeExtension (g₁ ∘ g₂) x = radialConeExtension g₁ (radialConeExtension g₂ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hg₂_ne : radialConeExtension g₂ x ≠ 0 := (radialConeExtension_eq_zero_iff g₂ x).not.mpr hx
    rw [radialConeExtension_of_ne_zero (g₁ ∘ g₂) hx, radialConeExtension_of_ne_zero g₁ hg₂_ne]
    have hsub : (⟨‖radialConeExtension g₂ x‖⁻¹ • radialConeExtension g₂ x,
        norm_inv_smul_mem_sphere hg₂_ne⟩ : Metric.sphere (0 : E) 1) =
        g₂ ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩ := Subtype.ext (by
      rw [Subtype.coe_mk, norm_radialConeExtension, radialConeExtension_of_ne_zero g₂ hx,
        inv_smul_smul₀ (norm_ne_zero_iff.mpr hx)])
    rw [hsub, norm_radialConeExtension]; rfl

/-- Composition functoriality: `radialConeExtension (g₁ ∘ g₂)` equals
`radialConeExtension g₁ ∘ radialConeExtension g₂`. -/
theorem radialConeExtension_comp (g₁ g₂ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :
    radialConeExtension (g₁ ∘ g₂) = radialConeExtension g₁ ∘ radialConeExtension g₂ :=
  funext (radialConeExtension_comp_apply g₁ g₂)

/-- Global continuity of `radialConeExtension g` on `E` when `g` is continuous on the sphere. -/
theorem continuous_radialConeExtension {g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hg : Continuous g) : Continuous (radialConeExtension g) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rwa [radialConeExtension_zero, dist_zero_right, norm_radialConeExtension, ← dist_zero_right]
  · let U : Set E := {y : E | y ≠ 0}
    have hunit : Continuous (fun y : U ↦
        (⟨‖(y : E)‖⁻¹ • (y : E), norm_inv_smul_mem_sphere y.2⟩ : Metric.sphere (0 : E) 1)) :=
      Continuous.subtype_mk (((continuous_norm.comp continuous_subtype_val).inv₀
        fun y ↦ norm_ne_zero_iff.mpr y.2).smul continuous_subtype_val) _
    have hφ : Continuous (fun y : U ↦ ‖(y : E)‖ • (g ⟨‖(y : E)‖⁻¹ • (y : E),
        norm_inv_smul_mem_sphere y.2⟩ : E)) :=
      (continuous_norm.comp continuous_subtype_val).smul
        (continuous_subtype_val.comp (hg.comp hunit))
    have hcontOn : ContinuousOn (radialConeExtension g) U :=
      continuousOn_iff_continuous_domRestrict.mpr
        (hφ.congr fun y ↦ (radialConeExtension_of_ne_zero g y.2).symm)
    exact hcontOn.continuousAt (isOpen_ne.mem_nhds hx)

/-- For every continuous sphere map `g` and radius `r > 0`,
`(radialConeExtension g, Metric.ball 0 r)` is an admissible pair on `E`. -/
theorem isAdmissiblePair_radialConeExtension_ball
    {g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1} (hg : Continuous g) {r : ℝ}
    (hr : 0 < r) : IsAdmissiblePair (radialConeExtension g) (Metric.ball 0 r) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    (continuous_radialConeExtension hg).continuousOn, ?_⟩
  rintro ⟨x, hx, hEq⟩
  have hx0 : x = 0 := (radialConeExtension_eq_zero_iff g x).mp hEq
  have hx_not : x ∉ interior (Metric.ball (0 : E) r) := hx.2
  rw [Metric.isOpen_ball.interior_eq] at hx_not
  exact hx_not (hx0 ▸ Metric.mem_ball_self hr)

end RadialConeExtension

section SphericalDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [BrouwerDegreeTheory E]

/-- Spherical topological degree of a self-map `g` of the unit sphere `Metric.sphere (0 : E) 1`,
defined as `brouwerDegree (radialConeExtension g) (Metric.ball 0 1) 0`. -/
noncomputable def sphericalDegree (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) : ℤ :=
  brouwerDegree (radialConeExtension g) (Metric.ball 0 1) 0

/-- Definitional equality for `Dynamics.sphericalDegree`. -/
theorem sphericalDegree_def (g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :
    sphericalDegree g = brouwerDegree (radialConeExtension g) (Metric.ball 0 1) 0 := rfl

/-- Positive-radius invariance: for every continuous sphere map `g` and radius `r > 0`,
`brouwerDegree (radialConeExtension g) (Metric.ball 0 r) 0 = sphericalDegree g`. -/
theorem brouwerDegree_radialConeExtension_ball
    {g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1} (hg : Continuous g) {r : ℝ}
    (hr : 0 < r) :
    brouwerDegree (radialConeExtension g) (Metric.ball 0 r) 0 = sphericalDegree g := by
  let R : ℝ := max r 1 + 1
  have hR_r : r < R := by dsimp [R]; linarith [le_max_left r 1]
  have hR_1 : 1 < R := by dsimp [R]; linarith [le_max_right r 1]
  have hexc {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
      brouwerDegree (radialConeExtension g) (Metric.ball 0 R) 0 =
        brouwerDegree (radialConeExtension g) (Metric.ball 0 s) 0 :=
    brouwerDegree_excision Metric.isOpen_ball Metric.isBounded_ball
      (continuous_radialConeExtension hg).continuousOn Metric.isOpen_ball
      (Metric.ball_subset_ball hsR) fun ⟨x, ⟨_, hx_not⟩, hEq⟩ ↦
        hx_not (((radialConeExtension_eq_zero_iff g x).mp hEq) ▸ Metric.mem_ball_self hs)
  rw [← hexc hr hR_r.le, hexc zero_lt_one hR_1.le, ← sphericalDegree_def]

/-- Homotopy invariance of `sphericalDegree`: if `H` is continuous on `Icc 0 1 ×ˢ univ`, then
`sphericalDegree (H t) = sphericalDegree (H 0)` for all `t ∈ Icc 0 1`. -/
theorem sphericalDegree_homotopy_invariant
    {H : ℝ → Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hH : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : sphericalDegree (H t) = sphericalDegree (H 0) := by
  let K : ℝ → E → E := fun s x ↦ radialConeExtension (H s) x
  let W : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ {y : E | y ≠ 0}
  have hK_W : ContinuousOn (Function.uncurry K) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hH_sub : Continuous (fun q : Icc (0 : ℝ) 1 × Metric.sphere (0 : E) 1 ↦ H q.1.1 q.2) :=
      (continuousOn_iff_continuous_domRestrict.mp hH).comp (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun q ↦ ⟨q.1.2, trivial⟩)
    have h_arg : Continuous (fun p : W ↦ ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) 1),
        (⟨‖p.1.2‖⁻¹ • p.1.2, norm_inv_smul_mem_sphere p.2.2⟩ : Metric.sphere (0 : E) 1))) :=
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
        (Continuous.subtype_mk (((continuous_norm.comp (continuous_snd.comp
          continuous_subtype_val)).inv₀ fun p ↦ norm_ne_zero_iff.mpr p.2.2).smul
          (continuous_snd.comp continuous_subtype_val)) _)
    exact ((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).smul
      (continuous_subtype_val.comp (hH_sub.comp h_arg))).congr
        fun p ↦ (radialConeExtension_of_ne_zero (H p.1.1) p.2.2).symm
  have hK_cont :
      ContinuousOn (Function.uncurry K) (Icc (0 : ℝ) 1 ×ˢ closure (Metric.ball 0 1)) := by
    intro ⟨s₀, x₀⟩ ⟨hs₀, _⟩
    by_cases hx0 : x₀ = 0
    · subst hx0; rw [Metric.continuousWithinAt_iff]; intro ε hε
      refine ⟨ε, hε, fun ⟨s, x⟩ _ hdist ↦ ?_⟩
      have hx_lt : dist x (0 : E) < ε := (by
        rw [Prod.dist_eq]; exact le_max_right _ _ : dist x 0 ≤ dist (s, x) (s₀, 0)).trans_lt hdist
      dsimp [Function.uncurry, K]
      rwa [radialConeExtension_zero, dist_zero_right, norm_radialConeExtension, ← dist_zero_right]
    · refine (hK_W (s₀, x₀) ⟨hs₀, hx0⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨univ ×ˢ {y : E | y ≠ 0}, isOpen_univ.prod isOpen_ne, ⟨trivial, hx0⟩, ?_⟩)
      rintro ⟨s, y⟩ ⟨⟨_, hy_ne⟩, hs_mem, _⟩; exact ⟨hs_mem, hy_ne⟩
  have hK_fr : ∀ s ∈ Icc (0 : ℝ) 1, (0 : E) ∉ K s '' frontier (Metric.ball 0 1) := by
    rintro s _ ⟨x, hx, hEq⟩
    have hx0 : x = 0 := (radialConeExtension_eq_zero_iff (H s) x).mp hEq
    have hx_not : x ∉ interior (Metric.ball (0 : E) 1) := hx.2
    rw [Metric.isOpen_ball.interior_eq] at hx_not
    exact hx_not (hx0 ▸ Metric.mem_ball_self zero_lt_one)
  exact brouwerDegree_homotopy_invariant Metric.isOpen_ball Metric.isBounded_ball hK_cont
    (y := fun _ ↦ 0) continuousOn_const hK_fr ht

/-- Straight-line sphere homotopy invariance: if `(1 - t) • g₀ u + t • g₁ u ≠ 0` on `[0, 1]`,
then `sphericalDegree g₀ = sphericalDegree g₁`. -/
theorem sphericalDegree_eq_of_forall_line_ne_zero
    {g₀ g₁ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Metric.sphere (0 : E) 1,
      (1 - t) • (g₀ u : E) + t • (g₁ u : E) ≠ 0) :
    sphericalDegree g₀ = sphericalDegree g₁ := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let V : ℝ → Metric.sphere (0 : E) 1 → E :=
    fun t u ↦ (1 - clamp t) • (g₀ u : E) + clamp t • (g₁ u : E)
  have hV_ne (t : ℝ) (u : Metric.sphere (0 : E) 1) : V t u ≠ 0 :=
    hne (clamp t) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ u
  have hV_cont : Continuous (Function.uncurry V) :=
    ((continuous_const.sub (hclamp.comp continuous_fst)).smul
      (continuous_subtype_val.comp (hg₀.comp continuous_snd))).add
      ((hclamp.comp continuous_fst).smul (continuous_subtype_val.comp (hg₁.comp continuous_snd)))
  let H : ℝ → Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    fun t u ↦ ⟨‖V t u‖⁻¹ • V t u, norm_inv_smul_mem_sphere (hV_ne t u)⟩
  have hH_cont : Continuous (Function.uncurry H) := Continuous.subtype_mk
    (((continuous_norm.comp hV_cont).inv₀
      fun p ↦ norm_ne_zero_iff.mpr (hV_ne p.1 p.2)).smul hV_cont) _
  have hhom := sphericalDegree_homotopy_invariant hH_cont.continuousOn
    (right_mem_Icc.mpr zero_le_one)
  have hH0 : H 0 = g₀ := funext fun u ↦ Subtype.ext (by
    have hv0 : V 0 u = (g₀ u : E) := by dsimp [V, clamp]; simp
    rw [Subtype.coe_mk, hv0, mem_sphere_zero_iff_norm.mp (g₀ u).2, inv_one, one_smul])
  have hH1 : H 1 = g₁ := funext fun u ↦ Subtype.ext (by
    have hv1 : V 1 u = (g₁ u : E) := by dsimp [V, clamp]; simp
    rw [Subtype.coe_mk, hv1, mem_sphere_zero_iff_norm.mp (g₁ u).2, inv_one, one_smul])
  rw [hH1, hH0] at hhom; exact hhom.symm

/-- Non-antipodal invariance: if two continuous sphere maps `g₀, g₁` never take antipodal values
(`(g₀ u : E) ≠ -(g₁ u : E)`), then `sphericalDegree g₀ = sphericalDegree g₁`. -/
theorem sphericalDegree_eq_of_forall_ne_neg
    {g₀ g₁ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hne : ∀ u : Metric.sphere (0 : E) 1, (g₀ u : E) ≠ -(g₁ u : E)) :
    sphericalDegree g₀ = sphericalDegree g₁ := by
  refine sphericalDegree_eq_of_forall_line_ne_zero hg₀ hg₁ fun t ⟨ht0, ht1⟩ u hEq ↦ ?_
  have hn₀ : ‖(g₀ u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (g₀ u).2
  have hn₁ : ‖(g₁ u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (g₁ u).2
  have heq_neg : (1 - t) • (g₀ u : E) = -(t • (g₁ u : E)) := eq_neg_of_add_eq_zero_left hEq
  have hnorm_eq : 1 - t = t := by
    have h := congrArg norm heq_neg
    rwa [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
      Real.norm_of_nonneg ht0, hn₀, hn₁, mul_one, mul_one] at h
  have ht_half : t = 1 / 2 := by linarith
  subst ht_half; norm_num at heq_neg
  have h2 := congrArg ((2 : ℝ) • ·) heq_neg
  rw [smul_smul, smul_neg, smul_smul] at h2; norm_num at h2
  exact hne u h2

/-- The identity map on `Metric.sphere (0 : E) 1` has spherical topological degree `1`. -/
@[simp, grind =]
theorem sphericalDegree_id :
    sphericalDegree (id : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) = 1 := by
  rw [sphericalDegree_def, radialConeExtension_id,
    brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self zero_lt_one)]

/-- Every constant map `u ↦ c` on `Metric.sphere (0 : E) 1` has spherical topological degree `0`. -/
@[simp]
theorem sphericalDegree_const (c : Metric.sphere (0 : E) 1) :
    sphericalDegree (fun _ : Metric.sphere (0 : E) 1 ↦ c) = 0 := by
  have hc_norm : ‖(c : E)‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
  have hc_ne : (c : E) ≠ 0 := norm_ne_zero_iff.mp (hc_norm.trans_ne one_ne_zero)
  have : Nontrivial E := ⟨⟨(c : E), 0, hc_ne⟩⟩
  rw [sphericalDegree_def]
  have heq_fr : EqOn (radialConeExtension (fun _ ↦ c)) (fun _ ↦ (c : E))
      (frontier (Metric.ball (0 : E) 1)) := fun x hx ↦ by
    rw [frontier_ball (0 : E) one_ne_zero] at hx
    exact radialConeExtension_coe_sphere (fun _ ↦ c) ⟨x, hx⟩
  have hfr_not : (0 : E) ∉ radialConeExtension (fun _ ↦ c) '' frontier (Metric.ball 0 1) :=
    (isAdmissiblePair_radialConeExtension_ball continuous_const zero_lt_one).notMem_image_frontier
  rw [brouwerDegree_eq_of_eq_on_frontier Metric.isOpen_ball Metric.isBounded_ball
    (continuous_radialConeExtension continuous_const).continuousOn continuousOn_const
    hfr_not heq_fr]
  exact brouwerDegree_eq_zero_of_notMem_image_closure Metric.isOpen_ball Metric.isBounded_ball
    continuousOn_const fun ⟨_, _, hEq⟩ ↦ hc_ne hEq

end SphericalDegree

section EuclideanSphericalWitnesses

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin (d + 1))`: the unit sphere is
nonempty (`d + 1 ≥ 1`) and admits continuous self-maps of distinct spherical degrees `1` (`id`) and
`0` (the constant map to the first standard basis vector). -/
theorem exists_continuous_sphere_sphericalDegree_eq_one_and_zero (d : ℕ) :
    ∃ g₁ g₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Continuous g₁ ∧ Continuous g₀ ∧ sphericalDegree g₁ = 1 ∧ sphericalDegree g₀ = 0 := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨id, fun _ ↦ e₀, continuous_id, continuous_const, sphericalDegree_id,
    sphericalDegree_const e₀⟩

end EuclideanSphericalWitnesses

end Dynamics
