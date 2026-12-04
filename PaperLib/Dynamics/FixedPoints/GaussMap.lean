module

public import PaperLib.Dynamics.FixedPoints.RadialCone
public import PaperLib.Dynamics.FixedPoints.ProductDomain
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Determinant

import PaperLib.Dynamics.FixedPoints.ProductDegree
import PaperLib.Dynamics.FixedPoints.RegularValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Local Spherical Gauss Map, Isolated-Zero Gauss Index, and Hopf Excision

This module defines the normalized local spherical Gauss map `PaperLib.Dynamics.localGaussMap` on
the unit sphere `Metric.sphere (0 : E) 1` of any real normed space `E` and the isolated-zero local
Gauss index `PaperLib.Dynamics.localGaussIndex` on `[Dynamics.BrouwerDegreeTheory E]` (including
`EuclideanSpace ℝ (Fin d)` via `Dynamics.instBrouwerDegreeTheoryEuclideanSpace`).

We establish:
1. Algebraic, congruence, rescaling, and continuity properties of `localGaussMap` and its
   radius-parameterized families.
2. The Gauss-map Brouwer degree identity
   `sphericalDegree (localGaussMap v a r) = brouwerDegree v (Metric.ball a r) 0`, nonvanishing-ball
   vanishing, annular radius invariance, and straight-line sphere homotopy invariance.
3. Isolating-radius independence and Brouwer-degree characterization of `localGaussIndex v a`,
   local germ invariance, positive rescaling invariance, vanishing at non-zeros and non-isolated
   zeros, and normalization `localGaussIndex (fun x ↦ x - a) a = 1` and `localGaussIndex id 0 = 1`.
4. Hopf punctured-domain vanishing, the global index-sum formula
   `brouwerDegree v U 0 = ∑ a ∈ S, localGaussIndex v a`, and outward boundary homotopy formulas
   (including the positive inner-product criterion on `[InnerProductSpace ℝ E]`).
5. On Euclidean spaces `EuclideanSpace ℝ (Fin d)`: Fréchet linearization
   `localGaussIndex v a = SignType.sign (LinearMap.det L)` at regular isolated zeros, and
   skew-product, Cartesian-product, parameterized linear-fiber, and radial outward factorization of
   `localGaussIndex`.

## Main declarations

- `PaperLib.Dynamics.localGaussMap`, `PaperLib.Dynamics.localGaussMap_of_ne_zero`,
  `PaperLib.Dynamics.coe_localGaussMap_of_ne_zero`, `PaperLib.Dynamics.localGaussMap_of_eq_zero`,
  `PaperLib.Dynamics.localGaussMap_congr_sphere`, `PaperLib.Dynamics.localGaussMap_smul_pos`,
  `PaperLib.Dynamics.localGaussMap_sub_self`, `PaperLib.Dynamics.localGaussMap_id`,
  `PaperLib.Dynamics.localGaussMap_const`, `PaperLib.Dynamics.continuous_localGaussMap`,
  `PaperLib.Dynamics.continuousOn_uncurry_localGaussMap`: normalized local spherical Gauss map and
  its algebraic and continuity properties.
- `PaperLib.Dynamics.sphericalDegree_localGaussMap_eq_brouwerDegree_ball`,
  `PaperLib.Dynamics.sphericalDegree_localGaussMap_eq_zero_of_forall_ne_zero`,
  `PaperLib.Dynamics.sphericalDegree_localGaussMap_eq_of_forall_annulus_ne_zero`,
  `PaperLib.Dynamics.sphericalDegree_localGaussMap_eq_of_forall_line_ne_zero`: Gauss-map Brouwer
  degree identity, nonvanishing-ball vanishing, annular radius invariance, and straight-line sphere
  homotopy invariance.
- `PaperLib.Dynamics.localGaussIndex`, `PaperLib.Dynamics.localGaussIndex_of_not_exists`,
  `PaperLib.Dynamics.localGaussIndex_eq_sphericalDegree_localGaussMap`,
  `PaperLib.Dynamics.localGaussIndex_eq_brouwerDegree_ball`,
  `PaperLib.Dynamics.localGaussIndex_congr_nhds`, `PaperLib.Dynamics.localGaussIndex_smul_pos`,
  `PaperLib.Dynamics.localGaussIndex_eq_zero_of_ne_zero`,
  `PaperLib.Dynamics.localGaussIndex_sub_self`, `PaperLib.Dynamics.localGaussIndex_id`,
  `PaperLib.Dynamics.localGaussIndex_const_of_ne_zero`,
  `PaperLib.Dynamics.localGaussIndex_zero_of_nontrivial`: isolated-zero local Gauss index,
  characterizations, germ invariance, vanishing laws, and normalization.
- `PaperLib.Dynamics.brouwerDegree_punctured_eq_zero`,
  `PaperLib.Dynamics.brouwerDegree_eq_sum_localGaussIndex`,
  `PaperLib.Dynamics.sum_localGaussIndex_eq_brouwerDegree_of_forall_line_ne_zero`,
  `PaperLib.Dynamics.sum_localGaussIndex_eq_brouwerDegree_of_inner_pos`: Hopf punctured-domain
  vanishing, index-sum formula, and outward boundary homotopy.
- `PaperLib.Dynamics.localGaussIndex_eq_sign_det_of_hasFDerivAt`,
  `PaperLib.Dynamics.localGaussIndex_euclideanSkewProdMap`,
  `PaperLib.Dynamics.localGaussIndex_euclideanProdMap`,
  `PaperLib.Dynamics.localGaussIndex_euclideanSkewProdMap_linear`,
  `PaperLib.Dynamics.localGaussIndex_euclideanProdMap_sub_self`,
  `PaperLib.Dynamics.localGaussIndex_euclideanProdMap_id`: Fréchet linearization and skew-product,
  Cartesian-product, linear-fiber, and radial outward factorization on Euclidean spaces.
-/

public section

namespace PaperLib.Dynamics

open Function Set Filter Topology
open _root_.Dynamics

section LocalSphericalGaussMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized local spherical Gauss map $\gamma_{v, a, r}$ on `Metric.sphere (0 : E) 1`, sending
`u` to `‖v (a + r • u)‖⁻¹ • v (a + r • u)` when `v (a + r • u) ≠ 0` and to `u` otherwise. -/
noncomputable def localGaussMap
    (v : E → E) (a : E) (r : ℝ) (u : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 := by
  classical
  exact if hv : v (a + r • (u : E)) = 0 then u
  else ⟨‖v (a + r • (u : E))‖⁻¹ • v (a + r • (u : E)), norm_inv_smul_mem_sphere hv⟩

/-- Evaluating `localGaussMap v a r u` when `v (a + r • u) ≠ 0`. -/
theorem localGaussMap_of_ne_zero (v : E → E) (a : E) (r : ℝ)
    {u : Metric.sphere (0 : E) 1} (hv : v (a + r • (u : E)) ≠ 0) :
    localGaussMap v a r u =
      ⟨‖v (a + r • (u : E))‖⁻¹ • v (a + r • (u : E)), norm_inv_smul_mem_sphere hv⟩ := by
  simp [localGaussMap, hv]

/-- Ambient vector value of `localGaussMap v a r u` when `v (a + r • u) ≠ 0`. -/
@[simp, grind =]
theorem coe_localGaussMap_of_ne_zero (v : E → E) (a : E) (r : ℝ)
    {u : Metric.sphere (0 : E) 1} (hv : v (a + r • (u : E)) ≠ 0) :
    (localGaussMap v a r u : E) = ‖v (a + r • (u : E))‖⁻¹ • v (a + r • (u : E)) :=
  congrArg Subtype.val (localGaussMap_of_ne_zero v a r hv)

/-- Fallback value of `localGaussMap v a r u` when `v (a + r • u) = 0`. -/
@[simp, grind =]
theorem localGaussMap_of_eq_zero (v : E → E) (a : E) (r : ℝ)
    {u : Metric.sphere (0 : E) 1} (hv : v (a + r • (u : E)) = 0) :
    localGaussMap v a r u = u := by
  simp [localGaussMap, hv]

/-- For `r ≥ 0` and `u ∈ Metric.sphere (0 : E) 1`, `a + r • u` lies on `Metric.sphere a r`. -/
theorem add_smul_mem_sphere (a : E) {r : ℝ} (hr : 0 ≤ r) (u : Metric.sphere (0 : E) 1) :
    a + r • (u : E) ∈ Metric.sphere a r := by
  rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr,
    mem_sphere_zero_iff_norm.mp u.2, mul_one]

/-- Pointwise congruence of `localGaussMap` for vector fields agreeing on `Metric.sphere a r`
(`r ≥ 0`). -/
theorem localGaussMap_congr_sphere {v₁ v₂ : E → E} {a : E} {r : ℝ} (hr : 0 ≤ r)
    (hfg : EqOn v₁ v₂ (Metric.sphere a r)) :
    localGaussMap v₁ a r = localGaussMap v₂ a r := by
  funext u
  have heq : v₁ (a + r • (u : E)) = v₂ (a + r • (u : E)) := hfg (add_smul_mem_sphere a hr u)
  by_cases hv : v₂ (a + r • (u : E)) = 0
  · rw [localGaussMap_of_eq_zero v₁ a r (heq.trans hv), localGaussMap_of_eq_zero v₂ a r hv]
  · apply Subtype.ext
    rw [coe_localGaussMap_of_ne_zero v₁ a r (heq.symm ▸ hv),
      coe_localGaussMap_of_ne_zero v₂ a r hv, heq]

/-- Positive scalar rescaling `c • v` (`c > 0`) leaves `localGaussMap` unchanged. -/
theorem localGaussMap_smul_pos (v : E → E) (a : E) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    localGaussMap (fun x ↦ c • v x) a r = localGaussMap v a r := by
  funext u
  by_cases hv : v (a + r • (u : E)) = 0
  · have hcv : c • v (a + r • (u : E)) = 0 := by rw [hv, smul_zero]
    rw [localGaussMap_of_eq_zero _ a r hcv, localGaussMap_of_eq_zero v a r hv]
  · have hcv : c • v (a + r • (u : E)) ≠ 0 := smul_ne_zero hc.ne' hv
    apply Subtype.ext
    rw [coe_localGaussMap_of_ne_zero _ a r hcv, coe_localGaussMap_of_ne_zero v a r hv,
      norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul,
      inv_mul_cancel_right₀ hc.ne']

/-- At radius `r = 0`, if `v a ≠ 0`, `localGaussMap v a 0` is the constant sphere map
`u ↦ ‖v a‖⁻¹ • v a`. -/
theorem localGaussMap_zero_radius {v : E → E} {a : E} (hva : v a ≠ 0) :
    localGaussMap v a 0 =
      fun _ ↦ ⟨‖v a‖⁻¹ • v a, norm_inv_smul_mem_sphere hva⟩ := by
  funext u
  apply Subtype.ext
  have hu : v (a + (0 : ℝ) • (u : E)) ≠ 0 := by simpa using hva
  simpa using coe_localGaussMap_of_ne_zero v a 0 hu

/-- For `r > 0`, the outward affine field `x ↦ x - a` has `localGaussMap (· - a) a r = id`. -/
theorem localGaussMap_sub_self (a : E) {r : ℝ} (hr : 0 < r) :
    localGaussMap (fun x : E ↦ x - a) a r = id := by
  funext u
  apply Subtype.ext
  have hu_norm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : (u : E) ≠ 0 := norm_ne_zero_iff.mp (hu_norm.trans_ne one_ne_zero)
  have hru_ne : (a + r • (u : E)) - a ≠ 0 := by
    rw [add_sub_cancel_left]; exact smul_ne_zero hr.ne' hu_ne
  rw [coe_localGaussMap_of_ne_zero (fun x ↦ x - a) a r hru_ne]
  dsimp only [id]
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one,
    inv_smul_smul₀ hr.ne']

/-- For `r > 0`, the identity vector field `id : E → E` around `0` satisfies
`localGaussMap id 0 r = id`. -/
theorem localGaussMap_id {r : ℝ} (hr : 0 < r) :
    localGaussMap (id : E → E) 0 r = id := by
  have hid : (id : E → E) = fun x : E ↦ x - 0 := funext fun x ↦ (sub_zero x).symm
  rw [hid, localGaussMap_sub_self (0 : E) hr]

/-- For any nonzero vector `c ≠ 0`, the constant vector field `x ↦ c` has constant local Gauss map
`u ↦ ‖c‖⁻¹ • c`. -/
theorem localGaussMap_const (a : E) (r : ℝ) {c : E} (hc : c ≠ 0) :
    localGaussMap (fun _ : E ↦ c) a r =
      fun _ ↦ ⟨‖c‖⁻¹ • c, norm_inv_smul_mem_sphere hc⟩ := by
  funext u
  exact localGaussMap_of_ne_zero (fun _ ↦ c) a r hc

/-- If `r ≥ 0` and `v` is continuous and nonvanishing on `Metric.sphere a r`, then the normalized
local Gauss map `localGaussMap v a r` is continuous on `Metric.sphere (0 : E) 1`. -/
theorem continuous_localGaussMap {v : E → E} {a : E} {r : ℝ} (hr : 0 ≤ r)
    (hv_cont : ContinuousOn v (Metric.sphere a r))
    (hv_ne : ∀ x ∈ Metric.sphere a r, v x ≠ 0) :
    Continuous (localGaussMap v a r) := by
  let w : Metric.sphere (0 : E) 1 → E := fun u ↦ v (a + r • (u : E))
  have hw_cont : Continuous w :=
    hv_cont.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r))
      fun u ↦ add_smul_mem_sphere a hr u
  have hw_ne : ∀ u, w u ≠ 0 := fun u ↦ hv_ne _ (add_smul_mem_sphere a hr u)
  have hnorm_cont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
      (⟨‖w u‖⁻¹ • w u, norm_inv_smul_mem_sphere (hw_ne u)⟩ : Metric.sphere (0 : E) 1)) :=
    Continuous.subtype_mk
      (((continuous_norm.comp hw_cont).inv₀ fun u ↦ norm_ne_zero_iff.mpr (hw_ne u)).smul hw_cont) _
  exact hnorm_cont.congr fun u ↦ (localGaussMap_of_ne_zero v a r (hw_ne u)).symm

/-- Joint continuity of the radius-parameterized family `(t, u) ↦ localGaussMap v a (ρ t) u` on
`S ×ˢ univ` when `a + ρ t • u ∈ D` and `v` is continuous and nonvanishing there. -/
theorem continuousOn_uncurry_localGaussMap {v : E → E} {a : E} {ρ : ℝ → ℝ}
    {S : Set ℝ} {D : Set E} (hρ : ContinuousOn ρ S) (hv_cont : ContinuousOn v D)
    (hmaps : ∀ t ∈ S, ∀ u : Metric.sphere (0 : E) 1, a + ρ t • (u : E) ∈ D)
    (hv_ne : ∀ t ∈ S, ∀ u : Metric.sphere (0 : E) 1, v (a + ρ t • (u : E)) ≠ 0) :
    ContinuousOn (Function.uncurry fun t u ↦ localGaussMap v a (ρ t) u) (S ×ˢ univ) := by
  let P := S ×ˢ (univ : Set (Metric.sphere (0 : E) 1))
  have hφ : ContinuousOn (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ a + ρ p.1 • (p.2 : E)) P :=
    continuousOn_const.add ((hρ.comp continuousOn_fst mapsTo_fst_prod).smul
      (continuous_subtype_val.comp continuous_snd).continuousOn)
  have hw : ContinuousOn (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ v (a + ρ p.1 • (p.2 : E))) P :=
    hv_cont.comp hφ fun p hp ↦ hmaps p.1 hp.1 p.2
  rw [continuousOn_iff_continuous_domRestrict]
  have hw_sub : Continuous (fun q : P ↦ v (a + ρ q.1.1 • (q.1.2 : E))) :=
    continuousOn_iff_continuous_domRestrict.mp hw
  have hunit : Continuous (fun q : P ↦
      (⟨‖v (a + ρ q.1.1 • (q.1.2 : E))‖⁻¹ • v (a + ρ q.1.1 • (q.1.2 : E)),
        norm_inv_smul_mem_sphere (hv_ne q.1.1 q.2.1 q.1.2)⟩ : Metric.sphere (0 : E) 1)) :=
    Continuous.subtype_mk
      (((continuous_norm.comp hw_sub).inv₀
        fun q ↦ norm_ne_zero_iff.mpr (hv_ne q.1.1 q.2.1 q.1.2)).smul hw_sub) _
  exact hunit.congr fun q ↦ (localGaussMap_of_ne_zero v a (ρ q.1.1) (hv_ne q.1.1 q.2.1 q.1.2)).symm

end LocalSphericalGaussMap

section LocalGaussDegreeAndIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [BrouwerDegreeTheory E]

/-- Straight-line homotopy invariance of `sphericalDegree (localGaussMap · a r)` (`r ≥ 0`) on
`Metric.sphere a r`. -/
theorem sphericalDegree_localGaussMap_eq_of_forall_line_ne_zero
    {v₀ v₁ : E → E} {a : E} {r : ℝ} (hr : 0 ≤ r)
    (hv₀_cont : ContinuousOn v₀ (Metric.sphere a r))
    (hv₁_cont : ContinuousOn v₁ (Metric.sphere a r))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.sphere a r, (1 - t) • v₀ x + t • v₁ x ≠ 0) :
    sphericalDegree (localGaussMap v₀ a r) = sphericalDegree (localGaussMap v₁ a r) := by
  have hv₀_ne : ∀ x ∈ Metric.sphere a r, v₀ x ≠ 0 := fun x hx h0 ↦
    hne 0 (left_mem_Icc.mpr zero_le_one) x hx (by simp [h0])
  have hv₁_ne : ∀ x ∈ Metric.sphere a r, v₁ x ≠ 0 := fun x hx h0 ↦
    hne 1 (right_mem_Icc.mpr zero_le_one) x hx (by simp [h0])
  refine sphericalDegree_eq_of_forall_line_ne_zero
    (continuous_localGaussMap hr hv₀_cont hv₀_ne)
    (continuous_localGaussMap hr hv₁_cont hv₁_ne) fun t ⟨ht0, ht1⟩ u hEq ↦ ?_
  have hx_mem : a + r • (u : E) ∈ Metric.sphere a r := add_smul_mem_sphere a hr u
  have hy₀_ne : v₀ (a + r • (u : E)) ≠ 0 := hv₀_ne _ hx_mem
  have hy₁_ne : v₁ (a + r • (u : E)) ≠ 0 := hv₁_ne _ hx_mem
  rw [coe_localGaussMap_of_ne_zero v₀ a r hy₀_ne, coe_localGaussMap_of_ne_zero v₁ a r hy₁_ne,
    smul_smul, smul_smul] at hEq
  let α : ℝ := (1 - t) * ‖v₀ (a + r • (u : E))‖⁻¹
  let β : ℝ := t * ‖v₁ (a + r • (u : E))‖⁻¹
  have hα_nonneg : 0 ≤ α := mul_nonneg (sub_nonneg.mpr ht1) (inv_nonneg.mpr (norm_nonneg _))
  have hβ_nonneg : 0 ≤ β := mul_nonneg ht0 (inv_nonneg.mpr (norm_nonneg _))
  have hsum_pos : 0 < α + β := by
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · have : 0 < β := mul_pos zero_lt_one (inv_pos.mpr (norm_pos_iff.mpr hy₁_ne))
      linarith
    · have : 0 < α := mul_pos (sub_pos.mpr hlt) (inv_pos.mpr (norm_pos_iff.mpr hy₀_ne))
      linarith
  let s : ℝ := β / (α + β)
  have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hβ_nonneg hsum_pos.le, (div_le_one hsum_pos).mpr (by linarith)⟩
  have h1s : 1 - s = (α + β)⁻¹ * α := by dsimp [s]; field_simp; ring
  have hs_eq : s = (α + β)⁻¹ * β := div_eq_inv_mul β (α + β)
  refine hne s hs_mem _ hx_mem ?_
  have hcomb : (1 - s) • v₀ (a + r • (u : E)) + s • v₁ (a + r • (u : E)) =
      (α + β)⁻¹ • (α • v₀ (a + r • (u : E)) + β • v₁ (a + r • (u : E))) := by
    rw [h1s, hs_eq, smul_add, smul_smul, smul_smul]
  rw [hcomb, show α • v₀ (a + r • (u : E)) + β • v₁ (a + r • (u : E)) = 0 from hEq, smul_zero]

/-- If `v` is continuous and has no zeros on `Metric.closedBall a r` (`r > 0`), then
`sphericalDegree (localGaussMap v a r) = 0`. -/
theorem sphericalDegree_localGaussMap_eq_zero_of_forall_ne_zero
    {v : E → E} {a : E} {r : ℝ} (hr : 0 < r)
    (hv_cont : ContinuousOn v (Metric.closedBall a r))
    (hv_ne : ∀ x ∈ Metric.closedBall a r, v x ≠ 0) :
    sphericalDegree (localGaussMap v a r) = 0 := by
  let H : ℝ → Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    fun t u ↦ localGaussMap v a (t * r) u
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Metric.sphere (0 : E) 1,
      a + (t * r) • (u : E) ∈ Metric.closedBall a r := fun t ⟨ht0, ht1⟩ u ↦ by
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht0 hr.le), mem_sphere_zero_iff_norm.mp u.2, mul_one]
    nlinarith
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_uncurry_localGaussMap (continuousOn_id.mul continuousOn_const) hv_cont hmem
      fun t ht u ↦ hv_ne _ (hmem t ht u)
  have hhom := sphericalDegree_homotopy_invariant hH_cont (right_mem_Icc.mpr zero_le_one)
  have hH1 : H 1 = localGaussMap v a r := by dsimp only [H]; rw [one_mul]
  have hva : v a ≠ 0 := hv_ne a (Metric.mem_closedBall_self hr.le)
  have hH0 : H 0 = fun _ ↦ ⟨‖v a‖⁻¹ • v a, norm_inv_smul_mem_sphere hva⟩ := by
    dsimp only [H]; rw [zero_mul, localGaussMap_zero_radius hva]
  rw [hH1, hH0, sphericalDegree_const] at hhom
  exact hhom

/-- Annular radius invariance of `sphericalDegree (localGaussMap v a ·)`: if `0 < r₁ ≤ r₂`, `v` is
continuous on `Metric.closedBall a r₂`, and `v` has no zeros on
`Metric.closedBall a r₂ \ Metric.ball a r₁`, then
`sphericalDegree (localGaussMap v a r₁) = sphericalDegree (localGaussMap v a r₂)`. -/
theorem sphericalDegree_localGaussMap_eq_of_forall_annulus_ne_zero
    {v : E → E} {a : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hv_cont : ContinuousOn v (Metric.closedBall a r₂))
    (hv_ne : ∀ x ∈ Metric.closedBall a r₂ \ Metric.ball a r₁, v x ≠ 0) :
    sphericalDegree (localGaussMap v a r₁) = sphericalDegree (localGaussMap v a r₂) := by
  let ρ : ℝ → ℝ := fun t ↦ (1 - t) * r₁ + t * r₂
  let H : ℝ → Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    fun t u ↦ localGaussMap v a (ρ t) u
  have hρ_bounds : ∀ t ∈ Icc (0 : ℝ) 1, r₁ ≤ ρ t ∧ ρ t ≤ r₂ := fun t ⟨ht0, ht1⟩ ↦
    ⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Metric.sphere (0 : E) 1,
      a + ρ t • (u : E) ∈ Metric.closedBall a r₂ \ Metric.ball a r₁ := fun t ht u ↦ by
    obtain ⟨hlo, hhi⟩ := hρ_bounds t ht
    have hρ_nonneg : 0 ≤ ρ t := hr₁.le.trans hlo
    have hdist : dist (a + ρ t • (u : E)) a = ρ t := by
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hρ_nonneg,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    exact ⟨Metric.mem_closedBall.mpr (hdist.trans_le hhi),
      fun hb ↦ (not_lt_of_ge hlo) (hdist ▸ Metric.mem_ball.mp hb)⟩
  have hρ_cont : Continuous ρ :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_uncurry_localGaussMap hρ_cont.continuousOn
      (hv_cont.mono Set.sdiff_subset) hmem fun t ht u ↦ hv_ne _ (hmem t ht u)
  have hhom := sphericalDegree_homotopy_invariant hH_cont (right_mem_Icc.mpr zero_le_one)
  have hH0 : H 0 = localGaussMap v a r₁ := by dsimp only [H, ρ]; ring_nf
  have hH1 : H 1 = localGaussMap v a r₂ := by dsimp only [H, ρ]; ring_nf
  rw [hH1, hH0] at hhom
  exact hhom.symm

/-- **Gauss-map Brouwer degree identity**: if `r > 0`, `v` is continuous on `Metric.closedBall a r`,
and `v` has no zeros on `Metric.sphere a r`, then
`sphericalDegree (localGaussMap v a r) = brouwerDegree v (Metric.ball a r) 0`. -/
theorem sphericalDegree_localGaussMap_eq_brouwerDegree_ball
    {v : E → E} {a : E} {r : ℝ} (hr : 0 < r)
    (hv_cont : ContinuousOn v (Metric.closedBall a r))
    (hv_ne : ∀ x ∈ Metric.sphere a r, v x ≠ 0) :
    sphericalDegree (localGaussMap v a r) = brouwerDegree v (Metric.ball a r) 0 := by
  let g := localGaussMap v a r
  let f : E → E := radialConeExtension g
  have hg_cont : Continuous g :=
    continuous_localGaussMap hr.le (hv_cont.mono Metric.sphere_subset_closedBall) hv_ne
  have hf_cont : Continuous f := continuous_radialConeExtension hg_cont
  let fa : E → E := fun x ↦ f (x - a)
  have hfa_cont : Continuous fa := hf_cont.comp (continuous_id.sub continuous_const)
  have hball_eq : brouwerDegree v (Metric.ball a r) 0 = brouwerDegree fa (Metric.ball a r) 0 := by
    refine brouwerDegree_eq_of_straightLine_notMem_frontier Metric.isOpen_ball
      Metric.isBounded_ball hfa_cont.continuousOn
      (hv_cont.mono Metric.closure_ball_subset_closedBall) ?_
    intro t ⟨ht0, ht1⟩ x hx_fr
    have hx_sph : x ∈ Metric.sphere a r := Metric.frontier_ball_subset_sphere hx_fr
    have hnorm_xa : ‖x - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hx_sph
    have hxa_ne : x - a ≠ 0 := norm_ne_zero_iff.mp (hnorm_xa.trans_ne hr.ne')
    have hu_eq : a + r • (‖x - a‖⁻¹ • (x - a)) = x := by
      rw [hnorm_xa, smul_inv_smul₀ hr.ne', add_sub_cancel]
    have hvx_ne : v x ≠ 0 := hv_ne x hx_sph
    have hfa_val : fa x = (r * ‖v x‖⁻¹) • v x := by
      dsimp only [fa, f]
      rw [radialConeExtension_of_ne_zero g hxa_ne,
        coe_localGaussMap_of_ne_zero v a r (hu_eq.symm ▸ hvx_ne), hu_eq, hnorm_xa, smul_smul]
    have hcoeff_pos : 0 < (1 - t) * (r * ‖v x‖⁻¹) + t := by
      have hrv_pos : 0 < r * ‖v x‖⁻¹ := mul_pos hr (inv_pos.mpr (norm_pos_iff.mpr hvx_ne))
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · linarith
      · nlinarith
    rw [hfa_val, smul_smul, ← add_smul]
    exact smul_ne_zero hcoeff_pos.ne' hvx_ne
  let R : ℝ := ‖a‖ + r + 1
  have hR_pos : 0 < R := by have := norm_nonneg a; linarith
  have hsub : Metric.ball a r ⊆ Metric.ball (0 : E) R := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hz' : ‖z - a‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - a) + a‖ := by abel_nf
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ < R := by linarith
  have hexc : brouwerDegree fa (Metric.ball 0 R) 0 = brouwerDegree fa (Metric.ball a r) 0 := by
    refine brouwerDegree_excision Metric.isOpen_ball Metric.isBounded_ball
      hfa_cont.continuousOn Metric.isOpen_ball hsub ?_
    rintro ⟨z, ⟨_, hz_not⟩, hfz⟩
    have hza : z - a = 0 := (radialConeExtension_eq_zero_iff g (z - a)).mp hfz
    exact hz_not ((sub_eq_zero.mp hza) ▸ Metric.mem_ball_self hr)
  let H : ℝ → E → E := fun t x ↦ f (x - t • a)
  have hH_cont : ContinuousOn (Function.uncurry H)
      (Icc (0 : ℝ) 1 ×ˢ closure (Metric.ball (0 : E) R)) :=
    (hf_cont.comp (continuous_snd.sub (continuous_fst.smul continuous_const))).continuousOn
  have h_fr : ∀ t ∈ Icc (0 : ℝ) 1, (0 : E) ∉ H t '' frontier (Metric.ball (0 : E) R) := by
    rintro t ⟨ht0, ht1⟩ ⟨z, hz_fr, hHz⟩
    have hzeq : z = t • a := sub_eq_zero.mp ((radialConeExtension_eq_zero_iff g _).mp hHz)
    have hta_mem : t • a ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
      have hle : t * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg a)
      linarith
    have hz_not : z ∉ interior (Metric.ball (0 : E) R) := hz_fr.2
    rw [Metric.isOpen_ball.interior_eq] at hz_not
    exact hz_not (hzeq ▸ hta_mem)
  have hhom := brouwerDegree_homotopy_invariant_one Metric.isOpen_ball Metric.isBounded_ball
    hH_cont continuousOn_const h_fr
  have hH1 : H 1 = fa := by ext x; simp [H, fa]
  have hH0 : H 0 = f := by ext x; simp [H]
  rw [hH1, hH0] at hhom
  rw [hball_eq, ← hexc, hhom, brouwerDegree_radialConeExtension_ball hg_cont hR_pos]

/-- Local Gauss index $\mathrm{ind}_{\mathrm{G}}(v, a) \in \mathbb{Z}$ of a vector field `v : E → E`
at `a : E`, equal to `sphericalDegree (localGaussMap v a (r₀ / 2))` for an isolating radius `r₀ > 0`
on `Metric.closedBall a r₀` (and `0` if no such isolating radius exists). -/
noncomputable def localGaussIndex (v : E → E) (a : E) : ℤ := by
  classical
  exact if h : ∃ r₀ > 0, ContinuousOn v (Metric.closedBall a r₀) ∧
      ∀ x ∈ Metric.closedBall a r₀ \ {a}, v x ≠ 0 then
    sphericalDegree (localGaussMap v a (Classical.choose h / 2))
  else 0

/-- Fallback value of `localGaussIndex v a` when `v` admits no isolating closed ball around `a`. -/
theorem localGaussIndex_of_not_exists {v : E → E} {a : E}
    (h : ¬ ∃ r₀ > 0, ContinuousOn v (Metric.closedBall a r₀) ∧
      ∀ x ∈ Metric.closedBall a r₀ \ {a}, v x ≠ 0) :
    localGaussIndex v a = 0 := by
  simp only [localGaussIndex, h, ↓reduceDIte]

/-- Characterization of `localGaussIndex v a` on any isolating closed ball `Metric.closedBall a r`
(`r > 0`) as `sphericalDegree (localGaussMap v a r)`. -/
theorem localGaussIndex_eq_sphericalDegree_localGaussMap
    {v : E → E} {a : E} {r : ℝ} (hr : 0 < r)
    (hv_cont : ContinuousOn v (Metric.closedBall a r))
    (hv_iso : ∀ x ∈ Metric.closedBall a r \ {a}, v x ≠ 0) :
    localGaussIndex v a = sphericalDegree (localGaussMap v a r) := by
  have hex : ∃ r₀ > 0, ContinuousOn v (Metric.closedBall a r₀) ∧
      ∀ x ∈ Metric.closedBall a r₀ \ {a}, v x ≠ 0 := ⟨r, hr, hv_cont, hv_iso⟩
  simp only [localGaussIndex, hex, ↓reduceDIte]
  obtain ⟨hr₀_pos, hv_cont₀, hv_iso₀⟩ := Classical.choose_spec hex
  let r₀ := Classical.choose hex
  let m : ℝ := min (r₀ / 2) r
  have hm_pos : 0 < m := lt_min (half_pos hr₀_pos) hr
  have h1 : sphericalDegree (localGaussMap v a m) =
      sphericalDegree (localGaussMap v a (r₀ / 2)) :=
    sphericalDegree_localGaussMap_eq_of_forall_annulus_ne_zero hm_pos (min_le_left _ _)
      (hv_cont₀.mono (Metric.closedBall_subset_closedBall (half_lt_self hr₀_pos).le))
      fun x ⟨hx_cl, hx_not⟩ ↦ hv_iso₀ x
        ⟨Metric.closedBall_subset_closedBall (half_lt_self hr₀_pos).le hx_cl,
          fun hxa ↦ hx_not (Set.mem_singleton_iff.mp hxa ▸ Metric.mem_ball_self hm_pos)⟩
  have h2 : sphericalDegree (localGaussMap v a m) = sphericalDegree (localGaussMap v a r) :=
    sphericalDegree_localGaussMap_eq_of_forall_annulus_ne_zero hm_pos (min_le_right _ _) hv_cont
      fun x ⟨hx_cl, hx_not⟩ ↦ hv_iso x ⟨hx_cl,
        fun hxa ↦ hx_not (Set.mem_singleton_iff.mp hxa ▸ Metric.mem_ball_self hm_pos)⟩
  exact h1.symm.trans h2

/-- Characterization of `localGaussIndex v a` on any isolating closed ball `Metric.closedBall a r`
(`r > 0`) as the Brouwer degree `brouwerDegree v (Metric.ball a r) 0`. -/
theorem localGaussIndex_eq_brouwerDegree_ball
    {v : E → E} {a : E} {r : ℝ} (hr : 0 < r)
    (hv_cont : ContinuousOn v (Metric.closedBall a r))
    (hv_iso : ∀ x ∈ Metric.closedBall a r \ {a}, v x ≠ 0) :
    localGaussIndex v a = brouwerDegree v (Metric.ball a r) 0 := by
  rw [localGaussIndex_eq_sphericalDegree_localGaussMap hr hv_cont hv_iso]
  refine sphericalDegree_localGaussMap_eq_brouwerDegree_ball hr hv_cont fun x hx ↦
    hv_iso x ⟨Metric.sphere_subset_closedBall hx, fun hxa ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hxa, Metric.mem_sphere, dist_self] at hx
  exact hr.ne hx

/-- Local germ invariance: if `v₁` and `v₂` agree eventually near `a`, then
`localGaussIndex v₁ a = localGaussIndex v₂ a`. -/
theorem localGaussIndex_congr_nhds {v₁ v₂ : E → E} {a : E} (hev : v₁ =ᶠ[nhds a] v₂) :
    localGaussIndex v₁ a = localGaussIndex v₂ a := by
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have heq_cl : EqOn v₁ v₂ (Metric.closedBall a (δ / 2)) :=
    fun x hx ↦ hδ_eq x (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hx)
  by_cases hex₁ : ∃ r₀ > 0, ContinuousOn v₁ (Metric.closedBall a r₀) ∧
      ∀ x ∈ Metric.closedBall a r₀ \ {a}, v₁ x ≠ 0
  · obtain ⟨r₁, hr₁_pos, hv₁_cont, hv₁_iso⟩ := hex₁
    let r : ℝ := min r₁ (δ / 2)
    have hr_pos : 0 < r := lt_min hr₁_pos (half_pos hδ_pos)
    have heq_r : EqOn v₁ v₂ (Metric.closedBall a r) :=
      heq_cl.mono (Metric.closedBall_subset_closedBall (min_le_right _ _))
    have hv₁_cont_r : ContinuousOn v₁ (Metric.closedBall a r) :=
      hv₁_cont.mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
    have hv₁_iso_r : ∀ x ∈ Metric.closedBall a r \ {a}, v₁ x ≠ 0 := fun x hx ↦
      hv₁_iso x ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hx.1, hx.2⟩
    have hv₂_cont_r : ContinuousOn v₂ (Metric.closedBall a r) := hv₁_cont_r.congr heq_r.symm
    have hv₂_iso_r : ∀ x ∈ Metric.closedBall a r \ {a}, v₂ x ≠ 0 :=
      fun x hx ↦ heq_r hx.1 ▸ hv₁_iso_r x hx
    rw [localGaussIndex_eq_sphericalDegree_localGaussMap hr_pos hv₁_cont_r hv₁_iso_r,
      localGaussIndex_eq_sphericalDegree_localGaussMap hr_pos hv₂_cont_r hv₂_iso_r,
      localGaussMap_congr_sphere hr_pos.le (heq_r.mono Metric.sphere_subset_closedBall)]
  · have hex₂ : ¬ ∃ r₀ > 0, ContinuousOn v₂ (Metric.closedBall a r₀) ∧
        ∀ x ∈ Metric.closedBall a r₀ \ {a}, v₂ x ≠ 0 := by
      rintro ⟨r₂, hr₂_pos, hv₂_cont, hv₂_iso⟩
      let r : ℝ := min r₂ (δ / 2)
      have hr_pos : 0 < r := lt_min hr₂_pos (half_pos hδ_pos)
      have heq_r : EqOn v₁ v₂ (Metric.closedBall a r) :=
        heq_cl.mono (Metric.closedBall_subset_closedBall (min_le_right _ _))
      exact hex₁ ⟨r, hr_pos,
        (hv₂_cont.mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).congr heq_r,
        fun x hx ↦ (heq_r hx.1).symm ▸
          hv₂_iso x ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hx.1, hx.2⟩⟩
    rw [localGaussIndex_of_not_exists hex₁, localGaussIndex_of_not_exists hex₂]

/-- Positive scalar rescaling `c • v` (`c > 0`) leaves `localGaussIndex` unchanged. -/
theorem localGaussIndex_smul_pos (v : E → E) (a : E) {c : ℝ} (hc : 0 < c) :
    localGaussIndex (fun x ↦ c • v x) a = localGaussIndex v a := by
  by_cases hex : ∃ r₀ > 0, ContinuousOn v (Metric.closedBall a r₀) ∧
      ∀ x ∈ Metric.closedBall a r₀ \ {a}, v x ≠ 0
  · obtain ⟨r₀, hr₀_pos, hv_cont, hv_iso⟩ := hex
    have hcv_cont : ContinuousOn (fun x ↦ c • v x) (Metric.closedBall a r₀) := hv_cont.const_smul c
    rw [localGaussIndex_eq_sphericalDegree_localGaussMap hr₀_pos hcv_cont
        (fun x hx ↦ smul_ne_zero hc.ne' (hv_iso x hx)),
      localGaussIndex_eq_sphericalDegree_localGaussMap hr₀_pos hv_cont hv_iso,
      localGaussMap_smul_pos v a r₀ hc]
  · have hex_c : ¬ ∃ r₀ > 0, ContinuousOn (fun x ↦ c • v x) (Metric.closedBall a r₀) ∧
        ∀ x ∈ Metric.closedBall a r₀ \ {a}, c • v x ≠ 0 := by
      rintro ⟨r₀, hr₀_pos, hcv_cont, hcv_iso⟩
      have hv_eq : v = fun x ↦ c⁻¹ • (c • v x) := funext fun x ↦ (inv_smul_smul₀ hc.ne' (v x)).symm
      exact hex ⟨r₀, hr₀_pos, hv_eq ▸ hcv_cont.const_smul c⁻¹,
        fun x hx h0 ↦ hcv_iso x hx (by rw [h0, smul_zero])⟩
    rw [localGaussIndex_of_not_exists hex_c, localGaussIndex_of_not_exists hex]

/-- If `v` is continuous on a neighborhood `D` of `a` and `v a ≠ 0`, then
`localGaussIndex v a = 0`. -/
theorem localGaussIndex_eq_zero_of_ne_zero {v : E → E} {D : Set E} {a : E}
    (hD : D ∈ nhds a) (hv_cont : ContinuousOn v D) (hva : v a ≠ 0) :
    localGaussIndex v a = 0 := by
  have hcontAt : ContinuousAt v a := hv_cont.continuousAt hD
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hD (hcontAt (isOpen_ne.mem_nhds hva)))
  have hsub_D : Metric.closedBall a (δ / 2) ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans fun _ hx ↦ (hδ hx).1
  have hne_cl : ∀ x ∈ Metric.closedBall a (δ / 2), v x ≠ 0 :=
    fun _ hx ↦ (hδ (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hx)).2
  rw [localGaussIndex_eq_sphericalDegree_localGaussMap (half_pos hδ_pos) (hv_cont.mono hsub_D)
    fun x hx ↦ hne_cl x hx.1]
  exact sphericalDegree_localGaussMap_eq_zero_of_forall_ne_zero (half_pos hδ_pos)
    (hv_cont.mono hsub_D) hne_cl

/-- The outward radial field `x ↦ x - a` has local Gauss index `1` at `a`. -/
theorem localGaussIndex_sub_self (a : E) :
    localGaussIndex (fun x : E ↦ x - a) a = 1 := by
  have hcont : ContinuousOn (fun x : E ↦ x - a) (Metric.closedBall a 1) := by fun_prop
  rw [localGaussIndex_eq_sphericalDegree_localGaussMap zero_lt_one hcont
      (fun _ hx ↦ sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hx.2)),
    localGaussMap_sub_self a zero_lt_one, sphericalDegree_id]

/-- Normalization at `0`: `localGaussIndex id 0 = 1`. -/
@[simp, grind =]
theorem localGaussIndex_id :
    localGaussIndex (id : E → E) 0 = 1 := by
  have hid : (id : E → E) = fun x : E ↦ x - 0 := funext fun x ↦ (sub_zero x).symm
  rw [hid, localGaussIndex_sub_self (0 : E)]

/-- Every nonzero constant vector field `x ↦ c` (`c ≠ 0`) has
`localGaussIndex (fun _ ↦ c) a = 0`. -/
theorem localGaussIndex_const_of_ne_zero (a : E) {c : E} (hc : c ≠ 0) :
    localGaussIndex (fun _ : E ↦ c) a = 0 :=
  localGaussIndex_eq_zero_of_ne_zero Filter.univ_mem continuousOn_const hc

/-- On any nontrivial real normed space `[Nontrivial E]`, `a` is not an isolated zero of the
identically zero vector field `0`, so `localGaussIndex (fun _ ↦ 0) a = 0`. -/
theorem localGaussIndex_zero_of_nontrivial [Nontrivial E] (a : E) :
    localGaussIndex (fun _ : E ↦ (0 : E)) a = 0 := by
  refine localGaussIndex_of_not_exists ?_
  rintro ⟨r₀, hr₀_pos, _, hiso⟩
  obtain ⟨y, hy_ne⟩ := exists_ne (0 : E)
  let x : E := a + (r₀ / 2) • (‖y‖⁻¹ • y)
  have hx_dist : dist x a = r₀ / 2 := by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (half_pos hr₀_pos).le,
      mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_sphere hy_ne), mul_one]
  have hx_cl : x ∈ Metric.closedBall a r₀ :=
    Metric.mem_closedBall.mpr (hx_dist.trans_le (half_lt_self hr₀_pos).le)
  have hx_ne : x ≠ a := fun hEq ↦ by
    have : (0 : ℝ) = r₀ / 2 := by rw [← dist_self a]; simpa [hEq] using hx_dist
    linarith [half_pos hr₀_pos]
  exact hiso x ⟨hx_cl, Set.mem_singleton_iff.not.mpr hx_ne⟩ rfl

end LocalGaussDegreeAndIndex

section HopfPuncturedDomainAndIndexSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [BrouwerDegreeTheory E]

/-- **Hopf punctured-domain vanishing**: if `U` is a bounded open set, `v` is continuous on
`closure U` with `0 ∉ v '' frontier U`, `S : Finset E` contains all zeros of `v` in `U`, and
`η > 0`, then `brouwerDegree v (U \ ⋃ a ∈ S, Metric.closedBall a η) 0 = 0`. -/
theorem brouwerDegree_punctured_eq_zero
    {v : E → E} {U : Set E} {S : Finset E} {η : ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hv_cont : ContinuousOn v (closure U)) (hv_fr : (0 : E) ∉ v '' frontier U)
    (hzeros : ∀ x ∈ U, v x = 0 → x ∈ S) (hη : 0 < η) :
    brouwerDegree v (U \ ⋃ a ∈ S, Metric.closedBall a η) 0 = 0 := by
  let K : Set E := ⋃ a ∈ S, Metric.closedBall a η
  have hK_closed : IsClosed K :=
    S.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hUη_open : IsOpen (U \ K) := hU_open.sdiff hK_closed
  have hUη_bdd : Bornology.IsBounded (U \ K) := hU_bdd.subset Set.sdiff_subset
  have hcl_sub : closure (U \ K) ⊆ closure U := closure_mono Set.sdiff_subset
  refine brouwerDegree_eq_zero_of_notMem_image_closure hUη_open hUη_bdd
    (hv_cont.mono hcl_sub) ?_
  rintro ⟨x, hx_cl, hvx⟩
  have hx_U : x ∈ U := by
    by_contra hx_notU
    have hx_fr : x ∈ frontier U := ⟨hcl_sub hx_cl, by rwa [hU_open.interior_eq]⟩
    exact hv_fr ⟨x, hx_fr, hvx⟩
  have hx_S : x ∈ S := hzeros x hx_U hvx
  have hdisj : Disjoint (Metric.ball x η) (U \ K) := by
    refine Set.disjoint_left.mpr fun y hy_ball hy_diff ↦ hy_diff.2 ?_
    exact Set.mem_biUnion hx_S (Metric.ball_subset_closedBall hy_ball)
  exact Set.disjoint_left.mp (hdisj.closure_right Metric.isOpen_ball)
    (Metric.mem_ball_self hη) hx_cl

/-- **Hopf index-sum formula**: if `U` is a bounded open set, `v` is continuous on `closure U`
with `0 ∉ v '' frontier U`, and `S : Finset E` is a finite subset of `U` containing all zeros of
`v` in `U`, then `brouwerDegree v U 0 = ∑ a ∈ S, localGaussIndex v a`. -/
theorem brouwerDegree_eq_sum_localGaussIndex
    {v : E → E} {U : Set E} {S : Finset E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hv_cont : ContinuousOn v (closure U)) (hv_fr : (0 : E) ∉ v '' frontier U)
    (hSU : ∀ a ∈ S, a ∈ U) (hzeros : ∀ x ∈ U, v x = 0 → x ∈ S) :
    brouwerDegree v U 0 = ∑ a ∈ S, localGaussIndex v a := by
  have hrad_U : ∀ a ∈ S, ∃ r > 0, Metric.closedBall a r ⊆ U := fun a ha ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open a (hSU a ha)
    exact ⟨δ / 2, half_pos hδ_pos,
      (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub⟩
  classical
  let radU : E → ℝ := fun a ↦ if ha : a ∈ S then Classical.choose (hrad_U a ha) else 1
  have hradU_pos : ∀ a ∈ S, 0 < radU a := fun a ha ↦ by
    simpa [radU, ha] using (Classical.choose_spec (hrad_U a ha)).1
  have hradU_sub : ∀ a ∈ S, Metric.closedBall a (radU a) ⊆ U := fun a ha ↦ by
    simpa [radU, ha] using (Classical.choose_spec (hrad_U a ha)).2
  let pairs := (S ×ˢ S).filter fun p : E × E ↦ p.1 ≠ p.2
  let radii : Finset ℝ :=
    {1} ∪ S.image radU ∪ pairs.image fun p ↦ dist p.1 p.2 / 3
  have hradii_nonempty : radii.Nonempty := ⟨1, by simp [radii]⟩
  let η : ℝ := radii.min' hradii_nonempty
  have hη_pos : 0 < η := by
    rw [Finset.lt_min'_iff]
    intro y hy
    simp only [radii, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hy
    rcases hy with (rfl | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩
    · exact zero_lt_one
    · exact hradU_pos a ha
    · have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact div_pos (dist_pos.mpr hp_ne) (by norm_num)
  have hη_sub : ∀ a ∈ S, Metric.closedBall a η ⊆ U := fun a ha ↦
    (Metric.closedBall_subset_closedBall (Finset.min'_le radii (radU a) (by
      simp only [radii, Finset.mem_union, Finset.mem_image]
      left; right; exact ⟨a, ha, rfl⟩))).trans (hradU_sub a ha)
  have hη_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * η < dist a b := fun a ha b hb hab ↦ by
    have hmem : dist a b / 3 ∈ radii := by
      simp only [radii, Finset.mem_union, Finset.mem_image]
      right
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    have hle : η ≤ dist a b / 3 := Finset.min'_le radii _ hmem
    have hdist_pos : 0 < dist a b := dist_pos.mpr hab
    linarith
  have hdisj : (S : Set E).PairwiseDisjoint fun a ↦ Metric.ball a η := by
    intro a ha b hb hab
    refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
    have h1 : dist x a < η := Metric.mem_ball.mp hxa
    have h2 : dist x b < η := Metric.mem_ball.mp hxb
    have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
    rw [dist_comm a x] at htri
    linarith [hη_sep a ha b hb hab]
  have hsum : brouwerDegree v U 0 = ∑ a ∈ S, brouwerDegree v (Metric.ball a η) 0 := by
    refine brouwerDegree_eq_sum_of_pairwiseDisjoint S (fun a ↦ Metric.ball a η)
      hU_open hU_bdd hv_cont (fun _ _ ↦ Metric.isOpen_ball)
      (fun a ha ↦ Metric.ball_subset_closedBall.trans (hη_sub a ha)) hdisj ?_
    rintro ⟨x, ⟨hx_cl, hx_notU⟩, hvx⟩
    have hx_U : x ∈ U := by
      by_contra hx_not
      exact hv_fr ⟨x, ⟨hx_cl, by rwa [hU_open.interior_eq]⟩, hvx⟩
    have hx_S : x ∈ S := hzeros x hx_U hvx
    exact hx_notU (Set.mem_biUnion hx_S (Metric.mem_ball_self hη_pos))
  rw [hsum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  symm
  refine localGaussIndex_eq_brouwerDegree_ball hη_pos
    (hv_cont.mono ((hη_sub a ha).trans subset_closure)) ?_
  intro x ⟨hx_cl, hx_ne⟩ hvx
  have hx_S : x ∈ S := hzeros x (hη_sub a ha hx_cl) hvx
  have hxa : x ≠ a := Set.mem_singleton_iff.not.mp hx_ne
  have hdist_le : dist x a ≤ η := Metric.mem_closedBall.mp hx_cl
  linarith [hη_sep x hx_S a ha hxa]

/-- **Outward boundary homotopy formula for the local Gauss index sum**: if `v` and `n` are
continuous on `closure U` for a bounded open set `U`, `S ⊆ U` is a finite set containing all zeros
of `v` in `U`, and `(1 - t) • v x + t • n x ≠ 0` on `Icc 0 1 ×ˢ frontier U`, then
`∑ a ∈ S, localGaussIndex v a = brouwerDegree n U 0`. -/
theorem sum_localGaussIndex_eq_brouwerDegree_of_forall_line_ne_zero
    {v n : E → E} {U : Set E} {S : Finset E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hv_cont : ContinuousOn v (closure U)) (hn_cont : ContinuousOn n (closure U))
    (hSU : ∀ a ∈ S, a ∈ U) (hzeros : ∀ x ∈ U, v x = 0 → x ∈ S)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, (1 - t) • v x + t • n x ≠ 0) :
    ∑ a ∈ S, localGaussIndex v a = brouwerDegree n U 0 := by
  have hv_fr : (0 : E) ∉ v '' frontier U := by
    rintro ⟨x, hx_fr, hvx⟩
    exact hne 0 (left_mem_Icc.mpr zero_le_one) x hx_fr (by simp [hvx])
  rw [← brouwerDegree_eq_sum_localGaussIndex hU_open hU_bdd hv_cont hv_fr hSU hzeros]
  exact (brouwerDegree_eq_of_straightLine_notMem_frontier hU_open hU_bdd hv_cont hn_cont hne).symm

end HopfPuncturedDomainAndIndexSum

section InnerProductBoundaryHomotopy

/-- **Positive inner-product boundary homotopy formula**: on a real inner product space with
`[BrouwerDegreeTheory E]`, if `⟨v x, n x⟩ > 0` for all `x ∈ frontier U`, then
`∑ a ∈ S, localGaussIndex v a = brouwerDegree n U 0`. -/
theorem sum_localGaussIndex_eq_brouwerDegree_of_inner_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BrouwerDegreeTheory E]
    {v n : E → E} {U : Set E} {S : Finset E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hv_cont : ContinuousOn v (closure U)) (hn_cont : ContinuousOn n (closure U))
    (hSU : ∀ a ∈ S, a ∈ U) (hzeros : ∀ x ∈ U, v x = 0 → x ∈ S)
    (hinner : ∀ x ∈ frontier U, 0 < @inner ℝ E _ (v x) (n x)) :
    ∑ a ∈ S, localGaussIndex v a = brouwerDegree n U 0 := by
  refine sum_localGaussIndex_eq_brouwerDegree_of_forall_line_ne_zero hU_open hU_bdd
    hv_cont hn_cont hSU hzeros fun t ⟨ht0, ht1⟩ x hx_fr hEq ↦ ?_
  have hpos := hinner x hx_fr
  have hnx_ne : n x ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hpos; exact lt_irrefl _ hpos
  have hcomb : @inner ℝ E _ ((1 - t) • v x + t • n x) (n x) =
      (1 - t) * @inner ℝ E _ (v x) (n x) + t * ‖n x‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hEq, inner_zero_left] at hcomb
  have hnorm_pos : 0 < ‖n x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnx_ne)
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · linarith
  · nlinarith

end InnerProductBoundaryHomotopy

section EuclideanLinearizationAndProductFactorization

private lemma closedBall_subset_euclideanProdSet_ball {d₁ d₂ : ℕ}
    (a₁ : EuclideanSpace ℝ (Fin d₁)) (a₂ : EuclideanSpace ℝ (Fin d₂)) {r r₁ r₂ : ℝ}
    (hr₁ : r < r₁) (hr₂ : r < r₂) :
    Metric.closedBall (euclideanProdVec a₁ a₂) r ⊆
      euclideanProdSet (Metric.ball a₁ r₁) (Metric.ball a₂ r₂) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  set p := euclideanProdEquiv d₁ d₂ x
  have hx_eq : x = euclideanProdVec p.1 p.2 := (euclideanProdVec_fst_snd x).symm
  have hsq : ‖x - euclideanProdVec a₁ a₂‖ ^ 2 = ‖p.1 - a₁‖ ^ 2 + ‖p.2 - a₂‖ ^ 2 := by
    rw [hx_eq, ← euclideanProdVec_sub, norm_euclideanProdVec_sq]
  have h1 : ‖p.1 - a₁‖ ≤ ‖x - euclideanProdVec a₁ a₂‖ := by
    nlinarith [norm_nonneg (p.1 - a₁), norm_nonneg (p.2 - a₂),
      norm_nonneg (x - euclideanProdVec a₁ a₂)]
  have h2 : ‖p.2 - a₂‖ ≤ ‖x - euclideanProdVec a₁ a₂‖ := by
    nlinarith [norm_nonneg (p.1 - a₁), norm_nonneg (p.2 - a₂),
      norm_nonneg (x - euclideanProdVec a₁ a₂)]
  exact ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact h1.trans_lt (hx.trans_lt hr₁)),
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact h2.trans_lt (hx.trans_lt hr₂))⟩

private lemma continuousOn_euclideanSkewProdMap {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {S₁ : Set (EuclideanSpace ℝ (Fin d₁))} {S₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hu : ContinuousOn u S₁) (hf₂ : ContinuousOn (Function.uncurry f₂) (S₁ ×ˢ S₂)) :
    ContinuousOn (euclideanSkewProdMap u f₂) (euclideanProdSet S₁ S₂) := by
  have heq : euclideanSkewProdMap u f₂ =
      (euclideanProdEquiv d₁ d₂).symm ∘
        fun x ↦ (u (euclideanProdEquiv d₁ d₂ x).1,
          Function.uncurry f₂ (euclideanProdEquiv d₁ d₂ x)) := by
    ext x; rfl
  rw [heq]
  have h1 : ContinuousOn (fun x ↦ u (euclideanProdEquiv d₁ d₂ x).1) (euclideanProdSet S₁ S₂) :=
    hu.comp (continuous_fst.comp (euclideanProdEquiv d₁ d₂).continuous).continuousOn
      fun _ hx ↦ hx.1
  have h2 : ContinuousOn (fun x ↦ Function.uncurry f₂ (euclideanProdEquiv d₁ d₂ x))
      (euclideanProdSet S₁ S₂) :=
    hf₂.comp (euclideanProdEquiv d₁ d₂).continuous.continuousOn fun _ hx ↦ hx
  exact (euclideanProdEquiv d₁ d₂).symm.continuous.comp_continuousOn (h1.prodMk h2)

/-- **Fréchet linearization of the local Gauss index**: if `v` on `EuclideanSpace ℝ (Fin d)` is
continuous on a neighborhood `D` of `a`, `v a = 0`, and `HasFDerivAt v L a` with
`LinearMap.det L ≠ 0`, then `localGaussIndex v a = SignType.sign (LinearMap.det L)`. -/
theorem localGaussIndex_eq_sign_det_of_hasFDerivAt {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    (hD : D ∈ nhds a) (hv_cont : ContinuousOn v D) (hva : v a = 0)
    (hd : HasFDerivAt v L a)
    (hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0) :
    localGaussIndex v a =
      (SignType.sign (LinearMap.det
        (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_sign_det hD hv_cont hva hd hdet
  obtain ⟨hsub, hiso, hdeg⟩ := hr₀ (r₀ / 2) ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  rw [localGaussIndex_eq_brouwerDegree_ball (half_pos hr₀_pos) (hv_cont.mono hsub) hiso, hdeg]

/-- **Skew-product factorization of the local Gauss index**: if `u` is continuous on
`Metric.closedBall a₁ r₁` (`r₁ > 0`) and nonvanishing on `Metric.closedBall a₁ r₁ \ {a₁}`, and
`f₂` is continuous on `Metric.closedBall a₁ r₁ ×ˢ Metric.closedBall a₂ r₂` (`r₂ > 0`) with
`f₂ a₁ x₂ ≠ 0` on `Metric.closedBall a₂ r₂ \ {a₂}`, then
`localGaussIndex (euclideanSkewProdMap u f₂) (euclideanProdVec a₁ a₂)` equals
`localGaussIndex u a₁ * localGaussIndex (f₂ a₁) a₂`. -/
theorem localGaussIndex_euclideanSkewProdMap {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {a₁ : EuclideanSpace ℝ (Fin d₁)} {a₂ : EuclideanSpace ℝ (Fin d₂)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu_cont : ContinuousOn u (Metric.closedBall a₁ r₁))
    (hu_iso : ∀ x₁ ∈ Metric.closedBall a₁ r₁ \ {a₁}, u x₁ ≠ 0)
    (hf₂_cont : ContinuousOn (Function.uncurry f₂)
      (Metric.closedBall a₁ r₁ ×ˢ Metric.closedBall a₂ r₂))
    (hf₂_iso : ∀ x₂ ∈ Metric.closedBall a₂ r₂ \ {a₂}, f₂ a₁ x₂ ≠ 0) :
    localGaussIndex (euclideanSkewProdMap u f₂) (euclideanProdVec a₁ a₂) =
      localGaussIndex u a₁ * localGaussIndex (f₂ a₁) a₂ := by
  let r : ℝ := min r₁ r₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hr_lt₁ : r < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hr_lt₂ : r < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
  let U₁ := Metric.ball a₁ r₁
  let U₂ := Metric.ball a₂ r₂
  let U := euclideanProdSet U₁ U₂
  have hcl_sub_prod : Metric.closedBall (euclideanProdVec a₁ a₂) r ⊆ U :=
    closedBall_subset_euclideanProdSet_ball a₁ a₂ hr_lt₁ hr_lt₂
  have hclU_sub : closure U ⊆
      euclideanProdSet (Metric.closedBall a₁ r₁) (Metric.closedBall a₂ r₂) := by
    rw [closure_euclideanProdSet]
    exact fun x hx ↦ ⟨Metric.closure_ball_subset_closedBall hx.1,
      Metric.closure_ball_subset_closedBall hx.2⟩
  have hF_cont_prod : ContinuousOn (euclideanSkewProdMap u f₂)
      (euclideanProdSet (Metric.closedBall a₁ r₁) (Metric.closedBall a₂ r₂)) :=
    continuousOn_euclideanSkewProdMap hu_cont hf₂_cont
  have hF_unique : ∀ x ∈ euclideanProdSet (Metric.closedBall a₁ r₁) (Metric.closedBall a₂ r₂),
      euclideanSkewProdMap u f₂ x = 0 → x = euclideanProdVec a₁ a₂ := by
    intro x hx hFx
    have hp := congrArg (euclideanProdEquiv d₁ d₂) hFx
    rw [euclideanProdEquiv_euclideanSkewProdMap, map_zero] at hp
    have hu0 : u (euclideanProdEquiv d₁ d₂ x).1 = 0 := congrArg Prod.fst hp
    have hf0 : f₂ (euclideanProdEquiv d₁ d₂ x).1 (euclideanProdEquiv d₁ d₂ x).2 = 0 :=
      congrArg Prod.snd hp
    have hx₁ : (euclideanProdEquiv d₁ d₂ x).1 = a₁ := by
      by_contra hne
      exact hu_iso _ ⟨hx.1, hne⟩ hu0
    rw [hx₁] at hf0
    have hx₂ : (euclideanProdEquiv d₁ d₂ x).2 = a₂ := by
      by_contra hne
      exact hf₂_iso _ ⟨hx.2, hne⟩ hf0
    rw [← euclideanProdVec_fst_snd x, hx₁, hx₂]
  have hball_sub_cl : Metric.closedBall (euclideanProdVec a₁ a₂) r ⊆
      euclideanProdSet (Metric.closedBall a₁ r₁) (Metric.closedBall a₂ r₂) :=
    hcl_sub_prod.trans fun _ hx ↦
      ⟨Metric.ball_subset_closedBall hx.1, Metric.ball_subset_closedBall hx.2⟩
  have hidx_F : localGaussIndex (euclideanSkewProdMap u f₂) (euclideanProdVec a₁ a₂) =
      brouwerDegree (euclideanSkewProdMap u f₂)
        (Metric.ball (euclideanProdVec a₁ a₂) r) 0 :=
    localGaussIndex_eq_brouwerDegree_ball hr_pos (hF_cont_prod.mono hball_sub_cl)
      fun x ⟨hx_cl, hx_ne⟩ hFx ↦ hx_ne (hF_unique x (hball_sub_cl hx_cl) hFx)
  have hexc : brouwerDegree (euclideanSkewProdMap u f₂) U 0 =
      brouwerDegree (euclideanSkewProdMap u f₂) (Metric.ball (euclideanProdVec a₁ a₂) r) 0 := by
    refine brouwerDegree_excision (isOpen_euclideanProdSet Metric.isOpen_ball Metric.isOpen_ball)
      (isBounded_euclideanProdSet Metric.isBounded_ball Metric.isBounded_ball)
      (hF_cont_prod.mono hclU_sub) Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hcl_sub_prod) ?_
    rintro ⟨x, ⟨hx_cl, hx_not⟩, hFx⟩
    exact hx_not (hF_unique x (hclU_sub hx_cl) hFx ▸ Metric.mem_ball_self hr_pos)
  have hf₂_a₁_cont : ContinuousOn (f₂ a₁) (Metric.closedBall a₂ r₂) :=
    hf₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x₂ hx₂ ↦ ⟨Metric.mem_closedBall_self hr₁.le, hx₂⟩
  have hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier U₂ := by
    rintro ⟨x₂, hx₂_fr, h0⟩
    have hx₂_sph : x₂ ∈ Metric.sphere a₂ r₂ := Metric.frontier_ball_subset_sphere hx₂_fr
    refine hf₂_iso x₂ ⟨Metric.sphere_subset_closedBall hx₂_sph, fun hEq ↦ ?_⟩ h0
    rw [Set.mem_singleton_iff.mp hEq, Metric.mem_sphere, dist_self] at hx₂_sph
    exact hr₂.ne hx₂_sph
  have hskew : brouwerDegree (euclideanSkewProdMap u f₂) U 0 =
      brouwerDegree u U₁ 0 * brouwerDegree (f₂ a₁) U₂ 0 :=
    brouwerDegree_euclideanSkewProdMap Metric.isOpen_ball Metric.isBounded_ball
      Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr₁)
      ((convex_ball a₁ r₁).closure.starConvex (subset_closure (Metric.mem_ball_self hr₁)))
      (hu_cont.mono Metric.closure_ball_subset_closedBall)
      (fun x₁ ⟨hx₁_cl, hx₁_ne⟩ ↦ hu_iso x₁ ⟨Metric.closure_ball_subset_closedBall hx₁_cl, hx₁_ne⟩)
      (hf₂_cont.mono (Set.prod_mono Metric.closure_ball_subset_closedBall
        Metric.closure_ball_subset_closedBall))
      hf₂_fr
  rw [hidx_F, ← hexc, hskew,
    ← localGaussIndex_eq_brouwerDegree_ball hr₁ hu_cont hu_iso,
    ← localGaussIndex_eq_brouwerDegree_ball hr₂ hf₂_a₁_cont hf₂_iso]

/-- **Cartesian-product factorization of the local Gauss index**:
`localGaussIndex (euclideanProdMap u v₂) (euclideanProdVec a₁ a₂) =
localGaussIndex u a₁ * localGaussIndex v₂ a₂`. -/
theorem localGaussIndex_euclideanProdMap {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {v₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {a₁ : EuclideanSpace ℝ (Fin d₁)} {a₂ : EuclideanSpace ℝ (Fin d₂)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu_cont : ContinuousOn u (Metric.closedBall a₁ r₁))
    (hu_iso : ∀ x₁ ∈ Metric.closedBall a₁ r₁ \ {a₁}, u x₁ ≠ 0)
    (hv₂_cont : ContinuousOn v₂ (Metric.closedBall a₂ r₂))
    (hv₂_iso : ∀ x₂ ∈ Metric.closedBall a₂ r₂ \ {a₂}, v₂ x₂ ≠ 0) :
    localGaussIndex (euclideanProdMap u v₂) (euclideanProdVec a₁ a₂) =
      localGaussIndex u a₁ * localGaussIndex v₂ a₂ := by
  have heq : euclideanProdMap u v₂ = euclideanSkewProdMap u (fun _ ↦ v₂) := rfl
  rw [heq]
  exact localGaussIndex_euclideanSkewProdMap hr₁ hr₂ hu_cont hu_iso
    (hv₂_cont.comp continuousOn_snd mapsTo_snd_prod) hv₂_iso

/-- **Parameterized linear-fiber extension of the local Gauss index**: if `u` is isolated at `a₁`
on `Metric.closedBall a₁ r₁` and `A : ℝ^{d₁} → L(ℝ^{d₂}, ℝ^{d₂})` is continuous on
`Metric.closedBall a₁ r₁` with `LinearMap.det (A a₁) ≠ 0`, then the skew-product field
`x₁ ⊕ x₂ ↦ u x₁ ⊕ A x₁ (x₂ - a₂)` has local Gauss index
`SignType.sign (LinearMap.det (A a₁)) * localGaussIndex u a₁` at `a₁ ⊕ a₂`. -/
theorem localGaussIndex_euclideanSkewProdMap_linear {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {A : EuclideanSpace ℝ (Fin d₁) →
      (EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₂))}
    {a₁ : EuclideanSpace ℝ (Fin d₁)} (a₂ : EuclideanSpace ℝ (Fin d₂)) {r₁ : ℝ}
    (hr₁ : 0 < r₁)
    (hu_cont : ContinuousOn u (Metric.closedBall a₁ r₁))
    (hu_iso : ∀ x₁ ∈ Metric.closedBall a₁ r₁ \ {a₁}, u x₁ ≠ 0)
    (hA_cont : ContinuousOn A (Metric.closedBall a₁ r₁))
    (hdet : LinearMap.det
      (A a₁ : EuclideanSpace ℝ (Fin d₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₂)) ≠ 0) :
    localGaussIndex (euclideanSkewProdMap u fun x₁ x₂ ↦ A x₁ (x₂ - a₂))
        (euclideanProdVec a₁ a₂) =
      (SignType.sign (LinearMap.det
        (A a₁ : EuclideanSpace ℝ (Fin d₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₂))) : ℤ) *
        localGaussIndex u a₁ := by
  let f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂) :=
    fun x₁ x₂ ↦ A x₁ (x₂ - a₂)
  have hf₂_cont : ContinuousOn (Function.uncurry f₂)
      (Metric.closedBall a₁ r₁ ×ˢ Metric.closedBall a₂ 1) :=
    (hA_cont.comp continuousOn_fst mapsTo_fst_prod).clm_apply
      (continuous_snd.sub continuous_const).continuousOn
  have hA_inj : Function.Injective (A a₁) := by
    have hu : IsUnit (A a₁ : EuclideanSpace ℝ (Fin d₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₂)) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)
  have hf₂_iso : ∀ x₂ ∈ Metric.closedBall a₂ 1 \ {a₂}, f₂ a₁ x₂ ≠ 0 := fun x₂ hx h0 ↦ by
    have hsub : x₂ - a₂ = 0 := hA_inj (by simpa [f₂] using h0)
    exact hx.2 (sub_eq_zero.mp hsub)
  have hderiv : HasFDerivAt (f₂ a₁) (A a₁) a₂ := by
    have h1 : HasFDerivAt (fun x₂ : EuclideanSpace ℝ (Fin d₂) ↦ x₂ - a₂)
        (ContinuousLinearMap.id ℝ _) a₂ := (hasFDerivAt_id a₂).sub_const a₂
    have h2 := (A a₁).hasFDerivAt.comp a₂ h1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h2
  have hfiber : localGaussIndex (f₂ a₁) a₂ =
      (SignType.sign (LinearMap.det
        (A a₁ : EuclideanSpace ℝ (Fin d₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₂))) : ℤ) :=
    localGaussIndex_eq_sign_det_of_hasFDerivAt Filter.univ_mem
      ((A a₁).continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (by simp [f₂]) hderiv hdet
  rw [localGaussIndex_euclideanSkewProdMap hr₁ zero_lt_one hu_cont hu_iso hf₂_cont hf₂_iso,
    hfiber, mul_comm]

/-- Radial outward extension of `localGaussIndex`: suspending `u` by `x₂ ↦ x₂ - a₂` preserves
`localGaussIndex u a₁`. -/
theorem localGaussIndex_euclideanProdMap_sub_self {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {a₁ : EuclideanSpace ℝ (Fin d₁)} (a₂ : EuclideanSpace ℝ (Fin d₂)) {r₁ : ℝ}
    (hr₁ : 0 < r₁)
    (hu_cont : ContinuousOn u (Metric.closedBall a₁ r₁))
    (hu_iso : ∀ x₁ ∈ Metric.closedBall a₁ r₁ \ {a₁}, u x₁ ≠ 0) :
    localGaussIndex (euclideanProdMap u fun x₂ ↦ x₂ - a₂) (euclideanProdVec a₁ a₂) =
      localGaussIndex u a₁ := by
  have hsub_cont : ContinuousOn (fun x₂ : EuclideanSpace ℝ (Fin d₂) ↦ x₂ - a₂)
      (Metric.closedBall a₂ 1) := by fun_prop
  rw [localGaussIndex_euclideanProdMap hr₁ zero_lt_one hu_cont hu_iso hsub_cont
      (fun _ hx ↦ sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hx.2)),
    localGaussIndex_sub_self a₂, mul_one]

/-- Identity suspension of `localGaussIndex`: suspending `u` by `id` at `0` preserves
`localGaussIndex u a₁`. -/
theorem localGaussIndex_euclideanProdMap_id {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {a₁ : EuclideanSpace ℝ (Fin d₁)} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hu_cont : ContinuousOn u (Metric.closedBall a₁ r₁))
    (hu_iso : ∀ x₁ ∈ Metric.closedBall a₁ r₁ \ {a₁}, u x₁ ≠ 0) :
    localGaussIndex
        (euclideanProdMap u (id : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)))
        (euclideanProdVec a₁ (0 : EuclideanSpace ℝ (Fin d₂))) =
      localGaussIndex u a₁ := by
  have hid : (id : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)) = fun x ↦ x - 0 :=
    funext fun x ↦ (sub_zero x).symm
  rw [hid, localGaussIndex_euclideanProdMap_sub_self (0 : EuclideanSpace ℝ (Fin d₂)) hr₁
    hu_cont hu_iso]

end EuclideanLinearizationAndProductFactorization

end PaperLib.Dynamics
