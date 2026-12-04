module

public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import PaperLib.Geometry.Convex.MixedVolume.OrthogonalDisk

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Zonal Representation Identities for Mixed Volumes

This module establishes the Brauner–Hofstätter–Ortega-Moreno zonal mixed-volume representation
identity (`ConvexBody.funMixedVolume_zonalTransform_orthDisk`), relating mixed volumes with
reference balls to mixed volumes with orthogonal reference disks via the zonal transform
$T_{n - i - 1}$, together with its `homogC2Submodule` bundling, `mixedC2BilinForm` test-function
specialization, and concrete `[Nontrivial]` witnesses in $\mathbb{R}^3$.

## Main declarations

- `ConvexBody.zonalSphereFun`: zonal function $v \mapsto \bar{f}(\langle u, v \rangle)$ on
  $S^{n-1}$ with `_def`, `_apply`, `_neg`, and continuity API.
- `ConvexBody.zonalHomogC2Submodule`, `ConvexBody.zonalHomogC2SubmoduleRaw`,
  `ConvexBody.zonalTestHomogC2Submodule`: positively $1$-homogeneous $C^2(\{0\}^c)$ extensions
  of $T_m f$ ($m \ge 1$), arbitrary $C^2$ profiles, and the canonical test profile
  $\bar{p}_m = T_m 1$ bundled into `ConvexBody.homogC2Submodule n`.
- `ConvexBody.appendBallTuple`, `ConvexBody.appendDiskTuple`: $(n - 1)$-tuples appending copies of
  `unitBall n` or `orthDisk u`.
- `ConvexBody.funMixedVolume_zonalTransform_orthDisk`: the general zonal mixed-volume
  representation theorem
  $$V(f, \mathbf{C}, B[n - i - 1]) = V(g, \mathbf{C}, D_u[n - i - 1])$$
  for $n \ge 3$, $1 \le i \le n - 1$, convex-body tuples $\mathbf{C} \in (\mathcal{K}^n)^i$,
  and continuous profiles $\bar{f}, \bar{g} \in C([-1, 1])$ with $\bar{g} = T_{n-i-1}\bar{f}$.
- `ConvexBody.mixedC2BilinForm_zonalTest`: polarized bilinear test-function identity
  $$Q_u(p_u, g) = V(g, \mathbf{C}, B[m + 1])$$
  for $g \in \mathrm{homogC2Submodule}\, n$ and $p_u = \mathrm{zonalTestHomogC2Submodule}\, m$.
- `ConvexBody.funMixedVolume_zonalTestProfile_fin_three_witness`,
  `ConvexBody.mixedC2BilinForm_zonalTest_fin_three_witness`: concrete evaluation witnesses in
  $\mathbb{R}^3$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Zonal spherical functions and `homogC2Submodule` bundles -/

section ZonalSphereAndBundles

/-- Zonal function on the Euclidean unit sphere `S^{n-1}` about pole `u` with profile `f_bar`:
`v ↦ f_bar ⟪u.1, v.1⟫`. -/
def zonalSphereFun {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f_bar : ℝ → ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
  fun v ↦ f_bar ⟪u.1, v.1⟫

theorem zonalSphereFun_def {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f_bar : ℝ → ℝ) :
    zonalSphereFun u f_bar = fun v ↦ f_bar ⟪u.1, v.1⟫ := (rfl)

@[simp, grind =]
theorem zonalSphereFun_apply {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f_bar : ℝ → ℝ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    zonalSphereFun u f_bar v = f_bar ⟪u.1, v.1⟫ := (rfl)

theorem zonalSphereFun_neg {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f_bar : ℝ → ℝ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    zonalSphereFun (-u) f_bar v = zonalSphereFun u (fun s ↦ f_bar (-s)) v := by
  simp [zonalSphereFun, inner_neg_left]

theorem zonalSphereFun_neg_right {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f_bar : ℝ → ℝ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    zonalSphereFun u f_bar (-v) = zonalSphereFun u (fun s ↦ f_bar (-s)) v := by
  simp [zonalSphereFun, inner_neg_right]

private lemma inner_sphere_mem_Icc {n : ℕ}
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪u.1, v.1⟫ ∈ Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v] using abs_real_inner_le_norm u.1 v.1

/-- Continuity of `zonalSphereFun u f_bar` on `S^{n-1}` whenever `f_bar` is continuous on
`[-1, 1]`. -/
theorem continuous_zonalSphereFun {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {f_bar : ℝ → ℝ}
    (hf : ContinuousOn f_bar (Icc (-1) 1)) : Continuous (zonalSphereFun u f_bar) :=
  hf.comp_continuous ((innerSL ℝ u.1).continuous.comp continuous_subtype_val)
    fun v ↦ inner_sphere_mem_Icc u v

private lemma contDiffOn_zonalHomogExt_raw {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {u : EuclideanSpace ℝ (Fin n)} :
    ContDiffOn ℝ 2 (Convex.zonalHomogExt f u) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have hcoord : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪u, y⟫ / ‖y‖) x :=
    (innerSL ℝ u).contDiff.contDiffAt.div hnorm (norm_ne_zero_iff.mpr hx)
  refine (hnorm.mul (hf.contDiffAt.comp x hcoord)).contDiffWithinAt.congr ?_ ?_
  · intro y _; exact Convex.zonalHomogExt_def f u y
  · exact Convex.zonalHomogExt_def f u x

/-- Bundle the positively `1`-homogeneous zonal extension `Convex.zonalHomogExt f u.1` of a
`C²(ℝ)` profile `f` as an element of `ConvexBody.homogC2Submodule n`. -/
def zonalHomogC2SubmoduleRaw {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : homogC2Submodule n :=
  ⟨Convex.zonalHomogExt f u.1,
    (mem_homogC2Submodule_iff).2 ⟨contDiffOn_zonalHomogExt_raw hf,
      fun x _ hc ↦ Convex.zonalHomogExt_smul f u.1 x hc⟩⟩

theorem zonalHomogC2SubmoduleRaw_def {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (zonalHomogC2SubmoduleRaw hf u : EuclideanSpace ℝ (Fin n) → ℝ) =
      Convex.zonalHomogExt f u.1 := (rfl)

@[simp, grind =]
theorem zonalHomogC2SubmoduleRaw_apply {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) :
    (zonalHomogC2SubmoduleRaw hf u : EuclideanSpace ℝ (Fin n) → ℝ) x =
      Convex.zonalHomogExt f u.1 x := (rfl)

/-- Bundle the positively `1`-homogeneous zonal extension of `Convex.zonalTransform m f` (`m : ℕ`,
`f : ContDiff ℝ 2 f`) as an element of `ConvexBody.homogC2Submodule n`, handling both `m = 0` and
`1 ≤ m`. -/
def zonalHomogC2Submodule {n : ℕ} (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : homogC2Submodule n :=
  ⟨Convex.zonalHomogExt (Convex.zonalTransform (m : ℝ) f) u.1,
    (mem_homogC2Submodule_iff).2 ⟨by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simpa [Convex.zonalTransform_zero] using contDiffOn_zonalHomogExt_raw hf
      · exact Convex.contDiffOn_zonalHomogExt_zonalTransform hm_pos hf (norm_eq_of_mem_sphere u),
      fun x _ hc ↦ Convex.zonalHomogExt_smul (Convex.zonalTransform (m : ℝ) f) u.1 x hc⟩⟩

theorem zonalHomogC2Submodule_def {n : ℕ} (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (zonalHomogC2Submodule m hf u : EuclideanSpace ℝ (Fin n) → ℝ) =
      Convex.zonalHomogExt (Convex.zonalTransform (m : ℝ) f) u.1 := (rfl)

@[simp, grind =]
theorem zonalHomogC2Submodule_apply {n : ℕ} (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) :
    (zonalHomogC2Submodule m hf u : EuclideanSpace ℝ (Fin n) → ℝ) x =
      Convex.zonalHomogExt (Convex.zonalTransform (m : ℝ) f) u.1 x := (rfl)

theorem zonalHomogC2Submodule_apply_sphere {n : ℕ} (m : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (zonalHomogC2Submodule m hf u : EuclideanSpace ℝ (Fin n) → ℝ) v.1 =
      zonalSphereFun u (Convex.zonalTransform (m : ℝ) f) v :=
  Convex.zonalHomogExt_apply_of_norm_eq_one _ u.1 (norm_eq_of_mem_sphere v)

/-- Bundle the canonical zonal test function $p_u(x) = \|x\| (T_m 1)(\langle u, x \rangle / \|x\|)$
into `ConvexBody.homogC2Submodule n`. -/
def zonalTestHomogC2Submodule {n : ℕ} (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : homogC2Submodule n :=
  zonalHomogC2Submodule m (contDiff_const (c := (1 : ℝ))) u

theorem zonalTestHomogC2Submodule_def {n : ℕ} (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (zonalTestHomogC2Submodule m u : EuclideanSpace ℝ (Fin n) → ℝ) =
      Convex.zonalHomogExt (Convex.zonalTestProfile m) u.1 := by
  ext x; simp [zonalTestHomogC2Submodule, funext (Convex.zonalTestProfile_def m)]

@[simp, grind =]
theorem zonalTestHomogC2Submodule_apply {n : ℕ} (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) :
    (zonalTestHomogC2Submodule m u : EuclideanSpace ℝ (Fin n) → ℝ) x =
      Convex.zonalHomogExt (Convex.zonalTestProfile m) u.1 x := by
  simp [zonalTestHomogC2Submodule, funext (Convex.zonalTestProfile_def m)]

theorem zonalTestHomogC2Submodule_apply_sphere {n : ℕ} (m : ℕ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (zonalTestHomogC2Submodule m u : EuclideanSpace ℝ (Fin n) → ℝ) v.1 =
      zonalSphereFun u (Convex.zonalTestProfile m) v := by
  rw [zonalTestHomogC2Submodule_apply, Convex.zonalHomogExt_apply_of_norm_eq_one _ u.1
    (norm_eq_of_mem_sphere v), zonalSphereFun_apply]

/-- Append copies of `unitBall n` after `C : Fin i → ConvexBody (En n)` to form
an `(n - 1)`-tuple. -/
def appendBallTuple {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun r ↦ if hr : r.1 < i then C ⟨r.1, hr⟩ else unitBall n

theorem appendBallTuple_def {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    appendBallTuple C = fun r ↦ if hr : r.1 < i then C ⟨r.1, hr⟩ else unitBall n := (rfl)

@[simp, grind =]
theorem appendBallTuple_apply_lt {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {r : Fin (n - 1)} (hr : r.1 < i) : appendBallTuple C r = C ⟨r.1, hr⟩ := by
  simp [appendBallTuple, hr]

@[simp, grind =]
theorem appendBallTuple_apply_ge {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {r : Fin (n - 1)} (hr : i ≤ r.1) : appendBallTuple C r = unitBall n := by
  simp [appendBallTuple, Nat.not_lt.mpr hr]

/-- Append copies of `orthDisk u` after `C : Fin i → ConvexBody (En n)` to form
an `(n - 1)`-tuple. -/
def appendDiskTuple {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun r ↦ if hr : r.1 < i then C ⟨r.1, hr⟩ else orthDisk u

theorem appendDiskTuple_def {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    appendDiskTuple C u = fun r ↦ if hr : r.1 < i then C ⟨r.1, hr⟩ else orthDisk u := (rfl)

@[simp, grind =]
theorem appendDiskTuple_apply_lt {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) {r : Fin (n - 1)} (hr : r.1 < i) :
    appendDiskTuple C u r = C ⟨r.1, hr⟩ := by simp [appendDiskTuple, hr]

@[simp, grind =]
theorem appendDiskTuple_apply_ge {n i : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) {r : Fin (n - 1)} (hr : i ≤ r.1) :
    appendDiskTuple C u r = orthDisk u := by simp [appendDiskTuple, Nat.not_lt.mpr hr]

/-- Append copies of `B` after `C : Fin i → ConvexBody (En n)` inside `Fin m`. -/
def appendBodyTuple {n i m : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin m → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun r ↦ if hr : r.1 < i then C ⟨r.1, hr⟩ else B

theorem appendBodyTuple_def {n i m : ℕ} (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    appendBodyTuple (m := m) C B = fun r ↦ if hr : r.1 < i then C ⟨r.1, hr⟩ else B := (rfl)

@[simp, grind =]
theorem appendBodyTuple_apply_lt {n i m : ℕ}
    (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (B : ConvexBody (EuclideanSpace ℝ (Fin n))) {r : Fin m} (hr : r.1 < i) :
    appendBodyTuple C B r = C ⟨r.1, hr⟩ := by simp [appendBodyTuple, hr]

@[simp, grind =]
theorem appendBodyTuple_apply_ge {n i m : ℕ}
    (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (B : ConvexBody (EuclideanSpace ℝ (Fin n))) {r : Fin m} (hr : i ≤ r.1) :
    appendBodyTuple C B r = B := by simp [appendBodyTuple, Nat.not_lt.mpr hr]

end ZonalSphereAndBundles

/-! ### Section 2: Measure zero of poles on `S^{n-1}` (`n ≥ 2`) and smooth diagonal identity -/

section SmoothDiagonal

private lemma measure_toSphere_singleton_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere {u} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [(volume : Measure E).toSphere_apply' (measurableSet_singleton u)]
  have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ({u} : Set (Metric.sphere (0 : E) 1))) ⊆
      (Submodule.span ℝ ({u.1} : Set E) : Set E) := by
    rintro _ ⟨t, _, _, ⟨w, hw, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hw]
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton u.1))
  have hspan_ne : (Submodule.span ℝ ({u.1} : Set E) : Submodule ℝ E) ≠ ⊤ := by
    intro htop
    have hle := finrank_span_le_card (R := ℝ) (M := E) ({u.1} : Set E)
    have htop_fr : Module.finrank ℝ (Submodule.span ℝ ({u.1} : Set E)) = n := by
      have := congrArg (fun S : Submodule ℝ E ↦ Module.finrank ℝ S) htop
      rwa [finrank_top, show Module.finrank ℝ E = n from finrank_euclideanSpace_fin] at this
    rw [htop_fr, Set.toFinset_singleton, Finset.card_singleton] at hle
    omega
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hspan_ne), mul_zero]

private lemma tendsto_nat_add_one_inv :
    Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma ae_abs_inner_lt_one_toSphere {n : ℕ} (hn : 2 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∀ᵐ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere, |⟪u.1, v.1⟫| < 1 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ({u, -u} : Set S) = 0 := by
    rw [Set.insert_eq, measure_union_null (measure_toSphere_singleton_eq_zero hn u)
      (measure_toSphere_singleton_eq_zero hn (-u))]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with v hv
  refine lt_of_le_of_ne (abs_le.mpr (inner_sphere_mem_Icc u v)) fun heq ↦ hv ?_
  have huv_sub : ‖u.1 - ⟪u.1, v.1⟫ • v.1‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere u, norm_smul, norm_eq_of_mem_sphere v, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    have hsq : ⟪u.1, v.1⟫ ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    linarith [show ⟪u.1, v.1⟫ * ⟪u.1, v.1⟫ = 1 by linarith [sq ⟪u.1, v.1⟫]]
  have huv_eq : u.1 = ⟪u.1, v.1⟫ • v.1 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp huv_sub))
  rcases eq_or_eq_neg_of_abs_eq heq with hs | hs
  · left; exact Subtype.ext (by rw [huv_eq, hs, one_smul])
  · right; exact Subtype.ext (by
      have h : u.1 = -v.1 := by rw [huv_eq, hs, neg_smul, one_smul]
      simpa using (congrArg Neg.neg h).symm)

private lemma opNorm_tangentialHessian_bound {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ i j : Fin (n - 1),
        ∀ b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v.1)ᗮ,
          |LinearMap.toMatrix b.toBasis b.toBasis
            (tangentialHessian K.innerSupportFun v.1) i j| ≤ M := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hS_ne : (Set.univ : Set S).Nonempty :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1,
      by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩, Set.mem_univ _⟩
  have hcont : Continuous (fun v : S ↦ ‖fderiv ℝ (gradient K.innerSupportFun) v.1‖) := by
    have hdiff := (isC2Plus_iff.mp hK).1
    have hcont_fderiv : ContinuousOn (fderiv ℝ (gradient K.innerSupportFun)) ({0}ᶜ : Set E) :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (fun _ hx ↦ ((hdiff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
          le_rfl).contDiffWithinAt)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
        le_rfl
    exact (hcont_fderiv.comp_continuous continuous_subtype_val fun v h0 ↦ by
      have := norm_eq_of_mem_sphere v; rw [h0, norm_zero] at this; norm_num at this).norm
  obtain ⟨v₀, _, hv₀_max⟩ := isCompact_univ.exists_isMaxOn hS_ne hcont.continuousOn
  refine ⟨‖fderiv ℝ (gradient K.innerSupportFun) v₀.1‖,
    norm_nonneg _, fun v i j b ↦ ?_⟩
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  have h1 : |⟪(b i : E), (tangentialHessian K.innerSupportFun v.1 (b j) : E)⟫| ≤
      ‖fderiv ℝ (gradient K.innerSupportFun) v.1‖ := by
    rw [coe_tangentialHessian_apply, real_inner_comm, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (b i).2]
    calc |⟪fderiv ℝ (gradient K.innerSupportFun) v.1 (b j : E), (b i : E)⟫|
        ≤ ‖fderiv ℝ (gradient K.innerSupportFun) v.1 (b j : E)‖ * ‖(b i : E)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖fderiv ℝ (gradient K.innerSupportFun) v.1 (b j : E)‖ * 1 := by
          rw [show ‖(b i : E)‖ = ‖b i‖ from rfl, b.orthonormal.1 i]
      _ ≤ ‖fderiv ℝ (gradient K.innerSupportFun) v.1‖ * ‖(b j : E)‖ := by
          rw [mul_one]; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (gradient K.innerSupportFun) v.1‖ := by
          rw [show ‖(b j : E)‖ = ‖b j‖ from rfl, b.orthonormal.1 j, mul_one]
  exact h1.trans (hv₀_max (Set.mem_univ v))

private lemma abs_mixedDiscriminant_le_of_entry_bound {m : ℕ}
    {A : Fin m → Matrix (Fin m) (Fin m) ℝ} {B : ℝ}
    (hA : ∀ r i j, |A r i j| ≤ B) :
    |Matrix.mixedDiscriminant A| ≤ (m.factorial : ℝ) * B ^ m := by
  rw [Matrix.mixedDiscriminant_eq_sum_perm, abs_mul, abs_of_nonneg (by positivity)]
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc (1 / (m.factorial : ℝ)) *
        |∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (τ i) (σ i) i|
      ≤ (1 / (m.factorial : ℝ)) *
        ∑ _τ : Equiv.Perm (Fin m), ∑ _σ : Equiv.Perm (Fin m), B ^ m :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun τ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ by
            have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [abs_mul, hsign, one_mul, Finset.abs_prod]
            calc ∏ i : Fin m, |A (τ i) (σ i) i|
                ≤ ∏ _i : Fin m, B :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hA _ _ _
              _ = B ^ m := by simp [Finset.prod_const, Fintype.card_fin]))) (by positivity)
    _ = (m.factorial : ℝ) * B ^ m := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_fac]

private lemma abs_zonalGMat0_entry_le {m k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ i j : Fin m,
      |Matrix.zonalGMat0 m k (f s - s * deriv f s)
        ((1 - s ^ 2) * deriv (deriv f) s) i j| ≤ M := by
  have hdf_c1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2
  obtain ⟨sa, _, hsa⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty)
    (hf.continuous.sub (continuous_id.mul hdf_c1.continuous)).abs.continuousOn
  obtain ⟨sb, _, hsb⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty)
    ((continuous_const.sub (continuous_pow 2)).mul
      (contDiff_one_iff_deriv.mp hdf_c1).2).abs.continuousOn
  set Ma := |f sa - sa * deriv f sa|; set Mb := |(1 - sb ^ 2) * deriv (deriv f) sb|
  refine ⟨((k : ℝ) + 1) * Ma + Mb, by positivity, fun s hs i j ↦ ?_⟩
  simp only [Matrix.zonalGMat0_apply]
  split_ifs with hij hj0
  · calc |((k : ℝ) + 1) * (f s - s * deriv f s) + (1 - s ^ 2) * deriv (deriv f) s|
        ≤ |((k : ℝ) + 1) * (f s - s * deriv f s)| + |(1 - s ^ 2) * deriv (deriv f) s| :=
          abs_add_le _ _
      _ = ((k : ℝ) + 1) * |f s - s * deriv f s| + |(1 - s ^ 2) * deriv (deriv f) s| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ((k : ℝ) + 1) * Ma + Mb := add_le_add
          (mul_le_mul_of_nonneg_left (hsa hs) (by positivity)) (hsb hs)
  · exact (hsa hs).trans ((le_mul_of_one_le_left (abs_nonneg _) (by linarith)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [abs_zero]; positivity

private lemma mixedDiscriminant_homogC2_sub_eq_add_smul {n : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {g : homogC2Submodule n} {L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL₁ : L₁.IsC2Plus) (hL₂ : L₂.IsC2Plus)
    (hg : g.1 = L₁.innerSupportFun - L₂.innerSupportFun)
    (tail :
      Fin (Module.finrank ℝ (ℝ ∙ v.1)ᗮ) → (ℝ ∙ v.1)ᗮ →ₗ[ℝ] (ℝ ∙ v.1)ᗮ)
    (idx0 : Fin (Module.finrank ℝ (ℝ ∙ v.1)ᗮ)) :
    LinearMap.mixedDiscriminant
        (Function.update tail idx0 (tangentialHessian L₁.innerSupportFun v.1)) -
      LinearMap.mixedDiscriminant
        (Function.update tail idx0 (tangentialHessian L₂.innerSupportFun v.1)) =
      LinearMap.mixedDiscriminant (Function.update tail idx0 (tangentialHessian g.1 v.1)) := by
  have hv_ne : v.1 ≠ 0 := fun h0 ↦ by
    have := norm_eq_of_mem_sphere v; rw [h0, norm_zero] at this; norm_num at this
  have hneg := tangentialHessian_const_mul_of_contDiffOn (isC2Plus_iff.mp hL₂).1 (-1) hv_ne
  have hadd := tangentialHessian_add_of_contDiffOn (isC2Plus_iff.mp hL₁).1
    ((isC2Plus_iff.mp hL₂).1.const_smul (-1 : ℝ)) hv_ne
  have hg_eq : (fun x ↦ L₁.innerSupportFun x + (-1 : ℝ) * L₂.innerSupportFun x) = g.1 := by
    ext x; simp [hg]; ring
  have hadd' : tangentialHessian g.1 v.1 =
      tangentialHessian L₁.innerSupportFun v.1 +
        (-1 : ℝ) • tangentialHessian L₂.innerSupportFun v.1 := by
    have h1 : tangentialHessian g.1 v.1 = tangentialHessian L₁.innerSupportFun v.1 +
        tangentialHessian (fun x ↦ (-1 : ℝ) * L₂.innerSupportFun x) v.1 := by
      simpa only [smul_eq_mul, hg_eq] using hadd
    rwa [hneg] at h1
  rw [hadd', LinearMap.mixedDiscriminant_update_add, LinearMap.mixedDiscriminant_update_smul]
  ring

private def hessianTailFun {n : ℕ} (hn : 2 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (g : homogC2Submodule n)
    (T : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin (n - 1) → (ℝ ∙ v.1)ᗮ →ₗ[ℝ] (ℝ ∙ v.1)ᗮ :=
  fun k ↦ if hk0 : k.1 = 0 then tangentialHessian g.1 v.1 else
    tangentialHessian (T ⟨k.1 - 1, by have hk := k.2; omega⟩).innerSupportFun v.1

private def hessianTailTuple {n : ℕ} (hn : 2 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (g : homogC2Submodule n)
    (T : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin (Module.finrank ℝ (ℝ ∙ v.1)ᗮ) → (ℝ ∙ v.1)ᗮ →ₗ[ℝ] (ℝ ∙ v.1)ᗮ :=
  fun r ↦ hessianTailFun hn v g T (finCongr (finrank_orth_span_sphere (by omega) v) r)

private lemma consTail_tangentialHessian_eq_update {n : ℕ} (hn : 2 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (g : homogC2Submodule n) (T : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    let hd := finrank_orth_span_sphere (by omega : 1 ≤ n) v
    let idx0 : Fin (Module.finrank ℝ (ℝ ∙ v.1)ᗮ) := ⟨0, by rw [hd]; omega⟩
    (fun r ↦ tangentialHessian (consTail L T (finCongr hd r)).innerSupportFun v.1) =
      Function.update (hessianTailTuple hn v g T) idx0
        (tangentialHessian L.innerSupportFun v.1) := by
  intro hd idx0; funext r; by_cases hr : r = idx0
  · subst hr; simp [idx0, consTail_def]
  · rw [Function.update_of_ne hr]
    simp [hessianTailTuple, hessianTailFun, consTail_def,
      show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]

private lemma hessianTailTuple_eq_update {n : ℕ} (hn : 2 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (g : homogC2Submodule n)
    (T : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    let hd := finrank_orth_span_sphere (by omega : 1 ≤ n) v
    let idx0 : Fin (Module.finrank ℝ (ℝ ∙ v.1)ᗮ) := ⟨0, by rw [hd]; omega⟩
    hessianTailTuple hn v g T =
      Function.update (hessianTailTuple hn v g T) idx0 (tangentialHessian g.1 v.1) := by
  intro hd idx0; funext r; by_cases hr : r = idx0
  · subst hr; simp [hessianTailTuple, hessianTailFun, idx0]
  · rw [Function.update_of_ne hr]

private lemma funMixedVolume_homogC2_consTail_eq_integral {n : ℕ} (hn : 2 ≤ n)
    (g : homogC2Submodule n) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    {T : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))} (hT : ∀ r, (T r).IsC2Plus) :
    mixedC2BilinForm hn T g ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩ =
      (n : ℝ)⁻¹ * ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun v.1 * LinearMap.mixedDiscriminant (hessianTailTuple hn v g T)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hn1 : 1 ≤ n := by omega
  rw [(mixedC2BilinForm_isSymm hn T).eq]
  obtain ⟨L₁, L₂, hL₁, hL₂, hg_eq⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.2
  have hc2_tail (L : ConvexBody E) (hL : L.IsC2Plus) (r : Fin (n - 1)) :
      (consTail L T r).IsC2Plus := by
    rcases r with ⟨_ | t, ht⟩
    · simpa [consTail_def] using hL
    · simpa [consTail_def] using hT ⟨t, by omega⟩
  rw [mixedC2BilinForm_apply_right_sub hn T _ g L₁ L₂ hg_eq, funMixedVolume_def,
    funMixedVolume_def, integral_mixedAreaMeasure_eq_integral_of_isC2Plus hn1 (hc2_tail L₁ hL₁),
    integral_mixedAreaMeasure_eq_integral_of_isC2Plus hn1 (hc2_tail L₂ hL₂)]
  have hK_cont : Continuous (fun v : S ↦ K.innerSupportFun v.1) := by
    simpa [innerSupportFunOnSphere_def] using (innerSupportFunOnSphere K).continuous
  have hInt (L : ConvexBody E) (hL : L.IsC2Plus) :
      Integrable (fun v : S ↦ K.innerSupportFun v.1 * LinearMap.mixedDiscriminant (fun r ↦
        tangentialHessian (consTail L T
          (finCongr (finrank_orth_span_sphere hn1 v) r)).innerSupportFun v.1))
        (volume : Measure E).toSphere := by
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact (hK_cont.mul (continuous_mixedDiscriminant_tangentialHessian hn1
      (F := fun j ↦ (consTail L T j).innerSupportFun)
      (fun j ↦ (isC2Plus_iff.mp (hc2_tail L hL j)).1)
      (fun j x c hc ↦
        (consTail L T j).innerSupportFun_smul_of_nonneg x hc))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← mul_sub, ← integral_sub (hInt L₁ hL₁) (hInt L₂ hL₂)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only; rw [← mul_sub]; congr 1
  rw [consTail_tangentialHessian_eq_update hn v g T L₁,
    consTail_tangentialHessian_eq_update hn v g T L₂]
  conv_rhs => rw [hessianTailTuple_eq_update hn v g T]
  exact mixedDiscriminant_homogC2_sub_eq_add_smul v hL₁ hL₂ hg_eq _ _

private lemma matrix_mixedDiscriminant_reindex {d m : ℕ} (hdm : d = m)
    (A : Fin d → Matrix (Fin d) (Fin d) ℝ) (B : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (hAB : ∀ r : Fin d, A r = (B (finCongr hdm r)).submatrix (finCongr hdm) (finCongr hdm)) :
    Matrix.mixedDiscriminant A = Matrix.mixedDiscriminant B := by
  subst hdm; exact congrArg Matrix.mixedDiscriminant (funext fun r ↦ by simpa using hAB r)

private lemma mixedDiscriminant_reindex_basis {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {d m : ℕ} (hdm : d = m)
    (hd : Module.finrank ℝ W = d) (b : OrthonormalBasis (Fin m) ℝ W)
    (T : Fin d → W →ₗ[ℝ] W) (M : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (hTM : ∀ r : Fin m, LinearMap.toMatrix b.toBasis b.toBasis (T (finCongr hdm.symm r)) = M r) :
    LinearMap.mixedDiscriminant (fun r : Fin (Module.finrank ℝ W) ↦ T (finCongr hd r)) =
      Matrix.mixedDiscriminant M := by
  let b_dim : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W :=
    b.toBasis.reindex (finCongr (hd.trans hdm).symm)
  rw [LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant b_dim]
  refine matrix_mixedDiscriminant_reindex (hd.trans hdm) _ M fun r ↦ ?_
  ext i j; rw [Matrix.submatrix_apply]
  have h1 : LinearMap.toMatrix b_dim b_dim (T (finCongr hd r)) i j =
      b_dim.repr (T (finCongr hd r) (b_dim j)) i :=
    LinearMap.toMatrix_apply b_dim b_dim (T (finCongr hd r)) i j
  have hr_eq : finCongr hd r = finCongr hdm.symm (finCongr (hd.trans hdm) r) := Fin.ext (by simp)
  rw [h1, ← hTM (finCongr (hd.trans hdm) r), LinearMap.toMatrix_apply, ← hr_eq]
  simp [b_dim, Module.Basis.coe_reindex, Module.Basis.repr_reindex]

private lemma mixedDiscriminant_ite_const_smul {m : ℕ} (S : Finset (Fin m)) (c : ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (M : Fin m → Matrix (Fin m) (Fin m) ℝ) :
    Matrix.mixedDiscriminant (fun j ↦ if j ∈ S then c • B else M j) =
      c ^ S.card * Matrix.mixedDiscriminant (fun j ↦ if j ∈ S then B else M j) := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty => simp
  | insert a s ha ih =>
    have hupd (X : Matrix (Fin m) (Fin m) ℝ) :
        (fun j ↦ if j ∈ insert a s then X else M j) =
          Function.update (fun j ↦ if j ∈ s then X else M j) a X := by
      funext j; by_cases hj : j = a <;> simp [hj]
    have hswap (X : Matrix (Fin m) (Fin m) ℝ) :
        Function.update (fun j ↦ if j ∈ s then X else M j) a B =
          fun j ↦ if j ∈ s then X else Function.update M a B j := by
      funext j; by_cases hj : j = a
      · subst hj; simp [ha]
      · simp [Function.update_of_ne hj]
    rw [Finset.card_insert_of_notMem ha, pow_succ', hupd (c • B), hupd B,
      Matrix.mixedDiscriminant_update_smul, mul_assoc, hswap (c • B), hswap B, ih]

private lemma mixedDiscriminant_zonal_ell_integrand {n i : ℕ} (hn : 2 ≤ n)
    (hk_lt : n - i - 1 < n - 1)
    {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hs : |⟪u.1, v.1⟫| < 1)
    {f_bar : ℝ → ℝ} (hf : ContDiff ℝ 2 f_bar)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (hε : 0 < ε)
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v.1)ᗮ)
    (hb0 : (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - ⟪u.1, v.1⟫ ^ 2))⁻¹ • (u.1 - ⟪u.1, v.1⟫ • v.1)) :
    let E := EuclideanSpace ℝ (Fin n)
    let m := n - 1
    let k := n - i - 1
    let hm1 : 1 ≤ m := by omega
    let g := zonalHomogC2Submodule k hf u
    let T_ell : Fin (n - 2) → ConvexBody E :=
      fun r ↦ if r.1 < k then orthEllipsoid ε u.1 else K
    let s := ⟪u.1, v.1⟫
    let r := Real.sqrt (1 - s ^ 2)
    let ρ := Real.sqrt (r ^ 2 + ε ^ 2)
    let A := LinearMap.toMatrix b.toBasis b.toBasis (tangentialHessian K.innerSupportFun v.1)
    LinearMap.mixedDiscriminant (hessianTailTuple hn v g T_ell) =
      (1 + ε ^ 2) ^ k *
        ((r / ρ) ^ k * Matrix.mixedDiscriminant
          (Matrix.zonalTuple m k (Matrix.zonalFMat m (f_bar s - s * deriv f_bar s)
            ((1 - s ^ 2) * deriv (deriv f_bar) s)) 1 A) +
          (k : ℝ) * (r ^ k * ε ^ 2 / ρ ^ (k + 2)) * Matrix.mixedDiscriminant
            (Matrix.zonalTupleWithSingle m k (Matrix.zonalGMat0 m k
              (f_bar s - s * deriv f_bar s) ((1 - s ^ 2) * deriv (deriv f_bar) s))
              (Matrix.single ⟨0, hm1⟩ ⟨0, hm1⟩ 1) (Matrix.zonalPMat m) A)) := by
  intro E m k hm1 g T_ell s r ρ A
  have hd : Module.finrank ℝ (ℝ ∙ v.1)ᗮ = m := finrank_orth_span_sphere (by omega) v
  let Gmat := Matrix.zonalGMat m k (f_bar s - s * deriv f_bar s)
    ((1 - s ^ 2) * deriv (deriv f_bar) s) r
  let Dell := (1 + ε ^ 2) • Matrix.zonalEllipsoidDMat m r ε
  change LinearMap.mixedDiscriminant
      (fun r ↦ hessianTailFun hn v g T_ell (finCongr hd r)) = _
  rw [mixedDiscriminant_reindex_basis (rfl : m = m) hd b (hessianTailFun hn v g T_ell)
      (Matrix.zonalTuple m k Gmat Dell A) fun j ↦ ?_]
  · let Sfin : Finset (Fin m) :=
      (Finset.univ : Finset (Fin m)).filter (fun j ↦ j.1 ≠ 0 ∧ j.1 ≤ k)
    have hmul : Matrix.zonalTuple m k Gmat Dell A =
        fun j ↦ if j ∈ Sfin then (1 + ε ^ 2) • Matrix.zonalEllipsoidDMat m r ε
          else if j.1 = 0 then Gmat else A := by
      funext j; by_cases h0 : j.1 = 0 <;> by_cases hk : j.1 ≤ k <;>
        simp [Sfin, Matrix.zonalTuple_apply, h0, hk, Dell]
    have hcard : Sfin.card = k := by
      have hbij : Sfin.card = (Finset.Icc 1 k).card :=
        Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2.1,
            (Finset.mem_filter.mp hj).2.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun t ht ↦ ⟨⟨t, by have := (Finset.mem_Icc.mp ht).2; dsimp [m, k] at *; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.ne_of_gt (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩, rfl⟩)
      rw [hbij, Nat.card_Icc]; omega
    rw [hmul, mixedDiscriminant_ite_const_smul Sfin (1 + ε ^ 2) (Matrix.zonalEllipsoidDMat m r ε),
      hcard]
    have hback : (fun j : Fin m ↦ if j ∈ Sfin then Matrix.zonalEllipsoidDMat m r ε
          else if j.1 = 0 then Gmat else A) =
        Matrix.zonalTuple m k Gmat (Matrix.zonalEllipsoidDMat m r ε) A := by
      funext j; by_cases h0 : j.1 = 0 <;> by_cases hk : j.1 ≤ k <;>
        simp [Sfin, Matrix.zonalTuple_apply, h0, hk]
    rw [hback, Matrix.mixedDiscriminant_zonalTuple_ellipsoid hm1 (by omega : k ≤ m - 1) hε A]
  · simp only [finCongr_refl, Equiv.refl_apply, hessianTailFun]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte, Matrix.zonalTuple_apply]
      exact toMatrix_tangentialHessian_zonalTransform hn k hf (norm_eq_of_mem_sphere u)
        (norm_eq_of_mem_sphere v) hs b hb0
    · simp only [hj0, ↓reduceDIte, Matrix.zonalTuple_apply, T_ell]
      by_cases hjk : j.1 ≤ k
      · simp only [hjk, ↓reduceIte, show j.1 - 1 < k by omega]
        exact toMatrix_tangentialHessian_orthEllipsoid hn hε.ne' (norm_eq_of_mem_sphere u)
          (norm_eq_of_mem_sphere v) hs b hb0
      · simp [hjk, show ¬ (j.1 - 1 < k) by omega, A]

private lemma mixedDiscriminant_zonal_ball_integrand {n i : ℕ} (hn : 2 ≤ n)
    {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hs : |⟪u.1, v.1⟫| < 1)
    {f_bar : ℝ → ℝ} (hf : ContDiff ℝ 2 f_bar)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v.1)ᗮ)
    (hb0 : (b ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - ⟪u.1, v.1⟫ ^ 2))⁻¹ • (u.1 - ⟪u.1, v.1⟫ • v.1)) :
    let E := EuclideanSpace ℝ (Fin n)
    let m := n - 1
    let k := n - i - 1
    let f := zonalHomogC2SubmoduleRaw hf u
    let T_ball : Fin (n - 2) → ConvexBody E :=
      fun r ↦ if r.1 < k then unitBall n else K
    let s := ⟪u.1, v.1⟫
    let A := LinearMap.toMatrix b.toBasis b.toBasis (tangentialHessian K.innerSupportFun v.1)
    LinearMap.mixedDiscriminant (hessianTailTuple hn v f T_ball) =
      Matrix.mixedDiscriminant (Matrix.zonalTuple m k (Matrix.zonalFMat m
        (f_bar s - s * deriv f_bar s) ((1 - s ^ 2) * deriv (deriv f_bar) s)) 1 A) := by
  intro E m k f T_ball s A
  have hd : Module.finrank ℝ (ℝ ∙ v.1)ᗮ = m := finrank_orth_span_sphere (by omega) v
  change LinearMap.mixedDiscriminant
      (fun r ↦ hessianTailFun hn v f T_ball (finCongr hd r)) = _
  refine mixedDiscriminant_reindex_basis (rfl : m = m) hd b (hessianTailFun hn v f T_ball) _
    fun j ↦ ?_
  simp only [finCongr_refl, Equiv.refl_apply, hessianTailFun]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceDIte, Matrix.zonalTuple_apply]
    exact toMatrix_tangentialHessian_zonalHomogExt hn (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere v) hs hf.contDiffAt b hb0
  · simp only [hj0, ↓reduceDIte, Matrix.zonalTuple_apply, T_ball]
    by_cases hjk : j.1 ≤ k
    · simp only [hjk, ↓reduceIte, show j.1 - 1 < k by omega]
      rw [tangentialHessian_unitBall]
      exact LinearMap.toMatrix_id b.toBasis
    · simp [hjk, show ¬ (j.1 - 1 < k) by omega, A]

private lemma zonal_diag_smooth {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f_bar : ℝ → ℝ} (hf : ContDiff ℝ 2 f_bar)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) :
    funMixedVolume (zonalSphereFun u (Convex.zonalTransform ((n - i - 1 : ℕ) : ℝ) f_bar))
        (appendDiskTuple (fun _ : Fin i ↦ K) u.1) =
      funMixedVolume (zonalSphereFun u f_bar) (appendBallTuple (fun _ : Fin i ↦ K)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere
  let k : ℕ := n - i - 1
  let m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  by_cases hk0 : k = 0
  · have htuple :
        appendDiskTuple (fun _ : Fin i ↦ K) u.1 = appendBallTuple (fun _ : Fin i ↦ K) := by
      funext r; have hr : r.1 < i := by dsimp only [k] at hk0; omega
      simp [appendDiskTuple, appendBallTuple, hr]
    rw [show n - i - 1 = 0 from hk0, Nat.cast_zero, Convex.zonalTransform_zero, htuple]
  have hk_lt : k < m := by dsimp only [k, m]; omega
  let g := zonalHomogC2Submodule k hf u
  let f := zonalHomogC2SubmoduleRaw hf u
  have hg_cont : Continuous (zonalSphereFun u (Convex.zonalTransform (k : ℝ) f_bar)) :=
    continuous_zonalSphereFun u
      (Convex.continuousOn_zonalTransform (Nat.cast_nonneg k) hf.continuous.continuousOn)
  let C_ell (ε : ℝ) : Fin (n - 1) → ConvexBody E :=
    appendBodyTuple (fun _ : Fin i ↦ K) (orthEllipsoid ε u.1)
  let T_ell (ε : ℝ) : Fin (n - 2) → ConvexBody E :=
    fun r ↦ if r.1 < k then orthEllipsoid ε u.1 else K
  let T_ball : Fin (n - 2) → ConvexBody E := fun r ↦ if r.1 < k then unitBall n else K
  have hT_ell_c2 (ε : ℝ) (hε : 0 < ε) (r : Fin (n - 2)) : (T_ell ε r).IsC2Plus := by
    dsimp only [T_ell]; split_ifs
    exacts [isC2Plus_orthEllipsoid hε (norm_eq_of_mem_sphere u), hK]
  have hT_ball_c2 (r : Fin (n - 2)) : (T_ball r).IsC2Plus := by
    dsimp only [T_ball]; split_ifs; exacts [isC2Plus_unitBall n, hK]
  have hC_ell_lim : Tendsto (fun j : ℕ ↦ C_ell (((j : ℝ) + 1)⁻¹)) atTop
      (𝓝 (appendDiskTuple (fun _ : Fin i ↦ K) u.1)) := by
    rw [tendsto_pi_nhds]; intro r
    dsimp only [C_ell, appendBodyTuple, appendDiskTuple]
    split_ifs with hr
    · exact tendsto_const_nhds
    · exact (tendsto_orthEllipsoid_nhdsGT (norm_eq_of_mem_sphere u)).comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nat_add_one_inv, Eventually.of_forall fun _ ↦
          Set.mem_Ioi.mpr (by positivity)⟩)
  have hLHS_lim : Tendsto
      (fun j : ℕ ↦ funMixedVolume (zonalSphereFun u (Convex.zonalTransform (k : ℝ) f_bar))
        (C_ell (((j : ℝ) + 1)⁻¹))) atTop
      (𝓝 (funMixedVolume (zonalSphereFun u (Convex.zonalTransform (k : ℝ) f_bar))
        (appendDiskTuple (fun _ : Fin i ↦ K) u.1))) :=
    (continuous_funMixedVolume_of_continuous hg_cont).continuousAt.tendsto.comp hC_ell_lim
  let permSwap : Equiv.Perm (Fin (n - 1)) :=
    { toFun := fun r ↦
        if h0 : r.1 = 0 then ⟨0, by omega⟩
        else if hi : r.1 < i then ⟨r.1 + k, by dsimp only [k]; omega⟩
        else ⟨r.1 - i + 1, by have hr := r.2; omega⟩
      invFun := fun r ↦
        if h0 : r.1 = 0 then ⟨0, by omega⟩
        else if hk : r.1 ≤ k then ⟨r.1 + i - 1, by dsimp only [k] at hk; omega⟩
        else ⟨r.1 - k, by have hr := r.2; omega⟩
      left_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
        dsimp only [k] at *
        by_cases h0 : r = 0
        · simp [h0]
        · by_cases hi : r < i
          · simp only [h0, hi, ↓reduceDIte, show r + (n - i - 1) ≠ 0 by omega,
              show ¬ (r + (n - i - 1) ≤ n - i - 1) by omega]; omega
          · simp only [h0, hi, ↓reduceDIte, show r - i + 1 ≠ 0 by omega,
              show r - i + 1 ≤ n - i - 1 by omega]; omega)
      right_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
        dsimp only [k] at *
        by_cases h0 : r = 0
        · simp [h0]
        · by_cases hk : r ≤ n - i - 1
          · simp only [h0, hk, ↓reduceDIte, show r + i - 1 ≠ 0 by omega,
              show ¬ (r + i - 1 < i) by omega]; omega
          · simp only [h0, hk, ↓reduceDIte, show r - (n - i - 1) ≠ 0 by omega,
              show r - (n - i - 1) < i by omega]; omega) }
  have hcons_perm (B : ConvexBody E) :
      consTail K (fun r : Fin (n - 2) ↦ if r.1 < k then B else K) ∘ permSwap =
        appendBodyTuple (fun _ : Fin i ↦ K) B := by
    funext ⟨r, hr⟩
    dsimp only [Function.comp_apply, permSwap, Equiv.coe_fn_mk, appendBodyTuple, k]
    by_cases h0 : r = 0
    · simp [h0, consTail_def, show 0 < i by omega]
    · by_cases hi : r < i
      · simp only [h0, hi, ↓reduceDIte, consTail_def]
        rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · simp only [h0, hi, ↓reduceDIte, consTail_def]
        rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r - i < n - i - 1) h
  have hLHS_bilin (ε : ℝ) :
      funMixedVolume (zonalSphereFun u (Convex.zonalTransform (k : ℝ) f_bar)) (C_ell ε) =
        mixedC2BilinForm hn2 (T_ell ε) g
          ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩ := by
    rw [mixedC2BilinForm_apply_right_innerSupportFun hn2 _ g hK]
    have hfun : (fun v : S ↦ (g : E → ℝ) v.1) =
        zonalSphereFun u (Convex.zonalTransform (k : ℝ) f_bar) := by
      ext v; exact zonalHomogC2Submodule_apply_sphere k hf u v
    rw [hfun, ← funMixedVolume_comp_perm _ (consTail K (T_ell ε)) permSwap,
      hcons_perm (orthEllipsoid ε u.1)]
  have hRHS_bilin :
      funMixedVolume (zonalSphereFun u f_bar) (appendBallTuple (fun _ : Fin i ↦ K)) =
        mixedC2BilinForm hn2 T_ball f
          ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩ := by
    rw [mixedC2BilinForm_apply_right_innerSupportFun hn2 _ f hK]
    have hfun : (fun v : S ↦ (f : E → ℝ) v.1) = zonalSphereFun u f_bar := by
      ext v; exact Convex.zonalHomogExt_apply_of_norm_eq_one _ u.1 (norm_eq_of_mem_sphere v)
    rw [hfun, ← funMixedVolume_comp_perm _ (consTail K T_ball) permSwap,
      hcons_perm (unitBall n)]; rfl
  let F_ell (ε : ℝ) (v : S) : ℝ :=
    K.innerSupportFun v.1 * LinearMap.mixedDiscriminant (hessianTailTuple hn2 v g (T_ell ε))
  let F_ball (v : S) : ℝ :=
    K.innerSupportFun v.1 * LinearMap.mixedDiscriminant (hessianTailTuple hn2 v f T_ball)
  have hK_cont : Continuous (fun v : S ↦ K.innerSupportFun v.1) := by
    simpa [innerSupportFunOnSphere_def] using (innerSupportFunOnSphere K).continuous
  have hF_ell_meas (ε : ℝ) (hε : 0 < ε) : AEStronglyMeasurable (F_ell ε) σ := by
    obtain ⟨L₁, L₂, hL₁, hL₂, hg_eq⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.2
    have hc2_tail (L : ConvexBody E) (hL : L.IsC2Plus) (r : Fin (n - 1)) :
        (consTail L (T_ell ε) r).IsC2Plus := by
      rcases r with ⟨_ | t, ht⟩
      · simpa [consTail_def] using hL
      · simpa [consTail_def] using hT_ell_c2 ε hε ⟨t, by omega⟩
    have hcont (L : ConvexBody E) (hL : L.IsC2Plus) : Continuous (fun v : S ↦
        K.innerSupportFun v.1 * LinearMap.mixedDiscriminant (fun r ↦
          tangentialHessian (consTail L (T_ell ε)
            (finCongr (finrank_orth_span_sphere hn1 v) r)).innerSupportFun v.1)) :=
      hK_cont.mul (continuous_mixedDiscriminant_tangentialHessian hn1
        (F := fun j ↦ (consTail L (T_ell ε) j).innerSupportFun)
        (fun j ↦ (isC2Plus_iff.mp (hc2_tail L hL j)).1)
        (fun j x c hc ↦ (consTail L (T_ell ε) j).innerSupportFun_smul_of_nonneg x hc))
    rw [show F_ell ε = fun v : S ↦
        K.innerSupportFun v.1 * LinearMap.mixedDiscriminant (fun r ↦
          tangentialHessian (consTail L₁ (T_ell ε)
            (finCongr (finrank_orth_span_sphere hn1 v) r)).innerSupportFun v.1) -
        K.innerSupportFun v.1 * LinearMap.mixedDiscriminant (fun r ↦
          tangentialHessian (consTail L₂ (T_ell ε)
            (finCongr (finrank_orth_span_sphere hn1 v) r)).innerSupportFun v.1) from by
      ext v; simp only [F_ell, ← mul_sub]; congr 1
      let idx0 : Fin (Module.finrank ℝ (ℝ ∙ v.1)ᗮ) :=
        ⟨0, by rw [finrank_orth_span_sphere hn1 v]; omega⟩
      have hL₁' := consTail_tangentialHessian_eq_update hn2 v g (T_ell ε) L₁
      have hL₂' := consTail_tangentialHessian_eq_update hn2 v g (T_ell ε) L₂
      have hupd_g := hessianTailTuple_eq_update hn2 v g (T_ell ε)
      dsimp only at hL₁' hL₂' hupd_g
      rw [hL₁', hL₂']; conv_lhs => rw [hupd_g]
      exact (mixedDiscriminant_homogC2_sub_eq_add_smul v hL₁ hL₂ hg_eq
        (hessianTailTuple hn2 v g (T_ell ε)) idx0).symm]
    exact ((hcont L₁ hL₁).sub (hcont L₂ hL₂)).aestronglyMeasurable
  obtain ⟨MK, _, hMK⟩ := opNorm_tangentialHessian_bound hn1 hK
  obtain ⟨MG, _, hMG⟩ := abs_zonalGMat0_entry_le (m := m) (k := k) hf
  obtain ⟨MF, _, hMF⟩ := abs_zonalGMat0_entry_le (m := m) (k := 0) hf
  have hS_ne : (Set.univ : Set S).Nonempty :=
    ⟨⟨EuclideanSpace.single ⟨0, hn1⟩ 1,
      by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩, Set.mem_univ _⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨vK, _, hvK⟩ := isCompact_univ.exists_isMaxOn hS_ne hK_cont.abs.continuousOn
  set CK := |K.innerSupportFun vK.1|; set B : ℝ := max MK (max (max MG MF) 1)
  have hB0 : 0 ≤ B := le_trans zero_le_one ((le_max_right _ 1).trans (le_max_right MK _))
  have h1_le_B : 1 ≤ B := (le_max_right _ 1).trans (le_max_right MK _)
  set Cbound : ℝ :=
    2 ^ k * CK * ((m.factorial : ℝ) * B ^ m + (k : ℝ) * ((m.factorial : ℝ) * B ^ m))
  have hbound : ∀ j : ℕ, ∀ᵐ v : S ∂σ,
      ‖F_ell (((j : ℝ) + 1)⁻¹) v‖ ≤ Cbound := by
    intro j; set ε : ℝ := ((j : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hε1 : ε ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ j by positivity])
    filter_upwards [ae_abs_inner_lt_one_toSphere hn2 u] with v hv
    obtain ⟨b, hb0, _⟩ := exists_meridional_orthonormalBasis hn2 (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere v) hv
    set s := ⟪u.1, v.1⟫; set r := Real.sqrt (1 - s ^ 2); set ρ := Real.sqrt (r ^ 2 + ε ^ 2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
    have hrρ : r ≤ ρ := by
      simpa [Real.sqrt_sq hr0] using Real.sqrt_le_sqrt (by linarith [sq_nonneg ε] : r ^ 2 ≤ _)
    have hε_le_ρ : ε ≤ ρ := by
      simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (by linarith [sq_nonneg r] : ε ^ 2 ≤ _)
    have hterm2_le : r ^ k * ε ^ 2 / ρ ^ (k + 2) ≤ 1 := by
      rw [div_le_one (pow_pos hρ0 _), pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hr0 hrρ k) (pow_le_pow_left₀ hε.le hε_le_ρ 2)
        (sq_nonneg ε) (pow_nonneg hρ0.le k)
    let A := LinearMap.toMatrix b.toBasis b.toBasis (tangentialHessian K.innerSupportFun v.1)
    have hsIcc : s ∈ Icc (-1 : ℝ) 1 := inner_sphere_mem_Icc u v
    have hD1 : |Matrix.mixedDiscriminant (Matrix.zonalTuple m k
        (Matrix.zonalFMat m (f_bar s - s * deriv f_bar s)
          ((1 - s ^ 2) * deriv (deriv f_bar) s)) 1 A)| ≤ (m.factorial : ℝ) * B ^ m := by
      refine abs_mixedDiscriminant_le_of_entry_bound fun t p q ↦ ?_
      simp only [Matrix.zonalTuple_apply]
      split_ifs with h0 hk'
      · have hFG := hMF s hsIcc p q
        simp only [Matrix.zonalFMat_apply, Matrix.zonalGMat0_apply, Nat.cast_zero, zero_add,
          one_mul] at hFG ⊢
        exact hFG.trans ((le_max_right MG MF).trans ((le_max_left _ 1).trans (le_max_right MK _)))
      · by_cases hpq : p = q
        · subst hpq; simpa using h1_le_B
        · simpa [hpq] using hB0
      · exact (hMK v p q b).trans (le_max_left MK _)
    have hD2 : |Matrix.mixedDiscriminant (Matrix.zonalTupleWithSingle m k
        (Matrix.zonalGMat0 m k (f_bar s - s * deriv f_bar s)
          ((1 - s ^ 2) * deriv (deriv f_bar) s))
        (Matrix.single ⟨0, hm1⟩ ⟨0, hm1⟩ 1) (Matrix.zonalPMat m) A)| ≤
        (m.factorial : ℝ) * B ^ m := by
      refine abs_mixedDiscriminant_le_of_entry_bound fun t p q ↦ ?_
      simp only [Matrix.zonalTupleWithSingle_apply]
      split_ifs with h0 h1 hk'
      · exact (hMG s hsIcc p q).trans ((le_max_left MG MF).trans
          ((le_max_left _ 1).trans (le_max_right MK _)))
      · simp only [Matrix.single_apply]; split_ifs <;> simp [h1_le_B, hB0]
      · simp only [Matrix.zonalPMat_apply]; split_ifs <;> simp [h1_le_B, hB0]
      · exact (hMK v p q b).trans (le_max_left MK _)
    rw [Real.norm_eq_abs, show F_ell ε v = _ from congrArg (K.innerSupportFun v.1 * ·)
      (mixedDiscriminant_zonal_ell_integrand hn2 hk_lt hv hf K ε hε b hb0),
      abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ε ^ 2) k)]
    have hbrack : |(r / ρ) ^ k * Matrix.mixedDiscriminant (Matrix.zonalTuple m k
          (Matrix.zonalFMat m (f_bar s - s * deriv f_bar s)
            ((1 - s ^ 2) * deriv (deriv f_bar) s)) 1 A) +
          (k : ℝ) * (r ^ k * ε ^ 2 / ρ ^ (k + 2)) * Matrix.mixedDiscriminant
            (Matrix.zonalTupleWithSingle m k (Matrix.zonalGMat0 m k
              (f_bar s - s * deriv f_bar s) ((1 - s ^ 2) * deriv (deriv f_bar) s))
              (Matrix.single ⟨0, hm1⟩ ⟨0, hm1⟩ 1) (Matrix.zonalPMat m) A)| ≤
        (m.factorial : ℝ) * B ^ m + (k : ℝ) * ((m.factorial : ℝ) * B ^ m) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hr0 hρ0.le) k)]
        simpa [one_mul] using mul_le_mul
          (pow_le_one₀ (div_nonneg hr0 hρ0.le) ((div_le_one hρ0).mpr hrρ))
          hD1 (abs_nonneg _) zero_le_one
      · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
          abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hr0 k) (sq_nonneg ε))
            (pow_nonneg hρ0.le (k + 2))), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa [one_mul] using mul_le_mul hterm2_le hD2 (abs_nonneg _) zero_le_one)
          (Nat.cast_nonneg k)
    refine (mul_le_mul (hvK (Set.mem_univ v))
      (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (by nlinarith [hε, hε1] : (1 + ε ^ 2) ≤ 2) k)
        hbrack (abs_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    dsimp only [CK, Cbound]; ring
  have hlim : ∀ᵐ v : S ∂σ, Tendsto (fun j : ℕ ↦ F_ell (((j : ℝ) + 1)⁻¹) v) atTop
      (𝓝 (F_ball v)) := by
    filter_upwards [ae_abs_inner_lt_one_toSphere hn2 u] with v hv
    set s := ⟪u.1, v.1⟫
    set r := Real.sqrt (1 - s ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr
      (by have h := abs_lt.mp (show |⟪u.1, v.1⟫| < 1 from hv); nlinarith [h.1, h.2])
    obtain ⟨b0, hb0, _⟩ := exists_meridional_orthonormalBasis hn2 (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere v) hv
    simp_rw [show ∀ j : ℕ, F_ell (((j : ℝ) + 1)⁻¹) v = _ from fun j ↦
      congrArg (K.innerSupportFun v.1 * ·) (mixedDiscriminant_zonal_ell_integrand hn2
        hk_lt hv hf K (((j : ℝ) + 1)⁻¹) (by positivity) b0 hb0),
      show F_ball v = _ from congrArg (K.innerSupportFun v.1 * ·)
        (mixedDiscriminant_zonal_ball_integrand hn2 hv hf K b0 hb0)]
    have hρ_lim : Tendsto
        (fun j : ℕ ↦ Real.sqrt (r ^ 2 + (((j : ℝ) + 1)⁻¹) ^ 2)) atTop (𝓝 r) := by
      have h := ((tendsto_const_nhds (x := r ^ 2)).add (tendsto_nat_add_one_inv.pow 2)).sqrt
      rwa [show Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2) = r by
        rw [zero_pow (by decide), add_zero, Real.sqrt_sq hr_pos.le]] at h
    have h1e_lim : Tendsto
        (fun j : ℕ ↦ (1 + (((j : ℝ) + 1)⁻¹) ^ 2) ^ k) atTop (𝓝 (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_nat_add_one_inv.pow 2)).pow k
    have hdiv_lim : Tendsto
        (fun j : ℕ ↦ (r / Real.sqrt (r ^ 2 + (((j : ℝ) + 1)⁻¹) ^ 2)) ^ k)
        atTop (𝓝 (1 : ℝ)) := by
      simpa [div_self hr_pos.ne'] using
        ((tendsto_const_nhds (x := r)).div hρ_lim hr_pos.ne').pow k
    have hrem_lim : Tendsto (fun j : ℕ ↦ (k : ℝ) * (r ^ k * (((j : ℝ) + 1)⁻¹) ^ 2 /
        (Real.sqrt (r ^ 2 + (((j : ℝ) + 1)⁻¹) ^ 2)) ^ (k + 2))) atTop (𝓝 (0 : ℝ)) := by
      simpa [hr_pos.ne'] using (tendsto_const_nhds (x := (k : ℝ))).mul
        (((tendsto_const_nhds (x := r ^ k)).mul (tendsto_nat_add_one_inv.pow 2)).div
          (hρ_lim.pow (k + 2)) (pow_ne_zero _ hr_pos.ne'))
    simpa using (tendsto_const_nhds (x := K.innerSupportFun v.1)).mul (h1e_lim.mul
      ((hdiv_lim.mul tendsto_const_nhds).add (hrem_lim.mul tendsto_const_nhds)))
  have hInt_lim : Tendsto (fun j : ℕ ↦ ∫ v : S, F_ell (((j : ℝ) + 1)⁻¹) v ∂σ) atTop
      (𝓝 (∫ v : S, F_ball v ∂σ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Cbound)
      (fun j ↦ hF_ell_meas (((j : ℝ) + 1)⁻¹) (by positivity))
      (integrable_const Cbound) hbound hlim
  have hLHS_lim' : Tendsto (fun j : ℕ ↦ funMixedVolume (zonalSphereFun u
      (Convex.zonalTransform (k : ℝ) f_bar)) (C_ell (((j : ℝ) + 1)⁻¹))) atTop
      (𝓝 (funMixedVolume (zonalSphereFun u f_bar) (appendBallTuple (fun _ : Fin i ↦ K)))) := by
    rw [show (fun j : ℕ ↦ funMixedVolume (zonalSphereFun u
            (Convex.zonalTransform (k : ℝ) f_bar)) (C_ell (((j : ℝ) + 1)⁻¹))) =
        fun j : ℕ ↦ (n : ℝ)⁻¹ * ∫ v : S, F_ell (((j : ℝ) + 1)⁻¹) v ∂σ from
      funext fun j ↦ by
        rw [hLHS_bilin, funMixedVolume_homogC2_consTail_eq_integral hn2 g hK
          (hT_ell_c2 _ (by positivity))],
      hRHS_bilin, funMixedVolume_homogC2_consTail_eq_integral hn2 f hK hT_ball_c2]
    exact tendsto_const_nhds.mul hInt_lim
  exact tendsto_nhds_unique hLHS_lim hLHS_lim'

end SmoothDiagonal

/-! ### Section 3: Polarization, Hausdorff extension, and Weierstrass profile extension -/

section PolarizationAndExtension

private lemma multilinear_subset_expand {n i : ℕ}
    (F : (Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) → ℝ)
    (hadd : ∀ C r A B, F (Function.update C r (A + B)) =
      F (Function.update C r A) + F (Function.update C r B))
    (hzero : ∀ C r, F (Function.update C r 0) = 0)
    (I : Finset (Fin i)) (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    F (fun _ ↦ ∑ k ∈ I, C k) =
      ∑ f : Fin i → Fin i,
        (∏ r : Fin i, if f r ∈ I then (1 : ℝ) else 0) * F (C ∘ f) := by
  classical
  have hupdate_sum (D : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) (r : Fin i)
      (s : Finset (Fin i)) :
      F (Function.update D r (∑ k ∈ s, C k)) = ∑ k ∈ s, F (Function.update D r (C k)) := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hf0 : (fun _ : Fin 0 ↦ ∑ k ∈ I, C k) = C ∘ (fun r ↦ r.elim0) :=
      funext fun r ↦ r.elim0
    rw [hf0, Finset.sum_eq_single (fun r : Fin 0 ↦ r.elim0)]
    · simp
    · intro f _ hf; exact (hf (funext fun r ↦ r.elim0)).elim
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h : ∀ (T : Finset (Fin i)) (g : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))),
      F (fun r ↦ if r ∈ T then ∑ k ∈ I, C k else g r) =
        ∑ f : Fin i → Fin i,
          (∏ r ∈ T, if f r ∈ I then (1 : ℝ) else 0) *
            (∏ r ∈ Tᶜ, if f r = ⟨0, hi⟩ then (1 : ℝ) else 0) *
              F (fun r ↦ if r ∈ T then C (f r) else g r) := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      intro g; let f0 : Fin i → Fin i := fun _ ↦ ⟨0, hi⟩
      rw [Finset.sum_eq_single f0]
      · simp [f0]
      · intro f _ hne
        have ⟨r, hr⟩ : ∃ r, f r ≠ ⟨0, hi⟩ := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rw [Finset.prod_eq_zero (Finset.mem_compl.mpr (Finset.notMem_empty r)) (by simp [hr])]
        simp
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    | insert a t ha ih =>
      intro g
      have hsplit : (fun r ↦ if r ∈ insert a t then ∑ k ∈ I, C k else g r) =
          Function.update (fun r ↦ if r ∈ t then ∑ k ∈ I, C k else g r) a
            (∑ k ∈ I, C k) :=
        funext fun r ↦ by by_cases hr : r = a <;> simp [hr]
      have hupd (k : Fin i) :
          Function.update (fun r ↦ if r ∈ t then ∑ j ∈ I, C j else g r) a (C k) =
            fun r ↦ if r ∈ t then ∑ j ∈ I, C j else Function.update g a (C k) r :=
        funext fun r ↦ by by_cases hr : r = a <;> simp [hr, ha, Function.update_of_ne]
      rw [hsplit, hupdate_sum]; simp_rw [hupd, ih]
      have hRHS : ∑ f : Fin i → Fin i,
            (∏ r ∈ insert a t, if f r ∈ I then (1 : ℝ) else 0) *
              (∏ r ∈ (insert a t)ᶜ, if f r = ⟨0, hi⟩ then (1 : ℝ) else 0) *
                F (fun r ↦ if r ∈ insert a t then C (f r) else g r) =
          ∑ f : Fin i → Fin i, ∑ k : Fin i,
            if f a = ⟨0, hi⟩ then (if k ∈ I then (1 : ℝ) else 0) *
              ((∏ r ∈ t, if f r ∈ I then (1 : ℝ) else 0) *
                (∏ r ∈ (insert a t)ᶜ, if f r = ⟨0, hi⟩ then (1 : ℝ) else 0) *
                  F (fun r ↦ if r ∈ t then C (f r) else Function.update g a (C k) r))
            else 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_filter (p := fun f : Fin i → Fin i ↦ f a = ⟨0, hi⟩)]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun f _ ↦ (f a, Function.update f a ⟨0, hi⟩))
          (fun f _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩)
          (fun f₁ _ f₂ _ h ↦ funext fun r ↦ by
            by_cases hr : r = a
            · subst hr; exact congrArg Prod.fst h
            · simpa [Function.update_of_ne hr] using congrFun (congrArg Prod.snd h) r)
          (fun p hp ↦ ⟨Function.update p.2 a p.1, Finset.mem_univ _,
            Prod.ext (by simp) (funext fun r ↦ by
              by_cases hr : r = a
              · subst hr; simp [(Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2]
              · simp [Function.update_of_ne hr])⟩)
          (fun f _ ↦ ?_)
        have heq1 : (∏ r ∈ t, if f r ∈ I then (1 : ℝ) else 0) =
            ∏ r ∈ t, if Function.update f a ⟨0, hi⟩ r ∈ I then (1 : ℝ) else 0 :=
          Finset.prod_congr rfl fun r hr ↦
            by rw [Function.update_of_ne (ne_of_mem_of_not_mem hr ha)]
        have heq2 : (∏ r ∈ (insert a t)ᶜ, if f r = ⟨0, hi⟩ then (1 : ℝ) else 0) =
            ∏ r ∈ (insert a t)ᶜ,
              if Function.update f a ⟨0, hi⟩ r = ⟨0, hi⟩ then (1 : ℝ) else 0 :=
          Finset.prod_congr rfl fun r hr ↦
            by rw [Function.update_of_ne (fun h ↦ by subst h; simp at hr)]
        have heqF : F (fun r ↦ if r ∈ insert a t then C (f r) else g r) =
            F (fun r ↦ if r ∈ t then C (Function.update f a ⟨0, hi⟩ r)
              else Function.update g a (C (f a)) r) := by
          congr 1; funext r; by_cases hr : r = a <;> simp [hr, ha, Finset.mem_insert]
        dsimp only; rw [Finset.prod_insert ha, heq1, heq2, heqF]; ring
      have hLHS : ∑ k ∈ I, ∑ f : Fin i → Fin i,
            (∏ r ∈ t, if f r ∈ I then (1 : ℝ) else 0) *
              (∏ r ∈ tᶜ, if f r = ⟨0, hi⟩ then (1 : ℝ) else 0) *
                F (fun r ↦ if r ∈ t then C (f r) else Function.update g a (C k) r) =
          ∑ f : Fin i → Fin i, ∑ k : Fin i, (if k ∈ I then (1 : ℝ) else 0) *
            ((∏ r ∈ t, if f r ∈ I then (1 : ℝ) else 0) *
              (∏ r ∈ tᶜ, if f r = ⟨0, hi⟩ then (1 : ℝ) else 0) *
                F (fun r ↦ if r ∈ t then C (f r) else Function.update g a (C k) r)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [← Finset.univ_inter I, ← Finset.sum_ite_mem]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [Finset.univ_inter]; split_ifs <;> simp
      rw [hRHS, hLHS]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hsplit_t : tᶜ = insert a (insert a t)ᶜ := by
        ext r; simp only [Finset.mem_compl, Finset.mem_insert]
        by_cases hra : r = a <;> simp [hra, ha]
      have ha_not : a ∉ (insert a t)ᶜ := by simp
      by_cases hfa : f a = ⟨0, hi⟩
      · simp only [hsplit_t, Finset.prod_insert ha_not, hfa, ↓reduceIte, one_mul]
      · simp only [hsplit_t, Finset.prod_insert ha_not, hfa, ↓reduceIte, zero_mul, mul_zero]
  simpa only [Finset.mem_univ, ↓reduceIte, Finset.compl_univ, Finset.prod_empty, mul_one,
    Function.comp_def] using h Finset.univ (fun _ ↦ 0)

private lemma multilinear_polarization_eq {n i : ℕ}
    (F₁ F₂ : (Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) → ℝ)
    (hperm₁ : ∀ C (σ : Equiv.Perm (Fin i)), F₁ (C ∘ σ) = F₁ C)
    (hperm₂ : ∀ C (σ : Equiv.Perm (Fin i)), F₂ (C ∘ σ) = F₂ C)
    (hadd₁ : ∀ C r A B, F₁ (Function.update C r (A + B)) =
      F₁ (Function.update C r A) + F₁ (Function.update C r B))
    (hadd₂ : ∀ C r A B, F₂ (Function.update C r (A + B)) =
      F₂ (Function.update C r A) + F₂ (Function.update C r B))
    (hzero₁ : ∀ C r, F₁ (Function.update C r 0) = 0)
    (hzero₂ : ∀ C r, F₂ (Function.update C r 0) = 0)
    (hdiag : ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)), K.IsC2Plus →
      F₁ (fun _ ↦ K) = F₂ (fun _ ↦ K))
    {C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))} (hC : ∀ r, (C r).IsC2Plus) :
    F₁ C = F₂ C := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hsum_c2 (I : Finset (Fin i)) (hI : I.Nonempty) : (∑ k ∈ I, C k).IsC2Plus := by
    induction I using Finset.induction_on with
    | empty => exact absurd hI Finset.not_nonempty_empty
    | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hC a
      · rw [Finset.sum_insert ha]; exact (hC a).add (ih hs)
  have hzero_empty (F : (Fin i → ConvexBody E) → ℝ)
      (hzero : ∀ C r, F (Function.update C r 0) = 0) (hi : 0 < i) : F (fun _ ↦ 0) = 0 := by
    rw [show (fun _ : Fin i ↦ (0 : ConvexBody E)) =
      Function.update (fun _ ↦ 0) ⟨0, hi⟩ 0 from
      funext fun r ↦ by by_cases hr : r = ⟨0, hi⟩ <;> simp [hr], hzero]
  rw [← Convex.polarization_extract_symmetric F₁ hperm₁
      (fun I ↦ F₁ (fun _ ↦ ∑ k ∈ I, C k)) C
      (fun I ↦ multilinear_subset_expand F₁ hadd₁ hzero₁ I C),
    ← Convex.polarization_extract_symmetric F₂ hperm₂
      (fun I ↦ F₂ (fun _ ↦ ∑ k ∈ I, C k)) C
      (fun I ↦ multilinear_subset_expand F₂ hadd₂ hzero₂ I C)]
  congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp only [Finset.sum_empty]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [show (fun _ : Fin 0 ↦ (0 : ConvexBody E)) = fun _ ↦ unitBall n
        from funext fun r ↦ r.elim0]
      exact hdiag (unitBall n) (isC2Plus_unitBall n)
    · rw [hzero_empty F₁ hzero₁ hi, hzero_empty F₂ hzero₂ hi]
  · exact hdiag (∑ k ∈ I, C k) (hsum_c2 I hI)

private lemma zonal_c2_tuple_eq {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f_bar : ℝ → ℝ} (hf : ContDiff ℝ 2 f_bar)
    {C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))} (hC : ∀ r, (C r).IsC2Plus) :
    funMixedVolume (zonalSphereFun u (Convex.zonalTransform ((n - i - 1 : ℕ) : ℝ) f_bar))
        (appendDiskTuple C u.1) =
      funMixedVolume (zonalSphereFun u f_bar) (appendBallTuple C) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf_cont := continuous_zonalSphereFun u hf.continuous.continuousOn
  have hg_cont := continuous_zonalSphereFun u
    (Convex.continuousOn_zonalTransform (Nat.cast_nonneg (n - i - 1)) hf.continuous.continuousOn)
  have hperm_aux (B : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
      (D : Fin i → ConvexBody E) (σ : Equiv.Perm (Fin i)) :
      funMixedVolume f (appendBodyTuple (D ∘ σ) B) = funMixedVolume f (appendBodyTuple D B) := by
    let τ : Equiv.Perm (Fin (n - 1)) :=
      { toFun := fun r ↦ if hr : r.1 < i then ⟨(σ ⟨r.1, hr⟩).1, by omega⟩ else r
        invFun := fun r ↦ if hr : r.1 < i then ⟨(σ.symm ⟨r.1, hr⟩).1, by omega⟩ else r
        left_inv := fun r ↦ by by_cases hr : r.1 < i <;> simp [hr, (σ ⟨r.1, _⟩).2]
        right_inv := fun r ↦ by by_cases hr : r.1 < i <;> simp [hr, (σ.symm ⟨r.1, _⟩).2] }
    rw [← funMixedVolume_comp_perm f (appendBodyTuple D B) τ]
    congr 1; funext r; dsimp only [Function.comp_apply, appendBodyTuple, τ]
    by_cases hr : r.1 < i <;> simp [hr, (σ ⟨r.1, _⟩).2]
  have hupd_aux (B : ConvexBody E) (D : Fin i → ConvexBody E) (r : Fin i) (Z : ConvexBody E) :
      appendBodyTuple (m := n - 1) (Function.update D r Z) B =
        Function.update (appendBodyTuple (m := n - 1) D B) ⟨r.1, by omega⟩ Z := by
    funext t; by_cases ht : t = ⟨r.1, by omega⟩
    · subst ht; simp [appendBodyTuple, r.2]
    · rw [Function.update_of_ne ht]; dsimp only [appendBodyTuple]
      by_cases hlt : t.1 < i
      · have hne : (⟨t.1, hlt⟩ : Fin i) ≠ r :=
          fun h ↦ ht (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hlt, Function.update_of_ne hne]
      · simp [hlt]
  refine multilinear_polarization_eq
    (fun D ↦ funMixedVolume
      (zonalSphereFun u (Convex.zonalTransform ((n - i - 1 : ℕ) : ℝ) f_bar))
      (appendDiskTuple D u.1))
    (fun D ↦ funMixedVolume (zonalSphereFun u f_bar) (appendBallTuple D))
    (fun D σ ↦ by
      simp only [appendDiskTuple_def, ← appendBodyTuple_def]
      exact hperm_aux (orthDisk u.1) _ D σ)
    (fun D σ ↦ by
      simp only [appendBallTuple_def, ← appendBodyTuple_def]
      exact hperm_aux (unitBall n) _ D σ)
    (fun D r X Y ↦ by
      rw [appendDiskTuple_def, appendDiskTuple_def, appendDiskTuple_def,
        ← appendBodyTuple_def, ← appendBodyTuple_def, ← appendBodyTuple_def,
        hupd_aux, hupd_aux, hupd_aux, funMixedVolume_update_add hg_cont])
    (fun D r X Y ↦ by
      rw [appendBallTuple_def, appendBallTuple_def, appendBallTuple_def,
        ← appendBodyTuple_def, ← appendBodyTuple_def, ← appendBodyTuple_def,
        hupd_aux, hupd_aux, hupd_aux, funMixedVolume_update_add hf_cont])
    (fun D r ↦ by
      rw [appendDiskTuple_def, ← appendBodyTuple_def, hupd_aux,
        ← show (0 : ℝ) • (0 : ConvexBody E) = 0 from SetLike.coe_injective (by simp),
        funMixedVolume_update_smul _ _ ⟨r.1, by omega⟩ le_rfl (0 : ConvexBody E), zero_mul])
    (fun D r ↦ by
      rw [appendBallTuple_def, ← appendBodyTuple_def, hupd_aux,
        ← show (0 : ℝ) • (0 : ConvexBody E) = 0 from SetLike.coe_injective (by simp),
        funMixedVolume_update_smul _ _ ⟨r.1, by omega⟩ le_rfl (0 : ConvexBody E), zero_mul])
    (fun K hK ↦ zonal_diag_smooth hn hi1 hin u hf hK) hC

private lemma zonal_smooth_all_bodies {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f_bar : ℝ → ℝ} (hf : ContDiff ℝ 2 f_bar)
    (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume (zonalSphereFun u (Convex.zonalTransform ((n - i - 1 : ℕ) : ℝ) f_bar))
        (appendDiskTuple C u.1) =
      funMixedVolume (zonalSphereFun u f_bar) (appendBallTuple C) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hex (r : Fin i) : ∃ seq : ℕ → ConvexBody E,
      (∀ k, (seq k).IsC2Plus) ∧ Tendsto seq atTop (𝓝 (C r)) := by
    choose seq hc2 hdist using fun k : ℕ ↦
      exists_isC2Plus_dist_lt (C r) (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
    refine ⟨seq, hc2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_nat_add_one_inv ε hε
    exact ⟨N, fun k hk ↦ (hdist k).trans (by
      have hlt := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt)⟩
  choose seq hseq_c2 hseq_lim using hex
  have hC_lim : Tendsto (fun k r ↦ seq r k) atTop (𝓝 C) := tendsto_pi_nhds.mpr hseq_lim
  have hcont_append (B : ConvexBody E) :
      Continuous (fun D : Fin i → ConvexBody E ↦ appendBodyTuple (m := n - 1) D B) :=
    continuous_pi fun r ↦ by
      dsimp only [appendBodyTuple]; split_ifs with hr
      exacts [continuous_apply (⟨r.1, hr⟩ : Fin i), continuous_const]
  exact tendsto_nhds_unique
    (((continuous_funMixedVolume_of_continuous (continuous_zonalSphereFun u
      (Convex.continuousOn_zonalTransform (Nat.cast_nonneg (n - i - 1))
        hf.continuous.continuousOn))).comp (hcont_append (orthDisk u.1))).continuousAt.tendsto.comp
      hC_lim)
    ((((continuous_funMixedVolume_of_continuous (continuous_zonalSphereFun u
      hf.continuous.continuousOn)).comp (hcont_append (unitBall n))).continuousAt.tendsto.comp
      hC_lim).congr fun k ↦ (zonal_c2_tuple_eq hn hi1 hin u hf (fun r ↦ hseq_c2 r k)).symm)

/-- **Zonal Mixed-Volume Representation Theorem** (`\label{thm:mv-zonal-representation}`): for
`n ≥ 3`, `1 ≤ i ≤ n - 1`, any unit vector `u ∈ S^{n-1}`, any `i`-tuple
`C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))`, and any continuous profile `f_bar` on
`[-1, 1]`,
$$V\bigl(v \mapsto \bar{f}(\langle u, v \rangle),\, C,\, B[n - i - 1]\bigr) =
  V\bigl(v \mapsto (T_{n-i-1}\bar{f})(\langle u, v \rangle),\, C,\, D_u[n - i - 1]\bigr).$$ -/
theorem funMixedVolume_zonalTransform_orthDisk {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i)
    (hin : i ≤ n - 1) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f_bar : ℝ → ℝ} (hf : ContinuousOn f_bar (Icc (-1) 1))
    (C : Fin i → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume (zonalSphereFun u f_bar) (appendBallTuple C) =
      funMixedVolume (zonalSphereFun u (Convex.zonalTransform ((n - i - 1 : ℕ) : ℝ) f_bar))
        (appendDiskTuple C u.1) := by
  set k : ℕ := n - i - 1
  choose p hp_near using fun j : ℕ ↦
    exists_polynomial_near_of_continuousOn (-1) 1 f_bar hf (((j : ℝ) + 1)⁻¹) (by positivity)
  let P_fn (j : ℕ) (s : ℝ) : ℝ := (p j).eval s
  have hP_c2 (j : ℕ) : ContDiff ℝ 2 (P_fn j) := by
    simpa [P_fn, Polynomial.aeval_def] using (p j).contDiff_aeval (R := ℝ) (𝕜 := ℝ) 2
  have hP_unif : TendstoUniformly (fun j : ℕ ↦ zonalSphereFun u (P_fn j))
      (zonalSphereFun u f_bar) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_nat_add_one_inv ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj v ↦ ?_⟩
    rw [dist_comm, Real.dist_eq, zonalSphereFun_apply, zonalSphereFun_apply]
    have hlt := hN j hj; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (hp_near j ⟪u.1, v.1⟫ (inner_sphere_mem_Icc u v)).trans hlt
  have hTP_unif : TendstoUniformly
      (fun j : ℕ ↦ zonalSphereFun u (Convex.zonalTransform (k : ℝ) (P_fn j)))
      (zonalSphereFun u (Convex.zonalTransform (k : ℝ) f_bar)) atTop := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · simpa [hk0, Convex.zonalTransform_zero] using hP_unif
    · have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      set Kconst : ℝ := 1 + (k : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (((k : ℝ) - 2) / 2)
      have hK_pos : 0 < Kconst := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk_r.le
        (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
          Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _))
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_nat_add_one_inv
        (ε / Kconst) (div_pos hε hK_pos)
      refine Filter.eventually_atTop.mpr ⟨N, fun j hj v ↦ ?_⟩
      rw [dist_comm, Real.dist_eq, zonalSphereFun_apply, zonalSphereFun_apply]
      have hsub : Convex.zonalTransform (k : ℝ) (P_fn j) ⟪u.1, v.1⟫ -
          Convex.zonalTransform (k : ℝ) f_bar ⟪u.1, v.1⟫ =
          Convex.zonalTransform (k : ℝ) (fun t ↦ P_fn j t - f_bar t) ⟪u.1, v.1⟫ := by
        have h1 := Convex.zonalTransform_add (α := (k : ℝ)) (f := fun t ↦ P_fn j t - f_bar t)
          ((hP_c2 j).continuous.continuousOn.sub hf) hf ⟪u.1, v.1⟫
        rw [show (fun t ↦ P_fn j t - f_bar t + f_bar t) = P_fn j from funext fun t ↦ by ring]
          at h1
        linarith
      have hlt := hN j hj; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [hsub]
      exact (Convex.zonalTransform_const_bound hk_r
        (fun t ht ↦ (hp_near j t ht).le) (inner_sphere_mem_Icc u v)).trans_lt
        (by simpa [mul_div_cancel₀ _ hK_pos.ne'] using mul_lt_mul_of_pos_left hlt hK_pos)
  exact tendsto_nhds_unique
    (tendsto_funMixedVolume_of_tendstoUniformly (appendBallTuple C)
      (fun j ↦ continuous_zonalSphereFun u (hP_c2 j).continuous.continuousOn)
      (continuous_zonalSphereFun u hf) hP_unif)
    ((tendsto_funMixedVolume_of_tendstoUniformly (appendDiskTuple C u.1)
      (fun j ↦ continuous_zonalSphereFun u
        (Convex.continuousOn_zonalTransform (Nat.cast_nonneg k) (hP_c2 j).continuous.continuousOn))
      (continuous_zonalSphereFun u (Convex.continuousOn_zonalTransform (Nat.cast_nonneg k) hf))
      hTP_unif).congr fun j ↦ zonal_smooth_all_bodies hn hi1 hin u (hP_c2 j) C)

/-- **Polarized Zonal Test-Function Identity** (`\label{thm:mv-zonal-representation}`): for
`n ≥ 3`, `1 ≤ i ≤ n - 1` (with `m = n - i - 1`), unit pole `u ∈ S^{n-1}`,
`C : Fin (i - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))`, and any `g ∈ homogC2Submodule n`,
the mixed bilinear form `mixedC2BilinForm` against the canonical zonal test function
`p_u = zonalTestHomogC2Submodule m u` equals the ball mixed volume `V(g, C, B[m + 1])`:
$$Q_u(p_u, g) = V(g, C, B[m + 1]).$$ -/
theorem mixedC2BilinForm_zonalTest {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (C : Fin (i - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (g : homogC2Submodule n) :
    mixedC2BilinForm (by omega : 2 ≤ n)
        (appendBodyTuple (m := n - 2) C (orthDisk u.1))
        (zonalTestHomogC2Submodule (n - i - 1) u) g =
      funMixedVolume (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g.1 v.1)
        (appendBodyTuple (m := n - 1) C (unitBall n)) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hn2 : 2 ≤ n := by omega
  obtain ⟨L₁, L₂, _, _, hg_eq⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.2
  rw [mixedC2BilinForm_apply_right_sub hn2 _ _ g L₁ L₂ hg_eq]
  have hsingle (L : ConvexBody E) :
      funMixedVolume (fun v : S ↦ (zonalTestHomogC2Submodule (n - i - 1) u : E → ℝ) v.1)
          (consTail L (appendBodyTuple (m := n - 2) C (orthDisk u.1))) =
        funMixedVolume (fun v : S ↦ L.innerSupportFun v.1)
          (appendBodyTuple (m := n - 1) C (unitBall n)) := by
    let C' : Fin i → ConvexBody E := fun r ↦
      if hr : r.1 = 0 then L else C ⟨r.1 - 1, by omega⟩
    have hL_ball : funMixedVolume (fun v : S ↦ L.innerSupportFun v.1)
        (appendBodyTuple (m := n - 1) C (unitBall n)) =
        funMixedVolume (zonalSphereFun u (fun _ ↦ 1)) (appendBallTuple C') := by
      have hn1 : 1 ≤ n := by omega
      have h1_ball : zonalSphereFun u (fun _ : ℝ ↦ (1 : ℝ)) =
          fun v : S ↦ (unitBall n).innerSupportFun v.1 := by
        ext v; simp [innerSupportFun_unitBall, norm_eq_of_mem_sphere v]
      rw [funMixedVolume_innerSupportFun hn1, h1_ball, funMixedVolume_innerSupportFun hn1]
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun r ↦ if h0 : r.1 = 0 then ⟨n - 1, by omega⟩
            else if h1 : r.1 = 1 then ⟨0, by omega⟩ else ⟨r.1 - 1, by have hr := r.2; omega⟩
          invFun := fun r ↦ if h0 : r.1 = 0 then ⟨1, by omega⟩
            else if hn' : r.1 = n - 1 then ⟨0, by omega⟩
            else ⟨r.1 + 1, by have hr := r.2; omega⟩
          left_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
            by_cases h0 : r = 0
            · simp [h0, show n - 1 ≠ 0 by omega]
            · by_cases h1 : r = 1
              · simp [h1]
              · simp only [h0, h1, ↓reduceDIte, show r - 1 ≠ 0 by omega,
                  show r - 1 ≠ n - 1 by omega]; omega)
          right_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
            by_cases h0 : r = 0
            · simp [h0]
            · by_cases hn' : r = n - 1
              · simp only [hn', ↓reduceDIte, show n - 1 ≠ 0 by omega]
              · simp only [h0, hn', ↓reduceDIte, show r + 1 ≠ 0 by omega,
                  show r + 1 ≠ 1 by omega]; omega) }
      rw [← mixedVolume_comp_perm (consBody L (appendBodyTuple (m := n - 1) C (unitBall n))) σ]
      congr 1; funext ⟨r_val, hr_lt⟩; dsimp only [Function.comp_apply, σ, Equiv.coe_fn_mk]
      by_cases h0 : r_val = 0
      · simp [h0, consBody_def, appendBodyTuple, show n - 1 ≠ 0 by omega,
          show ¬ (n - 1 - 1 < i - 1) by omega]
      · by_cases h1 : r_val = 1
        · subst h1; simp [consBody_def, appendBallTuple, C', show 0 < i by omega]
        · simp only [h0, h1, ↓reduceDIte, consBody_def, appendBodyTuple, appendBallTuple, C',
            show r_val - 1 ≠ 0 by omega]
          by_cases hlt : r_val - 1 < i
          · simp [hlt, show r_val - 1 - 1 < i - 1 by omega]
          · simp [hlt, show ¬ (r_val - 1 - 1 < i - 1) by omega]
    have hL_disk :
        funMixedVolume (fun v : S ↦ (zonalTestHomogC2Submodule (n - i - 1) u : E → ℝ) v.1)
            (consTail L (appendBodyTuple (m := n - 2) C (orthDisk u.1))) =
          funMixedVolume (zonalSphereFun u (Convex.zonalTransform ((n - i - 1 : ℕ) : ℝ)
            (fun _ ↦ 1))) (appendDiskTuple C' u.1) := by
      rw [show (fun v : S ↦ (zonalTestHomogC2Submodule (n - i - 1) u : E → ℝ) v.1) =
            zonalSphereFun u (Convex.zonalTransform ((n - i - 1 : ℕ) : ℝ) (fun _ ↦ 1)) from
          funext fun v ↦ by rw [zonalTestHomogC2Submodule_apply_sphere, zonalSphereFun_apply,
            zonalSphereFun_apply, Convex.zonalTestProfile_def],
        show consTail L (appendBodyTuple (m := n - 2) C (orthDisk u.1)) =
            appendDiskTuple C' u.1 from funext fun r ↦ by
          rcases r with ⟨_ | t, ht⟩
          · simp [consTail_def, appendDiskTuple, C', show 0 < i by omega]
          · simp only [consTail_def, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
              appendBodyTuple, appendDiskTuple, C']
            by_cases hlt : t + 1 < i
            · simp [hlt, show t < i - 1 by omega]
            · simp [hlt, show ¬ (t < i - 1) by omega]]
    rw [hL_ball, hL_disk]
    exact (funMixedVolume_zonalTransform_orthDisk hn hi1 hin u continuousOn_const C').symm
  rw [hsingle L₁, hsingle L₂]
  have hint (L : ConvexBody E) : Integrable (fun v : S ↦ L.innerSupportFun v.1)
      (mixedAreaMeasure (appendBodyTuple (m := n - 1) C (unitBall n))) :=
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    Continuous.integrable_of_hasCompactSupport
      (by simpa [innerSupportFunOnSphere_def] using (innerSupportFunOnSphere L).continuous)
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun v : S ↦ g.1 v.1) =
      (fun v : S ↦ L₁.innerSupportFun v.1) - (fun v : S ↦ L₂.innerSupportFun v.1) from
    funext fun v ↦ congrFun hg_eq v.1, funMixedVolume_sub (hint L₁) (hint L₂)]

end PolarizationAndExtension

/-! ### Section 4: Concrete `[Nontrivial]` witnesses in `ℝ³` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness in `ℝ³`: for `n = 3`, `i = 1`, `u = e₀`, `C = (unitBall 3)`
and constant profile `1`, the zonal representation identity equates
`funMixedVolume (zonalSphereFun e0 (Convex.zonalTestProfile 1))
  (appendDiskTuple (fun _ : Fin 1 ↦ unitBall 3) e0.1)` with `unitBallVol 3 = (4 / 3) * π`. -/
theorem funMixedVolume_zonalTestProfile_fin_three_witness :
    let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    funMixedVolume (zonalSphereFun e0 (Convex.zonalTestProfile 1))
        (appendDiskTuple (fun _ : Fin 1 ↦ unitBall 3) e0.1) =
      4 / 3 * Real.pi := by
  intro e0
  have hrep := funMixedVolume_zonalTransform_orthDisk (n := 3) (i := 1)
    (by decide) (by decide) (by decide) e0 (continuousOn_const (c := (1 : ℝ)))
    (fun _ : Fin 1 ↦ unitBall 3)
  simp only [Nat.reduceSub] at hrep
  rw [show zonalSphereFun e0 (Convex.zonalTestProfile 1) =
        zonalSphereFun e0 (Convex.zonalTransform ((1 : ℕ) : ℝ) (fun _ ↦ 1)) from
      funext fun v ↦ by
        rw [zonalSphereFun_apply, zonalSphereFun_apply, Convex.zonalTestProfile_def],
    ← hrep, show zonalSphereFun e0 (fun _ : ℝ ↦ (1 : ℝ)) =
        fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (unitBall 3).innerSupportFun v.1 from
      funext fun v ↦ by simp [innerSupportFun_unitBall, norm_eq_of_mem_sphere v],
    funMixedVolume_innerSupportFun (by decide : 1 ≤ 3),
    show consBody (unitBall 3) (appendBallTuple (fun _ : Fin 1 ↦ unitBall 3)) =
        fun _ : Fin 3 ↦ unitBall 3 from funext fun r ↦ by
      rcases r with ⟨_ | t, ht⟩ <;> simp [consBody_def, appendBallTuple],
    mixedVolume_const (by decide : 1 ≤ 3), volume_real_unitBall_eq, unitBallVol_three]

/-- Concrete `[Nontrivial]` witness in `ℝ³` for `mixedC2BilinForm_zonalTest`: pairing
`zonalTestHomogC2Submodule 1 e₀` with `(unitBall 3).innerSupportFun` along `orthDisk e₀` yields
`(4 / 3) * π`. -/
theorem mixedC2BilinForm_zonalTest_fin_three_witness :
    let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    mixedC2BilinForm (by decide : 2 ≤ 3)
        (fun _ : Fin (3 - 2) ↦ orthDisk e0.1)
        (zonalTestHomogC2Submodule 1 e0)
        ⟨(unitBall 3).innerSupportFun, unitBall_innerSupportFun_mem_homogC2Submodule 3⟩ =
      4 / 3 * Real.pi := by
  intro e0
  have htest := mixedC2BilinForm_zonalTest (n := 3) (i := 1)
    (by decide) (by decide) (by decide) e0 (fun r : Fin (1 - 1) ↦ r.elim0)
    ⟨(unitBall 3).innerSupportFun, unitBall_innerSupportFun_mem_homogC2Submodule 3⟩
  rw [show appendBodyTuple (m := 3 - 2) (fun r : Fin (1 - 1) ↦ r.elim0) (orthDisk e0.1) =
        fun _ : Fin (3 - 2) ↦ orthDisk e0.1 from funext fun r ↦ by simp [appendBodyTuple],
    show appendBodyTuple (m := 3 - 1) (fun r : Fin (1 - 1) ↦ r.elim0) (unitBall 3) =
        fun _ : Fin (3 - 1) ↦ unitBall 3 from funext fun r ↦ by simp [appendBodyTuple]] at htest
  simp only [Nat.reduceSub] at htest
  rw [htest, funMixedVolume_innerSupportFun (by decide : 1 ≤ 3),
    show consBody (unitBall 3) (fun _ : Fin (3 - 1) ↦ unitBall 3) =
        fun _ : Fin 3 ↦ unitBall 3 from funext fun r ↦ by
      rcases r with ⟨_ | t, ht⟩ <;> simp [consBody_def],
    mixedVolume_const (by decide : 1 ≤ 3), volume_real_unitBall_eq, unitBallVol_three]

end Witnesses

end ConvexBody
