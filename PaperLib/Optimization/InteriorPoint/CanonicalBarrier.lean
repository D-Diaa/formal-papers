module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.InteriorPoint.SelfConcordant

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Logarithmically Homogeneous Canonical Cone Barriers

Normed-space theory of Nesterov–Nemirovskii `ν`-canonical barriers on proper cones (`ProperCone`),
together with canonical logarithmic barriers on the nonnegative orthant and the symmetric positive
semidefinite cone:
1. **Cone interior geometry and `ProperCone.IsCanonicalBarrier`**: positive-dilation invariance
   `smul_mem_interior`, cone absorption `add_mem_interior_left` / `add_mem_interior_right`,
   convexity `convex_interior`, `IsSalient.zero_notMem_interior`, and `IsCanonicalBarrier`.
2. **Euler differential identities, `1 ≤ ν`, and continuous linear pullback**: homogeneity of
   `fderiv`, directional Hessian identities, gradient Cauchy–Schwarz bound `abs_fderiv_le`,
   unconditional `0 ∉ interior K`, `one_le_nu`, `nu_unique`, and Slater pullback
   `comp_continuousLinearMap`.
3. **Cone monotonicity and local-norm bounds on `K`**: `fderiv_nonpos_of_mem`,
   `fderiv_sub_self_le`, `localNorm_le_neg_fderiv_of_mem`, and `localNorm_sub_self_le`.
4. **Canonical orthant and semidefinite logarithmic barriers**: `ProperCone.orthantLogBarrier` on
   `EuclideanSpace ℝ ι` and `ProperCone.psdLogBarrier` on `Matrix.SymmFrobenius n`, with explicit
   derivative formulas, canonical barrier theorems, and nontrivial `Fin 2` / `[Nontrivial E]`
   witnesses.

## Main declarations

- Cone interior & definition: `ProperCone.smul_mem_interior`, `ProperCone.smul_mem_interior_iff`,
  `ProperCone.add_mem_interior_left`, `ProperCone.add_mem_interior_right`,
  `ProperCone.convex_interior`, `ProperCone.IsSalient.zero_notMem_interior`,
  `ProperCone.IsCanonicalBarrier`, `ProperCone.isCanonicalBarrier_def`,
  `ProperCone.isCanonicalBarrier_iff`.
- Differential identities, `1 ≤ ν` & pullback: `ProperCone.IsCanonicalBarrier.fderiv_smul`,
  `ProperCone.IsCanonicalBarrier.fderiv_self`,
  `ProperCone.IsCanonicalBarrier.hessianForm_self_right`,
  `ProperCone.IsCanonicalBarrier.hessianForm_self_left`,
  `ProperCone.IsCanonicalBarrier.hessianForm_self`, `ProperCone.IsCanonicalBarrier.localNorm_self`,
  `ProperCone.IsCanonicalBarrier.abs_fderiv_le`,
  `ProperCone.IsCanonicalBarrier.zero_notMem_interior`, `ProperCone.IsCanonicalBarrier.one_le_nu`,
  `ProperCone.IsCanonicalBarrier.nu_unique`, `ProperCone.interior_comap_eq_preimage_interior`,
  `ProperCone.isSolid_comap`, `ProperCone.IsCanonicalBarrier.comp_continuousLinearMap`.
- Cone monotonicity & local-norm bounds: `ProperCone.IsCanonicalBarrier.fderiv_nonpos_of_mem`,
  `ProperCone.IsCanonicalBarrier.fderiv_sub_self_le`,
  `ProperCone.IsCanonicalBarrier.localNorm_le_neg_fderiv_of_mem`,
  `ProperCone.IsCanonicalBarrier.localNorm_sub_self_le`,
  `ProperCone.IsCanonicalBarrier.max_nu_neg_fderiv_eq`,
  `ProperCone.IsCanonicalBarrier.localNorm_sub_self_le_add_fderiv`.
- Orthant & SDP logarithmic barriers and witnesses: `ProperCone.orthantLogBarrier`,
  `ProperCone.fderiv_orthantLogBarrier`, `ProperCone.hessianForm_orthantLogBarrier`,
  `ProperCone.isClosedSelfConcordantOn_orthantLogBarrier`,
  `ProperCone.isCanonicalBarrier_orthantLogBarrier`, `ProperCone.psdLogBarrier`,
  `ProperCone.fderiv_psdLogBarrier`, `ProperCone.hessianForm_psdLogBarrier`,
  `ProperCone.hessianForm_psdLogBarrier_self`, `ProperCone.thirdDerivForm_psdLogBarrier_self`,
  `ProperCone.isClosedSelfConcordantOn_psdLogBarrier`,
  `ProperCone.isCanonicalBarrier_psdLogBarrier`,
  `ProperCone.isCanonicalBarrier_orthantLogBarrier_fin_two`,
  `ProperCone.isCanonicalBarrier_psdLogBarrier_fin_two`,
  `ProperCone.not_isCanonicalBarrier_orthantLogBarrier_one`,
  `ProperCone.not_isCanonicalBarrier_top`, `ProperCone.not_isCanonicalBarrier_bot`,
  `ProperCone.exists_isCanonicalBarrier_of_nontrivial`.
-/

public section

open Filter Set Optimization.InteriorPoint
open scoped ContDiff Topology

namespace ProperCone

/-! ### 1. Cone Interior Geometry and `ProperCone.IsCanonicalBarrier` -/

section ConeInteriorAndDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive scalar dilation preserves `interior (K : Set E)`. -/
theorem smul_mem_interior {K : ProperCone ℝ E} {x : E} {t : ℝ}
    (hx : x ∈ interior (K : Set E)) (ht : 0 < t) : t • x ∈ interior (K : Set E) := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  exact interior_mono
    (by rintro _ ⟨y, hy, rfl⟩; exact K.smul_mem hy ht.le : e '' (K : Set E) ⊆ K)
    (by rw [← e.image_interior]; exact ⟨x, hx, rfl⟩)

/-- Equivalence `t • x ∈ interior K ↔ x ∈ interior K` for `0 < t`. -/
theorem smul_mem_interior_iff {K : ProperCone ℝ E} {x : E} {t : ℝ} (ht : 0 < t) :
    t • x ∈ interior (K : Set E) ↔ x ∈ interior (K : Set E) :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ ht.ne'] using smul_mem_interior h (inv_pos.mpr ht),
    fun h ↦ smul_mem_interior h ht⟩

/-- Cone absorption on the left: `interior K + K ⊆ interior K`. -/
theorem add_mem_interior_left {K : ProperCone ℝ E} {x z : E}
    (hx : x ∈ interior (K : Set E)) (hz : z ∈ K) : x + z ∈ interior (K : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds (x + z) hr) fun y hy ↦ ?_)
  have hyz : y - z ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; rwa [show y - z - x = y - (x + z) by abel])
  have hsum : y - z + z ∈ K := K.add_mem hyz hz
  rwa [sub_add_cancel] at hsum

/-- Cone absorption on the right: `K + interior K ⊆ interior K`. -/
theorem add_mem_interior_right {K : ProperCone ℝ E} {z x : E}
    (hz : z ∈ K) (hx : x ∈ interior (K : Set E)) : z + x ∈ interior (K : Set E) := by
  rw [add_comm]; exact add_mem_interior_left hx hz

/-- The topological interior of a proper cone `K` is convex. -/
theorem convex_interior (K : ProperCone ℝ E) : Convex ℝ (interior (K : Set E)) :=
  K.convex.interior

/-- In a nontrivial real normed space, the origin never lies in the interior of a salient proper
cone. -/
theorem IsSalient.zero_notMem_interior [Nontrivial E] {K : ProperCone ℝ E} (hK : K.IsSalient) :
    (0 : E) ∉ interior (K : Set E) := fun h0 ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  let w : E := t • v
  have hw_norm : ‖w‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have htv : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp
    linarith
  have hw_mem : w ∈ K := hball (by simpa [Metric.mem_ball, dist_zero_right] using hw_norm)
  have hnw_mem : -w ∈ K := hball (by simpa [Metric.mem_ball, dist_zero_right] using hw_norm)
  exact (smul_ne_zero ht.ne' hv) (isSalient_iff.mp hK hw_mem hnw_mem)

/-- A function `f : E → ℝ` is a `ν`-*canonical barrier* on `K : ProperCone ℝ E` if `0 < ν`, `K` has
nonempty interior (`K.IsSolid`), `f` is closed self-concordant on `interior (K : Set E)`, and `f`
satisfies the logarithmic homogeneity identity `f (t • x) = f x - ν * Real.log t` for all
`x ∈ interior (K : Set E)` and `0 < t`. -/
@[expose] def IsCanonicalBarrier (K : ProperCone ℝ E) (ν : ℝ) (f : E → ℝ) : Prop :=
  0 < ν ∧ K.IsSolid ∧ IsClosedSelfConcordantOn f (interior (K : Set E)) ∧
    ∀ x ∈ interior (K : Set E), ∀ t : ℝ, 0 < t → f (t • x) = f x - ν * Real.log t

/-- Definitional equality for `ProperCone.IsCanonicalBarrier`. -/
lemma isCanonicalBarrier_def (K : ProperCone ℝ E) (ν : ℝ) (f : E → ℝ) :
    K.IsCanonicalBarrier ν f =
      (0 < ν ∧ K.IsSolid ∧ IsClosedSelfConcordantOn f (interior (K : Set E)) ∧
        ∀ x ∈ interior (K : Set E), ∀ t : ℝ, 0 < t → f (t • x) = f x - ν * Real.log t) := rfl

/-- Definitional equivalence for `ProperCone.IsCanonicalBarrier`. -/
lemma isCanonicalBarrier_iff {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ} :
    K.IsCanonicalBarrier ν f ↔
      0 < ν ∧ K.IsSolid ∧ IsClosedSelfConcordantOn f (interior (K : Set E)) ∧
        ∀ x ∈ interior (K : Set E), ∀ t : ℝ, 0 < t → f (t • x) = f x - ν * Real.log t :=
  Iff.rfl

/-- Strict positivity `0 < ν` of the barrier parameter. -/
theorem IsCanonicalBarrier.nu_pos {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) : 0 < ν := hf.1

/-- Solidity (`(interior K).Nonempty`) of a cone admitting a canonical barrier. -/
theorem IsCanonicalBarrier.isSolid {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) : K.IsSolid := hf.2.1

/-- Closed self-concordance of a canonical barrier on `interior (K : Set E)`. -/
theorem IsCanonicalBarrier.isClosedSelfConcordantOn {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) : IsClosedSelfConcordantOn f (interior (K : Set E)) :=
  hf.2.2.1

/-- Standard self-concordance of a canonical barrier on `interior (K : Set E)`. -/
theorem IsCanonicalBarrier.isSelfConcordantOn {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) : IsSelfConcordantOn f (interior (K : Set E)) :=
  hf.isClosedSelfConcordantOn.isSelfConcordantOn

/-- Logarithmic homogeneity `f (t • x) = f x - ν * Real.log t` on `interior (K : Set E)`. -/
protected theorem IsCanonicalBarrier.map_smul {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) {t : ℝ}
    (ht : 0 < t) : f (t • x) = f x - ν * Real.log t :=
  hf.2.2.2 x hx t ht

end ConeInteriorAndDef

/-! ### 2. Euler Differential Identities, Complexity Bound `1 ≤ ν`, and Linear Pullback -/

section DifferentialIdentitiesAndPullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasDerivAt_comp_smul_one {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun s : ℝ ↦ g (s • x)) (fderiv ℝ g x x) 1 := by
  have hg1 : DifferentiableAt ℝ g ((1 : ℝ) • x) := by rwa [one_smul]
  have hray : HasDerivAt (fun s : ℝ ↦ s • x) ((1 : ℝ) • x) 1 :=
    (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hcomp := hg1.hasFDerivAt.comp_hasDerivAt (1 : ℝ) (by simpa only [one_smul] using hray)
  rwa [one_smul] at hcomp

/-- Degree-`(-1)` homogeneity of the first Fréchet derivative:
`fderiv ℝ f (t • x) = t⁻¹ • fderiv ℝ f x` for `x ∈ interior K` and `0 < t`. -/
theorem IsCanonicalBarrier.fderiv_smul {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) {t : ℝ}
    (ht : 0 < t) : fderiv ℝ f (t • x) = t⁻¹ • fderiv ℝ f x := by
  have hdf_x : DifferentiableAt ℝ f x :=
    (hf.isSelfConcordantOn.contDiffAt hx).differentiableAt (by norm_num)
  have hdf_tx : DifferentiableAt ℝ f (t • x) :=
    (hf.isSelfConcordantOn.contDiffAt (smul_mem_interior hx ht)).differentiableAt (by norm_num)
  have heq : (fun y : E ↦ f (t • y)) =ᶠ[𝓝 x] fun y : E ↦ f y - ν * Real.log t := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy; exact hf.map_smul hy ht
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hlhs : HasFDerivAt (fun y : E ↦ f (t • y)) ((fderiv ℝ f (t • x)).comp L) x :=
    hdf_tx.hasFDerivAt.comp x L.hasFDerivAt
  have hrhs : HasFDerivAt (fun y : E ↦ f y - ν * Real.log t) (fderiv ℝ f x) x :=
    hdf_x.hasFDerivAt.sub_const (ν * Real.log t)
  have hderiv_eq : (fderiv ℝ f (t • x)).comp L = fderiv ℝ f x :=
    (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs
  ext h
  have hh := DFunLike.congr_fun hderiv_eq h
  simp only [L, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at hh ⊢
  rw [← hh, inv_mul_cancel_left₀ ht.ne']

/-- First Euler identity `Df(x)[x] = -ν` for `x ∈ interior K`. -/
theorem IsCanonicalBarrier.fderiv_self {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) :
    fderiv ℝ f x x = -ν := by
  have hdf_x : DifferentiableAt ℝ f x :=
    (hf.isSelfConcordantOn.contDiffAt hx).differentiableAt (by norm_num)
  have hlhs : HasDerivAt (fun s : ℝ ↦ f (s • x)) (fderiv ℝ f x x) 1 :=
    hasDerivAt_comp_smul_one hdf_x
  have heq : (fun s : ℝ ↦ f (s • x)) =ᶠ[𝓝 (1 : ℝ)] fun s : ℝ ↦ f x - ν * Real.log s := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with s hs; exact hf.map_smul hx hs
  have hrhs : HasDerivAt (fun s : ℝ ↦ f x - ν * Real.log s) (-ν) 1 :=
    ((hasDerivAt_const (1 : ℝ) (f x)).fun_sub
      ((Real.hasDerivAt_log one_ne_zero).const_mul ν)).congr_deriv (by ring)
  exact (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs

/-- Second Euler identity on the right: `D²f(x)[h, x] = -Df(x)[h]`. -/
theorem IsCanonicalBarrier.hessianForm_self_right {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) (h : E) :
    hessianForm f x h x = -fderiv ℝ f x h := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.isSelfConcordantOn.contDiffAt hx).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ f y h) x :=
    ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp x hf'.hasFDerivAt).differentiableAt
  have hlhs : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (s • x) h) (hessianForm f x h x) 1 := by
    rw [hessianForm_def]; exact hasDerivAt_comp_smul_one hg
  have heq : (fun s : ℝ ↦ fderiv ℝ f (s • x) h) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ s⁻¹ * fderiv ℝ f x h := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with s hs
    rw [hf.fderiv_smul hx hs, smul_apply, smul_eq_mul]
  have hrhs : HasDerivAt (fun s : ℝ ↦ s⁻¹ * fderiv ℝ f x h) (-fderiv ℝ f x h) 1 :=
    (((hasDerivAt_id' (1 : ℝ)).inv one_ne_zero).mul_const (fderiv ℝ f x h)).congr_deriv (by ring)
  exact (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs

/-- Second Euler identity on the left: `D²f(x)[x, h] = -Df(x)[h]`. -/
theorem IsCanonicalBarrier.hessianForm_self_left {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) (h : E) :
    hessianForm f x x h = -fderiv ℝ f x h := by
  rw [hessianForm_comm ((hf.isSelfConcordantOn.contDiffAt hx).of_le (by norm_num)) x h]
  exact hf.hessianForm_self_right hx h

/-- Radial Hessian identity `D²f(x)[x, x] = ν` for `x ∈ interior K`. -/
theorem IsCanonicalBarrier.hessianForm_self {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) :
    hessianForm f x x x = ν := by
  rw [hf.hessianForm_self_left hx x, hf.fderiv_self hx, neg_neg]

/-- Local Hessian norm of `x` at `x ∈ interior K`: `‖x‖_{f, x} = √ν`. -/
theorem IsCanonicalBarrier.localNorm_self {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) :
    localNorm f x x = Real.sqrt ν := by
  rw [localNorm_def, hf.hessianForm_self hx]

/-- Gradient Cauchy–Schwarz inequality `|Df(x)[h]| ≤ √ν * ‖h‖_{f, x}` for `x ∈ interior K`. -/
theorem IsCanonicalBarrier.abs_fderiv_le {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) (h : E) :
    |fderiv ℝ f x h| ≤ Real.sqrt ν * localNorm f x h := by
  calc |fderiv ℝ f x h|
      = |hessianForm f x x h| := by rw [hf.hessianForm_self_left hx h, abs_neg]
    _ ≤ localNorm f x x * localNorm f x h :=
        abs_hessianForm_le_mul_localNorm isOpen_interior hf.isSelfConcordantOn.convexOn
          hf.isSelfConcordantOn.contDiffOn_two hx x h
    _ = Real.sqrt ν * localNorm f x h := by rw [hf.localNorm_self hx]

/-- The origin never lies in `interior K` when `K` admits a `ν`-canonical barrier (`0 < ν`). -/
theorem IsCanonicalBarrier.zero_notMem_interior {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) : (0 : E) ∉ interior (K : Set E) := fun h0 ↦ by
  have hlog := hf.map_smul h0 (by norm_num : (0 : ℝ) < 2)
  rw [smul_zero] at hlog
  linarith [mul_pos hf.nu_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

/-- Universal barrier-parameter lower bound `1 ≤ ν` for every `ν`-canonical barrier. -/
theorem IsCanonicalBarrier.one_le_nu {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) : 1 ≤ ν := by
  obtain ⟨x, hx⟩ := isSolid_iff.mp hf.isSolid
  have hnot_dikin : (0 : E) ∉ dikinBall f x 1 :=
    fun hmem ↦ hf.zero_notMem_interior (hf.isClosedSelfConcordantOn.dikinBall_one_subset hx hmem)
  have hge_one : 1 ≤ localNorm f x (0 - x) := not_lt.mp (mem_dikinBall_iff.not.mp hnot_dikin)
  rw [zero_sub, localNorm_neg, hf.localNorm_self hx] at hge_one
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ Real.sqrt ν ^ 2 := pow_le_pow_left₀ zero_le_one hge_one 2
    _ = ν := Real.sq_sqrt hf.nu_pos.le

/-- Uniqueness of the canonical barrier parameter `ν` for a fixed cone `K` and barrier `f`. -/
theorem IsCanonicalBarrier.nu_unique {K : ProperCone ℝ E} {ν₁ ν₂ : ℝ} {f : E → ℝ}
    (h₁ : K.IsCanonicalBarrier ν₁ f) (h₂ : K.IsCanonicalBarrier ν₂ f) : ν₁ = ν₂ := by
  obtain ⟨x, hx⟩ := isSolid_iff.mp h₁.isSolid
  linarith [h₁.fderiv_self hx, h₂.fderiv_self hx]

/-- Under Slater strict feasibility `(L ⁻¹' interior K).Nonempty`, the interior of `K.comap L`
coincides with `L ⁻¹' interior K`. -/
theorem interior_comap_eq_preimage_interior {K : ProperCone ℝ E} {L : F →L[ℝ] E}
    (hL : (L ⁻¹' interior (K : Set E)).Nonempty) :
    interior ((K.comap L : ProperCone ℝ F) : Set F) = L ⁻¹' interior (K : Set E) := by
  refine subset_antisymm ?_ (interior_maximal (Set.preimage_mono interior_subset)
    (isOpen_interior.preimage L.continuous))
  obtain ⟨z₀, hz₀⟩ := hL
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let δ : ℝ := r / (2 * (‖z₀‖ + 1))
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hsub_mem : z - δ • z₀ ∈ K.comap L := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le]
    calc δ * ‖z₀‖ ≤ δ * (‖z₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = r / 2 := by dsimp [δ]; field_simp
      _ < r := half_lt_self hr)
  have hLz : L z - δ • L z₀ ∈ K := by simpa only [mem_comap, map_sub, map_smul] using hsub_mem
  have hsum := add_mem_interior_left (smul_mem_interior hz₀ hδ) hLz
  rwa [Set.mem_preimage, ← add_sub_cancel (δ • L z₀) (L z)]

/-- If `L ⁻¹' interior K` is nonempty, `K.comap L` is solid. -/
theorem isSolid_comap {K : ProperCone ℝ E} {L : F →L[ℝ] E}
    (hL : (L ⁻¹' interior (K : Set E)).Nonempty) : (K.comap L).IsSolid := by
  rw [isSolid_iff, interior_comap_eq_preimage_interior hL]; exact hL

/-- Continuous linear pullback of a `ν`-canonical barrier under Slater strict feasibility
`(L ⁻¹' interior K).Nonempty`. -/
theorem IsCanonicalBarrier.comp_continuousLinearMap {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {L : F →L[ℝ] E}
    (hL : (L ⁻¹' interior (K : Set E)).Nonempty) :
    (K.comap L).IsCanonicalBarrier ν (f ∘ L) := by
  refine ⟨hf.nu_pos, isSolid_comap hL, ?_, fun z hz t ht ↦ ?_⟩
  · rw [interior_comap_eq_preimage_interior hL]
    exact hf.isClosedSelfConcordantOn.comp_continuousLinearMap L
  · rw [interior_comap_eq_preimage_interior hL, Set.mem_preimage] at hz
    change f (L (t • z)) = f (L z) - ν * Real.log t
    rw [L.map_smul]; exact hf.map_smul hz ht

end DifferentialIdentitiesAndPullback

/-! ### 3. Cone Monotonicity and Local-Norm Bounds on `K` -/

section ConeMonotonicityAndBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma fderiv_nonpos_of_mem_interior {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x w : E} (hx : x ∈ interior (K : Set E))
    (hw : w ∈ interior (K : Set E)) : fderiv ℝ f x w ≤ 0 := by
  by_contra hw_pos; push Not at hw_pos
  let C : ℝ := (f w - f x) / 2
  let t : ℝ := max 1 ((C + 1) / fderiv ℝ f x w)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have h2x : (2 : ℝ) • x ∈ interior (K : Set E) := smul_mem_interior hx two_pos
  have h2tw : (2 * t) • w ∈ interior (K : Set E) := smul_mem_interior hw (by positivity)
  have hxtw : x + t • w ∈ interior (K : Set E) :=
    add_mem_interior_left hx (interior_subset (smul_mem_interior hw ht0))
  have hlow := hf.isSelfConcordantOn.add_nesterovOmega_le hx hxtw
  have hω_nn : 0 ≤ nesterovOmega (localNorm f x (t • w)) :=
    nesterovOmega_nonneg (by linarith [localNorm_nonneg f x (t • w)])
  have hlin : f x + t * fderiv ℝ f x w ≤ f (x + t • w) := by
    rw [map_smul, smul_eq_mul] at hlow; linarith
  have hmid_eq : (1 / 2 : ℝ) • ((2 : ℝ) • x) + (1 / 2 : ℝ) • ((2 * t) • w) = x + t • w := by
    module
  have hconv := hf.isSelfConcordantOn.convexOn.2 h2x h2tw (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid_eq, smul_eq_mul, smul_eq_mul, hf.map_smul hx two_pos,
    hf.map_smul hw (by positivity : 0 < 2 * t), Real.log_mul two_ne_zero ht0.ne'] at hconv
  have hlog2 : 0 ≤ ν * Real.log 2 := mul_nonneg hf.nu_pos.le (Real.log_nonneg (by norm_num))
  have hlogt : 0 ≤ ν * Real.log t := mul_nonneg hf.nu_pos.le (Real.log_nonneg ht1)
  have hupper : t * fderiv ℝ f x w ≤ C := by dsimp [C]; linarith
  have hlower : C + 1 ≤ t * fderiv ℝ f x w := by
    have hm := mul_le_mul_of_nonneg_right (le_max_right 1 ((C + 1) / fderiv ℝ f x w)) hw_pos.le
    rwa [div_mul_cancel₀ _ hw_pos.ne'] at hm
  linarith

/-- Cone monotonicity of a canonical barrier: `Df(x)[z] ≤ 0` for all `x ∈ interior K` and
`z ∈ K`. -/
theorem IsCanonicalBarrier.fderiv_nonpos_of_mem {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x z : E} (hx : x ∈ interior (K : Set E)) (hz : z ∈ K) :
    fderiv ℝ f x z ≤ 0 := by
  by_contra hz_pos; push Not at hz_pos
  let ε : ℝ := fderiv ℝ f x z / (2 * ν)
  have hε : 0 < ε := div_pos hz_pos (mul_pos two_pos hf.nu_pos)
  have hw : z + ε • x ∈ interior (K : Set E) :=
    add_mem_interior_right hz (smul_mem_interior hx hε)
  have hle := fderiv_nonpos_of_mem_interior hf hx hw
  rw [map_add, map_smul, smul_eq_mul, hf.fderiv_self hx] at hle
  have hval : fderiv ℝ f x z + ε * -ν = fderiv ℝ f x z / 2 := by
    dsimp [ε]; have hν : ν ≠ 0 := hf.nu_pos.ne'; field_simp; ring
  linarith

/-- Centered directional-derivative upper bound `Df(x)[z - x] ≤ ν` for `x ∈ interior K` and
`z ∈ K`. -/
theorem IsCanonicalBarrier.fderiv_sub_self_le {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x z : E} (hx : x ∈ interior (K : Set E)) (hz : z ∈ K) :
    fderiv ℝ f x (z - x) ≤ ν := by
  rw [map_sub, hf.fderiv_self hx]; linarith [hf.fderiv_nonpos_of_mem hx hz]

/-- Local-norm cone bound `‖z‖_{f, x} ≤ -Df(x)[z]` for `x ∈ interior K` and `z ∈ K`. -/
theorem IsCanonicalBarrier.localNorm_le_neg_fderiv_of_mem {K : ProperCone ℝ E} {ν : ℝ}
    {f : E → ℝ} (hf : K.IsCanonicalBarrier ν f) {x z : E} (hx : x ∈ interior (K : Set E))
    (hz : z ∈ K) : localNorm f x z ≤ -fderiv ℝ f x z := by
  let r : ℝ := localNorm f x z
  let g : ℝ := -fderiv ℝ f x z
  have hg0 : 0 ≤ g := by dsimp [g]; linarith [hf.fderiv_nonpos_of_mem hx hz]
  by_contra hlt; push Not at hlt
  have hr_pos : 0 < r := lt_of_le_of_lt hg0 hlt
  have hrg_pos : 0 < r - g := sub_pos.mpr hlt
  let T : ℝ := (g + 1) / (r * (r - g))
  have hT_pos : 0 < T := div_pos (by linarith) (mul_pos hr_pos hrg_pos)
  let φ : ℝ → ℝ := fun t ↦ fderiv ℝ f (x + t • z) z - fderiv ℝ f x z - t * r ^ 2 / (1 + t * r)
  have hhd : ∀ t ∈ Icc 0 T,
      HasDerivAt φ (hessianForm f (x + t • z) z z - r ^ 2 / (1 + t * r) ^ 2) t := fun t ht ↦ by
    have hxt : x + t • z ∈ interior (K : Set E) := add_mem_interior_left hx (K.smul_mem hz ht.1)
    have hf' : DifferentiableAt ℝ (fderiv ℝ f) (x + t • z) :=
      ((hf.isSelfConcordantOn.contDiffAt hxt).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hg_diff : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ f y z) (x + t • z) :=
      ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp (x + t • z)
        hf'.hasFDerivAt).differentiableAt
    have hray0 : HasDerivAt (fun s : ℝ ↦ x + s • z) ((0 : E) + (1 : ℝ) • z) t :=
      (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const z)
    have hd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • z) z)
        (hessianForm f (x + t • z) z z) t := by
      rw [hessianForm_def]
      exact hg_diff.hasFDerivAt.comp_hasDerivAt t (by simpa only [zero_add, one_smul] using hray0)
    have hden_pos : 0 < 1 + t * r := by nlinarith [ht.1, hr_pos]
    have hnum : HasDerivAt (fun s : ℝ ↦ s * r ^ 2) (r ^ 2) t :=
      ((hasDerivAt_id' t).mul_const (r ^ 2)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s * r) r t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).mul_const r)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * r ^ 2 / (1 + s * r)) (r ^ 2 / (1 + t * r) ^ 2) t :=
      (hnum.fun_div hden hden_pos.ne').congr_deriv (by field_simp; ring)
    exact ((hd1.fun_sub (hasDerivAt_const t (fderiv ℝ f x z))).fun_sub hd2).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun t ht ↦ (hhd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hhd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hhd t ⟨ht.1.le, ht.2.le⟩).deriv]
      have hge := hf.isSelfConcordantOn.hessianForm_add_smul_ge hx ht.1.le
        (add_mem_interior_left hx (K.smul_mem hz ht.1.le))
      dsimp [r]; linarith)
  have hφ0T : φ 0 ≤ φ T := hmono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  simp only [φ, zero_smul, add_zero, sub_self, zero_mul, zero_div] at hφ0T
  have hTx_nonpos : fderiv ℝ f (x + T • z) z ≤ 0 :=
    hf.fderiv_nonpos_of_mem (add_mem_interior_left hx (K.smul_mem hz hT_pos.le)) hz
  have hdiv_le : T * r ^ 2 / (1 + T * r) ≤ g := by dsimp [g]; linarith
  rw [div_le_iff₀ (by positivity : 0 < 1 + T * r)] at hdiv_le
  have hprod : T * (r * (r - g)) ≤ g := by nlinarith
  have hT_eq : T * (r * (r - g)) = g + 1 := by
    dsimp [T]; have hne : r * (r - g) ≠ 0 := (mul_pos hr_pos hrg_pos).ne'; field_simp
  linarith

/-- Centered local-norm bound `‖z - x‖_{f, x} ≤ max ν (-Df(x)[z])` for `x ∈ interior K` and
`z ∈ K`. -/
theorem IsCanonicalBarrier.localNorm_sub_self_le {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x z : E} (hx : x ∈ interior (K : Set E)) (hz : z ∈ K) :
    localNorm f x (z - x) ≤ max ν (-fderiv ℝ f x z) := by
  have hν1 : 1 ≤ ν := hf.one_le_nu
  let g : ℝ := -fderiv ℝ f x z
  have hg0 : 0 ≤ g := by dsimp [g]; linarith [hf.fderiv_nonpos_of_mem hx hz]
  let M : ℝ := max ν g
  have hM0 : 0 ≤ M := le_trans (by linarith) (le_max_left ν g)
  have hc2 : ContDiffAt ℝ 2 f x := (hf.isSelfConcordantOn.contDiffAt hx).of_le (by norm_num)
  have hzx_expand : hessianForm f x (z - x) (z - x) = localNorm f x z ^ 2 - 2 * g + ν := by
    rw [hessianForm_sub_left hc2, hessianForm_sub_right, hessianForm_sub_right,
      hessianForm_comm hc2 z x, hf.hessianForm_self_left hx z, hf.hessianForm_self hx,
      ← localNorm_sq (hf.isSelfConcordantOn.hessianForm_self_nonneg hx z)]
    dsimp [g]; ring
  have hsq_rg : localNorm f x z ^ 2 ≤ g ^ 2 :=
    pow_le_pow_left₀ (localNorm_nonneg f x z) (hf.localNorm_le_neg_fderiv_of_mem hx hz) 2
  have hquad_le : g ^ 2 - 2 * g + ν ≤ M ^ 2 := by
    rcases le_or_gt g ν with hle | hgt
    · rw [show M = ν from max_eq_left hle]
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : 0 ≤ ν + g - 1)]
    · rw [show M = g from max_eq_right hgt.le]; linarith
  calc localNorm f x (z - x)
      = Real.sqrt (hessianForm f x (z - x) (z - x)) := localNorm_def f x (z - x)
    _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = M := Real.sqrt_sq hM0

/-- Identity `max ν (-Df(x)[z]) = max ν (ν + Df(x)[x - z])` for `x ∈ interior K` and arbitrary
`z : E`. -/
theorem IsCanonicalBarrier.max_nu_neg_fderiv_eq {K : ProperCone ℝ E} {ν : ℝ} {f : E → ℝ}
    (hf : K.IsCanonicalBarrier ν f) {x : E} (hx : x ∈ interior (K : Set E)) (z : E) :
    max ν (-fderiv ℝ f x z) = max ν (ν + fderiv ℝ f x (x - z)) := by
  congr 1; rw [map_sub, hf.fderiv_self hx]; ring

/-- Shifted form of `localNorm_sub_self_le`:
`‖z - x‖_{f, x} ≤ max ν (ν + Df(x)[x - z])` for `x ∈ interior K` and `z ∈ K`. -/
theorem IsCanonicalBarrier.localNorm_sub_self_le_add_fderiv {K : ProperCone ℝ E} {ν : ℝ}
    {f : E → ℝ} (hf : K.IsCanonicalBarrier ν f) {x z : E} (hx : x ∈ interior (K : Set E))
    (hz : z ∈ K) : localNorm f x (z - x) ≤ max ν (ν + fderiv ℝ f x (x - z)) := by
  rw [← hf.max_nu_neg_fderiv_eq hx z]; exact hf.localNorm_sub_self_le hx hz

end ConeMonotonicityAndBounds

/-! ### 4. Canonical Orthant and Semidefinite Logarithmic Barriers -/

section OrthantLogBarrier

variable {ι : Type*} [Fintype ι]

private noncomputable abbrev orthantProj (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : ι ↦ ℝ) i

/-- Canonical logarithmic barrier `f(x) = -∑ i, log x_i` for the nonnegative orthant
`ProperCone.nonnegOrthant ι` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def orthantLogBarrier (x : EuclideanSpace ℝ ι) : ℝ :=
  -∑ i : ι, Real.log (x.ofLp i)

/-- Definitional formula for `ProperCone.orthantLogBarrier`. -/
lemma orthantLogBarrier_def (x : EuclideanSpace ℝ ι) :
    orthantLogBarrier x = -∑ i : ι, Real.log (x.ofLp i) := rfl

@[simp, grind =] lemma orthantLogBarrier_apply (x : EuclideanSpace ℝ ι) :
    orthantLogBarrier x = -∑ i : ι, Real.log (x.ofLp i) := rfl

/-- First Fréchet derivative of `ProperCone.orthantLogBarrier` at an interior point
`x ∈ interior (nonnegOrthant ι)`: `Df(x)[h] = -∑ i, h_i / x_i`. -/
theorem fderiv_orthantLogBarrier {x : EuclideanSpace ℝ ι}
    (hx : x ∈ interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    (h : EuclideanSpace ℝ ι) :
    fderiv ℝ orthantLogBarrier x h = -∑ i : ι, h.ofLp i / x.ofLp i := by
  have hxi : ∀ i : ι, 0 < x.ofLp i := mem_interior_nonnegOrthant_iff.mp hx
  let gi : ℝ → ℝ := fun s ↦ -Real.log s
  have hd_i : ∀ i : ι, HasFDerivAt (gi ∘ orthantProj i) (-(x.ofLp i)⁻¹ • orthantProj i) x :=
    fun i ↦ ((Real.hasDerivAt_log (hxi i).ne').fun_neg).comp_hasFDerivAt x
      (orthantProj i).hasFDerivAt
  have hd_sum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hd_i i
  have hfun : (∑ i : ι, (gi ∘ orthantProj i)) = orthantLogBarrier := by
    ext y; simp only [gi, Finset.sum_apply, Function.comp_apply, PiLp.proj_apply,
      Finset.sum_neg_distrib, orthantLogBarrier_def]
  rw [hfun] at hd_sum
  rw [hd_sum.fderiv, FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, neg_mul, neg_inj]; ring

/-- Directional Hessian form of `ProperCone.orthantLogBarrier` at an interior point
`x ∈ interior (nonnegOrthant ι)`: `D²f(x)[h₁, h₂] = ∑ i, h₁_i * h₂_i / x_i ^ 2`. -/
theorem hessianForm_orthantLogBarrier {x : EuclideanSpace ℝ ι}
    (hx : x ∈ interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) (h₁ h₂ : EuclideanSpace ℝ ι) :
    hessianForm orthantLogBarrier x h₁ h₂ = ∑ i : ι, h₁.ofLp i * h₂.ofLp i / (x.ofLp i) ^ 2 := by
  have hxi : ∀ i : ι, 0 < x.ofLp i := mem_interior_nonnegOrthant_iff.mp hx
  let ψ : ι → ℝ → ℝ := fun i s ↦ -(h₁.ofLp i * s⁻¹)
  have heq : (fun y ↦ fderiv ℝ orthantLogBarrier y h₁) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, (ψ i ∘ orthantProj i) y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [fderiv_orthantLogBarrier hy h₁, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [ψ]; ring
  have hd_i : ∀ i : ι,
      HasFDerivAt (ψ i ∘ orthantProj i) ((h₁.ofLp i / (x.ofLp i) ^ 2) • orthantProj i) x :=
    fun i ↦ (((((hasDerivAt_id' (x.ofLp i)).inv (hxi i).ne').const_mul
      (h₁.ofLp i)).fun_neg.congr_deriv (by field_simp)).comp_hasFDerivAt x
        (orthantProj i).hasFDerivAt)
  have hd_sum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hd_i i
  have hfun : (∑ i : ι, (ψ i ∘ orthantProj i)) =
      fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, (ψ i ∘ orthantProj i) y := by ext y; simp
  rw [hfun] at hd_sum
  rw [hessianForm_def, heq.fderiv_eq, hd_sum.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- `ProperCone.orthantLogBarrier` is closed self-concordant on `interior (nonnegOrthant ι)` for
every finite index type `ι`. -/
theorem isClosedSelfConcordantOn_orthantLogBarrier :
    IsClosedSelfConcordantOn orthantLogBarrier
      (interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) := by
  have hsum := IsClosedSelfConcordantOn.sum fun i : ι ↦
    isClosedSelfConcordantOn_neg_log.comp_continuousLinearMap (orthantProj i)
  have hfun :
      (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, ((fun t : ℝ ↦ -Real.log t) ∘ orthantProj i) x) =
        orthantLogBarrier := by
    ext x; simp only [Function.comp_apply, PiLp.proj_apply, Finset.sum_neg_distrib,
      orthantLogBarrier_def]
  have hset : (⋂ i : ι, orthantProj i ⁻¹' Ioi (0 : ℝ)) =
      interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
    ext x; simp [mem_interior_nonnegOrthant_iff]
  rwa [hfun, hset] at hsum

/-- On any finite nonempty index type `ι`, `ProperCone.orthantLogBarrier` is a
`(Fintype.card ι)`-canonical barrier for `ProperCone.nonnegOrthant ι`. -/
theorem isCanonicalBarrier_orthantLogBarrier [Nonempty ι] :
    (nonnegOrthant ι).IsCanonicalBarrier (Fintype.card ι : ℝ) orthantLogBarrier := by
  refine ⟨Nat.cast_pos.mpr Fintype.card_pos, (isRegular_nonnegOrthant ι).isSolid,
    isClosedSelfConcordantOn_orthantLogBarrier, fun x hx t ht ↦ ?_⟩
  have hxi : ∀ i : ι, 0 < x.ofLp i := mem_interior_nonnegOrthant_iff.mp hx
  rw [orthantLogBarrier_def, orthantLogBarrier_def]
  have hsum : ∑ i : ι, Real.log ((t • x).ofLp i) =
      (Fintype.card ι : ℝ) * Real.log t + ∑ i : ι, Real.log (x.ofLp i) := by
    have hterm : ∀ i : ι, Real.log ((t • x).ofLp i) = Real.log t + Real.log (x.ofLp i) :=
      fun i ↦ Real.log_mul ht.ne' (hxi i).ne'
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

end OrthantLogBarrier

section PsdLogBarrier
variable {n : Type*} [Fintype n]

section PsdCLMHelpers
open scoped Matrix.Norms.Operator

variable (n) in
private noncomputable def symmToMatCLM : Matrix.SymmFrobenius n →L[ℝ] Matrix n n ℝ where
  toLinearMap := Matrix.SymmFrobenius.toMatrix
  cont := LinearMap.continuous_of_finiteDimensional Matrix.SymmFrobenius.toMatrix

variable (n) in
private noncomputable def matTraceCLM : Matrix n n ℝ →L[ℝ] ℝ :=
  ⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩

private lemma matTraceCLM_apply (M : Matrix n n ℝ) : matTraceCLM n M = M.trace := rfl
end PsdCLMHelpers

variable [DecidableEq n]

/-- Canonical logarithmic barrier `f(X) = -log det(X)` for the symmetric positive semidefinite
cone `ProperCone.psdCone n` on `Matrix.SymmFrobenius n`. -/
@[expose] noncomputable def psdLogBarrier (X : Matrix.SymmFrobenius n) : ℝ :=
  -Real.log X.toMatrix.det

/-- Definitional formula for `ProperCone.psdLogBarrier`. -/
lemma psdLogBarrier_def (X : Matrix.SymmFrobenius n) :
    psdLogBarrier X = -Real.log X.toMatrix.det := rfl

@[simp, grind =] lemma psdLogBarrier_apply (X : Matrix.SymmFrobenius n) :
    psdLogBarrier X = -Real.log X.toMatrix.det := rfl

section PsdOperatorCalc
open scoped Matrix.Norms.Operator

private noncomputable def invMulDerivCLM (X : Matrix.SymmFrobenius n) (B : Matrix n n ℝ) :
    Matrix.SymmFrobenius n →L[ℝ] Matrix n n ℝ :=
  (((ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip B).comp
    (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) X.toMatrix⁻¹ X.toMatrix⁻¹)).comp
      (symmToMatCLM n)

private lemma invMulDerivCLM_apply (X : Matrix.SymmFrobenius n) (B : Matrix n n ℝ)
    (V : Matrix.SymmFrobenius n) :
    invMulDerivCLM X B V = -(X.toMatrix⁻¹ * V.toMatrix * X.toMatrix⁻¹ * B) := by
  change -(X.toMatrix⁻¹ * V.toMatrix * X.toMatrix⁻¹) * B = _; rw [Matrix.neg_mul]

private lemma hasFDerivAt_toMatrix_inv_mul {X : Matrix.SymmFrobenius n}
    (hX : X.toMatrix.PosDef) (B : Matrix n n ℝ) :
    HasFDerivAt (fun Y : Matrix.SymmFrobenius n ↦ Y.toMatrix⁻¹ * B) (invMulDerivCLM X B) X := by
  let u : (Matrix n n ℝ)ˣ :=
    Matrix.nonsingInvUnit X.toMatrix (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
  have hu_inv : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = X.toMatrix⁻¹ :=
    (Matrix.inv_eq_right_inv u.mul_inv).symm
  have hinv : HasFDerivAt (fun M : Matrix n n ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) X.toMatrix⁻¹ X.toMatrix⁻¹)
      X.toMatrix := by
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rwa [← funext Matrix.nonsing_inv_eq_ringInverse, hu_inv] at h0
  exact ((ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip B).hasFDerivAt.comp X
    (hinv.comp X (symmToMatCLM n).hasFDerivAt)

private lemma contDiffOn_psdLogBarrier {r : ℕ∞ω} :
    ContDiffOn ℝ r psdLogBarrier (interior (psdCone n : Set (Matrix.SymmFrobenius n))) := by
  have hdet : ContDiff ℝ r (fun X : Matrix.SymmFrobenius n ↦ X.toMatrix.det) :=
    Matrix.contDiff_det.comp (symmToMatCLM n).contDiff
  exact (hdet.contDiffOn.log fun X hX ↦ (mem_interior_psdCone_iff.mp hX).det_pos.ne').neg

/-- First Fréchet derivative of `ProperCone.psdLogBarrier` at a positive-definite symmetric matrix
`X`: `Df(X)[H] = -trace(X⁻¹ H)`. -/
theorem fderiv_psdLogBarrier {X : Matrix.SymmFrobenius n} (hX : X.toMatrix.PosDef)
    (H : Matrix.SymmFrobenius n) :
    fderiv ℝ psdLogBarrier X H = -(X.toMatrix⁻¹ * H.toMatrix).trace :=
  DFunLike.congr_fun
    ((Matrix.hasFDerivAt_log_det_of_posDef hX).fun_neg.comp X (symmToMatCLM n).hasFDerivAt).fderiv H

/-- Directional Hessian form of `ProperCone.psdLogBarrier` at a positive-definite symmetric matrix
`X`: `D²f(X)[H₁, H₂] = trace(X⁻¹ H₂ X⁻¹ H₁)`. -/
theorem hessianForm_psdLogBarrier {X : Matrix.SymmFrobenius n} (hX : X.toMatrix.PosDef)
    (H₁ H₂ : Matrix.SymmFrobenius n) :
    hessianForm psdLogBarrier X H₁ H₂ =
      (X.toMatrix⁻¹ * H₂.toMatrix * X.toMatrix⁻¹ * H₁.toMatrix).trace := by
  have heq : (fun Y ↦ fderiv ℝ psdLogBarrier Y H₁) =ᶠ[𝓝 X]
      fun Y : Matrix.SymmFrobenius n ↦ -(Y.toMatrix⁻¹ * H₁.toMatrix).trace := by
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_psdCone_iff.mpr hX)] with Y hY
    exact fderiv_psdLogBarrier (mem_interior_psdCone_iff.mp hY) H₁
  have hd_tr : HasFDerivAt (fun Y : Matrix.SymmFrobenius n ↦ -(Y.toMatrix⁻¹ * H₁.toMatrix).trace)
      (-((matTraceCLM n).comp (invMulDerivCLM X H₁.toMatrix))) X :=
    ((matTraceCLM n).hasFDerivAt.comp X (hasFDerivAt_toMatrix_inv_mul hX H₁.toMatrix)).fun_neg
  rw [hessianForm_def, heq.fderiv_eq, DFunLike.congr_fun hd_tr.fderiv H₂]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, invMulDerivCLM_apply, matTraceCLM_apply,
    Matrix.trace_neg, neg_neg]

/-- Quadratic Hessian form of `ProperCone.psdLogBarrier` at a positive-definite symmetric matrix
`X`: `D²f(X)[H, H] = trace(X⁻¹ H X⁻¹ H)`. -/
theorem hessianForm_psdLogBarrier_self {X : Matrix.SymmFrobenius n} (hX : X.toMatrix.PosDef)
    (H : Matrix.SymmFrobenius n) :
    hessianForm psdLogBarrier X H H =
      (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix).trace :=
  hessianForm_psdLogBarrier hX H H

/-- Cubic directional third derivative of `ProperCone.psdLogBarrier` at a positive-definite
symmetric matrix `X`: `D³f(X)[H, H, H] = -2 * trace(X⁻¹ H X⁻¹ H X⁻¹ H)`. -/
theorem thirdDerivForm_psdLogBarrier_self {X : Matrix.SymmFrobenius n} (hX : X.toMatrix.PosDef)
    (H : Matrix.SymmFrobenius n) :
    thirdDerivForm psdLogBarrier X H H H =
      -2 * (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix *
        X.toMatrix⁻¹ * H.toMatrix).trace := by
  let ϕ : Matrix.SymmFrobenius n → Matrix n n ℝ := fun Y ↦ Y.toMatrix⁻¹ * H.toMatrix
  have heq : (fun Y ↦ hessianForm psdLogBarrier Y H H) =ᶠ[𝓝 X]
      fun Y : Matrix.SymmFrobenius n ↦ (ϕ Y * ϕ Y).trace := by
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_psdCone_iff.mpr hX)] with Y hY
    rw [hessianForm_psdLogBarrier_self (mem_interior_psdCone_iff.mp hY) H]
    dsimp [ϕ]; rw [Matrix.mul_assoc]
  have hd_ϕ : HasFDerivAt ϕ (invMulDerivCLM X H.toMatrix) X :=
    hasFDerivAt_toMatrix_inv_mul hX H.toMatrix
  have hd_tr : HasFDerivAt (fun Y : Matrix.SymmFrobenius n ↦ (ϕ Y * ϕ Y).trace)
      ((matTraceCLM n).comp (ϕ X • invMulDerivCLM X H.toMatrix +
        MulOpposite.op (ϕ X) • invMulDerivCLM X H.toMatrix)) X :=
    (matTraceCLM n).hasFDerivAt.comp X (hd_ϕ.fun_mul' hd_ϕ)
  rw [thirdDerivForm_def, heq.fderiv_eq, DFunLike.congr_fun hd_tr.fderiv H]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, invMulDerivCLM_apply, matTraceCLM_apply,
    ϕ, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Matrix.mul_assoc]
  ring

end PsdOperatorCalc

private lemma trace_unitary_conj (U : Matrix.unitaryGroup n ℝ) (A : Matrix n n ℝ) :
    ((U : Matrix n n ℝ) * A * star (U : Matrix n n ℝ)).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self U, Matrix.one_mul]

private lemma psd_spectral_cubic_bound {X : Matrix.SymmFrobenius n} (hX : X.toMatrix.PosDef)
    (H : Matrix.SymmFrobenius n) :
    |-2 * (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix *
        X.toMatrix⁻¹ * H.toMatrix).trace| ≤
      2 * (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix).trace ^ ((3 : ℝ) / 2) := by
  open scoped MatrixOrder in
  let S : Matrix n n ℝ := CFC.sqrt X.toMatrix
  have hSS : S * S = X.toMatrix := CFC.sqrt_mul_sqrt_self X.toMatrix hX.posSemidef.nonneg
  have hS_herm : S.IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X.toMatrix)).isHermitian
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hX.det_pos.ne' (by rw [← hSS, Matrix.det_mul, h0, zero_mul])
  let R : Matrix n n ℝ := S⁻¹
  have hR_herm : R.IsHermitian := hS_herm.inv
  have hSR : S * R = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hXinv : X.toMatrix⁻¹ = R * R := Matrix.inv_eq_right_inv <| by
    calc X.toMatrix * (R * R) = S * (S * R) * R := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR, Matrix.mul_one, hSR]
  let M : Matrix n n ℝ := R * H.toMatrix * R
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hR_herm.eq, H.conjTranspose_toMatrix, ← Matrix.mul_assoc]
  have htr2 : (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix).trace = (M * M).trace := by
    calc (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix).trace
        = ((R * M) * (R * H.toMatrix)).trace := by simp only [hXinv, M, Matrix.mul_assoc]
      _ = ((R * H.toMatrix) * (R * M)).trace := Matrix.trace_mul_comm _ _
      _ = (M * M).trace := by simp only [M, Matrix.mul_assoc]
  have htr3 : (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix *
      X.toMatrix⁻¹ * H.toMatrix).trace = (M * M * M).trace := by
    calc (X.toMatrix⁻¹ * H.toMatrix * X.toMatrix⁻¹ * H.toMatrix *
            X.toMatrix⁻¹ * H.toMatrix).trace
        = ((R * (M * M)) * (R * H.toMatrix)).trace := by simp only [hXinv, M, Matrix.mul_assoc]
      _ = ((R * H.toMatrix) * (R * (M * M))).trace := Matrix.trace_mul_comm _ _
      _ = (M * M * M).trace := by simp only [M, Matrix.mul_assoc]
  let lam : n → ℝ := hM.eigenvalues
  let U : Matrix.unitaryGroup n ℝ := hM.eigenvectorUnitary
  let D : Matrix n n ℝ := Matrix.diagonal lam
  have hU_star : star (U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
  have hspec : M = (U : Matrix n n ℝ) * D * star (U : Matrix n n ℝ) := by
    simpa [U, D, lam, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hsq : M * M = (U : Matrix n n ℝ) * (D * D) * star (U : Matrix n n ℝ) := by
    calc M * M = ((U : Matrix n n ℝ) * D * star (U : Matrix n n ℝ)) *
          ((U : Matrix n n ℝ) * D * star (U : Matrix n n ℝ)) := by rw [hspec]
      _ = (U : Matrix n n ℝ) * (D * (star (U : Matrix n n ℝ) * (U : Matrix n n ℝ)) * D) *
          star (U : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℝ) * (D * D) * star (U : Matrix n n ℝ) := by rw [hU_star, Matrix.mul_one]
  have hM2_eig : (M * M).trace = ∑ k : n, lam k ^ 2 := by
    rw [hsq, trace_unitary_conj]; simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  have hM3_eig : (M * M * M).trace = ∑ k : n, lam k ^ 3 := by
    have hcube : M * M * M = (U : Matrix n n ℝ) * (D * D * D) * star (U : Matrix n n ℝ) := by
      calc M * M * M
          = ((U : Matrix n n ℝ) * (D * D) * star (U : Matrix n n ℝ)) *
              ((U : Matrix n n ℝ) * D * star (U : Matrix n n ℝ)) := by rw [hsq, hspec]
        _ = (U : Matrix n n ℝ) * (D * D * (star (U : Matrix n n ℝ) * (U : Matrix n n ℝ)) * D) *
              star (U : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℝ) * (D * D * D) * star (U : Matrix n n ℝ) := by
              rw [hU_star, Matrix.mul_one]
    rw [hcube, trace_unitary_conj]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htr2, htr3, hM2_eig, hM3_eig]
  let S₂ : ℝ := ∑ k : n, lam k ^ 2
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun k _ ↦ sq_nonneg (lam k)
  have hrpow : S₂ ^ ((3 : ℝ) / 2) = S₂ * Real.sqrt S₂ := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hS₂_nn zero_le_one (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have hlam_le : ∀ k : n, |lam k| ≤ Real.sqrt S₂ := fun k ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ k))
  have hsum_cube : |∑ k : n, lam k ^ 3| ≤ S₂ * Real.sqrt S₂ :=
    calc |∑ k : n, lam k ^ 3|
        ≤ ∑ k : n, |lam k ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : n, lam k ^ 2 * |lam k| := Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_pow, show |lam k| ^ 3 = |lam k| ^ 2 * |lam k| by ring, sq_abs]
      _ ≤ ∑ k : n, lam k ^ 2 * Real.sqrt S₂ :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlam_le k) (sq_nonneg _)
      _ = S₂ * Real.sqrt S₂ := (Finset.sum_mul _ _ _).symm
  calc |-2 * ∑ k : n, lam k ^ 3|
      = 2 * |∑ k : n, lam k ^ 3| := by rw [abs_mul, abs_neg, abs_of_pos two_pos]
    _ ≤ 2 * (S₂ * Real.sqrt S₂) := by gcongr
    _ = 2 * S₂ ^ ((3 : ℝ) / 2) := by rw [hrpow]

/-- `ProperCone.psdLogBarrier` is closed self-concordant on `interior (psdCone n)` for every
finite index type `n`. -/
theorem isClosedSelfConcordantOn_psdLogBarrier :
    IsClosedSelfConcordantOn psdLogBarrier
      (interior (psdCone n : Set (Matrix.SymmFrobenius n))) := by
  let U : Set (Matrix.SymmFrobenius n) := interior (psdCone n : Set (Matrix.SymmFrobenius n))
  have hconv_on : ConvexOn ℝ U psdLogBarrier := by
    have hpre : U = Matrix.SymmFrobenius.toMatrix ⁻¹' {A : Matrix n n ℝ | A.PosDef} := by
      ext X; exact mem_interior_psdCone_iff
    rw [hpre]
    exact Matrix.convexOn_neg_log_det_posDef.comp_linearMap Matrix.SymmFrobenius.toMatrix
  have hsc : IsSelfConcordantOn psdLogBarrier U := by
    refine ⟨isOpen_interior, convex_interior (psdCone n), hconv_on, contDiffOn_psdLogBarrier,
      fun X hX H ↦ ?_⟩
    have hXpd : X.toMatrix.PosDef := mem_interior_psdCone_iff.mp hX
    rw [thirdDerivForm_psdLogBarrier_self hXpd H, hessianForm_psdLogBarrier_self hXpd H]
    exact psd_spectral_cubic_bound hXpd H
  refine ⟨hsc, fun X₀ hX₀ ↦ ?_⟩
  have hnot_pd : ¬ X₀.toMatrix.PosDef := fun hpd ↦
    hX₀.2 (by simpa [U, isOpen_interior.interior_eq] using mem_interior_psdCone_iff.mpr hpd)
  have htend_mat : Tendsto (fun Y : Matrix.SymmFrobenius n ↦ Y.toMatrix) (𝓝[U] X₀)
      (𝓝 X₀.toMatrix) :=
    (Matrix.SymmFrobenius.continuous_toMatrix.tendsto X₀).mono_left nhdsWithin_le_nhds
  have hev_pd : ∀ᶠ Y : Matrix.SymmFrobenius n in 𝓝[U] X₀, Y.toMatrix.PosDef :=
    eventually_mem_nhdsWithin.mono fun _ hY ↦ mem_interior_psdCone_iff.mp hY
  exact Matrix.tendsto_neg_log_det_atTop_of_not_posDef htend_mat hev_pd hnot_pd

/-- On any finite nonempty index type `n`, `ProperCone.psdLogBarrier` is a
`(Fintype.card n)`-canonical barrier for `ProperCone.psdCone n`. -/
theorem isCanonicalBarrier_psdLogBarrier [Nonempty n] :
    (psdCone n).IsCanonicalBarrier (Fintype.card n : ℝ) psdLogBarrier := by
  refine ⟨Nat.cast_pos.mpr Fintype.card_pos, isSolid_psdCone n,
    isClosedSelfConcordantOn_psdLogBarrier, fun X hX t ht ↦ ?_⟩
  have hXpd : X.toMatrix.PosDef := mem_interior_psdCone_iff.mp hX
  rw [psdLogBarrier_def, psdLogBarrier_def, LinearMap.map_smul, Matrix.det_smul,
    Real.log_mul (pow_ne_zero _ ht.ne') hXpd.det_pos.ne', Real.log_pow]
  ring

end PsdLogBarrier

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive `Fin 2` orthant witness: `orthantLogBarrier` is a `2`-canonical barrier for
`ProperCone.nonnegOrthant (Fin 2)`. -/
theorem isCanonicalBarrier_orthantLogBarrier_fin_two :
    (nonnegOrthant (Fin 2)).IsCanonicalBarrier 2 orthantLogBarrier := by
  simpa using isCanonicalBarrier_orthantLogBarrier (ι := Fin 2)

/-- Positive `Fin 2` semidefinite witness: `psdLogBarrier` is a `2`-canonical barrier for
`ProperCone.psdCone (Fin 2)`. -/
theorem isCanonicalBarrier_psdLogBarrier_fin_two :
    (psdCone (Fin 2)).IsCanonicalBarrier 2 psdLogBarrier := by
  simpa using isCanonicalBarrier_psdLogBarrier (n := Fin 2)

/-- Negative `Fin 2` parameter witness: `orthantLogBarrier` is not a `1`-canonical barrier for
`ProperCone.nonnegOrthant (Fin 2)` because its canonical parameter is uniquely `2`. -/
theorem not_isCanonicalBarrier_orthantLogBarrier_one :
    ¬ (nonnegOrthant (Fin 2)).IsCanonicalBarrier 1 orthantLogBarrier := fun h1 ↦ by
  have h12 : (1 : ℝ) = 2 := h1.nu_unique isCanonicalBarrier_orthantLogBarrier_fin_two
  norm_num at h12

/-- Negative witness on the total cone `⊤`: no function can be a canonical barrier for
`(⊤ : ProperCone ℝ E)` because `0 ∈ interior ⊤`. -/
theorem not_isCanonicalBarrier_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) (f : E → ℝ) : ¬ (⊤ : ProperCone ℝ E).IsCanonicalBarrier ν f := fun hf ↦
  hf.zero_notMem_interior (by simp [ClosedSubmodule.coe_top])

/-- Negative witness on the zero cone `⊥` in any nontrivial real normed space: no function can be a
canonical barrier for `(⊥ : ProperCone ℝ E)` because `⊥` has empty interior. -/
theorem not_isCanonicalBarrier_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (ν : ℝ) (f : E → ℝ) :
    ¬ (⊥ : ProperCone ℝ E).IsCanonicalBarrier ν f := fun hf ↦
  not_isSolid_bot hf.isSolid

/-- Positive non-vacuity witness on every nontrivial real normed space `E`: pulling back the scalar
logarithmic barrier along a nonzero Hahn–Banach functional produces a `1`-canonical barrier on a
half-space cone in `E`. -/
theorem exists_isCanonicalBarrier_of_nontrivial (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (K : ProperCone ℝ E) (f : E → ℝ), K.IsCanonicalBarrier 1 f := by
  have hray_int : interior ((ProperCone.positive ℝ ℝ : ProperCone ℝ ℝ) : Set ℝ) = Ioi (0 : ℝ) := by
    have hcoe : ((ProperCone.positive ℝ ℝ : ProperCone ℝ ℝ) : Set ℝ) = Ici (0 : ℝ) := by
      ext t; exact mem_positive
    rw [hcoe, interior_Ici]
  have hray_cb : (ProperCone.positive ℝ ℝ).IsCanonicalBarrier 1 (fun t : ℝ ↦ -Real.log t) := by
    refine ⟨zero_lt_one, ?_, hray_int.symm ▸ isClosedSelfConcordantOn_neg_log, fun t ht s hs ↦ ?_⟩
    · rw [isSolid_iff, hray_int]; exact ⟨1, zero_lt_one⟩
    · rw [hray_int, mem_Ioi] at ht
      change -Real.log (s * t) = -Real.log t - 1 * Real.log s
      rw [Real.log_mul hs.ne' ht.ne']; ring
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨φ, _, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hφ_ne : (φ ⁻¹' interior ((ProperCone.positive ℝ ℝ : ProperCone ℝ ℝ) : Set ℝ)).Nonempty := by
    rw [hray_int]; exact ⟨v, by change 0 < φ v; rw [hφv]; exact norm_pos_iff.mpr hv⟩
  exact ⟨(ProperCone.positive ℝ ℝ).comap φ, (fun t : ℝ ↦ -Real.log t) ∘ φ,
    hray_cb.comp_continuousLinearMap hφ_ne⟩

end Witnesses

end ProperCone
