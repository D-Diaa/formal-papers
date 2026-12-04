/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormFrameCoord
public import PaperLib.Geometry.IndexTheory.GaussianDecay
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Global Heat Parametrix for Middle-Degree Differential Forms

Constructs the global Minakshisundaram–Pleijel heat parametrix `parametrix C N` of arbitrary
order `N` on a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `4 * k`,
defines its exact heat remainder `parametrixRemainder C N`, establishes global `C^∞` smoothness,
and proves the exact diagonal Hirzebruch trace expansion `tr(⋆ k_N(t, x, x)) = L(x) + O(t)`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (NormalFramePatch exists_normalFramePatch)

section ManifoldCoverAndParametrix

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-! ### 3. Finite normal frame cover and global heat parametrix -/

/-- A finite normal coordinate cover of a compact oriented `4k`-manifold, equipped with a
subordinate smooth partition of unity and smooth radial cutoff functions on each normal ball. -/
structure NormalFrameCover {k : ℕ} (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))) where
  /-- Number of normal frame patches in the finite cover. -/
  numPatches : ℕ
  /-- The finite family of normal coordinate patches covering `M`. -/
  patch : Fin numPatches → NormalFramePatch hdim o
  /-- Smooth partition of unity on `M` subordinate to the base sets `(patch i).baseSet`. -/
  pou : SmoothPartitionOfUnity (Fin numPatches) 𝓘(ℝ, E) M Set.univ
  /-- Each partition-of-unity function has topological support inside `(patch i).baseSet`. -/
  subordinate : pou.IsSubordinate fun i ↦ (patch i).baseSet
  /-- Smooth radial cutoff on `ℝ^{4k}` equal to `1` on `closedBall 0 (r_i / 3)` and `0` outside
  `ball 0 (2 * r_i / 3)`. -/
  cutoff : ∀ _i : Fin numPatches, ContDiffBump (0 : EuclideanSpace ℝ (Fin (4 * k)))
  cutoff_rIn : ∀ i, (cutoff i).rIn = (patch i).radius / 3
  cutoff_rOut : ∀ i, (cutoff i).rOut = 2 * (patch i).radius / 3

/-- Every compact oriented smooth Riemannian `4k`-manifold (`1 ≤ k`) admits a
`NormalFrameCover`. -/
theorem exists_normalFrameCover [CompactSpace M] (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))) :
    Nonempty (NormalFrameCover hdim o) := by
  choose P hP_center using fun x : M ↦ exists_normalFramePatch (by omega) hdim o x
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, (P x).baseSet := fun x _ ↦ by
    have hx : (P x).center ∈ (P x).baseSet := (P x).center_mem_baseSet
    rw [hP_center x] at hx
    exact Set.mem_iUnion.mpr ⟨x, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (P x).baseSet)
    (fun x ↦ (P x).isOpen_baseSet) hcov
  let e : s ≃ Fin s.card := s.equivFin
  let patch : Fin s.card → NormalFramePatch hdim o := fun i ↦ P (e.symm i).1
  have hcov' : (Set.univ : Set M) ⊆ ⋃ i : Fin s.card, (patch i).baseSet := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
    simpa [patch] using hxy
  obtain ⟨pou, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := Fin s.card)
    (I := 𝓘(ℝ, E)) (M := M) isClosed_univ (fun i ↦ (patch i).baseSet)
    (fun i ↦ (patch i).isOpen_baseSet) hcov'
  let cutoff : ∀ i : Fin s.card, ContDiffBump (0 : EuclideanSpace ℝ (Fin (4 * k))) := fun i ↦
    ⟨(patch i).radius / 3, 2 * (patch i).radius / 3,
      by linarith [(patch i).radius_pos], by linarith [(patch i).radius_pos]⟩
  exact ⟨⟨s.card, patch, pou, hsub, cutoff, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

namespace NormalFrameCover

variable (C : NormalFrameCover hdim o)

theorem tsupport_subset_baseSet (i : Fin C.numPatches) :
    tsupport (C.pou i) ⊆ (C.patch i).baseSet :=
  C.subordinate i

theorem support_subset_baseSet (i : Fin C.numPatches) :
    Function.support (C.pou i) ⊆ (C.patch i).baseSet :=
  (subset_tsupport _).trans (C.tsupport_subset_baseSet i)

theorem exists_mem_support (x : M) :
    ∃ i : Fin C.numPatches, x ∈ Function.support (C.pou i) := by
  by_contra h
  push Not at h
  have hzero : ∑ i : Fin C.numPatches, C.pou i x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi := h i
      simpa [Function.mem_support] using hi
  have hone : ∑ i : Fin C.numPatches, C.pou i x = 1 := by
    have hsum := C.pou.sum_eq_one (Set.mem_univ x)
    simpa [finsum_eq_sum_of_fintype] using hsum
  linarith

@[simp]
theorem sum_pou_eq_one (x : M) : ∑ i : Fin C.numPatches, C.pou i x = 1 := by
  have hsum := C.pou.sum_eq_one (Set.mem_univ x)
  simpa [finsum_eq_sum_of_fintype] using hsum

theorem isCompact_tsupport [CompactSpace M] (i : Fin C.numPatches) :
    IsCompact (tsupport (C.pou i)) :=
  (isClosed_tsupport _).isCompact

/-- Compact subset of `(C.patch i).paramDom` supporting the `i`-th parametrix term. -/
def paramCoordSupport (i : Fin C.numPatches) :
    Set (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
  ((C.patch i).chartToV '' tsupport (C.pou i)) ×ˢ
    Metric.closedBall 0 (2 * (C.patch i).radius / 3)

/-- Compact subset of `M × M` supporting `(x, y) ↦ parametrixTerm C i N t x y`. -/
def paramSupport (i : Fin C.numPatches) : Set (M × M) :=
  (fun p ↦ ((C.patch i).expMap p, (C.patch i).chartFromV p.1)) '' C.paramCoordSupport i

theorem paramCoordSupport_subset_paramDom (i : Fin C.numPatches) :
    C.paramCoordSupport i ⊆ (C.patch i).paramDom := by
  rintro ⟨u, ξ⟩ ⟨⟨y, hy, rfl⟩, hξ⟩
  refine ⟨(C.patch i).chartToV_mem_baseCoord (C.tsupport_subset_baseSet i hy), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  rw [Metric.mem_ball, dist_zero_right]
  linarith [(C.patch i).radius_pos]

theorem isCompact_paramCoordSupport [CompactSpace M] (i : Fin C.numPatches) :
    IsCompact (C.paramCoordSupport i) := by
  have hcont : ContinuousOn (C.patch i).chartToV (tsupport (C.pou i)) :=
    ((C.patch i).contMDiffOn_chartToV.continuousOn).mono
      ((C.tsupport_subset_baseSet i).trans (C.patch i).baseSet_subset_frameSet)
  exact ((C.isCompact_tsupport i).image_of_continuousOn hcont).prod (isCompact_closedBall _ _)

theorem isCompact_paramSupport [CompactSpace M] (i : Fin C.numPatches) :
    IsCompact (C.paramSupport i) := by
  have h1 : ContinuousOn (C.patch i).expMap (C.paramCoordSupport i) :=
    (C.patch i).contMDiffOn_expMap.continuousOn.mono (C.paramCoordSupport_subset_paramDom i)
  have h2 : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        (C.patch i).chartFromV p.1) (C.paramCoordSupport i) :=
    ((C.patch i).contMDiffOn_chartFromV.continuousOn.comp continuousOn_fst
      fun p hp ↦ (C.paramCoordSupport_subset_paramDom i hp).1)
  exact (C.isCompact_paramCoordSupport i).image_of_continuousOn (h1.prodMk h2)

theorem isClosed_paramSupport [CompactSpace M] (i : Fin C.numPatches) :
    IsClosed (C.paramSupport i) :=
  (C.isCompact_paramSupport i).isClosed

theorem paramSupport_subset_swap_dom (i : Fin C.numPatches) {x y : M}
    (h : (x, y) ∈ C.paramSupport i) : (y, x) ∈ (C.patch i).dom := by
  rcases h with ⟨p, hp, hEq⟩
  have hpd := C.paramCoordSupport_subset_paramDom i hp
  have hpdom := (C.patch i).pair_expMap_mem_dom hpd
  have hEq' : (C.patch i).chartFromV p.1 = y ∧ (C.patch i).expMap p = x := by
    cases hEq; exact ⟨rfl, rfl⟩
  rw [← hEq'.1, ← hEq'.2]; exact hpdom

theorem snd_mem_tsupport_of_mem_paramSupport (i : Fin C.numPatches) {x y : M}
    (h : (x, y) ∈ C.paramSupport i) : y ∈ tsupport (C.pou i) := by
  rcases h with ⟨p, ⟨⟨y', hy', hy'Eq⟩, _⟩, hEq⟩
  have hyy' : (C.patch i).chartFromV p.1 = y := congrArg Prod.snd hEq
  rw [← hy'Eq, (C.patch i).chartFromV_chartToV
    ((C.patch i).baseSet_subset_frameSet (C.tsupport_subset_baseSet i hy'))] at hyy'
  rwa [← hyy']

theorem mem_paramSupport_of_ne_zero (i : Fin C.numPatches) {x y : M}
    (hdom : (y, x) ∈ (C.patch i).dom)
    (hy : y ∈ tsupport (C.pou i))
    (hξ : ‖(C.patch i).logMap (y, x)‖ ≤ 2 * (C.patch i).radius / 3) :
    (x, y) ∈ C.paramSupport i := by
  let P := C.patch i
  have hyb : y ∈ P.baseSet := ((P.mem_dom_iff (y, x)).mp hdom).1
  refine ⟨(P.chartToV y, P.logMap (y, x)), ⟨⟨y, hy, rfl⟩, ?_⟩, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hξ
  · ext
    · rcases ((P.mem_dom_iff (y, x)).mp hdom).2 with ⟨v, hv, hxv⟩
      change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
      dsimp only
      rw [← hxv, P.logMap_eq y hyb v hv, frameOrthonormalBasis_eq_frameBasisAt P,
        P.expMap_eq_riemannianExp hyb, LinearIsometryEquiv.symm_apply_apply]
    · exact P.chartFromV_chartToV (P.baseSet_subset_frameSet hyb)

theorem cutoff_eq_zero_of_not_mem_paramSupport (i : Fin C.numPatches) {x y : M}
    (hnot : (x, y) ∉ C.paramSupport i) (hdom : (y, x) ∈ (C.patch i).dom) :
    C.pou i y * C.cutoff i ((C.patch i).logMap (y, x)) = 0 := by
  by_cases hy : y ∈ tsupport (C.pou i)
  · have hgt : 2 * (C.patch i).radius / 3 < ‖(C.patch i).logMap (y, x)‖ := by
      by_contra hle; push Not at hle
      exact hnot (C.mem_paramSupport_of_ne_zero i hdom hy hle)
    have hzero : C.cutoff i ((C.patch i).logMap (y, x)) = 0 :=
      (C.cutoff i).zero_of_le_dist (by rw [C.cutoff_rOut i, dist_zero_right]; exact hgt.le)
    rw [hzero, mul_zero]
  · have hzero : C.pou i y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [hzero, zero_mul]

end NormalFrameCover

/-- Local polynomial-in-`t` transport sum cut off radially by `C.cutoff i`:
`χ_i(ξ) • ∑_{m=0}^N t^m Ψ_m(u, ξ)`. -/
def localParametrixPoly (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  C.cutoff i p.2 • ∑ m ∈ Finset.range (N + 1),
    (t ^ m) • (C.patch i).transportCoeffCoord m p

/-- Full local endomorphism in the `(C.patch i).frame` bases at `(x, y)` for the `i`-th
parametrix term. -/
def localParametrixFrameEnd (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  let P := C.patch i
  (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t p.2 *
      (Real.sqrt (P.jacobianCoord p))⁻¹) •
    ((extMatrixAction (4 * k) (P.radialMat p)).comp (localParametrixPoly C i N t p))

/-- The `i`-th local piece of the order-`N` heat parametrix for middle-degree `2k`-forms. -/
def parametrixTerm (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (x y : M) : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  @dite _ ((y, x) ∈ (C.patch i).dom) (Classical.propDecidable _)
    (fun h ↦
      let P := C.patch i
      let hy : y ∈ P.baseSet := ((P.mem_dom_iff (y, x)).mp h).1
      let hx : x ∈ P.frameSet := P.snd_mem_frameSet_of_mem_dom h
      (C.pou i y) • extEndToFormKernel (P.frameBasisAt hx)
        (P.frameBasisAt (P.baseSet_subset_frameSet hy)) (2 * k)
        (localParametrixFrameEnd C i N t (P.chartToV y, P.logMap (y, x))))
    (fun _ ↦ 0)

/-- The global order-`N` Minakshisundaram–Pleijel heat parametrix on `2k`-forms. -/
def parametrix (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (x y : M) :
    FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  ∑ i : Fin C.numPatches, parametrixTerm C i N t x y

theorem localParametrixPoly_def (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    localParametrixPoly C i N t p =
      C.cutoff i p.2 • ∑ m ∈ Finset.range (N + 1),
        (t ^ m) • (C.patch i).transportCoeffCoord m p := by
  rfl

theorem localParametrixFrameEnd_def (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    localParametrixFrameEnd C i N t p =
      (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t p.2 *
          (Real.sqrt ((C.patch i).jacobianCoord p))⁻¹) •
        ((extMatrixAction (4 * k) ((C.patch i).radialMat p)).comp
          (localParametrixPoly C i N t p)) := by
  rfl

theorem parametrixTerm_of_mem_dom (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) {x y : M} (h : (y, x) ∈ (C.patch i).dom) :
    parametrixTerm C i N t x y =
      (C.pou i y) • extEndToFormKernel
        ((C.patch i).frameBasisAt ((C.patch i).snd_mem_frameSet_of_mem_dom h))
        ((C.patch i).frameBasisAt ((C.patch i).baseSet_subset_frameSet
          (((C.patch i).mem_dom_iff (y, x)).mp h).1)) (2 * k)
        (localParametrixFrameEnd C i N t
          ((C.patch i).chartToV y, (C.patch i).logMap (y, x))) := by
  classical
  unfold parametrixTerm; split_ifs; rfl

theorem parametrix_def (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (x y : M) :
    parametrix C N t x y = ∑ i : Fin C.numPatches, parametrixTerm C i N t x y := by
  rfl

theorem parametrixTerm_eq_zero_of_not_mem_paramSupport (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) {x y : M} (hnot : (x, y) ∉ C.paramSupport i) :
    parametrixTerm C i N t x y = 0 := by
  classical
  unfold parametrixTerm
  split_ifs with hdom
  · have hcz := C.cutoff_eq_zero_of_not_mem_paramSupport i hnot hdom
    rcases mul_eq_zero.mp hcz with h1 | h2
    · simp [h1]
    · simp [localParametrixFrameEnd, localParametrixPoly, h2]
  · rfl

theorem localParametrixPoly_eq_transportCoeff (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) {y : M} (hy : y ∈ (C.patch i).baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 (C.patch i).radius) :
    let P := C.patch i
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    localParametrixPoly C i N t (P.chartToV y, ξ) =
      C.cutoff i ξ • ∑ m ∈ Finset.range (N + 1),
        (t ^ m) • transportCoeff h e_y m (e_y.repr.symm ξ) := by
  intro P h e_y
  unfold localParametrixPoly
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [P.transportCoeffCoord_eq m hy hξ]

theorem parametrixTerm_eq_radial (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) {x y : M} (hdom : (y, x) ∈ (C.patch i).dom) :
    let P := C.patch i
    let hy : y ∈ P.baseSet := ((P.mem_dom_iff (y, x)).mp hdom).1
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    let U := Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius
    let hF := P.isLocalFrameOn_radialParallelFrame hy
    let horth := fun z (hz : z ∈ riemannianExp 𝓘(ℝ, E) M y '' U) ↦
      orthonormal_radialParallelFrame h e_y hz
    let e_rad := frameOrthonormalBasis hF horth ((P.mem_dom_iff (y, x)).mp hdom).2
    parametrixTerm C i N t x y =
      (C.pou i y * normalHeatGaussian k y U t x * normalVolInvSqrt y U e_y x) •
        extEndToFormKernel e_rad e_y (2 * k)
          (C.cutoff i (P.logMap (y, x)) • ∑ m ∈ Finset.range (N + 1),
            (t ^ m) • transportCoeff h e_y m (riemannianLog 𝓘(ℝ, E) M y U x)) := by
  classical
  intro P hy h e_y U hF horth e_rad
  rcases ((P.mem_dom_iff (y, x)).mp hdom).2 with ⟨v, hv, hxv⟩
  change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
  let ξ := e_y.repr v
  have hξ : ξ ∈ Metric.ball 0 P.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [U, Metric.mem_ball, dist_zero_right] using hv
  have hlog : P.logMap (y, x) = ξ := by
    rw [← hxv, P.logMap_eq y hy v hv, frameOrthonormalBasis_eq_frameBasisAt P]
  have hrlog : riemannianLog 𝓘(ℝ, E) M y U x = v := by
    rw [← hxv]; exact h.riemannianLog_riemannianExp hv
  have hdist : normalDistSq y U x = ‖ξ‖ ^ 2 := by
    have hnv : ‖ξ‖ = ‖v‖ := LinearIsometryEquiv.norm_map e_y.repr v
    rw [normalDistSq_def, hrlog, hnv]
  have hgauss : ((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ =
      normalHeatGaussian k y U t x := by
    rw [normalHeatGaussian_def, scaledGaussian_eq_exp (4 * k) ht ξ, hdist]
  have hjac : P.jacobianCoord (P.chartToV y, ξ) = normalVolDensity y U e_y x := by
    rw [P.jacobianCoord_eq hy hξ, normalVolDensity_def, hrlog,
      LinearIsometryEquiv.symm_apply_apply]
  have hvol : (Real.sqrt (P.jacobianCoord (P.chartToV y, ξ)))⁻¹ =
      normalVolInvSqrt y U e_y x := by
    rw [hjac, normalVolInvSqrt_def]
  have hmat : P.radialMat (P.chartToV y, ξ) =
      fun b a ↦ ⟪P.frameBasisAt (P.snd_mem_frameSet_of_mem_dom hdom) b, e_rad a⟫_ℝ := by
    funext b a
    have hm := P.radialMat_eq y hy ξ hξ b a
    dsimp only at hm
    change P.radialMat (P.chartToV y, ξ) b a = _ at hm
    rw [frameOrthonormalBasis_eq_frameBasisAt P] at hm
    have hrepr : e_y.repr.symm ξ = v := LinearIsometryEquiv.symm_apply_apply e_y.repr v
    rw [hrepr, hxv] at hm
    simpa only [NormalFramePatch.frameBasisAt_apply, e_rad, frameOrthonormalBasis_apply] using hm
  unfold parametrixTerm
  split_ifs
  change (C.pou i y) • extEndToFormKernel (P.frameBasisAt (P.snd_mem_frameSet_of_mem_dom hdom))
      e_y (2 * k) (localParametrixFrameEnd C i N t (P.chartToV y, P.logMap (y, x))) = _
  rw [localParametrixFrameEnd, hlog, hgauss, hvol, hmat, extEndToFormKernel_smul, smul_smul,
    ← mul_assoc]
  have hpoly : localParametrixPoly C i N t (P.chartToV y, ξ) =
      C.cutoff i ξ • ∑ m ∈ Finset.range (N + 1), (t ^ m) • transportCoeff h e_y m v := by
    have hp := localParametrixPoly_eq_transportCoeff C i N t hy hξ
    change localParametrixPoly C i N t (P.chartToV y, ξ) =
      C.cutoff i ξ • ∑ m ∈ Finset.range (N + 1),
        (t ^ m) • transportCoeff h e_y m (e_y.repr.symm ξ) at hp
    simpa only [ξ, LinearIsometryEquiv.symm_apply_apply] using hp
  rw [hpoly, hrlog]
  exact congrArg ((C.pou i y * normalHeatGaussian k y U t x * normalVolInvSqrt y U e_y x) • ·)
    (extEndToFormKernel_eq_extMatrixAction_left e_rad
      (P.frameBasisAt (P.snd_mem_frameSet_of_mem_dom hdom)) e_y (2 * k) _).symm

theorem parametrixTerm_diag (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    parametrixTerm C i N t x x =
      @dite _ (x ∈ (C.patch i).baseSet) (Classical.propDecidable _)
        (fun hx ↦
          let P := C.patch i
          let h := P.normalDomain x hx
          let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
          (C.pou i x * ((4 * Real.pi * t) ^ (2 * k))⁻¹) •
            ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x m 0))
        (fun _ ↦ 0) := by
  classical
  have _ := ht
  split_ifs with hx
  · let P := C.patch i
    let h := P.normalDomain x hx
    let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
    have hdom : (x, x) ∈ P.dom := by
      rw [P.mem_dom_iff]
      exact ⟨hx, 0, Metric.mem_ball_self P.radius_pos, riemannianExp_zero x⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin (4 * k))) ∈ Metric.ball 0 P.radius :=
      Metric.mem_ball_self P.radius_pos
    have hcut : C.cutoff i 0 = 1 :=
      (C.cutoff i).one_of_mem_closedBall (Metric.mem_closedBall_self (C.cutoff i).rIn_pos.le)
    have hrad : P.radialMat (P.chartToV x, 0) = fun b a ↦ if b = a then 1 else 0 := by
      funext b a
      have hm := P.radialMat_eq x hx 0 h0 b a
      dsimp only at hm
      change P.radialMat (P.chartToV x, 0) b a = _ at hm
      rw [frameOrthonormalBasis_eq_frameBasisAt P] at hm
      let q0 := riemannianExp 𝓘(ℝ, E) M x (e_x.repr.symm 0)
      change P.radialMat (P.chartToV x, 0) b a =
        ⟪P.frame b q0, radialParallelFrame h e_x a q0⟫_ℝ at hm
      have hq0 : q0 = x := by simp only [q0, map_zero, riemannianExp_zero]
      rw [hq0, radialParallelFrame_self] at hm
      rw [hm, ← NormalFramePatch.frameBasisAt_apply P (P.baseSet_subset_frameSet hx) b]
      exact orthonormal_iff_ite.mp e_x.orthonormal b a
    unfold parametrixTerm
    split_ifs with hdom'
    · change (C.pou i x) • extEndToFormKernel e_x e_x (2 * k)
        (localParametrixFrameEnd C i N t (P.chartToV x, P.logMap (x, x))) = _
      have hpoly : localParametrixPoly C i N t (P.chartToV x, 0) =
          ∑ m ∈ Finset.range (N + 1), (t ^ m) • transportCoeff h e_x m 0 := by
        have hp := localParametrixPoly_eq_transportCoeff C i N t hx h0
        change localParametrixPoly C i N t (P.chartToV x, 0) =
          C.cutoff i 0 • ∑ m ∈ Finset.range (N + 1),
            (t ^ m) • transportCoeff h e_x m (e_x.repr.symm 0) at hp
        rwa [hcut, one_smul, map_zero] at hp
      rw [localParametrixFrameEnd, P.logMap_self hx, scaledGaussian_zero, P.jacobianCoord_zero hx,
        Real.sqrt_one, inv_one, mul_one, mul_one, hrad, extMatrixAction_one,
        ContinuousLinearMap.id_comp, hpoly, extEndToFormKernel_smul, smul_smul]
      congr 1; ext α v
      simp only [extEndToFormKernel_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, map_sum, map_smul,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
      rfl
    · exact False.elim (hdom' hdom)
  · unfold parametrixTerm
    exact dite_eq_right_iff.mpr fun hdom ↦
      False.elim (hx ((C.patch i).mem_dom_iff (x, x) |>.mp hdom).1)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem formKernelTrace_comp_sum {ι : Type*} (s : Finset ι) (x : M)
    (B : FormKernelFiber 𝓘(ℝ, E) (2 * k) x x)
    (f : ι → FormKernelFiber 𝓘(ℝ, E) (2 * k) x x) :
    formKernelTrace (B.comp (∑ i ∈ s, f i)) = ∑ i ∈ s, formKernelTrace (B.comp (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : B.comp (0 : FormKernelFiber 𝓘(ℝ, E) (2 * k) x x) = 0 := by ext α v; simp
    simp only [Finset.sum_empty, h0, formKernelTrace_zero]
  | insert a s ha ih =>
    have hadd : B.comp (f a + ∑ i ∈ s, f i) = B.comp (f a) + B.comp (∑ i ∈ s, f i) := by
      ext α v; simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, formKernelTrace_add, ih]

omit [T2Space M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem formKernelTrace_hodgeStar_extEnd (x : M)
    (e_x : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (T : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :
    formKernelTrace
        ((formHodgeStarCLMFormKernelOps o x).comp (extEndToFormKernel e_x e_x (2 * k) T)) =
      let _ := o.fact_finrank_tangentSpace x
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ)
        (((o.orientationAt x).formHodgeStar
            (by rw [(o.fact_finrank_tangentSpace x).out]; omega)).toLinearMap.comp
          ((extToForm e_x (2 * k)).comp (T.toLinearMap.comp (formToExt e_x (2 * k))))) := by
  classical
  rw [formKernelTrace_def]
  congr 1
  ext α v
  let β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k) := fun z ↦
    if hz : z = x then hz ▸ extToForm e_x (2 * k) (T (formToExt e_x (2 * k) α)) else 0
  have hβx : β x = extToForm e_x (2 * k) (T (formToExt e_x (2 * k) α)) := by
    simp [β]
  change formHodgeStarCLMFormKernelOps o x (extEndToFormKernel e_x e_x (2 * k) T α) v = _
  rw [extEndToFormKernel_apply, ← hβx, formHodgeStarCLM_apply_form_kernel_ops,
    RoughForm.hodgeStar_apply, hβx]
  rfl

/-- Exact trace of `⋆ ∘ parametrix C N t x x` at any point `x : M` for `2 * k ≤ N`:
all `m < 2 * k` terms vanish, the `m = 2 * k` term equals `hirzebruchLDensity`, and
the remaining `m > 2 * k` terms carry positive powers of `t`. -/
theorem formKernelTrace_hodgeStar_parametrix_diag (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k ≤ N) {t : ℝ} (ht : 0 < t) (x : M) :
    formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N t x x)) =
      hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x +
        ∑ i : Fin C.numPatches,
          @dite _ (x ∈ (C.patch i).baseSet) (Classical.propDecidable _)
            (fun hx ↦
              let P := C.patch i
              let h := P.normalDomain x hx
              let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
              C.pou i x * ((4 * Real.pi) ^ (2 * k))⁻¹ *
                ∑ m ∈ (Finset.range (N + 1)).filter (2 * k < ·),
                  t ^ (m - 2 * k) * formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
                    (extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x m 0))))
            (fun _ ↦ 0) := by
  classical
  have hterm : ∀ i : Fin C.numPatches,
      formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrixTerm C i N t x x)) =
        C.pou i x * hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x +
          @dite _ (x ∈ (C.patch i).baseSet) (Classical.propDecidable _)
            (fun hx ↦
              let P := C.patch i
              let h := P.normalDomain x hx
              let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
              C.pou i x * ((4 * Real.pi) ^ (2 * k))⁻¹ *
                ∑ m ∈ (Finset.range (N + 1)).filter (2 * k < ·),
                  t ^ (m - 2 * k) * formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
                    (extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x m 0))))
            (fun _ ↦ 0) := fun i ↦ by
    rw [parametrixTerm_diag C i N ht x]
    split_ifs with hx
    · let P := C.patch i
      let h := P.normalDomain x hx
      let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
      have hF := P.isLocalFrameOn_radialParallelFrame hx
      have hvol : riemannianVolumeForm o x e_x = 1 :=
        P.posOriented_frameBasisAt (P.baseSet_subset_frameSet hx)
      have hlin : formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
          ((C.pou i x * ((4 * Real.pi * t) ^ (2 * k))⁻¹) •
            ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x m 0))) =
          C.pou i x * ((4 * Real.pi * t) ^ (2 * k))⁻¹ *
            ∑ m ∈ Finset.range (N + 1), t ^ m *
              formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
                (extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x m 0))) := by
        rw [ContinuousLinearMap.comp_smul, formKernelTrace_smul, formKernelTrace_comp_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ContinuousLinearMap.comp_smul, formKernelTrace_smul]
      rw [hlin, ← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (2 * k < ·),
        mul_add, add_comm]
      congr 1
      · have hfilt : (Finset.range (N + 1)).filter (fun m ↦ ¬ 2 * k < m) =
            Finset.range (2 * k + 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, not_lt]; omega
        rw [hfilt, Finset.sum_range_succ]
        have hlt : ∑ m ∈ Finset.range (2 * k), t ^ m *
            formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
              (extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x m 0))) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            rw [formKernelTrace_hodgeStar_extEnd,
              trace_formHodgeStar_transportCoeff_zero_of_lt h hdim o e_x hvol
                P.radius_pos Subset.rfl hF (Finset.mem_range.mp hm), mul_zero]
        rw [hlt, zero_add]
        have htop : ((4 * Real.pi) ^ (2 * k))⁻¹ *
            formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
              (extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x (2 * k) 0))) =
            hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x := by
          rw [formKernelTrace_hodgeStar_extEnd]
          exact trace_formHodgeStar_transportCoeff_zero_top h hdim o e_x hvol
            P.radius_pos Subset.rfl hF
        have hcancel : ((4 * Real.pi * t) ^ (2 * k))⁻¹ * (t ^ (2 * k) *
            formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
              (extEndToFormKernel e_x e_x (2 * k) (transportCoeff h e_x (2 * k) 0)))) =
            hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x := by
          rw [mul_pow, mul_inv, mul_assoc, ← mul_assoc (t ^ (2 * k))⁻¹,
            inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul, htop]
        rw [mul_assoc, hcancel]
      · rw [mul_pow, mul_inv, ← mul_assoc (C.pou i x), mul_assoc (C.pou i x * _),
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hgt : 2 * k < m := (Finset.mem_filter.mp hm).2
        have hpow : (t ^ (2 * k))⁻¹ * t ^ m = t ^ (m - 2 * k) := by
          rw [show t ^ m = t ^ (2 * k) * t ^ (m - 2 * k) by
            rw [← pow_add]; congr 1; omega]
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
        rw [← mul_assoc, hpow]
    · have hpou : C.pou i x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (C.tsupport_subset_baseSet i hmem)
      have h0 : (formHodgeStarCLMFormKernelOps o x).comp
          (0 : FormKernelFiber 𝓘(ℝ, E) (2 * k) x x) = 0 := by
        ext α v; simp
      rw [h0, formKernelTrace_zero, hpou, zero_mul, add_zero]
  have hsum : formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N t x x)) =
      ∑ i : Fin C.numPatches,
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrixTerm C i N t x x)) :=
    formKernelTrace_comp_sum Finset.univ x (formHodgeStarCLMFormKernelOps o x)
      (fun i ↦ parametrixTerm C i N t x x)
  rw [hsum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, C.sum_pou_eq_one, one_mul]

/-- **Uniform `O(t)` diagonal Hirzebruch convergence for the order-`N` parametrix**:
for `2 * k ≤ N`, `|tr(⋆ k_N(t, x, x)) - L(x)| ≤ B * t` uniformly for `t ∈ (0, 1]` and
`x : M`. -/
theorem exists_bound_abs_trace_hodgeStar_parametrix_diag_sub_hirzebruchLDensity
    [CompactSpace M] (C : NormalFrameCover hdim o) {N : ℕ} (hN : 2 * k ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : M,
      |formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N t x x)) -
        hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x| ≤ B * t := by
  classical
  have hterm_bound : ∀ i : Fin C.numPatches, ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ (x : M) (hx : x ∈ (C.patch i).baseSet) (m : ℕ), m ≤ N →
        let P := C.patch i
        let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
        |C.pou i x * ((4 * Real.pi) ^ (2 * k))⁻¹ *
          formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
            (extEndToFormKernel e_x e_x (2 * k)
              (transportCoeff (P.normalDomain x hx) e_x m 0)))| ≤ B_i := fun i ↦ by
    let P := C.patch i
    have hm_bound : ∀ m : Fin (N + 1), ∃ M_m : ℝ, 0 ≤ M_m ∧
        ∀ p ∈ C.paramCoordSupport i, ‖P.transportCoeffCoord m.1 p‖ ≤ M_m := fun m ↦ by
      obtain ⟨M_m, hM_m, hle⟩ := exists_bound_iteratedFDeriv_on_compact P.isOpen_paramDom
        (C.isCompact_paramCoordSupport i) (C.paramCoordSupport_subset_paramDom i)
        (P.contDiffOn_transportCoeffCoord m.1) (j := 0) (by simp)
      exact ⟨M_m, hM_m, fun p hp ↦ by simpa [norm_iteratedFDeriv_zero] using hle p hp⟩
    choose M_m hM_m_nonneg hM_m_le using hm_bound
    let M_max : ℝ := ∑ m : Fin (N + 1), M_m m
    have hM_max_nonneg : 0 ≤ M_max := Finset.sum_nonneg fun m _ ↦ hM_m_nonneg m
    let cdim : ℝ := Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k))
    refine ⟨((4 * Real.pi) ^ (2 * k))⁻¹ * (cdim * M_max), by positivity,
      fun x hx m hm ↦ ?_⟩
    dsimp only
    let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
    by_cases hmem : x ∈ tsupport (C.pou i)
    · have hp : (P.chartToV x, (0 : EuclideanSpace ℝ (Fin (4 * k)))) ∈ C.paramCoordSupport i :=
        ⟨⟨x, hmem, rfl⟩, Metric.mem_closedBall_self (by linarith [P.radius_pos])⟩
      have hT : transportCoeff (P.normalDomain x hx) e_x m 0 =
          P.transportCoeffCoord m (P.chartToV x, 0) := by
        have hEq := P.transportCoeffCoord_eq m hx (Metric.mem_ball_self P.radius_pos)
        simpa only [map_zero] using hEq.symm
      have htr : |formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
          (extEndToFormKernel e_x e_x (2 * k)
            (transportCoeff (P.normalDomain x hx) e_x m 0)))| ≤ cdim * M_max := by
        have h1 := abs_formKernelTrace_le ((formHodgeStarCLMFormKernelOps o x).comp
          (extEndToFormKernel e_x e_x (2 * k)
            (transportCoeff (P.normalDomain x hx) e_x m 0)))
        have h2 : formKernelHSNorm ((formHodgeStarCLMFormKernelOps o x).comp
            (extEndToFormKernel e_x e_x (2 * k)
              (transportCoeff (P.normalDomain x hx) e_x m 0))) =
            formKernelHSNorm (extEndToFormKernel e_x e_x (2 * k)
              (transportCoeff (P.normalDomain x hx) e_x m 0)) :=
          formKernelHSNorm_formHodgeStarCLM_comp o _
        have h3 := formKernelHSNorm_extEndToFormKernel_le e_x e_x (p := 2 * k)
          (transportCoeff (P.normalDomain x hx) e_x m 0)
        have h4 : ‖transportCoeff (P.normalDomain x hx) e_x m 0‖ ≤ M_max := by
          rw [hT]
          exact (hM_m_le ⟨m, Nat.lt_succ_of_le hm⟩ _ hp).trans
            (Finset.single_le_sum (f := M_m) (fun j _ ↦ hM_m_nonneg j) (Finset.mem_univ _))
        have hcard :
            Module.finrank ℝ (⋀[ℝ]^(2 * k) (TangentSpace 𝓘(ℝ, E) x)) =
              Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k)) :=
          Module.finrank_eq_card_basis (e_x.exteriorPower (2 * k)).toBasis
        rw [hcard, h2] at h1
        calc _ ≤ Real.sqrt cdim * (Real.sqrt cdim * M_max) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (h3.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)))
                (Real.sqrt_nonneg _))
          _ = cdim * M_max := by
              rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hpou0 : 0 ≤ C.pou i x := C.pou.nonneg i x
      have hpou1 : C.pou i x ≤ 1 := C.pou.le_one i x
      rw [abs_mul, abs_mul, abs_of_nonneg hpou0,
        abs_of_nonneg (by positivity : 0 ≤ ((4 * Real.pi) ^ (2 * k))⁻¹)]
      calc C.pou i x * ((4 * Real.pi) ^ (2 * k))⁻¹ * |formKernelTrace _|
          ≤ 1 * ((4 * Real.pi) ^ (2 * k))⁻¹ * (cdim * M_max) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpou1 (by positivity)) htr
              (abs_nonneg _) (by positivity)
        _ = ((4 * Real.pi) ^ (2 * k))⁻¹ * (cdim * M_max) := by ring
    · have hpou : C.pou i x = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp only [hpou, zero_mul, abs_zero]
      positivity
  choose B_i hB_i_nonneg hB_i_le using hterm_bound
  refine ⟨(N + 1 : ℝ) * ∑ i : Fin C.numPatches, B_i i,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hB_i_nonneg i),
    fun t ⟨ht0, ht1⟩ x ↦ ?_⟩
  rw [formKernelTrace_hodgeStar_parametrix_diag C hN ht0 x, add_sub_cancel_left]
  calc |∑ i : Fin C.numPatches, _|
      ≤ ∑ i : Fin C.numPatches, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin C.numPatches, ((N + 1 : ℝ) * B_i i * t) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hx
        · let P := C.patch i
          let e_x := P.frameBasisAt (P.baseSet_subset_frameSet hx)
          rw [Finset.mul_sum]
          calc |∑ m ∈ (Finset.range (N + 1)).filter (2 * k < ·), _|
              ≤ ∑ m ∈ (Finset.range (N + 1)).filter (2 * k < ·), |_| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _m ∈ (Finset.range (N + 1)).filter (2 * k < ·), (B_i i * t) := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hmN : m ≤ N :=
                  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
                have hgt : 2 * k < m := (Finset.mem_filter.mp hm).2
                have hpow : t ^ (m - 2 * k) ≤ t := by
                  have hge1 : 1 ≤ m - 2 * k := by omega
                  have h1 := pow_le_pow_of_le_one ht0.le ht1 hge1
                  simpa using h1
                rw [← mul_assoc, mul_right_comm _ (t ^ (m - 2 * k)), abs_mul,
                  abs_of_nonneg (pow_nonneg ht0.le _)]
                exact mul_le_mul (hB_i_le i x hx m hmN) hpow
                  (pow_nonneg ht0.le _) (hB_i_nonneg i)
            _ = (((Finset.range (N + 1)).filter (2 * k < ·)).card : ℝ) * (B_i i * t) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N + 1 : ℝ) * (B_i i * t) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hB_i_nonneg i) ht0.le)
                have hcard : ((Finset.range (N + 1)).filter (2 * k < ·)).card ≤ N + 1 :=
                  (Finset.card_filter_le _ _).trans (by simp)
                exact_mod_cast hcard
            _ = (N + 1 : ℝ) * B_i i * t := by ring
        · rw [abs_zero]
          exact mul_nonneg (mul_nonneg (by positivity) (hB_i_nonneg i)) ht0.le
    _ = ((N + 1 : ℝ) * ∑ i : Fin C.numPatches, B_i i) * t := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-! ### 4. Exact heat remainder kernel and global smoothness -/

/-- Local coordinate polynomial part of the heat remainder `(∂_t + Δ_x) k_N` on patch `i`:
the top `t^N` interior term plus the two cutoff-derivative commutator terms supported on the
annulus `r_i / 3 ≤ ‖ξ‖ ≤ 2 * r_i / 3`. -/
def localRemainderPoly (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  let P := C.patch i
  let χ := C.cutoff i
  (t ^ N * χ p.2) • P.normalConjLaplacianCoord (P.transportCoeffCoord N) p +
  (t⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) •
    ∑ m ∈ Finset.range (N + 1), (t ^ m) • P.transportCoeffCoord m p +
  ∑ m ∈ Finset.range (N + 1), (t ^ m) •
    (P.normalConjLaplacianCoord (fun q ↦ χ q.2 • P.transportCoeffCoord m q) p -
      χ p.2 • P.normalConjLaplacianCoord (P.transportCoeffCoord m) p)

/-- Full local endomorphism in the `(C.patch i).frame` bases for the `i`-th heat remainder
term. -/
def localRemainderFrameEnd (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  let P := C.patch i
  (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t p.2 *
      (Real.sqrt (P.jacobianCoord p))⁻¹) •
    ((extMatrixAction (4 * k) (P.radialMat p)).comp (localRemainderPoly C i N t p))

/-- The `i`-th local piece of the exact heat remainder `r_N = (∂_t + Δ_x) k_N`. -/
def parametrixRemainderTerm (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (x y : M) : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  @dite _ ((y, x) ∈ (C.patch i).dom) (Classical.propDecidable _)
    (fun h ↦
      let P := C.patch i
      let hy : y ∈ P.baseSet := ((P.mem_dom_iff (y, x)).mp h).1
      let hx : x ∈ P.frameSet := P.snd_mem_frameSet_of_mem_dom h
      (C.pou i y) • extEndToFormKernel (P.frameBasisAt hx)
        (P.frameBasisAt (P.baseSet_subset_frameSet hy)) (2 * k)
        (localRemainderFrameEnd C i N t (P.chartToV y, P.logMap (y, x))))
    (fun _ ↦ 0)

/-- The global exact heat remainder `r_N(t, x, y) = (∂_t + Δ_x) k_N(t, x, y)`. -/
def parametrixRemainder (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (x y : M) :
    FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  ∑ i : Fin C.numPatches, parametrixRemainderTerm C i N t x y

theorem localRemainderPoly_def (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    localRemainderPoly C i N t p =
      (t ^ N * C.cutoff i p.2) •
          (C.patch i).normalConjLaplacianCoord ((C.patch i).transportCoeffCoord N) p +
        (t⁻¹ * fderiv ℝ (fun ξ ↦ C.cutoff i ξ) p.2 p.2) •
          ∑ m ∈ Finset.range (N + 1), (t ^ m) • (C.patch i).transportCoeffCoord m p +
        ∑ m ∈ Finset.range (N + 1), (t ^ m) •
          ((C.patch i).normalConjLaplacianCoord
              (fun q ↦ C.cutoff i q.2 • (C.patch i).transportCoeffCoord m q) p -
            C.cutoff i p.2 •
              (C.patch i).normalConjLaplacianCoord ((C.patch i).transportCoeffCoord m) p) := by
  rfl

theorem localRemainderFrameEnd_def (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    localRemainderFrameEnd C i N t p =
      (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t p.2 *
          (Real.sqrt ((C.patch i).jacobianCoord p))⁻¹) •
        ((extMatrixAction (4 * k) ((C.patch i).radialMat p)).comp
          (localRemainderPoly C i N t p)) := by
  rfl

theorem parametrixRemainderTerm_of_mem_dom (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) {x y : M} (h : (y, x) ∈ (C.patch i).dom) :
    parametrixRemainderTerm C i N t x y =
      (C.pou i y) • extEndToFormKernel
        ((C.patch i).frameBasisAt ((C.patch i).snd_mem_frameSet_of_mem_dom h))
        ((C.patch i).frameBasisAt ((C.patch i).baseSet_subset_frameSet
          (((C.patch i).mem_dom_iff (y, x)).mp h).1)) (2 * k)
        (localRemainderFrameEnd C i N t
          ((C.patch i).chartToV y, (C.patch i).logMap (y, x))) := by
  classical
  unfold parametrixRemainderTerm; split_ifs; rfl

theorem parametrixRemainder_def (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (x y : M) :
    parametrixRemainder C N t x y =
      ∑ i : Fin C.numPatches, parametrixRemainderTerm C i N t x y := by
  rfl

theorem localRemainderPoly_eq_zero_of_rOut_lt (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))}
    (hgt : 2 * (C.patch i).radius / 3 < ‖p.2‖) :
    localRemainderPoly C i N t p = 0 := by
  let P := C.patch i
  let χ := C.cutoff i
  have hopen : IsOpen {ξ : EuclideanSpace ℝ (Fin (4 * k)) | 2 * P.radius / 3 < ‖ξ‖} :=
    isOpen_lt continuous_const continuous_norm
  have hχ_ev : (fun ξ ↦ χ ξ) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hgt] with ξ hξ
    exact χ.zero_of_le_dist (by rw [C.cutoff_rOut i, dist_zero_right]; exact hξ.le)
  have hχ0 : χ p.2 = 0 := hχ_ev.eq_of_nhds
  have hd0 : fderiv ℝ (fun ξ ↦ χ ξ) p.2 = 0 := by
    rw [hχ_ev.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  have hcomm : ∀ m,
      P.normalConjLaplacianCoord (fun q ↦ χ q.2 • P.transportCoeffCoord m q) p = 0 :=
    fun m ↦ by
      have hEv : (fun q ↦ χ q.2 • P.transportCoeffCoord m q) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        have hopen' :
            IsOpen {q : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) |
              2 * P.radius / 3 < ‖q.2‖} := hopen.preimage continuous_snd
        filter_upwards [hopen'.mem_nhds hgt] with q hq
        rw [χ.zero_of_le_dist (by rw [C.cutoff_rOut i, dist_zero_right]; exact hq.le), zero_smul]
      rw [P.normalConjLaplacianCoord_congr_of_eventuallyEq hEv, P.normalConjLaplacianCoord_zero]
  unfold localRemainderPoly
  change (t ^ N * χ p.2) • _ + (t⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) • _ +
    ∑ m ∈ Finset.range (N + 1), (t ^ m) •
      (P.normalConjLaplacianCoord (fun q ↦ χ q.2 • P.transportCoeffCoord m q) p -
        χ p.2 • P.normalConjLaplacianCoord (P.transportCoeffCoord m) p) = 0
  simp [hχ0, hd0, hcomm]

theorem parametrixRemainderTerm_eq_zero_of_not_mem_paramSupport (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) {x y : M} (hnot : (x, y) ∉ C.paramSupport i) :
    parametrixRemainderTerm C i N t x y = 0 := by
  classical
  unfold parametrixRemainderTerm
  split_ifs with hdom
  · by_cases hy : y ∈ tsupport (C.pou i)
    · have hgt : 2 * (C.patch i).radius / 3 < ‖(C.patch i).logMap (y, x)‖ := by
        by_contra hle; push Not at hle
        exact hnot (C.mem_paramSupport_of_ne_zero i hdom hy hle)
      have hr0 := localRemainderPoly_eq_zero_of_rOut_lt C i N t
        (p := ((C.patch i).chartToV y, (C.patch i).logMap (y, x))) hgt
      simp [localRemainderFrameEnd, hr0]
    · have hp0 : C.pou i y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hp0]
  · rfl

theorem contDiffOn_localParametrixFrameEnd (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) :
    ContDiffOn ℝ ∞ (localParametrixFrameEnd C i N t) (C.patch i).paramDom := by
  let P := C.patch i
  have hpoly : ContDiffOn ℝ ∞ (localParametrixPoly C i N t) P.paramDom := by
    refine ((C.cutoff i).contDiff.comp contDiff_snd).contDiffOn.smul ?_
    exact ContDiffOn.sum fun m _ ↦
      (contDiffOn_const (c := t ^ m)).smul (P.contDiffOn_transportCoeffCoord m)
  have hjSqrt : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (P.jacobianCoord z)) P.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (P.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (P.contDiffOn_jacobianCoord z hz)
  have hsc : ContDiffOn ℝ ∞ (fun z ↦ ((4 * Real.pi * t) ^ (2 * k))⁻¹ *
      scaledGaussian (4 * k) t z.2 * (Real.sqrt (P.jacobianCoord z))⁻¹) P.paramDom :=
    (contDiffOn_const.mul ((contDiff_scaledGaussian (4 * k) t).comp contDiff_snd).contDiffOn).mul
      (hjSqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos hz)).ne')
  have hrad_cd : ContDiffOn ℝ ∞ P.radialMat P.paramDom := by
    change ContDiffOn ℝ ∞ P.radialMat
      ((P.toV '' (chartAt E P.center '' P.baseSet)) ×ˢ Metric.ball 0 P.radius)
    exact P.contDiffOn_radialMat
  have hmat : ContDiffOn ℝ ∞ (fun z ↦ extMatrixAction (4 * k) (P.radialMat z)) P.paramDom :=
    (contDiff_extMatrixAction (4 * k)).comp_contDiffOn hrad_cd
  exact hsc.smul (hmat.clm_comp hpoly)

theorem contDiffOn_localRemainderFrameEnd (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) :
    ContDiffOn ℝ ∞ (localRemainderFrameEnd C i N t) (C.patch i).paramDom := by
  let P := C.patch i
  let χ := C.cutoff i
  have hχ : ContDiff ℝ ∞ (fun ξ ↦ χ ξ) := χ.contDiff
  have ht1 : ContDiffOn ℝ ∞ (fun p ↦ (t ^ N * χ p.2) •
      P.normalConjLaplacianCoord (P.transportCoeffCoord N) p) P.paramDom :=
    ((contDiffOn_const (c := t ^ N)).mul (hχ.comp contDiff_snd).contDiffOn).smul
      (P.contDiffOn_normalConjLaplacianCoord_transportCoeff N)
  have hfd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) :=
    ((hχ.fderiv_right (by simp)).comp contDiff_snd).clm_apply contDiff_snd
  have ht2 : ContDiffOn ℝ ∞ (fun p ↦ (t⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) •
      ∑ m ∈ Finset.range (N + 1), (t ^ m) • P.transportCoeffCoord m p) P.paramDom :=
    ((contDiffOn_const (c := t⁻¹)).mul hfd.contDiffOn).smul
      (ContDiffOn.sum fun m _ ↦
        (contDiffOn_const (c := t ^ m)).smul (P.contDiffOn_transportCoeffCoord m))
  have ht3 : ContDiffOn ℝ ∞ (fun p ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) •
      (P.normalConjLaplacianCoord (fun q ↦ χ q.2 • P.transportCoeffCoord m q) p -
        χ p.2 • P.normalConjLaplacianCoord (P.transportCoeffCoord m) p)) P.paramDom :=
    ContDiffOn.sum fun m _ ↦ (contDiffOn_const (c := t ^ m)).smul
      ((P.contDiffOn_normalConjLaplacianCoord
        ((hχ.comp contDiff_snd).contDiffOn.smul (P.contDiffOn_transportCoeffCoord m))).sub
        ((hχ.comp contDiff_snd).contDiffOn.smul
          (P.contDiffOn_normalConjLaplacianCoord_transportCoeff m)))
  have hpoly : ContDiffOn ℝ ∞ (localRemainderPoly C i N t) P.paramDom := (ht1.add ht2).add ht3
  have hjSqrt : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (P.jacobianCoord z)) P.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (P.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (P.contDiffOn_jacobianCoord z hz)
  have hsc : ContDiffOn ℝ ∞ (fun z ↦ ((4 * Real.pi * t) ^ (2 * k))⁻¹ *
      scaledGaussian (4 * k) t z.2 * (Real.sqrt (P.jacobianCoord z))⁻¹) P.paramDom :=
    (contDiffOn_const.mul ((contDiff_scaledGaussian (4 * k) t).comp contDiff_snd).contDiffOn).mul
      (hjSqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos hz)).ne')
  have hrad_cd : ContDiffOn ℝ ∞ P.radialMat P.paramDom := by
    change ContDiffOn ℝ ∞ P.radialMat
      ((P.toV '' (chartAt E P.center '' P.baseSet)) ×ˢ Metric.ball 0 P.radius)
    exact P.contDiffOn_radialMat
  have hmat : ContDiffOn ℝ ∞ (fun z ↦ extMatrixAction (4 * k) (P.radialMat z)) P.paramDom :=
    (contDiff_extMatrixAction (4 * k)).comp_contDiffOn hrad_cd
  exact hsc.smul (hmat.clm_comp hpoly)

private theorem isSmoothForm_of_localFrameEnd [CompactSpace M] (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches)
    {F : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    (hF : ContDiffOn ℝ ∞ F (C.patch i).paramDom)
    {K : (x y : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hK_eq : ∀ x y, (h : (y, x) ∈ (C.patch i).dom) →
      K x y = (C.pou i y) • extEndToFormKernel
        ((C.patch i).frameBasisAt ((C.patch i).snd_mem_frameSet_of_mem_dom h))
        ((C.patch i).frameBasisAt ((C.patch i).baseSet_subset_frameSet
          (((C.patch i).mem_dom_iff (y, x)).mp h).1)) (2 * k)
        (F ((C.patch i).chartToV y, (C.patch i).logMap (y, x))))
    (hK_zero : ∀ x y, (x, y) ∉ C.paramSupport i → K x y = 0)
    (y : M) (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ K x y v_y) := by
  let P := C.patch i
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) le_rfl fun x₀ ↦ ?_
  by_cases hdom : (y, x₀) ∈ P.dom
  · refine ⟨P, P.snd_mem_frameSet_of_mem_dom hdom, ?_⟩
    have hy : y ∈ P.baseSet := ((P.mem_dom_iff (y, x₀)).mp hdom).1
    have hUopen : IsOpen {x : M | (y, x) ∈ P.dom} :=
      P.isOpen_dom.preimage (continuous_const.prodMk continuous_id)
    have hlog_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) ∞
        (fun x ↦ P.logMap (y, x)) {x : M | (y, x) ∈ P.dom} :=
      P.contMDiffOn_logMap.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx ↦ hx)
    have hmap : Set.MapsTo (fun x ↦ (P.chartToV y, P.logMap (y, x)))
        {x : M | (y, x) ∈ P.dom} P.paramDom := fun x hx ↦ by
      rcases ((P.mem_dom_iff (y, x)).mp hx).2 with ⟨v, hv, hxv⟩
      change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
      refine ⟨P.chartToV_mem_baseCoord hy, ?_⟩
      dsimp only
      rw [← hxv, P.logMap_eq y hy v hv, Metric.mem_ball, dist_zero_right,
        LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have hF_sm : ContMDiffOn 𝓘(ℝ, E)
        𝓘(ℝ, ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) ∞
        (fun x ↦ F (P.chartToV y, P.logMap (y, x))) {x : M | (y, x) ∈ P.dom} :=
      hF.contMDiffOn.comp (contMDiffOn_const.prodMk_space hlog_sm) hmap
    let w₀ : ExteriorSpace (4 * k) :=
      formToExt (P.frameBasisAt (P.baseSet_subset_frameSet hy)) (2 * k) v_y
    have hval_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) ∞
        (fun x ↦ C.pou i y • extDegProj (4 * k) (2 * k)
          (F (P.chartToV y, P.logMap (y, x)) w₀)) x₀ :=
      (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := C.pou i y)).smul
        ((extDegProj (4 * k) (2 * k)).contDiff.contMDiff.contMDiffAt.comp x₀
          ((hF_sm.contMDiffAt (hUopen.mem_nhds hdom)).clm_apply contMDiffAt_const))
    refine hval_sm.congr_of_eventuallyEq ?_
    filter_upwards [hUopen.mem_nhds hdom] with x hx
    rw [formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) _
      (P.snd_mem_frameSet_of_mem_dom hx), hK_eq x y hx, frameOrthonormalBasis_eq_frameBasisAt P]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, extEndToFormKernel_apply]
    dsimp only [P, w₀]
    rw [formToExt_extToForm]
  · obtain ⟨j, hj⟩ := C.exists_mem_support x₀
    refine ⟨C.patch j, (C.patch j).baseSet_subset_frameSet (C.support_subset_baseSet j hj), ?_⟩
    have hnot : (x₀, y) ∉ C.paramSupport i :=
      fun hmem ↦ hdom (C.paramSupport_subset_swap_dom i hmem)
    have hopen : IsOpen {x : M | (x, y) ∉ C.paramSupport i} :=
      (C.isClosed_paramSupport i).isOpen_compl.preimage (continuous_id.prodMk continuous_const)
    have hfr_j : (C.patch j).frameSet ∈ 𝓝 x₀ :=
      (C.patch j).isOpen_frameSet.mem_nhds
        ((C.patch j).baseSet_subset_frameSet (C.support_subset_baseSet j hj))
    refine (contMDiffAt_const (c := (0 : ExteriorSpace (4 * k)))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hnot, hfr_j] with x hx hxfr
    rw [formToExtFrame_eq_formToExt (C.patch j).isLocalFrame (C.patch j).orthonormal (2 * k) _
      hxfr, hK_zero x y hx, zero_apply, map_zero]

omit [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem isSmoothForm_sum_apply {ι : Type*} {y : M} (s : Finset ι)
    (F : ι → (x : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ)
    (hF : ∀ i ∈ s, IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ F i x v_y)) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ (∑ i ∈ s, F i x) v_y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : M ↦ (∑ i ∈ (∅ : Finset ι), F i x) v_y) =
        (0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) := by
      funext x; simp only [Finset.sum_empty, zero_apply]; rfl
    rw [h0]
    exact (0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)).isSmoothForm
  | insert a s ha ih =>
    have hEq : (fun x ↦ (∑ i ∈ insert a s, F i x) v_y) =
        (fun x ↦ F a x v_y) + (fun x ↦ (∑ i ∈ s, F i x) v_y) := by
      funext x; simp [Finset.sum_insert ha]
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- For fixed `t, y, v_y`, the `i`-th parametrix term `x ↦ parametrixTerm C i N t x y v_y` is
globally `C^∞` on `M`. -/
theorem isSmoothForm_parametrixTerm [CompactSpace M] (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ parametrixTerm C i N t x y v_y) := by
  classical
  exact isSmoothForm_of_localFrameEnd C i (contDiffOn_localParametrixFrameEnd C i N t)
    (fun _ _ h ↦ by unfold parametrixTerm; split_ifs; rfl)
    (fun _ _ hnot ↦ parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) y v_y

theorem isSmoothForm_parametrix [CompactSpace M] (C : NormalFrameCover hdim o)
    (N : ℕ) (t : ℝ) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ parametrix C N t x y v_y) :=
  isSmoothForm_sum_apply Finset.univ (fun i x ↦ parametrixTerm C i N t x y) v_y
    fun i _ ↦ isSmoothForm_parametrixTerm C i N t y v_y

theorem isSmoothForm_parametrixRemainderTerm [CompactSpace M] (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ parametrixRemainderTerm C i N t x y v_y) := by
  classical
  exact isSmoothForm_of_localFrameEnd C i (contDiffOn_localRemainderFrameEnd C i N t)
    (fun _ _ h ↦ by unfold parametrixRemainderTerm; split_ifs; rfl)
    (fun _ _ hnot ↦ parametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) y v_y

theorem isSmoothForm_parametrixRemainder [CompactSpace M] (C : NormalFrameCover hdim o)
    (N : ℕ) (t : ℝ) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ parametrixRemainder C N t x y v_y) :=
  isSmoothForm_sum_apply Finset.univ (fun i x ↦ parametrixRemainderTerm C i N t x y) v_y
    fun i _ ↦ isSmoothForm_parametrixRemainderTerm C i N t y v_y

end ManifoldCoverAndParametrix

end TauCeti

end
