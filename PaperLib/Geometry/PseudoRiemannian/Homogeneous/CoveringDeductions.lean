/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.ProductMetric
public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import PaperLib.Geometry.HomogeneousPseudoRiemannian.KillingTorus
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# Covering Deductions and Model Examples for Homogeneous Pseudo-Riemannian Manifolds

This module proves standalone structural deductions for equivariant pseudo-Riemannian product
local isometries and covering maps, together with concrete base-case examples and
hypothesis-sharpness counterexamples for solvable cocompact lattices and compact homogeneous
Lorentzian closed geodesics, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* **Standalone structural deductions**:
  - `isLorentzianMetric_left_of_prod_isPseudoLocalIsometry`
  - `leftInvariant_of_prod_isPseudoLocalIsometry_intertwine`
  - `surjective_of_isCoveringMap_of_connectedSpace`
* **Base-case models and hypothesis-sharpness counterexamples**:
  - `mostow_solvable_lattice_base_addCircle`
  - `mostow_solvable_lattice_base_real_zmultiples`
  - `not_mostow_solvable_lattice_of_not_cocompact`
  - `not_mostow_solvable_lattice_of_dim_zero`
  - `compact_homogeneous_lorentzian_base_flatTorus2`
  - `not_closedGeodesic_of_not_compact_minkowski`
  - `not_timelikeClosedGeodesic_of_riemannian_circle`

## References

* S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer, 1972.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963.
* G. D. Mostow, *Factor spaces of solvable groups*, Ann. of Math. (2) 60 (1954), 1–27.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer, 1972.
-/

public section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Geometry.PseudoRiemannian.Homogeneous

open TauCeti.Manifold

/-! ### 1. Standalone Structural Deductions -/

section StandaloneDeductions

/-- **Lorentzian signature of the left factor of a product local isometry**: if `gL ⊕ gNR` is
locally isometric to a Lorentzian metric `g` of signature `(n, 1)` via `p : L × N → M` with `N`
nonempty and `gNR` a smooth Riemannian metric on `N` modeled on `EN`, then `gL` is Lorentzian of
signature `(n - Module.finrank ℝ EN, 1)`. -/
theorem isLorentzianMetric_left_of_prod_isPseudoLocalIsometry
    {E H M EL HL L EN HN N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold IL ∞ L]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [Nonempty N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {gL : ContMDiffNondegenerateMetric (I := IL) (M := L)}
    {gNR : Bundle.ContMDiffRiemannianMetric IN ∞ EN (fun y : N ↦ TangentSpace IN y)}
    {p : L × N → M}
    (hp : (gL.prod gNR.toNondegenerateMetric).IsPseudoLocalIsometry g p)
    {n : ℕ} (hlor : IsLorentzianMetric n g) :
    IsLorentzianMetric (n - Module.finrank ℝ EN) gL := by
  rw [isLorentzianMetric_iff]
  intro x
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hsig := hp.signature_eq (x, y₀)
  rw [(isLorentzianMetric_iff n g).mp hlor (p (x, y₀)),
    ContMDiffNondegenerateMetric.signature_prod] at hsig
  have hR_neg : (gNR.toNondegenerateMetric.signature y₀).2 = 0 := by
    let _ : IsManifold IN 1 N := IsManifold.of_le (n := ∞) (by simp)
    let e := (trivializationAt EN (TangentSpace IN) y₀).continuousLinearEquivAt ℝ y₀
      (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) y₀)
    let _ : FiniteDimensional ℝ (TangentSpace IN y₀) := e.symm.toLinearEquiv.finiteDimensional
    let Q : QuadraticForm ℝ (TangentSpace IN y₀) :=
      (gNR.toNondegenerateMetric y₀).toBilinForm.toQuadraticMap
    rw [gNR.toNondegenerateMetric.signature_snd y₀]
    exact (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mp fun v ↦ by
      change 0 ≤ gNR.toNondegenerateMetric y₀ v v
      rw [gNR.toNondegenerateMetric_apply]
      by_cases hv : v = 0
      · subst hv; simp
      · exact (gNR.pos y₀ v hv).le
  have hR_pos : (gNR.toNondegenerateMetric.signature y₀).1 = Module.finrank ℝ EN := by
    let _ : IsManifold IN 1 N := IsManifold.of_le (n := ∞) (by simp)
    let e := (trivializationAt EN (TangentSpace IN) y₀).continuousLinearEquivAt ℝ y₀
      (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) y₀)
    let _ : FiniteDimensional ℝ (TangentSpace IN y₀) := e.symm.toLinearEquiv.finiteDimensional
    let Q : QuadraticForm ℝ (TangentSpace IN y₀) :=
      (gNR.toNondegenerateMetric y₀).toBilinForm.toQuadraticMap
    have hnd : Q.Nondegenerate := (gNR.toNondegenerateMetric.nondegenerate y₀).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (gNR.toNondegenerateMetric.symm y₀))
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
    rw [e.toLinearEquiv.finrank_eq, ← gNR.toNondegenerateMetric.signature_fst y₀,
      ← gNR.toNondegenerateMetric.signature_snd y₀, hR_neg, add_zero] at hsum
    exact hsum
  have h1 := congrArg Prod.fst hsig
  have h2 := congrArg Prod.snd hsig
  simp only [Prod.fst_add, Prod.snd_add, hR_pos, hR_neg, add_zero] at h1 h2
  exact Prod.ext (by omega) h2.symm

/-- **Left-invariance from an equivariant product local isometry**: if `gL ⊕ gNR` is locally
isometric to `g` via `p : L × N → M` intertwining left `L`-translation with isometries
`ρ : L → g.isomIdentityComponent` and `N` is nonempty, then `gL` is left-invariant on `L`. -/
theorem leftInvariant_of_prod_isPseudoLocalIsometry_intertwine
    {E H M EL L EN HN N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [TopologicalSpace L] [ChartedSpace EL L] [Group L] [LieGroup 𝓘(ℝ, EL) ∞ L]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [Nonempty N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {gL : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EL)) (M := L)}
    {gNR : Bundle.ContMDiffRiemannianMetric IN ∞ EN (fun y : N ↦ TangentSpace IN y)}
    {p : L × N → M} {ρ : L → g.isomIdentityComponent}
    (hp : (gL.prod gNR.toNondegenerateMetric).IsPseudoLocalIsometry g p)
    (hintertwine : ∀ (a b : L) (y : N), ρ a • p (b, y) = p (a * b, y))
    (a x : L) (u v : TangentSpace 𝓘(ℝ, EL) x) :
    gL (a * x) (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x u)
      (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x v) = gL x u v := by
  let _ : IsManifold 𝓘(ℝ, EL) 1 L := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold IN 1 N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨y₀⟩ := ‹Nonempty N›
  let ι : L → L × N := fun b ↦ (b, y₀)
  have hι_md (b : L) : MDifferentiableAt 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι b :=
    mdifferentiableAt_id.prodMk mdifferentiable_const.mdifferentiableAt
  have hp_md (z : L × N) : MDifferentiableAt (𝓘(ℝ, EL).prod IN) I p z :=
    (hp.1.contMDiff z).mdifferentiableAt (by simp)
  have hmul_md : MDifferentiableAt 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x :=
    ((contMDiff_mul_left (I := 𝓘(ℝ, EL)) (n := ∞) (a := a)) x).mdifferentiableAt (by simp)
  have hact_md : MDifferentiableAt I I (fun z : M ↦ ρ a • z) (p (x, y₀)) :=
    ((ρ a).1.toDiffeomorph.contMDiff_toFun (p (x, y₀))).mdifferentiableAt (by simp)
  have hfun_eq : (fun z : M ↦ ρ a • z) ∘ (p ∘ ι) = (p ∘ ι) ∘ (a * ·) :=
    funext fun b ↦ hintertwine a b y₀
  have hι_fst (b : L) (w : TangentSpace 𝓘(ℝ, EL) b) :
      (tangentSpaceProdEquiv (b, y₀)
        (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι b w)).1 = w := by
    have heq : mfderiv (𝓘(ℝ, EL).prod IN) 𝓘(ℝ, EL) Prod.fst (b, y₀)
        (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι b w) =
        (tangentSpaceProdEquiv (b, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι b w)).1 := by
      rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
    have hid : Prod.fst ∘ ι = id := rfl
    rw [← heq]
    exact ((mfderiv_comp_apply_of_eq b mdifferentiableAt_fst (hι_md b) rfl w).symm).trans
      (by rw [hid, mfderiv_id]; rfl)
  have hι_snd (b : L) (w : TangentSpace 𝓘(ℝ, EL) b) :
      (tangentSpaceProdEquiv (b, y₀)
        (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι b w)).2 = 0 := by
    have heq : mfderiv (𝓘(ℝ, EL).prod IN) IN Prod.snd (b, y₀)
        (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι b w) =
        (tangentSpaceProdEquiv (b, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι b w)).2 := by
      rw [mfderiv_snd, tangentSpaceProdEquiv_apply]; rfl
    rw [← heq]
    exact ((mfderiv_comp_apply_of_eq b mdifferentiableAt_snd (hι_md b) rfl w).symm).trans
      (by simp [Function.comp_def, ι])
  have hchain (w : TangentSpace 𝓘(ℝ, EL) x) :
      (mfderiv I I (fun z : M ↦ ρ a • z) (p (x, y₀))
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x w)) : E) =
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (a * x, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι (a * x)
            (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x w)) : E) := by
    have hL1 := congrArg (fun z ↦ (z : E)) (mfderiv_comp_apply_of_eq x hact_md
      ((hp_md (x, y₀)).comp x (hι_md x)) rfl w)
    have hL2 := congrArg (fun z ↦ (z : E))
      (congrArg (mfderiv I I (fun z : M ↦ ρ a • z) (p (x, y₀)))
        (mfderiv_comp_apply_of_eq x (hp_md (x, y₀)) (hι_md x) rfl w))
    have hR1 := congrArg (fun z ↦ (z : E)) (mfderiv_comp_apply_of_eq x
      ((hp_md (a * x, y₀)).comp (a * x) (hι_md (a * x))) hmul_md rfl w)
    have hR2 := congrArg (fun z ↦ (z : E))
      (mfderiv_comp_apply_of_eq (a * x) (hp_md (a * x, y₀)) (hι_md (a * x)) rfl
        (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x w))
    have hc := congrArg (fun z ↦ (z : E)) (DFunLike.congr_fun
      (mfderiv_congr (I := 𝓘(ℝ, EL)) (I' := I) (x := x) hfun_eq) w)
    exact hL2.symm.trans (hL1.symm.trans (hc.trans (hR1.trans hR2)))
  have hpt : ρ a • p (x, y₀) = p (a * x, y₀) := hintertwine a x y₀
  have hiso :
      g (ρ a • p (x, y₀))
        (mfderiv I I (fun z : M ↦ ρ a • z) (p (x, y₀))
          (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀) (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x u)))
        (mfderiv I I (fun z : M ↦ ρ a • z) (p (x, y₀))
          (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀) (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x v))) =
      g (p (x, y₀))
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀) (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x u))
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀) (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x v)) :=
    (ρ a).1.apply_mfderiv (p (x, y₀)) _ _
  have hstep :
      g (p (a * x, y₀))
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (a * x, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι (a * x)
            (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x u)))
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (a * x, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι (a * x)
            (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x v))) =
      g (p (x, y₀))
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x u))
        (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀)
          (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x v)) := by
    have hcu := hchain u
    have hcv := hchain v
    rw [hpt] at hiso
    exact (by
      have hcu' : mfderiv I I (fun z : M ↦ ρ a • z) (p (x, y₀))
          (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀)
            (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x u)) =
          mfderiv (𝓘(ℝ, EL).prod IN) I p (a * x, y₀)
            (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι (a * x)
              (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x u)) := hcu
      have hcv' : mfderiv I I (fun z : M ↦ ρ a • z) (p (x, y₀))
          (mfderiv (𝓘(ℝ, EL).prod IN) I p (x, y₀)
            (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι x v)) =
          mfderiv (𝓘(ℝ, EL).prod IN) I p (a * x, y₀)
            (mfderiv 𝓘(ℝ, EL) (𝓘(ℝ, EL).prod IN) ι (a * x)
              (mfderiv 𝓘(ℝ, EL) 𝓘(ℝ, EL) (a * ·) x v)) := hcv
      rw [← hcu', ← hcv']
      exact hiso)
  rw [hp.2 (a * x, y₀), hp.2 (x, y₀),
    ContMDiffNondegenerateMetric.prod_apply, ContMDiffNondegenerateMetric.prod_apply,
    hι_fst, hι_fst, hι_snd, hι_snd, hι_fst, hι_fst, hι_snd, hι_snd,
    map_zero, add_zero, add_zero] at hstep
  exact hstep

/-- **Surjectivity of covering maps onto connected spaces**: every covering map from a nonempty
topological space onto a connected topological space is surjective. -/
theorem surjective_of_isCoveringMap_of_connectedSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [ConnectedSpace Y]
    {p : X → Y} (hp : IsCoveringMap p) : Surjective p := by
  have hclopen : IsClopen (Set.range p) := by
    refine ⟨isOpen_compl_iff.mp ?_, hp.isOpenMap.isOpen_range⟩
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨_, U, hyU, hUopen, _, H, _⟩ := hp y
    refine ⟨U, ?_, hUopen, hyU⟩
    rintro z hz ⟨x, rfl⟩
    exact hy ⟨(H ⟨x, hz⟩).2.1, (H ⟨x, hz⟩).2.2⟩
  exact Set.range_eq_univ.mp (hclopen.eq_univ (Set.range_nonempty p))

end StandaloneDeductions

/-! ### 2. Base-Case Models and Hypothesis-Sharpness Counterexamples -/

section ModelExamples

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem mulInvariantExp_multiplicative_real (t : ℝ) :
    mulInvariantExp (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ)).symm t) =
      Multiplicative.ofAdd t := by
  let e1 : GroupLieAlgebra 𝓘(ℝ, ℝ) (Multiplicative ℝ) :=
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ)).symm 1
  have h1 : ∀ s : ℝ, mulInvariantExp (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ) (s • e1) =
      Multiplicative.ofAdd s := by
    have hcurve : IsMIntegralCurve (I := 𝓘(ℝ, ℝ))
        (fun s : ℝ ↦ Multiplicative.ofAdd s)
        (mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ) e1) := by
      intro s
      have hderiv : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (fun r : ℝ ↦ Multiplicative.ofAdd r) s (ContinuousLinearMap.id ℝ ℝ) :=
        (hasFDerivAt_id s).hasMFDerivAt
      have hvf : mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ) e1
          (Multiplicative.ofAdd s) =
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) (Multiplicative.ofAdd s)).symm 1 := by
        rw [mulInvariantVectorField]
        have htr : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
            (fun y : Multiplicative ℝ ↦ Multiplicative.ofAdd s * y)
            (1 : Multiplicative ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id (0 : ℝ)).const_add s).hasMFDerivAt
        rw [htr.mfderiv]
        rfl
      have hsm : ContinuousLinearMap.id ℝ ℝ =
          (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ, ℝ))
            (G := Multiplicative ℝ) e1 (Multiplicative.ofAdd s)) :=
        ContinuousLinearMap.ext fun r ↦ by
          rw [hvf]
          change r = r * (1 : ℝ)
          rw [mul_one]
      rw [← hsm]
      exact hderiv
    have huniq := eq_mulInvariantIntegralCurve (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)
      e1 (1 : Multiplicative ℝ) rfl hcurve
    intro s
    rw [mulInvariantExp_smul, ← huniq]
  have hst : (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ)).symm t = t • e1 := by
    change (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ)).symm t =
      t • (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ)).symm 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hst]
  exact h1 t

private theorem mulInvariantExp_multiplicative_addCircle (t : ℝ) :
    mulInvariantExp (I := 𝓘(ℝ)) (G := Multiplicative (AddCircle (1 : ℝ)))
        ((tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative (AddCircle (1 : ℝ)))).symm t) =
      Multiplicative.ofAdd (t : AddCircle (1 : ℝ)) := by
  let e1 : GroupLieAlgebra 𝓘(ℝ) (Multiplicative (AddCircle (1 : ℝ))) :=
    (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative (AddCircle (1 : ℝ)))).symm 1
  have h1 : ∀ s : ℝ, mulInvariantExp (I := 𝓘(ℝ)) (G := Multiplicative (AddCircle (1 : ℝ)))
      (s • e1) = Multiplicative.ofAdd (s : AddCircle (1 : ℝ)) := by
    have hcurve : IsMIntegralCurve (I := 𝓘(ℝ))
        (fun s : ℝ ↦ Multiplicative.ofAdd (s : AddCircle (1 : ℝ)))
        (mulInvariantVectorField (I := 𝓘(ℝ)) (G := Multiplicative (AddCircle (1 : ℝ))) e1) := by
      intro s
      have hderiv : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ)
          (fun r : ℝ ↦ Multiplicative.ofAdd (r : AddCircle (1 : ℝ))) s
          (ContinuousLinearMap.id ℝ ℝ) :=
        AddCircle.hasMFDerivAt_coe 1 s
      have hvf : mulInvariantVectorField (I := 𝓘(ℝ))
          (G := Multiplicative (AddCircle (1 : ℝ))) e1
          (Multiplicative.ofAdd (s : AddCircle (1 : ℝ))) =
          (tangentSpaceCastModel 𝓘(ℝ) (Multiplicative.ofAdd (s : AddCircle (1 : ℝ)))).symm 1 := by
        rw [mulInvariantVectorField]
        have hfun : (fun y : AddCircle (1 : ℝ) ↦ (s : AddCircle (1 : ℝ)) + y) =
            (· + (s : AddCircle (1 : ℝ))) := funext fun y ↦ add_comm _ _
        have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ)
            (fun y : Multiplicative (AddCircle (1 : ℝ)) ↦
              Multiplicative.ofAdd (s : AddCircle (1 : ℝ)) * y)
            (1 : Multiplicative (AddCircle (1 : ℝ))) = ContinuousLinearMap.id ℝ ℝ := by
          change mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle (1 : ℝ) ↦ (s : AddCircle (1 : ℝ)) + y)
            (0 : AddCircle (1 : ℝ)) = _
          rw [hfun]
          exact AddCircle.mfderiv_add_right 1 (s : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        rw [hmf]
        rfl
      have hsm : ContinuousLinearMap.id ℝ ℝ =
          (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ))
            (G := Multiplicative (AddCircle (1 : ℝ))) e1
            (Multiplicative.ofAdd (s : AddCircle (1 : ℝ)))) :=
        ContinuousLinearMap.ext fun r ↦ by
          rw [hvf]
          change r = r * (1 : ℝ)
          rw [mul_one]
      rw [← hsm]
      exact hderiv
    have huniq := eq_mulInvariantIntegralCurve (I := 𝓘(ℝ))
      (G := Multiplicative (AddCircle (1 : ℝ))) e1 (1 : Multiplicative (AddCircle (1 : ℝ)))
      rfl hcurve
    intro s
    rw [mulInvariantExp_smul, ← congrFun huniq s]
    rfl
  have hst : (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative (AddCircle (1 : ℝ)))).symm t =
      t • e1 := by
    change (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative (AddCircle (1 : ℝ)))).symm t =
      t • (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative (AddCircle (1 : ℝ)))).symm 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hst]
  exact h1 t

private theorem discreteTopology_bot {G : Type*} [TopologicalSpace G] [Group G] :
    DiscreteTopology (⊥ : Subgroup G) :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have hsub : ({x} : Set (⊥ : Subgroup G)) = Set.univ := by
      ext y; simp [Subsingleton.elim y x]
    rw [hsub]; exact isOpen_univ

/-- **Base case 1 (Mostow exponential intersection on the circle with trivial lattice)**:
`G = Multiplicative (AddCircle 1)` is a connected, compact, 1-dimensional solvable Lie group and
`Γ = ⊥` is a discrete cocompact subgroup, yet there is a nonzero `v` with
`mulInvariantExp v = 1 ∈ ⊥`. -/
theorem mostow_solvable_lattice_base_addCircle :
    let G := Multiplicative (AddCircle (1 : ℝ))
    1 ≤ Module.finrank ℝ ℝ ∧
      ConnectedSpace G ∧
      LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ) G) ∧
      DiscreteTopology (⊥ : Subgroup G) ∧
      CompactSpace (G ⧸ (⊥ : Subgroup G)) ∧
      ∃ v : GroupLieAlgebra 𝓘(ℝ) G, v ≠ 0 ∧
        mulInvariantExp (I := 𝓘(ℝ)) v ∈ (⊥ : Subgroup G) := by
  intro G
  have hconn : ConnectedSpace G :=
    QuotientAddGroup.mk_surjective.connectedSpace continuous_quotient_mk'
  have hcomm : IsMulCommutative G := ⟨⟨fun a b ↦ mul_comm a b⟩⟩
  have hab : IsLieAbelian (GroupLieAlgebra 𝓘(ℝ) G) := inferInstance
  have hsolv : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ) G) := inferInstance
  have hcomp : CompactSpace (G ⧸ (⊥ : Subgroup G)) :=
    QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk
  let v : GroupLieAlgebra 𝓘(ℝ) G := (tangentSpaceCastModel 𝓘(ℝ) (1 : G)).symm 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ) (1 : G)) h0
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  refine ⟨by rw [Module.finrank_self], hconn, hsolv, discreteTopology_bot, hcomp, v, hv_ne, ?_⟩
  rw [Subgroup.mem_bot, mulInvariantExp_multiplicative_addCircle]
  exact congrArg Multiplicative.ofAdd (AddCircle.coe_period (1 : ℝ))

/-- **Base case 2 (Mostow exponential intersection on `ℝ` with lattice `ℤ`)**: on
`G = Multiplicative ℝ` with cocompact discrete subgroup `Γ = AddSubgroup.zmultiples (1 : ℝ)`
viewed multiplicatively, there is a nonzero `v` with `mulInvariantExp v ∈ Γ`. -/
theorem mostow_solvable_lattice_base_real_zmultiples :
    let G := Multiplicative ℝ
    let Γ : Subgroup G :=
      { carrier := Multiplicative.ofAdd '' (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ)
        one_mem' := ⟨0, zero_mem _, rfl⟩
        mul_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, rfl⟩
        inv_mem' := by
          rintro _ ⟨a, ha, rfl⟩
          exact ⟨-a, neg_mem ha, rfl⟩ }
    1 ≤ Module.finrank ℝ ℝ ∧
      ConnectedSpace G ∧
      LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ, ℝ) G) ∧
      DiscreteTopology Γ ∧
      CompactSpace (G ⧸ Γ) ∧
      ∃ v : GroupLieAlgebra 𝓘(ℝ, ℝ) G, v ≠ 0 ∧ mulInvariantExp (I := 𝓘(ℝ, ℝ)) v ∈ Γ := by
  intro G Γ
  have hconn : ConnectedSpace G := inferInstanceAs (ConnectedSpace ℝ)
  have hcomm : IsMulCommutative G := ⟨⟨fun a b ↦ mul_comm a b⟩⟩
  have hab : IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, ℝ) G) := inferInstance
  have hsolv : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ, ℝ) G) := inferInstance
  have hdisc : DiscreteTopology Γ := by
    let e : (AddSubgroup.zmultiples (1 : ℝ)) ≃ₜ Γ :=
      { toFun := fun x ↦ ⟨Multiplicative.ofAdd x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨Multiplicative.toAdd y.1, by
          obtain ⟨a, ha, hya⟩ := y.2; simpa [← hya] using ha⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun :=
          ((continuous_id : Continuous (Multiplicative.ofAdd : ℝ → G)).comp
            continuous_subtype_val).subtype_mk (fun x ↦ ⟨x.1, x.2, rfl⟩)
        continuous_invFun :=
          ((continuous_id : Continuous (Multiplicative.toAdd : G → ℝ)).comp
            continuous_subtype_val).subtype_mk (fun y ↦ by
              obtain ⟨a, ha, hya⟩ := y.2
              have hto : Multiplicative.toAdd (y : G) = a :=
                (congrArg Multiplicative.toAdd hya.symm).trans (toAdd_ofAdd a)
              change Multiplicative.toAdd (y : G) ∈ AddSubgroup.zmultiples (1 : ℝ)
              rwa [hto]) }
    exact e.discreteTopology_iff.mp inferInstance
  have hcomp : CompactSpace (G ⧸ Γ) := by
    let q : AddCircle (1 : ℝ) → G ⧸ Γ :=
      Quotient.lift (fun x : ℝ ↦ (QuotientGroup.mk (s := Γ) (Multiplicative.ofAdd x) : G ⧸ Γ))
        fun x y h ↦ by
          have hmem : -x + y ∈ AddSubgroup.zmultiples (1 : ℝ) :=
            QuotientAddGroup.leftRel_apply.mp h
          exact QuotientGroup.eq.mpr ⟨-x + y, hmem, rfl⟩
    have hq_cont : Continuous q := continuous_quot_lift _
      (QuotientGroup.continuous_mk.comp (continuous_id : Continuous (Multiplicative.ofAdd : ℝ → G)))
    have hq_surj : Surjective q := fun y ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨((Multiplicative.toAdd x : ℝ) : AddCircle (1 : ℝ)), rfl⟩
    exact hq_surj.compactSpace hq_cont
  let v : GroupLieAlgebra 𝓘(ℝ, ℝ) G := (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : G)).symm 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : G)) h0
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  refine ⟨by rw [Module.finrank_self], hconn, hsolv, hdisc, hcomp, v, hv_ne, ?_⟩
  rw [mulInvariantExp_multiplicative_real]
  exact ⟨1, AddSubgroup.mem_zmultiples 1, rfl⟩

/-- **Sharpness counterexample 1 (cocompactness is sharp in Mostow's theorem)**:
on the connected 1-dimensional solvable Lie group `G = Multiplicative ℝ`, the trivial subgroup
`Γ = ⊥` is discrete (not cocompact), and there is NO nonzero `v` with `mulInvariantExp v ∈ ⊥`. -/
theorem not_mostow_solvable_lattice_of_not_cocompact :
    let G := Multiplicative ℝ
    1 ≤ Module.finrank ℝ ℝ ∧
      ConnectedSpace G ∧
      LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ, ℝ) G) ∧
      DiscreteTopology (⊥ : Subgroup G) ∧
      ¬ CompactSpace (G ⧸ (⊥ : Subgroup G)) ∧
      ¬ ∃ v : GroupLieAlgebra 𝓘(ℝ, ℝ) G, v ≠ 0 ∧
        mulInvariantExp (I := 𝓘(ℝ, ℝ)) v ∈ (⊥ : Subgroup G) := by
  intro G
  have hconn : ConnectedSpace G := inferInstanceAs (ConnectedSpace ℝ)
  have hcomm : IsMulCommutative G := ⟨⟨fun a b ↦ mul_comm a b⟩⟩
  have hab : IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, ℝ) G) := inferInstance
  have hsolv : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ, ℝ) G) := inferInstance
  have hnc : ¬ CompactSpace (G ⧸ (⊥ : Subgroup G)) := by
    intro hcomp
    let f : G ⧸ (⊥ : Subgroup G) → ℝ :=
      Quotient.lift (fun x : G ↦ Multiplicative.toAdd x) fun x y h ↦ by
        have hmem : x⁻¹ * y ∈ (⊥ : Subgroup G) := QuotientGroup.leftRel_apply.mp h
        rw [Subgroup.mem_bot, inv_mul_eq_one] at hmem
        exact congrArg Multiplicative.toAdd hmem
    have hf_cont : Continuous f := continuous_quot_lift _ continuous_id
    obtain ⟨C, hC⟩ := (hcomp.isCompact_univ.image hf_cont).isBounded.subset_closedBall 0
    have hmem : |C| + 1 ∈ Metric.closedBall (0 : ℝ) C :=
      hC ⟨QuotientGroup.mk (Multiplicative.ofAdd (|C| + 1)), mem_univ _, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity : 0 < |C| + 1)] at hmem
    linarith [le_abs_self C]
  refine ⟨by rw [Module.finrank_self], hconn, hsolv, discreteTopology_bot, hnc, ?_⟩
  rintro ⟨v, hv_ne, hv_mem⟩
  rw [Subgroup.mem_bot] at hv_mem
  have hv_eq : v = (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : G)).symm
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : G) v) :=
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : G)).symm_apply_apply v).symm
  rw [hv_eq, mulInvariantExp_multiplicative_real] at hv_mem
  have h0 : tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : G) v = 0 := congrArg Multiplicative.toAdd hv_mem
  exact hv_ne ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : G)).injective (h0.trans (map_zero _).symm))

/-- **Sharpness counterexample 2 (`1 ≤ dim G` is sharp in Mostow's theorem)**:
on the zero-dimensional connected compact solvable Lie group `G = Multiplicative (Fin 0 → ℝ)` with
discrete cocompact subgroup `Γ = ⊥`, there is NO nonzero Lie algebra vector `v`. -/
theorem not_mostow_solvable_lattice_of_dim_zero :
    let E0 := Fin 0 → ℝ
    let G := Multiplicative E0
    Module.finrank ℝ E0 = 0 ∧
      ConnectedSpace G ∧
      LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ, E0) G) ∧
      DiscreteTopology (⊥ : Subgroup G) ∧
      CompactSpace (G ⧸ (⊥ : Subgroup G)) ∧
      ¬ ∃ v : GroupLieAlgebra 𝓘(ℝ, E0) G, v ≠ 0 ∧
        mulInvariantExp (I := 𝓘(ℝ, E0)) v ∈ (⊥ : Subgroup G) := by
  intro E0 G
  have hcomm : IsMulCommutative G := ⟨⟨fun a b ↦ mul_comm a b⟩⟩
  have hab : IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, E0) G) := inferInstance
  have hsolv : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ, E0) G) := inferInstance
  have hcomp : CompactSpace (G ⧸ (⊥ : Subgroup G)) :=
    QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk
  refine ⟨by simp [E0], inferInstance, hsolv, discreteTopology_bot, hcomp, ?_⟩
  rintro ⟨v, hv_ne, _⟩
  exact hv_ne ((tangentSpaceCastModel 𝓘(ℝ, E0) (1 : G)).injective
    (Subsingleton.elim _ _))

/-- **Base case 3 (compact homogeneous Lorentzian closed geodesics on the flat `2`-torus)**:
`(AddCircle 1 × AddCircle 1, flatLorentzTorus2Metric)` is compact, connected, homogeneous, and
Lorentzian of signature `(1, 1)`, and admits both a spacelike and a timelike periodic closed
geodesic under standard Lean axioms. -/
theorem compact_homogeneous_lorentzian_base_flatTorus2 :
    IsHomogeneousPseudoRiemannian flatLorentzTorus2Metric ∧
      IsLorentzianMetric 1 flatLorentzTorus2Metric ∧
      CompactSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ∧
      ConnectedSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ∧
      flatLorentzTorus2Metric.HasSpacelikeClosedPseudoGeodesic ∧
      flatLorentzTorus2Metric.HasTimelikeClosedPseudoGeodesic := by
  have hhom : IsHomogeneousPseudoRiemannian flatLorentzTorus2Metric := by
    refine ⟨⟨fun p q ↦ ?_⟩⟩
    let d : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ^∞⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
      { toEquiv := Equiv.addRight (q - p)
        contMDiff_toFun :=
          (contMDiff_fst.add contMDiff_const).prodMk (contMDiff_snd.add contMDiff_const)
        contMDiff_invFun :=
          (contMDiff_fst.add contMDiff_const).prodMk (contMDiff_snd.add contMDiff_const) }
    refine ⟨⟨d, fun z u v ↦ ?_⟩, ?_⟩
    · have hprod : (d : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) →
            AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) =
          Prod.map (· + (q.1 - p.1)) (· + (q.2 - p.2)) := rfl
      have hmf : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) d z =
          ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        rw [hprod, mfderiv_prodMap
          ((contMDiff_add_right (I := 𝓘(ℝ)) (n := ∞) (a := q.1 - p.1)).mdifferentiable
            (by simp) z.1)
          ((contMDiff_add_right (I := 𝓘(ℝ)) (n := ∞) (a := q.2 - p.2)).mdifferentiable
            (by simp) z.2),
          AddCircle.mfderiv_add_right 1 (q.1 - p.1) z.1,
          AddCircle.mfderiv_add_right 1 (q.2 - p.2) z.2]
        ext ⟨a, b⟩ <;> rfl
      change flatLorentzTorus2Metric (d z) (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) d z u)
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) d z v) = flatLorentzTorus2Metric z u v
      rw [hmf, flatLorentzTorus2Metric_apply, flatLorentzTorus2Metric_apply]
      rfl
    · change p + (q - p) = q
      exact add_sub_cancel p q
  obtain ⟨hlor, hcomp, hconn, hsp, hti, _, _⟩ := flatLorentzTorus2Metric_witness
  exact ⟨hhom, hlor, hcomp, hconn, hsp, hti⟩

/-- **Sharpness counterexample 3 (compactness is sharp for homogeneous Lorentzian closed
geodesics)**: `(ℝ × ℝ, minkowskiPlaneMetric)` is connected, homogeneous, and Lorentzian of
signature `(1, 1)`, yet non-compact and admits no closed pseudo-Riemannian geodesic. -/
theorem not_closedGeodesic_of_not_compact_minkowski :
    IsHomogeneousPseudoRiemannian minkowskiPlaneMetric ∧
      IsLorentzianMetric 1 minkowskiPlaneMetric ∧
      ConnectedSpace (ℝ × ℝ) ∧
      ¬ CompactSpace (ℝ × ℝ) ∧
      ¬ minkowskiPlaneMetric.HasClosedPseudoGeodesic := by
  have hhom : IsHomogeneousPseudoRiemannian minkowskiPlaneMetric := by
    refine ⟨⟨fun p q ↦ ?_⟩⟩
    let d : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toEquiv := Equiv.addRight (q - p)
        contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
        contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const) }
    refine ⟨⟨d, fun z u v ↦ ?_⟩, add_sub_cancel p q⟩
    have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) d z = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id z).add_const (q - p)).fderiv
    change minkowskiPlaneMetric (d z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) d z u)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) d z v) = minkowskiPlaneMetric z u v
    rw [hmf, minkowskiPlaneMetric_apply, minkowskiPlaneMetric_apply]
    rfl
  obtain ⟨hlor, hnc, hno, _⟩ := minkowskiPlaneMetric_witness
  exact ⟨hhom, hlor, inferInstance, hnc, hno⟩

/-- **Sharpness counterexample 4 (Lorentzian signature is sharp for timelike closed geodesics)**:
`(AddCircle 1, circleRiemannianNondegenerateMetric)` is compact, connected, and homogeneous of
dimension `1` with Riemannian signature `(1, 0)`, and admits a spacelike closed geodesic but NO
timelike closed geodesic. -/
theorem not_timelikeClosedGeodesic_of_riemannian_circle :
    IsHomogeneousPseudoRiemannian circleRiemannianNondegenerateMetric ∧
      (∀ x, circleRiemannianNondegenerateMetric.signature x = (1, 0)) ∧
      CompactSpace (AddCircle (1 : ℝ)) ∧
      ConnectedSpace (AddCircle (1 : ℝ)) ∧
      circleRiemannianNondegenerateMetric.HasSpacelikeClosedPseudoGeodesic ∧
      ¬ circleRiemannianNondegenerateMetric.HasTimelikeClosedPseudoGeodesic := by
  have hhom : IsHomogeneousPseudoRiemannian circleRiemannianNondegenerateMetric := by
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y - x)
    refine ⟨ContMDiffNondegenerateMetric.circleRotationFlow t, ?_⟩
    change (t : AddCircle (1 : ℝ)) + x = y
    rw [ht, sub_add_cancel]
  obtain ⟨hsig, hcomp, hconn, hsp, hnti, _⟩ := circleRiemannianNondegenerateMetric_witness
  exact ⟨hhom, hsig, hcomp, hconn, hsp, hnti⟩

end ModelExamples

end PaperLib.Geometry.PseudoRiemannian.Homogeneous

end
