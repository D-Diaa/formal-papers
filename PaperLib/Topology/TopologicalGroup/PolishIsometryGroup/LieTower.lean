/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Algebra.Group.Quotient

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

/-!
# Local Compactness of Quotients in Projective Lie Towers

This module proves an abstract local-compactness criterion for quotients arising from projective
towers of finite-dimensional smooth real Lie groups: given a first-countable topological group `G`,
an antitone sequence of open subgroups `O : ℕ → Subgroup G`, finite-dimensional smooth real Lie
groups `L n`, and continuous homomorphisms `φ n : O n →* L n` that separate points on `⋂ n, O n`
and satisfy sequential completeness along the tower, the quotient `O 0 ⧸ (φ 0).ker` is locally
compact.

The proof constructs one-parameter subgroups in `O 0` by lifting coherent Lie-algebra sequences
through the stabilizing images of the closed-subgroup Lie algebras `Lie(H_N)` in the finite
partial products `P_N = L_0 × ⋯ × L_N`, applies the inverse function theorem to the ordered
exponential product of a basis of the stabilized Lie subalgebra `𝔨_0 ≤ Lie(L_0)` (without using
the Baker–Campbell–Hausdorff formula), and uses Cartan's local exponential chart to cover an open
identity neighborhood modulo `(φ 0).ker` by a compact cube.

## Main declarations

* `PaperLib.TopologicalGroup.locallyCompactSpace_quotient_ker_of_lieTower`: local compactness of
  `O 0 ⧸ (φ 0).ker` for a complete point-separating Lie tower.

## References

* A. Kwiatkowska and S. Solecki, *Isometry groups of locally compact separable metric spaces*,
  Trans. Amer. Math. Soc. **363** (2011), no. 9, 4807–4823, Section 3,
  DOI `10.1090/S0002-9947-2011-05315-8`.
* D. Montgomery and L. Zippin, *Topological Transformation Groups*, Interscience, New York, 1955.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd edition, Springer, 2013, Theorem 20.12.
-/

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

namespace PaperLib.TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section LieHelpers

/-! ### Section 1: Small Cartan charts, ordered products, and stabilizing chains -/

/-- Strengthened local Cartan chart: near the identity of a finite-dimensional real Lie group,
every element of a closed subgroup `K` is `lieExp X` for a vector `X ∈ Lie(K)` of norm `< δ`. -/
private theorem exists_mem_nhds_one_of_isClosed_subgroup_norm_lt
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ x ∈ U, x ∈ K →
      ∃ X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K,
        ‖X‖ < δ ∧ lieExp (I := I) X = x := by
  let p : Submodule ℝ (LeftInvariantDerivation I G) :=
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  obtain ⟨q, ε, _, hε, hsep, hf⟩ :=
    TauCeti.Lie.exists_complement_data_of_isClosed_subgroup (I := I) hK
  let A : Set (p × q) := Metric.ball (0 : p) δ ×ˢ Metric.ball (0 : q) ε
  have hA : A ∈ 𝓝 (0 : p × q) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds (0 : p) hδ)
      (Metric.ball_mem_nhds (0 : q) hε)
  have hinv_one : (hf.localInverse (1 : G) : p × q) = 0 := by
    have h := hf.localInverse_left_inv (x' := (0 : p × q)) hf.localInverse_mem_target
    simpa only [Submodule.lieExpMulLieExp_zero] using h
  have hsource : (1 : G) ∈ hf.localInverse.source := by
    simpa only [Submodule.lieExpMulLieExp_zero] using hf.localInverse_mem_source
  let U : Set G := hf.localInverse.source ∩ hf.localInverse ⁻¹' A
  have hU : U ∈ 𝓝 (1 : G) := by
    apply Filter.inter_mem (hf.localInverse_open_source.mem_nhds hsource)
    have hA' : A ∈ 𝓝 (hf.localInverse (Submodule.lieExpMulLieExp p q 0)) := by
      rw [Submodule.lieExpMulLieExp_zero, hinv_one]
      exact hA
    simpa only [Submodule.lieExpMulLieExp_zero] using
      hf.contMDiffAt_localInverse.continuousAt.preimage_mem_nhds hA'
  refine ⟨U, hU, fun x hxU hxK ↦ ?_⟩
  let z : p × q := hf.localInverse x
  have hzprod : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
      lieExp (I := I) (z.2 : LeftInvariantDerivation I G) = x := by
    simpa only [z, Function.comp_apply, Submodule.lieExpMulLieExp_apply] using
      hf.localInverse_right_inv hxU.1
  have hz1norm : ‖(z.1 : LeftInvariantDerivation I G)‖ < δ := by
    have h1 : z.1 ∈ Metric.ball (0 : p) δ := hxU.2.1
    simpa only [Metric.mem_ball, dist_zero_right, Submodule.norm_coe] using h1
  have hz2norm : ‖(z.2 : LeftInvariantDerivation I G)‖ < ε := by
    have h2 : z.2 ∈ Metric.ball (0 : q) ε := hxU.2.2
    simpa only [Metric.mem_ball, dist_zero_right, Submodule.norm_coe] using h2
  have hz1p : (z.1 : LeftInvariantDerivation I G) ∈
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K :=
    (LieSubalgebra.mem_toSubmodule _).mp z.1.property
  have hz1K : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) ∈ K :=
    TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK hz1p
  have hz2K : lieExp (I := I) (z.2 : LeftInvariantDerivation I G) ∈ K := by
    have h1 := K.mul_mem (K.inv_mem hz1K) (hzprod.symm ▸ hxK)
    rwa [inv_mul_cancel_left] at h1
  have hz2_zero : (z.2 : LeftInvariantDerivation I G) = 0 := (hsep z.2 z.2.2 hz2norm).mp hz2K
  refine ⟨(z.1 : LeftInvariantDerivation I G), hz1p, hz1norm, ?_⟩
  rw [← hzprod, hz2_zero, lieExp_zero, mul_one]

/-- Ordered product of a tuple `f : Fin n → G` in a monoid `G`. -/
private def finProd {G : Type*} [Monoid G] : ∀ n : ℕ, (Fin n → G) → G
  | 0, _ => 1
  | n + 1, f => f 0 * finProd n (fun i ↦ f i.succ)

private lemma finProd_map {G G' : Type*} [Monoid G] [Monoid G'] (φ : G →* G') :
    ∀ (n : ℕ) (f : Fin n → G), φ (finProd n f) = finProd n (fun i ↦ φ (f i))
  | 0, _ => map_one φ
  | n + 1, f => by simp only [finProd, map_mul, finProd_map φ n]

private lemma finProd_one {G : Type*} [Monoid G] :
    ∀ n : ℕ, finProd n (fun _ ↦ (1 : G)) = 1
  | 0 => rfl
  | n + 1 => by simp [finProd, finProd_one n]

private lemma finProd_single {G : Type*} [Monoid G] :
    ∀ (n : ℕ) (j : Fin n) (x : G),
      finProd n (fun k ↦ if k = j then x else 1) = x
  | 0, j, _ => j.elim0
  | n + 1, j, x => by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [finProd, ↓reduceIte, Fin.succ_ne_zero, finProd_one, mul_one]
    · simp only [finProd, (Fin.succ_ne_zero i).symm, ↓reduceIte, one_mul, Fin.succ_inj,
        finProd_single n i x]

private lemma finProd_mem {G : Type*} [Group G] (K : Subgroup G) :
    ∀ (n : ℕ) (f : Fin n → G), (∀ i, f i ∈ K) → finProd n f ∈ K
  | 0, _, _ => K.one_mem
  | n + 1, _, hf => K.mul_mem (hf 0) (finProd_mem K n _ fun i ↦ hf i.succ)

private lemma continuous_finProd {X G : Type*} [TopologicalSpace X] [Monoid G]
    [TopologicalSpace G] [ContinuousMul G] :
    ∀ (n : ℕ) (f : Fin n → X → G), (∀ i, Continuous (f i)) →
      Continuous (fun x ↦ finProd n (fun i ↦ f i x))
  | 0, _, _ => continuous_const
  | n + 1, f, hf => (hf 0).mul (continuous_finProd n (fun i ↦ f i.succ) fun i ↦ hf i.succ)

private lemma contMDiff_finProd_lieExp
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] :
    ∀ (n : ℕ) (e : Fin n → LeftInvariantDerivation I G),
      ContMDiff (modelWithCornersSelf ℝ (Fin n → ℝ)) I ∞
        (fun t : Fin n → ℝ ↦ finProd n (fun j ↦ lieExp (I := I) (t j • e j)))
  | 0, _ => contMDiff_const
  | n + 1, e => by
    have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    have h0 : ContMDiff (modelWithCornersSelf ℝ (Fin (n + 1) → ℝ)) I ∞
        (fun t : Fin (n + 1) → ℝ ↦ lieExp (I := I) (t 0 • e 0)) := by
      have hlin : ContDiff ℝ ∞ (fun t : Fin (n + 1) → ℝ ↦ t 0 • e 0) :=
        (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) (0 : Fin (n + 1))).smul contDiff_const
      exact (contMDiff_lieExp (I := I) (G := G)).comp hlin.contMDiff
    have htail_proj : ContDiff ℝ ∞
        (fun t : Fin (n + 1) → ℝ ↦ (fun i : Fin n ↦ t i.succ)) :=
      contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) i.succ
    have htail := (contMDiff_finProd_lieExp n (fun i ↦ e i.succ)).comp htail_proj.contMDiff
    exact h0.mul htail

/-- Inverse-function-theorem local surjectivity of the ordered exponential product of a basis of a
subspace `p ≤ Lie(G)` whose local logarithms stay inside `p`. -/
private theorem exists_pos_subset_image_finProd_lieExp
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    (p : Submodule ℝ (LeftInvariantDerivation I G)) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ p)
    (hp_loc : ∀ᶠ t in 𝓝 (0 : Fin n → ℝ),
      lieLog (I := I) (G := G)
        (finProd n (fun j ↦ lieExp (I := I) (t j • (b j : LeftInvariantDerivation I G)))) ∈ p) :
    ∃ δ > 0, ∃ r > 0, ∀ Y : LeftInvariantDerivation I G, Y ∈ p → ‖Y‖ < r →
      ∃ t ∈ Metric.closedBall (0 : Fin n → ℝ) δ,
        finProd n (fun j ↦ lieExp (I := I) (t j • (b j : LeftInvariantDerivation I G))) =
          lieExp (I := I) Y := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let f : (Fin n → ℝ) → G := fun t ↦
    finProd n (fun j ↦ lieExp (I := I) (t j • (b j : LeftInvariantDerivation I G)))
  have hf_zero : f 0 = 1 := by
    simp [f, finProd_one]
  have hf_smooth : ContMDiff (modelWithCornersSelf ℝ (Fin n → ℝ)) I ∞ f :=
    contMDiff_finProd_lieExp n (fun j ↦ (b j : LeftInvariantDerivation I G))
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl p
  let π : LeftInvariantDerivation I G →L[ℝ] p :=
    (Submodule.projectionOnto p q hpq).toContinuousLinearMap
  have hπ_mem : ∀ X ∈ p, (π X : LeftInvariantDerivation I G) = X := fun X hX ↦ by
    change ((Submodule.projectionOnto p q hpq X : p) : LeftInvariantDerivation I G) = X
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hpq ⟨X, hX⟩)
  let F : (Fin n → ℝ) → p := fun t ↦ π (lieLog (I := I) (G := G) (f t))
  have hlogf_smooth : ContDiffAt ℝ ∞ (fun t ↦ lieLog (I := I) (G := G) (f t)) 0 := by
    have hcomp : ContMDiffAt (modelWithCornersSelf ℝ (Fin n → ℝ))
        (modelWithCornersSelf ℝ (LeftInvariantDerivation I G)) ∞
        (fun t ↦ lieLog (I := I) (G := G) (f t)) 0 :=
      (contMDiffAt_lieLog_one (I := I) (G := G)).comp_of_eq hf_smooth.contMDiffAt hf_zero
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hF_smooth : ContDiffAt ℝ ∞ F 0 :=
    π.contDiff.contDiffAt.comp 0 hlogf_smooth
  have hF_zero : F 0 = 0 := by
    simp [F, hf_zero]
  let L_equiv : (Fin n → ℝ) ≃L[ℝ] p := b.equivFun.symm.toContinuousLinearEquiv
  have hF_deriv : HasFDerivAt F (L_equiv : (Fin n → ℝ) →L[ℝ] p) 0 := by
    have hF_diff : DifferentiableAt ℝ F 0 := hF_smooth.differentiableAt (by simp)
    have h_eq : fderiv ℝ F 0 = (L_equiv : (Fin n → ℝ) →L[ℝ] p) := by
      apply ContinuousLinearMap.ext
      intro t
      have hsingle : ∀ j : Fin n,
          (fderiv ℝ F 0) (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) = b j := fun j ↦ by
        let ej : Fin n → ℝ := Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)
        have hline_f : ∀ s : ℝ, f (s • ej) =
            lieExp (I := I) (s • (b j : LeftInvariantDerivation I G)) := fun s ↦ by
          have hfun : (fun k : Fin n ↦
              lieExp (I := I) (((s • ej) k) • (b k : LeftInvariantDerivation I G))) =
              (fun k : Fin n ↦ if k = j then
                lieExp (I := I) (s • (b j : LeftInvariantDerivation I G)) else 1) := by
            funext k
            by_cases hkj : k = j
            · subst hkj; simp [ej]
            · simp [ej, hkj]
          dsimp only [f]
          rw [hfun, finProd_single]
        have hline_ev : (fun s : ℝ ↦ F (s • ej)) =ᶠ[𝓝 (0 : ℝ)]
            (fun s : ℝ ↦ s • b j) := by
          have htend : Tendsto (fun s : ℝ ↦ s • (b j : LeftInvariantDerivation I G))
              (𝓝 (0 : ℝ)) (𝓝 (0 : LeftInvariantDerivation I G)) := by
            have hc : Continuous (fun s : ℝ ↦ s • (b j : LeftInvariantDerivation I G)) :=
              continuous_id.smul continuous_const
            have h0 : (0 : ℝ) • (b j : LeftInvariantDerivation I G) = 0 := zero_smul ℝ _
            exact h0 ▸ hc.tendsto (0 : ℝ)
          filter_upwards [htend.eventually (eventually_lieLog_lieExp (I := I) (G := G))] with s hs
          dsimp only [F]
          rw [hline_f s, hs]
          apply Subtype.ext
          rw [hπ_mem _ (p.smul_mem s (b j).2)]
          rfl
        have hd1 : HasDerivAt (fun s : ℝ ↦ F (s • ej)) (b j) 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const (b j)).congr_deriv
            (one_smul ℝ (b j))).congr_of_eventuallyEq hline_ev
        have hd2 : HasDerivAt (fun s : ℝ ↦ F (s • ej)) ((fderiv ℝ F 0) ej) 0 := by
          have hs : HasDerivAt (fun s : ℝ ↦ s • ej) ej 0 :=
            ((hasDerivAt_id (0 : ℝ)).smul_const ej).congr_deriv (one_smul ℝ ej)
          exact hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
        exact hd2.unique hd1
      have ht_sum : t = ∑ j : Fin n, t j • Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [ht_sum]
      conv_rhs => rw [ht_sum]
      simp only [map_sum, map_smul, hsingle]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      change b j = b.equivFun.symm (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ))
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext k
      simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    simpa [h_eq] using hF_diff.hasFDerivAt
  let φ : OpenPartialHomeomorph (Fin n → ℝ) p :=
    hF_smooth.toOpenPartialHomeomorph F hF_deriv (by simp)
  have h0_src : (0 : Fin n → ℝ) ∈ φ.source :=
    hF_smooth.mem_toOpenPartialHomeomorph_source hF_deriv (by simp)
  have hφ_apply : ∀ t, φ t = F t := fun _ ↦ rfl
  have hexplog_ev : ∀ᶠ t in 𝓝 (0 : Fin n → ℝ),
      lieExp (I := I) (lieLog (I := I) (G := G) (f t)) = f t := by
    have htend : Tendsto f (𝓝 (0 : Fin n → ℝ)) (𝓝 (1 : G)) := by
      simpa [hf_zero] using hf_smooth.continuous.tendsto (0 : Fin n → ℝ)
    exact htend.eventually (eventually_lieExp_lieLog (I := I) (G := G))
  have hgood : {t : Fin n → ℝ | t ∈ φ.source ∧ lieLog (I := I) (G := G) (f t) ∈ p ∧
      lieExp (I := I) (lieLog (I := I) (G := G) (f t)) = f t} ∈ 𝓝 (0 : Fin n → ℝ) :=
    Filter.inter_mem (φ.open_source.mem_nhds h0_src) (Filter.inter_mem hp_loc hexplog_ev)
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp hgood
  let δ : ℝ := δ' / 2
  have hδ_pos : 0 < δ := half_pos hδ'_pos
  have hcb_sub : Metric.closedBall (0 : Fin n → ℝ) δ ⊆
      {t | t ∈ φ.source ∧ lieLog (I := I) (G := G) (f t) ∈ p ∧
        lieExp (I := I) (lieLog (I := I) (G := G) (f t)) = f t} :=
    (Metric.closedBall_subset_ball (half_lt_self hδ'_pos)).trans hδ'_sub
  have himg_open : IsOpen (φ '' Metric.ball (0 : Fin n → ℝ) δ) :=
    φ.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hcb_sub.trans fun _ h ↦ h.1))
  have h0_img : (0 : p) ∈ φ '' Metric.ball (0 : Fin n → ℝ) δ :=
    ⟨0, Metric.mem_ball_self hδ_pos, by rw [hφ_apply, hF_zero]⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (himg_open.mem_nhds h0_img)
  refine ⟨δ, hδ_pos, r, hr_pos, fun Y hYp hYr ↦ ?_⟩
  have hY_ball : (⟨Y, hYp⟩ : p) ∈ Metric.ball (0 : p) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hYr
  obtain ⟨t, ht_ball, ht_eq⟩ := hr_sub hY_ball
  have ht_cb : t ∈ Metric.closedBall (0 : Fin n → ℝ) δ := Metric.ball_subset_closedBall ht_ball
  have ht_good := hcb_sub ht_cb
  refine ⟨t, ht_cb, ?_⟩
  have hlog_eq : lieLog (I := I) (G := G) (f t) = Y := by
    have h1 : (F t : LeftInvariantDerivation I G) = Y := congrArg Subtype.val ht_eq
    rw [← hπ_mem _ ht_good.2.1]
    exact h1
  rw [← hlog_eq, ht_good.2.2]

/-- An antitone sequence of submodules of a finite-dimensional real vector space stabilizes. -/
private theorem exists_antitone_submodule_stabilizes {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : ℕ → Submodule ℝ V) (hS : Antitone S) :
    ∃ N : ℕ, ∀ n ≥ N, S n = S N := by
  classical
  have hne : ∃ k : ℕ, ∃ n : ℕ, Module.finrank ℝ (S n) = k := ⟨Module.finrank ℝ (S 0), 0, rfl⟩
  let k₀ : ℕ := Nat.find hne
  obtain ⟨N, hN⟩ := Nat.find_spec hne
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : S n ≤ S N := hS hn
  have hfr_le : Module.finrank ℝ (S n) ≤ Module.finrank ℝ (S N) := Submodule.finrank_mono hle
  have hfr_ge : k₀ ≤ Module.finrank ℝ (S n) := Nat.find_min' hne ⟨n, rfl⟩
  exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hfr_le (hN ▸ hfr_ge))

/-- First-countability of any charted space over a first-countable model space. -/
private theorem firstCountableTopology_of_chartedSpace {H G : Type*}
    [TopologicalSpace H] [FirstCountableTopology H]
    [TopologicalSpace G] [ChartedSpace H G] :
    FirstCountableTopology G := by
  refine ⟨fun x ↦ ?_⟩
  let e := chartAt H x
  have hx : x ∈ e.source := mem_chart_source H x
  have hsub : Filter.map (Subtype.val : e.source → G) (𝓝 (⟨x, hx⟩ : e.source)) = 𝓝 x := by
    rw [map_nhds_subtype_val, e.open_source.nhdsWithin_eq hx]
  have hfc_src : FirstCountableTopology e.source :=
    e.toHomeomorphSourceTarget.isEmbedding.firstCountableTopology
  rw [← hsub]
  have _ : (𝓝 (⟨x, hx⟩ : e.source)).IsCountablyGenerated :=
    @FirstCountableTopology.nhds_generated_countable _ _ hfc_src ⟨x, hx⟩
  infer_instance

end LieHelpers

noncomputable section TowerProducts

/-! ### Section 2: Finite partial products of a sequence of real Lie groups -/

private def TowerModel (d : ℕ → ℕ) : ℕ → Type
  | 0 => EuclideanSpace ℝ (Fin (d 0))
  | n + 1 => TowerModel d n × EuclideanSpace ℝ (Fin (d (n + 1)))

private def TowerModelH (d : ℕ → ℕ) : ℕ → Type
  | 0 => EuclideanSpace ℝ (Fin (d 0))
  | n + 1 => ModelProd (TowerModelH d n) (EuclideanSpace ℝ (Fin (d (n + 1))))

private instance instNormedAddCommGroupTowerModel (d : ℕ → ℕ) :
    ∀ n, NormedAddCommGroup (TowerModel d n)
  | 0 => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin (d 0))))
  | n + 1 =>
      let _ := instNormedAddCommGroupTowerModel d n
      inferInstanceAs (NormedAddCommGroup (TowerModel d n × EuclideanSpace ℝ (Fin (d (n + 1)))))

private instance instNormedSpaceTowerModel (d : ℕ → ℕ) :
    ∀ n, NormedSpace ℝ (TowerModel d n)
  | 0 => inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin (d 0))))
  | n + 1 =>
      let _ := instNormedSpaceTowerModel d n
      inferInstanceAs (NormedSpace ℝ (TowerModel d n × EuclideanSpace ℝ (Fin (d (n + 1)))))

private instance instFiniteDimensionalTowerModel (d : ℕ → ℕ) :
    ∀ n, FiniteDimensional ℝ (TowerModel d n)
  | 0 => inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (d 0))))
  | n + 1 =>
      let _ := instFiniteDimensionalTowerModel d n
      inferInstanceAs (FiniteDimensional ℝ (TowerModel d n × EuclideanSpace ℝ (Fin (d (n + 1)))))

private instance instTopologicalSpaceTowerModelH (d : ℕ → ℕ) :
    ∀ n, TopologicalSpace (TowerModelH d n)
  | 0 => inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin (d 0))))
  | n + 1 =>
      let _ := instTopologicalSpaceTowerModelH d n
      inferInstanceAs
        (TopologicalSpace (ModelProd (TowerModelH d n) (EuclideanSpace ℝ (Fin (d (n + 1))))))

private instance instFirstCountableTopologyTowerModelH (d : ℕ → ℕ) :
    ∀ n, FirstCountableTopology (TowerModelH d n)
  | 0 => inferInstanceAs (FirstCountableTopology (EuclideanSpace ℝ (Fin (d 0))))
  | n + 1 =>
      let _ := instFirstCountableTopologyTowerModelH d n
      inferInstanceAs
        (FirstCountableTopology (TowerModelH d n × EuclideanSpace ℝ (Fin (d (n + 1)))))

private def TowerModelCorner (d : ℕ → ℕ) :
    ∀ n, ModelWithCorners ℝ (TowerModel d n) (TowerModelH d n)
  | 0 => 𝓡 (d 0)
  | n + 1 => (TowerModelCorner d n).prod (𝓡 (d (n + 1)))

private def TProd (L : ℕ → Type*) : ℕ → Type _
  | 0 => L 0
  | n + 1 => TProd L n × L (n + 1)

private instance instGroupTProd (L : ℕ → Type*) [∀ n, Group (L n)] : ∀ n, Group (TProd L n)
  | 0 => inferInstanceAs (Group (L 0))
  | n + 1 =>
      let _ := instGroupTProd L n
      inferInstanceAs (Group (TProd L n × L (n + 1)))

private instance instTopologicalSpaceTProd (L : ℕ → Type*) [∀ n, TopologicalSpace (L n)] :
    ∀ n, TopologicalSpace (TProd L n)
  | 0 => inferInstanceAs (TopologicalSpace (L 0))
  | n + 1 =>
      let _ := instTopologicalSpaceTProd L n
      inferInstanceAs (TopologicalSpace (TProd L n × L (n + 1)))

private instance instT2SpaceTProd (L : ℕ → Type*) [∀ n, TopologicalSpace (L n)]
    [∀ n, T2Space (L n)] : ∀ n, T2Space (TProd L n)
  | 0 => inferInstanceAs (T2Space (L 0))
  | n + 1 =>
      let _ := instT2SpaceTProd L n
      inferInstanceAs (T2Space (TProd L n × L (n + 1)))

private instance instChartedSpaceTProd (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, TopologicalSpace (L n)] [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)] :
    ∀ n, ChartedSpace (TowerModelH d n) (TProd L n)
  | 0 => inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin (d 0))) (L 0))
  | n + 1 =>
      let _ := instChartedSpaceTProd d L n
      inferInstanceAs
        (ChartedSpace (ModelProd (TowerModelH d n) (EuclideanSpace ℝ (Fin (d (n + 1)))))
          (TProd L n × L (n + 1)))

private instance instLieGroupTProd (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)]
    [∀ n, LieGroup (𝓡 (d n)) ∞ (L n)] :
    ∀ n, LieGroup (TowerModelCorner d n) ∞ (TProd L n)
  | 0 => inferInstanceAs (LieGroup (𝓡 (d 0)) ∞ (L 0))
  | n + 1 =>
      let _ := instLieGroupTProd d L n
      inferInstanceAs (LieGroup ((TowerModelCorner d n).prod (𝓡 (d (n + 1)))) ∞
        (TProd L n × L (n + 1)))

private def towerStepProj (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)] (n : ℕ) :
    ContMDiffMonoidMorphism (TowerModelCorner d (n + 1)) (TowerModelCorner d n) ∞
      (TProd L (n + 1)) (TProd L n) :=
  ContMDiffMonoidMorphism.fst (I := TowerModelCorner d n) (I' := 𝓡 (d (n + 1)))

private lemma towerStepProj_apply (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)] (n : ℕ) (x : TProd L (n + 1)) :
    towerStepProj d L n x = x.1 :=
  congrFun ContMDiffMonoidMorphism.coe_fst x

private def towerProj (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)] (m : ℕ) :
    ∀ (n : ℕ), m ≤ n →
      ContMDiffMonoidMorphism (TowerModelCorner d n) (TowerModelCorner d m) ∞
        (TProd L n) (TProd L m)
  | 0, h => by
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
      exact ContMDiffMonoidMorphism.id
  | n + 1, h =>
      if hm : m = n + 1 then
        hm ▸ ContMDiffMonoidMorphism.id
      else
        (towerProj d L m n (Nat.le_of_lt_succ (lt_of_le_of_ne h hm))).comp (towerStepProj d L n)

private lemma towerProj_refl (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)] (m : ℕ) :
    towerProj d L m m le_rfl = ContMDiffMonoidMorphism.id := by
  cases m with
  | zero => rfl
  | succ n => simp [towerProj]

private lemma towerProj_succ (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)] {m n : ℕ} (h : m ≤ n) :
    towerProj d L m (n + 1) (Nat.le_succ_of_le h) =
      (towerProj d L m n h).comp (towerStepProj d L n) := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [towerProj, hne]

private lemma towerProj_comp (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)]
    {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    (towerProj d L l m h₁).comp (towerProj d L m n h₂) =
      towerProj d L l n (h₁.trans h₂) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
    obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h₁
    exact DFunLike.ext _ _ fun _ ↦ by simp [towerProj_refl]
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm
      rw [towerProj_refl]
      exact DFunLike.ext _ _ fun _ ↦ by simp
    · have h₂' : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hm)
      have hl' : l ≤ n := h₁.trans h₂'
      rw [towerProj_succ d L h₂', towerProj_succ d L hl']
      exact DFunLike.ext _ _ fun x ↦ by
        simpa only [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply] using
          DFunLike.congr_fun (ih h₂') (towerStepProj d L n x)

private def towerLast (L : ℕ → Type*) [∀ n, Group (L n)] : ∀ n, TProd L n →* L n
  | 0 => MonoidHom.id (L 0)
  | _ + 1 => MonoidHom.snd _ _

private lemma continuous_towerLast (L : ℕ → Type*) [∀ n, Group (L n)]
    [∀ n, TopologicalSpace (L n)] : ∀ n, Continuous (towerLast L n)
  | 0 => continuous_id
  | _ + 1 => continuous_snd

private def towerPhi {G : Type*} [Group G] (O : ℕ → Subgroup G) (hO_anti : Antitone O)
    (L : ℕ → Type*) [∀ n, Group (L n)] (φ : ∀ n, O n →* L n) :
    ∀ n, O n →* TProd L n
  | 0 => φ 0
  | n + 1 => (towerPhi O hO_anti L φ n |>.comp
      (Subgroup.inclusion (hO_anti (Nat.le_succ n)))).prod (φ (n + 1))

private lemma continuous_towerPhi {G : Type*} [Group G] [TopologicalSpace G]
    (O : ℕ → Subgroup G) (hO_anti : Antitone O)
    (L : ℕ → Type*) [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    (φ : ∀ n, O n →* L n) (hφ : ∀ n, Continuous (φ n)) :
    ∀ n, Continuous (towerPhi O hO_anti L φ n)
  | 0 => hφ 0
  | n + 1 =>
    ((continuous_towerPhi O hO_anti L φ hφ n).comp
      (continuous_subtype_val.subtype_mk _)).prodMk (hφ (n + 1))

private lemma towerLast_towerPhi {G : Type*} [Group G] (O : ℕ → Subgroup G)
    (hO_anti : Antitone O) (L : ℕ → Type*) [∀ n, Group (L n)] (φ : ∀ n, O n →* L n) :
    ∀ (n : ℕ) (g : O n), towerLast L n (towerPhi O hO_anti L φ n g) = φ n g
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma towerProj_towerPhi {G : Type*} [Group G] (O : ℕ → Subgroup G)
    (hO_anti : Antitone O) (d : ℕ → ℕ) (L : ℕ → Type*)
    [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)]
    [∀ n, LieGroup (𝓡 (d n)) ∞ (L n)] (φ : ∀ n, O n →* L n) :
    ∀ {m n : ℕ} (h : m ≤ n) (g : O n),
      towerProj d L m n h (towerPhi O hO_anti L φ n g) =
        towerPhi O hO_anti L φ m ⟨g.1, hO_anti h g.2⟩
  | m, 0, h, g => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    rw [towerProj_refl, ContMDiffMonoidMorphism.coe_id, id_eq]
  | m, n + 1, h, g => by
    by_cases hm : m = n + 1
    · subst hm
      rw [towerProj_refl, ContMDiffMonoidMorphism.coe_id, id_eq]
    · have h' : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
      rw [towerProj_succ d L h', ContMDiffMonoidMorphism.coe_comp, Function.comp_apply]
      have hstep : towerStepProj d L n (towerPhi O hO_anti L φ (n + 1) g) =
          towerPhi O hO_anti L φ n ⟨g.1, hO_anti (Nat.le_succ n) g.2⟩ := by
        rw [towerStepProj_apply]
        rfl
      rw [hstep]
      exact towerProj_towerPhi O hO_anti d L φ h' ⟨g.1, hO_anti (Nat.le_succ n) g.2⟩

end TowerProducts

section MainTheorem

/-! ### Section 3: Local compactness of the base quotient in a Lie tower -/

public section

/-- **Abstract Lie-tower local compactness theorem**: if `O : ℕ → Subgroup G` is an antitone
sequence of open subgroups of a first-countable topological group `G`, `L n` are finite-dimensional
smooth real Lie groups, and `φ n : O n →* L n` are continuous homomorphisms separating points on
`⋂ n, O n` and satisfying sequential completeness along the tower, then `O 0 ⧸ (φ 0).ker` is
locally compact. -/
theorem locallyCompactSpace_quotient_ker_of_lieTower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G]
    (O : ℕ → Subgroup G) (hO_open : ∀ n, IsOpen (O n : Set G)) (hO_anti : Antitone O)
    (d : ℕ → ℕ) (L : ℕ → Type*) [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, T2Space (L n)] [∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n)]
    [∀ n, LieGroup (𝓡 (d n)) ∞ (L n)]
    (φ : ∀ n, O n →* L n) (hφ_cont : ∀ n, Continuous (φ n))
    (hsep : ∀ g : G, (∀ n, g ∈ O n) → (∀ n (h : g ∈ O n), φ n ⟨g, h⟩ = 1) → g = 1)
    (hcomp : ∀ (g : ℕ → G) (y : ∀ n, L n) (hg : ∀ n, g n ∈ O n),
      (∀ n, Tendsto (fun k ↦ φ n ⟨g (n + k), hO_anti (Nat.le_add_right n k) (hg (n + k))⟩)
        atTop (𝓝 (y n))) →
      ∃ g₀ : G, (∀ n, g₀ ∈ O n) ∧ Tendsto g atTop (𝓝 g₀) ∧
        ∀ n (h : g₀ ∈ O n), φ n ⟨g₀, h⟩ = y n) :
    LocallyCompactSpace (O 0 ⧸ (φ 0).ker) := by
  classical
  have _ : ∀ N, IsTopologicalGroup (TProd L N) := fun N ↦
    topologicalGroup_of_lieGroup (TowerModelCorner d N) ∞
  -- Step 1: Antitone neighborhood basis of `1` in `G` and closed subgroups `A N k`, `H N`.
  obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 (1 : G))
  let Udiag : ℕ → ℕ → Set G := fun N k ↦ (O (N + k) : Set G) ∩ U k
  have hUdiag_anti : ∀ N, Antitone (Udiag N) := fun N k₁ k₂ hk x hx ↦
    ⟨hO_anti (Nat.add_le_add_left hk N) hx.1, hU_basis.antitone hk hx.2⟩
  have hUdiag_sub_O : ∀ N k, Udiag N k ⊆ (O N : Set G) := fun N k x hx ↦
    hO_anti (Nat.le_add_right N k) hx.1
  have hUdiag_nhds : ∀ N k, Udiag N k ∈ 𝓝 (1 : G) := fun N k ↦
    Filter.inter_mem ((hO_open (N + k)).mem_nhds (O (N + k)).one_mem) (hU_basis.mem k)
  let Φ : ∀ n, O n →* TProd L n := towerPhi O hO_anti L φ
  have hΦ_cont : ∀ n, Continuous (Φ n) := continuous_towerPhi O hO_anti L φ hφ_cont
  let A : ∀ N, ℕ → Subgroup (TProd L N) := fun N k ↦
    (((Subgroup.closure (Udiag N k)).subgroupOf (O N)).map (Φ N)).topologicalClosure
  have hA_closed : ∀ N k, IsClosed (A N k : Set (TProd L N)) := fun N k ↦
    Subgroup.isClosed_topologicalClosure _
  have hA_anti : ∀ N, Antitone (A N) := fun N k₁ k₂ hk ↦
    Subgroup.topologicalClosure_mono <| Subgroup.map_mono <|
      Subgroup.subgroupOf_mono (O N) (Subgroup.closure_mono (hUdiag_anti N hk))
  let H : ∀ N, Subgroup (TProd L N) := fun N ↦ ⨅ k, A N k
  have hH_closed : ∀ N, IsClosed (H N : Set (TProd L N)) := fun N ↦ by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter (hA_closed N)
  -- Step 2: Projections map `A (N + 1) k` into `A N k`, hence `H (N + 1)` into `H N`.
  have hstep_A : ∀ N k x, x ∈ A (N + 1) k → towerStepProj d L N x ∈ A N k := by
    intro N k x hx
    have hcont : Continuous (towerStepProj d L N) :=
      (towerStepProj d L N).contMDiff_toFun.continuous
    let B : Set (TProd L (N + 1)) :=
      (((Subgroup.closure (Udiag (N + 1) k)).subgroupOf (O (N + 1))).map (Φ (N + 1)) :
        Set (TProd L (N + 1)))
    have hsub : (towerStepProj d L N) '' B ⊆ (A N k : Set (TProd L N)) := by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hUsub : Udiag (N + 1) k ⊆ Udiag N k := fun z hz ↦
        ⟨hO_anti (by omega) hz.1, hz.2⟩
      have hg' : g.1 ∈ Subgroup.closure (Udiag N k) := Subgroup.closure_mono hUsub hg
      have hΦeq : towerStepProj d L N (Φ (N + 1) g) =
          Φ N ⟨g.1, hO_anti (Nat.le_succ N) g.2⟩ := by
        rw [towerStepProj_apply]
        rfl
      rw [hΦeq]
      exact Subgroup.le_topologicalClosure _ ⟨⟨g.1, hO_anti (Nat.le_succ N) g.2⟩, hg', rfl⟩
    have hmem_cl : towerStepProj d L N x ∈ closure ((towerStepProj d L N) '' B) :=
      image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩
    exact closure_minimal hsub (hA_closed N k) hmem_cl
  have hproj_H : ∀ {m n : ℕ} (h : m ≤ n) (x : TProd L n),
      x ∈ H n → towerProj d L m n h x ∈ H m := by
    intro m n h x hx
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
      rw [towerProj_refl, ContMDiffMonoidMorphism.coe_id, id_eq]
      exact hx
    | succ n ih =>
      by_cases hm : m = n + 1
      · subst hm
        rw [towerProj_refl, ContMDiffMonoidMorphism.coe_id, id_eq]
        exact hx
      · have h' : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
        rw [towerProj_succ d L h', ContMDiffMonoidMorphism.coe_comp, Function.comp_apply]
        refine ih h' (towerStepProj d L n x) (Subgroup.mem_iInf.mpr fun k ↦ ?_)
        exact hstep_A n k x (Subgroup.mem_iInf.mp hx k)
  -- Step 3: Lie algebras `𝔥(A N k)` stabilize at `𝔥(H N)` by finite-dimensionality.
  have hfin_lie : ∀ N, FiniteDimensional ℝ
      (LeftInvariantDerivation (TowerModelCorner d N) (TProd L N)) := fun N ↦
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let lieA : ∀ N, ℕ → Submodule ℝ (LeftInvariantDerivation (TowerModelCorner d N) (TProd L N)) :=
    fun N k ↦ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d N) (A N k)).toSubmodule
  let lieH : ∀ N, Submodule ℝ (LeftInvariantDerivation (TowerModelCorner d N) (TProd L N)) :=
    fun N ↦ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d N) (H N)).toSubmodule
  have hlieA_anti : ∀ N, Antitone (lieA N) := fun N k₁ k₂ hk X hX ↦ by
    have hX' : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d N) (A N k₂) := hX
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hA_closed N k₂)] at hX'
    change X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d N) (A N k₁)
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hA_closed N k₁)]
    exact fun t ↦ hA_anti N hk (hX' t)
  have hlieH_eq_iInf : ∀ N, lieH N = ⨅ k, lieA N k := fun N ↦ by
    ext X
    simp only [Submodule.mem_iInf]
    change X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d N) (H N) ↔
      ∀ k, X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d N) (A N k)
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hH_closed N)]
    simp only [TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hA_closed N _)]
    change (∀ t : ℝ, lieExp (I := TowerModelCorner d N) (t • X) ∈ ⨅ k, A N k) ↔ _
    simp only [Subgroup.mem_iInf]
    exact forall_comm
  have hstab_A : ∀ N, ∃ k₀ : ℕ, lieA N k₀ = lieH N := fun N ↦ by
    have _ := hfin_lie N
    obtain ⟨k₀, hk₀⟩ := exists_antitone_submodule_stabilizes (lieA N) (hlieA_anti N)
    refine ⟨k₀, le_antisymm ?_ (by rw [hlieH_eq_iInf]; exact iInf_le _ k₀)⟩
    rw [hlieH_eq_iInf]
    refine le_iInf fun k ↦ ?_
    by_cases hk : k₀ ≤ k
    · rw [hk₀ k hk]
    · exact hlieA_anti N (le_of_not_ge hk)
  choose kStab hkStab using hstab_A
  -- Step 4: Projected Lie subalgebras `𝔨 m := ⋂_{n ≥ m} (d p_{n,m})(lieH n)` stabilize.
  have hlieMap_H : ∀ {m n : ℕ} (h : m ≤ n),
      Submodule.map (lieMap (towerProj d L m n h)).toLinearMap (lieH n) ≤ lieH m := by
    intro m n h y hy
    obtain ⟨X, hX, rfl⟩ := hy
    have hX' : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d n) (H n) := hX
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hH_closed n)] at hX'
    change lieMap (towerProj d L m n h) X ∈
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := TowerModelCorner d m) (H m)
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hH_closed m)]
    intro t
    have hmap : lieExp (I := TowerModelCorner d m) (t • lieMap (towerProj d L m n h) X) =
        towerProj d L m n h (lieExp (I := TowerModelCorner d n) (t • X)) := by
      rw [← map_smul, map_lieExp]
    rw [hmap]
    exact hproj_H h _ (hX' t)
  let projLie : ∀ m, ℕ →
      Submodule ℝ (LeftInvariantDerivation (TowerModelCorner d m) (TProd L m)) :=
    fun m k ↦ Submodule.map (lieMap (towerProj d L m (m + k) (Nat.le_add_right m k))).toLinearMap
      (lieH (m + k))
  have hprojLie_anti : ∀ m, Antitone (projLie m) := fun m k₁ k₂ hk ↦ by
    have hle : m + k₁ ≤ m + k₂ := Nat.add_le_add_left hk m
    have hcomp : towerProj d L m (m + k₂) (Nat.le_add_right m k₂) =
        (towerProj d L m (m + k₁) (Nat.le_add_right m k₁)).comp
          (towerProj d L (m + k₁) (m + k₂) hle) :=
      (towerProj_comp d L (Nat.le_add_right m k₁) hle).symm
    dsimp only [projLie]
    rw [hcomp, lieMap_comp]
    change Submodule.map
        ((lieMap (towerProj d L m (m + k₁) _)).toLinearMap.comp
          (lieMap (towerProj d L (m + k₁) (m + k₂) hle)).toLinearMap)
        (lieH (m + k₂)) ≤ _
    rw [Submodule.map_comp]
    exact Submodule.map_mono (hlieMap_H hle)
  have hstab_proj : ∀ m, ∃ s₀ : ℕ, ∀ s ≥ s₀, projLie m s = projLie m s₀ := fun m ↦ by
    have _ := hfin_lie m
    exact exists_antitone_submodule_stabilizes (projLie m) (hprojLie_anti m)
  choose sStab hsStab using hstab_proj
  let 𝔨 : ∀ m, Submodule ℝ (LeftInvariantDerivation (TowerModelCorner d m) (TProd L m)) :=
    fun m ↦ projLie m (sStab m)
  have h𝔨_le_lieH : ∀ m, 𝔨 m ≤ lieH m := fun m ↦ hlieMap_H (Nat.le_add_right m (sStab m))
  have h𝔨_eq_of_ge : ∀ {m n : ℕ} (h : m + sStab m ≤ n),
      Submodule.map (lieMap (towerProj d L m n (le_trans (Nat.le_add_right m _) h))).toLinearMap
        (lieH n) = 𝔨 m := by
    intro m n h
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    have hk : sStab m ≤ k := by omega
    exact hsStab m k hk
  -- Step 5: Surjectivity of `lieMap (towerStepProj m) : 𝔨 (m + 1) → 𝔨 m` and lifting sequences.
  have h𝔨_lift : ∀ m (X : LeftInvariantDerivation (TowerModelCorner d m) (TProd L m)),
      X ∈ 𝔨 m →
        ∃ Y ∈ 𝔨 (m + 1), lieMap (towerStepProj d L m) Y = X := by
    intro m X hX
    let N : ℕ := max (m + sStab m) ((m + 1) + sStab (m + 1))
    have hN1 : m + sStab m ≤ N := le_max_left _ _
    have hN2 : (m + 1) + sStab (m + 1) ≤ N := le_max_right _ _
    have hX' : X ∈ Submodule.map
        (lieMap (towerProj d L m N (le_trans (Nat.le_add_right m _) hN1))).toLinearMap
        (lieH N) := by
      rwa [h𝔨_eq_of_ge hN1]
    obtain ⟨Z, hZ, hZX⟩ := hX'
    let hle2 : m + 1 ≤ N := le_trans (Nat.le_add_right (m + 1) _) hN2
    let Y := lieMap (towerProj d L (m + 1) N hle2) Z
    refine ⟨Y, ?_, ?_⟩
    · rw [← h𝔨_eq_of_ge hN2]
      exact ⟨Z, hZ, rfl⟩
    · have hcomp : (towerStepProj d L m).comp (towerProj d L (m + 1) N hle2) =
          towerProj d L m N (le_trans (Nat.le_add_right m _) hN1) := by
        have hstep_eq : towerStepProj d L m =
            towerProj d L m (m + 1) (Nat.le_succ m) := by
          rw [towerProj_succ d L le_rfl, towerProj_refl]
          exact DFunLike.ext _ _ fun _ ↦ by
            rw [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id,
              Function.comp_apply, id_eq]
        rw [hstep_eq]
        exact towerProj_comp d L (Nat.le_succ m) hle2
      change lieMap (towerStepProj d L m) (lieMap (towerProj d L (m + 1) N hle2) Z) = X
      rw [← LieHom.comp_apply, ← lieMap_comp, hcomp]
      exact hZX
  -- Every `v₀ ∈ 𝔨 0` lifts to a coherent sequence `v : ∀ n, 𝔨 n`.
  have hexists_lift_seq : ∀ v₀ ∈ 𝔨 0,
      ∃ v : ∀ n, LeftInvariantDerivation (TowerModelCorner d n) (TProd L n),
        v 0 = v₀ ∧ (∀ n, v n ∈ 𝔨 n) ∧
        (∀ n, lieMap (towerStepProj d L n) (v (n + 1)) = v n) := by
    intro v₀ hv₀
    let step : ∀ n, {x // x ∈ 𝔨 n} → {x // x ∈ 𝔨 (n + 1)} := fun n x ↦
      ⟨(h𝔨_lift n x.1 x.2).choose, (h𝔨_lift n x.1 x.2).choose_spec.1⟩
    let seq : ∀ n, {x // x ∈ 𝔨 n} := Nat.rec ⟨v₀, hv₀⟩ step
    refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2, fun n ↦ ?_⟩
    exact (h𝔨_lift n (seq n).1 (seq n).2).choose_spec.2
  -- Step 6: Lifting a coherent sequence `v` to a continuous 1-parameter subgroup `γ : ℝ → O 0`.
  have hfc_prod : ∀ n, FirstCountableTopology (TProd L n) := fun n ↦
    firstCountableTopology_of_chartedSpace (H := TowerModelH d n) (G := TProd L n)
  have hexists_oneParam : ∀ (v : ∀ n, LeftInvariantDerivation (TowerModelCorner d n) (TProd L n)),
      (∀ n, v n ∈ 𝔨 n) →
      (∀ n, lieMap (towerStepProj d L n) (v (n + 1)) = v n) →
      ∃ γ : ℝ → O 0, Continuous γ ∧ (∀ t n, (γ t).1 ∈ O n) ∧
        (∀ t n (h : (γ t).1 ∈ O n),
          Φ n ⟨(γ t).1, h⟩ = lieExp (I := TowerModelCorner d n) (t • v n)) := by
    intro v hv_mem hv_coh
    have hv_proj : ∀ {m n : ℕ} (h : m ≤ n), lieMap (towerProj d L m n h) (v n) = v m := by
      intro m n h
      induction n with
      | zero =>
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
        rw [towerProj_refl, lieMap_id]; rfl
      | succ n ih =>
        by_cases hm : m = n + 1
        · subst hm; rw [towerProj_refl, lieMap_id]; rfl
        · have h' : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
          rw [towerProj_succ d L h', lieMap_comp, LieHom.comp_apply, hv_coh n, ih h']
    -- For each `t : ℝ`, construct `g₀ ∈ ⋂ n, O n` matching `lieExp (t • v n)` at every level `n`.
    have hexists_pt : ∀ t : ℝ, ∃ g₀ : G, (∀ n, g₀ ∈ O n) ∧
        ∀ n (h : g₀ ∈ O n), Φ n ⟨g₀, h⟩ = lieExp (I := TowerModelCorner d n) (t • v n) := by
      intro t
      have hbasis_n : ∀ n, ∃ W : ℕ → Set (TProd L n),
          (𝓝 (lieExp (I := TowerModelCorner d n) (t • v n))).HasAntitoneBasis W := fun n ↦
        @Filter.exists_antitone_basis _ _
          (@FirstCountableTopology.nhds_generated_countable _ _ (hfc_prod n) _)
      choose W hW using hbasis_n
      -- At level `k`, pick `g : O k` whose `Φ k g` approximates `lieExp (t • v n)` for `n ≤ k`.
      have hpick : ∀ k : ℕ, ∃ g : O k, ∀ n (h : n ≤ k),
          Φ n ⟨g.1, hO_anti h g.2⟩ ∈ W n k := fun k ↦ by
        let Nset : Set (TProd L k) :=
          ⋂ (n : ℕ) (h : n ≤ k), (towerProj d L n k h) ⁻¹' (W n k)
        have hNset_nhds : Nset ∈ 𝓝 (lieExp (I := TowerModelCorner d k) (t • v k)) := by
          have hfin : (Set.Iic k).Finite := Set.finite_le_nat k
          have heq : Nset = ⋂ n ∈ Set.Iic k,
              {x : TProd L k |
                if h : n ≤ k then towerProj d L n k h x ∈ W n k else True} := by
            ext x
            simp only [Nset, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
            constructor
            · intro hx n hn
              simpa [hn] using hx n hn
            · intro hx n hn
              simpa [hn] using hx n hn
          rw [heq]
          refine (Filter.biInter_mem hfin).mpr fun n hn ↦ ?_
          have hnk : n ≤ k := hn
          have hset_eq : {x : TProd L k |
              if h : n ≤ k then towerProj d L n k h x ∈ W n k else True} =
              (towerProj d L n k hnk) ⁻¹' (W n k) := by
            ext x; simp [hnk]
          rw [hset_eq]
          have hcont : Continuous (towerProj d L n k hnk) :=
            (towerProj d L n k hnk).contMDiff_toFun.continuous
          have hval : towerProj d L n k hnk (lieExp (I := TowerModelCorner d k) (t • v k)) =
              lieExp (I := TowerModelCorner d n) (t • v n) := by
            rw [map_lieExp, map_smul, hv_proj hnk]
          exact hcont.continuousAt.preimage_mem_nhds (hval.symm ▸ (hW n).mem k)
        have hexp_H : lieExp (I := TowerModelCorner d k) (t • v k) ∈ H k := by
          have hvk : v k ∈ TauCeti.Lie.lieSubalgebraOfSubgroup
              (I := TowerModelCorner d k) (H k) := h𝔨_le_lieH k (hv_mem k)
          exact (TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hH_closed k)).mp hvk t
        have hexp_A : lieExp (I := TowerModelCorner d k) (t • v k) ∈ A k k :=
          Subgroup.mem_iInf.mp hexp_H k
        obtain ⟨y, hyN, hy_img⟩ := mem_closure_iff_nhds.mp hexp_A Nset hNset_nhds
        obtain ⟨g, _, rfl⟩ := hy_img
        refine ⟨g, fun n hnk ↦ ?_⟩
        have hy_n := Set.mem_iInter₂.mp hyN n hnk
        rw [Set.mem_preimage, towerProj_towerPhi] at hy_n
        exact hy_n
      choose gseq hgseq using hpick
      let y : ∀ n, L n := fun n ↦
        towerLast L n (lieExp (I := TowerModelCorner d n) (t • v n))
      have htend : ∀ n, Tendsto
          (fun k ↦ φ n ⟨(gseq (n + k)).1, hO_anti (Nat.le_add_right n k) (gseq (n + k)).2⟩)
          atTop (𝓝 (y n)) := fun n ↦ by
        have htΦ : Tendsto
            (fun k ↦ Φ n ⟨(gseq (n + k)).1, hO_anti (Nat.le_add_right n k) (gseq (n + k)).2⟩)
            atTop (𝓝 (lieExp (I := TowerModelCorner d n) (t • v n))) := by
          rw [(hW n).toHasBasis.tendsto_right_iff]
          intro r _
          refine Filter.eventually_atTop.mpr ⟨r, fun k hk ↦ ?_⟩
          exact (hW n).antitone (by omega : r ≤ n + k)
            (hgseq (n + k) n (Nat.le_add_right n k))
        have hcomp_t := ((continuous_towerLast L n).tendsto _).comp htΦ
        have hfn_eq : (fun k ↦ φ n ⟨(gseq (n + k)).1,
            hO_anti (Nat.le_add_right n k) (gseq (n + k)).2⟩) =
            (towerLast L n) ∘ (fun k ↦ Φ n ⟨(gseq (n + k)).1,
              hO_anti (Nat.le_add_right n k) (gseq (n + k)).2⟩) := by
          funext k
          exact (towerLast_towerPhi O hO_anti L φ n _).symm
        rw [hfn_eq]
        exact hcomp_t
      obtain ⟨g₀, hg₀_O, _, hg₀_φ⟩ := hcomp (fun k ↦ (gseq k).1) y (fun k ↦ (gseq k).2) htend
      refine ⟨g₀, hg₀_O, fun n hn ↦ ?_⟩
      induction n with
      | zero => exact hg₀_φ 0 hn
      | succ n ih =>
        apply Prod.ext
        · have h1 : (Φ (n + 1) ⟨g₀, hn⟩).1 = Φ n ⟨g₀, hO_anti (Nat.le_succ n) hn⟩ := rfl
          have h2 : (lieExp (I := TowerModelCorner d (n + 1)) (t • v (n + 1))).1 =
              lieExp (I := TowerModelCorner d n) (t • v n) := by
            rw [← towerStepProj_apply d L n, map_lieExp, map_smul, hv_coh n]
          rw [h1, h2, ih (hO_anti (Nat.le_succ n) hn)]
        · exact hg₀_φ (n + 1) hn
    choose γG hγG_O hγG_Φ using hexists_pt
    let γ : ℝ → O 0 := fun t ↦ ⟨γG t, hγG_O t 0⟩
    have hγ_cont : Continuous γ := by
      refine continuous_iff_seqContinuous.mpr fun ts t hts ↦ ?_
      have hγG_tend : Tendsto (fun m ↦ γG (ts m)) atTop (𝓝 (γG t)) := by
        let y : ∀ n, L n := fun n ↦
          towerLast L n (lieExp (I := TowerModelCorner d n) (t • v n))
        have htend : ∀ n, Tendsto
            (fun k ↦ φ n ⟨γG (ts (n + k)),
              hO_anti (Nat.le_add_right n k) (hγG_O (ts (n + k)) (n + k))⟩)
            atTop (𝓝 (y n)) := fun n ↦ by
          have hfn : (fun k ↦ φ n ⟨γG (ts (n + k)),
              hO_anti (Nat.le_add_right n k) (hγG_O (ts (n + k)) (n + k))⟩) =
              (fun k ↦ towerLast L n (lieExp (I := TowerModelCorner d n) (ts (n + k) • v n))) := by
            funext k
            rw [← towerLast_towerPhi O hO_anti L φ n _, hγG_Φ (ts (n + k)) n]
          rw [hfn]
          have hcont_n : Continuous (fun s : ℝ ↦
              towerLast L n (lieExp (I := TowerModelCorner d n) (s • v n))) :=
            (continuous_towerLast L n).comp
              ((contMDiff_lieExp (I := TowerModelCorner d n) (G := TProd L n)).continuous.comp
                (continuous_id.smul continuous_const))
          have hshift : Tendsto (fun k ↦ ts (n + k)) atTop (𝓝 t) :=
            hts.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
          exact (hcont_n.tendsto t).comp hshift
        obtain ⟨g₀, hg₀_O, hg₀_tend, hg₀_φ⟩ :=
          hcomp (fun m ↦ γG (ts m)) y (fun m ↦ hγG_O (ts m) m) htend
        have hdiff_eq : g₀ * (γG t)⁻¹ = 1 := by
          refine hsep (g₀ * (γG t)⁻¹) (fun n ↦ (O n).mul_mem (hg₀_O n) ((O n).inv_mem (hγG_O t n)))
            fun n hn ↦ ?_
          have heq_mul : (⟨g₀ * (γG t)⁻¹, hn⟩ : O n) =
              ⟨g₀, hg₀_O n⟩ * (⟨γG t, hγG_O t n⟩)⁻¹ := rfl
          rw [heq_mul, map_mul, map_inv, hg₀_φ n (hg₀_O n),
            ← towerLast_towerPhi O hO_anti L φ n _, hγG_Φ t n (hγG_O t n), mul_inv_cancel]
        have hg₀_eq : g₀ = γG t := mul_inv_eq_one.mp hdiff_eq
        rwa [hg₀_eq] at hg₀_tend
      exact tendsto_subtype_rng.mpr hγG_tend
    exact ⟨γ, hγ_cont, hγG_O, hγG_Φ⟩
  -- Step 7: Pick a basis of `𝔨 0`, lift each basis vector to `γ j : ℝ → O 0`, and define `Ψ`.
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (TowerModelCorner d 0) (TProd L 0)) :=
    hfin_lie 0
  let n₀ : ℕ := Module.finrank ℝ (𝔨 0)
  let b₀ : Module.Basis (Fin n₀) ℝ (𝔨 0) := Module.finBasis ℝ (𝔨 0)
  choose vseq hvseq_zero hvseq_mem hvseq_coh using fun j : Fin n₀ ↦
    hexists_lift_seq (b₀ j).1 (b₀ j).2
  choose γ hγ_cont hγ_O hγ_Φ using fun j : Fin n₀ ↦
    hexists_oneParam (vseq j) (hvseq_mem j) (hvseq_coh j)
  let Ψ : (Fin n₀ → ℝ) → O 0 := fun t ↦ finProd n₀ (fun j ↦ γ j (t j))
  have hΨ_cont : Continuous Ψ :=
    continuous_finProd n₀ (fun j (t : Fin n₀ → ℝ) ↦ γ j (t j)) fun j ↦
      (hγ_cont j).comp (continuous_apply j)
  have hΨ_O : ∀ t n, (Ψ t).1 ∈ O n := fun t n ↦ by
    have hval : (Ψ t).1 = finProd n₀ (fun j ↦ (γ j (t j)).1) :=
      finProd_map (O 0).subtype n₀ (fun j ↦ γ j (t j))
    rw [hval]
    exact finProd_mem (O n) n₀ _ fun j ↦ hγ_O j (t j) n
  have hΨ_Φ : ∀ t n, Φ n ⟨(Ψ t).1, hΨ_O t n⟩ =
      finProd n₀ (fun j ↦ lieExp (I := TowerModelCorner d n) (t j • vseq j n)) := fun t n ↦ by
    have hmem_eq : (⟨(Ψ t).1, hΨ_O t n⟩ : O n) =
        finProd n₀ (fun j ↦ (⟨(γ j (t j)).1, hγ_O j (t j) n⟩ : O n)) := by
      apply Subtype.ext
      exact (finProd_map (O 0).subtype n₀ (fun j ↦ γ j (t j))).trans
        (finProd_map (O n).subtype n₀ (fun j ↦ (⟨(γ j (t j)).1, hγ_O j (t j) n⟩ : O n))).symm
    rw [hmem_eq, finProd_map (Φ n) n₀]
    congr 1
    funext j
    exact hγ_Φ j (t j) n (hγ_O j (t j) n)
  -- Step 8: Show `lieLog (φ 0 (Ψ t)) ∈ 𝔨 0` for `t` near `0`, using level `N₀ := sStab 0`.
  let N₀ : ℕ := sStab 0
  have hN₀_eq : Submodule.map
      (lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀))).toLinearMap (lieH N₀) = 𝔨 0 :=
    h𝔨_eq_of_ge (by omega : 0 + sStab 0 ≤ N₀)
  have hlog_loc : ∀ᶠ t in 𝓝 (0 : Fin n₀ → ℝ),
      lieLog (I := TowerModelCorner d 0) (G := TProd L 0)
        (finProd n₀ (fun j ↦
          lieExp (I := TowerModelCorner d 0) (t j • (b₀ j : LeftInvariantDerivation
            (TowerModelCorner d 0) (TProd L 0))))) ∈ 𝔨 0 := by
    -- Choose `ρ > 0` so small vectors in `Lie(P_{N₀})` project into the `lieLog ∘ lieExp` ball.
    have hproj_cont : Continuous (lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀))) :=
      continuous_lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀))
    have hlogexp_N₀ : ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation (TowerModelCorner d N₀) (TProd L N₀)),
        lieLog (I := TowerModelCorner d 0) (G := TProd L 0)
          (lieExp (I := TowerModelCorner d 0)
            (lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀)) X)) =
          lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀)) X := by
      have ht0 : Tendsto (lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀))) (𝓝 0) (𝓝 0) := by
        simpa using hproj_cont.tendsto 0
      exact ht0.eventually (eventually_lieLog_lieExp (I := TowerModelCorner d 0) (G := TProd L 0))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hlogexp_N₀
    obtain ⟨WN₀, hWN₀_nhds, hWN₀_spec⟩ :=
      exists_mem_nhds_one_of_isClosed_subgroup_norm_lt
        (I := TowerModelCorner d N₀) (hH_closed N₀) hρ_pos
    let gN₀ : (Fin n₀ → ℝ) → TProd L N₀ := fun t ↦
      finProd n₀ (fun j ↦ lieExp (I := TowerModelCorner d N₀) (t j • vseq j N₀))
    have hgN₀_cont : Continuous gN₀ :=
      (contMDiff_finProd_lieExp n₀ (fun j ↦ vseq j N₀)).continuous
    have hgN₀_zero : gN₀ 0 = 1 := by simp [gN₀, finProd_one]
    have hgN₀_mem_H : ∀ t, gN₀ t ∈ H N₀ := fun t ↦
      finProd_mem (H N₀) n₀ _ fun j ↦
        (TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hH_closed N₀)).mp
          (h𝔨_le_lieH N₀ (hvseq_mem j N₀)) (t j)
    have htend_gN₀ : Tendsto gN₀ (𝓝 (0 : Fin n₀ → ℝ)) (𝓝 (1 : TProd L N₀)) := by
      simpa [hgN₀_zero] using hgN₀_cont.tendsto 0
    filter_upwards [htend_gN₀.eventually hWN₀_nhds] with t htW
    obtain ⟨X, hX_lieH, hX_norm, hX_exp⟩ := hWN₀_spec (gN₀ t) htW (hgN₀_mem_H t)
    have hX_ball : X ∈ Metric.ball
        (0 : LeftInvariantDerivation (TowerModelCorner d N₀) (TProd L N₀)) ρ := by
      simpa [Metric.mem_ball, dist_zero_right] using hX_norm
    have hproj_eq : towerProj d L 0 N₀ (Nat.zero_le N₀) (gN₀ t) =
        finProd n₀ (fun j ↦ lieExp (I := TowerModelCorner d 0)
          (t j • (b₀ j : LeftInvariantDerivation (TowerModelCorner d 0) (TProd L 0)))) := by
      dsimp only [gN₀]
      rw [← hΨ_Φ t N₀, towerProj_towerPhi]
      have h0 := hΨ_Φ t 0
      simpa [hvseq_zero] using h0
    rw [← hproj_eq, ← hX_exp, map_lieExp, hρ_sub hX_ball]
    rw [← hN₀_eq]
    exact ⟨X, hX_lieH, rfl⟩
  -- Step 9: Apply IFT local surjectivity at level 0.
  obtain ⟨δ, hδ_pos, r, hr_pos, hsurj_ball⟩ :=
    exists_pos_subset_image_finProd_lieExp (I := TowerModelCorner d 0) (𝔨 0) b₀ hlog_loc
  -- Step 10: Use Cartan chart on `A N₀ (kStab N₀)` (which has the same Lie algebra as `H N₀`)
  -- to cover an open identity neighborhood of `O 0` modulo `(φ 0).ker` by `Ψ '' closedBall 0 δ`.
  let k₀ : ℕ := kStab N₀
  have hproj_cont : Continuous (lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀))) :=
    continuous_lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀))
  have hpre_ball : (lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀))) ⁻¹'
      Metric.ball (0 : LeftInvariantDerivation (TowerModelCorner d 0) (TProd L 0)) r ∈
      𝓝 (0 : LeftInvariantDerivation (TowerModelCorner d N₀) (TProd L N₀)) := by
    have hball : Metric.ball (0 : LeftInvariantDerivation (TowerModelCorner d 0) (TProd L 0)) r ∈
        𝓝 (lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀)) 0) := by
      simpa using Metric.ball_mem_nhds
        (0 : LeftInvariantDerivation (TowerModelCorner d 0) (TProd L 0)) hr_pos
    exact hproj_cont.continuousAt.preimage_mem_nhds hball
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hpre_ball
  obtain ⟨W₀, hW₀_nhds, hW₀_spec⟩ :=
    exists_mem_nhds_one_of_isClosed_subgroup_norm_lt
      (I := TowerModelCorner d N₀) (hA_closed N₀ k₀) hη_pos
  -- Build the identity neighborhood `V₀ ∈ 𝓝 (1 : O 0)`.
  let V₁ : Set (O 0) := (Subtype.val : O 0 → G) ⁻¹' Udiag N₀ k₀
  have hV₁_nhds : V₁ ∈ 𝓝 (1 : O 0) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hUdiag_nhds N₀ k₀)
  let V₂ : Set (O 0) := {g : O 0 | ∃ h : g.1 ∈ O N₀, Φ N₀ ⟨g.1, h⟩ ∈ W₀}
  have hV₂_nhds : V₂ ∈ 𝓝 (1 : O 0) := by
    have hON₀_open : IsOpen ((Subtype.val : O 0 → G) ⁻¹' (O N₀ : Set G)) :=
      (hO_open N₀).preimage continuous_subtype_val
    obtain ⟨W₀', hW₀'_sub, hW₀'_open, h1W₀'⟩ := mem_nhds_iff.mp hW₀_nhds
    let S_open : Set (O N₀) := Φ N₀ ⁻¹' W₀'
    have hS_open : IsOpen S_open := hW₀'_open.preimage (hΦ_cont N₀)
    have h1S : (1 : O N₀) ∈ S_open := by simpa [S_open] using h1W₀'
    have himg_open_G : IsOpen ((Subtype.val : O N₀ → G) '' S_open) :=
      (hO_open N₀).isOpenMap_subtype_val S_open hS_open
    have himg_open_O0 : IsOpen ((Subtype.val : O 0 → G) ⁻¹' ((Subtype.val : O N₀ → G) '' S_open)) :=
      himg_open_G.preimage continuous_subtype_val
    have h1_img : (1 : O 0) ∈ (Subtype.val : O 0 → G) ⁻¹' ((Subtype.val : O N₀ → G) '' S_open) :=
      ⟨1, h1S, rfl⟩
    refine Filter.mem_of_superset (himg_open_O0.mem_nhds h1_img) ?_
    rintro g ⟨y, hyS, hyg⟩
    have hgN₀ : g.1 ∈ O N₀ := hyg ▸ y.2
    refine ⟨hgN₀, hW₀'_sub ?_⟩
    have hy_eq : (⟨g.1, hgN₀⟩ : O N₀) = y := Subtype.ext hyg.symm
    exact hy_eq ▸ hyS
  let V₀ : Set (O 0) := V₁ ∩ V₂
  have hV₀_nhds : V₀ ∈ 𝓝 (1 : O 0) := Filter.inter_mem hV₁_nhds hV₂_nhds
  let C : Set (O 0) := Ψ '' Metric.closedBall (0 : Fin n₀ → ℝ) δ
  have hC_comp : IsCompact C := (isCompact_closedBall (0 : Fin n₀ → ℝ) δ).image hΨ_cont
  have hquot_sub : (QuotientGroup.mk : O 0 → O 0 ⧸ (φ 0).ker) '' V₀ ⊆
      (QuotientGroup.mk : O 0 → O 0 ⧸ (φ 0).ker) '' C := by
    rintro _ ⟨g, ⟨hg1, hgN₀, hgW⟩, rfl⟩
    have hgA : Φ N₀ ⟨g.1, hgN₀⟩ ∈ A N₀ k₀ :=
      Subgroup.le_topologicalClosure _
        ⟨⟨g.1, hgN₀⟩, Subgroup.subset_closure hg1, rfl⟩
    obtain ⟨X, hX_lieA, hX_norm, hX_exp⟩ := hW₀_spec (Φ N₀ ⟨g.1, hgN₀⟩) hgW hgA
    have hX_lieH : X ∈ lieH N₀ := by
      rw [← hkStab N₀]
      exact hX_lieA
    let Y : LeftInvariantDerivation (TowerModelCorner d 0) (TProd L 0) :=
      lieMap (towerProj d L 0 N₀ (Nat.zero_le N₀)) X
    have hY_𝔨 : Y ∈ 𝔨 0 := by
      rw [← hN₀_eq]
      exact ⟨X, hX_lieH, rfl⟩
    have hY_norm : ‖Y‖ < r := by
      have hX_ball : X ∈ Metric.ball
          (0 : LeftInvariantDerivation (TowerModelCorner d N₀) (TProd L N₀)) η := by
        simpa [Metric.mem_ball, dist_zero_right] using hX_norm
      simpa [Y, Metric.mem_ball, dist_zero_right] using hη_sub hX_ball
    obtain ⟨t, ht_cb, ht_eq⟩ := hsurj_ball Y hY_𝔨 hY_norm
    refine ⟨Ψ t, ⟨t, ht_cb, rfl⟩, ?_⟩
    rw [QuotientGroup.eq]
    change φ 0 ((Ψ t)⁻¹ * g) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
    have hΨ0 : φ 0 (Ψ t) = lieExp (I := TowerModelCorner d 0) Y := by
      change Φ 0 ⟨(Ψ t).1, hΨ_O t 0⟩ = _
      rw [hΨ_Φ t 0]
      simpa [hvseq_zero] using ht_eq
    have hg0 : φ 0 g = lieExp (I := TowerModelCorner d 0) Y := by
      have hp := towerProj_towerPhi O hO_anti d L φ (Nat.zero_le N₀) ⟨g.1, hgN₀⟩
      have h1 : towerProj d L 0 N₀ (Nat.zero_le N₀) (Φ N₀ ⟨g.1, hgN₀⟩) = φ 0 g := hp
      rw [← h1, ← hX_exp, ← map_lieExp]
    rw [hΨ0, hg0]
  -- Step 11: Conclude local compactness of the Hausdorff quotient `O 0 ⧸ (φ 0).ker`.
  have hker_closed : IsClosed ((φ 0).ker : Set (O 0)) := by
    have heq : ((φ 0).ker : Set (O 0)) = (φ 0) ⁻¹' {1} := by ext x; rfl
    rw [heq]
    exact isClosed_singleton.preimage (hφ_cont 0)
  have _ : T3Space (O 0 ⧸ (φ 0).ker) := inferInstance
  have hqC_comp : IsCompact ((QuotientGroup.mk : O 0 → O 0 ⧸ (φ 0).ker) '' C) :=
    hC_comp.image QuotientGroup.continuous_mk
  have hqC_nhds : (QuotientGroup.mk : O 0 → O 0 ⧸ (φ 0).ker) '' C ∈
      𝓝 (1 : O 0 ⧸ (φ 0).ker) :=
    Filter.mem_of_superset
      (QuotientGroup.isOpenMap_coe.image_mem_nhds hV₀_nhds)
      hquot_sub
  have _ : WeaklyLocallyCompactSpace (O 0 ⧸ (φ 0).ker) := ⟨fun x ↦
    ⟨(x * ·) '' ((QuotientGroup.mk : O 0 → O 0 ⧸ (φ 0).ker) '' C),
      hqC_comp.image (continuous_const.mul continuous_id),
      by
        have hmem := (Homeomorph.mulLeft x).isOpenMap.image_mem_nhds hqC_nhds
        simpa using hmem⟩⟩
  infer_instance

end

end MainTheorem

end PaperLib.TopologicalGroup
