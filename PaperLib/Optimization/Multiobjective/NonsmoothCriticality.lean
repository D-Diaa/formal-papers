/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.WeakDual
import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

/-!
# Nonsmooth Clarke Pareto Criticality and Multiobjective KKT Necessity

This module develops first-order nonsmooth Pareto criticality (Clarke KKT stationarity) for locally
Lipschitz multiobjective optimization problems `J : E → ι → ℝ` on real normed and inner product
spaces:

1. **Clarke Pareto criticality**: `Multiobjective.IsClarkeParetoCritical`
   (`0 ∈ convexHull ℝ (⋃ i, ∂_C J_i(x))`) and `Multiobjective.clarkeParetoCriticalSet`, together
   with convex-union simplex multiplier decompositions on normed spaces and generalized/limiting
   gradient characterizations on real Hilbert spaces.
2. **Smooth collapse**: equivalence with smooth Pareto criticality
   `Multiobjective.IsParetoCritical` whenever every coordinate objective is strictly Fréchet
   differentiable at `x`.
3. **Nonsmooth Clarke KKT necessity**: unconstrained local weak Pareto efficiency (hence local
   efficiency, global weak efficiency, and global efficiency) implies Clarke Pareto criticality,
   proved via max-improvement Fermat optimality, weak*-compactness of the convex hull in
   `WeakDual ℝ E`, and geometric Hahn–Banach separation.
4. **Weighted-sum Clarke stationarity**: Clarke stationarity (and unconstrained local minimality)
   of nonnegative simplex scalarizations implies Clarke Pareto criticality.

## Main definitions

* `Multiobjective.IsClarkeParetoCritical`: first-order Clarke Pareto criticality
  `0 ∈ convexHull ℝ (⋃ i, ∂_C J_i(x))` for `J : E → ι → ℝ`.
* `Multiobjective.clarkeParetoCriticalSet`: the set `{x | IsClarkeParetoCritical J x}` of Clarke
  Pareto-critical points.

## Main results

* `Multiobjective.mem_convexHull_iUnion_iff_exists_weights`,
  `Multiobjective.isClarkeParetoCritical_of_exists_weights`,
  `Multiobjective.isClarkeParetoCritical_iff_exists_weights`: finite simplex multiplier
  characterizations of Clarke Pareto criticality.
* `Multiobjective.isClarkeParetoCritical_iff_convexHull_clarkeGradSubdiff`,
  `Multiobjective.isClarkeParetoCritical_of_exists_weights_grad`,
  `Multiobjective.isClarkeParetoCritical_iff_exists_weights_grad`,
  `Multiobjective.convexHull_limitingGrad_eq_clarkeGradSubdiff`: Hilbert-space generalized gradient
  and finite-dimensional limiting gradient characterizations.
* `Multiobjective.IsParetoCritical.isClarkeParetoCritical_of_hasStrictFDerivAt`,
  `Multiobjective.isClarkeParetoCritical_iff_isParetoCritical_of_hasStrictFDerivAt`: collapse to
  smooth Pareto criticality under strict Fréchet differentiability.
* `Multiobjective.IsLocallyWeaklyEfficient.isClarkeParetoCritical`,
  `Multiobjective.IsLocallyEfficient.isClarkeParetoCritical`,
  `Multiobjective.IsWeaklyEfficient.isClarkeParetoCritical`,
  `Multiobjective.IsEfficient.isClarkeParetoCritical`: nonsmooth Clarke KKT necessity for
  unconstrained local and global Pareto efficiency.
* `Multiobjective.isClarkeParetoCritical_of_zero_mem_clarkeSubdiff_weightedObj`,
  `Multiobjective.isClarkeParetoCritical_of_isLocalMin_weightedObj`: weighted-sum Clarke
  stationarity sufficiency.

## References

* F. H. Clarke, *Optimization and Nonsmooth Analysis*, Society for Industrial and Applied
  Mathematics, 1990, `doi:10.1137/1.9781611971309`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  `doi:10.1007/978-3-642-02431-3`.
* T. Maeda, *Constraint qualifications in multiobjective optimization problems: Differentiable
  case*, Journal of Optimization Theory and Applications, 1994, `doi:10.1007/bf02207776`.
* J. Fliege and B. F. Svaiter, *Steepest descent methods for multicriteria optimization*,
  Mathematical Methods of Operations Research, 2000, `doi:10.1007/s001860000043`.

## Tags

multiobjective optimization, Pareto criticality, Clarke subdifferential, KKT conditions,
nonsmooth analysis
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Multiobjective

/-! ### Clarke Pareto criticality and convex-union multiplier decomposition -/

section Definitions

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` is Clarke Pareto critical (nonsmooth first-order KKT stationary) for `J : E → ι → ℝ` if
`0` lies in the convex hull of the union of the coordinate Clarke subdifferentials
`VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x`. -/
@[expose] def IsClarkeParetoCritical (J : E → ι → ℝ) (x : E) : Prop :=
  (0 : StrongDual ℝ E) ∈
    convexHull ℝ (⋃ i : ι, VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x)

theorem isClarkeParetoCritical_def (J : E → ι → ℝ) (x : E) :
    IsClarkeParetoCritical J x =
      ((0 : StrongDual ℝ E) ∈
        convexHull ℝ (⋃ i : ι, VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x)) := rfl

theorem isClarkeParetoCritical_iff {J : E → ι → ℝ} {x : E} :
    IsClarkeParetoCritical J x ↔
      (0 : StrongDual ℝ E) ∈
        convexHull ℝ (⋃ i : ι, VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x) := Iff.rfl

/-- The set `{x | IsClarkeParetoCritical J x}` of all Clarke Pareto-critical points for `J`. -/
@[expose] def clarkeParetoCriticalSet (J : E → ι → ℝ) : Set E := {x | IsClarkeParetoCritical J x}

theorem clarkeParetoCriticalSet_def (J : E → ι → ℝ) :
    clarkeParetoCriticalSet J = {x | IsClarkeParetoCritical J x} := rfl

@[simp, grind =]
theorem mem_clarkeParetoCriticalSet_iff {J : E → ι → ℝ} {x : E} :
    x ∈ clarkeParetoCriticalSet J ↔ IsClarkeParetoCritical J x := Iff.rfl

end Definitions

section ConvexUnionDecomp

/-- Membership in `convexHull ℝ (⋃ i : ι, S i)` for a finite family of nonempty convex sets
characterizes convex combinations of single representatives `g i ∈ S i`. -/
theorem mem_convexHull_iUnion_iff_exists_weights {F ι : Type*} [AddCommGroup F] [Module ℝ F]
    [Fintype ι] {S : ι → Set F} (hconv : ∀ i, Convex ℝ (S i))
    (hne : ∀ i, (S i).Nonempty) {z : F} :
    z ∈ convexHull ℝ (⋃ i : ι, S i) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∃ g : ι → F, (∀ i, g i ∈ S i) ∧ ∑ i, w i • g i = z := by
  classical
  constructor
  · intro hz
    rw [mem_convexHull_iff_exists_fintype] at hz
    obtain ⟨κ, _, c, y, hc_nn, hc_sum, hy_mem, rfl⟩ := hz
    have hidx : ∀ k : κ, ∃ i : ι, y k ∈ S i := fun k ↦ Set.mem_iUnion.1 (hy_mem k)
    choose idx hidx_mem using hidx
    let w : ι → ℝ := fun i ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = i), c k
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun k _ ↦ hc_nn k
    have hw_sum : ∑ i, w i = 1 := by
      rw [← hc_sum]
      exact Finset.sum_fiberwise Finset.univ idx c
    have hg_ex : ∀ i : ι, ∃ g ∈ S i,
        w i • g = ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = i), c k • y k := by
      intro i
      by_cases hwi : w i = 0
      · obtain ⟨g₀, hg₀⟩ := hne i
        refine ⟨g₀, hg₀, ?_⟩
        rw [hwi, zero_smul]
        symm
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hck0 : c k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ hc_nn m)).1 hwi k hk
        rw [hck0, zero_smul]
      · let s_i := Finset.univ.filter (fun k ↦ idx k = i)
        let g : F := (w i)⁻¹ • ∑ k ∈ s_i, c k • y k
        have hg_eq_sum : g = ∑ k ∈ s_i, ((w i)⁻¹ * c k) • y k := by
          simp only [g, Finset.smul_sum, smul_smul]
        have hg_mem : g ∈ S i := by
          rw [hg_eq_sum]
          refine (hconv i).sum_mem (fun k _ ↦ mul_nonneg (inv_nonneg.2 (hw_nn i)) (hc_nn k)) ?_
            (fun k hk ↦ (Finset.mem_filter.1 hk).2 ▸ hidx_mem k)
          rw [← Finset.mul_sum]
          exact inv_mul_cancel₀ hwi
        refine ⟨g, hg_mem, ?_⟩
        dsimp only [g]
        rw [smul_smul, mul_inv_cancel₀ hwi, one_smul]
    choose g hg_mem hg_eq using hg_ex
    refine ⟨w, hw_nn, hw_sum, g, hg_mem, ?_⟩
    simp_rw [hg_eq]
    exact Finset.sum_fiberwise Finset.univ idx (fun k ↦ c k • y k)
  · rintro ⟨w, hw_nn, hw_sum, g, hg_mem, rfl⟩
    exact (convex_convexHull ℝ (⋃ i : ι, S i)).sum_mem (fun i _ ↦ hw_nn i) hw_sum
      fun i _ ↦ subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨i, hg_mem i⟩)

section NormedCriticality

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Any convex combination of coordinate Clarke subgradients summing to `0` witnesses
`IsClarkeParetoCritical J x`. -/
theorem isClarkeParetoCritical_of_exists_weights {J : E → ι → ℝ} {x : E}
    (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (g : ι → StrongDual ℝ E)
    (hg : ∀ i, g i ∈ VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x)
    (hzero : ∑ i, w i • g i = 0) : IsClarkeParetoCritical J x := by
  have hmem := (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum
    (fun i _ ↦ subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨i, hg i⟩))
  rwa [hzero] at hmem

/-- Multiplier characterization of `IsClarkeParetoCritical` when every coordinate objective is
locally Lipschitz at `x`. -/
theorem isClarkeParetoCritical_iff_exists_weights {J : E → ι → ℝ} {x : E}
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x) :
    IsClarkeParetoCritical J x ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∃ g : ι → StrongDual ℝ E,
          (∀ i, g i ∈ VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x) ∧
          ∑ i, w i • g i = 0 :=
  mem_convexHull_iUnion_iff_exists_weights
    (fun i ↦ VariationalAnalysis.convex_clarkeSubdiff (fun y ↦ J y i) x)
    (fun i ↦ (hlip i).nonempty_clarkeSubdiff)

end NormedCriticality

end ConvexUnionDecomp

/-! ### Hilbert-space generalized gradient and limiting gradient characterizations -/

section HilbertCharacterizations

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Hilbert-space generalized-gradient convex hull characterization of `IsClarkeParetoCritical`. -/
theorem isClarkeParetoCritical_iff_convexHull_clarkeGradSubdiff {J : H → ι → ℝ} {x : H} :
    IsClarkeParetoCritical J x ↔
      (0 : H) ∈
        convexHull ℝ (⋃ i : ι, VariationalAnalysis.clarkeGradSubdiff (fun y ↦ J y i) x) := by
  let toDual : H →ₗ[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toLinearEquiv.toLinearMap
  have himg : (⋃ i : ι, VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x) =
      toDual '' (⋃ i : ι, VariationalAnalysis.clarkeGradSubdiff (fun y ↦ J y i) x) := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_image, VariationalAnalysis.mem_clarkeGradSubdiff_iff]
    constructor
    · rintro ⟨i, hξ⟩
      refine ⟨(InnerProductSpace.toDual ℝ H).symm ξ, ⟨i, ?_⟩,
        (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ⟩
      simpa using hξ
    · rintro ⟨g, ⟨i, hg⟩, rfl⟩
      exact ⟨i, hg⟩
  rw [isClarkeParetoCritical_iff, himg, ← LinearMap.image_convexHull]
  refine ⟨?_, fun h0 ↦ ⟨0, h0, map_zero toDual⟩⟩
  rintro ⟨g, hg, hzero⟩
  have hg0 : g = 0 := (InnerProductSpace.toDual ℝ H).injective (hzero.trans (map_zero _).symm)
  exact hg0 ▸ hg

/-- Hilbert-space multiplier sufficiency for `IsClarkeParetoCritical`. -/
theorem isClarkeParetoCritical_of_exists_weights_grad [Fintype ι] {J : H → ι → ℝ} {x : H}
    (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (g : ι → H)
    (hg : ∀ i, g i ∈ VariationalAnalysis.clarkeGradSubdiff (fun y ↦ J y i) x)
    (hzero : ∑ i, w i • g i = 0) : IsClarkeParetoCritical J x := by
  rw [isClarkeParetoCritical_iff_convexHull_clarkeGradSubdiff]
  have hmem := (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum
    (fun i _ ↦ subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨i, hg i⟩))
  rwa [hzero] at hmem

/-- Hilbert-space multiplier characterization of `IsClarkeParetoCritical` when every coordinate is
locally Lipschitz at `x`. -/
theorem isClarkeParetoCritical_iff_exists_weights_grad [Fintype ι] {J : H → ι → ℝ} {x : H}
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x) :
    IsClarkeParetoCritical J x ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∃ g : ι → H, (∀ i, g i ∈ VariationalAnalysis.clarkeGradSubdiff (fun y ↦ J y i) x) ∧
          ∑ i, w i • g i = 0 := by
  rw [isClarkeParetoCritical_iff_convexHull_clarkeGradSubdiff]
  exact mem_convexHull_iUnion_iff_exists_weights
    (fun i ↦ VariationalAnalysis.convex_clarkeGradSubdiff (fun y ↦ J y i) x)
    (fun i ↦ (hlip i).nonempty_clarkeGradSubdiff)

/-- In a finite-dimensional real Hilbert space, `VariationalAnalysis.clarkeGradSubdiff f x` equals
the convex hull of limits of gradients `gradient f (u k)` along sequences `u k → x` of points
where `f` is differentiable (Rademacher/Clarke limiting gradient theorem). -/
theorem convexHull_limitingGrad_eq_clarkeGradSubdiff [FiniteDimensional ℝ H]
    {f : H → ℝ} {x : H} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    convexHull ℝ {g : H | ∃ u : ℕ → H, Tendsto u atTop (𝓝 x) ∧
      (∀ k, DifferentiableAt ℝ f (u k)) ∧ Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 g)} =
      VariationalAnalysis.clarkeGradSubdiff f x := by
  let toDual : H →ₗ[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toLinearEquiv.toLinearMap
  have hbou : VariationalAnalysis.bouligandJacobian f x =
      toDual '' {g : H | ∃ u : ℕ → H, Tendsto u atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ f (u k)) ∧ Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 g)} := by
    ext ξ
    simp only [VariationalAnalysis.mem_bouligandJacobian_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hux, hud, huf⟩
      refine ⟨(InnerProductSpace.toDual ℝ H).symm ξ, ⟨u, hux, hud, ?_⟩,
        (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ⟩
      exact ((InnerProductSpace.toDual ℝ H).symm.continuous.tendsto ξ).comp huf
    · rintro ⟨g, ⟨u, hux, hud, hug⟩, rfl⟩
      refine ⟨u, hux, hud, ?_⟩
      exact (((InnerProductSpace.toDual ℝ H).continuous.tendsto g).comp hug).congr fun k ↦ by
        simp [toDual_gradient]
  have hclarke : VariationalAnalysis.clarkeSubdiff f x =
      toDual '' convexHull ℝ {g : H | ∃ u : ℕ → H, Tendsto u atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ f (u k)) ∧ Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 g)} := by
    rw [← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hf,
      VariationalAnalysis.clarkeJacobian_def, hbou, LinearMap.image_convexHull]
  ext g
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, hclarke]
  exact ((InnerProductSpace.toDual ℝ H).injective.mem_set_image).symm

end HilbertCharacterizations

/-! ### Smooth collapse -/

section SmoothCollapse

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Smooth Pareto criticality implies Clarke Pareto criticality when every coordinate is strictly
Fréchet differentiable at `x`. -/
theorem IsParetoCritical.isClarkeParetoCritical_of_hasStrictFDerivAt {J : E → ι → ℝ} {x : E}
    (hcrit : IsParetoCritical J x)
    (hstrict : ∀ i, HasStrictFDerivAt (fun y ↦ J y i) (fderiv ℝ (fun y ↦ J y i) x) x) :
    IsClarkeParetoCritical J x := by
  obtain ⟨w, hw_nn, hw_sum, hzero⟩ := hcrit
  exact isClarkeParetoCritical_of_exists_weights w hw_nn hw_sum
    (fun i ↦ fderiv ℝ (fun y ↦ J y i) x)
    (fun i ↦ by rw [(hstrict i).clarkeSubdiff_eq_singleton]; exact Set.mem_singleton _)
    hzero

/-- Under strict Fréchet differentiability of all coordinates at `x`, `IsClarkeParetoCritical J x`
is equivalent to smooth `IsParetoCritical J x`. -/
theorem isClarkeParetoCritical_iff_isParetoCritical_of_hasStrictFDerivAt {J : E → ι → ℝ} {x : E}
    (hstrict : ∀ i, HasStrictFDerivAt (fun y ↦ J y i) (fderiv ℝ (fun y ↦ J y i) x) x) :
    IsClarkeParetoCritical J x ↔ IsParetoCritical J x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isClarkeParetoCritical_of_hasStrictFDerivAt hstrict⟩
  have hsub : (⋃ i : ι, VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x) =
      Set.range fun i ↦ fderiv ℝ (fun y ↦ J y i) x := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_range]
    refine exists_congr fun i ↦ ?_
    rw [(hstrict i).clarkeSubdiff_eq_singleton, Set.mem_singleton_iff, eq_comm]
  rw [isClarkeParetoCritical_iff, hsub] at h
  exact isParetoCritical_iff_mem_convexHull_fderiv.2 h

end SmoothCollapse

/-! ### Nonsmooth Clarke KKT necessity and weighted-sum stationarity -/

section ClarkeKKTNecessity

private lemma ereal_limsup_max_le {α : Type*} {l : Filter α} (f g : α → EReal) :
    Filter.limsup (fun a ↦ max (f a) (g a)) l ≤ max (Filter.limsup f l) (Filter.limsup g l) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hf : ∀ᶠ a in l, f a < c := eventually_lt_of_limsup_lt (lt_of_le_of_lt (le_max_left _ _) hc)
  have hg : ∀ᶠ a in l, g a < c := eventually_lt_of_limsup_lt (lt_of_le_of_lt (le_max_right _ _) hc)
  rw [Filter.limsup_eq]
  exact sInf_le ((hf.and hg).mono fun a ⟨h1, h2⟩ ↦ (max_lt h1 h2).le)

private lemma ereal_limsup_sup'_le {α ι : Type*} {l : Filter α}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → EReal) :
    Filter.limsup (fun a ↦ s.sup' hs (fun i ↦ f i a)) l ≤
      s.sup' hs (fun i ↦ Filter.limsup (f i) l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i s _ ih =>
      by_cases hs' : s.Nonempty
      · simp_rw [Finset.sup'_insert hs']
        exact (ereal_limsup_max_le (f i) _).trans (sup_le_sup le_rfl (ih hs'))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'
        subst hs'
        simp

private lemma isCompact_toWeakDual_clarkeSubdiff_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ} {f : E → ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzWithAt K f x) :
    IsCompact (StrongDual.toWeakDual '' VariationalAnalysis.clarkeSubdiff f x) := by
  have hsub : StrongDual.toWeakDual '' VariationalAnalysis.clarkeSubdiff f x ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) K := by
    rintro _ ⟨ξ, hξ, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hf.norm_le_of_mem_clarkeSubdiff hξ
  have hcl : IsClosed (StrongDual.toWeakDual '' VariationalAnalysis.clarkeSubdiff f x) := by
    have heq : StrongDual.toWeakDual '' VariationalAnalysis.clarkeSubdiff f x =
        ⋂ v : E, {ξ : WeakDual ℝ E | (ξ v : EReal) ≤ VariationalAnalysis.clarkeDirDeriv f x v} := by
      ext ξ
      simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq,
        VariationalAnalysis.mem_clarkeSubdiff_iff]
      exact ⟨fun ⟨_, hη, h⟩ v ↦ h ▸ hη v, fun h ↦ ⟨WeakDual.toStrongDual ξ, h, rfl⟩⟩
    rw [heq]
    exact isClosed_iInter fun v ↦
      isClosed_le (continuous_coe_real_ereal.comp (WeakDual.eval_continuous v)) continuous_const
  exact (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 K).of_isClosed_subset hcl hsub

/-- Directional Clarke derivative criterion for `IsClarkeParetoCritical`: if for every direction
`v : E` there exists `i : ι` with `0 ≤ clarkeDirDeriv (J · i) x v`, and all coordinates are
locally Lipschitz at `x`, then `IsClarkeParetoCritical J x`. -/
private lemma isClarkeParetoCritical_of_forall_exists_dirDeriv_nonneg {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] {J : E → ι → ℝ} {x : E}
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x)
    (hdir : ∀ v : E,
      ∃ i : ι, (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v) :
    IsClarkeParetoCritical J x := by
  let instFin := Fintype.ofFinite ι
  let instLC : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  choose K hK using hlip
  -- Step 1: Each coordinate Clarke subdifferential is weak*-compact, convex, and nonempty.
  let W : ι → Set (WeakDual ℝ E) := fun i ↦
    StrongDual.toWeakDual '' VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x
  have hW_compact : ∀ i, IsCompact (W i) := fun i ↦ isCompact_toWeakDual_clarkeSubdiff_local (hK i)
  have hW_conv : ∀ i, Convex ℝ (W i) := fun i ↦
    (VariationalAnalysis.convex_clarkeSubdiff (fun y ↦ J y i) x).linear_image
      StrongDual.toWeakDual.toLinearMap
  have hW_ne : ∀ i, (W i).Nonempty := fun i ↦ by
    obtain ⟨ξ, hξ⟩ := (hK i).nonempty_clarkeSubdiff
    exact ⟨StrongDual.toWeakDual ξ, ξ, hξ, rfl⟩
  -- Step 2: The convex hull of `⋃ i, W i` is weak*-compact (hence weak*-closed).
  let Δ : Set (ι → ℝ) := {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := fun w ⟨hw_nn, hw_sum⟩ i _ ↦
      ⟨hw_nn i, hw_sum ▸ Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)⟩
    have hsum_cont : Continuous (fun w : ι → ℝ ↦ ∑ i, w i) := by fun_prop
    have hnn_closed : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
      rw [show {w : ι → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : ι, {w : ι → ℝ | 0 ≤ w i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have hcl : IsClosed Δ := hnn_closed.inter (isClosed_eq hsum_cont continuous_const)
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl hsub
  let Φ : (ι → ℝ) × (∀ i, WeakDual ℝ E) → WeakDual ℝ E := fun p ↦ ∑ i, p.1 i • p.2 i
  have hΦ_cont : Continuous Φ := by fun_prop
  have hKweak_eq : convexHull ℝ (⋃ i : ι, W i) = Φ '' (Δ ×ˢ Set.pi Set.univ W) := by
    ext z
    rw [mem_convexHull_iUnion_iff_exists_weights hW_conv hW_ne]
    simp only [Set.mem_image, Set.mem_prod, Δ, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const, Prod.exists, Φ]
    exact ⟨fun ⟨w, hw1, hw2, g, hg, hz⟩ ↦ ⟨w, g, ⟨⟨hw1, hw2⟩, hg⟩, hz⟩,
      fun ⟨w, g, ⟨⟨hw1, hw2⟩, hg⟩, hz⟩ ↦ ⟨w, hw1, hw2, g, hg, hz⟩⟩
  have hKweak_closed : IsClosed (convexHull ℝ (⋃ i : ι, W i)) := by
    rw [hKweak_eq]
    exact (hΔ_compact.prod (isCompact_univ_pi hW_compact)).image hΦ_cont |>.isClosed
  -- Step 3: Separate `0` from `convexHull ℝ (⋃ i, W i)` in `WeakDual ℝ E` via Hahn–Banach.
  by_contra hnot
  have h0_notMem : (0 : WeakDual ℝ E) ∉ convexHull ℝ (⋃ i : ι, W i) := by
    intro h0W
    have himg : (⋃ i : ι, W i) =
        StrongDual.toWeakDual.toLinearMap ''
          (⋃ i : ι, VariationalAnalysis.clarkeSubdiff (fun y ↦ J y i) x) := by
      ext ξ
      simp only [W, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun ⟨i, η, hη, h⟩ ↦ ⟨η, ⟨i, hη⟩, h⟩, fun ⟨η, ⟨i, hη⟩, h⟩ ↦ ⟨i, η, hη, h⟩⟩
    rw [himg, ← LinearMap.image_convexHull] at h0W
    obtain ⟨ξ, hξ, hξ0⟩ := h0W
    have hξeq : ξ = 0 := StrongDual.toWeakDual.injective hξ0
    rw [hξeq] at hξ
    exact hnot hξ
  obtain ⟨Λ, u, hL_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ (⋃ i : ι, W i)) hKweak_closed h0_notMem
  obtain ⟨v, hv⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) Λ
  have hv_eq : ∀ ξ : WeakDual ℝ E, Λ ξ = ξ v := fun ξ ↦ by
    rw [← hv]
    rfl
  obtain ⟨i₀, hi₀⟩ := hdir v
  obtain ⟨ξ₀, hξ₀, hξ₀_eq⟩ := (hK i₀).exists_mem_clarkeSubdiff_apply_eq v
  have hlt_u : (ξ₀ v : ℝ) < u := by
    have h1 := hL_lt (StrongDual.toWeakDual ξ₀)
      (subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨i₀, ⟨ξ₀, hξ₀, rfl⟩⟩))
    rwa [hv_eq] at h1
  have hu_neg : u < 0 := by
    rw [hv_eq] at hu_lt
    exact hu_lt
  have hξ₀_neg : (ξ₀ v : EReal) < 0 := EReal.coe_lt_coe_iff.2 (hlt_u.trans hu_neg)
  exact (hi₀.trans_eq hξ₀_eq.symm).not_gt hξ₀_neg

/-- **Nonsmooth Clarke KKT necessity for unconstrained local weak Pareto efficiency**: if `ι` is
finite and nonempty, `x` is locally weakly Pareto efficient for `J` on `Set.univ`, and every
coordinate `J · i` is locally Lipschitz at `x`, then `x` is Clarke Pareto critical for `J`. -/
theorem IsLocallyWeaklyEfficient.isClarkeParetoCritical {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hloc : IsLocallyWeaklyEfficient Set.univ J x)
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x) :
    IsClarkeParetoCritical J x := by
  let instFin := Fintype.ofFinite ι
  obtain ⟨_, N, hN, hWN⟩ := hloc
  let φ : E → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ J y i - J x i
  have hφ_x : φ x = 0 := by simp [φ]
  have hφ_min : IsLocalMin φ x := by
    rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
    refine ⟨N, hN, fun y hyN ↦ ?_⟩
    rw [hφ_x]
    by_contra hneg
    push Not at hneg
    have hdom : StronglyDominates (J y) (J x) := fun i ↦ by
      have hi : J y i - J x i ≤ φ y :=
        Finset.le_sup' (fun j ↦ J y j - J x j) (Finset.mem_univ i)
      linarith
    exact hWN.not_stronglyDominates ⟨Set.mem_univ _, hyN⟩ hdom
  have h0_sub : (0 : StrongDual ℝ E) ∈ VariationalAnalysis.clarkeSubdiff φ x :=
    VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin hφ_min
  refine isClarkeParetoCritical_of_forall_exists_dirDeriv_nonneg hlip fun v ↦ ?_
  have h0v : (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv φ x v := by
    simpa using h0_sub v
  have hle : VariationalAnalysis.clarkeDirDeriv φ x v ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v) := by
    have hpt : ∀ (y : E) (t : ℝ), 0 < t →
        (((φ (y + t • v) - φ y) / t : ℝ) : EReal) ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ (((J (y + t • v) i - J y i) / t : ℝ) : EReal)) := by
      intro y t ht
      obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i ↦ J (y + t • v) i - J x i)
      have hφ_sub : φ (y + t • v) - φ y ≤ J (y + t • v) i₀ - J y i₀ := by
        have hj : J y i₀ - J x i₀ ≤ φ y :=
          Finset.le_sup' (fun j ↦ J y j - J x j) (Finset.mem_univ i₀)
        have hφ1 : φ (y + t • v) = J (y + t • v) i₀ - J x i₀ := hi₀_eq
        linarith
      have hdiv : (φ (y + t • v) - φ y) / t ≤ (J (y + t • v) i₀ - J y i₀) / t :=
        div_le_div_of_nonneg_right hφ_sub ht.le
      exact (EReal.coe_le_coe_iff.2 hdiv).trans
        (Finset.le_sup' (fun i ↦ (((J (y + t • v) i - J y i) / t : ℝ) : EReal))
          (Finset.mem_univ i₀))
    have hlim_le : Filter.limsup (fun p : E × ℝ ↦ (((φ (p.1 + p.2 • v) - φ p.1) / p.2 : ℝ) :
        EReal)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ≤
        Filter.limsup (fun p : E × ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (((J (p.1 + p.2 • v) i - J p.1 i) / p.2 : ℝ) : EReal)))
          (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
      refine Filter.limsup_le_limsup ?_
      filter_upwards [prod_mem_prod (Filter.univ_mem : (Set.univ : Set E) ∈ 𝓝 x)
        self_mem_nhdsWithin] with p ⟨_, hp2⟩
      exact hpt p.1 p.2 hp2
    exact hlim_le.trans (ereal_limsup_sup'_le Finset.univ_nonempty
      (fun i (p : E × ℝ) ↦ (((J (p.1 + p.2 • v) i - J p.1 i) / p.2 : ℝ) : EReal)))
  have hsup_nn : (0 : EReal) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v) :=
    h0v.trans hle
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v)
  exact ⟨i, hi ▸ hsup_nn⟩

/-- Nonsmooth Clarke KKT necessity for unconstrained local Pareto efficiency on `[Nonempty ι]`. -/
theorem IsLocallyEfficient.isClarkeParetoCritical {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hloc : IsLocallyEfficient Set.univ J x)
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x) :
    IsClarkeParetoCritical J x :=
  hloc.isLocallyWeaklyEfficient.isClarkeParetoCritical hlip

/-- Nonsmooth Clarke KKT necessity for unconstrained global weak Pareto efficiency on
`[Nonempty ι]`. -/
theorem IsWeaklyEfficient.isClarkeParetoCritical {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hW : IsWeaklyEfficient Set.univ J x)
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x) :
    IsClarkeParetoCritical J x :=
  hW.isLocallyWeaklyEfficient.isClarkeParetoCritical hlip

/-- Nonsmooth Clarke KKT necessity for unconstrained global Pareto efficiency on `[Nonempty ι]`. -/
theorem IsEfficient.isClarkeParetoCritical {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hE : IsEfficient Set.univ J x)
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x) :
    IsClarkeParetoCritical J x :=
  hE.isLocallyEfficient.isClarkeParetoCritical hlip

private lemma isLocallyLipschitzAt_const_mul {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) (c : ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ c * f y) x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  have h := hlip y hy z hz
  change |c * f y - c * f z| ≤ |c| * K * ‖y - z‖
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

private lemma isLocallyLipschitzAt_finset_sum {E κ : Type*} [NormedAddCommGroup E]
    (s : Finset κ) (f : κ → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by simp⟩
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma toReal_clarkeDirDeriv_finset_sum_le {E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset κ) (f : κ → E → ℝ) (x v : E)
    (hf : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) :
    (VariationalAnalysis.clarkeDirDeriv (fun y ↦ ∑ i ∈ s, f i y) x v).toReal ≤
      ∑ i ∈ s, (VariationalAnalysis.clarkeDirDeriv (f i) x v).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have heq : (fun _ : E ↦ (0 : ℝ)) = (0 : E → ℝ) := rfl
      rw [heq, VariationalAnalysis.clarkeDirDeriv_zero_left, EReal.toReal_zero]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hfi := hf i (Finset.mem_insert_self i s)
      have hfs := isLocallyLipschitzAt_finset_sum s f x fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)
      have hadd := VariationalAnalysis.toReal_clarkeDirDeriv_add_le_add hfi hfs v
      change (VariationalAnalysis.clarkeDirDeriv (f i + fun y ↦ ∑ j ∈ s, f j y) x v).toReal ≤ _
      linarith [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Any point where `0` lies in the Clarke subdifferential of `weightedObj w J` for nonnegative
weights summing to `1` is Clarke Pareto critical whenever all coordinates are locally Lipschitz at
`x`. -/
theorem isClarkeParetoCritical_of_zero_mem_clarkeSubdiff_weightedObj {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {w : ι → ℝ} {J : E → ι → ℝ} {x : E}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x)
    (h0 : (0 : StrongDual ℝ E) ∈ VariationalAnalysis.clarkeSubdiff (weightedObj w J) x) :
    IsClarkeParetoCritical J x := by
  classical
  refine isClarkeParetoCritical_of_forall_exists_dirDeriv_nonneg hlip fun v ↦ ?_
  by_contra hnot
  push Not at hnot
  choose K hK using hlip
  have hdir_neg : ∀ i, (VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v).toReal < 0 := by
    intro i
    have hi := hnot i
    rw [← (hK i).coe_toReal_clarkeDirDeriv v] at hi
    exact EReal.coe_lt_coe_iff.1 hi
  have hfun : weightedObj w J = fun y ↦ ∑ i : ι, w i * J y i := by
    ext y; simp [weightedObj_apply]
  have h0v : (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv (weightedObj w J) x v := by
    simpa using h0 v
  have hlip_sum : VariationalAnalysis.IsLocallyLipschitzAt (weightedObj w J) x := by
    rw [hfun]
    exact isLocallyLipschitzAt_finset_sum Finset.univ (fun i y ↦ w i * J y i) x
      fun i _ ↦ isLocallyLipschitzAt_const_mul ⟨K i, hK i⟩ (w i)
  obtain ⟨Kw, hKw⟩ := hlip_sum
  have h0_toReal : 0 ≤ (VariationalAnalysis.clarkeDirDeriv (weightedObj w J) x v).toReal := by
    rw [← hKw.coe_toReal_clarkeDirDeriv v] at h0v
    exact EReal.coe_le_coe_iff.1 h0v
  have hsum_le : (VariationalAnalysis.clarkeDirDeriv (weightedObj w J) x v).toReal ≤
      ∑ i : ι, w i * (VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v).toReal := by
    rw [hfun]
    refine (toReal_clarkeDirDeriv_finset_sum_le Finset.univ (fun i y ↦ w i * J y i) x v
      fun i _ ↦ isLocallyLipschitzAt_const_mul ⟨K i, hK i⟩ (w i)).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw_nn i) with hwi0 | hwi_pos
    · rw [← hwi0, zero_mul]
      have heq : (fun y : E ↦ (0 : ℝ) * J y i) = (0 : E → ℝ) := by ext; simp
      rw [heq, VariationalAnalysis.clarkeDirDeriv_zero_left, EReal.toReal_zero]
    · have hsmul := congr_arg EReal.toReal
        (VariationalAnalysis.clarkeDirDeriv_smul_left_of_pos (f := fun y ↦ J y i) hwi_pos x v)
      have hcoe : ((w i : ℝ) : EReal) * VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v =
          ((w i * (VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v).toReal : ℝ) :
            EReal) := by
        conv_lhs => rw [← (hK i).coe_toReal_clarkeDirDeriv v]
        rw [EReal.coe_mul]
      rw [hcoe, EReal.toReal_coe] at hsmul
      exact le_of_eq hsmul
  have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra hno
    push Not at hno
    have hsum0 : ∑ i : ι, w i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hw_nn i)
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex_pos
  have hterm_lt : w i₀ * (VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i₀) x v).toReal < 0 :=
    mul_neg_of_pos_of_neg hi₀_pos (hdir_neg i₀)
  have hsum_lt : ∑ i : ι, w i * (VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v).toReal <
      0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : ι ↦ w i * (VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v).toReal)
      (Finset.mem_univ i₀)
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        w i * (VariationalAnalysis.clarkeDirDeriv (fun y ↦ J y i) x v).toReal ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn i) (hdir_neg i).le
    linarith
  linarith

/-- An unconstrained local minimizer of `weightedObj w J` for nonnegative weights summing to `1`
is Clarke Pareto critical whenever all coordinates are locally Lipschitz at `x`. -/
theorem isClarkeParetoCritical_of_isLocalMin_weightedObj {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {w : ι → ℝ} {J : E → ι → ℝ} {x : E}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hlip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ J y i) x)
    (hmin : IsLocalMin (weightedObj w J) x) : IsClarkeParetoCritical J x :=
  isClarkeParetoCritical_of_zero_mem_clarkeSubdiff_weightedObj hw_nn hw_sum hlip
    (VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin hmin)

end ClarkeKKTNecessity

/-! ### One-dimensional examples -/

section Examples

private lemma hasStrictFDerivAt_sub_one_sq (x : ℝ) :
    HasStrictFDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (innerSL ℝ (2 * (x - 1))) x := by
  have hsub : HasStrictFDerivAt (fun y : ℝ ↦ y - 1) (1 : ℝ →L[ℝ] ℝ) x :=
    (hasStrictFDerivAt_id x).sub_const 1
  have hmul : HasStrictFDerivAt (fun y : ℝ ↦ (y - 1) * (y - 1))
      ((x - 1) • (1 : ℝ →L[ℝ] ℝ) + (x - 1) • (1 : ℝ →L[ℝ] ℝ)) x :=
    hsub.mul hsub
  have heq : (fun y : ℝ ↦ (y - 1) ^ 2) = fun y ↦ (y - 1) * (y - 1) := by ext y; ring
  rw [heq]
  refine hmul.congr_fderiv ?_
  ext
  simp
  ring

-- On `ℝ`, `x = 0` is Clarke Pareto critical for `J x = (|x|, (x - 1)^2)`.
example : IsClarkeParetoCritical (fun x : ℝ ↦ ![|x|, (x - 1) ^ 2]) 0 := by
  let w : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i, w i = 1 := by simp [w]; norm_num
  have hconv_abs : ConvexOn ℝ Set.univ (fun y : ℝ ↦ |y|) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  have h0_mem : (1 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (fun y : ℝ ↦ |y|) 0 := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      hconv_abs continuous_abs.continuousAt]
    intro y
    rw [abs_zero, zero_add, sub_zero, RCLike.inner_apply, conj_trivial, mul_one]
    exact le_abs_self y
  have h1_strict : HasStrictFDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (innerSL ℝ (-2 : ℝ)) 0 := by
    simpa using hasStrictFDerivAt_sub_one_sq 0
  have h1_mem : (-2 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (fun y : ℝ ↦ (y - 1) ^ 2) 0 := by
    rw [h1_strict.clarkeGradSubdiff_eq_singleton]
    exact Set.mem_singleton _
  refine isClarkeParetoCritical_of_exists_weights_grad w hw_nn hw_sum ![1, -2] (fun i ↦ ?_) ?_
  · fin_cases i
    · exact h0_mem
    · exact h1_mem
  · simp [w]
    norm_num

-- On `ℝ`, `x = -1` is not Clarke Pareto critical for `J x = (|x|, (x - 1)^2)`.
example : ¬ IsClarkeParetoCritical (fun x : ℝ ↦ ![|x|, (x - 1) ^ 2]) (-1) := by
  have h0_strict : HasStrictFDerivAt (fun y : ℝ ↦ |y|) (innerSL ℝ (-1 : ℝ)) (-1) := by
    have hev : (fun y : ℝ ↦ |y|) =ᶠ[𝓝 (-1 : ℝ)] fun y ↦ -y := by
      filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy
      exact abs_of_neg hy
    refine (hasStrictFDerivAt_id (-1 : ℝ)).neg.congr_of_eventuallyEq hev.symm |>.congr_fderiv ?_
    ext
    simp
  have h1_strict : HasStrictFDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (innerSL ℝ (-4 : ℝ)) (-1) := by
    simpa only [show (2 : ℝ) * (-1 - 1) = -4 by norm_num] using hasStrictFDerivAt_sub_one_sq (-1)
  have hlip : ∀ i : Fin 2, VariationalAnalysis.IsLocallyLipschitzAt
      (fun y : ℝ ↦ (![|y|, (y - 1) ^ 2] : Fin 2 → ℝ) i) (-1) := fun i ↦ by
    fin_cases i
    · exact ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub y z⟩
    · exact ⟨6, by norm_num, Metric.ball (-1 : ℝ) 1, Metric.ball_mem_nhds (-1) one_pos,
        fun y hy z hz ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hy hz
          change |(y - 1) ^ 2 - (z - 1) ^ 2| ≤ 6 * |y - z|
          have hy_bd : |y - 1| ≤ 3 := by
            have h1 := abs_sub_le y (-1) 1
            have h2 : |(-1 : ℝ) - 1| = 2 := by norm_num
            linarith
          have hz_bd : |z - 1| ≤ 3 := by
            have h1 := abs_sub_le z (-1) 1
            have h2 : |(-1 : ℝ) - 1| = 2 := by norm_num
            linarith
          have hfact : (y - 1) ^ 2 - (z - 1) ^ 2 = ((y - 1) + (z - 1)) * (y - z) := by ring
          rw [hfact, abs_mul]
          exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)⟩
  rw [isClarkeParetoCritical_iff_exists_weights_grad hlip]
  rintro ⟨w, hw_nn, hw_sum, g, hg, hzero⟩
  have hg0 : g 0 = -1 := by
    have h : g 0 ∈ VariationalAnalysis.clarkeGradSubdiff (fun y : ℝ ↦ |y|) (-1) := hg 0
    rw [h0_strict.clarkeGradSubdiff_eq_singleton] at h
    exact Set.mem_singleton_iff.1 h
  have hg1 : g 1 = -4 := by
    have h : g 1 ∈ VariationalAnalysis.clarkeGradSubdiff (fun y : ℝ ↦ (y - 1) ^ 2) (-1) := hg 1
    rw [h1_strict.clarkeGradSubdiff_eq_singleton] at h
    exact Set.mem_singleton_iff.1 h
  simp only [Fin.sum_univ_two, hg0, hg1, smul_eq_mul] at hzero hw_sum
  nlinarith [hw_nn 0, hw_nn 1]

end Examples

end Multiobjective
