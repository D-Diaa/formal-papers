/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Little

import PaperLib.Analysis.Holder.Little
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Topology.MetricSpace.Holder

/-!
# Dense-Set and Concave-Modulus Extensions of Little Hölder Functions

This module develops two canonical extension mechanisms for bounded `α`-Hölder spaces
`TauCeti.HolderSpace` and little `α`-Hölder subspaces `TauCeti.HolderSpace.littleHolder`:

1. **Dense-set isometric extension**: for `0 < α`, a complete Banach target `Y`, and any subset
   `s : Set X` of a metric space `X`, `HolderSpace.denseExtend` extends every element of
   `TauCeti.HolderSpace α s Y` uniquely to `TauCeti.HolderSpace α (closure s) Y` via
   `HolderOnWith.extend_of_dense`. This preserves the uniform norm, the global `α`-Hölder seminorm,
   membership in `littleHolder`, and algebra operations (`denseExtend_mul`, `denseExtend_one`,
   `denseExtend_const_mul`), yielding a linear isometric equivalence
   `HolderSpace.denseExtendEquiv`.
2. **Concave-modulus McShane little-Hölder extension (`0 < α < 1`)**: for any nonempty subset
   `K : Set X` and `0 < α < 1`, `HolderSpace.exists_littleHolder_extend_real` extends every
   real-valued function in `littleHolder α K ℝ` to a function in `littleHolder α X ℝ` without
   increasing the uniform norm, using a concave subadditive modulus of continuity `Ω` with
   `Ω t / t ^ α → 0` as `t → 0⁺`. Applying this componentwise yields
   `HolderSpace.exists_littleHolder_extend_complex` for `ℂ`-valued little Hölder functions.
3. **Concrete examples**: the coordinate map `x ↦ (x : ℝ)` on `[0, 1]` and `(0, 1)` gives explicit
   non-constant elements of `littleHolder (1 / 2)`, its dense extension from `(0, 1)` to
   `closure (0, 1) = [0, 1]`, and its McShane little-Hölder extension to `ℝ`.

## Main declarations

* `HolderSpace.denseExtend`: linear isometry extending `TauCeti.HolderSpace α s Y` to
  `TauCeti.HolderSpace α (closure s) Y` for `0 < α`.
* `HolderSpace.denseExtend_apply_mem`, `HolderSpace.denseExtend_apply_inclusion`,
  `HolderSpace.denseExtend_eq_of_eqOn`,
  `HolderSpace.norm_toBoundedContinuousFunction_denseExtend`,
  `HolderSpace.nnHolderNorm_denseExtend`, `HolderSpace.denseExtend_mem_littleHolder_iff`:
  evaluation, uniqueness, uniform norm, Hölder seminorm, and little-Hölder preservation under
  `denseExtend`.
* `HolderSpace.denseExtendEquiv`: linear isometric equivalence between
  `TauCeti.HolderSpace α s Y` and `TauCeti.HolderSpace α (closure s) Y`.
* `HolderSpace.denseExtend_const`, `HolderSpace.denseExtend_mul`,
  `HolderSpace.denseExtend_one`, `HolderSpace.denseExtend_const_mul`: constant and multiplicative
  compatibility of `denseExtend`.
* `HolderSpace.exists_littleHolder_extend_real`,
  `HolderSpace.exists_littleHolder_extend_complex`: concave-modulus McShane extension for real-
  and complex-valued little `α`-Hölder functions (`0 < α < 1`).
* `HolderSpace.unitIntervalCoord`, `HolderSpace.unitOpenIntervalCoord`,
  `HolderSpace.unitIntervalCoord_mem_littleHolder`,
  `HolderSpace.unitOpenIntervalCoord_mem_littleHolder`,
  `HolderSpace.denseExtend_unitOpenIntervalCoord_mem_littleHolder`,
  `HolderSpace.denseExtend_unitOpenIntervalCoord_apply`,
  `HolderSpace.exists_littleHolder_extend_unitIntervalCoord`: concrete examples on `[0, 1]`,
  `(0, 1)`, and `ℝ`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace HolderSpace

/-! ### Dense-set isometric extension on `HolderSpace` and `littleHolder` -/

section DenseExtend

variable {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private abbrev inclusionMap (s : Set X) : s → closure s :=
  Set.inclusion subset_closure

private lemma isometry_inclusionMap (s : Set X) : Isometry (inclusionMap s) :=
  fun _ _ ↦ rfl

private lemma denseRange_inclusionMap (s : Set X) : DenseRange (inclusionMap s) :=
  (denseRange_inclusion_iff subset_closure).2 subset_rfl

private lemma exists_denseExtendFun (_hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    ∃ g : closure s → Y,
      HolderWith (nnHolderNorm α (f : s → Y)) α g ∧
        (∀ {x : X} (hx : x ∈ s), g ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩) := by
  classical
  let f₀ : closure s → Y := fun y ↦ if hy : (y : X) ∈ s then f ⟨y, hy⟩ else 0
  have hf₀ : HolderOnWith (nnHolderNorm α (f : s → Y)) α f₀ (Set.range (inclusionMap s)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hx : f₀ (inclusionMap s x) = f x := dite_eq_left x.2
    have hy : f₀ (inclusionMap s y) = f y := dite_eq_left y.2
    rw [hx, hy]
    exact f.holderWith x y
  obtain ⟨g, hg_hol, hg_eq⟩ :=
    HolderOnWith.extend_of_dense hf₀ (denseRange_inclusionMap s)
  refine ⟨g, hg_hol, fun {x} hx ↦ ?_⟩
  have hmem : (⟨x, subset_closure hx⟩ : closure s) ∈ Set.range (inclusionMap s) :=
    ⟨⟨x, hx⟩, rfl⟩
  have hgx := hg_eq hmem
  have hf0x : f₀ ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ := dite_eq_left hx
  exact hgx.symm.trans hf0x

private def denseExtendFun (hα : 0 < α) (s : Set X) (f : TauCeti.HolderSpace α s Y) :
    closure s → Y :=
  Classical.choose (exists_denseExtendFun hα s f)

private lemma holderWith_denseExtendFun (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    HolderWith (nnHolderNorm α (f : s → Y)) α (denseExtendFun hα s f) :=
  (Classical.choose_spec (exists_denseExtendFun hα s f)).1

private lemma denseExtendFun_apply_mem (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) {x : X} (hx : x ∈ s) :
    denseExtendFun hα s f ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ :=
  (Classical.choose_spec (exists_denseExtendFun hα s f)).2 hx

private lemma continuous_denseExtendFun (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    Continuous (denseExtendFun hα s f) :=
  (holderWith_denseExtendFun hα s f).continuous hα

private lemma norm_denseExtendFun_le (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) (y : closure s) :
    ‖denseExtendFun hα s f y‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  have hclosed : IsClosed
      {z : closure s | ‖denseExtendFun hα s f z‖ ≤ ‖f.toBoundedContinuousFunction‖} :=
    isClosed_le (continuous_denseExtendFun hα s f).norm continuous_const
  have hsub : Set.range (inclusionMap s) ⊆
      {z : closure s | ‖denseExtendFun hα s f z‖ ≤ ‖f.toBoundedContinuousFunction‖} := by
    rintro _ ⟨x, rfl⟩
    change ‖denseExtendFun hα s f ⟨x.1, subset_closure x.2⟩‖ ≤ ‖f.toBoundedContinuousFunction‖
    rw [denseExtendFun_apply_mem hα s f x.2]
    simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
  have huniv :
      (Set.univ : Set (closure s)) ⊆
        {z : closure s | ‖denseExtendFun hα s f z‖ ≤ ‖f.toBoundedContinuousFunction‖} := by
    rw [← (denseRange_inclusionMap s).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ y)

private def denseExtendHolder (hα : 0 < α) (s : Set X) (f : TauCeti.HolderSpace α s Y) :
    TauCeti.HolderSpace α (closure s) Y :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (denseExtendFun hα s f)
      (continuous_denseExtendFun hα s f) ‖f.toBoundedContinuousFunction‖
      (norm_denseExtendFun_le hα s f))
    (by
      have hcoe :
          ((BoundedContinuousFunction.ofNormedAddCommGroup (denseExtendFun hα s f)
            (continuous_denseExtendFun hα s f) ‖f.toBoundedContinuousFunction‖
            (norm_denseExtendFun_le hα s f) : closure s →ᵇ Y) : closure s → Y) =
            denseExtendFun hα s f := by
        ext y
        simp
      rw [hcoe]
      exact (holderWith_denseExtendFun hα s f).memHolder)

private lemma denseExtendHolder_apply_mem (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) {x : X} (hx : x ∈ s) :
    denseExtendHolder hα s f ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ := by
  simpa [denseExtendHolder] using denseExtendFun_apply_mem hα s f hx

private lemma denseExtendHolder_eq_of_eq (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) {g : TauCeti.HolderSpace α (closure s) Y}
    (hg : ∀ {x : X} (hx : x ∈ s), g ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩) :
    denseExtendHolder hα s f = g := by
  have hfun : (denseExtendHolder hα s f : closure s → Y) = g := by
    refine (denseRange_inclusionMap s).equalizer
      (denseExtendHolder hα s f).continuous g.continuous ?_
    funext x
    change denseExtendHolder hα s f ⟨x.1, subset_closure x.2⟩ = g ⟨x.1, subset_closure x.2⟩
    rw [denseExtendHolder_apply_mem hα s f x.2, hg x.2]
  exact TauCeti.HolderSpace.ext fun y ↦ congrFun hfun y

private lemma norm_toBoundedContinuousFunction_denseExtendHolder (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    ‖(denseExtendHolder hα s f).toBoundedContinuousFunction‖ =
      ‖f.toBoundedContinuousFunction‖ := by
  refine le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y ↦ ?_
    simpa [denseExtendHolder] using norm_denseExtendFun_le hα s f y
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
      ← denseExtendHolder_apply_mem hα s f x.2]
    simpa using (denseExtendHolder hα s f).toBoundedContinuousFunction.norm_coe_le_norm
      ⟨x.1, subset_closure x.2⟩

private lemma nnHolderNorm_denseExtendHolder (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    nnHolderNorm α (denseExtendHolder hα s f : closure s → Y) = nnHolderNorm α (f : s → Y) := by
  refine le_antisymm ?_ ?_
  · have hcoe : (denseExtendHolder hα s f : closure s → Y) = denseExtendFun hα s f := by
      ext y
      simp [denseExtendHolder]
    rw [hcoe]
    exact (holderWith_denseExtendFun hα s f).nnholderNorm_le
  · have hcomp : ((denseExtendHolder hα s f : closure s → Y) ∘ inclusionMap s) = (f : s → Y) := by
      funext x
      exact denseExtendHolder_apply_mem hα s f x.2
    have hhol :
        HolderWith (nnHolderNorm α (denseExtendHolder hα s f : closure s → Y)) α (f : s → Y) := by
      rw [← hcomp]
      have h := (denseExtendHolder hα s f).holderWith.comp
        (holderWith_one.2 (isometry_inclusionMap s).lipschitzWith)
      simpa using h
    exact hhol.nnholderNorm_le

private lemma norm_denseExtendHolder (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    ‖denseExtendHolder hα s f‖ = ‖f‖ := by
  rw [TauCeti.HolderSpace.norm_def, TauCeti.HolderSpace.norm_def f,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction,
    norm_toBoundedContinuousFunction_denseExtendHolder, nnHolderNorm_denseExtendHolder]

/-- The linear isometry extending a bounded `α`-Hölder function (`0 < α`) from `s : Set X` to
`closure s`, preserving both the uniform norm and the `α`-Hölder seminorm. -/
def denseExtend (hα : 0 < α) (s : Set X) :
    TauCeti.HolderSpace α s Y →ₗᵢ[ℝ] TauCeti.HolderSpace α (closure s) Y where
  toFun := denseExtendHolder hα s
  map_add' f₁ f₂ := denseExtendHolder_eq_of_eq hα s (f₁ + f₂) fun {x} hx ↦ by
    simp [denseExtendHolder_apply_mem hα s f₁ hx, denseExtendHolder_apply_mem hα s f₂ hx]
  map_smul' c f := denseExtendHolder_eq_of_eq hα s (c • f) fun {x} hx ↦ by
    simp [denseExtendHolder_apply_mem hα s f hx]
  norm_map' := norm_denseExtendHolder hα s

/-- On points of `s`, `denseExtend` agrees with the original function. -/
theorem denseExtend_apply_mem (hα : 0 < α) (s : Set X) (f : TauCeti.HolderSpace α s Y)
    {x : X} (hx : x ∈ s) :
    (denseExtend hα s f) ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ :=
  denseExtendHolder_apply_mem hα s f hx

@[simp]
theorem denseExtend_apply_inclusion (hα : 0 < α) (s : Set X) (f : TauCeti.HolderSpace α s Y)
    (x : s) :
    (denseExtend hα s f) (Set.inclusion subset_closure x) = f x :=
  denseExtend_apply_mem hα s f x.2

/-- Uniqueness of `denseExtend`: any bounded `α`-Hölder function on `closure s` agreeing with `f`
on `s` equals `denseExtend hα s f`. -/
theorem denseExtend_eq_of_eqOn (hα : 0 < α) (s : Set X) (f : TauCeti.HolderSpace α s Y)
    {g : TauCeti.HolderSpace α (closure s) Y}
    (hg : ∀ {x : X} (hx : x ∈ s), g ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩) :
    denseExtend hα s f = g :=
  denseExtendHolder_eq_of_eq hα s f hg

/-- Extending to `closure s` preserves the uniform supremum norm. -/
@[simp]
theorem norm_toBoundedContinuousFunction_denseExtend (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    ‖(denseExtend hα s f).toBoundedContinuousFunction‖ = ‖f.toBoundedContinuousFunction‖ :=
  norm_toBoundedContinuousFunction_denseExtendHolder hα s f

/-- Extending to `closure s` preserves the global `α`-Hölder seminorm. -/
@[simp]
theorem nnHolderNorm_denseExtend (hα : 0 < α) (s : Set X) (f : TauCeti.HolderSpace α s Y) :
    nnHolderNorm α (denseExtend hα s f : closure s → Y) = nnHolderNorm α (f : s → Y) :=
  nnHolderNorm_denseExtendHolder hα s f

/-- A bounded `α`-Hölder function (`0 < α`) on `s` lies in `littleHolder α s Y` if and only if
its dense extension lies in `littleHolder α (closure s) Y`. -/
theorem denseExtend_mem_littleHolder_iff (hα : 0 < α) (s : Set X)
    (f : TauCeti.HolderSpace α s Y) :
    denseExtend hα s f ∈ TauCeti.HolderSpace.littleHolder α (closure s) Y ↔
      f ∈ TauCeti.HolderSpace.littleHolder α s Y := by
  constructor
  · intro hg
    rw [TauCeti.HolderSpace.mem_littleHolder_iff] at hg ⊢
    have hcomp : (f : s → Y) = (denseExtend hα s f : closure s → Y) ∘ inclusionMap s := by
      funext x
      exact (denseExtend_apply_mem hα s f x.2).symm
    rw [hcomp]
    exact hg.comp_lipschitzWith (isometry_inclusionMap s).lipschitzWith
  · intro hf
    rw [TauCeti.HolderSpace.mem_littleHolder_iff, TauCeti.memLittleHolder_iff] at hf ⊢
    intro ε hε
    obtain ⟨δ, hδ, hloc⟩ := hf ε hε
    refine ⟨δ, hδ, fun u v huv ↦ ?_⟩
    set r : ℝ := δ - dist u v
    have hr : 0 < r := sub_pos.mpr huv
    let η : ℕ → ℝ := fun n ↦ min (r / 3) (1 / ((n : ℝ) + 1))
    have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ lt_min (by positivity) (by positivity)
    have hx_ex : ∀ n : ℕ, ∃ x : s, dist u (inclusionMap s x) < η n :=
      fun n ↦ Metric.denseRange_iff.1 (denseRange_inclusionMap s) u (η n) (hη_pos n)
    have hy_ex : ∀ n : ℕ, ∃ y : s, dist v (inclusionMap s y) < η n :=
      fun n ↦ Metric.denseRange_iff.1 (denseRange_inclusionMap s) v (η n) (hη_pos n)
    choose x hx using hx_ex
    choose y hy using hy_ex
    have htend : ∀ (z : closure s) (w : ℕ → s), (∀ n, dist z (inclusionMap s (w n)) < η n) →
        Tendsto (fun n : ℕ ↦ inclusionMap s (w n)) atTop (𝓝 z) := by
      intro z w hw
      refine Metric.tendsto_atTop.2 fun ρ hρ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact ((hw n).trans_le (min_le_right _ _)).trans_le (h1.trans hN.le)
    have hx_tend := htend u x hx
    have hy_tend := htend v y hy
    have hlhs : Tendsto (fun n : ℕ ↦
        dist (denseExtend hα s f (inclusionMap s (x n)))
          (denseExtend hα s f (inclusionMap s (y n))))
        atTop (𝓝 (dist (denseExtend hα s f u) (denseExtend hα s f v))) :=
      ((denseExtend hα s f).continuous.tendsto u |>.comp hx_tend).dist
        ((denseExtend hα s f).continuous.tendsto v |>.comp hy_tend)
    have hrhs : Tendsto (fun n : ℕ ↦
        ε * dist (inclusionMap s (x n)) (inclusionMap s (y n)) ^ (α : ℝ))
        atTop (𝓝 (ε * dist u v ^ (α : ℝ))) :=
      tendsto_const_nhds.mul
        (((Real.continuous_rpow_const α.coe_nonneg).continuousAt.tendsto).comp
          (hx_tend.dist hy_tend))
    refine le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦ ?_
    have hdist_lt : dist (x n) (y n) < δ := by
      have htri : dist (inclusionMap s (x n)) (inclusionMap s (y n)) ≤
          dist (inclusionMap s (x n)) u + dist u v + dist v (inclusionMap s (y n)) :=
        (dist_triangle4 _ u v _).trans_eq (by ring)
      have hx' : dist (inclusionMap s (x n)) u < r / 3 := by
        rw [dist_comm]
        exact (hx n).trans_le (min_le_left _ _)
      have hy' : dist v (inclusionMap s (y n)) < r / 3 :=
        (hy n).trans_le (min_le_left _ _)
      change dist (inclusionMap s (x n)) (inclusionMap s (y n)) < δ
      linarith
    have hpt := hloc (x n) (y n) hdist_lt
    rwa [denseExtend_apply_inclusion, denseExtend_apply_inclusion]

/-- The linear isometric equivalence between bounded `α`-Hölder functions (`0 < α`) on `s` and
on `closure s`, whose inverse is restriction along `s ⊆ closure s`. -/
def denseExtendEquiv (hα : 0 < α) (s : Set X) :
    TauCeti.HolderSpace α s Y ≃ₗᵢ[ℝ] TauCeti.HolderSpace α (closure s) Y :=
  LinearIsometryEquiv.ofLinearIsometry
    (denseExtend hα s)
    (TauCeti.HolderSpace.compLipschitzL (inclusionMap s)
      (isometry_inclusionMap s).lipschitzWith).toLinearMap
    (by
      apply LinearMap.ext
      intro g
      simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
        ContinuousLinearMap.coe_coe, LinearMap.id_apply]
      exact denseExtend_eq_of_eqOn hα s _ fun {x} hx ↦ by
        simp [TauCeti.HolderSpace.compLipschitzL_apply])
    (by
      apply LinearMap.ext
      intro f
      ext x
      simp [TauCeti.HolderSpace.compLipschitzL_apply, denseExtend_apply_mem hα s f x.2])

@[simp]
theorem denseExtendEquiv_apply (hα : 0 < α) (s : Set X) (f : TauCeti.HolderSpace α s Y) :
    denseExtendEquiv hα s f = denseExtend hα s f := by
  rw [denseExtendEquiv, LinearIsometryEquiv.coe_ofLinearIsometry]

@[simp]
theorem denseExtendEquiv_symm_apply (hα : 0 < α) (s : Set X)
    (g : TauCeti.HolderSpace α (closure s) Y) (x : s) :
    (denseExtendEquiv hα s).symm g x = g (Set.inclusion subset_closure x) := by
  rw [denseExtendEquiv, LinearIsometryEquiv.coe_ofLinearIsometry_symm]
  simp [TauCeti.HolderSpace.compLipschitzL_apply]

/-- Constant functions are fixed by `denseExtend`. -/
@[simp]
theorem denseExtend_const (hα : 0 < α) (s : Set X) (c : Y) :
    denseExtend hα s (TauCeti.HolderSpace.const c) = TauCeti.HolderSpace.const c :=
  denseExtend_eq_of_eqOn hα s (TauCeti.HolderSpace.const c) fun {_} _ ↦ by simp

end DenseExtend

section DenseExtendAlgebra

variable {α : ℝ≥0} {X A : Type*} [MetricSpace X]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Dense extension of bounded `α`-Hölder functions (`0 < α`) is multiplicative. -/
@[simp]
theorem denseExtend_mul (hα : 0 < α) (s : Set X) (f g : TauCeti.HolderSpace α s A) :
    denseExtend hα s (f * g) = denseExtend hα s f * denseExtend hα s g :=
  denseExtend_eq_of_eqOn hα s (f * g) fun {x} hx ↦ by
    simp [denseExtend_apply_mem hα s f hx, denseExtend_apply_mem hα s g hx]

/-- Dense extension of bounded `α`-Hölder functions (`0 < α`) preserves `1`. -/
@[simp]
theorem denseExtend_one (hα : 0 < α) (s : Set X) :
    denseExtend hα s (1 : TauCeti.HolderSpace α s A) = 1 :=
  denseExtend_eq_of_eqOn hα s 1 fun {_} _ ↦ by simp

end DenseExtendAlgebra

section DenseExtendComplex

variable {α : ℝ≥0} {X : Type*} [MetricSpace X]

/-- For complex-valued bounded `α`-Hölder functions (`0 < α`), dense extension commutes with
multiplication by complex constants. -/
theorem denseExtend_const_mul (hα : 0 < α) (s : Set X) (c : ℂ)
    (f : TauCeti.HolderSpace α s ℂ) :
    denseExtend hα s (TauCeti.HolderSpace.const c * f) =
      TauCeti.HolderSpace.const c * denseExtend hα s f := by
  rw [denseExtend_mul, denseExtend_const]

end DenseExtendComplex

/-! ### Concave-modulus McShane little-Hölder extension (`0 < α < 1`) -/

section ConcaveModulusExtension

private def concaveModulus (M : ℝ) (α : ℝ≥0) (δ : ℕ → ℝ) (t : ℝ) : ℝ :=
  min (2 * M) (⨅ n : ℕ, (1 / ((n : ℝ) + 1)) * t ^ (α : ℝ) + (2 * M / δ n) * t)

private lemma concaveModulus_term_nonneg {M : ℝ} (hM : 0 ≤ M) (α : ℝ≥0) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ (1 / ((n : ℝ) + 1)) * t ^ (α : ℝ) + (2 * M / δ n) * t := by
  have hδn : 0 < δ n := hδ n
  positivity

private lemma bddBelow_concaveModulus_range {M : ℝ} (hM : 0 ≤ M) (α : ℝ≥0) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * t ^ (α : ℝ) + (2 * M / δ n) * t) :=
  ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ concaveModulus_term_nonneg hM α hδ ht n⟩

private lemma concaveModulus_zero {M : ℝ} (hM : 0 ≤ M) {α : ℝ≥0} (hα : 0 < α) (δ : ℕ → ℝ) :
    concaveModulus M α δ 0 = 0 := by
  have hα' : (α : ℝ) ≠ 0 := (NNReal.coe_pos.2 hα).ne'
  have hterm : (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (0 : ℝ) ^ (α : ℝ) + (2 * M / δ n) * 0) =
      fun _ ↦ 0 := by
    funext n
    simp [Real.zero_rpow hα']
  simp only [concaveModulus, hterm, ciInf_const]
  exact min_eq_right (by linarith)

private lemma concaveModulus_nonneg {M : ℝ} (hM : 0 ≤ M) (α : ℝ≥0) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ concaveModulus M α δ t :=
  le_min (by linarith) (le_ciInf fun n ↦ concaveModulus_term_nonneg hM α hδ ht n)

private lemma concaveModulus_le_two_mul (M : ℝ) (α : ℝ≥0) (δ : ℕ → ℝ) (t : ℝ) :
    concaveModulus M α δ t ≤ 2 * M :=
  min_le_left _ _

private lemma monotoneOn_concaveModulus {M : ℝ} (hM : 0 ≤ M) (α : ℝ≥0) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) :
    MonotoneOn (concaveModulus M α δ) (Set.Ici 0) := by
  intro s hs t ht hst
  refine min_le_min le_rfl (ciInf_mono (bddBelow_concaveModulus_range hM α hδ hs) fun n ↦ ?_)
  have hδn : 0 < δ n := hδ n
  have hrpow : s ^ (α : ℝ) ≤ t ^ (α : ℝ) := Real.rpow_le_rpow hs hst α.coe_nonneg
  gcongr

private lemma concaveOn_concaveModulus {M : ℝ} (hM : 0 ≤ M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    ConcaveOn ℝ (Set.Ici 0) (concaveModulus M α δ) := by
  have hα1' : (α : ℝ) ≤ 1 := hα1
  have hrpow : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (α : ℝ)) :=
    Real.concaveOn_rpow α.coe_nonneg hα1'
  have hterm : ∀ n : ℕ, ConcaveOn ℝ (Set.Ici 0)
      (fun t : ℝ ↦ (1 / ((n : ℝ) + 1)) * t ^ (α : ℝ) + (2 * M / δ n) * t) := fun n ↦ by
    have hδn : 0 < δ n := hδ n
    have h1 := hrpow.smul (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
    have h2 := (concaveOn_id (convex_Ici (0 : ℝ))).smul (by positivity : (0 : ℝ) ≤ 2 * M / δ n)
    simpa [Pi.add_def, Pi.smul_def, smul_eq_mul] using h1.add h2
  have hiInf : ConcaveOn ℝ (Set.Ici 0)
      (fun t : ℝ ↦ ⨅ n : ℕ, (1 / ((n : ℝ) + 1)) * t ^ (α : ℝ) + (2 * M / δ n) * t) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    refine le_ciInf fun n ↦ ?_
    have hxle := ciInf_le (bddBelow_concaveModulus_range hM α hδ hx) n
    have hyle := ciInf_le (bddBelow_concaveModulus_range hM α hδ hy) n
    calc
      a • (⨅ m : ℕ, (1 / ((m : ℝ) + 1)) * x ^ (α : ℝ) + (2 * M / δ m) * x) +
          b • (⨅ m : ℕ, (1 / ((m : ℝ) + 1)) * y ^ (α : ℝ) + (2 * M / δ m) * y) ≤
          a • ((1 / ((n : ℝ) + 1)) * x ^ (α : ℝ) + (2 * M / δ n) * x) +
            b • ((1 / ((n : ℝ) + 1)) * y ^ (α : ℝ) + (2 * M / δ n) * y) := by
        simp only [smul_eq_mul]
        gcongr
      _ ≤ (1 / ((n : ℝ) + 1)) * (a • x + b • y) ^ (α : ℝ) +
          (2 * M / δ n) * (a • x + b • y) :=
        (hterm n).2 hx hy ha hb hab
  exact (concaveOn_const (2 * M) (convex_Ici 0)).inf hiInf

private lemma concaveModulus_add_le {M : ℝ} (hM : 0 ≤ M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    concaveModulus M α δ (s + t) ≤ concaveModulus M α δ s + concaveModulus M α δ t := by
  rcases eq_or_lt_of_le (add_nonneg hs ht) with hst0 | hst
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    rw [hs0, ht0, add_zero, concaveModulus_zero hM hα0]
    linarith
  · have hconc := concaveOn_concaveModulus hM hα1 hδ
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have hst_mem : s + t ∈ Set.Ici (0 : ℝ) := hst.le
    have ha : 0 ≤ s / (s + t) := div_nonneg hs hst.le
    have hb : 0 ≤ t / (s + t) := div_nonneg ht hst.le
    have hab : s / (s + t) + t / (s + t) = 1 := by
      rw [← add_div, div_self hst.ne']
    have hs_eq : (s / (s + t)) • (s + t) + (t / (s + t)) • (0 : ℝ) = s := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ s hst.ne'
    have ht_eq : (t / (s + t)) • (s + t) + (s / (s + t)) • (0 : ℝ) = t := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ t hst.ne'
    have hs_ge := hconc.2 hst_mem h0 ha hb hab
    have ht_ge := hconc.2 hst_mem h0 hb ha (by rw [add_comm]; exact hab)
    rw [hs_eq, concaveModulus_zero hM hα0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hs_ge
    rw [ht_eq, concaveModulus_zero hM hα0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at ht_ge
    calc
      concaveModulus M α δ (s + t) =
          (s / (s + t) + t / (s + t)) * concaveModulus M α δ (s + t) := by
        rw [hab, one_mul]
      _ = (s / (s + t)) * concaveModulus M α δ (s + t) +
          (t / (s + t)) * concaveModulus M α δ (s + t) := add_mul _ _ _
      _ ≤ concaveModulus M α δ s + concaveModulus M α δ t := add_le_add hs_ge ht_ge

private lemma concaveModulus_little {M : ℝ} (hM : 0 ≤ M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t : ℝ, 0 ≤ t → t < η → concaveModulus M α δ t ≤ ε * t ^ (α : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hsub_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hα1
  have hcont : Tendsto (fun t : ℝ ↦ (2 * M / δ n) * t ^ (1 - (α : ℝ))) (𝓝 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hsub_pos.le).const_mul (2 * M / δ n)).tendsto 0
    rwa [Real.zero_rpow hsub_pos.ne', mul_zero] at h
  obtain ⟨η, hη, hη_lt⟩ :=
    Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨η, hη, fun t ht htn ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [concaveModulus_zero hM hα0, Real.zero_rpow (NNReal.coe_pos.2 hα0).ne', mul_zero]
  · have htd : dist t 0 < η := by rwa [Real.dist_0_eq_abs, abs_of_pos ht_pos]
    have hlin : (2 * M / δ n) * t ^ (1 - (α : ℝ)) < ε / 2 := hη_lt htd
    have hsplit : t = t ^ (1 - (α : ℝ)) * t ^ (α : ℝ) := by
      rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
    have hle1 : (1 / ((n : ℝ) + 1)) * t ^ (α : ℝ) ≤ (ε / 2) * t ^ (α : ℝ) := by
      gcongr
    have hle2 : (2 * M / δ n) * t ≤ (ε / 2) * t ^ (α : ℝ) := by
      calc
        (2 * M / δ n) * t = ((2 * M / δ n) * t ^ (1 - (α : ℝ))) * t ^ (α : ℝ) := by
          conv_lhs => rw [hsplit]
          ring
        _ ≤ (ε / 2) * t ^ (α : ℝ) := by gcongr
    have hmin : concaveModulus M α δ t ≤
        (1 / ((n : ℝ) + 1)) * t ^ (α : ℝ) + (2 * M / δ n) * t :=
      (min_le_right _ _).trans (ciInf_le (bddBelow_concaveModulus_range hM α hδ ht) n)
    linarith

private lemma dist_le_concaveModulus {X : Type*} [MetricSpace X] {K : Set X}
    {M : ℝ} (hM : 0 ≤ M) {α : ℝ≥0} {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    {f : K → ℝ}
    (hosc : ∀ w₁ w₂ : K, dist (f w₁) (f w₂) ≤ 2 * M)
    (hloc : ∀ n : ℕ, ∀ w₁ w₂ : K,
      dist w₁ w₂ < δ n → dist (f w₁) (f w₂) ≤ (1 / ((n : ℝ) + 1)) * dist w₁ w₂ ^ (α : ℝ))
    (w₁ w₂ : K) :
    dist (f w₁) (f w₂) ≤ concaveModulus M α δ (dist w₁ w₂) := by
  refine le_min (hosc w₁ w₂) (le_ciInf fun n ↦ ?_)
  have hδn : 0 < δ n := hδ n
  rcases lt_or_ge (dist w₁ w₂) (δ n) with hlt | hge
  · have h1 := hloc n w₁ w₂ hlt
    have h2 : 0 ≤ (2 * M / δ n) * dist w₁ w₂ := by positivity
    linarith
  · have hdiv : 1 ≤ dist w₁ w₂ / δ n := (one_le_div hδn).2 hge
    have h1 : 2 * M ≤ (2 * M / δ n) * dist w₁ w₂ := by
      calc
        2 * M = (2 * M) * 1 := (mul_one _).symm
        _ ≤ (2 * M) * (dist w₁ w₂ / δ n) := by gcongr
        _ = (2 * M / δ n) * dist w₁ w₂ := by ring
    have h2 : 0 ≤ (1 / ((n : ℝ) + 1)) * dist w₁ w₂ ^ (α : ℝ) := by positivity
    linarith [hosc w₁ w₂]

private lemma abs_clamp_sub_clamp_le (M a b : ℝ) :
    |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := by
  have hmax : |max (-M) (min M a) - max (-M) (min M b)| ≤ |min M a - min M b| := by
    simpa using abs_max_sub_max_le_max (-M) (min M a) (-M) (min M b)
  have hmin : |min M a - min M b| ≤ |a - b| := by
    simpa using abs_min_sub_min_le_max M a M b
  exact hmax.trans hmin

/-- **Concave-modulus McShane extension for real little-Hölder functions (`0 < α < 1`).** Every
real-valued function in `TauCeti.HolderSpace.littleHolder α K ℝ` on a nonempty subset `K : Set X`
extends to a function in `TauCeti.HolderSpace.littleHolder α X ℝ` without increasing the uniform
supremum norm. -/
theorem exists_littleHolder_extend_real {X : Type*} [MetricSpace X] {K : Set X}
    (hK : K.Nonempty) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {f : TauCeti.HolderSpace α K ℝ} (hf : f ∈ TauCeti.HolderSpace.littleHolder α K ℝ) :
    ∃ g : TauCeti.HolderSpace α X ℝ,
      g ∈ TauCeti.HolderSpace.littleHolder α X ℝ ∧ (∀ x : K, g x.1 = f x) ∧
        ‖g.toBoundedContinuousFunction‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  set M : ℝ := ‖f.toBoundedContinuousFunction‖
  have hM : 0 ≤ M := norm_nonneg _
  have hfb : ∀ w : K, |f w| ≤ M := fun w ↦ by
    simpa [Real.norm_eq_abs, M] using f.toBoundedContinuousFunction.norm_coe_le_norm w
  have hosc : ∀ w₁ w₂ : K, dist (f w₁) (f w₂) ≤ 2 * M := fun w₁ w₂ ↦ by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hfb w₁, hfb w₂])
  rw [TauCeti.HolderSpace.mem_littleHolder_iff, TauCeti.memLittleHolder_iff] at hf
  have hδ_ex : ∀ n : ℕ, ∃ δn : ℝ, 0 < δn ∧
      ∀ w₁ w₂ : K, dist w₁ w₂ < δn →
        dist (f w₁) (f w₂) ≤ (1 / ((n : ℝ) + 1)) * dist w₁ w₂ ^ (α : ℝ) :=
    fun n ↦ hf (1 / ((n : ℝ) + 1)) (by positivity)
  choose δ hδ_pos hloc using hδ_ex
  let Ω : ℝ → ℝ := concaveModulus M α δ
  have hK_ne : Nonempty K := hK.to_subtype
  have hbdd : ∀ z : X, BddBelow (Set.range fun w : K ↦ f w + Ω (dist z w.1)) := fun z ↦
    ⟨-M, fun _ ⟨w, hw⟩ ↦ hw ▸ by
      linarith [(abs_le.1 (hfb w)).1,
        concaveModulus_nonneg hM α hδ_pos (dist_nonneg : 0 ≤ dist z w.1)]⟩
  let h : X → ℝ := fun z ↦ ⨅ w : K, f w + Ω (dist z w.1)
  let g₀ : X → ℝ := fun z ↦ max (-M) (min M (h z))
  have hg₀_bound : ∀ z : X, ‖g₀ z‖ ≤ M := fun z ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩
  have hg₀_ext : ∀ x : K, g₀ x.1 = f x := by
    intro x
    have hx_le : h x.1 ≤ f x := by
      refine (ciInf_le (hbdd x.1) x).trans_eq ?_
      dsimp only [Ω]
      rw [dist_self, concaveModulus_zero hM hα0, add_zero]
    have hle_x : f x ≤ h x.1 := by
      refine le_ciInf fun w ↦ ?_
      have hdist := dist_le_concaveModulus hM hδ_pos hosc hloc x w
      rw [Real.dist_eq] at hdist
      have hsub : f x - f w ≤ Ω (dist x.1 w.1) := (le_abs_self _).trans hdist
      linarith
    have hx_eq : h x.1 = f x := le_antisymm hx_le hle_x
    have hfx_abs := abs_le.1 (hfb x)
    simp only [g₀, hx_eq, min_eq_right hfx_abs.2, max_eq_right hfx_abs.1]
  have hg₀_mod : ∀ z₁ z₂ : X, dist (g₀ z₁) (g₀ z₂) ≤ Ω (dist z₁ z₂) := by
    intro z₁ z₂
    have hh_one_side : ∀ a b : X, h a - h b ≤ Ω (dist a b) := by
      intro a b
      have hle_b : h a - Ω (dist a b) ≤ h b := by
        refine le_ciInf fun w ↦ ?_
        have hwa : h a ≤ f w + Ω (dist a w.1) := ciInf_le (hbdd a) w
        have hmono : Ω (dist a w.1) ≤ Ω (dist a b + dist b w.1) :=
          monotoneOn_concaveModulus hM α hδ_pos dist_nonneg (add_nonneg dist_nonneg dist_nonneg)
            (dist_triangle a b w.1)
        have hsubadd : Ω (dist a b + dist b w.1) ≤ Ω (dist a b) + Ω (dist b w.1) :=
          concaveModulus_add_le hM hα0 hα1.le hδ_pos dist_nonneg dist_nonneg
        linarith
      linarith
    have hh_abs : |h z₁ - h z₂| ≤ Ω (dist z₁ z₂) := by
      refine abs_le.2 ⟨?_, hh_one_side z₁ z₂⟩
      have h21 := hh_one_side z₂ z₁
      rw [dist_comm] at h21
      linarith
    rw [Real.dist_eq]
    exact (abs_clamp_sub_clamp_le M (h z₁) (h z₂)).trans hh_abs
  have hg₀_little : TauCeti.MemLittleHolder α g₀ := by
    rw [TauCeti.memLittleHolder_iff]
    intro ε hε
    obtain ⟨η, hη, hη_le⟩ := concaveModulus_little hM hα0 hα1 hδ_pos hε
    refine ⟨η, hη, fun z₁ z₂ hz ↦ (hg₀_mod z₁ z₂).trans (hη_le _ dist_nonneg hz)⟩
  have hg₀_holder : MemHolder α g₀ := by
    obtain ⟨δ₀, hδ₀, hloc₀⟩ := TauCeti.memLittleHolder_iff.1 hg₀_little 1 one_pos
    set δ₀nn : ℝ≥0 := ⟨δ₀, hδ₀.le⟩
    have hδ₀nn : 0 < δ₀nn := hδ₀
    have hosc_g₀ : ∀ z₁ ∈ (Set.univ : Set X), ∀ z₂ ∈ (Set.univ : Set X),
        dist (g₀ z₁) (g₀ z₂) ≤ ((2 * ‖f.toBoundedContinuousFunction‖₊ : ℝ≥0) : ℝ) := by
      intro z₁ _ z₂ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by
        have hb₁ := hg₀_bound z₁
        have hb₂ := hg₀_bound z₂
        rw [Real.norm_eq_abs] at hb₁ hb₂
        push_cast
        linarith)
    have hhol : HolderOnWith
        (1 + (2 * ‖f.toBoundedContinuousFunction‖₊) * δ₀nn ^ (-(α : ℝ))) α g₀ Set.univ :=
      HolderOnWith.of_dist_lt_of_dist_le hδ₀nn
        (fun z₁ _ z₂ _ hlt ↦ by simpa using hloc₀ z₁ z₂ hlt) hosc_g₀
    exact (holderOnWith_univ.1 hhol).memHolder
  have hg₀_cont : Continuous g₀ := hg₀_holder.holderWith.continuous hα0
  let g : TauCeti.HolderSpace α X ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (.ofNormedAddCommGroup g₀ hg₀_cont M hg₀_bound)
      (by simpa using hg₀_holder)
  have hg_coe : (g : X → ℝ) = g₀ := funext fun z ↦ by simp [g]
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [TauCeti.HolderSpace.mem_littleHolder_iff, hg_coe]
    exact hg₀_little
  · intro x
    rw [← hg₀_ext x, ← hg_coe]
  · exact (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ by
      simpa [g] using hg₀_bound z

/-- **Concave-modulus McShane extension for complex little-Hölder functions (`0 < α < 1`).** Every
complex-valued function in `TauCeti.HolderSpace.littleHolder α K ℂ` on a nonempty subset `K : Set X`
extends to a function in `TauCeti.HolderSpace.littleHolder α X ℂ`. -/
theorem exists_littleHolder_extend_complex {X : Type*} [MetricSpace X] {K : Set X}
    (hK : K.Nonempty) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {f : TauCeti.HolderSpace α K ℂ} (hf : f ∈ TauCeti.HolderSpace.littleHolder α K ℂ) :
    ∃ g : TauCeti.HolderSpace α X ℂ,
      g ∈ TauCeti.HolderSpace.littleHolder α X ℂ ∧ (∀ x : K, g x.1 = f x) := by
  have hfRe : TauCeti.HolderSpace.compLeftL Complex.reCLM f ∈
      TauCeti.HolderSpace.littleHolder α K ℝ :=
    TauCeti.HolderSpace.compLeftL_mem_littleHolder Complex.reCLM hf
  have hfIm : TauCeti.HolderSpace.compLeftL Complex.imCLM f ∈
      TauCeti.HolderSpace.littleHolder α K ℝ :=
    TauCeti.HolderSpace.compLeftL_mem_littleHolder Complex.imCLM hf
  obtain ⟨gRe, hgRe_mem, hgRe_eq, _⟩ := exists_littleHolder_extend_real hK hα0 hα1 hfRe
  obtain ⟨gIm, hgIm_mem, hgIm_eq, _⟩ := exists_littleHolder_extend_real hK hα0 hα1 hfIm
  let imCLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  let g : TauCeti.HolderSpace α X ℂ :=
    TauCeti.HolderSpace.compLeftL Complex.ofRealCLM gRe +
      TauCeti.HolderSpace.compLeftL imCLM gIm
  refine ⟨g, (TauCeti.HolderSpace.littleHolder α X ℂ).add_mem
    (TauCeti.HolderSpace.compLeftL_mem_littleHolder Complex.ofRealCLM hgRe_mem)
    (TauCeti.HolderSpace.compLeftL_mem_littleHolder imCLM hgIm_mem), fun x ↦ ?_⟩
  simp only [g, imCLM, TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.compLeftL_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    Complex.real_smul]
  rw [hgRe_eq x, hgIm_eq x]
  simp [Complex.re_add_im]

end ConcaveModulusExtension

/-! ### Concrete examples on `[0, 1]` and `(0, 1)` -/

section Examples

private lemma holderWith_subtype_val_Icc :
    HolderWith 3 (1 / 2 : ℝ≥0) (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) := by
  have h := ((LipschitzWith.subtype_val (Set.Icc (0 : ℝ) 1)).lipschitzOnWith
    (s := Set.univ)).holderOnWith_of_norm_le (M := 1) (α := 1 / 2)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]
      exact x.2.2)
    (by norm_num)
  norm_num at h
  exact holderOnWith_univ.1 h

private lemma holderWith_subtype_val_Ioo :
    HolderWith 3 (1 / 2 : ℝ≥0) (fun x : Set.Ioo (0 : ℝ) 1 ↦ (x : ℝ)) := by
  have h := ((LipschitzWith.subtype_val (Set.Ioo (0 : ℝ) 1)).lipschitzOnWith
    (s := Set.univ)).holderOnWith_of_norm_le (M := 1) (α := 1 / 2)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos x.2.1]
      exact x.2.2.le)
    (by norm_num)
  norm_num at h
  exact holderOnWith_univ.1 h

/-- The coordinate inclusion `x ↦ (x : ℝ)` on `[0, 1]` as an element of
`TauCeti.HolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) ℝ`. -/
def unitIntervalCoord : TauCeti.HolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) ℝ :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (.ofNormedAddCommGroup (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) continuous_subtype_val 1
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]
        exact x.2.2))
    (by simpa using holderWith_subtype_val_Icc.memHolder)

@[simp]
theorem unitIntervalCoord_apply (x : Set.Icc (0 : ℝ) 1) : unitIntervalCoord x = (x : ℝ) := by
  simp [unitIntervalCoord]

/-- The coordinate map `x ↦ (x : ℝ)` on `[0, 1]` lies in
`TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc 0 1) ℝ`. -/
theorem unitIntervalCoord_mem_littleHolder :
    unitIntervalCoord ∈ TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc (0 : ℝ) 1) ℝ := by
  rw [TauCeti.HolderSpace.mem_littleHolder_iff]
  have hfun : (unitIntervalCoord : Set.Icc (0 : ℝ) 1 → ℝ) = Subtype.val :=
    funext unitIntervalCoord_apply
  rw [hfun]
  exact (LipschitzWith.subtype_val (Set.Icc (0 : ℝ) 1)).memLittleHolder (by norm_num)

/-- The coordinate inclusion `x ↦ (x : ℝ)` on `(0, 1)` as an element of
`TauCeti.HolderSpace (1 / 2) (Set.Ioo (0 : ℝ) 1) ℝ`. -/
def unitOpenIntervalCoord : TauCeti.HolderSpace (1 / 2) (Set.Ioo (0 : ℝ) 1) ℝ :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (.ofNormedAddCommGroup (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) continuous_subtype_val 1
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos x.2.1]
        exact x.2.2.le))
    (by simpa using holderWith_subtype_val_Ioo.memHolder)

@[simp]
theorem unitOpenIntervalCoord_apply (x : Set.Ioo (0 : ℝ) 1) :
    unitOpenIntervalCoord x = (x : ℝ) := by
  simp [unitOpenIntervalCoord]

/-- The coordinate map `x ↦ (x : ℝ)` on `(0, 1)` lies in
`TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Ioo 0 1) ℝ`. -/
theorem unitOpenIntervalCoord_mem_littleHolder :
    unitOpenIntervalCoord ∈ TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Ioo (0 : ℝ) 1) ℝ := by
  rw [TauCeti.HolderSpace.mem_littleHolder_iff]
  have hfun : (unitOpenIntervalCoord : Set.Ioo (0 : ℝ) 1 → ℝ) = Subtype.val :=
    funext unitOpenIntervalCoord_apply
  rw [hfun]
  exact (LipschitzWith.subtype_val (Set.Ioo (0 : ℝ) 1)).memLittleHolder (by norm_num)

/-- Applying `denseExtend` to `unitOpenIntervalCoord` on `(0, 1)` produces a little `1 / 2`-Hölder
function on `closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1`. -/
theorem denseExtend_unitOpenIntervalCoord_mem_littleHolder :
    denseExtend (by norm_num : (0 : ℝ≥0) < 1 / 2) (Set.Ioo (0 : ℝ) 1) unitOpenIntervalCoord ∈
      TauCeti.HolderSpace.littleHolder (1 / 2) (closure (Set.Ioo (0 : ℝ) 1)) ℝ :=
  (denseExtend_mem_littleHolder_iff _ _ _).2 unitOpenIntervalCoord_mem_littleHolder

/-- Extending `x ↦ (x : ℝ)` from `(0, 1)` to `closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1`
recovers `x ↦ (x : ℝ)` pointwise everywhere on the closure. -/
theorem denseExtend_unitOpenIntervalCoord_apply (x : closure (Set.Ioo (0 : ℝ) 1)) :
    denseExtend (by norm_num : (0 : ℝ≥0) < 1 / 2) (Set.Ioo (0 : ℝ) 1) unitOpenIntervalCoord x =
      (x : ℝ) := by
  have hfun :
      (denseExtend (by norm_num : (0 : ℝ≥0) < 1 / 2) (Set.Ioo (0 : ℝ) 1) unitOpenIntervalCoord :
        closure (Set.Ioo (0 : ℝ) 1) → ℝ) = Subtype.val := by
    refine (denseRange_inclusionMap (Set.Ioo (0 : ℝ) 1)).equalizer
      (denseExtend _ _ _).continuous continuous_subtype_val ?_
    funext y
    change denseExtend _ (Set.Ioo (0 : ℝ) 1) unitOpenIntervalCoord
      ⟨y.1, subset_closure y.2⟩ = y.1
    rw [denseExtend_apply_mem _ _ _ y.2, unitOpenIntervalCoord_apply]
  exact congrFun hfun x

/-- Applying `exists_littleHolder_extend_real` to `unitIntervalCoord` yields a non-constant
extension in `TauCeti.HolderSpace.littleHolder (1 / 2) ℝ ℝ` agreeing with `id` on `[0, 1]`. -/
theorem exists_littleHolder_extend_unitIntervalCoord :
    ∃ g : TauCeti.HolderSpace (1 / 2) ℝ ℝ,
      g ∈ TauCeti.HolderSpace.littleHolder (1 / 2) ℝ ℝ ∧
        (∀ x : Set.Icc (0 : ℝ) 1, g x.1 = (x : ℝ)) ∧
        ‖g.toBoundedContinuousFunction‖ ≤ ‖unitIntervalCoord.toBoundedContinuousFunction‖ ∧
        g 0 = 0 ∧ g 1 = 1 := by
  have hK : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨g, hg_mem, hg_ext, hg_norm⟩ :=
    exists_littleHolder_extend_real hK (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num)
      unitIntervalCoord_mem_littleHolder
  refine ⟨g, hg_mem, fun x ↦ ?_, hg_norm, ?_, ?_⟩
  · simpa using hg_ext x
  · simpa using hg_ext ⟨0, left_mem_Icc.2 zero_le_one⟩
  · simpa using hg_ext ⟨1, right_mem_Icc.2 zero_le_one⟩

end Examples

end HolderSpace
