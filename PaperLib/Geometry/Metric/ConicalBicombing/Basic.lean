module

public import PaperLib.Geometry.Metric.BusemannSpace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conical Geodesic Bicombings, Models, and Symmetric Tuple Means

This module defines conical geodesic bicombings on pseudometric and metric spaces, $\sigma$-convex
subsets and closed $\sigma$-convex hulls, canonical conical bicombing models on real seminormed
spaces, Busemann spaces, and $\mathrm{CAT}(0)$ spaces, the symmetric conical midpoint operator
`Metric.ConicalBicombing.symMid`, and the Es-Sahib--Heinich / Navas symmetric $1$-Lipschitz
$n$-tuple means `Metric.ConicalBicombing.tupleMean`.

## Main declarations

- `Metric.ConicalBicombing`, `Metric.ConicalBicombing.IsConvex`,
  `Metric.ConicalBicombing.closedConvexHull`: conical geodesic bicombings, $\sigma$-convexity,
  and closed $\sigma$-convex hulls.
- `Metric.ConicalBicombing.ofNormedSpace`, `Metric.ConicalBicombing.ofBusemannSpace`,
  `Metric.ConicalBicombing.ofCATZeroSpace`: canonical conical bicombing structures on real
  seminormed spaces, Busemann spaces, and $\mathrm{CAT}(0)$ spaces.
- `Metric.ConicalBicombing.symMid`, `Metric.ConicalBicombing.tupleMean`: symmetric conical
  midpoints and symmetric $1$-Lipschitz $n$-tuple means.
-/

public section
noncomputable section

open Filter Finset Set
open scoped BigOperators Topology

namespace Metric

/-! ### 1. Conical Geodesic Bicombings and Closed $\sigma$-Convex Hulls -/

/-- A *conical geodesic bicombing* on a pseudometric space `X` assigns to each ordered pair
`(x, y)` a constant-speed minimizing geodesic `σ x y : [0, 1] → X` from `x` to `y` such that
`dist (σ x y t) (σ x' y' t) ≤ (1 - t) * dist x x' + t * dist y y'` for all `t ∈ [0, 1]`. -/
structure ConicalBicombing (X : Type*) [PseudoMetricSpace X] where
  /-- The geodesic selector `(x, y, t) ↦ σ x y t`. -/
  toFun : X → X → ℝ → X
  /-- Initial endpoint condition at `t = 0`. -/
  apply_zero' : ∀ x y : X, toFun x y 0 = x
  /-- Terminal endpoint condition at `t = 1`. -/
  apply_one' : ∀ x y : X, toFun x y 1 = y
  /-- Constant-speed minimizing geodesic property on `[0, 1]`. -/
  dist_apply_eq' : ∀ {x y : X} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    dist (toFun x y s) (toFun x y t) = |s - t| * dist x y
  /-- Conical distance convexity inequality along geodesic segments. -/
  dist_conical' : ∀ {x y x' y' : X} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    dist (toFun x y t) (toFun x' y' t) ≤ (1 - t) * dist x x' + t * dist y y'

namespace ConicalBicombing

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- Interpret a `ConicalBicombing X` directly as its underlying bicombing map `X → X → ℝ → X`. -/
instance instDFunLike : DFunLike (ConicalBicombing X) X (fun _ ↦ X → ℝ → X) where
  coe := ConicalBicombing.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {σ₁ σ₂ : ConicalBicombing X} (h : ∀ x y t, σ₁ x y t = σ₂ x y t) :
    σ₁ = σ₂ := DFunLike.ext _ _ fun x ↦ funext₂ (h x)

@[simp] theorem coe_mk (f : X → X → ℝ → X) (h0 h1 hd hc) :
    ((⟨f, h0, h1, hd, hc⟩ : ConicalBicombing X) : X → X → ℝ → X) = f := rfl

@[simp, grind =] theorem apply_zero (σ : ConicalBicombing X) (x y : X) :
    σ x y 0 = x := σ.apply_zero' x y

@[simp, grind =] theorem apply_one (σ : ConicalBicombing X) (x y : X) :
    σ x y 1 = y := σ.apply_one' x y

theorem dist_apply_eq (σ : ConicalBicombing X) {x y : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (σ x y s) (σ x y t) = |s - t| * dist x y := σ.dist_apply_eq' hs ht

theorem dist_conical (σ : ConicalBicombing X) {x y x' y' : X} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (σ x y t) (σ x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := σ.dist_conical' ht

theorem isGeodesicSegment (σ : ConicalBicombing X) (x y : X) :
    TauCeti.IsGeodesicSegment (σ x y) x y :=
  ⟨σ.apply_zero x y, σ.apply_one x y, fun _ hs _ ht ↦ σ.dist_apply_eq hs ht⟩

@[continuity, fun_prop] theorem continuousOn (σ : ConicalBicombing X) (x y : X) :
    ContinuousOn (σ x y) (Icc 0 1) := (σ.isGeodesicSegment x y).continuousOn

theorem dist_source_apply (σ : ConicalBicombing X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist x (σ x y t) = t * dist x y :=
  (σ.isGeodesicSegment x y).dist_source_apply ht

theorem dist_apply_target (σ : ConicalBicombing X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (σ x y t) y = (1 - t) * dist x y :=
  (σ.isGeodesicSegment x y).dist_apply_target ht

/-- A subset `S ⊆ X` is *`σ`-convex* if `σ x y t ∈ S` whenever `x, y ∈ S` and `t ∈ [0, 1]`. -/
@[expose] def IsConvex (σ : ConicalBicombing X) (S : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → σ x y t ∈ S

theorem isConvex_def (σ : ConicalBicombing X) (S : Set X) :
    σ.IsConvex S = (∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → σ x y t ∈ S) := rfl

@[grind =] theorem isConvex_iff (σ : ConicalBicombing X) {S : Set X} :
    σ.IsConvex S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → σ x y t ∈ S :=
  Iff.rfl

@[simp] theorem isConvex_empty (σ : ConicalBicombing X) : σ.IsConvex ∅ := fun _ hx ↦ hx.elim

@[simp] theorem isConvex_univ (σ : ConicalBicombing X) : σ.IsConvex univ :=
  fun _ _ _ _ _ _ ↦ mem_univ _

theorem IsConvex.inter (σ : ConicalBicombing X) {S₁ S₂ : Set X}
    (h₁ : σ.IsConvex S₁) (h₂ : σ.IsConvex S₂) : σ.IsConvex (S₁ ∩ S₂) :=
  fun _ hx _ hy _ ht ↦ ⟨h₁ hx.1 hy.1 ht, h₂ hx.2 hy.2 ht⟩

theorem isConvex_sInter (σ : ConicalBicombing X) {ℱ : Set (Set X)}
    (h : ∀ S ∈ ℱ, σ.IsConvex S) : σ.IsConvex (⋂₀ ℱ) :=
  fun _ hx _ hy _ ht S hS ↦ h S hS (hx S hS) (hy S hS) ht

theorem isConvex_iInter (σ : ConicalBicombing X) {ι : Sort*} {S : ι → Set X}
    (h : ∀ i, σ.IsConvex (S i)) : σ.IsConvex (⋂ i, S i) :=
  fun _ hx _ hy _ ht ↦ mem_iInter.2 fun i ↦ h i (mem_iInter.1 hx i) (mem_iInter.1 hy i) ht

@[simp] theorem isConvex_closedBall (σ : ConicalBicombing X) (p : X) (r : ℝ) :
    σ.IsConvex (closedBall p r) := by
  intro x hx y hy t ht; rw [mem_closedBall] at hx hy ⊢
  have hpp : dist (σ p p t) p = 0 := by simpa using σ.dist_apply_target p p ht
  nlinarith [ht.1, ht.2, σ.dist_conical (x := x) (y := y) (x' := p) (y' := p) ht,
    dist_triangle (σ x y t) (σ p p t) p]

/-- The *closed `σ`-convex hull* $\overline{\mathrm{conv}}_\sigma(A)$. -/
@[expose] def closedConvexHull (σ : ConicalBicombing X) (A : Set X) : Set X :=
  ⋂₀ {S : Set X | IsClosed S ∧ σ.IsConvex S ∧ A ⊆ S}

theorem closedConvexHull_def (σ : ConicalBicombing X) (A : Set X) :
    σ.closedConvexHull A = ⋂₀ {S : Set X | IsClosed S ∧ σ.IsConvex S ∧ A ⊆ S} := rfl

theorem subset_closedConvexHull (σ : ConicalBicombing X) (A : Set X) :
    A ⊆ σ.closedConvexHull A := subset_sInter fun _ hS ↦ hS.2.2

theorem isClosed_closedConvexHull (σ : ConicalBicombing X) (A : Set X) :
    IsClosed (σ.closedConvexHull A) := isClosed_sInter fun _ hS ↦ hS.1

theorem isConvex_closedConvexHull (σ : ConicalBicombing X) (A : Set X) :
    σ.IsConvex (σ.closedConvexHull A) := σ.isConvex_sInter fun _ hS ↦ hS.2.1

theorem closedConvexHull_min (σ : ConicalBicombing X) {A S : Set X}
    (hAS : A ⊆ S) (hS_closed : IsClosed S) (hS_conv : σ.IsConvex S) :
    σ.closedConvexHull A ⊆ S := sInter_subset_of_mem ⟨hS_closed, hS_conv, hAS⟩

theorem closedConvexHull_mono (σ : ConicalBicombing X) {A B : Set X} (hAB : A ⊆ B) :
    σ.closedConvexHull A ⊆ σ.closedConvexHull B :=
  σ.closedConvexHull_min (hAB.trans (σ.subset_closedConvexHull B))
    (σ.isClosed_closedConvexHull B) (σ.isConvex_closedConvexHull B)

@[simp] theorem closedConvexHull_idempotent (σ : ConicalBicombing X) (A : Set X) :
    σ.closedConvexHull (σ.closedConvexHull A) = σ.closedConvexHull A :=
  le_antisymm (σ.closedConvexHull_min Subset.rfl (σ.isClosed_closedConvexHull A)
    (σ.isConvex_closedConvexHull A)) (σ.subset_closedConvexHull _)

@[simp] theorem closedConvexHull_empty (σ : ConicalBicombing X) : σ.closedConvexHull ∅ = ∅ :=
  eq_empty_of_subset (σ.closedConvexHull_min (empty_subset _) isClosed_empty σ.isConvex_empty) rfl

theorem closedConvexHull_subset_closedBall (σ : ConicalBicombing X) {A : Set X} {p : X} {r : ℝ}
    (hA : A ⊆ closedBall p r) : σ.closedConvexHull A ⊆ closedBall p r :=
  σ.closedConvexHull_min hA isClosed_closedBall (σ.isConvex_closedBall p r)

/-- Any pairwise distance bound `D` on `A` persists across `σ.closedConvexHull A`. -/
theorem dist_le_of_mem_closedConvexHull (σ : ConicalBicombing X) {A : Set X} {D : ℝ}
    (hD : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) {x y : X}
    (hx : x ∈ σ.closedConvexHull A) (hy : y ∈ σ.closedConvexHull A) : dist x y ≤ D := by
  have hxa : ∀ a ∈ A, dist a x ≤ D := fun a ha ↦ by
    have hmem := σ.closedConvexHull_subset_closedBall
      (fun b hb ↦ mem_closedBall.2 (hD b hb a ha)) hx
    rwa [mem_closedBall, dist_comm] at hmem
  have hyx := σ.closedConvexHull_subset_closedBall (fun a ha ↦ mem_closedBall.2 (hxa a ha)) hy
  rwa [mem_closedBall, dist_comm] at hyx

end PseudoMetric

section Metric
variable {X : Type*} [MetricSpace X]

@[simp, grind =] theorem apply_self (σ : ConicalBicombing X) (x : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : σ x x t = x :=
  dist_eq_zero.1 <| by simpa [dist_comm] using σ.dist_source_apply x x ht

@[simp] theorem isConvex_singleton (σ : ConicalBicombing X) (x : X) : σ.IsConvex {x} := by
  intro a ha b hb t ht; rw [mem_singleton_iff] at ha hb; rw [ha, hb]; exact σ.apply_self x ht

@[simp] theorem closedConvexHull_singleton (σ : ConicalBicombing X) (x : X) :
    σ.closedConvexHull {x} = {x} :=
  le_antisymm (σ.closedConvexHull_min Subset.rfl isClosed_singleton (σ.isConvex_singleton x))
    (σ.subset_closedConvexHull {x})

end Metric

/-! ### 2. Canonical Conical Bicombings on Normed, Busemann, and CAT(0) Spaces -/

section Models

/-- The canonical affine conical bicombing `(x, y, t) ↦ (1 - t) • x + t • y` on a real
seminormed space. -/
@[expose] def ofNormedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConicalBicombing E where
  toFun x y t := (1 - t) • x + t • y
  apply_zero' x y := by simp
  apply_one' x y := by simp
  dist_apply_eq' {x y s t} _ _ := by
    rw [dist_eq_norm, dist_comm x y, dist_eq_norm,
      show ((1 - s) • x + s • y) - ((1 - t) • x + t • y) = (s - t) • (y - x) by module,
      norm_smul, Real.norm_eq_abs]
  dist_conical' {x y x' y' t} ht := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show ((1 - t) • x + t • y) - ((1 - t) • x' + t • y') =
        (1 - t) • (x - x') + t • (y - y') by module]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]

@[simp, grind =] theorem ofNormedSpace_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (t : ℝ) : ofNormedSpace E x y t = (1 - t) • x + t • y := rfl

/-- On a real seminormed space, `Convex ℝ S` coincides with `(ofNormedSpace E).IsConvex S`. -/
theorem convex_iff_isConvex_ofNormedSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} : Convex ℝ S ↔ (ofNormedSpace E).IsConvex S := by
  refine ⟨fun hS x hx y hy t ht ↦ hS hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
  intro hS x hx y hy a b ha hb hab
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  rw [show a = 1 - b by linarith]; exact hS hx hy hb_mem

/-- On a real seminormed space, `(ofNormedSpace E).closedConvexHull A` equals
`closure (convexHull ℝ A)`. -/
theorem closedConvexHull_ofNormedSpace_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Set E) :
    (ofNormedSpace E).closedConvexHull A = closure (convexHull ℝ A) :=
  le_antisymm
    ((ofNormedSpace E).closedConvexHull_min (subset_convexHull ℝ A |>.trans subset_closure)
      isClosed_closure (convex_iff_isConvex_ofNormedSpace.1 (convex_convexHull ℝ A).closure))
    (closure_minimal (convexHull_min ((ofNormedSpace E).subset_closedConvexHull A)
      (convex_iff_isConvex_ofNormedSpace.2 ((ofNormedSpace E).isConvex_closedConvexHull A)))
      ((ofNormedSpace E).isClosed_closedConvexHull A))

/-- The canonical conical geodesic bicombing on a Busemann space `X`. -/
@[expose] def ofBusemannSpace (X : Type*) [MetricSpace X] [IsBusemannSpace X] :
    ConicalBicombing X where
  toFun x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose
  apply_zero' x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.source
  apply_one' x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.target
  dist_apply_eq' {x y _ _} hs ht :=
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.dist_eq _ hs _ ht
  dist_conical' {x y x' y' _} ht :=
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.dist_le_convex_comb
      (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x' y').choose_spec ht

/-- The canonical conical geodesic bicombing on a $\mathrm{CAT}(0)$ metric space `X`. -/
@[expose] def ofCATZeroSpace (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    ConicalBicombing X where
  toFun := TauCeti.catZeroGeodesic
  apply_zero' := TauCeti.catZeroGeodesic_zero
  apply_one' := TauCeti.catZeroGeodesic_one
  dist_apply_eq' {x y _ _} hs ht :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic x y).dist_eq _ hs _ ht
  dist_conical' {x y x' y' _} ht :=
    (TauCeti.isGeodesicSegment_catZeroGeodesic x y).dist_le_add
      (TauCeti.isGeodesicSegment_catZeroGeodesic x' y') ht

@[simp, grind =] theorem ofCATZeroSpace_apply {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (x y : X) (t : ℝ) :
    ofCATZeroSpace X x y t = TauCeti.catZeroGeodesic x y t := rfl

end Models

/-! ### 3. Symmetric Conical Midpoints and Symmetric $1$-Lipschitz $n$-Tuple Means -/

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {f : α → ℕ → ℝ} {l : α → ℝ}
    (h : ∀ a, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun n ↦ ∑ a : α, f a n) atTop (𝓝 (∑ a : α, l a)) := by
  classical
  exact Finset.induction_on (Finset.univ : Finset α) (by simp) fun a s ha ih ↦ by
    simpa only [Finset.sum_insert ha] using (h a).add ih

private lemma tendsto_of_dist_le_geo {α : Type*} [PseudoMetricSpace α]
    {u v : ℕ → α} {l : α} (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : Tendsto u atTop (𝓝 l)) (huv : ∀ k : ℕ, dist (v k) (u k) ≤ c * r ^ k) :
    Tendsto v atTop (𝓝 l) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  have hup : Tendsto (fun k : ℕ ↦ c * r ^ k + dist (u k) l) atTop (𝓝 (c * 0 + 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul c).add hu
  rw [mul_zero, add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ ↦ dist_nonneg) fun k ↦ (dist_triangle (v k) (u k) l).trans (add_le_add_left (huv k) _)

section SymMidAux
variable {X : Type*} [MetricSpace X]

private def symMidStep (σ : ConicalBicombing X) (p : X × X) : X × X :=
  (σ p.1 p.2 (1 / 2), σ p.2 p.1 (1 / 2))

private lemma dist_symMidStep_swap (σ : ConicalBicombing X) (x y : X) :
    dist (σ x y (1 / 2)) (σ y x (1 / 2)) ≤ (1 / 2) * dist x y := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set m := σ x y (1 / 2); set m' := σ y x (1 / 2); set q := σ x m' (1 / 2)
  have hm'y : dist m' y = (1 / 2) * dist x y := by
    rw [dist_comm m' y, σ.dist_source_apply y x ht, dist_comm y x]
  have hqm' : dist q m' = (1 / 2) * ((1 / 2) * dist x y) := by
    rw [σ.dist_apply_target x m' ht, dist_comm x m', σ.dist_apply_target y x ht, dist_comm y x]
    ring
  have hqm := σ.dist_conical (x := x) (y := m') (x' := x) (y' := y) ht
  rw [dist_self x, mul_zero, zero_add] at hqm
  have htri := dist_triangle m q m'; rw [dist_comm m q] at htri; linarith

private lemma symMidStep_iter_swap (σ : ConicalBicombing X) (k : ℕ) (x y : X) :
    (symMidStep σ)^[k] (y, x) = Prod.swap ((symMidStep σ)^[k] (x, y)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

private lemma dist_symMidStep_iter (σ : ConicalBicombing X) (k : ℕ) (x y : X) :
    dist ((symMidStep σ)^[k] (x, y)).1 ((symMidStep σ)^[k] (x, y)).2 ≤
      (1 / 2 : ℝ) ^ k * dist x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (dist_symMidStep_swap σ _ _).trans (by nlinarith)

private lemma dist_symMidStep_iter_succ_fst (σ : ConicalBicombing X) (k : ℕ) (x y : X) :
    dist ((symMidStep σ)^[k] (x, y)).1 ((symMidStep σ)^[k + 1] (x, y)).1 ≤
      (1 / 2) * dist x y * (1 / 2 : ℝ) ^ k := by
  rw [Function.iterate_succ_apply']
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsrc := σ.dist_source_apply ((symMidStep σ)^[k] (x, y)).1
    ((symMidStep σ)^[k] (x, y)).2 ht
  simp only [symMidStep]; rw [hsrc]; nlinarith [dist_symMidStep_iter σ k x y]

end SymMidAux

section MidpointAndTupleMean
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- The symmetric conical midpoint `symMid σ x y`. -/
def symMid (σ : ConicalBicombing X) (x y : X) : X :=
  have : Nonempty X := ⟨x⟩
  limUnder atTop (fun k ↦ ((symMidStep σ)^[k] (x, y)).1)

private lemma tendsto_symMid_fst (σ : ConicalBicombing X) (x y : X) :
    Tendsto (fun k ↦ ((symMidStep σ)^[k] (x, y)).1) atTop (𝓝 (symMid σ x y)) := by
  have : Nonempty X := ⟨x⟩
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) ((1 / 2) * dist x y) (by norm_num)
      fun k ↦ dist_symMidStep_iter_succ_fst σ k x y))

private lemma tendsto_symMid_snd (σ : ConicalBicombing X) (x y : X) :
    Tendsto (fun k ↦ ((symMidStep σ)^[k] (x, y)).2) atTop (𝓝 (symMid σ x y)) :=
  tendsto_of_dist_le_geo (dist x y) (1 / 2) (by norm_num) (by norm_num)
    (tendsto_symMid_fst σ x y) fun k ↦ by
      rw [dist_comm, mul_comm]; exact dist_symMidStep_iter σ k x y

/-- The symmetrized midpoint `symMid σ` is commutative: `symMid σ x y = symMid σ y x`. -/
theorem symMid_comm (σ : ConicalBicombing X) (x y : X) : symMid σ x y = symMid σ y x := by
  refine tendsto_nhds_unique (tendsto_symMid_fst σ x y) ?_
  rw [show (fun k ↦ ((symMidStep σ)^[k] (x, y)).1) = fun k ↦ ((symMidStep σ)^[k] (y, x)).2
    from funext fun k ↦ congrArg Prod.fst (symMidStep_iter_swap σ k y x)]
  exact tendsto_symMid_snd σ y x

@[simp, grind =] theorem symMid_self (σ : ConicalBicombing X) (x : X) : symMid σ x x = x := by
  have hconst : ∀ k : ℕ, ((symMidStep σ)^[k] (x, x)).1 = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h2 : ((symMidStep σ)^[k] (x, x)).2 = x := by
        simpa [ih] using (congrArg Prod.fst (symMidStep_iter_swap σ k x x)).symm
      rw [Function.iterate_succ_apply', symMidStep, ih, h2]
      exact σ.apply_self x ⟨by norm_num, by norm_num⟩
  have ht := tendsto_symMid_fst σ x x; simp_rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The symmetrized midpoint `symMid σ` is `1/2`-contractive in each variable. -/
theorem dist_symMid_le (σ : ConicalBicombing X) (x y x' y' : X) :
    dist (symMid σ x y) (symMid σ x' y') ≤ (1 / 2) * (dist x x' + dist y y') := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbound : ∀ k : ℕ,
      dist ((symMidStep σ)^[k + 1] (x, y)).1 ((symMidStep σ)^[k + 1] (x', y')).1 ≤
        (1 / 2) * (dist x x' + dist y y') ∧
      dist ((symMidStep σ)^[k + 1] (x, y)).2 ((symMidStep σ)^[k + 1] (x', y')).2 ≤
        (1 / 2) * (dist x x' + dist y y') := fun k ↦ by
    induction k with
    | zero =>
      change dist (σ x y (1 / 2)) (σ x' y' (1 / 2)) ≤ _ ∧
        dist (σ y x (1 / 2)) (σ y' x' (1 / 2)) ≤ _
      exact ⟨by linarith [σ.dist_conical (x := x) (y := y) (x' := x') (y' := y') ht],
        by linarith [σ.dist_conical (x := y) (y := x) (x' := y') (y' := x') ht]⟩
    | succ k ih =>
      set p := (symMidStep σ)^[k + 1] (x, y); set q := (symMidStep σ)^[k + 1] (x', y')
      rw [Function.iterate_succ_apply' (symMidStep σ) (k + 1) (x, y),
        Function.iterate_succ_apply' (symMidStep σ) (k + 1) (x', y')]
      dsimp only [symMidStep]
      exact ⟨by linarith [σ.dist_conical (x := p.1) (y := p.2) (x' := q.1) (y' := q.2) ht, ih.1,
          ih.2],
        by linarith [σ.dist_conical (x := p.2) (y := p.1) (x' := q.2) (y' := q.1) ht, ih.1, ih.2]⟩
  exact le_of_tendsto (((tendsto_add_atTop_iff_nat 1).2 (tendsto_symMid_fst σ x y)).dist
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_symMid_fst σ x' y')))
    (Eventually.of_forall fun k ↦ (hbound k).1)

/-- Closed `σ`-convex sets are closed under `symMid σ`. -/
theorem symMid_mem_of_isClosed_of_isConvex (σ : ConicalBicombing X) {S : Set X}
    (hS_closed : IsClosed S) (hS_conv : σ.IsConvex S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    symMid σ x y ∈ S := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ k : ℕ, ((symMidStep σ)^[k] (x, y)).1 ∈ S ∧ ((symMidStep σ)^[k] (x, y)).2 ∈ S :=
    fun k ↦ by
      induction k with
      | zero => exact ⟨hx, hy⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨hS_conv ih.1 ih.2 ht, hS_conv ih.2 ih.1 ht⟩
  exact hS_closed.mem_of_tendsto (tendsto_symMid_fst σ x y)
    (Eventually.of_forall fun k ↦ (hmem k).1)

private def succAbovePermConjFun {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1))
    (a : Fin k) : Fin k :=
  (Fin.exists_succAbove_eq (π.injective.ne (Fin.succAbove_ne i a))).choose

private lemma succAbove_succAbovePermConjFun {k : ℕ} (π : Equiv.Perm (Fin (k + 1)))
    (i : Fin (k + 1)) (a : Fin k) :
    (π i).succAbove (succAbovePermConjFun π i a) = π (i.succAbove a) :=
  (Fin.exists_succAbove_eq (π.injective.ne (Fin.succAbove_ne i a))).choose_spec

private def succAbovePermConj {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    Equiv.Perm (Fin k) where
  toFun := succAbovePermConjFun π i
  invFun b := succAbovePermConjFun π.symm (π i) b
  left_inv a := by
    apply Fin.succAbove_right_injective (p := i)
    have h1 := succAbove_succAbovePermConjFun π.symm (π i) (succAbovePermConjFun π i a)
    have h2 := succAbove_succAbovePermConjFun π i a
    rw [π.symm_apply_apply] at h1; rw [h1, h2, π.symm_apply_apply]
  right_inv b := by
    apply Fin.succAbove_right_injective (p := π i)
    have h1 := succAbove_succAbovePermConjFun π i (succAbovePermConjFun π.symm (π i) b)
    have h2 := succAbove_succAbovePermConjFun π.symm (π i) b
    rw [π.symm_apply_apply] at h2; rw [h1, h2, π.apply_symm_apply]

end MidpointAndTupleMean

section TupleMeanMetric
variable {X : Type*} [PseudoMetricSpace X]

private def tupleDiam {m : ℕ} (x : Fin (m + 1) → X) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
    (fun p : Fin (m + 1) × Fin (m + 1) ↦ dist (x p.1) (x p.2))

private lemma dist_le_tupleDiam {m : ℕ} (x : Fin (m + 1) → X) (i j : Fin (m + 1)) :
    dist (x i) (x j) ≤ tupleDiam x :=
  Finset.le_sup' (f := fun p : Fin (m + 1) × Fin (m + 1) ↦ dist (x p.1) (x p.2))
    (Finset.mem_univ (i, j))

private def tupleMeanStep {n : ℕ} (f : (Fin (n + 2) → X) → X) (x : Fin (n + 3) → X) :
    Fin (n + 3) → X := fun i ↦ f (x ∘ Fin.succAbove i)

end TupleMeanMetric

section TupleMeanComplete
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

private def tupleMeanAux (σ : ConicalBicombing X) : (n : ℕ) → (Fin (n + 1) → X) → X
  | 0, x => x 0
  | 1, x => symMid σ (x 0) (x 1)
  | n + 2, x =>
    have : Nonempty X := ⟨x 0⟩
    limUnder atTop (fun r ↦ ((tupleMeanStep (tupleMeanAux σ (n + 1)))^[r] x) 0)

private lemma tupleMeanAux_spec (σ : ConicalBicombing X) (n : ℕ) :
    (∀ z : X, tupleMeanAux σ n (fun _ ↦ z) = z) ∧
    (∀ (x : Fin (n + 1) → X) (π : Equiv.Perm (Fin (n + 1))),
      tupleMeanAux σ n (x ∘ π) = tupleMeanAux σ n x) ∧
    (∀ x y : Fin (n + 1) → X,
      dist (tupleMeanAux σ n x) (tupleMeanAux σ n y) ≤
        (1 / (n + 1 : ℝ)) * ∑ i : Fin (n + 1), dist (x i) (y i)) ∧
    (∀ {S : Set X}, IsClosed S → σ.IsConvex S → ∀ {x : Fin (n + 1) → X},
      (∀ i, x i ∈ S) → tupleMeanAux σ n x ∈ S) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun x π ↦ ?_, fun x y ↦ ?_, @fun S _ _ x hx ↦ hx 0⟩
    · rw [tupleMeanAux, tupleMeanAux, Function.comp_apply,
        show π 0 = (0 : Fin (0 + 1)) from Fin.ext (by omega)]
    · simp [tupleMeanAux]
  | succ k ih =>
    rcases k with _ | n
    · refine ⟨fun z ↦ σ.symMid_self z, fun x π ↦ ?_, fun x y ↦ ?_,
        @fun S hSc hSv x hx ↦ σ.symMid_mem_of_isClosed_of_isConvex hSc hSv (hx 0) (hx 1)⟩
      · fin_cases π
        · rfl
        · exact σ.symMid_comm (x 1) (x 0)
      · rw [Fin.sum_univ_two]
        have h := σ.dist_symMid_le (x 0) (x 1) (y 0) (y 1)
        change dist (symMid σ (x 0) (x 1)) (symMid σ (y 0) (y 1)) ≤
          (1 / ((1 : ℕ) + 1 : ℝ)) * (dist (x 0) (y 0) + dist (x 1) (y 1))
        exact h.trans_eq (by norm_num)
    · obtain ⟨ih_const, ih_perm, ih_dist, ih_mem⟩ := ih
      let m : ℕ := n + 2; let F := tupleMeanStep (tupleMeanAux σ (n + 1))
      have hm_eq : (m : ℝ) = (n + 1 : ℕ) + 1 := by push_cast [m]; ring
      have hm_pos : (0 : ℝ) < m := by positivity
      have hF_perm : ∀ (x : Fin (m + 1) → X) (π : Equiv.Perm (Fin (m + 1))),
          F (x ∘ π) = (F x) ∘ π := fun x π ↦ by
        ext i; exact congrArg (tupleMeanAux σ (n + 1))
          (funext fun a ↦ by simp [succAbovePermConj, succAbove_succAbovePermConjFun] :
            (x ∘ π) ∘ Fin.succAbove i = (x ∘ Fin.succAbove (π i)) ∘ succAbovePermConj π i)
          |>.trans (ih_perm _ _)
      have hF_iter_perm : ∀ (r : ℕ) (x : Fin (m + 1) → X) (π : Equiv.Perm (Fin (m + 1))),
          F^[r] (x ∘ π) = (F^[r] x) ∘ π := fun r x π ↦ by
        induction r generalizing x with
        | zero => rfl
        | succ r ihr =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr, hF_perm]
      have hF_pair : ∀ (x : Fin (m + 1) → X) (i j : Fin (m + 1)),
          dist (F x i) (F x j) ≤ (1 / (m : ℝ)) * dist (x i) (x j) := fun x i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · set π := Equiv.swap i j; set ρ := succAbovePermConj π j
          change dist (tupleMeanAux σ (n + 1) (x ∘ Fin.succAbove i))
            (tupleMeanAux σ (n + 1) (x ∘ Fin.succAbove j)) ≤ (1 / (m : ℝ)) * dist (x i) (x j)
          rw [← ih_perm (x ∘ Fin.succAbove i) ρ, hm_eq]
          refine (ih_dist ((x ∘ Fin.succAbove i) ∘ ρ) (x ∘ Fin.succAbove j)).trans_eq ?_
          congr 1; obtain ⟨a₀, ha₀⟩ := Fin.exists_succAbove_eq (hij : i ≠ j)
          rw [Finset.sum_eq_single a₀]
          · have h0 := succAbove_succAbovePermConjFun π j a₀
            rw [Equiv.swap_apply_right, ha₀, Equiv.swap_apply_left] at h0
            change dist (x (i.succAbove (succAbovePermConjFun π j a₀))) (x (j.succAbove a₀)) = _
            rw [h0, ha₀, dist_comm]
          · intro a _ ha
            have hai : j.succAbove a ≠ i :=
              fun h ↦ ha (Fin.succAbove_right_injective (h.trans ha₀.symm))
            have h1 := succAbove_succAbovePermConjFun π j a
            rw [Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hai (Fin.succAbove_ne j a)] at h1
            change dist (x (i.succAbove (succAbovePermConjFun π j a))) (x (j.succAbove a)) = 0
            rw [h1, dist_self]
          · intro ha0; exact absurd (Finset.mem_univ a₀) ha0
      have hdiam_iter : ∀ (r : ℕ) (x : Fin (m + 1) → X),
          tupleDiam (F^[r] x) ≤ tupleDiam x * (1 / (m : ℝ)) ^ r := fun r x ↦ by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
          refine Finset.sup'_le _ _ fun p _ ↦ (hF_pair _ p.1 p.2).trans ?_
          have hdp := (dist_le_tupleDiam _ p.1 p.2).trans ihr
          calc (1 / (m : ℝ)) * dist ((F^[r] x) p.1) ((F^[r] x) p.2)
              ≤ (1 / (m : ℝ)) * (tupleDiam x * (1 / (m : ℝ)) ^ r) :=
                  mul_le_mul_of_nonneg_left hdp (by positivity)
            _ = tupleDiam x * (1 / (m : ℝ)) ^ r * (1 / (m : ℝ)) := by ring
      have hstep_zero : ∀ y : Fin (m + 1) → X, dist (F y 0) (y 0) ≤ tupleDiam y := fun y ↦ by
        change dist (tupleMeanAux σ (n + 1) (y ∘ Fin.succAbove 0)) (y 0) ≤ tupleDiam y
        rw [← ih_const (y 0)]; refine (ih_dist (y ∘ Fin.succAbove 0) (fun _ ↦ y 0)).trans ?_
        have hsum : (∑ a : Fin m, dist (y (Fin.succAbove 0 a)) (y 0)) ≤ (m : ℝ) * tupleDiam y :=
          calc (∑ a : Fin m, dist (y (Fin.succAbove 0 a)) (y 0))
              ≤ ∑ _ : Fin m, tupleDiam y :=
                  Finset.sum_le_sum fun a _ ↦ dist_le_tupleDiam y (Fin.succAbove 0 a) 0
            _ = (m : ℝ) * tupleDiam y := by simp [Finset.sum_const, nsmul_eq_mul]
        rw [← hm_eq]
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
          (by field_simp [hm_pos.ne'])
      have hcauchy : ∀ x : Fin (m + 1) → X, CauchySeq (fun r ↦ (F^[r] x) 0) := fun x ↦ by
        have hd0 : 0 ≤ tupleDiam x := by simpa using dist_le_tupleDiam x 0 0
        refine cauchySeq_of_le_geometric (1 / 2) (tupleDiam x) (by norm_num) fun r ↦ ?_
        rw [Function.iterate_succ_apply', dist_comm]
        refine (hstep_zero _).trans ((hdiam_iter r x).trans ?_)
        have h12le : (1 / (m : ℝ)) ≤ 1 / 2 := by
          rw [one_div, one_div, inv_le_inv₀ hm_pos (by norm_num)]
          exact_mod_cast (by omega : 2 ≤ m)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h12le r) hd0
      have htend_coord : ∀ (x : Fin (m + 1) → X) (i : Fin (m + 1)),
          Tendsto (fun r ↦ (F^[r] x) i) atTop (𝓝 (tupleMeanAux σ (n + 2) x)) := fun x i ↦ by
        have h0 : Tendsto (fun r ↦ (F^[r] x) 0) atTop (𝓝 (tupleMeanAux σ (n + 2) x)) := by
          have : Nonempty X := ⟨x 0⟩
          exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x))
        exact tendsto_of_dist_le_geo (tupleDiam x) (1 / (m : ℝ)) (by positivity)
          ((div_lt_one hm_pos).2 (Nat.one_lt_cast.2 (by omega : 1 < m))) h0
          fun r ↦ (dist_le_tupleDiam (F^[r] x) i 0).trans (hdiam_iter r x)
      refine ⟨fun z ↦ ?_, fun x π ↦ ?_, fun x y ↦ ?_, @fun S hSc hSv x hx ↦ ?_⟩
      · have h0 : ∀ r : ℕ, (F^[r] (fun _ ↦ z)) 0 = z := fun r ↦ by
          have hc : (F^[r] (fun _ ↦ z)) = fun _ ↦ z := by
            induction r with
            | zero => rfl
            | succ r ihr => rw [Function.iterate_succ_apply', ihr]; ext i; exact ih_const z
          exact congrFun hc 0
        exact tendsto_nhds_unique ((htend_coord (fun _ ↦ z) 0).congr fun r ↦ by rw [h0])
          tendsto_const_nhds
      · refine tendsto_nhds_unique (htend_coord (x ∘ π) 0) ?_
        simpa only [hF_iter_perm, Function.comp_apply] using htend_coord x (π 0)
      · have hsum_step : ∀ u v : Fin (m + 1) → X,
            (∑ i : Fin (m + 1), dist (F u i) (F v i)) ≤ ∑ i : Fin (m + 1), dist (u i) (v i) := by
          intro u v; set S := ∑ j : Fin (m + 1), dist (u j) (v j)
          have hpt (i : Fin (m + 1)) :
              dist (F u i) (F v i) ≤ (1 / (m : ℝ)) * (S - dist (u i) (v i)) := by
            change dist (tupleMeanAux σ (n + 1) (u ∘ Fin.succAbove i))
              (tupleMeanAux σ (n + 1) (v ∘ Fin.succAbove i)) ≤ _
            rw [hm_eq]; refine (ih_dist (u ∘ Fin.succAbove i) (v ∘ Fin.succAbove i)).trans_eq ?_
            congr 1; have hs := Fin.sum_univ_succAbove (fun j ↦ dist (u j) (v j)) i
            dsimp only [Function.comp_apply]; linarith
          have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul] at hsum
          refine hsum.trans_eq ?_; have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          calc (1 / (m : ℝ)) * ((↑(m + 1) : ℝ) * S - S)
              = (1 / (m : ℝ)) * ((m : ℝ) * S) := by push_cast; ring
            _ = S := by field_simp
        have hsum_iter : ∀ r : ℕ,
            (∑ i : Fin (m + 1), dist ((F^[r] x) i) ((F^[r] y) i)) ≤
              ∑ i : Fin (m + 1), dist (x i) (y i) := fun r ↦ by
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact (hsum_step _ _).trans ihr
        have hlim_sum : Tendsto (fun r ↦ ∑ i : Fin (m + 1), dist ((F^[r] x) i) ((F^[r] y) i))
            atTop (𝓝 (((m : ℝ) + 1) *
              dist (tupleMeanAux σ (n + 2) x) (tupleMeanAux σ (n + 2) y))) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using
            tendsto_sum_univ fun i ↦ (htend_coord x i).dist (htend_coord y i)
        have hle := le_of_tendsto hlim_sum (Eventually.of_forall hsum_iter)
        have hm1 : (m : ℝ) + 1 = ((n + 1 + 1 + 1 : ℕ) : ℝ) := by push_cast [m]; ring
        have hm0 : ((n + 1 + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hm1] at hle
        calc dist (tupleMeanAux σ (n + 2) x) (tupleMeanAux σ (n + 2) y)
            = (1 / ((n + 1 + 1 + 1 : ℕ) : ℝ)) * (((n + 1 + 1 + 1 : ℕ) : ℝ) *
                dist (tupleMeanAux σ (n + 2) x) (tupleMeanAux σ (n + 2) y)) := by
                rw [← mul_assoc, one_div_mul_cancel hm0, one_mul]
          _ ≤ (1 / ((n + 1 + 1 + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), dist (x i) (y i) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (1 / (((n + 1 + 1 : ℕ) : ℝ) + 1)) * ∑ i : Fin (m + 1), dist (x i) (y i) := by
                congr 1; push_cast; ring
      · have hmem_iter : ∀ r : ℕ, ∀ i : Fin (m + 1), (F^[r] x) i ∈ S := fun r ↦ by
          induction r with
          | zero => exact hx
          | succ r ihr =>
            intro i; rw [Function.iterate_succ_apply']
            exact ih_mem hSc hSv fun a ↦ ihr (Fin.succAbove i a)
        exact hSc.mem_of_tendsto (htend_coord x 0) (Eventually.of_forall fun r ↦ hmem_iter r 0)

/-- The symmetric $1$-Lipschitz $n$-tuple mean on a complete metric space with a conical
bicombing. -/
def tupleMean (σ : ConicalBicombing X) (n : ℕ) (hn : 1 ≤ n) (x : Fin n → X) : X :=
  match n, hn with
  | k + 1, _ => tupleMeanAux σ k x

@[simp] theorem tupleMean_const (σ : ConicalBicombing X) {n : ℕ} (hn : 1 ≤ n) (z : X) :
    σ.tupleMean n hn (fun _ ↦ z) = z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (tupleMeanAux_spec σ k).1 z

/-- The symmetric `n`-tuple mean `tupleMean` is invariant under coordinate permutations. -/
theorem tupleMean_perm (σ : ConicalBicombing X) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) (π : Equiv.Perm (Fin n)) :
    σ.tupleMean n hn (x ∘ π) = σ.tupleMean n hn x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (tupleMeanAux_spec σ k).2.1 x π

/-- The symmetric `n`-tuple mean `tupleMean` is `(1 / n)`-Lipschitz in the `ℓ^1` tuple distance. -/
theorem dist_tupleMean_le (σ : ConicalBicombing X) {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → X) :
    dist (σ.tupleMean n hn x) (σ.tupleMean n hn y) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, dist (x i) (y i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := (tupleMeanAux_spec σ k).2.2.1 x y; push_cast; exact h

/-- The symmetric `n`-tuple mean of points in `A` lies in `closedConvexHull A`. -/
theorem tupleMean_mem_closedConvexHull (σ : ConicalBicombing X) {n : ℕ} (hn : 1 ≤ n)
    {A : Set X} {x : Fin n → X} (hx : ∀ i, x i ∈ A) :
    σ.tupleMean n hn x ∈ σ.closedConvexHull A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (tupleMeanAux_spec σ k).2.2.2 (σ.isClosed_closedConvexHull A)
    (σ.isConvex_closedConvexHull A) fun i ↦ σ.subset_closedConvexHull A (hx i)

end TupleMeanComplete
end ConicalBicombing
end Metric
