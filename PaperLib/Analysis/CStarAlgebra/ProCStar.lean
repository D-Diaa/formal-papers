/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Pro-C⋆-Algebras (Locally C⋆-Algebras)

Complete Hausdorff complex topological ⋆-algebras whose topology is determined by their family of
continuous C⋆-seminorms, together with the canonical spectral partial order induced by their
C⋆-completions, automatic C⋆-algebra and product instances, Inoue's order and inversion
inequalities, and the seminorm criterion `p (a * c) ≤ p (b * c) → a ^ 2 ≤ b ^ 2`.

## Main declarations

* `CStarAlgebra.NonUnitalProCStarAlgebra`, `CStarAlgebra.ProCStarAlgebra`: non-unital and unital
  pro-C⋆-algebras, with canonical instances `CStarAlgebra.instProCStarAlgebraOfCStarAlgebra` and
  `CStarAlgebra.instProCStarAlgebraPi`.
* `CStarAlgebra.ProCStarAlgebra.mem_uniformity_iff`,
  `CStarAlgebra.ProCStarAlgebra.eq_of_forall_continuous_apply_sub_eq_zero`,
  `CStarAlgebra.ProCStarAlgebra.tendsto_iff_forall_continuous_apply`,
  `CStarAlgebra.ProCStarAlgebra.cauchy_map_iff_forall_continuous_apply`: uniformity, separation,
  convergence, and Cauchy characterizations via continuous C⋆-seminorms.
* `CStarAlgebra.ProCStarAlgebra.IsNonneg`, `CStarAlgebra.ProCStarAlgebra.le`,
  `CStarAlgebra.ProCStarAlgebra.cstar_le_iff`: positivity and spectral partial order induced by all
  continuous C⋆-seminorm completions, agreeing with `≤` on C⋆-algebras.
* `CStarAlgebra.ProCStarAlgebra.apply_le_of_le`,
  `CStarAlgebra.ProCStarAlgebra.star_mul_le_star_mul`,
  `CStarAlgebra.ProCStarAlgebra.mul_star_le_mul_star`: seminorm monotonicity and ⋆-congruence
  invariance of the order.
* `CStarAlgebra.ProCStarAlgebra.isUnit_of_one_le`,
  `CStarAlgebra.ProCStarAlgebra.inv_le_one_of_one_le`,
  `CStarAlgebra.ProCStarAlgebra.inv_anti_of_nonneg`,
  `CStarAlgebra.ProCStarAlgebra.le_of_sq_le_sq`: Inoue's inversion and square-root order
  inequalities on unital pro-C⋆-algebras.
* `CStarAlgebra.ProCStarAlgebra.sq_le_sq_of_apply_mul_le`: seminorm-domination criterion for
  `a ^ 2 ≤ b ^ 2`.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder NNReal

namespace CStarAlgebra

/-- A non-unital *pro-C⋆-algebra* (or *locally C⋆-algebra*) is a complete Hausdorff complex
topological ⋆-algebra whose uniformity is determined by its continuous C⋆-seminorms. -/
class NonUnitalProCStarAlgebra (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] [UniformSpace A] : Prop where
  /-- Addition is uniformly continuous. -/
  isUniformAddGroup' : IsUniformAddGroup A
  /-- `A` is complete with respect to its uniformity. -/
  completeSpace' : CompleteSpace A
  /-- `A` is Hausdorff. -/
  t2Space' : T2Space A
  /-- Multiplication and addition are jointly continuous. -/
  isTopologicalRing' : IsTopologicalRing A
  /-- Involution is continuous. -/
  continuousStar' : ContinuousStar A
  /-- Complex scalar multiplication is jointly continuous. -/
  continuousSMul' : ContinuousSMul ℂ A
  /-- The uniformity is induced by all continuous C⋆-seminorms `(a, b) ↦ p (a - b)`. -/
  uniformity_eq' :
    uniformity A =
      ⨅ p : {p : CStarSeminorm A // Continuous p},
        Filter.comap (fun q : A × A ↦ p.1 (q.1 - q.2)) (nhds 0)

/-- A unital *pro-C⋆-algebra* is a complete Hausdorff unital complex topological ⋆-algebra whose
uniformity is determined by its continuous C⋆-seminorms. -/
class ProCStarAlgebra (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [UniformSpace A] : Prop extends NonUnitalProCStarAlgebra A

attribute [instance] NonUnitalProCStarAlgebra.isUniformAddGroup'
  NonUnitalProCStarAlgebra.completeSpace' NonUnitalProCStarAlgebra.t2Space'
  NonUnitalProCStarAlgebra.isTopologicalRing' NonUnitalProCStarAlgebra.continuousStar'
  NonUnitalProCStarAlgebra.continuousSMul'

section CStarAndPiInstances

/-- Every non-unital C⋆-algebra is a non-unital pro-C⋆-algebra. -/
instance instNonUnitalProCStarAlgebraOfNonUnitalCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalProCStarAlgebra A where
  isUniformAddGroup' := inferInstance
  completeSpace' := inferInstance
  t2Space' := inferInstance
  isTopologicalRing' := inferInstance
  continuousStar' := inferInstance
  continuousSMul' := inferInstance
  uniformity_eq' := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun p U hU ↦ ?_
      rw [Filter.mem_comap] at hU
      rcases hU with ⟨V, hV, hsub⟩
      rw [Metric.mem_nhds_iff] at hV
      rcases hV with ⟨ε, hε, hball⟩
      rw [Metric.mem_uniformity_dist]
      refine ⟨ε, hε, fun {a b} hab ↦ hsub (hball ?_)⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (p.1.apply_nonneg _)]
      rw [dist_eq_norm] at hab
      exact (p.1.apply_le_norm (a - b)).trans_lt hab
    · have hc : Continuous (CStarSeminorm.cstarNorm A) := by
        simpa [CStarSeminorm.cstarNorm_def] using continuous_norm
      refine iInf_le_of_le ⟨CStarSeminorm.cstarNorm A, hc⟩ fun U hU ↦ ?_
      rw [Metric.mem_uniformity_dist] at hU
      rcases hU with ⟨ε, hε, hsub⟩
      rw [Filter.mem_comap]
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun y hy ↦ ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg ((CStarSeminorm.cstarNorm A).apply_nonneg _),
        CStarSeminorm.cstarNorm_apply, ← dist_eq_norm] at hy
      exact hsub hy

/-- Every unital C⋆-algebra is a unital pro-C⋆-algebra. -/
instance instProCStarAlgebraOfCStarAlgebra (A : Type*) [CStarAlgebra A] :
    ProCStarAlgebra A where

/-- Coordinate evaluation `a ↦ ‖a i‖` as a continuous C⋆-seminorm on a product of C⋆-algebras. -/
noncomputable def piCoordCStarSeminorm {ι : Type*} (B : ι → Type*)
    [∀ i, NonUnitalCStarAlgebra (B i)] (i : ι) : CStarSeminorm (∀ j, B j) where
  toSeminorm := (normSeminorm ℂ (B i)).comp (LinearMap.proj i)
  mul_le' a b := norm_mul_le (a i) (b i)
  cstar_eq' a := CStarRing.norm_star_mul_self (x := a i)

@[simp] lemma piCoordCStarSeminorm_apply {ι : Type*} (B : ι → Type*)
    [∀ i, NonUnitalCStarAlgebra (B i)] (i : ι) (a : ∀ j, B j) :
    piCoordCStarSeminorm B i a = ‖a i‖ := rfl

/-- Every product of non-unital C⋆-algebras is a non-unital pro-C⋆-algebra. -/
instance instNonUnitalProCStarAlgebraPi {ι : Type*} (B : ι → Type*)
    [∀ i, NonUnitalCStarAlgebra (B i)] : NonUnitalProCStarAlgebra (∀ i, B i) where
  isUniformAddGroup' := inferInstance
  completeSpace' := inferInstance
  t2Space' := inferInstance
  isTopologicalRing' := inferInstance
  continuousStar' := inferInstance
  continuousSMul' := inferInstance
  uniformity_eq' := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun p U hU ↦ ?_
      rw [Filter.mem_comap] at hU
      rcases hU with ⟨V, hV, hsub⟩
      have h0 : p.1 (0 : ∀ i, B i) = 0 := p.1.map_zero
      have hW : {z : ∀ i, B i | p.1 z ∈ V} ∈ nhds (0 : ∀ i, B i) :=
        p.2.continuousAt.preimage_mem_nhds (by simpa [h0] using hV)
      have hW' : Neg.neg ⁻¹' {z : ∀ i, B i | p.1 z ∈ V} ∈ nhds (0 : ∀ i, B i) :=
        continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hW)
      rw [uniformity_eq_comap_nhds_zero]
      refine Filter.mem_of_superset (Filter.preimage_mem_comap hW') ?_
      rintro ⟨a, b⟩ hab
      have hab' : p.1 (-(b - a)) ∈ V := hab
      rw [neg_sub] at hab'
      exact hsub hab'
    · rw [Pi.uniformity]
      refine le_iInf fun i ↦ ?_
      have hc : Continuous (piCoordCStarSeminorm B i) :=
        continuous_norm.comp (continuous_apply i)
      refine iInf_le_of_le ⟨piCoordCStarSeminorm B i, hc⟩ fun U hU ↦ ?_
      rw [Filter.mem_comap] at hU ⊢
      rcases hU with ⟨W, hW, hsub⟩
      rw [Metric.mem_uniformity_dist] at hW
      rcases hW with ⟨ε, hε, hball⟩
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun y hy ↦ hsub (hball ?_)⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg ((piCoordCStarSeminorm B i).apply_nonneg _),
        piCoordCStarSeminorm_apply] at hy
      simpa [dist_eq_norm] using hy

/-- Every product of unital C⋆-algebras is a unital pro-C⋆-algebra. -/
instance instProCStarAlgebraPi {ι : Type*} (B : ι → Type*) [∀ i, CStarAlgebra (B i)] :
    ProCStarAlgebra (∀ i, B i) where

end CStarAndPiInstances

namespace ProCStarAlgebra

private abbrev ContSeminorm (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [TopologicalSpace A] := {p : CStarSeminorm A // Continuous p}

section TopologyAPI

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] [UniformSpace A]
  [NonUnitalProCStarAlgebra A]

private noncomputable instance instSemilatticeSupContSeminorm :
    SemilatticeSup (ContSeminorm A) where
  sup p q := ⟨p.1 ⊔ q.1, p.2.max q.2⟩
  le p q := p.1 ≤ q.1
  lt p q := p.1 < q.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2

private instance instNonemptyContSeminorm : Nonempty (ContSeminorm A) := ⟨⟨0, continuous_const⟩⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalProCStarAlgebra A] in
private theorem directed_comap_seminorm :
    Directed (· ≥ ·) fun p : ContSeminorm A ↦
      Filter.comap (fun q : A × A ↦ p.1 (q.1 - q.2)) (nhds 0) := by
  intro p q
  refine ⟨p ⊔ q, ?_, ?_⟩
  · intro U hU
    rw [Filter.mem_comap] at hU ⊢
    rcases hU with ⟨V, hV, hsub⟩
    rw [Metric.mem_nhds_iff] at hV
    rcases hV with ⟨ε, hε, hball⟩
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun y hy ↦ hsub (hball ?_)⟩
    change p.1 (y.1 - y.2) ∈ Metric.ball 0 ε
    change (p ⊔ q).1 (y.1 - y.2) ∈ Metric.ball 0 ε at hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (p.1.apply_nonneg _)]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg ((p ⊔ q).1.apply_nonneg _)] at hy
    exact (le_sup_left (a := p.1) (b := q.1) _).trans_lt hy
  · intro U hU
    rw [Filter.mem_comap] at hU ⊢
    rcases hU with ⟨V, hV, hsub⟩
    rw [Metric.mem_nhds_iff] at hV
    rcases hV with ⟨ε, hε, hball⟩
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun y hy ↦ hsub (hball ?_)⟩
    change q.1 (y.1 - y.2) ∈ Metric.ball 0 ε
    change (p ⊔ q).1 (y.1 - y.2) ∈ Metric.ball 0 ε at hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (q.1.apply_nonneg _)]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg ((p ⊔ q).1.apply_nonneg _)] at hy
    exact (le_sup_right (a := p.1) (b := q.1) _).trans_lt hy

/-- Characterization of entourages in a pro-C⋆-algebra via a single continuous C⋆-seminorm. -/
theorem mem_uniformity_iff {U : Set (A × A)} :
    U ∈ uniformity A ↔
      ∃ (p : CStarSeminorm A) (_ : Continuous p) (δ : ℝ),
        0 < δ ∧ ∀ a b : A, p (a - b) < δ → (a, b) ∈ U := by
  rw [NonUnitalProCStarAlgebra.uniformity_eq']
  erw [Filter.mem_iInf_of_directed directed_comap_seminorm U]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, hp⟩, hU⟩
    rw [Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hsub⟩
    rw [Metric.mem_nhds_iff] at hV
    rcases hV with ⟨δ, hδ, hball⟩
    refine ⟨p, hp, δ, hδ, fun a b hab ↦ hsub (hball ?_)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (p.apply_nonneg _)]
    exact hab
  · rintro ⟨p, hp, δ, hδ, hsub⟩
    refine ⟨⟨p, hp⟩, Filter.mem_comap.mpr ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, ?_⟩⟩
    rintro ⟨a, b⟩ hab
    change p (a - b) ∈ Metric.ball 0 δ at hab
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (p.apply_nonneg _)] at hab
    exact hsub a b hab

/-- Convergence in a pro-C⋆-algebra is equivalent to convergence in every continuous
C⋆-seminorm. -/
theorem tendsto_iff_forall_continuous_apply {ι : Type*} {f : ι → A} {F : Filter ι} {x : A} :
    Tendsto f F (nhds x) ↔
      ∀ p : CStarSeminorm A, Continuous p → Tendsto (fun i ↦ p (f i - x)) F (nhds 0) := by
  refine ⟨fun hf p hp ↦ ?_, fun h ↦ ?_⟩
  · have hc : Continuous fun y : A ↦ p (y - x) := hp.comp (continuous_id.sub continuous_const)
    have h0 : p (x - x) = 0 := by simp [p.map_zero]
    exact (h0 ▸ (hc.tendsto x)).comp hf
  · rw [Uniform.tendsto_nhds_right]
    intro U hU
    rcases mem_uniformity_iff.mp hU with ⟨p, hp, δ, hδ, hsub⟩
    have hev := (Metric.tendsto_nhds.mp (h p hp)) δ hδ
    refine hev.mono fun i hi ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.apply_nonneg _)] at hi
    have hsym : p (x - f i) = p (f i - x) := by
      rw [← p.map_neg_eq_map (f i - x), neg_sub]
    exact hsub x (f i) (hsym.trans_lt hi)

/-- Two elements of a pro-C⋆-algebra whose difference is annihilated by every continuous
C⋆-seminorm are equal. -/
theorem eq_of_forall_continuous_apply_sub_eq_zero {a b : A}
    (h : ∀ p : CStarSeminorm A, Continuous p → p (a - b) = 0) : a = b := by
  have hb : Tendsto (fun _ : ℕ ↦ a) Filter.atTop (nhds b) := by
    rw [tendsto_iff_forall_continuous_apply]
    intro p hp
    simp [h p hp]
  exact tendsto_nhds_unique tendsto_const_nhds hb

/-- A filter image `F.map f` in a pro-C⋆-algebra is Cauchy iff `(i, j) ↦ p (f i - f j)` tends
to `0` along `F ×ˢ F` for every continuous C⋆-seminorm `p`. -/
theorem cauchy_map_iff_forall_continuous_apply {ι : Type*} {f : ι → A} {F : Filter ι} :
    Cauchy (F.map f) ↔
      F.NeBot ∧ ∀ p : CStarSeminorm A, Continuous p →
        Tendsto (fun q : ι × ι ↦ p (f q.1 - f q.2)) (F ×ˢ F) (nhds 0) := by
  rw [cauchy_iff]
  refine ⟨fun ⟨hne, hc⟩ ↦ ⟨(Filter.map_neBot_iff f).mp hne, fun p hp ↦ ?_⟩, fun ⟨hne, hc⟩ ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    have hmem : {q : A × A | p (q.1 - q.2) < δ} ∈ uniformity A :=
      mem_uniformity_iff.mpr ⟨p, hp, δ, hδ, fun _ _ h ↦ h⟩
    rcases hc _ hmem with ⟨t, ht, hsub⟩
    rw [Filter.mem_map] at ht
    refine Filter.mem_of_superset (Filter.prod_mem_prod ht ht) ?_
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    have hq : p (f i - f j) < δ := hsub (Set.mk_mem_prod hi hj)
    change dist (p (f i - f j)) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.apply_nonneg _)]
    exact hq
  · refine ⟨hne.map f, fun U hU ↦ ?_⟩
    rcases mem_uniformity_iff.mp hU with ⟨p, hp, δ, hδ, hsub⟩
    have hev := (Metric.tendsto_nhds.mp (hc p hp)) δ hδ
    rcases Filter.mem_prod_iff.mp hev with ⟨S, hS, T, hT, hST⟩
    refine ⟨f '' (S ∩ T), Filter.image_mem_map (Filter.inter_mem hS hT), ?_⟩
    rintro ⟨_, _⟩ ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
    have hij := hST (Set.mk_mem_prod hi.1 hj.2)
    change dist (p (f i - f j)) 0 < δ at hij
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.apply_nonneg _)] at hij
    exact hsub (f i) (f j) hij

end TopologyAPI

section BasicOrder

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] [TopologicalSpace A]

/-- Spectral order on the C⋆-completion `p.Completion` of a C⋆-seminorm `p`. -/
noncomputable instance instPartialOrderCompletion (p : CStarSeminorm A) :
    PartialOrder p.Completion :=
  CStarAlgebra.spectralOrder p.Completion

/-- Star-ordered ring structure on `p.Completion`. -/
noncomputable instance instStarOrderedRingCompletion (p : CStarSeminorm A) :
    StarOrderedRing p.Completion :=
  CStarAlgebra.spectralOrderedRing p.Completion

/-- An element `a : A` of a pro-C⋆-algebra is *positive* (nonnegative) if its image
`p.toCompletion a` is positive in the C⋆-completion `p.Completion` for every continuous
C⋆-seminorm `p`. -/
def IsNonneg (a : A) : Prop :=
  ∀ p : CStarSeminorm A, Continuous p → (0 : p.Completion) ≤ p.toCompletion a

/-- The canonical spectral partial order `a ≤ b` on a pro-C⋆-algebra, defined by
`IsNonneg (b - a)`. -/
protected def le (a b : A) : Prop :=
  IsNonneg (b - a)

/-- Definitional unfolding of `ProCStarAlgebra.IsNonneg`. -/
theorem isNonneg_iff {a : A} :
    IsNonneg a ↔ ∀ p : CStarSeminorm A, Continuous p → (0 : p.Completion) ≤ p.toCompletion a :=
  Iff.rfl

/-- Definitional unfolding of `ProCStarAlgebra.le`. -/
theorem le_def {a b : A} : _root_.CStarAlgebra.ProCStarAlgebra.le a b ↔ IsNonneg (b - a) := Iff.rfl

/-- `a ≤ b` in a pro-C⋆-algebra holds iff `p.toCompletion a ≤ p.toCompletion b` for every continuous
C⋆-seminorm `p`. -/
theorem le_iff_forall_toCompletion {a b : A} :
    _root_.CStarAlgebra.ProCStarAlgebra.le a b ↔
      ∀ p : CStarSeminorm A, Continuous p → p.toCompletion a ≤ p.toCompletion b := by
  refine forall₂_congr fun p _ ↦ ?_
  rw [map_sub, sub_nonneg]

/-- Zero is positive in a pro-C⋆-algebra. -/
@[simp] theorem isNonneg_zero : IsNonneg (0 : A) := fun p _ ↦ by simp

/-- Positive elements form a convex cone closed under addition. -/
theorem isNonneg_add {a b : A} (ha : IsNonneg a) (hb : IsNonneg b) : IsNonneg (a + b) :=
  fun p hp ↦ by rw [map_add]; exact add_nonneg (ha p hp) (hb p hp)

/-- Positive elements are closed under nonnegative real scaling. -/
theorem isNonneg_smul_nnreal (r : ℝ≥0) {a : A} (ha : IsNonneg a) : IsNonneg (r • a) :=
  fun p hp ↦ by
    have hr : (r • a : A) = (r : ℂ) • a := rfl
    rw [hr, map_smul, Complex.coe_smul]
    exact smul_nonneg r.coe_nonneg (ha p hp)

/-- Positive elements are closed under nonnegative real scaling. -/
theorem isNonneg_smul_real {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : IsNonneg a) : IsNonneg (r • a) :=
  isNonneg_smul_nnreal ⟨r, hr⟩ ha

/-- Every element of the form `star a * a` is positive. -/
@[simp] theorem isNonneg_star_mul_self (a : A) : IsNonneg (star a * a) :=
  fun p _ ↦ by rw [map_mul, StarHomClass.map_star]; exact star_mul_self_nonneg _

/-- Every element of the form `a * star a` is positive. -/
@[simp] theorem isNonneg_mul_star_self (a : A) : IsNonneg (a * star a) :=
  fun p _ ↦ by rw [map_mul, StarHomClass.map_star]; exact mul_star_self_nonneg _

/-- Reflexivity of `ProCStarAlgebra.le`. -/
@[simp] protected theorem le_refl (a : A) : _root_.CStarAlgebra.ProCStarAlgebra.le a a := by
  rw [le_def, sub_self]; exact isNonneg_zero

/-- Transitivity of `ProCStarAlgebra.le`. -/
protected theorem le_trans {a b c : A}
    (hab : _root_.CStarAlgebra.ProCStarAlgebra.le a b)
    (hbc : _root_.CStarAlgebra.ProCStarAlgebra.le b c) :
    _root_.CStarAlgebra.ProCStarAlgebra.le a c := by
  rw [le_iff_forall_toCompletion] at hab hbc ⊢
  exact fun p hp ↦ (hab p hp).trans (hbc p hp)

/-- `0 ≤ₚ a` holds iff `IsNonneg a`. -/
@[simp] theorem zero_le_iff {a : A} :
    _root_.CStarAlgebra.ProCStarAlgebra.le 0 a ↔ IsNonneg a := by
  rw [le_def, sub_zero]

/-- Monotonicity of continuous C⋆-seminorms on positive elements (`0 ≤ₚ a ≤ₚ b → p a ≤ p b`). -/
theorem apply_le_of_le {a b : A} (ha : IsNonneg a)
    (hab : _root_.CStarAlgebra.ProCStarAlgebra.le a b)
    {p : CStarSeminorm A} (hp : Continuous p) : p a ≤ p b := by
  rw [← p.norm_toCompletion, ← p.norm_toCompletion]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (le_iff_forall_toCompletion.mp hab p hp) (ha p hp)

/-- Left-star congruence preserves order (`a ≤ₚ b → star c * a * c ≤ₚ star c * b * c`). -/
theorem star_mul_le_star_mul {a b : A}
    (hab : _root_.CStarAlgebra.ProCStarAlgebra.le a b) (c : A) :
    _root_.CStarAlgebra.ProCStarAlgebra.le (star c * a * c) (star c * b * c) := by
  rw [le_iff_forall_toCompletion] at hab ⊢
  intro p hp
  simp only [map_mul, StarHomClass.map_star]
  exact star_left_conjugate_le_conjugate (hab p hp) (p.toCompletion c)

/-- Right-star congruence preserves order (`a ≤ₚ b → c * a * star c ≤ₚ c * b * star c`). -/
theorem mul_star_le_mul_star {a b : A}
    (hab : _root_.CStarAlgebra.ProCStarAlgebra.le a b) (c : A) :
    _root_.CStarAlgebra.ProCStarAlgebra.le (c * a * star c) (c * b * star c) := by
  simpa only [star_star] using star_mul_le_star_mul hab (star c)

/-- Positive conjugation `star c * a * c` of a positive element `a` is positive. -/
theorem isNonneg_star_mul_mul {a : A} (ha : IsNonneg a) (c : A) : IsNonneg (star c * a * c) := by
  simpa using star_mul_le_star_mul (zero_le_iff.mpr ha) c

/-- Positive conjugation `c * a * star c` of a positive element `a` is positive. -/
theorem isNonneg_mul_mul_star {a : A} (ha : IsNonneg a) (c : A) : IsNonneg (c * a * star c) := by
  simpa using mul_star_le_mul_star (zero_le_iff.mpr ha) c

/-- On any non-unital C⋆-algebra, `ProCStarAlgebra.le` agrees with the spectral order `≤`. -/
@[simp] theorem cstar_le_iff {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {a b : B} :
    _root_.CStarAlgebra.ProCStarAlgebra.le a b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · have hc : Continuous (CStarSeminorm.cstarNorm B) := by
      simpa [CStarSeminorm.cstarNorm_def] using continuous_norm
    have h0 := hab (CStarSeminorm.cstarNorm B) hc
    let p := CStarSeminorm.cstarNorm B
    let g : p.Completion →⋆ₙₐ[ℂ] B := p.liftNonUnital (NonUnitalStarAlgHom.id ℂ B) fun _ ↦ le_rfl
    have hg : g (p.toCompletion (b - a)) = b - a :=
      p.liftNonUnital_toCompletion (NonUnitalStarAlgHom.id ℂ B) (fun _ ↦ le_rfl) (b - a)
    rw [← sub_nonneg, ← hg]
    exact map_nonneg g h0
  · intro p _
    exact map_nonneg p.toCompletion (sub_nonneg.mpr hab)

end BasicOrder

section CStarHelper

private theorem exists_state_apply_eq_norm {B : Type*} [NonUnitalCStarAlgebra B]
    {y : B⁺¹} (hy_nonneg : 0 ≤ y) (hy0 : y ≠ 0) :
    ∃ φ : StrongDual ℂ B⁺¹, StrongDual.toWeakDual φ ∈ TauCeti.stateSpace B⁺¹ ∧
      φ y = (‖y‖ : ℂ) := by
  have hy_mem_sp : ‖y‖ ∈ spectrum ℝ y := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum y (IsSelfAdjoint.of_nonneg hy_nonneg) with
      h | h
    · exact h
    · exfalso
      have h0 : 0 ≤ -‖y‖ := spectrum_nonneg_of_nonneg hy_nonneg h
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      linarith
  have hy_mem_spC : (‖y‖ : ℂ) ∈ spectrum ℂ y := spectrum.algebraMap_mem ℂ hy_mem_sp
  have hnorm_lin : ∀ c d₀ : ℂ, ‖c + d₀ * (‖y‖ : ℂ)‖ ≤ ‖c • (1 : B⁺¹) + d₀ • y‖ := by
    intro c d₀
    have hsp1 : d₀ * (‖y‖ : ℂ) ∈ spectrum ℂ (d₀ • y) := by
      rcases eq_or_ne d₀ 0 with rfl | hd0
      · simp
      · rw [spectrum.mem_iff] at hy_mem_spC ⊢
        intro hu
        apply hy_mem_spC
        have hrew : algebraMap ℂ B⁺¹ (d₀ * (‖y‖ : ℂ)) - d₀ • y =
            d₀ • (algebraMap ℂ B⁺¹ (‖y‖ : ℂ) - y) := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          module
        rw [hrew] at hu
        rw [Algebra.smul_def] at hu
        exact (hd0.isUnit.map (algebraMap ℂ B⁺¹)).mul_left_iff.mp hu
    have hsp2 : c + d₀ * (‖y‖ : ℂ) ∈ spectrum ℂ (c • (1 : B⁺¹) + d₀ • y) := by
      rw [spectrum.mem_iff] at hsp1 ⊢
      have hrew : algebraMap ℂ B⁺¹ (c + d₀ * (‖y‖ : ℂ)) - (c • (1 : B⁺¹) + d₀ • y) =
          algebraMap ℂ B⁺¹ (d₀ * (‖y‖ : ℂ)) - d₀ • y := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        module
      rw [hrew]
      exact hsp1
    exact spectrum.norm_le_norm_of_mem hsp2
  let S : Submodule ℂ B⁺¹ := Submodule.span ℂ {(1 : B⁺¹), y}
  let ψ : S →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦
        let hmem := Submodule.mem_span_pair.mp v.2
        Classical.choose hmem + Classical.choose (Classical.choose_spec hmem) * (‖y‖ : ℂ)
      map_add' := by
        intro u v
        have hu := Classical.choose_spec (Submodule.mem_span_pair.mp u.2)
        have hv := Classical.choose_spec (Submodule.mem_span_pair.mp v.2)
        have huv := Classical.choose_spec (Submodule.mem_span_pair.mp (u + v).2)
        set a₁ := Classical.choose (Submodule.mem_span_pair.mp u.2)
        set b₁ := Classical.choose hu
        set a₂ := Classical.choose (Submodule.mem_span_pair.mp v.2)
        set b₂ := Classical.choose hv
        set a₃ := Classical.choose (Submodule.mem_span_pair.mp (u + v).2)
        set b₃ := Classical.choose huv
        have heq : (a₃ - (a₁ + a₂)) • (1 : B⁺¹) + (b₃ - (b₁ + b₂)) • y = 0 := by
          have h1 : a₁ • (1 : B⁺¹) + b₁ • y = (u : B⁺¹) := Classical.choose_spec hu
          have h2 : a₂ • (1 : B⁺¹) + b₂ • y = (v : B⁺¹) := Classical.choose_spec hv
          have h3 : a₃ • (1 : B⁺¹) + b₃ • y = ((u + v : S) : B⁺¹) := Classical.choose_spec huv
          have hsum : ((u + v : S) : B⁺¹) = (u : B⁺¹) + (v : B⁺¹) := rfl
          rw [sub_smul, add_smul, sub_smul, add_smul]
          calc (a₃ • (1 : B⁺¹) - (a₁ • (1 : B⁺¹) + a₂ • (1 : B⁺¹))) +
                (b₃ • y - (b₁ • y + b₂ • y))
              = (a₃ • (1 : B⁺¹) + b₃ • y) - ((a₁ • (1 : B⁺¹) + b₁ • y) +
                  (a₂ • (1 : B⁺¹) + b₂ • y)) := by abel
            _ = ((u + v : S) : B⁺¹) - ((u : B⁺¹) + (v : B⁺¹)) := by rw [h3, h1, h2]
            _ = 0 := by rw [hsum, sub_self]
        have h0 := hnorm_lin (a₃ - (a₁ + a₂)) (b₃ - (b₁ + b₂))
        rw [heq, norm_zero, norm_le_zero_iff] at h0
        linear_combination h0
      map_smul' := by
        intro r u
        have hu := Classical.choose_spec (Submodule.mem_span_pair.mp u.2)
        have hru := Classical.choose_spec (Submodule.mem_span_pair.mp (r • u).2)
        set a₁ := Classical.choose (Submodule.mem_span_pair.mp u.2)
        set b₁ := Classical.choose hu
        set a₂ := Classical.choose (Submodule.mem_span_pair.mp (r • u).2)
        set b₂ := Classical.choose hru
        have heq : (a₂ - r * a₁) • (1 : B⁺¹) + (b₂ - r * b₁) • y = 0 := by
          have h1 : a₁ • (1 : B⁺¹) + b₁ • y = (u : B⁺¹) := Classical.choose_spec hu
          have h2 : a₂ • (1 : B⁺¹) + b₂ • y = ((r • u : S) : B⁺¹) := Classical.choose_spec hru
          have hsm : ((r • u : S) : B⁺¹) = r • (u : B⁺¹) := rfl
          rw [sub_smul, mul_smul, sub_smul, mul_smul]
          calc (a₂ • (1 : B⁺¹) - r • (a₁ • (1 : B⁺¹))) + (b₂ • y - r • (b₁ • y))
              = (a₂ • (1 : B⁺¹) + b₂ • y) - r • (a₁ • (1 : B⁺¹) + b₁ • y) := by
                  rw [smul_add]; abel
            _ = ((r • u : S) : B⁺¹) - r • (u : B⁺¹) := by rw [h2, h1]
            _ = 0 := by rw [hsm, sub_self]
        have h0 := hnorm_lin (a₂ - r * a₁) (b₂ - r * b₁)
        rw [heq, norm_zero, norm_le_zero_iff] at h0
        simp only [RingHom.id_apply]
        linear_combination h0 }
  have hψ_bound : ∀ v : S, ‖ψ v‖ ≤ 1 * ‖v‖ := fun v ↦ by
    rw [one_mul]
    have hv := Classical.choose_spec (Classical.choose_spec (Submodule.mem_span_pair.mp v.2))
    simpa [ψ, hv] using hnorm_lin (Classical.choose (Submodule.mem_span_pair.mp v.2))
      (Classical.choose (Classical.choose_spec (Submodule.mem_span_pair.mp v.2)))
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq S (ψ.mkContinuous 1 hψ_bound)
  have hφ1 : φ 1 = 1 := by
    have h1S : (1 : B⁺¹) ∈ S := Submodule.subset_span (by simp)
    let v1 : S := ⟨1, h1S⟩
    have hval : φ 1 = ψ v1 := hφ_ext v1
    have hu := Classical.choose_spec (Submodule.mem_span_pair.mp h1S)
    set a := Classical.choose (Submodule.mem_span_pair.mp h1S)
    set b := Classical.choose hu
    have heq : (a - 1) • (1 : B⁺¹) + (b - 0) • y = 0 := by
      have h1 : a • (1 : B⁺¹) + b • y = 1 := Classical.choose_spec hu
      calc (a - 1) • (1 : B⁺¹) + (b - 0) • y
          = (a • (1 : B⁺¹) + b • y) - 1 := by module
        _ = 0 := sub_eq_zero.mpr h1
    have h0 := hnorm_lin (a - 1) (b - 0)
    rw [heq, norm_zero, norm_le_zero_iff] at h0
    have hψ1 : ψ v1 = 1 := by
      change a + b * (‖y‖ : ℂ) = 1
      linear_combination h0
    exact hval.trans hψ1
  have hφy : φ y = (‖y‖ : ℂ) := by
    have hyS : y ∈ S := Submodule.subset_span (by simp)
    let vy : S := ⟨y, hyS⟩
    have hval : φ y = ψ vy := hφ_ext vy
    have hu := Classical.choose_spec (Submodule.mem_span_pair.mp hyS)
    set a := Classical.choose (Submodule.mem_span_pair.mp hyS)
    set b := Classical.choose hu
    have heq : (a - 0) • (1 : B⁺¹) + (b - 1) • y = 0 := by
      have h1 : a • (1 : B⁺¹) + b • y = y := Classical.choose_spec hu
      calc (a - 0) • (1 : B⁺¹) + (b - 1) • y
          = (a • (1 : B⁺¹) + b • y) - y := by module
        _ = 0 := sub_eq_zero.mpr h1
    have h0 := hnorm_lin (a - 0) (b - 1)
    rw [heq, norm_zero, norm_le_zero_iff] at h0
    have hψy : ψ vy = (‖y‖ : ℂ) := by
      change a + b * (‖y‖ : ℂ) = (‖y‖ : ℂ)
      linear_combination h0
    exact hval.trans hψy
  refine ⟨φ, TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨?_, hφ1⟩, hφy⟩
  have hn1 : ‖ψ.mkContinuous 1 hψ_bound‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine le_antisymm (hφ_norm.trans_le hn1) ?_
  simpa [hφ1] using φ.le_opNorm (1 : B⁺¹)

private theorem cstar_sq_le_sq_of_norm_mul_le {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {x y : B} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hB : ∀ z : B, 0 ≤ z → ‖x * z‖ ≤ ‖y * z‖) : x * x ≤ y * y := by
  set r : ℝ := max ‖x‖ ‖y‖ + 1
  have hr : 0 < r := by positivity
  set x' : B := r⁻¹ • x
  set y' : B := r⁻¹ • y
  have hx' : 0 ≤ x' := smul_nonneg (inv_nonneg.mpr hr.le) hx
  have hy' : 0 ≤ y' := smul_nonneg (inv_nonneg.mpr hr.le) hy
  have hy'_norm : ‖y'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, mul_one]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hB' : ∀ z : B, 0 ≤ z → ‖x' * z‖ ≤ ‖y' * z‖ := fun z hz ↦ by
    simpa [x', y', smul_mul_assoc, norm_smul] using
      mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg (r⁻¹))
  suffices hsq' : x' * x' ≤ y' * y' by
    have hmul := smul_le_smul_of_nonneg_left hsq' (sq_nonneg r)
    have hcancel : r ^ 2 * (r⁻¹ * r⁻¹) = 1 := by field_simp
    simpa [x', y', smul_mul_assoc, mul_smul_comm, smul_smul, hcancel] using hmul
  by_contra hnot
  set d : B := x' * x' - y' * y'
  have hd_sa : IsSelfAdjoint d := by
    rw [IsSelfAdjoint, star_sub, star_mul, star_mul, (IsSelfAdjoint.of_nonneg hx').star_eq,
      (IsSelfAdjoint.of_nonneg hy').star_eq]
  set d₁ : B⁺¹ := (d : B⁺¹)
  have hd₁_sa : IsSelfAdjoint d₁ := by
    rw [IsSelfAdjoint, ← Unitization.inr_star, hd_sa.star_eq]
  have hd₁_not_le : ¬ d₁ ≤ 0 := by
    intro hle
    have hnonneg : (0 : B⁺¹) ≤ ((-d : B) : B⁺¹) := by
      simpa [d₁, Unitization.inr_neg] using neg_nonneg.mpr hle
    exact hnot (sub_nonpos.mp (neg_nonneg.mp (Unitization.inr_nonneg_iff.mp hnonneg)))
  have hsp_nonempty : (spectrum ℝ d₁).Nonempty := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum d₁ hd₁_sa with h | h
    · exact ⟨‖d₁‖, h⟩
    · exact ⟨-‖d₁‖, h⟩
  have hsp_compact : IsCompact (spectrum ℝ d₁) := spectrum.isCompact d₁
  set m : ℝ := sSup (spectrum ℝ d₁)
  have hm_mem : m ∈ spectrum ℝ d₁ := hsp_compact.sSup_mem hsp_nonempty
  have hm_pos : 0 < m := by
    by_contra hm_le
    push Not at hm_le
    apply hd₁_not_le
    rw [← neg_nonneg]
    have hneg_sa : IsSelfAdjoint (-d₁) := hd₁_sa.neg
    rw [← cfc_id' ℝ (-d₁)]
    refine cfc_nonneg fun t ht ↦ ?_
    have hneg : -t ∈ spectrum ℝ d₁ := by simpa [← spectrum.neg_eq] using ht
    have hle_m : -t ≤ m := le_csSup hsp_compact.bddAbove hneg
    linarith
  let f : ℝ → ℝ := fun t ↦ max 0 (min 1 ((2 / m) * (t - m / 2)))
  have hf_cont : Continuous f := by fun_prop
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦ le_max_left _ _
  have hf_le_one : ∀ t, f t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_left _ _)
  have hf_zero : ∀ t ≤ m / 2, f t = 0 := fun t ht ↦ by
    dsimp only [f]
    rw [max_eq_left]
    exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hf_zero_zero : f 0 = 0 := hf_zero 0 (by positivity)
  have hf_one : ∀ t ≥ m, f t = 1 := fun t ht ↦ by
    dsimp only [f]
    have h1 : 1 ≤ (2 / m) * (t - m / 2) := by
      have hm_ne : m ≠ 0 := hm_pos.ne'
      calc 1 = (2 / m) * (m - m / 2) := by field_simp; ring
        _ ≤ (2 / m) * (t - m / 2) := by gcongr
    rw [min_eq_left h1, max_eq_right zero_le_one]
  set z : B := cfcₙ f d
  have hz_nonneg : 0 ≤ z := cfcₙ_nonneg fun t _ ↦ hf_nonneg t
  have hz_inr : (z : B⁺¹) = cfc f d₁ := Unitization.real_cfcₙ_eq_cfc_inr d f hf_zero_zero
  have hz_sa : IsSelfAdjoint (z : B⁺¹) :=
    IsSelfAdjoint.of_nonneg (Unitization.inr_nonneg_iff.mpr hz_nonneg)
  have hid : d₁ = cfc (fun x : ℝ ↦ x) d₁ := (cfc_id' ℝ d₁).symm
  have hzd_eq : (z : B⁺¹) * d₁ * (z : B⁺¹) = cfc (fun t ↦ f t * t * f t) d₁ := by
    rw [hz_inr]
    have h1 : cfc f d₁ * d₁ = cfc (fun x ↦ f x * x) d₁ := by
      conv_lhs => arg 2; rw [hid]
      rw [← cfc_mul f (fun x ↦ x) d₁]
    rw [h1, ← cfc_mul (fun x ↦ f x * x) f d₁]
  have hzd_lower : (m / 2) • ((z : B⁺¹) * (z : B⁺¹)) ≤ (z : B⁺¹) * d₁ * (z : B⁺¹) := by
    rw [hzd_eq, hz_inr, ← cfc_mul f f d₁, ← cfc_const_mul (m / 2) (fun t ↦ f t * f t) d₁,
      cfc_le_iff (fun t ↦ (m / 2) * (f t * f t)) (fun t ↦ f t * t * f t) d₁]
    intro t _
    by_cases ht : t ≤ m / 2
    · simp [hf_zero t ht]
    · push Not at ht
      have hsq_nonneg : 0 ≤ f t * f t := mul_self_nonneg _
      calc (m / 2) * (f t * f t) = (f t * (m / 2)) * f t := by ring
        _ ≤ (f t * t) * f t := by gcongr
  have hzd_norm : ‖(z : B⁺¹) * d₁ * (z : B⁺¹)‖ = m := by
    rw [hzd_eq]
    refine le_antisymm ?_ ?_
    · refine norm_cfc_le hm_pos.le fun t ht ↦ ?_
      have htm : t ≤ m := le_csSup hsp_compact.bddAbove ht
      rw [Real.norm_eq_abs]
      by_cases ht0 : t ≤ 0
      · have hle2 : t ≤ m / 2 := ht0.trans (by positivity)
        simp [hf_zero t hle2, hm_pos.le]
      · push Not at ht0
        have hnonneg : 0 ≤ f t * t * f t :=
          mul_nonneg (mul_nonneg (hf_nonneg t) ht0.le) (hf_nonneg t)
        rw [abs_of_nonneg hnonneg]
        have h1 : f t * t ≤ t := by
          simpa using mul_le_mul_of_nonneg_right (hf_le_one t) ht0.le
        have h2 : f t * t * f t ≤ t * 1 := mul_le_mul h1 (hf_le_one t) (hf_nonneg t) ht0.le
        linarith
    · have hmem_sp : f m * m * f m ∈ spectrum ℝ (cfc (fun t ↦ f t * t * f t) d₁) := by
        rw [cfc_map_spectrum (fun t ↦ f t * t * f t) d₁]
        exact Set.mem_image_of_mem _ hm_mem
      have hle_norm := spectrum.norm_le_norm_of_mem hmem_sp
      simpa [hf_one m le_rfl, Real.norm_eq_abs, abs_of_pos hm_pos] using hle_norm
  set yz : B⁺¹ := (z : B⁺¹) * (y' : B⁺¹) * (y' : B⁺¹) * (z : B⁺¹)
  set xz : B⁺¹ := (z : B⁺¹) * (x' : B⁺¹) * (x' : B⁺¹) * (z : B⁺¹)
  have hy'_sa : IsSelfAdjoint (y' : B⁺¹) :=
    IsSelfAdjoint.of_nonneg (Unitization.inr_nonneg_iff.mpr hy')
  have hx'_sa : IsSelfAdjoint (x' : B⁺¹) :=
    IsSelfAdjoint.of_nonneg (Unitization.inr_nonneg_iff.mpr hx')
  have hyz_nonneg : 0 ≤ yz := by
    have h1 : yz = star ((y' : B⁺¹) * (z : B⁺¹)) * ((y' : B⁺¹) * (z : B⁺¹)) := by
      simp [yz, star_mul, hy'_sa.star_eq, hz_sa.star_eq, mul_assoc]
    rw [h1]; exact star_mul_self_nonneg _
  have hyz_norm : ‖yz‖ = ‖y' * z‖ ^ 2 := by
    have h1 : yz = star ((y' : B⁺¹) * (z : B⁺¹)) * ((y' : B⁺¹) * (z : B⁺¹)) := by
      simp [yz, star_mul, hy'_sa.star_eq, hz_sa.star_eq, mul_assoc]
    rw [h1, CStarRing.norm_star_mul_self, ← Unitization.inr_mul, Unitization.norm_inr, sq]
  have hxz_norm : ‖xz‖ = ‖x' * z‖ ^ 2 := by
    have h1 : xz = star ((x' : B⁺¹) * (z : B⁺¹)) * ((x' : B⁺¹) * (z : B⁺¹)) := by
      simp [xz, star_mul, hx'_sa.star_eq, hz_sa.star_eq, mul_assoc]
    rw [h1, CStarRing.norm_star_mul_self, ← Unitization.inr_mul, Unitization.norm_inr, sq]
  have hxz_split : xz = (z : B⁺¹) * d₁ * (z : B⁺¹) + yz := by
    simp only [xz, yz, d₁, d, Unitization.inr_sub, Unitization.inr_mul, mul_sub, sub_mul, mul_assoc]
    abel
  have hxz_ge_zd : (z : B⁺¹) * d₁ * (z : B⁺¹) ≤ xz := by
    rw [hxz_split]; exact le_add_of_nonneg_right hyz_nonneg
  have hzd_nonneg : (0 : B⁺¹) ≤ (z : B⁺¹) * d₁ * (z : B⁺¹) := by
    have hz_sq_nn : (0 : B⁺¹) ≤ (z : B⁺¹) * (z : B⁺¹) := by
      calc (0 : B⁺¹) ≤ star (z : B⁺¹) * (z : B⁺¹) := star_mul_self_nonneg _
        _ = (z : B⁺¹) * (z : B⁺¹) := by rw [hz_sa.star_eq]
    exact (smul_nonneg (half_pos hm_pos).le hz_sq_nn).trans hzd_lower
  by_cases hyz0 : yz = 0
  · have hxz_norm_ge : m ≤ ‖x' * z‖ ^ 2 := by
      rw [← hxz_norm, ← hzd_norm]
      exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hxz_ge_zd hzd_nonneg
    have hyz_norm_zero : ‖y' * z‖ ^ 2 = 0 := by rw [← hyz_norm, hyz0, norm_zero]
    have hcontra := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hB' z hz_nonneg)
    linarith
  · obtain ⟨φ, hφ_state, hφ_yz⟩ := exists_state_apply_eq_norm hyz_nonneg hyz0
    have hyz_le_z2 : yz ≤ (z : B⁺¹) * (z : B⁺¹) := by
      have hy2_le : (y' : B⁺¹) * (y' : B⁺¹) ≤ 1 := by
        have hy2_nn : (0 : B⁺¹) ≤ (y' : B⁺¹) * (y' : B⁺¹) := by
          calc (0 : B⁺¹) ≤ star (y' : B⁺¹) * (y' : B⁺¹) := star_mul_self_nonneg _
            _ = (y' : B⁺¹) * (y' : B⁺¹) := by rw [hy'_sa.star_eq]
        have hy2_norm : ‖(y' : B⁺¹) * (y' : B⁺¹)‖ ≤ 1 := by
          rw [← Unitization.inr_mul, Unitization.norm_inr]
          exact (norm_mul_le y' y').trans (by nlinarith [norm_nonneg y'])
        exact (CStarAlgebra.mem_Icc_iff_norm_le_one.mpr ⟨hy2_nn, hy2_norm⟩).2
      calc yz = (z : B⁺¹) * ((y' : B⁺¹) * (y' : B⁺¹)) * (z : B⁺¹) := by simp [yz, mul_assoc]
        _ ≤ (z : B⁺¹) * 1 * (z : B⁺¹) := by
            simpa [hz_sa.star_eq] using star_left_conjugate_le_conjugate hy2_le (z : B⁺¹)
        _ = (z : B⁺¹) * (z : B⁺¹) := by simp
    have hφ_z2 : (‖yz‖ : ℂ) ≤ φ ((z : B⁺¹) * (z : B⁺¹)) := by
      rw [← hφ_yz]
      exact sub_nonneg.mp (by
        rw [← map_sub]
        exact TauCeti.map_nonneg_of_mem_stateSpace hφ_state (sub_nonneg.mpr hyz_le_z2))
    have hφ_zd : (m / 2 : ℂ) * (‖yz‖ : ℂ) ≤ φ ((z : B⁺¹) * d₁ * (z : B⁺¹)) := by
      have h1 : (0 : ℂ) ≤ φ ((z : B⁺¹) * d₁ * (z : B⁺¹) - (m / 2) • ((z : B⁺¹) * (z : B⁺¹))) :=
        TauCeti.map_nonneg_of_mem_stateSpace hφ_state (sub_nonneg.mpr hzd_lower)
      rw [map_sub, sub_nonneg, φ.map_smul_of_tower, Complex.real_smul] at h1
      push_cast at h1
      have hpos_c : (0 : ℂ) ≤ (m : ℂ) / 2 := by
        have hpos_r : (0 : ℝ) ≤ m / 2 := by positivity
        exact_mod_cast hpos_r
      exact (mul_le_mul_of_nonneg_left hφ_z2 hpos_c).trans h1
    have hφ_xz : (1 + m / 2 : ℂ) * (‖yz‖ : ℂ) ≤ φ xz := by
      rw [hxz_split, map_add, hφ_yz]
      linear_combination hφ_zd
    have hφ_xz_re : (1 + m / 2) * ‖yz‖ ≤ ‖xz‖ := by
      have hle1 : (1 + m / 2) * ‖yz‖ ≤ (φ xz).re := by
        simpa using (Complex.le_def.mp hφ_xz).1
      exact hle1.trans ((Complex.re_le_norm (φ xz)).trans
        (TauCeti.norm_apply_le_of_mem_stateSpace hφ_state xz))
    have hyz_pos : 0 < ‖yz‖ := norm_pos_iff.mpr hyz0
    have hstrict : ‖y' * z‖ ^ 2 < ‖x' * z‖ ^ 2 := by
      rw [← hyz_norm, ← hxz_norm]
      nlinarith
    have hcontra := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hB' z hz_nonneg)
    linarith

end CStarHelper

section SeminormCriterion

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] [UniformSpace A]
  [NonUnitalProCStarAlgebra A]

/-- A positive element of a pro-C⋆-algebra is self-adjoint. -/
theorem isSelfAdjoint_of_isNonneg {a : A} (ha : IsNonneg a) : IsSelfAdjoint a := by
  rw [IsSelfAdjoint, ← sub_eq_zero]
  refine eq_of_forall_continuous_apply_sub_eq_zero fun p hp ↦ ?_
  rw [sub_zero, ← CStarSeminorm.toCompletion_eq_zero_iff, map_sub, StarHomClass.map_star,
    (ha p hp).isSelfAdjoint.star_eq, sub_self]

/-- Antisymmetry of `ProCStarAlgebra.le`. -/
protected theorem le_antisymm {a b : A}
    (hab : _root_.CStarAlgebra.ProCStarAlgebra.le a b)
    (hba : _root_.CStarAlgebra.ProCStarAlgebra.le b a) : a = b := by
  refine eq_of_forall_continuous_apply_sub_eq_zero fun p hp ↦ ?_
  rw [← CStarSeminorm.toCompletion_eq_zero_iff, map_sub, sub_eq_zero]
  exact le_antisymm (le_iff_forall_toCompletion.mp hab p hp)
    (le_iff_forall_toCompletion.mp hba p hp)

omit [NonUnitalProCStarAlgebra A] in
/-- If `a, b ≥ₚ 0` satisfy `p (a * c) ≤ p (b * c)` for all continuous C⋆-seminorms `p` and all
`c ≥ₚ 0`, then `a ^ 2 ≤ₚ b ^ 2` (Inoue–Rossafi–Eljazzar–Mohapatra seminorm criterion). -/
theorem sq_le_sq_of_apply_mul_le {a b : A} (ha : IsNonneg a) (hb : IsNonneg b)
    (h : ∀ p : CStarSeminorm A, Continuous p → ∀ c : A, IsNonneg c → p (a * c) ≤ p (b * c)) :
    _root_.CStarAlgebra.ProCStarAlgebra.le (a * a) (b * b) := by
  rw [le_iff_forall_toCompletion]
  intro p hp
  simp only [map_mul]
  refine cstar_sq_le_sq_of_norm_mul_le (ha p hp) (hb p hp) fun z hz ↦ ?_
  set w : p.Completion := CFC.sqrt z
  have hw : w * w = z := CFC.sqrt_mul_sqrt_self z hz
  have hws : IsSelfAdjoint w := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg z)
  have hcont1 : Continuous fun u : p.Completion ↦ ‖p.toCompletion a * (star u * u)‖ := by fun_prop
  have hcont2 : Continuous fun u : p.Completion ↦ ‖p.toCompletion b * (star u * u)‖ := by fun_prop
  have hle_on : ∀ c : A, ‖p.toCompletion a * (star (p.toCompletion c) * p.toCompletion c)‖ ≤
      ‖p.toCompletion b * (star (p.toCompletion c) * p.toCompletion c)‖ := fun c ↦ by
    rw [← StarHomClass.map_star, ← map_mul, ← map_mul, ← map_mul,
      p.norm_toCompletion, p.norm_toCompletion]
    exact h p hp (star c * c) (isNonneg_star_mul_self c)
  have hlim := isClosed_le hcont1 hcont2
  have hbound := hlim.closure_subset_iff.mpr (by rintro _ ⟨c, rfl⟩; exact hle_on c)
    (p.denseRange_toCompletion w)
  simpa [hws.star_eq, hw] using hbound

end SeminormCriterion

section UnitalOrder

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [UniformSpace A]
  [_root_.CStarAlgebra.ProCStarAlgebra A]

omit [_root_.CStarAlgebra.ProCStarAlgebra A] in
private theorem unit_toCompletion_spec {b : A} (hb : _root_.CStarAlgebra.ProCStarAlgebra.le 1 b)
    (p : ContSeminorm A) :
    ∃ hu : IsUnit (p.1.toCompletionAlgHom b),
      ‖(↑hu.unit⁻¹ : p.1.Completion)‖ ≤ 1 := by
  have hle : (1 : p.1.Completion) ≤ p.1.toCompletionAlgHom b := by
    have h1 : (p.1.toCompletionAlgHom 1 : p.1.Completion) = 1 := map_one _
    rw [← h1]
    exact le_iff_forall_toCompletion.mp hb p.1 p.2
  have hu := CStarAlgebra.isUnit_of_le (1 : p.1.Completion) hle
  refine ⟨hu, ?_⟩
  have hinv_le : (↑hu.unit⁻¹ : p.1.Completion) ≤ 1 :=
    CStarAlgebra.inv_le_one (a := hu.unit) (by change (1 : p.1.Completion) ≤ _; exact hle)
  have hb_nn : (0 : p.1.Completion) ≤ p.1.toCompletionAlgHom b := zero_le_one.trans hle
  have hstar_nn : (0 : p.1.Completion) ≤ star (↑hu.unit⁻¹ : p.1.Completion) := by
    have hconj := star_left_conjugate_nonneg hb_nn (↑hu.unit⁻¹ : p.1.Completion)
    have hbu : p.1.toCompletionAlgHom b * (↑hu.unit⁻¹ : p.1.Completion) = 1 := hu.unit.mul_inv
    have heq : star (↑hu.unit⁻¹ : p.1.Completion) * p.1.toCompletionAlgHom b *
        (↑hu.unit⁻¹ : p.1.Completion) = star (↑hu.unit⁻¹ : p.1.Completion) := by
      rw [mul_assoc, hbu, mul_one]
    rwa [heq] at hconj
  have hinv_nn : (0 : p.1.Completion) ≤ ↑hu.unit⁻¹ :=
    star_le_star_iff.mp (by simpa using hstar_nn)
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hinv_nn).mpr hinv_le

omit [_root_.CStarAlgebra.ProCStarAlgebra A] in
private theorem approx_right_inv_exists {b : A} (hb : _root_.CStarAlgebra.ProCStarAlgebra.le 1 b)
    (pn : ContSeminorm A × ℕ) :
    ∃ x : A, pn.1.1 (x * b - 1) < 1 / ((pn.2 : ℝ) + 1) := by
  obtain ⟨hu, _⟩ := unit_toCompletion_spec hb pn.1
  let u_p : pn.1.1.Completion := ↑hu.unit⁻¹
  have hpos : 0 < 1 / (((pn.2 : ℝ) + 1) * (‖pn.1.1.toCompletionAlgHom b‖ + 1)) := by positivity
  rcases Metric.mem_closure_iff.mp (pn.1.1.denseRange_toCompletionAlgHom u_p) _ hpos with
    ⟨_, ⟨x, rfl⟩, hx⟩
  refine ⟨x, ?_⟩
  have hub : u_p * pn.1.1.toCompletionAlgHom b = 1 := hu.unit.inv_mul
  calc pn.1.1 (x * b - 1) = ‖pn.1.1.toCompletionAlgHom (x * b - 1)‖ :=
        (pn.1.1.norm_toCompletionAlgHom _).symm
    _ = ‖(pn.1.1.toCompletionAlgHom x - u_p) * pn.1.1.toCompletionAlgHom b‖ := by
        rw [map_sub, map_mul, map_one, sub_mul, hub]
    _ ≤ ‖pn.1.1.toCompletionAlgHom x - u_p‖ * ‖pn.1.1.toCompletionAlgHom b‖ := norm_mul_le _ _
    _ ≤ (1 / (((pn.2 : ℝ) + 1) * (‖pn.1.1.toCompletionAlgHom b‖ + 1))) *
          ‖pn.1.1.toCompletionAlgHom b‖ := by
        gcongr
        rw [dist_comm, dist_eq_norm] at hx
        exact hx.le
    _ < 1 / ((pn.2 : ℝ) + 1) := by
        rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg (pn.1.1.toCompletionAlgHom b)]

/-- In a unital pro-C⋆-algebra, every element `b` satisfying `1 ≤ₚ b` is invertible (Inoue 1972). -/
theorem isUnit_of_one_le {b : A} (hb : _root_.CStarAlgebra.ProCStarAlgebra.le 1 b) : IsUnit b := by
  let x : ContSeminorm A × ℕ → A :=
    fun pn ↦ Classical.choose (approx_right_inv_exists hb pn)
  have hx_spec : ∀ pn : ContSeminorm A × ℕ, pn.1.1 (x pn * b - 1) < 1 / ((pn.2 : ℝ) + 1) :=
    fun pn ↦ Classical.choose_spec (approx_right_inv_exists hb pn)
  have hcauchy : Cauchy (Filter.map x Filter.atTop) := by
    rw [cauchy_map_iff_forall_continuous_apply]
    refine ⟨Filter.atTop_neBot, fun q hq ↦ ?_⟩
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hev : ∀ᶠ pn : ContSeminorm A × ℕ in Filter.atTop, (⟨q, hq⟩, N) ≤ pn :=
      Filter.eventually_ge_atTop _
    refine (hev.prod_mk hev).mono fun ⟨pn₁, pn₂⟩ ⟨h1, h2⟩ ↦ ?_
    obtain ⟨hu_q, hnorm_q⟩ := unit_toCompletion_spec hb ⟨q, hq⟩
    let u_q : q.Completion := ↑hu_q.unit⁻¹
    have hbu_q : q.toCompletionAlgHom b * u_q = 1 := hu_q.unit.mul_inv
    have hbound1 : q (x pn₁ * b - 1) ≤ pn₁.1.1 (x pn₁ * b - 1) := h1.1 _
    have hbound2 : q (x pn₂ * b - 1) ≤ pn₂.1.1 (x pn₂ * b - 1) := h2.1 _
    have hq1 : q (x pn₁ * b - 1) = ‖q.toCompletionAlgHom (x pn₁) * q.toCompletionAlgHom b - 1‖ := by
      rw [← q.norm_toCompletionAlgHom, map_sub, map_mul, map_one]
    have hq2 : q (x pn₂ * b - 1) = ‖q.toCompletionAlgHom (x pn₂) * q.toCompletionAlgHom b - 1‖ := by
      rw [← q.norm_toCompletionAlgHom, map_sub, map_mul, map_one]
    have hdiff : q (x pn₁ - x pn₂) ≤ q (x pn₁ * b - 1) + q (x pn₂ * b - 1) := by
      calc q (x pn₁ - x pn₂)
          = ‖q.toCompletionAlgHom (x pn₁) - q.toCompletionAlgHom (x pn₂)‖ := by
              rw [← map_sub, q.norm_toCompletionAlgHom]
        _ ≤ ‖q.toCompletionAlgHom (x pn₁) - u_q‖ + ‖q.toCompletionAlgHom (x pn₂) - u_q‖ := by
              simpa [dist_eq_norm] using dist_triangle_right
                (q.toCompletionAlgHom (x pn₁)) (q.toCompletionAlgHom (x pn₂)) u_q
        _ ≤ ‖q.toCompletionAlgHom (x pn₁) * q.toCompletionAlgHom b - 1‖ +
              ‖q.toCompletionAlgHom (x pn₂) * q.toCompletionAlgHom b - 1‖ := by
              gcongr
              · calc ‖q.toCompletionAlgHom (x pn₁) - u_q‖
                    = ‖(q.toCompletionAlgHom (x pn₁) * q.toCompletionAlgHom b - 1) * u_q‖ := by
                        rw [sub_mul, mul_assoc, hbu_q, mul_one, one_mul]
                  _ ≤ ‖q.toCompletionAlgHom (x pn₁) * q.toCompletionAlgHom b - 1‖ * ‖u_q‖ :=
                        norm_mul_le _ _
                  _ ≤ ‖q.toCompletionAlgHom (x pn₁) * q.toCompletionAlgHom b - 1‖ * 1 := by
                        gcongr
                  _ = ‖q.toCompletionAlgHom (x pn₁) * q.toCompletionAlgHom b - 1‖ := mul_one _
              · calc ‖q.toCompletionAlgHom (x pn₂) - u_q‖
                    = ‖(q.toCompletionAlgHom (x pn₂) * q.toCompletionAlgHom b - 1) * u_q‖ := by
                        rw [sub_mul, mul_assoc, hbu_q, mul_one, one_mul]
                  _ ≤ ‖q.toCompletionAlgHom (x pn₂) * q.toCompletionAlgHom b - 1‖ * ‖u_q‖ :=
                        norm_mul_le _ _
                  _ ≤ ‖q.toCompletionAlgHom (x pn₂) * q.toCompletionAlgHom b - 1‖ * 1 := by
                        gcongr
                  _ = ‖q.toCompletionAlgHom (x pn₂) * q.toCompletionAlgHom b - 1‖ := mul_one _
        _ = q (x pn₁ * b - 1) + q (x pn₂ * b - 1) := by rw [← hq1, ← hq2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (q.apply_nonneg _)]
    have hn1 : (N : ℝ) ≤ (pn₁.2 : ℝ) := Nat.cast_le.mpr h1.2
    have hn2 : (N : ℝ) ≤ (pn₂.2 : ℝ) := Nat.cast_le.mpr h2.2
    have hlt1 : 1 / ((pn₁.2 : ℝ) + 1) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      rw [div_lt_iff₀ hδ] at hN
      nlinarith
    have hlt2 : 1 / ((pn₂.2 : ℝ) + 1) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      rw [div_lt_iff₀ hδ] at hN
      nlinarith
    linarith [hx_spec pn₁, hx_spec pn₂]
  obtain ⟨u, hu_lim⟩ := CompleteSpace.complete hcauchy
  have hub_eq : u * b = 1 := by
    refine eq_of_forall_continuous_apply_sub_eq_zero fun q hq ↦ ?_
    have hcont : Continuous fun y : A ↦ q (y * b - 1) :=
      hq.comp ((continuous_id.mul continuous_const).sub continuous_const)
    have hlim1 : Tendsto (fun pn ↦ q (x pn * b - 1)) Filter.atTop (nhds (q (u * b - 1))) :=
      (hcont.tendsto u).comp hu_lim
    have hlim2 : Tendsto (fun pn ↦ q (x pn * b - 1)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hev : ∀ᶠ pn : ContSeminorm A × ℕ in Filter.atTop, (⟨q, hq⟩, N) ≤ pn :=
        Filter.eventually_ge_atTop _
      refine hev.mono fun pn hpn ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (q.apply_nonneg _)]
      have h1 : q (x pn * b - 1) ≤ pn.1.1 (x pn * b - 1) := hpn.1 _
      have h2 : 1 / ((pn.2 : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hN
        have hn : (N : ℝ) ≤ (pn.2 : ℝ) := Nat.cast_le.mpr hpn.2
        nlinarith
      linarith [hx_spec pn]
    exact tendsto_nhds_unique hlim1 hlim2
  have hbu_eq : b * u = 1 := by
    refine eq_of_forall_continuous_apply_sub_eq_zero fun q hq ↦ ?_
    rw [← q.toCompletionAlgHom_eq_zero_iff, map_sub, map_mul, map_one, sub_eq_zero]
    obtain ⟨hu_q, _⟩ := unit_toCompletion_spec hb ⟨q, hq⟩
    have hub_q : q.toCompletionAlgHom u * q.toCompletionAlgHom b = 1 := by
      rw [← map_mul, hub_eq, map_one]
    have hbu_q : q.toCompletionAlgHom b * (↑hu_q.unit⁻¹ : q.Completion) = 1 := hu_q.unit.mul_inv
    have hu_eq : q.toCompletionAlgHom u = ↑hu_q.unit⁻¹ := by
      calc q.toCompletionAlgHom u
          = (q.toCompletionAlgHom u * q.toCompletionAlgHom b) * ↑hu_q.unit⁻¹ := by
              rw [mul_assoc, hbu_q, mul_one]
        _ = ↑hu_q.unit⁻¹ := by rw [hub_q, one_mul]
    rw [hu_eq]
    exact hbu_q
  exact ⟨⟨b, u, hbu_eq, hub_eq⟩, rfl⟩

omit [StarModule ℂ A] [UniformSpace A] [_root_.CStarAlgebra.ProCStarAlgebra A] in
private theorem toCompletion_unit_inv_eq {a : A} (hua : IsUnit a)
    (p : CStarSeminorm A) :
    ∃ hup : IsUnit (p.toCompletionAlgHom a),
      p.toCompletion (↑hua.unit⁻¹ : A) = ↑hup.unit⁻¹ := by
  have hmul1 : a * (↑hua.unit⁻¹ : A) = 1 := hua.unit.mul_inv
  have hmul2 : (↑hua.unit⁻¹ : A) * a = 1 := hua.unit.inv_mul
  have hup : IsUnit (p.toCompletionAlgHom a) :=
    ⟨⟨p.toCompletionAlgHom a, p.toCompletionAlgHom (↑hua.unit⁻¹ : A),
      by rw [← map_mul, hmul1, map_one],
      by rw [← map_mul, hmul2, map_one]⟩, rfl⟩
  refine ⟨hup, ?_⟩
  have hmul : p.toCompletionAlgHom (↑hua.unit⁻¹ : A) * p.toCompletionAlgHom a = 1 := by
    rw [← map_mul, hmul2, map_one]
  have hmul_r : p.toCompletionAlgHom a * (↑hup.unit⁻¹ : p.Completion) = 1 := hup.unit.mul_inv
  calc p.toCompletion (↑hua.unit⁻¹ : A)
      = p.toCompletionAlgHom (↑hua.unit⁻¹ : A) := rfl
    _ = (p.toCompletionAlgHom (↑hua.unit⁻¹ : A) * p.toCompletionAlgHom a) * ↑hup.unit⁻¹ := by
          rw [mul_assoc, hmul_r, mul_one]
    _ = ↑hup.unit⁻¹ := by rw [hmul, one_mul]

/-- If `1 ≤ₚ b` in a unital pro-C⋆-algebra, then `b⁻¹ ≤ₚ 1` (Inoue 1972). -/
theorem inv_le_one_of_one_le {b : A} (hb : _root_.CStarAlgebra.ProCStarAlgebra.le 1 b) :
    _root_.CStarAlgebra.ProCStarAlgebra.le (↑(isUnit_of_one_le hb).unit⁻¹ : A) 1 := by
  rw [le_iff_forall_toCompletion]
  intro p hp
  have hle : (1 : p.Completion) ≤ p.toCompletionAlgHom b := by
    have h1 : (p.toCompletionAlgHom 1 : p.Completion) = 1 := map_one _
    rw [← h1]
    exact le_iff_forall_toCompletion.mp hb p hp
  obtain ⟨hup, heq⟩ := toCompletion_unit_inv_eq (isUnit_of_one_le hb) p
  rw [heq]
  have h1 : p.toCompletion (1 : A) = 1 := by
    change p.toCompletionAlgHom 1 = 1
    exact map_one _
  rw [h1]
  exact CStarAlgebra.inv_le_one (a := hup.unit) (by change (1 : p.Completion) ≤ _; exact hle)

omit [_root_.CStarAlgebra.ProCStarAlgebra A] in
/-- Antitonicity of inversion on invertible positive elements (`0 ≤ₚ a ≤ₚ b → b⁻¹ ≤ₚ a⁻¹`). -/
theorem inv_anti_of_nonneg {a b : A} (ha : IsNonneg a)
    (hab : _root_.CStarAlgebra.ProCStarAlgebra.le a b)
    (hua : IsUnit a) (hub : IsUnit b) :
    _root_.CStarAlgebra.ProCStarAlgebra.le (↑hub.unit⁻¹ : A) (↑hua.unit⁻¹ : A) := by
  rw [le_iff_forall_toCompletion]
  intro p hp
  obtain ⟨hupa, heqa⟩ := toCompletion_unit_inv_eq hua p
  obtain ⟨hupb, heqb⟩ := toCompletion_unit_inv_eq hub p
  rw [heqa, heqb]
  have hpa : (0 : p.Completion) ≤ (hupa.unit : p.Completion) := ha p hp
  have hpab : (hupa.unit : p.Completion) ≤ (hupb.unit : p.Completion) :=
    le_iff_forall_toCompletion.mp hab p hp
  exact CStarAlgebra.inv_le_inv hpa hpab

omit [_root_.CStarAlgebra.ProCStarAlgebra A] in
/-- Operator monotonicity of the square root (`0 ≤ₚ a, 0 ≤ₚ b, a ^ 2 ≤ₚ b ^ 2 → a ≤ₚ b`). -/
theorem le_of_sq_le_sq {a b : A} (ha : IsNonneg a) (hb : IsNonneg b)
    (hsq : _root_.CStarAlgebra.ProCStarAlgebra.le (a * a) (b * b)) :
    _root_.CStarAlgebra.ProCStarAlgebra.le a b := by
  rw [le_iff_forall_toCompletion]
  intro p hp
  have hpa : (0 : p.Completion) ≤ p.toCompletion a := ha p hp
  have hpb : (0 : p.Completion) ≤ p.toCompletion b := hb p hp
  have hpsq : p.toCompletion a ^ 2 ≤ p.toCompletion b ^ 2 := by
    simpa [sq, map_mul] using le_iff_forall_toCompletion.mp hsq p hp
  calc p.toCompletion a = CFC.sqrt (p.toCompletion a ^ 2) := (CFC.sqrt_sq _ hpa).symm
    _ ≤ CFC.sqrt (p.toCompletion b ^ 2) := CFC.sqrt_le_sqrt _ _ hpsq
    _ = p.toCompletion b := CFC.sqrt_sq _ hpb

end UnitalOrder

end ProCStarAlgebra

end CStarAlgebra
