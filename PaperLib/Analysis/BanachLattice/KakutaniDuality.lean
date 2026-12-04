module

public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import PaperLib.Analysis.Normed.BanachLattice.Basic
import PaperLib.Analysis.Normed.BanachLattice.Duality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Disjoint
import Mathlib.Order.Lattice
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Kakutani AM–AL Banach Lattice Duality and Meyer–Nieberg Order Continuity

This module develops the unified theory of abstract `M`-spaces (`IsAMBanachLattice`), abstract
`L`-spaces (`IsALBanachLattice`), bidirectional Kakutani Banach-lattice duality on `OrderedDual E`,
Kantorovich–Banach (`KB`) order continuity of `AL`-spaces, and Meyer–Nieberg's disjoint
order-bounded criterion for order-continuous norms, entirely under standard Lean axioms.

## Main declarations

- `PaperLib.Analysis.BanachLattice.IsAMBanachLattice`,
  `PaperLib.Analysis.BanachLattice.IsALBanachLattice`: bundled Banach-lattice `AM` and `AL`
  predicates with full API (`_def`, `_iff`, projections, finite joins/sums/differences, transport
  across order-preserving linear isometry equivalences, positive witnesses on `ℝ`, `Fin n → ℝ`,
  `C(K, ℝ)`, and `PiLp 1`, and negative two-dimensional separations).
- `PaperLib.Analysis.BanachLattice.isAMBanachLattice_iff_dual_isAL`,
  `PaperLib.Analysis.BanachLattice.isALBanachLattice_iff_dual_isAM_with_strongOrderUnit`,
  `PaperLib.Analysis.BanachLattice.amDual_isAL_and_alDual_isAM`: bidirectional Kakutani `AM`–`AL`
  duality characterizing `AM`- and `AL`-Banach lattices via their ordered dual `OrderedDual E`,
  including the canonical unit-norm strong order unit on the dual of an `AL`-space.
- `PaperLib.Analysis.BanachLattice.IsALBanachLattice.isKantorovichBanach`,
  `PaperLib.Analysis.BanachLattice.IsALBanachLattice.isOrderContinuousNorm`: every `AL`-Banach
  lattice is a `KB`-space and therefore has order-continuous norm.
- `PaperLib.Analysis.BanachLattice.orderContinuousNorm_iff_disjointOrderBddZero`: Meyer–Nieberg's
  characterization of order-continuous norms via norm-nullness of pairwise disjoint order-bounded
  nonnegative sequences, together with positive witnesses (`ℝ`, `PiLp 1`) and the explicit
  disjoint-indicator counterexample on `ℕ →ᵇ ℝ`.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace PaperLib.Analysis.BanachLattice

/-! ### Abstract M- and L-Banach Lattices and Core API -/

/-- A real Banach lattice is an abstract `M`-space (`AM`-Banach lattice) if it is complete, has a
solid lattice norm, and satisfies `‖x ⊔ y‖ = max ‖x‖ ‖y‖` on the positive cone. -/
@[expose]
def IsAMBanachLattice (E : Type*) [NormedAddCommGroup E] [Lattice E] : Prop :=
  CompleteSpace E ∧ HasSolidNorm E ∧ HasAMNorm E

/-- A real Banach lattice is an abstract `L`-space (`AL`-Banach lattice) if it is complete, has a
solid lattice norm, and satisfies `‖x + y‖ = ‖x‖ + ‖y‖` on the positive cone. -/
@[expose]
def IsALBanachLattice (E : Type*) [NormedAddCommGroup E] [Lattice E] : Prop :=
  CompleteSpace E ∧ HasSolidNorm E ∧ HasALNorm E

section AMALDefinitions

variable {E : Type*} [NormedAddCommGroup E] [Lattice E]

/-- Definitional unfolding lemma for `IsAMBanachLattice`. -/
theorem isAMBanachLattice_def :
    IsAMBanachLattice E = (CompleteSpace E ∧ HasSolidNorm E ∧ HasAMNorm E) := rfl

/-- Equivalence characterization of `IsAMBanachLattice`. -/
@[grind =]
theorem isAMBanachLattice_iff :
    IsAMBanachLattice E ↔ CompleteSpace E ∧ HasSolidNorm E ∧ HasAMNorm E := Iff.rfl

/-- An `AM`-Banach lattice is complete. -/
theorem IsAMBanachLattice.completeSpace (h : IsAMBanachLattice E) : CompleteSpace E := h.1

/-- An `AM`-Banach lattice has a solid lattice norm. -/
theorem IsAMBanachLattice.hasSolidNorm (h : IsAMBanachLattice E) : HasSolidNorm E := h.2.1

/-- An `AM`-Banach lattice satisfies the `AM`-norm identity `HasAMNorm`. -/
theorem IsAMBanachLattice.hasAMNorm (h : IsAMBanachLattice E) : HasAMNorm E := h.2.2

/-- Binary join norm formula in an `AM`-Banach lattice. -/
theorem IsAMBanachLattice.norm_sup_eq_max (h : IsAMBanachLattice E)
    {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖x ⊔ y‖ = max ‖x‖ ‖y‖ := by
  have := h.hasAMNorm
  exact HasAMNorm.norm_sup_eq_max hx hy

/-- Finite join norm formula in an `AM`-Banach lattice: the norm of a nonempty finite supremum of
nonnegative elements equals the supremum of their norms. -/
theorem IsAMBanachLattice.norm_finset_sup'_eq_sup' {ι : Type*}
    (h : IsAMBanachLattice E) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ‖s.sup' hs f‖ = s.sup' hs (fun i ↦ ‖f i‖) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have htf : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have ht_nonneg : 0 ≤ t.sup' ht f := by
      obtain ⟨j, hj⟩ := ht
      exact (htf j hj).trans (Finset.le_sup' f hj)
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, h.norm_sup_eq_max ha ht_nonneg, ih htf]

/-- Definitional unfolding lemma for `IsALBanachLattice`. -/
theorem isALBanachLattice_def :
    IsALBanachLattice E = (CompleteSpace E ∧ HasSolidNorm E ∧ HasALNorm E) := rfl

/-- Equivalence characterization of `IsALBanachLattice`. -/
@[grind =]
theorem isALBanachLattice_iff :
    IsALBanachLattice E ↔ CompleteSpace E ∧ HasSolidNorm E ∧ HasALNorm E := Iff.rfl

/-- An `AL`-Banach lattice is complete. -/
theorem IsALBanachLattice.completeSpace (h : IsALBanachLattice E) : CompleteSpace E := h.1

/-- An `AL`-Banach lattice has a solid lattice norm. -/
theorem IsALBanachLattice.hasSolidNorm (h : IsALBanachLattice E) : HasSolidNorm E := h.2.1

/-- An `AL`-Banach lattice satisfies the `AL`-norm identity `HasALNorm`. -/
theorem IsALBanachLattice.hasALNorm (h : IsALBanachLattice E) : HasALNorm E := h.2.2

/-- Binary additive norm formula in an `AL`-Banach lattice. -/
theorem IsALBanachLattice.norm_add_eq_add (h : IsALBanachLattice E)
    {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖x + y‖ = ‖x‖ + ‖y‖ := by
  have := h.hasALNorm
  exact HasALNorm.norm_add_eq_add hx hy

/-- Finite sum norm formula in an `AL`-Banach lattice: the norm of a finite sum of nonnegative
elements equals the sum of their norms. -/
theorem IsALBanachLattice.norm_sum_eq_sum_norm [IsOrderedAddMonoid E] {ι : Type*}
    (h : IsALBanachLattice E) (s : Finset ι) {f : ι → E} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ‖∑ i ∈ s, f i‖ = ∑ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have htf : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      h.norm_add_eq_add ha (Finset.sum_nonneg htf), ih htf]

/-- Difference norm formula in an `AL`-Banach lattice: for `0 ≤ x ≤ y`, `‖y - x‖ = ‖y‖ - ‖x‖`. -/
theorem IsALBanachLattice.norm_sub_eq_sub [IsOrderedAddMonoid E] (h : IsALBanachLattice E)
    {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖y - x‖ = ‖y‖ - ‖x‖ := by
  have hadd := h.norm_add_eq_add hx (sub_nonneg.mpr hxy)
  rw [add_sub_cancel] at hadd
  linarith

end AMALDefinitions

/-! ### Transport Across Order-Preserving Linear Isometry Equivalences -/

section Transport

private def orderIsoOfLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    (e : E ≃ₗᵢ[ℝ] F) (he : ∀ x y : E, e x ≤ e y ↔ x ≤ y) : E ≃o F where
  toEquiv := e.toEquiv
  map_rel_iff' := he _ _

private theorem completeSpace_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    CompleteSpace F :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hcu : CauchySeq (fun n ↦ e.symm (u n)) :=
      e.symm.isometry.uniformContinuous.comp_cauchySeq hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcu
    refine ⟨e x, ?_⟩
    simpa [Function.comp_def, e.apply_symm_apply] using
      e.continuous.continuousAt.tendsto.comp hx

private theorem hasSolidNorm_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    (e : E ≃ₗᵢ[ℝ] F) (he : ∀ x y : E, e x ≤ e y ↔ x ≤ y) : HasSolidNorm F := by
  let o : E ≃o F := orderIsoOfLinearIsometryEquiv e he
  refine ⟨fun a b hab ↦ ?_⟩
  have habs_map : ∀ z : E, e |z| = |e z| := fun z ↦ by
    change o (z ⊔ -z) = o z ⊔ -(o z)
    rw [SupHomClass.map_sup]
    have hneg : o (-z) = -(o z) := map_neg e z
    rw [hneg]
  have hle : |e.symm a| ≤ |e.symm b| := by
    rw [← he, habs_map, habs_map, e.apply_symm_apply, e.apply_symm_apply]
    exact hab
  calc ‖a‖ = ‖e.symm a‖ := (e.symm.norm_map a).symm
    _ ≤ ‖e.symm b‖ := HasSolidNorm.solid hle
    _ = ‖b‖ := e.symm.norm_map b

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- `IsAMBanachLattice` transfers forward along an order-preserving linear isometry equivalence. -/
theorem IsAMBanachLattice.of_linearIsometryEquiv (h : IsAMBanachLattice E) (e : E ≃ₗᵢ[ℝ] F)
    (he : ∀ x y : E, e x ≤ e y ↔ x ≤ y) : IsAMBanachLattice F := by
  have := h.completeSpace
  have := h.hasSolidNorm
  have := h.hasAMNorm
  let o : E ≃o F := orderIsoOfLinearIsometryEquiv e he
  refine ⟨completeSpace_of_linearIsometryEquiv e, hasSolidNorm_of_linearIsometryEquiv e he,
    ⟨fun a b ha hb ↦ ?_⟩⟩
  · have ha' : 0 ≤ e.symm a := by
      rw [← he, map_zero, e.apply_symm_apply]; exact ha
    have hb' : 0 ≤ e.symm b := by
      rw [← he, map_zero, e.apply_symm_apply]; exact hb
    have hsup : e (e.symm a ⊔ e.symm b) = a ⊔ b := by
      change o (e.symm a ⊔ e.symm b) = a ⊔ b
      rw [SupHomClass.map_sup]
      exact congrArg₂ (· ⊔ ·) (e.apply_symm_apply a) (e.apply_symm_apply b)
    calc ‖a ⊔ b‖ = ‖e (e.symm a ⊔ e.symm b)‖ := by rw [hsup]
      _ = ‖e.symm a ⊔ e.symm b‖ := e.norm_map _
      _ = max ‖e.symm a‖ ‖e.symm b‖ := HasAMNorm.norm_sup_eq_max ha' hb'
      _ = max ‖a‖ ‖b‖ := by rw [e.symm.norm_map, e.symm.norm_map]

/-- `IsAMBanachLattice` is invariant under order-preserving linear isometry equivalences. -/
theorem isAMBanachLattice_iff_of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    (he : ∀ x y : E, e x ≤ e y ↔ x ≤ y) :
    IsAMBanachLattice E ↔ IsAMBanachLattice F := by
  refine ⟨fun h ↦ h.of_linearIsometryEquiv e he, fun h ↦ h.of_linearIsometryEquiv e.symm ?_⟩
  intro a b
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]

/-- `IsALBanachLattice` transfers forward along an order-preserving linear isometry equivalence. -/
theorem IsALBanachLattice.of_linearIsometryEquiv (h : IsALBanachLattice E) (e : E ≃ₗᵢ[ℝ] F)
    (he : ∀ x y : E, e x ≤ e y ↔ x ≤ y) : IsALBanachLattice F := by
  have := h.completeSpace
  have := h.hasSolidNorm
  have := h.hasALNorm
  refine ⟨completeSpace_of_linearIsometryEquiv e, hasSolidNorm_of_linearIsometryEquiv e he,
    ⟨fun a b ha hb ↦ ?_⟩⟩
  · have ha' : 0 ≤ e.symm a := by
      rw [← he, map_zero, e.apply_symm_apply]; exact ha
    have hb' : 0 ≤ e.symm b := by
      rw [← he, map_zero, e.apply_symm_apply]; exact hb
    calc ‖a + b‖ = ‖e.symm (a + b)‖ := (e.symm.norm_map _).symm
      _ = ‖e.symm a + e.symm b‖ := by rw [map_add]
      _ = ‖e.symm a‖ + ‖e.symm b‖ := HasALNorm.norm_add_eq_add ha' hb'
      _ = ‖a‖ + ‖b‖ := by rw [e.symm.norm_map, e.symm.norm_map]

/-- `IsALBanachLattice` is invariant under order-preserving linear isometry equivalences. -/
theorem isALBanachLattice_iff_of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    (he : ∀ x y : E, e x ≤ e y ↔ x ≤ y) :
    IsALBanachLattice E ↔ IsALBanachLattice F := by
  refine ⟨fun h ↦ h.of_linearIsometryEquiv e he, fun h ↦ h.of_linearIsometryEquiv e.symm ?_⟩
  intro a b
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]

end Transport

/-! ### Concrete Positive Witnesses and Two-Dimensional Separations -/

section ConcreteWitnesses

/-- Scoped positive scalar monotonicity on `C(K, ℝ)` for a topological space `K`. -/
scoped instance instPosSMulMonoContinuousMap {K : Type*} [TopologicalSpace K] :
    PosSMulMono ℝ C(K, ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := mul_le_mul_of_nonneg_left (hfg x) hc

/-- `ℝ` is an `AM`-Banach lattice. -/
theorem isAMBanachLattice_real : IsAMBanachLattice ℝ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `ℓ^∞_n(ℝ) = (Fin n → ℝ)` is an `AM`-Banach lattice for every `n : ℕ`. -/
theorem isAMBanachLattice_pi_fin (n : ℕ) : IsAMBanachLattice (Fin n → ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- For every compact topological space `K`, the space `C(K, ℝ)` of continuous real-valued
functions with the supremum norm and pointwise order is an `AM`-Banach lattice. -/
theorem isAMBanachLattice_continuousMap (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    IsAMBanachLattice C(K, ℝ) := by
  refine ⟨inferInstance, ⟨fun f g hfg ↦ ?_⟩, ⟨fun f g hf hg ↦ ?_⟩⟩
  · rw [ContinuousMap.norm_le _ (norm_nonneg g)]
    intro x
    have hx : |f x| ≤ |g x| := hfg x
    calc ‖f x‖ = |f x| := Real.norm_eq_abs (f x)
      _ ≤ |g x| := hx
      _ = ‖g x‖ := (Real.norm_eq_abs (g x)).symm
      _ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g x
  · refine le_antisymm ?_ (max_le ?_ ?_)
    · rw [ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg f))]
      intro x
      have hfx : 0 ≤ f x := hf x
      have hsupx : 0 ≤ f x ⊔ g x := hfx.trans le_sup_left
      rw [ContinuousMap.sup_apply, Real.norm_eq_abs, abs_of_nonneg hsupx]
      refine sup_le ?_ ?_
      · exact (le_abs_self (f x)).trans
          ((Real.norm_eq_abs (f x) ▸ ContinuousMap.norm_coe_le_norm f x).trans (le_max_left _ _))
      · exact (le_abs_self (g x)).trans
          ((Real.norm_eq_abs (g x) ▸ ContinuousMap.norm_coe_le_norm g x).trans (le_max_right _ _))
    · rw [ContinuousMap.norm_le _ (norm_nonneg (f ⊔ g))]
      intro x
      have hfx : 0 ≤ f x := hf x
      rw [Real.norm_eq_abs, abs_of_nonneg hfx]
      exact (le_sup_left : f x ≤ (f ⊔ g) x).trans <|
        (Real.le_norm_self ((f ⊔ g) x)).trans (ContinuousMap.norm_coe_le_norm (f ⊔ g) x)
    · rw [ContinuousMap.norm_le _ (norm_nonneg (f ⊔ g))]
      intro x
      have hgx : 0 ≤ g x := hg x
      rw [Real.norm_eq_abs, abs_of_nonneg hgx]
      exact (le_sup_right : g x ≤ (f ⊔ g) x).trans <|
        (Real.le_norm_self ((f ⊔ g) x)).trans (ContinuousMap.norm_coe_le_norm (f ⊔ g) x)

/-- `ℝ` is an `AL`-Banach lattice. -/
theorem isALBanachLattice_real : IsALBanachLattice ℝ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `ℓ^1_n(ℝ) = PiLp 1 (fun _ : Fin n ↦ ℝ)` is an `AL`-Banach lattice for every `n : ℕ`. -/
theorem isALBanachLattice_piLp_one_fin (n : ℕ) :
    IsALBanachLattice (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `ℓ^1_2(ℝ)` is not an `AM`-Banach lattice. -/
theorem not_isAMBanachLattice_piLp_one_fin_two :
    ¬ IsAMBanachLattice (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  fun h ↦ not_hasAMNorm_piLp_one_fin_two h.hasAMNorm

/-- `ℓ^∞_2(ℝ)` is not an `AL`-Banach lattice. -/
theorem not_isALBanachLattice_pi_fin_two : ¬ IsALBanachLattice (Fin 2 → ℝ) :=
  fun h ↦ not_hasALNorm_pi_fin_two h.hasALNorm

/-- `ℓ^2_2(ℝ) = EuclideanSpace ℝ (Fin 2)` is not an `AM`-Banach lattice. -/
theorem not_isAMBanachLattice_euclideanSpace_fin_two :
    ¬ IsAMBanachLattice (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ not_hasAMNorm_euclideanSpace_fin_two h.hasAMNorm

/-- `ℓ^2_2(ℝ) = EuclideanSpace ℝ (Fin 2)` is not an `AL`-Banach lattice. -/
theorem not_isALBanachLattice_euclideanSpace_fin_two :
    ¬ IsALBanachLattice (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ not_hasALNorm_euclideanSpace_fin_two h.hasALNorm

end ConcreteWitnesses

/-! ### Private Band-Restriction and Hahn–Banach Helpers for Kakutani Duality -/

section DualHelpers

private theorem add_inf_le_inf_add_inf {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c) := by
  rw [add_inf, inf_add, inf_add]
  refine le_inf (le_inf inf_le_left ?_) (le_inf ?_ ?_)
  · exact inf_le_right.trans (le_add_of_nonneg_right hb)
  · exact inf_le_right.trans (le_add_of_nonneg_left ha)
  · exact inf_le_right.trans (le_add_of_nonneg_left hc)

/-- Commuted lattice-group subadditivity `c ⊓ (a + b) ≤ (c ⊓ a) + (c ⊓ b)` for nonnegative
elements. -/
private theorem inf_add_le_inf_add_inf {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c ⊓ (a + b) ≤ (c ⊓ a) + (c ⊓ b) := by
  simpa only [inf_comm] using add_inf_le_inf_add_inf ha hb hc

/-- If `u, v ≥ 0` are disjoint (`u ⊓ v = 0`), then `v ⊓ (n • u) = 0` for all `n : ℕ`. -/
private theorem inf_nsmul_eq_zero {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {u v : E} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ⊓ v = 0) :
    ∀ n : ℕ, v ⊓ (n • u) = 0 := by
  intro n
  induction n with
  | zero => simpa using inf_eq_right.mpr hv
  | succ n ih =>
    refine le_antisymm ?_ (le_inf hv (nsmul_nonneg hu (n + 1)))
    rw [succ_nsmul]
    calc v ⊓ (n • u + u) ≤ (v ⊓ (n • u)) + (v ⊓ u) :=
          inf_add_le_inf_add_inf (nsmul_nonneg hu n) hu hv
      _ = 0 := by rw [ih, inf_comm, huv, add_zero]

/-- Extension of an additive, positively homogeneous functional on the positive cone of `E` to a
real linear map `E →ₗ[ℝ] ℝ`. -/
private def extendConeLinear {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (σ : E → ℝ)
    (hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → σ (u + v) = σ u + σ v)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → σ (c • u) = c * σ u) : E →ₗ[ℝ] ℝ where
  toFun x := σ x⁺ - σ x⁻
  map_add' x y := by
    have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp <| by
        rw [posPart_sub_negPart]
        conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
        abel
    have hσ := congrArg σ h
    rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
      hadd (negPart_nonneg x) (negPart_nonneg y),
      hadd (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
      hadd (posPart_nonneg x) (posPart_nonneg y)] at hσ
    linarith
  map_smul' c x := by
    have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
    have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
      rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), mul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
        hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x)]
      ring

/-- Every nonnegative element `z : E` admits a positive norming functional `0 ≤ φ : OrderedDual E`
with `‖φ‖ ≤ 1` and `ofOrderedDual φ z = ‖z‖`. -/
private theorem exists_nonneg_norming_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {z : E} (hz : 0 ≤ z) :
    ∃ φ : OrderedDual E, 0 ≤ φ ∧ ‖φ‖ ≤ 1 ∧ OrderedDual.ofOrderedDual φ z = ‖z‖ := by
  by_cases hz0 : z = 0
  · refine ⟨0, le_rfl, by simp, by simp [hz0]⟩
  · obtain ⟨f, hf1, hfz⟩ := exists_dual_vector ℝ z (norm_ne_zero_iff.mpr hz0)
    let φ : OrderedDual E := |OrderedDual.toOrderedDual f|
    have hφ0 : 0 ≤ φ := abs_nonneg _
    have hφnorm : ‖φ‖ ≤ 1 := by
      calc ‖φ‖ = ‖OrderedDual.toOrderedDual f‖ := norm_abs_eq_norm _
        _ = ‖f‖ := rfl
        _ = 1 := hf1
        _ ≤ 1 := le_rfl
    have hge : ‖z‖ ≤ OrderedDual.ofOrderedDual φ z := by
      have hle : OrderedDual.toOrderedDual f ≤ φ := le_abs_self _
      have hval := hle z hz
      rw [OrderedDual.ofOrderedDual_toOrderedDual, hfz] at hval
      simpa using hval
    have hle : OrderedDual.ofOrderedDual φ z ≤ ‖z‖ := by
      calc OrderedDual.ofOrderedDual φ z ≤ ‖OrderedDual.ofOrderedDual φ z‖ := Real.le_norm_self _
        _ ≤ ‖OrderedDual.ofOrderedDual φ‖ * ‖z‖ := (OrderedDual.ofOrderedDual φ).le_opNorm z
        _ = ‖φ‖ * ‖z‖ := rfl
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hφnorm (norm_nonneg z)
        _ = ‖z‖ := one_mul ‖z‖
    exact ⟨φ, hφ0, hφnorm, le_antisymm hle hge⟩

/-- Cone formula for the principal band restriction of a positive dual functional `φ` onto the
band generated by `u ≥ 0`. -/
private noncomputable def bandRestrCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] (φ : OrderedDual E) (u w : E) : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, r = OrderedDual.ofOrderedDual φ (w ⊓ (n • u))}

private theorem bandRestrSet_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] (φ : OrderedDual E) (u w : E) :
    {r : ℝ | ∃ n : ℕ, r = OrderedDual.ofOrderedDual φ (w ⊓ (n • u))}.Nonempty :=
  ⟨OrderedDual.ofOrderedDual φ (w ⊓ (0 • u)), 0, rfl⟩

private theorem bandRestrSet_bddAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] {φ : OrderedDual E} (hφ : 0 ≤ φ) (u w : E) :
    BddAbove {r : ℝ | ∃ n : ℕ, r = OrderedDual.ofOrderedDual φ (w ⊓ (n • u))} := by
  refine ⟨OrderedDual.ofOrderedDual φ w, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle : 0 ≤ w - (w ⊓ (n • u)) := sub_nonneg.mpr inf_le_left
  have hsub := OrderedDual.nonneg_iff.mp hφ _ hle
  rw [map_sub] at hsub
  linarith

private theorem bandRestrCone_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] {φ : OrderedDual E} (hφ : 0 ≤ φ) (u : E)
    {w : E} (hw : 0 ≤ w) : 0 ≤ bandRestrCone φ u w := by
  have hmem : OrderedDual.ofOrderedDual φ (w ⊓ (0 • u)) ∈
      {r : ℝ | ∃ n : ℕ, r = OrderedDual.ofOrderedDual φ (w ⊓ (n • u))} := ⟨0, rfl⟩
  have h0 : OrderedDual.ofOrderedDual φ (w ⊓ (0 • u)) = 0 := by
    simp [inf_eq_right.mpr hw]
  exact h0 ▸ le_csSup (bandRestrSet_bddAbove hφ u w) hmem

private theorem bandRestrCone_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] {φ : OrderedDual E} (hφ : 0 ≤ φ) (u w : E) :
    bandRestrCone φ u w ≤ OrderedDual.ofOrderedDual φ w := by
  refine csSup_le (bandRestrSet_nonempty φ u w) ?_
  rintro _ ⟨n, rfl⟩
  have hsub := OrderedDual.nonneg_iff.mp hφ _ (sub_nonneg.mpr (inf_le_left : w ⊓ (n • u) ≤ w))
  rw [map_sub] at hsub
  linarith

private theorem bandRestrCone_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] {φ : OrderedDual E} (hφ : 0 ≤ φ) {u : E} (hu : 0 ≤ u)
    {w₁ w₂ : E} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    bandRestrCone φ u (w₁ + w₂) = bandRestrCone φ u w₁ + bandRestrCone φ u w₂ := by
  have hmono : Monotone (OrderedDual.ofOrderedDual φ) := fun a b hab ↦ by
    have hsub := OrderedDual.nonneg_iff.mp hφ _ (sub_nonneg.mpr hab)
    rw [map_sub] at hsub
    linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le (bandRestrSet_nonempty φ u (w₁ + w₂)) ?_
    rintro _ ⟨n, rfl⟩
    have h1 := hmono (add_inf_le_inf_add_inf hw₁ hw₂ (nsmul_nonneg hu n))
    rw [map_add] at h1
    have hm1 : OrderedDual.ofOrderedDual φ (w₁ ⊓ (n • u)) ≤ bandRestrCone φ u w₁ :=
      le_csSup (bandRestrSet_bddAbove hφ u w₁) ⟨n, rfl⟩
    have hm2 : OrderedDual.ofOrderedDual φ (w₂ ⊓ (n • u)) ≤ bandRestrCone φ u w₂ :=
      le_csSup (bandRestrSet_bddAbove hφ u w₂) ⟨n, rfl⟩
    linarith
  · have hpair : ∀ m n : ℕ,
        OrderedDual.ofOrderedDual φ (w₁ ⊓ (m • u)) +
          OrderedDual.ofOrderedDual φ (w₂ ⊓ (n • u)) ≤ bandRestrCone φ u (w₁ + w₂) := fun m n ↦ by
      have hinf : (w₁ ⊓ (m • u)) + (w₂ ⊓ (n • u)) ≤ (w₁ + w₂) ⊓ ((m + n) • u) := by
        refine le_inf (add_le_add inf_le_left inf_le_left) ?_
        rw [add_nsmul]
        exact add_le_add inf_le_right inf_le_right
      have hle := hmono hinf
      rw [map_add] at hle
      exact hle.trans (le_csSup (bandRestrSet_bddAbove hφ u (w₁ + w₂)) ⟨m + n, rfl⟩)
    have hstep1 : ∀ m : ℕ,
        OrderedDual.ofOrderedDual φ (w₁ ⊓ (m • u)) ≤
          bandRestrCone φ u (w₁ + w₂) - bandRestrCone φ u w₂ := fun m ↦ by
      have h2 : bandRestrCone φ u w₂ ≤
          bandRestrCone φ u (w₁ + w₂) - OrderedDual.ofOrderedDual φ (w₁ ⊓ (m • u)) := by
        refine csSup_le (bandRestrSet_nonempty φ u w₂) ?_
        rintro _ ⟨n, rfl⟩
        linarith [hpair m n]
      linarith
    have hstep2 : bandRestrCone φ u w₁ ≤
        bandRestrCone φ u (w₁ + w₂) - bandRestrCone φ u w₂ := by
      refine csSup_le (bandRestrSet_nonempty φ u w₁) ?_
      rintro _ ⟨m, rfl⟩
      exact hstep1 m
    linarith

private theorem bandRestrCone_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {φ : OrderedDual E} (hφ : 0 ≤ φ)
    {u : E} (hu : 0 ≤ u) {c : ℝ} (hc : 0 < c) {w : E} :
    bandRestrCone φ u (c • w) ≤ c * bandRestrCone φ u w := by
  have hmono : Monotone (OrderedDual.ofOrderedDual φ) := fun a b hab ↦ by
    have hsub := OrderedDual.nonneg_iff.mp hφ _ (sub_nonneg.mpr hab)
    rw [map_sub] at hsub
    linarith
  refine csSup_le (bandRestrSet_nonempty φ u (c • w)) ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (c⁻¹ * (n : ℝ))
  have hscale : (c • w) ⊓ (n • u) ≤ c • (w ⊓ (k • u)) := by
    have h1 : c • (w ⊓ (k • u)) = (c • w) ⊓ (c • (k • u)) :=
      (OrderIso.smulRight (β := E) hc).map_inf w (k • u)
    rw [h1]
    refine inf_le_inf_left (c • w) ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ n u, ← Nat.cast_smul_eq_nsmul ℝ k u, smul_smul]
    have hnk : (n : ℝ) ≤ c * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk hc.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact smul_le_smul_of_nonneg_right hnk hu
  have hle := hmono hscale
  rw [map_smul, smul_eq_mul] at hle
  exact hle.trans <| mul_le_mul_of_nonneg_left
    (le_csSup (bandRestrSet_bddAbove hφ u w) ⟨k, rfl⟩) hc.le

private theorem bandRestrCone_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {φ : OrderedDual E} (hφ : 0 ≤ φ)
    {u : E} (hu : 0 ≤ u) {c : ℝ} (hc : 0 ≤ c) {w : E} :
    bandRestrCone φ u (c • w) = c * bandRestrCone φ u w := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [zero_smul, zero_mul]
    exact le_antisymm ((bandRestrCone_le hφ u 0).trans_eq (map_zero _))
      (bandRestrCone_nonneg hφ u le_rfl)
  · refine le_antisymm (bandRestrCone_smul_le hφ hu hcpos) ?_
    have hinv := bandRestrCone_smul_le (w := c • w) hφ hu (inv_pos.mpr hcpos)
    rw [inv_smul_smul₀ hcpos.ne'] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hcpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul

/-- Principal band restriction of a positive dual functional `φ : OrderedDual E` onto the band
generated by `u ≥ 0`: satisfies `0 ≤ φ₁ ≤ φ`, `φ₁ u = φ u`, and `φ₁ v = 0` whenever `u ⊓ v = 0`. -/
private theorem exists_band_restriction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {φ : OrderedDual E} (hφ : 0 ≤ φ) {u : E} (hu : 0 ≤ u) :
    ∃ φ₁ : OrderedDual E, 0 ≤ φ₁ ∧ φ₁ ≤ φ ∧
      OrderedDual.ofOrderedDual φ₁ u = OrderedDual.ofOrderedDual φ u ∧
      ∀ v : E, 0 ≤ v → u ⊓ v = 0 → OrderedDual.ofOrderedDual φ₁ v = 0 := by
  let L : E →ₗ[ℝ] ℝ := extendConeLinear (bandRestrCone φ u)
    (fun _ _ hw₁ hw₂ ↦ bandRestrCone_add hφ hu hw₁ hw₂)
    (fun _ hc _ _ ↦ bandRestrCone_smul hφ hu hc)
  have hL_nonneg : ∀ w : E, 0 ≤ w → L w = bandRestrCone φ u w := fun w hw ↦ by
    have h0 : bandRestrCone φ u 0 = 0 := le_antisymm
      ((bandRestrCone_le hφ u 0).trans_eq (map_zero _))
      (bandRestrCone_nonneg hφ u le_rfl)
    simp only [L, extendConeLinear, LinearMap.coe_mk, AddHom.coe_mk,
      posPart_eq_self.mpr hw, negPart_eq_zero.mpr hw, h0, sub_zero]
  have hbound : ∀ x : E, ‖L x‖ ≤ ‖φ‖ * ‖x‖ := fun x ↦ by
    rw [Real.norm_eq_abs]
    have hp0 : 0 ≤ bandRestrCone φ u x⁺ := bandRestrCone_nonneg hφ u (posPart_nonneg x)
    have hn0 : 0 ≤ bandRestrCone φ u x⁻ := bandRestrCone_nonneg hφ u (negPart_nonneg x)
    have hsum : bandRestrCone φ u x⁺ + bandRestrCone φ u x⁻ = bandRestrCone φ u |x| := by
      rw [← bandRestrCone_add hφ hu (posPart_nonneg x) (negPart_nonneg x), posPart_add_negPart]
    calc |bandRestrCone φ u x⁺ - bandRestrCone φ u x⁻|
        ≤ |bandRestrCone φ u x⁺| + |bandRestrCone φ u x⁻| := abs_sub _ _
      _ = bandRestrCone φ u x⁺ + bandRestrCone φ u x⁻ := by
          rw [abs_of_nonneg hp0, abs_of_nonneg hn0]
      _ = bandRestrCone φ u |x| := hsum
      _ ≤ OrderedDual.ofOrderedDual φ |x| := bandRestrCone_le hφ u |x|
      _ ≤ ‖OrderedDual.ofOrderedDual φ |x|‖ := Real.le_norm_self _
      _ ≤ ‖OrderedDual.ofOrderedDual φ‖ * ‖|x|‖ := (OrderedDual.ofOrderedDual φ).le_opNorm |x|
      _ = ‖φ‖ * ‖x‖ := by rw [OrderedDual.norm_ofOrderedDual, norm_abs_eq_norm]
  let φ₁ : OrderedDual E := OrderedDual.toOrderedDual (L.mkContinuous ‖φ‖ hbound)
  refine ⟨φ₁, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [OrderedDual.ofOrderedDual_toOrderedDual, LinearMap.mkContinuous_apply, hL_nonneg w hw]
    exact bandRestrCone_nonneg hφ u hw
  · intro w hw
    rw [OrderedDual.ofOrderedDual_toOrderedDual, LinearMap.mkContinuous_apply, hL_nonneg w hw]
    exact bandRestrCone_le hφ u w
  · rw [OrderedDual.ofOrderedDual_toOrderedDual, LinearMap.mkContinuous_apply, hL_nonneg u hu]
    refine le_antisymm (bandRestrCone_le hφ u u) ?_
    calc OrderedDual.ofOrderedDual φ u = OrderedDual.ofOrderedDual φ (u ⊓ (1 • u)) := by simp
      _ ≤ bandRestrCone φ u u := le_csSup (bandRestrSet_bddAbove hφ u u) ⟨1, rfl⟩
  · intro v hv huv
    rw [OrderedDual.ofOrderedDual_toOrderedDual, LinearMap.mkContinuous_apply, hL_nonneg v hv]
    refine le_antisymm ?_ (bandRestrCone_nonneg hφ u hv)
    refine csSup_le (bandRestrSet_nonempty φ u v) ?_
    rintro _ ⟨n, rfl⟩
    rw [inf_nsmul_eq_zero hu hv huv n, map_zero]

end DualHelpers

/-! ### Bidirectional Kakutani AM–AL Banach Lattice Duality -/

section KakutaniDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- **Bidirectional Kakutani `AM`–`AL` duality (Part I)**: a real Banach lattice `E` is an
`AM`-Banach lattice if and only if its ordered dual `OrderedDual E` is an `AL`-Banach lattice. -/
theorem isAMBanachLattice_iff_dual_isAL :
    IsAMBanachLattice E ↔ IsALBanachLattice (OrderedDual E) := by
  constructor
  · intro hAM
    have := hAM.hasAMNorm
    refine ⟨inferInstance, inferInstance, ⟨fun φ ψ hφ hψ ↦ ?_⟩⟩
    change ‖OrderedDual.ofOrderedDual (φ + ψ)‖ =
      ‖OrderedDual.ofOrderedDual φ‖ + ‖OrderedDual.ofOrderedDual ψ‖
    rw [map_add]
    exact StrongDual.norm_add_eq_add_of_hasAMNorm
      (OrderedDual.ofOrderedDual φ) (OrderedDual.ofOrderedDual ψ)
      (fun _ hx ↦ OrderedDual.nonneg_iff.mp hφ _ hx)
      (fun _ hx ↦ OrderedDual.nonneg_iff.mp hψ _ hx)
  · intro hAL
    have := hAL.hasALNorm
    refine ⟨inferInstance, inferInstance, ⟨fun x y hx hy ↦ ?_⟩⟩
    refine le_antisymm ?_ (max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right))
    obtain ⟨φ, hφ0, hφ1, hφxy⟩ := exists_nonneg_norming_dual (hx.trans (le_sup_left : x ≤ x ⊔ y))
    let u₁ : E := (x - y)⁺
    let u₂ : E := (y - x)⁺
    have hu₁0 : 0 ≤ u₁ := posPart_nonneg _
    have hu₂0 : 0 ≤ u₂ := posPart_nonneg _
    have hu₁₂ : u₁ ⊓ u₂ = 0 := by
      have hneg : u₂ = (x - y)⁻ := by
        dsimp [u₂]
        rw [← neg_sub x y, posPart_neg]
      rw [hneg]
      exact posPart_inf_negPart_eq_zero (x - y)
    have hx_decomp : x = x ⊓ y + u₁ := by
      have hsub : x - (x ⊓ y) = u₁ := by
        dsimp [u₁]
        rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg, sup_comm]
        rfl
      rw [← hsub, add_sub_cancel]
    have hy_decomp : y = x ⊓ y + u₂ := by
      have hsub : y - (x ⊓ y) = u₂ := by
        dsimp [u₂]
        rw [inf_comm, sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg, sup_comm]
        rfl
      rw [← hsub, add_sub_cancel]
    have hsup_decomp : x ⊔ y = x ⊓ y + u₁ + u₂ := by
      have hcancel : x ⊓ y + (x ⊔ y) = x ⊓ y + (x ⊓ y + u₁ + u₂) := by
        calc x ⊓ y + (x ⊔ y) = x + y := inf_add_sup x y
          _ = (x ⊓ y + u₁) + (x ⊓ y + u₂) := congrArg₂ (· + ·) hx_decomp hy_decomp
          _ = x ⊓ y + (x ⊓ y + u₁ + u₂) := by abel
      exact add_left_cancel hcancel
    obtain ⟨φ₁, hφ₁0, hφ₁le, hφ₁u₁, hφ₁disj⟩ := exists_band_restriction hφ0 hu₁0
    let φ₂ : OrderedDual E := φ - φ₁
    have hφ₂0 : 0 ≤ φ₂ := sub_nonneg.mpr hφ₁le
    have hφ₁u₂ : OrderedDual.ofOrderedDual φ₁ u₂ = 0 := hφ₁disj u₂ hu₂0 hu₁₂
    have hφ₂u₁ : OrderedDual.ofOrderedDual φ₂ u₁ = 0 := by
      dsimp [φ₂]; rw [map_sub, sub_apply, hφ₁u₁, sub_self]
    have hnorm_sum : ‖φ₁‖ + ‖φ₂‖ ≤ 1 := by
      rw [← HasALNorm.norm_add_eq_add hφ₁0 hφ₂0, show φ₁ + φ₂ = φ by dsimp [φ₂]; abel]
      exact hφ1
    have hφ_eq : OrderedDual.ofOrderedDual φ (x ⊔ y) =
        OrderedDual.ofOrderedDual φ₁ x + OrderedDual.ofOrderedDual φ₂ y := by
      have hadd_φ : OrderedDual.ofOrderedDual φ =
          OrderedDual.ofOrderedDual φ₁ + OrderedDual.ofOrderedDual φ₂ := by
        rw [← map_add, show φ₁ + φ₂ = φ by dsimp [φ₂]; abel]
      have h1 : OrderedDual.ofOrderedDual φ₁ (x ⊓ y + u₁ + u₂) =
          OrderedDual.ofOrderedDual φ₁ x := by
        rw [map_add, hφ₁u₂, add_zero, ← hx_decomp]
      have h2 : OrderedDual.ofOrderedDual φ₂ (x ⊓ y + u₁ + u₂) =
          OrderedDual.ofOrderedDual φ₂ y := by
        rw [map_add, map_add, hφ₂u₁, add_zero, ← map_add, ← hy_decomp]
      rw [hsup_decomp, hadd_φ, add_apply, h1, h2]
    have hbound1 : OrderedDual.ofOrderedDual φ₁ x ≤ ‖φ₁‖ * ‖x‖ :=
      (Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual φ₁).le_opNorm x)
    have hbound2 : OrderedDual.ofOrderedDual φ₂ y ≤ ‖φ₂‖ * ‖y‖ :=
      (Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual φ₂).le_opNorm y)
    calc ‖x ⊔ y‖ = OrderedDual.ofOrderedDual φ (x ⊔ y) := hφxy.symm
      _ = OrderedDual.ofOrderedDual φ₁ x + OrderedDual.ofOrderedDual φ₂ y := hφ_eq
      _ ≤ ‖φ₁‖ * ‖x‖ + ‖φ₂‖ * ‖y‖ := add_le_add hbound1 hbound2
      _ ≤ ‖φ₁‖ * max ‖x‖ ‖y‖ + ‖φ₂‖ * max ‖x‖ ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
      _ = (‖φ₁‖ + ‖φ₂‖) * max ‖x‖ ‖y‖ := by ring
      _ ≤ 1 * max ‖x‖ ‖y‖ :=
        mul_le_mul_of_nonneg_right hnorm_sum (le_max_of_le_left (norm_nonneg x))
      _ = max ‖x‖ ‖y‖ := one_mul _

/-- **Bidirectional Kakutani `AM`–`AL` duality (Part II)**: a real Banach lattice `E` is an
`AL`-Banach lattice if and only if `OrderedDual E` is an `AM`-Banach lattice possessing a unit-norm
strong order unit `e` generating the dual norm gauge. -/
theorem isALBanachLattice_iff_dual_isAM_with_strongOrderUnit :
    IsALBanachLattice E ↔
      IsAMBanachLattice (OrderedDual E) ∧
        ∃ e : OrderedDual E, Order.IsStrongOrderUnit e ∧ ‖e‖ ≤ 1 ∧
          ∀ φ : OrderedDual E, |φ| ≤ ‖φ‖ • e ∧
            (∀ r : ℝ, 0 ≤ r → |φ| ≤ r • e → ‖φ‖ ≤ r) := by
  constructor
  · intro hAL
    have := hAL.hasALNorm
    refine ⟨⟨inferInstance, inferInstance, ⟨fun φ ψ hφ hψ ↦ ?_⟩⟩, ?_⟩
    · rw [OrderedDual.sup_eq_rieszKantorovichSup hφ hψ, OrderedDual.norm_toOrderedDual]
      exact StrongDual.norm_rieszKantorovichSup_eq_max_of_hasALNorm
        (OrderedDual.ofOrderedDual φ) (OrderedDual.ofOrderedDual ψ)
        (fun _ hx ↦ OrderedDual.nonneg_iff.mp hφ _ hx)
        (fun _ hx ↦ OrderedDual.nonneg_iff.mp hψ _ hx)
    · let e : OrderedDual E := OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := E))
      have he0 : 0 ≤ e := fun x hx ↦ by
        rw [OrderedDual.ofOrderedDual_toOrderedDual]
        exact NormedSpace.alNormFunctional_nonneg_of_nonneg hx
      have he1 : ‖e‖ ≤ 1 := NormedSpace.norm_alNormFunctional_le_one
      have habs_le : ∀ φ : OrderedDual E, |φ| ≤ ‖φ‖ • e := fun φ x hx ↦ by
        simp only [e, map_smul, OrderedDual.ofOrderedDual_toOrderedDual,
          smul_apply, smul_eq_mul,
          NormedSpace.alNormFunctional_apply_of_nonneg hx]
        exact OrderedDual.abs_apply_le_norm_mul φ hx
      have hunit : Order.IsStrongOrderUnit e := by
        rw [Order.isStrongOrderUnit_iff]
        refine ⟨he0, fun φ ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_ge ‖φ‖
        refine ⟨n, (habs_le φ).trans ?_⟩
        rw [← Nat.cast_smul_eq_nsmul ℝ n e]
        exact smul_le_smul_of_nonneg_right hn he0
      refine ⟨e, hunit, he1, fun φ ↦ ⟨habs_le φ, fun r hr hle ↦ ?_⟩⟩
      calc ‖φ‖ = ‖|φ|‖ := (norm_abs_eq_norm φ).symm
        _ ≤ ‖r • e‖ := norm_le_norm_of_nonneg_of_le (abs_nonneg φ) hle
        _ = |r| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = r * ‖e‖ := by rw [abs_of_nonneg hr]
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left he1 hr
        _ = r := mul_one r
  · rintro ⟨hAM, -⟩
    have := hAM.hasAMNorm
    refine ⟨inferInstance, inferInstance, ⟨fun x y hx hy ↦ ?_⟩⟩
    refine le_antisymm (norm_add_le x y) ?_
    obtain ⟨φ, hφ0, hφ1, hφx⟩ := exists_nonneg_norming_dual hx
    obtain ⟨ψ, hψ0, hψ1, hψy⟩ := exists_nonneg_norming_dual hy
    let χ : OrderedDual E := φ ⊔ ψ
    have hχ1 : ‖χ‖ ≤ 1 := by
      dsimp [χ]
      rw [HasAMNorm.norm_sup_eq_max hφ0 hψ0]
      exact max_le hφ1 hψ1
    have h1 : OrderedDual.ofOrderedDual φ x ≤ OrderedDual.ofOrderedDual χ x :=
      (le_sup_left : φ ≤ χ) x hx
    have h2 : OrderedDual.ofOrderedDual ψ y ≤ OrderedDual.ofOrderedDual χ y :=
      (le_sup_right : ψ ≤ χ) y hy
    calc ‖x‖ + ‖y‖ = OrderedDual.ofOrderedDual φ x + OrderedDual.ofOrderedDual ψ y := by
          rw [hφx, hψy]
      _ ≤ OrderedDual.ofOrderedDual χ x + OrderedDual.ofOrderedDual χ y := add_le_add h1 h2
      _ = OrderedDual.ofOrderedDual χ (x + y) := (map_add _ x y).symm
      _ ≤ ‖OrderedDual.ofOrderedDual χ (x + y)‖ := Real.le_norm_self _
      _ ≤ ‖OrderedDual.ofOrderedDual χ‖ * ‖x + y‖ := (OrderedDual.ofOrderedDual χ).le_opNorm _
      _ = ‖χ‖ * ‖x + y‖ := rfl
      _ ≤ 1 * ‖x + y‖ := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
      _ = ‖x + y‖ := one_mul _

/-- **Kakutani `AM`–`AL` Banach-lattice duality**: combines both bidirectional equivalences
between `AM`-spaces, `AL`-spaces, and `AM`-spaces with a canonical unit-norm strong order unit on
`OrderedDual E`. -/
theorem amDual_isAL_and_alDual_isAM :
    (IsAMBanachLattice E ↔ IsALBanachLattice (OrderedDual E)) ∧
      (IsALBanachLattice E ↔
        IsAMBanachLattice (OrderedDual E) ∧
          ∃ e : OrderedDual E, Order.IsStrongOrderUnit e ∧ ‖e‖ ≤ 1 ∧
            ∀ φ : OrderedDual E, |φ| ≤ ‖φ‖ • e ∧
              (∀ r : ℝ, 0 ≤ r → |φ| ≤ r • e → ‖φ‖ ≤ r)) :=
  ⟨isAMBanachLattice_iff_dual_isAL, isALBanachLattice_iff_dual_isAM_with_strongOrderUnit⟩

end KakutaniDuality

/-! ### AL-Space Order Continuity and Meyer–Nieberg's Disjointness Theorem -/

section OrderContinuityAndMeyerNieberg

/-- A seminormed partially ordered group `E` is a *Kantorovich–Banach (`KB`-) space* if every
nonempty upward-directed norm-bounded subset of the positive cone `{x : E | 0 ≤ x}` converges in
norm along its upward order filter `atTop`. -/
@[expose]
def IsKantorovichBanach (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] : Prop :=
  ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
    DirectedOn (· ≤ ·) S → Bornology.IsBounded S →
      ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u)

/-- Definitional unfolding lemma for `IsKantorovichBanach`. -/
theorem isKantorovichBanach_def (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    IsKantorovichBanach E =
      (∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
        DirectedOn (· ≤ ·) S → Bornology.IsBounded S →
          ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u)) := rfl

/-- Defining equivalence for `IsKantorovichBanach`. -/
@[grind =]
theorem isKantorovichBanach_iff (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    IsKantorovichBanach E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
        DirectedOn (· ≤ ·) S → Bornology.IsBounded S →
          ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u) := Iff.rfl

/-- A seminormed partially ordered group `E` has *order-continuous norm* if every nonempty
order-bounded upward-directed subset of the positive cone `{x : E | 0 ≤ x}` converges in norm
along its upward order filter `atTop`. -/
@[expose]
def IsOrderContinuousNorm (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] : Prop :=
  ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
    DirectedOn (· ≤ ·) S → BddAbove S →
      ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u)

/-- Definitional unfolding lemma for `IsOrderContinuousNorm`. -/
theorem isOrderContinuousNorm_def (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    IsOrderContinuousNorm E =
      (∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
        DirectedOn (· ≤ ·) S → BddAbove S →
          ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u)) := rfl

/-- Defining equivalence for `IsOrderContinuousNorm`. -/
@[grind =]
theorem isOrderContinuousNorm_iff (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    IsOrderContinuousNorm E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → (∀ x ∈ S, 0 ≤ x) →
        DirectedOn (· ≤ ·) S → BddAbove S →
          ∃ u : E, Tendsto (Subtype.val : S → E) atTop (𝓝 u) := Iff.rfl

private lemma isDirectedOrder_of_directedOn {α : Type*} [PartialOrder α] {S : Set α}
    (hdir : DirectedOn (· ≤ ·) S) : IsDirectedOrder S where
  directed a b := by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hcS⟩, hac, hbc⟩

private lemma tendsto_nat_of_tendsto_range_val {E : Type*} [TopologicalSpace E] [PartialOrder E]
    {x : ℕ → E} {u : E} (hx : Monotone x)
    (hlim : Tendsto (Subtype.val : range x → E) atTop (𝓝 u)) :
    Tendsto x atTop (𝓝 u) := by
  have hcomp : Tendsto (fun n : ℕ ↦ (⟨x n, mem_range_self n⟩ : range x)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun ⟨y, m, hm⟩ ↦ ⟨m, fun n hn ↦ by
      change y ≤ x n
      exact hm ▸ hx hn⟩
  exact hlim.comp hcomp

private lemma exists_monotone_seq_not_cauchy_of_not_cauchy {E : Type*} [NormedAddCommGroup E]
    [PartialOrder E] {S : Set E} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S)
    (hnc : ¬ Cauchy (Filter.map (Subtype.val : S → E) atTop)) :
    ∃ x : ℕ → E, (∀ n, x n ∈ S) ∧ Monotone x ∧
      ∃ ε > 0, ∀ n, ε ≤ ‖x (n + 1) - x n‖ := by
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
  have hnot_eps : ∃ ε > 0, ∀ a : S, ∃ b ≥ a, ∃ c ≥ a, ε ≤ ‖(b : E) - (c : E)‖ := by
    by_contra hall
    push Not at hall
    apply hnc
    refine cauchy_map_iff'.mpr ?_
    rw [Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    obtain ⟨a, ha⟩ := hall ε hε
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (Filter.eventually_ge_atTop a) (Filter.eventually_ge_atTop a)) ?_
    rintro ⟨b, c⟩ ⟨hb, hc⟩
    simpa [dist_eq_norm] using ha b hb c hc
  obtain ⟨ε, hε, hjump⟩ := hnot_eps
  have hstep : ∀ a ∈ S, ∃ b ∈ S, a ≤ b ∧ ε / 2 ≤ ‖b - a‖ := fun a ha ↦ by
    obtain ⟨⟨x, hxS⟩, hax, ⟨y, hyS⟩, hay, hxy⟩ := hjump ⟨a, ha⟩
    change a ≤ x at hax
    change a ≤ y at hay
    have htri : ε ≤ ‖x - a‖ + ‖y - a‖ := calc
      ε ≤ ‖x - y‖ := hxy
      _ = ‖(x - a) - (y - a)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - a‖ + ‖y - a‖ := norm_sub_le _ _
    by_cases hx_big : ε / 2 ≤ ‖x - a‖
    · exact ⟨x, hxS, hax, hx_big⟩
    · exact ⟨y, hyS, hay, by linarith⟩
  choose nxt hnxtS hnxt_le hnxt_norm using hstep
  obtain ⟨x₀, hx₀S⟩ := hne
  let seq : ℕ → S := Nat.rec ⟨x₀, hx₀S⟩ fun _ prev ↦ ⟨nxt prev.1 prev.2, hnxtS prev.1 prev.2⟩
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2, monotone_nat_of_le_succ fun n ↦ hnxt_le _ _,
    ε / 2, half_pos hε, fun n ↦ hnxt_norm _ _⟩

private theorem isKantorovichBanach_of_forall_monotone_norm_bdd {E : Type*} [NormedAddCommGroup E]
    [PartialOrder E] [CompleteSpace E]
    (hseq : ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (range x) →
      ∃ u : E, Tendsto x atTop (𝓝 u)) : IsKantorovichBanach E := by
  intro S hne hnonneg hdir hbdd
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
  suffices hcauchy : Cauchy (Filter.map (Subtype.val : S → E) atTop) from
    CompleteSpace.complete hcauchy
  by_contra hnc
  obtain ⟨x, hxS, hx_mono, ε, hε, hjump⟩ := exists_monotone_seq_not_cauchy_of_not_cauchy
    hne hdir hnc
  have hx_bdd : Bornology.IsBounded (range x) := hbdd.subset (range_subset_iff.mpr hxS)
  obtain ⟨u, hu⟩ := hseq x hx_mono (fun n ↦ hnonneg (x n) (hxS n)) hx_bdd
  have hdiff : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    have hsub := (hu.comp (tendsto_add_atTop_nat 1)).sub hu
    simpa [sub_self] using hsub.norm
  have hge : ε ≤ 0 := ge_of_tendsto' hdiff hjump
  linarith

private theorem isOrderContinuousNorm_of_forall_monotone_bddAbove {E : Type*}
    [NormedAddCommGroup E] [PartialOrder E] [CompleteSpace E]
    (hseq : ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → BddAbove (range x) →
      ∃ u : E, Tendsto x atTop (𝓝 u)) : IsOrderContinuousNorm E := by
  intro S hne hnonneg hdir hbdd
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn hdir
  suffices hcauchy : Cauchy (Filter.map (Subtype.val : S → E) atTop) from
    CompleteSpace.complete hcauchy
  by_contra hnc
  obtain ⟨x, hxS, hx_mono, ε, hε, hjump⟩ := exists_monotone_seq_not_cauchy_of_not_cauchy
    hne hdir hnc
  have hx_bdd : BddAbove (range x) := hbdd.mono (range_subset_iff.mpr hxS)
  obtain ⟨u, hu⟩ := hseq x hx_mono (fun n ↦ hnonneg (x n) (hxS n)) hx_bdd
  have hdiff : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    have hsub := (hu.comp (tendsto_add_atTop_nat 1)).sub hu
    simpa [sub_self] using hsub.norm
  have hge : ε ≤ 0 := ge_of_tendsto' hdiff hjump
  linarith

private theorem tendsto_of_monotone_bddAbove_of_isOrderContinuousNorm {E : Type*}
    [NormedAddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    (hOC : IsOrderContinuousNorm E) {x : ℕ → E}
    (hx_mono : Monotone x) (hx_bdd : BddAbove (range x)) :
    ∃ u : E, Tendsto x atTop (𝓝 u) := by
  let y : ℕ → E := fun n ↦ x n - x 0
  have hy_mono : Monotone y := fun _ _ h ↦ sub_le_sub_right (hx_mono h) (x 0)
  have hy_nonneg : ∀ z ∈ range y, 0 ≤ z := by
    rintro _ ⟨n, rfl⟩
    exact sub_nonneg.mpr (hx_mono (Nat.zero_le n))
  have hy_dir : DirectedOn (· ≤ ·) (range y) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨y (max m n), ⟨max m n, rfl⟩, hy_mono (le_max_left m n), hy_mono (le_max_right m n)⟩
  have hy_bdd : BddAbove (range y) := by
    obtain ⟨b, hb⟩ := hx_bdd
    exact ⟨b - x 0, by rintro _ ⟨n, rfl⟩; exact sub_le_sub_right (hb ⟨n, rfl⟩) (x 0)⟩
  obtain ⟨v, hv⟩ := hOC (range_nonempty y) hy_nonneg hy_dir hy_bdd
  refine ⟨v + x 0, ?_⟩
  have hy_lim : Tendsto y atTop (𝓝 v) := tendsto_nat_of_tendsto_range_val hy_mono hv
  simpa [y, sub_add_cancel] using hy_lim.add_const (x 0)

/-- Every KB-space normed lattice with solid norm has order-continuous norm. -/
theorem IsKantorovichBanach.isOrderContinuousNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] (hKB : IsKantorovichBanach E) :
    IsOrderContinuousNorm E := fun S hne hnonneg hdir hbdd ↦ by
  obtain ⟨b, hb⟩ := hbdd
  have hnorm_bdd : Bornology.IsBounded S :=
    isBounded_iff_forall_norm_le.mpr
      ⟨‖b‖, fun x hx ↦ norm_le_norm_of_nonneg_of_le (hnonneg x hx) (hb hx)⟩
  exact hKB hne hnonneg hdir hnorm_bdd

/-- Every `AL`-Banach lattice is a Kantorovich–Banach (`KB`-) space. -/
theorem IsALBanachLattice.isKantorovichBanach {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E]
    (h : IsALBanachLattice E) : IsKantorovichBanach E := by
  have := h.completeSpace
  have := h.hasSolidNorm
  refine isKantorovichBanach_of_forall_monotone_norm_bdd fun x hx_mono hx0 hx_bdd ↦ ?_
  have hr_mono : Monotone (fun n ↦ ‖x n‖) := fun m n hmn ↦
    norm_le_norm_of_nonneg_of_le (hx0 m) (hx_mono hmn)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hr_bdd : BddAbove (range (fun n ↦ ‖x n‖)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC (x n) ⟨n, rfl⟩
  have hr_cauchy : CauchySeq (fun n ↦ ‖x n‖) :=
    (tendsto_atTop_ciSup hr_mono hr_bdd).cauchySeq
  have hdist : ∀ m n : ℕ, dist (x m) (x n) = dist ‖x m‖ ‖x n‖ := fun m n ↦ by
    rcases le_total m n with hmn | hnm
    · rw [dist_eq_norm, norm_sub_rev, h.norm_sub_eq_sub (hx0 m) (hx_mono hmn),
        Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hr_mono hmn))]
    · rw [dist_eq_norm, h.norm_sub_eq_sub (hx0 n) (hx_mono hnm),
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hr_mono hnm))]
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff] at hr_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hr_cauchy ε hε
    exact ⟨N, fun m hm n hn ↦ hdist m n ▸ hN m hm n hn⟩
  exact cauchySeq_tendsto_of_complete hx_cauchy

/-- Every `AL`-Banach lattice has order-continuous norm. -/
theorem IsALBanachLattice.isOrderContinuousNorm {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E]
    (h : IsALBanachLattice E) : IsOrderContinuousNorm E := by
  have := h.hasSolidNorm
  exact h.isKantorovichBanach.isOrderContinuousNorm

section MeyerNiebergHelpers

/-- Distributive-lattice telescoping bound: if `c ≤ a 0`, `c ≤ b' M`, and
`c ≤ b' j ⊔ a (j + 1)` for all `j < M`, then `c ≤ ⨆_{j ≤ M} (a j ⊓ b' j)`. -/
private theorem le_sup'_inf_of_chain {α : Type*} [Lattice α]
    (hinf_sup : ∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))
    (a b' : ℕ → α) (M : ℕ) :
    ∀ c : α, c ≤ a 0 → c ≤ b' M → (∀ j < M, c ≤ b' j ⊔ a (j + 1)) →
      c ≤ (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ a j ⊓ b' j) := by
  induction M with
  | zero =>
    intro c hc0 hcb _
    simpa using le_inf hc0 hcb
  | succ M ih =>
    intro c hc0 hcb hstep
    have hleft : c ⊓ b' M ≤
        (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ a j ⊓ b' j) :=
      ih (c ⊓ b' M) (inf_le_left.trans hc0) inf_le_right
        (fun j hj ↦ inf_le_left.trans (hstep j (Nat.lt_succ_of_lt hj)))
    have hright : c ⊓ a (M + 1) ≤ a (M + 1) ⊓ b' (M + 1) :=
      le_inf inf_le_right (inf_le_left.trans hcb)
    have hsplit : c = (c ⊓ b' M) ⊔ (c ⊓ a (M + 1)) := by
      rw [← hinf_sup]
      exact (inf_eq_left.mpr (hstep M (Nat.lt_succ_self M))).symm
    rw [hsplit]
    refine sup_le ?_ ?_
    · refine hleft.trans ?_
      rw [Finset.sup'_le_iff]
      intro j hj
      exact Finset.le_sup' (f := fun j ↦ a j ⊓ b' j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    · exact hright.trans (Finset.le_sup' (f := fun j ↦ a j ⊓ b' j)
        (Finset.mem_range.mpr (Nat.lt_succ_self (M + 1))))

/-- Finite supremum of nonnegative elements in an ordered abelian group is bounded above by their
finite sum. -/
private theorem finset_sup'_le_sum_of_nonneg {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E} (hf : ∀ i ∈ s, 0 ≤ f i) :
    s.sup' hs f ≤ ∑ i ∈ s, f i := by
  rw [Finset.sup'_le_iff]
  intro i hi
  exact Finset.single_le_sum hf hi

/-- Pairwise disjointness of `k ↦ (s k - t)⁺ ⊓ (t - s (k + 1))⁺` for any antitone sequence `s`. -/
private theorem pairwise_disjoint_slices {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {s : ℕ → E} (hs : Antitone s) (t : E) :
    Pairwise (fun k m ↦
      ((s k - t)⁺ ⊓ (t - s (k + 1))⁺) ⊓ ((s m - t)⁺ ⊓ (t - s (m + 1))⁺) = 0) := by
  intro k m hkm
  have hlt : ∀ {a b : ℕ}, a < b →
      ((s a - t)⁺ ⊓ (t - s (a + 1))⁺) ⊓ ((s b - t)⁺ ⊓ (t - s (b + 1))⁺) = 0 := by
    intro a b hab
    have hsm : s b ≤ s (a + 1) := hs (Nat.succ_le_of_lt hab)
    have hpos_le : (s b - t)⁺ ≤ (t - s (a + 1))⁻ := by
      rw [← posPart_neg, neg_sub]
      exact sup_le_sup_right (sub_le_sub_right hsm t) 0
    refine le_antisymm ?_
      (le_inf (le_inf (posPart_nonneg _) (posPart_nonneg _))
        (le_inf (posPart_nonneg _) (posPart_nonneg _)))
    calc ((s a - t)⁺ ⊓ (t - s (a + 1))⁺) ⊓ ((s b - t)⁺ ⊓ (t - s (b + 1))⁺)
        ≤ (t - s (a + 1))⁺ ⊓ (s b - t)⁺ := inf_le_inf inf_le_right inf_le_left
      _ ≤ (t - s (a + 1))⁺ ⊓ (t - s (a + 1))⁻ := inf_le_inf_left _ hpos_le
      _ = 0 := posPart_inf_negPart_eq_zero _
  rcases hkm.lt_or_gt with h | h
  · exact hlt h
  · rw [inf_comm]; exact hlt h

/-- From a non-Cauchy monotone sequence `x : ℕ → E` in a normed lattice, extract `ε > 0` and a
monotone subsequence `y` with `‖y (k + 1) - y k‖ ≥ ε` for all `k`. -/
private theorem exists_separated_subseq_of_not_cauchySeq {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {x : ℕ → E} (hx_mono : Monotone x) (hx_nc : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ φ : ℕ → ℕ, Monotone φ ∧ ∀ k : ℕ, ε ≤ ‖x (φ (k + 1)) - x (φ k)‖ := by
  rw [Metric.cauchySeq_iff] at hx_nc
  push Not at hx_nc
  obtain ⟨ε, hε, hstep0⟩ := hx_nc
  have hstep : ∀ N : ℕ, ∃ k ≥ N, ε ≤ ‖x k - x N‖ := fun N ↦ by
    obtain ⟨m, hm, n, hn, hdist⟩ := hstep0 N
    refine ⟨max m n, hm.trans (le_max_left m n), ?_⟩
    have hmn_le : x (max m n) - x (min m n) ≤ x (max m n) - x N :=
      sub_le_sub_left (hx_mono (le_min hm hn)) _
    have hmn_nonneg : 0 ≤ x (max m n) - x (min m n) :=
      sub_nonneg.mpr (hx_mono (min_le_max))
    have hdist_eq : dist (x m) (x n) = ‖x (max m n) - x (min m n)‖ := by
      rcases le_total m n with h | h
      · rw [max_eq_right h, min_eq_left h, dist_eq_norm, norm_sub_rev]
      · rw [max_eq_left h, min_eq_right h, dist_eq_norm]
    rw [hdist_eq] at hdist
    exact hdist.trans (norm_le_norm_of_nonneg_of_le hmn_nonneg hmn_le)
  choose next hnext_ge hnext_norm using hstep
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  have hφ_step : ∀ k, φ k ≤ φ (k + 1) := fun k ↦ hnext_ge (φ k)
  exact ⟨ε, hε, φ, monotone_nat_of_le_succ hφ_step, fun k ↦ hnext_norm (φ k)⟩

/-- Finite sums of null real sequences converge to `0`. -/
private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert hat] using h1.add h2

end MeyerNiebergHelpers

/-- **Meyer–Nieberg's criterion for order-continuous norms**: a real Banach lattice `E` has
order-continuous norm if and only if every pairwise disjoint, order-bounded sequence of nonnegative
elements converges to `0` in norm. -/
theorem orderContinuousNorm_iff_disjointOrderBddZero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] :
    IsOrderContinuousNorm E ↔
      ∀ u : ℕ → E, (∀ n, 0 ≤ u n) → Pairwise (fun i j ↦ u i ⊓ u j = 0) →
        BddAbove (range u) → Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
  constructor
  · intro hOC u hu0 hdisj hbdd
    obtain ⟨b, hb⟩ := hbdd
    have hb_ge : ∀ n : ℕ, u n ≤ b := fun n ↦ hb ⟨n, rfl⟩
    have hb0 : 0 ≤ b := (hu0 0).trans (hb_ge 0)
    let S : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, u k
    have hS_disj : ∀ n : ℕ, S n ⊓ u n = 0 := fun n ↦ by
      refine le_antisymm ?_ (le_inf (Finset.sum_nonneg fun k _ ↦ hu0 k) (hu0 n))
      have hle : ∀ m : ℕ, m ≤ n → (∑ k ∈ Finset.range m, u k) ⊓ u n ≤ 0 := fun m ↦ by
        induction m with
        | zero =>
          intro _
          simp only [Finset.range_zero, Finset.sum_empty]
          exact inf_le_left
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ]
          have hsum0 : 0 ≤ ∑ k ∈ Finset.range m, u k := Finset.sum_nonneg fun k _ ↦ hu0 k
          have h1 := add_inf_le_inf_add_inf hsum0 (hu0 m) (hu0 n)
          have h2 : u m ⊓ u n = 0 := hdisj (Nat.ne_of_lt hm)
          rw [h2, add_zero] at h1
          exact h1.trans (ih (Nat.le_of_succ_le hm))
      exact hle n le_rfl
    have hS_le : ∀ n : ℕ, S n ≤ b := fun n ↦ by
      induction n with
      | zero => simpa [S] using hb0
      | succ n ih =>
        have hsum_sup : S n + u n = S n ⊔ u n := by
          have h := inf_add_sup (S n) (u n)
          rw [hS_disj n, zero_add] at h
          exact h.symm
        change ∑ k ∈ Finset.range (n + 1), u k ≤ b
        rw [Finset.sum_range_succ, show ∑ k ∈ Finset.range n, u k = S n from rfl, hsum_sup]
        exact sup_le ih (hb_ge n)
    have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
      change S n ≤ ∑ k ∈ Finset.range (n + 1), u k
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (hu0 n)
    have hS_bdd : BddAbove (range S) := ⟨b, by rintro _ ⟨n, rfl⟩; exact hS_le n⟩
    obtain ⟨L, hL⟩ := tendsto_of_monotone_bddAbove_of_isOrderContinuousNorm hOC hS_mono hS_bdd
    have hu_eq : ∀ n : ℕ, u n = S (n + 1) - S n := fun n ↦ by
      dsimp [S]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have htend : Tendsto u atTop (𝓝 0) := by
      have hsub := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
      rw [sub_self] at hsub
      exact hsub.congr (fun n ↦ (hu_eq n).symm)
    simpa [norm_zero] using htend.norm
  · intro hdisj_zero
    refine isOrderContinuousNorm_of_forall_monotone_bddAbove fun x hx_mono hx0 hx_bdd ↦ ?_
    by_contra hnc_tend
    have hx_nc : ¬ CauchySeq x := fun hc ↦ hnc_tend (cauchySeq_tendsto_of_complete hc)
    obtain ⟨ε, hε, φ, hφ_mono, hφ_sep⟩ :=
      exists_separated_subseq_of_not_cauchySeq hx_mono hx_nc
    obtain ⟨b, hb⟩ := hx_bdd
    have hy_le : ∀ k : ℕ, x (φ k) ≤ b := fun k ↦ hb ⟨φ k, rfl⟩
    have hb0 : 0 ≤ b := (hx0 (φ 0)).trans (hy_le 0)
    let s : ℕ → E := fun k ↦ b - x (φ k)
    have hs_anti : Antitone s := fun k m hkm ↦
      sub_le_sub_left (hx_mono (hφ_mono hkm)) b
    have hs0 : ∀ k, 0 ≤ s k := fun k ↦ sub_nonneg.mpr (hy_le k)
    have hs_le : ∀ k, s k ≤ b := fun k ↦ sub_le_self b (hx0 (φ k))
    have hs_sep : ∀ k, ε ≤ ‖s k - s (k + 1)‖ := fun k ↦ by
      have heq : s k - s (k + 1) = x (φ (k + 1)) - x (φ k) := by dsimp [s]; abel
      rw [heq]; exact hφ_sep k
    obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * ‖b‖ / ε)
    let M : ℕ := max 1 M0
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M0))
    have hM_bound : (1 / (2 * (M : ℝ))) * ‖b‖ < ε / 4 := by
      have hM_gt : 2 * ‖b‖ / ε < (M : ℝ) := hM0.trans_le (by exact_mod_cast le_max_right 1 M0)
      have h1 : 2 * ‖b‖ < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
      rw [one_div, inv_mul_eq_div]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    let t : ℕ → E := fun j ↦ ((j : ℝ) / (M : ℝ)) • b
    let v : ℕ → ℕ → E := fun k j ↦ (s k - t j)⁺ ⊓ (t j - s (k + 1))⁺
    have hv_zero : ∀ j : ℕ, Tendsto (fun k ↦ ‖v k j‖) atTop (𝓝 0) := fun j ↦ by
      refine hdisj_zero (fun k ↦ v k j)
        (fun k ↦ le_inf (posPart_nonneg _) (posPart_nonneg _))
        (pairwise_disjoint_slices hs_anti (t j)) ⟨b, ?_⟩
      rintro _ ⟨k, rfl⟩
      have ht0 : 0 ≤ t j := smul_nonneg (by positivity) hb0
      exact inf_le_left.trans <| (sup_le (sub_le_self (s k) ht0) (hs0 k)).trans (hs_le k)
    have hsum_zero : Tendsto (fun k ↦ ∑ j ∈ Finset.range (M + 1), ‖v k j‖) atTop (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.range (M + 1)) (fun j k ↦ ‖v k j‖) fun j _ ↦ hv_zero j
    have hinf_sup : ∀ x y z : E, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
      @inf_sup_left E (AddCommGroup.toDistribLattice E)
    have hkey_le : ∀ k : ℕ,
        ε / 2 ≤ (1 / (2 * (M : ℝ))) * ‖b‖ + ∑ j ∈ Finset.range (M + 1), ‖v k j‖ := fun k ↦ by
      let c : E := (1 / 2 : ℝ) • (s k - s (k + 1)) - (1 / (2 * (M : ℝ))) • b
      have hdiff0 : 0 ≤ s k - s (k + 1) := sub_nonneg.mpr (hs_anti (Nat.le_succ k))
      have hc_a0 : c ≤ (s k - t 0)⁺ := by
        have ht0 : t 0 = 0 := by simp [t]
        rw [ht0, sub_zero, posPart_eq_self.mpr (hs0 k)]
        have h1 : (1 / 2 : ℝ) • (s k - s (k + 1)) ≤ s k := by
          calc (1 / 2 : ℝ) • (s k - s (k + 1))
              ≤ (1 / 2 : ℝ) • s k := smul_le_smul_of_nonneg_left (sub_le_self _ (hs0 _))
                (by norm_num)
            _ ≤ (1 : ℝ) • s k := smul_le_smul_of_nonneg_right (by norm_num) (hs0 k)
            _ = s k := one_smul _ _
        exact (sub_le_self _ (smul_nonneg (by positivity) hb0)).trans h1
      have hc_bM : c ≤ (t M - s (k + 1))⁺ := by
        have htM : t M = b := by
          dsimp [t]; rw [div_self hM_pos.ne', one_smul]
        rw [htM, posPart_eq_self.mpr (sub_nonneg.mpr (hs_le (k + 1)))]
        have h1 : (1 / 2 : ℝ) • (s k - s (k + 1)) ≤ b - s (k + 1) := by
          calc (1 / 2 : ℝ) • (s k - s (k + 1))
              ≤ (1 / 2 : ℝ) • (b - s (k + 1)) :=
                smul_le_smul_of_nonneg_left (sub_le_sub_right (hs_le k) _) (by norm_num)
            _ ≤ (1 : ℝ) • (b - s (k + 1)) :=
                smul_le_smul_of_nonneg_right (by norm_num) (sub_nonneg.mpr (hs_le (k + 1)))
            _ = b - s (k + 1) := one_smul _ _
        exact (sub_le_self _ (smul_nonneg (by positivity) hb0)).trans h1
      have hc_step : ∀ j < M, c ≤ (t j - s (k + 1))⁺ ⊔ (s k - t (j + 1))⁺ := fun j _ ↦ by
        let p : E := t j - s (k + 1)
        let q : E := s k - t (j + 1)
        have h2 : p + q ≤ (2 : ℝ) • (p ⊔ q) := by
          rw [two_smul]
          exact add_le_add le_sup_left le_sup_right
        have hhalf : (1 / 2 : ℝ) • (p + q) ≤ p ⊔ q := by
          have hmul := smul_le_smul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hmul
        have hpq : (1 / 2 : ℝ) • (p + q) = c := by
          have ht_step : t (j + 1) - t j = (1 / (M : ℝ)) • b := by
            dsimp [t]
            rw [← sub_smul, Nat.cast_add, Nat.cast_one]
            congr 1
            field_simp [hM_pos.ne']
            ring
          have hsum_pq : p + q = (s k - s (k + 1)) - (1 / (M : ℝ)) • b := by
            rw [← ht_step]; dsimp [p, q]; abel
          rw [hsum_pq, smul_sub, smul_smul]
          dsimp [c]
          congr 2
          field_simp [hM_pos.ne']
        rw [← hpq]
        exact hhalf.trans (sup_le_sup (le_sup_left : p ≤ p⁺) (le_sup_left : q ≤ q⁺))
      have hdist_le : c ≤ (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (v k) :=
        le_sup'_inf_of_chain hinf_sup (fun j ↦ (s k - t j)⁺) (fun j ↦ (t j - s (k + 1))⁺) M c
          hc_a0 hc_bM hc_step
      have hsum_le : (1 / 2 : ℝ) • (s k - s (k + 1)) ≤
          (1 / (2 * (M : ℝ))) • b + ∑ j ∈ Finset.range (M + 1), v k j := by
        have h1 : c ≤ ∑ j ∈ Finset.range (M + 1), v k j :=
          hdist_le.trans <| finset_sup'_le_sum_of_nonneg Finset.nonempty_range_add_one
            fun j _ ↦ le_inf (posPart_nonneg _) (posPart_nonneg _)
        exact sub_le_iff_le_add'.mp h1
      have hnorm_le := norm_le_norm_of_nonneg_of_le
        (smul_nonneg (by norm_num) hdiff0) hsum_le
      have hnorm_lhs : ‖(1 / 2 : ℝ) • (s k - s (k + 1))‖ = (1 / 2) * ‖s k - s (k + 1)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have hnorm_rhs :
          ‖(1 / (2 * (M : ℝ))) • b + ∑ j ∈ Finset.range (M + 1), v k j‖ ≤
            (1 / (2 * (M : ℝ))) * ‖b‖ + ∑ j ∈ Finset.range (M + 1), ‖v k j‖ := by
        calc ‖(1 / (2 * (M : ℝ))) • b + ∑ j ∈ Finset.range (M + 1), v k j‖
            ≤ ‖(1 / (2 * (M : ℝ))) • b‖ + ‖∑ j ∈ Finset.range (M + 1), v k j‖ :=
              norm_add_le _ _
          _ ≤ (1 / (2 * (M : ℝ))) * ‖b‖ + ∑ j ∈ Finset.range (M + 1), ‖v k j‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact add_le_add le_rfl (norm_sum_le _ _)
      have heps : ε / 2 ≤ (1 / 2) * ‖s k - s (k + 1)‖ := by linarith [hs_sep k]
      exact heps.trans ((hnorm_lhs ▸ hnorm_le).trans hnorm_rhs)
    have hlim : ε / 2 ≤ (1 / (2 * (M : ℝ))) * ‖b‖ + 0 :=
      ge_of_tendsto' (hsum_zero.const_add ((1 / (2 * (M : ℝ))) * ‖b‖)) hkey_le
    linarith

/-! ### Order-Continuity Witnesses -/

/-- `ℝ` has order-continuous norm. -/
theorem isOrderContinuousNorm_real : IsOrderContinuousNorm ℝ :=
  isALBanachLattice_real.isOrderContinuousNorm

/-- `ℓ^1_n(ℝ) = PiLp 1 (fun _ : Fin n ↦ ℝ)` has order-continuous norm for every `n : ℕ`. -/
theorem isOrderContinuousNorm_piLp_one_fin (n : ℕ) :
    IsOrderContinuousNorm (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  (isALBanachLattice_piLp_one_fin n).isOrderContinuousNorm

/-- `ℓ^∞ = (ℕ →ᵇ ℝ)` fails order-continuous norm, witnessed explicitly via Meyer–Nieberg's
criterion by the pairwise disjoint, order-bounded indicator sequence `e_n = 1_{n}` with
`‖e_n‖ = 1`. -/
theorem not_isOrderContinuousNorm_boundedContinuousFunction_nat :
    ¬ IsOrderContinuousNorm (ℕ →ᵇ ℝ) := by
  have : PosSMulMono ℝ (ℕ →ᵇ ℝ) :=
    ⟨fun _ hc _ _ hfg n ↦ mul_le_mul_of_nonneg_left (hfg n) hc⟩
  intro hOC
  let e : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun k ↦ if k = n then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1
      fun k j ↦ by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        split_ifs <;> norm_num
  have he_apply : ∀ n k, e n k = if k = n then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have he_nonneg : ∀ n, 0 ≤ e n := fun n k ↦ by
    change (0 : ℝ) ≤ e n k
    rw [he_apply]
    split_ifs <;> norm_num
  have he_disj : Pairwise (fun i j ↦ e i ⊓ e j = 0) := fun i j hij ↦ by
    ext k
    change (e i k) ⊓ (e j k) = 0
    rw [he_apply, he_apply]
    split_ifs with hi hj
    · exact absurd (hi.symm.trans hj) hij
    · simp
    · simp
    · simp
  have he_bdd : BddAbove (range e) := by
    refine ⟨BoundedContinuousFunction.const ℕ (1 : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩ k
    change e n k ≤ 1
    rw [he_apply]
    split_ifs <;> norm_num
  have hzero : Tendsto (fun n ↦ ‖e n‖) atTop (𝓝 0) :=
    orderContinuousNorm_iff_disjointOrderBddZero.mp hOC e he_nonneg he_disj he_bdd
  have hnorm_ge : ∀ n : ℕ, (1 : ℝ) ≤ ‖e n‖ := fun n ↦ by
    have h1 := BoundedContinuousFunction.norm_coe_le_norm (e n) n
    simpa [he_apply] using h1
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto' hzero hnorm_ge
  linarith

end OrderContinuityAndMeyerNieberg

end PaperLib.Analysis.BanachLattice

end
