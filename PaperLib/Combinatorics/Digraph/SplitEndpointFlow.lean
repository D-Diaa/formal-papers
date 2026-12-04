module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Split-Endpoint Flows on Finite Directed Multigraphs

Finite combinatorial and algebraic calculus of *split-endpoint flows* on directed multigraphs
`(V, E, src, tgt)`, where each directed arc `e ∈ E` carries distinct tail inflow `fIn e` leaving
`src e` and head outflow `fOut e` arriving at `tgt e` in an abelian group `M` (or `R`-module `M`).
When `fOut e = fIn e`, the theory recovers conservative Kirchhoff flows; in general,
`arcDiscrepancy fIn fOut e := fOut e - fIn e` measures net accumulation or gain/loss along `e`.

## Main declarations (in `namespace PaperLib.SplitEndpointFlow`)

- **Incidence stars & partitions**: `inEdges`, `outEdges`, `mem_inEdges`, `mem_outEdges`,
  `inEdges_union`, `outEdges_union`, `sum_inEdges_eq_sum`, `sum_outEdges_eq_sum`.
- **Arc discrepancy & nodal balance**: `arcDiscrepancy`, `nodalNetInflow`, `nodalNetOutflow`,
  `nodalNetInflow_smul_edge`, `nodalNetOutflow_smul_edge`, `nodalNetInflowLinearMap`,
  `nodalNetOutflowLinearMap`.
- **Cut-balance & global conservation**: `sum_nodalNetInflow_cut_balance`,
  `sum_nodalNetInflow_eq_sum_arcDiscrepancy`, `sum_nodalNetOutflow_eq_sum_sub`,
  `sum_nodalNetInflow_conserved_eq_zero`, `sum_nodalNetOutflow_conserved_eq_zero`.
- **Swapped-endpoint outflow diagnostic**: `swappedNodalOutflow`,
  `swappedNodalOutflow_sub_nodalNetOutflow`, `swappedNodalOutflow_eq_nodalNetOutflow_iff`,
  `sum_swappedNodalOutflow_eq_sum_arcDiscrepancy`,
  `sum_swappedNodalOutflow_eq_neg_sum_nodalNetOutflow`.
- **Serial chains & telescoping**: `IsSerialChain`, `IsSerialChain.injective_edges`,
  `IsSerialChain.inEdges_head_eq_empty`, `IsSerialChain.outEdges_tail_eq_empty`,
  `IsSerialChain.outEdges_head_eq_singleton`, `IsSerialChain.inEdges_tail_eq_singleton`,
  `out_sub_in_eq_sum_arcDiscrepancy`, `IsSerialChain.out_sub_in_eq_sum_arcDiscrepancy`,
  `IsSerialChain.in_sub_out_eq_sum_sub`, `IsSerialChain.out_eq_in_of_conserved`,
  `IsSerialChain.out_sub_in_eq_sum_image_arcDiscrepancy`.
- **Examples and counterexamples**: `exists_swappedNodalOutflow_ne_nodalNetOutflow`,
  `exists_sum_swappedNodalOutflow_ne_sum_nodalNetOutflow`, `exists_nontrivial_isSerialChain`,
  `exists_nontrivial_not_isSerialChain`, `exists_isSerialChain_not_injective_image_sum_ne`.
-/

public section

namespace PaperLib.SplitEndpointFlow

open Finset

/-! ### Incidence stars and edge partitions -/

section IncidenceStars

variable {ι ε : Type*} [DecidableEq ι]

/-- Incoming incidence star of vertex `v` in `E`: all edges `e ∈ E` with `tgt e = v`. -/
@[expose] def inEdges (E : Finset ε) (tgt : ε → ι) (v : ι) : Finset ε :=
  E.filter (fun e ↦ tgt e = v)

/-- Outgoing incidence star of vertex `v` in `E`: all edges `e ∈ E` with `src e = v`. -/
@[expose] def outEdges (E : Finset ε) (src : ε → ι) (v : ι) : Finset ε :=
  E.filter (fun e ↦ src e = v)

theorem inEdges_def (E : Finset ε) (tgt : ε → ι) (v : ι) :
    inEdges E tgt v = E.filter (fun e ↦ tgt e = v) := rfl

theorem outEdges_def (E : Finset ε) (src : ε → ι) (v : ι) :
    outEdges E src v = E.filter (fun e ↦ src e = v) := rfl

@[simp, grind =] theorem mem_inEdges {E : Finset ε} {tgt : ε → ι} {v : ι} {e : ε} :
    e ∈ inEdges E tgt v ↔ e ∈ E ∧ tgt e = v := Finset.mem_filter

@[simp, grind =] theorem mem_outEdges {E : Finset ε} {src : ε → ι} {v : ι} {e : ε} :
    e ∈ outEdges E src v ↔ e ∈ E ∧ src e = v := Finset.mem_filter

theorem inEdges_subset (E : Finset ε) (tgt : ε → ι) (v : ι) : inEdges E tgt v ⊆ E :=
  Finset.filter_subset _ E

theorem outEdges_subset (E : Finset ε) (src : ε → ι) (v : ι) : outEdges E src v ⊆ E :=
  Finset.filter_subset _ E

@[simp, grind =] theorem inEdges_empty (tgt : ε → ι) (v : ι) :
    inEdges (∅ : Finset ε) tgt v = ∅ := Finset.filter_empty _

@[simp, grind =] theorem outEdges_empty (src : ε → ι) (v : ι) :
    outEdges (∅ : Finset ε) src v = ∅ := Finset.filter_empty _

/-- Additivity of incoming stars over edge-set unions. -/
theorem inEdges_union [DecidableEq ε] (E₁ E₂ : Finset ε) (tgt : ε → ι) (v : ι) :
    inEdges (E₁ ∪ E₂) tgt v = inEdges E₁ tgt v ∪ inEdges E₂ tgt v := Finset.filter_union _ E₁ E₂

/-- Additivity of outgoing stars over edge-set unions. -/
theorem outEdges_union [DecidableEq ε] (E₁ E₂ : Finset ε) (src : ε → ι) (v : ι) :
    outEdges (E₁ ∪ E₂) src v = outEdges E₁ src v ∪ outEdges E₂ src v := Finset.filter_union _ E₁ E₂

theorem inEdges_congr {E : Finset ε} {tgt₁ tgt₂ : ε → ι} (h : ∀ e ∈ E, tgt₁ e = tgt₂ e) (v : ι) :
    inEdges E tgt₁ v = inEdges E tgt₂ v := Finset.filter_congr fun e he ↦ by rw [h e he]

theorem outEdges_congr {E : Finset ε} {src₁ src₂ : ε → ι} (h : ∀ e ∈ E, src₁ e = src₂ e) (v : ι) :
    outEdges E src₁ v = outEdges E src₂ v := inEdges_congr h v

theorem inEdges_eq_empty_iff {E : Finset ε} {tgt : ε → ι} {v : ι} :
    inEdges E tgt v = ∅ ↔ ∀ e ∈ E, tgt e ≠ v := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_inEdges, not_and]

theorem outEdges_eq_empty_iff {E : Finset ε} {src : ε → ι} {v : ι} :
    outEdges E src v = ∅ ↔ ∀ e ∈ E, src e ≠ v := inEdges_eq_empty_iff

section DoubleCounting

variable {M : Type*} [AddCommMonoid M]

/-- Summing over incoming stars of `v ∈ S` equals summing over edges in `E` with `tgt e ∈ S`. -/
theorem sum_inEdges_eq_sum_filter (S : Finset ι) (E : Finset ε) (tgt : ε → ι) (f : ε → M) :
    ∑ v ∈ S, ∑ e ∈ inEdges E tgt v, f e = ∑ e ∈ E.filter (fun e ↦ tgt e ∈ S), f e :=
  Finset.sum_fiberwise_eq_sum_filter E S tgt f

/-- Summing over outgoing stars of `v ∈ S` equals summing over edges in `E` with `src e ∈ S`. -/
theorem sum_outEdges_eq_sum_filter (S : Finset ι) (E : Finset ε) (src : ε → ι) (f : ε → M) :
    ∑ v ∈ S, ∑ e ∈ outEdges E src v, f e = ∑ e ∈ E.filter (fun e ↦ src e ∈ S), f e :=
  Finset.sum_fiberwise_eq_sum_filter E S src f

/-- Double-counting edge partition by targets: if `∀ e ∈ E, tgt e ∈ V`, summing over incoming
stars of vertices in `V` recovers `∑ e ∈ E, f e`. -/
theorem sum_inEdges_eq_sum {V : Finset ι} {E : Finset ε} {tgt : ε → ι}
    (hE : ∀ e ∈ E, tgt e ∈ V) (f : ε → M) :
    ∑ v ∈ V, ∑ e ∈ inEdges E tgt v, f e = ∑ e ∈ E, f e :=
  Finset.sum_fiberwise_of_maps_to (g := tgt) hE f

/-- Double-counting edge partition by sources: if `∀ e ∈ E, src e ∈ V`, summing over outgoing
stars of vertices in `V` recovers `∑ e ∈ E, f e`. -/
theorem sum_outEdges_eq_sum {V : Finset ι} {E : Finset ε} {src : ε → ι}
    (hE : ∀ e ∈ E, src e ∈ V) (f : ε → M) :
    ∑ v ∈ V, ∑ e ∈ outEdges E src v, f e = ∑ e ∈ E, f e :=
  Finset.sum_fiberwise_of_maps_to (g := src) hE f

end DoubleCounting

end IncidenceStars

/-! ### Arc discrepancy and nodal net inflow / outflow -/

section SplitEndpointOperators

section ArcDiscrepancy

variable {ε M : Type*} [AddCommGroup M]

/-- Split-endpoint arc discrepancy `fOut e - fIn e` measuring net gain or storage along `e`. -/
@[expose] def arcDiscrepancy (fIn fOut : ε → M) (e : ε) : M := fOut e - fIn e

theorem arcDiscrepancy_def (fIn fOut : ε → M) (e : ε) :
    arcDiscrepancy fIn fOut e = fOut e - fIn e := rfl

@[simp, grind =] theorem arcDiscrepancy_self (f : ε → M) (e : ε) :
    arcDiscrepancy f f e = 0 := sub_self (f e)

theorem arcDiscrepancy_swap (fIn fOut : ε → M) (e : ε) :
    arcDiscrepancy fOut fIn e = -arcDiscrepancy fIn fOut e := (neg_sub (fOut e) (fIn e)).symm

@[simp, grind =] theorem arcDiscrepancy_add (fIn₁ fIn₂ fOut₁ fOut₂ : ε → M) (e : ε) :
    arcDiscrepancy (fIn₁ + fIn₂) (fOut₁ + fOut₂) e =
      arcDiscrepancy fIn₁ fOut₁ e + arcDiscrepancy fIn₂ fOut₂ e := by
  simp only [arcDiscrepancy_def, Pi.add_apply]; abel

@[simp, grind =] theorem arcDiscrepancy_sub (fIn₁ fIn₂ fOut₁ fOut₂ : ε → M) (e : ε) :
    arcDiscrepancy (fIn₁ - fIn₂) (fOut₁ - fOut₂) e =
      arcDiscrepancy fIn₁ fOut₁ e - arcDiscrepancy fIn₂ fOut₂ e := by
  simp only [arcDiscrepancy_def, Pi.sub_apply]; abel

@[simp, grind =] theorem arcDiscrepancy_neg (fIn fOut : ε → M) (e : ε) :
    arcDiscrepancy (-fIn) (-fOut) e = -arcDiscrepancy fIn fOut e := by
  simp only [arcDiscrepancy_def, Pi.neg_apply]; abel

@[simp, grind =] theorem arcDiscrepancy_eq_zero_iff (fIn fOut : ε → M) (e : ε) :
    arcDiscrepancy fIn fOut e = 0 ↔ fOut e = fIn e := sub_eq_zero

@[simp, grind =] theorem arcDiscrepancy_smul {R : Type*} [Semiring R] [Module R M] (c : R)
    (fIn fOut : ε → M) (e : ε) :
    arcDiscrepancy (c • fIn) (c • fOut) e = c • arcDiscrepancy fIn fOut e := by
  simp only [arcDiscrepancy_def, Pi.smul_apply, smul_sub]

/-- Edge-dependent scalar weighting distributes across `arcDiscrepancy`. -/
theorem arcDiscrepancy_smul_edge {R : Type*} [Semiring R] [Module R M] (w : ε → R)
    (fIn fOut : ε → M) (e : ε) :
    arcDiscrepancy (fun e' ↦ w e' • fIn e') (fun e' ↦ w e' • fOut e') e =
      w e • arcDiscrepancy fIn fOut e := (smul_sub (w e) (fOut e) (fIn e)).symm

end ArcDiscrepancy

section NodalBalance

variable {ι ε M : Type*} [DecidableEq ι] [AddCommGroup M]

/-- Nodal net inflow into `v`: head flows arriving along `inEdges E tgt v` minus tail flows
departing along `outEdges E src v`. -/
@[expose] def nodalNetInflow (E : Finset ε) (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) : M :=
  ∑ e ∈ inEdges E tgt v, fOut e - ∑ e ∈ outEdges E src v, fIn e

/-- Nodal net outflow out of `v`: tail flows departing along `outEdges E src v` minus head flows
arriving along `inEdges E tgt v`. -/
@[expose] def nodalNetOutflow (E : Finset ε) (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) : M :=
  ∑ e ∈ outEdges E src v, fIn e - ∑ e ∈ inEdges E tgt v, fOut e

theorem nodalNetInflow_def (E : Finset ε) (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    nodalNetInflow E src tgt fIn fOut v =
      ∑ e ∈ inEdges E tgt v, fOut e - ∑ e ∈ outEdges E src v, fIn e := rfl

theorem nodalNetOutflow_def (E : Finset ε) (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    nodalNetOutflow E src tgt fIn fOut v =
      ∑ e ∈ outEdges E src v, fIn e - ∑ e ∈ inEdges E tgt v, fOut e := rfl

/-- Nodal net outflow is the negation of nodal net inflow. -/
theorem nodalNetOutflow_eq_neg_nodalNetInflow (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetOutflow E src tgt fIn fOut v = -nodalNetInflow E src tgt fIn fOut v :=
  (neg_sub _ _).symm

/-- Nodal net inflow is the negation of nodal net outflow. -/
theorem nodalNetInflow_eq_neg_nodalNetOutflow (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetInflow E src tgt fIn fOut v = -nodalNetOutflow E src tgt fIn fOut v :=
  (neg_sub _ _).symm

@[simp, grind =] theorem nodalNetInflow_empty (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    nodalNetInflow (∅ : Finset ε) src tgt fIn fOut v = 0 := by
  simp only [nodalNetInflow_def, inEdges_empty, outEdges_empty, Finset.sum_empty, sub_self]

@[simp, grind =] theorem nodalNetOutflow_empty (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    nodalNetOutflow (∅ : Finset ε) src tgt fIn fOut v = 0 := by
  rw [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetInflow_empty, neg_zero]

@[simp, grind =] theorem nodalNetInflow_zero (E : Finset ε) (src tgt : ε → ι) (v : ι) :
    nodalNetInflow E src tgt (0 : ε → M) 0 v = 0 := by
  simp only [nodalNetInflow_def, Pi.zero_apply, Finset.sum_const_zero, sub_self]

@[simp, grind =] theorem nodalNetOutflow_zero (E : Finset ε) (src tgt : ε → ι) (v : ι) :
    nodalNetOutflow E src tgt (0 : ε → M) 0 v = 0 := by
  rw [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetInflow_zero, neg_zero]

@[simp, grind =] theorem nodalNetInflow_add (E : Finset ε) (src tgt : ε → ι)
    (fIn₁ fIn₂ fOut₁ fOut₂ : ε → M) (v : ι) :
    nodalNetInflow E src tgt (fIn₁ + fIn₂) (fOut₁ + fOut₂) v =
      nodalNetInflow E src tgt fIn₁ fOut₁ v + nodalNetInflow E src tgt fIn₂ fOut₂ v := by
  simp only [nodalNetInflow_def, Pi.add_apply, Finset.sum_add_distrib]; abel

@[simp, grind =] theorem nodalNetOutflow_add (E : Finset ε) (src tgt : ε → ι)
    (fIn₁ fIn₂ fOut₁ fOut₂ : ε → M) (v : ι) :
    nodalNetOutflow E src tgt (fIn₁ + fIn₂) (fOut₁ + fOut₂) v =
      nodalNetOutflow E src tgt fIn₁ fOut₁ v + nodalNetOutflow E src tgt fIn₂ fOut₂ v := by
  simp only [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetInflow_add]; abel

@[simp, grind =] theorem nodalNetInflow_sub (E : Finset ε) (src tgt : ε → ι)
    (fIn₁ fIn₂ fOut₁ fOut₂ : ε → M) (v : ι) :
    nodalNetInflow E src tgt (fIn₁ - fIn₂) (fOut₁ - fOut₂) v =
      nodalNetInflow E src tgt fIn₁ fOut₁ v - nodalNetInflow E src tgt fIn₂ fOut₂ v := by
  simp only [nodalNetInflow_def, Pi.sub_apply, Finset.sum_sub_distrib]; abel

@[simp, grind =] theorem nodalNetOutflow_sub (E : Finset ε) (src tgt : ε → ι)
    (fIn₁ fIn₂ fOut₁ fOut₂ : ε → M) (v : ι) :
    nodalNetOutflow E src tgt (fIn₁ - fIn₂) (fOut₁ - fOut₂) v =
      nodalNetOutflow E src tgt fIn₁ fOut₁ v - nodalNetOutflow E src tgt fIn₂ fOut₂ v := by
  simp only [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetInflow_sub]; abel

@[simp, grind =] theorem nodalNetInflow_neg (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetInflow E src tgt (-fIn) (-fOut) v = -nodalNetInflow E src tgt fIn fOut v := by
  simp only [nodalNetInflow_def, Pi.neg_apply, Finset.sum_neg_distrib]; abel

@[simp, grind =] theorem nodalNetOutflow_neg (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetOutflow E src tgt (-fIn) (-fOut) v = -nodalNetOutflow E src tgt fIn fOut v := by
  rw [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetInflow_neg,
    ← nodalNetOutflow_eq_neg_nodalNetInflow]

/-- Disjoint-union additivity of `nodalNetInflow` in the edge set. -/
theorem nodalNetInflow_union_of_disjoint [DecidableEq ε] {E₁ E₂ : Finset ε} (h : Disjoint E₁ E₂)
    (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    nodalNetInflow (E₁ ∪ E₂) src tgt fIn fOut v =
      nodalNetInflow E₁ src tgt fIn fOut v + nodalNetInflow E₂ src tgt fIn fOut v := by
  have hIn := h.mono (inEdges_subset E₁ tgt v) (inEdges_subset E₂ tgt v)
  have hOut := h.mono (outEdges_subset E₁ src v) (outEdges_subset E₂ src v)
  simp only [nodalNetInflow_def, inEdges_union, outEdges_union,
    Finset.sum_union hIn, Finset.sum_union hOut]
  abel

/-- Disjoint-union additivity of `nodalNetOutflow` in the edge set. -/
theorem nodalNetOutflow_union_of_disjoint [DecidableEq ε] {E₁ E₂ : Finset ε} (h : Disjoint E₁ E₂)
    (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    nodalNetOutflow (E₁ ∪ E₂) src tgt fIn fOut v =
      nodalNetOutflow E₁ src tgt fIn fOut v + nodalNetOutflow E₂ src tgt fIn fOut v := by
  simp only [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetInflow_union_of_disjoint h]; abel

/-- Congruence of `nodalNetInflow` when endpoint maps and flow values agree on `E`. -/
theorem nodalNetInflow_congr {E : Finset ε} {src₁ src₂ tgt₁ tgt₂ : ε → ι}
    {fIn₁ fIn₂ fOut₁ fOut₂ : ε → M} (hsrc : ∀ e ∈ E, src₁ e = src₂ e)
    (htgt : ∀ e ∈ E, tgt₁ e = tgt₂ e) (hIn : ∀ e ∈ E, fIn₁ e = fIn₂ e)
    (hOut : ∀ e ∈ E, fOut₁ e = fOut₂ e) (v : ι) :
    nodalNetInflow E src₁ tgt₁ fIn₁ fOut₁ v = nodalNetInflow E src₂ tgt₂ fIn₂ fOut₂ v := by
  rw [nodalNetInflow_def, nodalNetInflow_def, inEdges_congr htgt v, outEdges_congr hsrc v]
  congr 1
  · exact Finset.sum_congr rfl fun e he ↦ hOut e (inEdges_subset E tgt₂ v he)
  · exact Finset.sum_congr rfl fun e he ↦ hIn e (outEdges_subset E src₂ v he)

/-- Congruence of `nodalNetOutflow` when endpoint maps and flow values agree on `E`. -/
theorem nodalNetOutflow_congr {E : Finset ε} {src₁ src₂ tgt₁ tgt₂ : ε → ι}
    {fIn₁ fIn₂ fOut₁ fOut₂ : ε → M} (hsrc : ∀ e ∈ E, src₁ e = src₂ e)
    (htgt : ∀ e ∈ E, tgt₁ e = tgt₂ e) (hIn : ∀ e ∈ E, fIn₁ e = fIn₂ e)
    (hOut : ∀ e ∈ E, fOut₁ e = fOut₂ e) (v : ι) :
    nodalNetOutflow E src₁ tgt₁ fIn₁ fOut₁ v = nodalNetOutflow E src₂ tgt₂ fIn₂ fOut₂ v := by
  rw [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetOutflow_eq_neg_nodalNetInflow,
    nodalNetInflow_congr hsrc htgt hIn hOut v]

/-- Additive homomorphisms commute with `nodalNetInflow`. -/
theorem map_nodalNetInflow {N : Type*} [AddCommGroup N] (φ : M →+ N) (E : Finset ε)
    (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    φ (nodalNetInflow E src tgt fIn fOut v) =
      nodalNetInflow E src tgt (φ ∘ fIn) (φ ∘ fOut) v := by
  simp only [nodalNetInflow_def, map_sub, map_sum, Function.comp_apply]

section ModuleSMul

variable {R : Type*} [Semiring R] [Module R M]

@[simp, grind =] theorem nodalNetInflow_smul (E : Finset ε) (src tgt : ε → ι) (c : R)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetInflow E src tgt (c • fIn) (c • fOut) v = c • nodalNetInflow E src tgt fIn fOut v := by
  simp only [nodalNetInflow_def, Pi.smul_apply, ← Finset.smul_sum, smul_sub]

@[simp, grind =] theorem nodalNetOutflow_smul (E : Finset ε) (src tgt : ε → ι) (c : R)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetOutflow E src tgt (c • fIn) (c • fOut) v =
      c • nodalNetOutflow E src tgt fIn fOut v := by
  rw [nodalNetOutflow_eq_neg_nodalNetInflow, nodalNetInflow_smul, ← smul_neg,
    ← nodalNetOutflow_eq_neg_nodalNetInflow]

/-- Edge-weighted scaling formula for `nodalNetInflow`. -/
theorem nodalNetInflow_smul_edge (E : Finset ε) (src tgt : ε → ι) (w : ε → R)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetInflow E src tgt (fun e ↦ w e • fIn e) (fun e ↦ w e • fOut e) v =
      ∑ e ∈ inEdges E tgt v, w e • fOut e - ∑ e ∈ outEdges E src v, w e • fIn e := rfl

/-- Edge-weighted scaling formula for `nodalNetOutflow`. -/
theorem nodalNetOutflow_smul_edge (E : Finset ε) (src tgt : ε → ι) (w : ε → R)
    (fIn fOut : ε → M) (v : ι) :
    nodalNetOutflow E src tgt (fun e ↦ w e • fIn e) (fun e ↦ w e • fOut e) v =
      ∑ e ∈ outEdges E src v, w e • fIn e - ∑ e ∈ inEdges E tgt v, w e • fOut e := rfl

end ModuleSMul

end NodalBalance

section LinearMaps

variable {ι ε : Type*} [DecidableEq ι]

/-- Bundled `R`-linear map `(fIn, fOut) ↦ nodalNetInflow E src tgt fIn fOut`. -/
@[expose] def nodalNetInflowLinearMap (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]
    (E : Finset ε) (src tgt : ε → ι) : ((ε → M) × (ε → M)) →ₗ[R] (ι → M) where
  toFun p v := nodalNetInflow E src tgt p.1 p.2 v
  map_add' p q := funext fun v ↦ nodalNetInflow_add E src tgt p.1 q.1 p.2 q.2 v
  map_smul' c p := funext fun v ↦ nodalNetInflow_smul E src tgt c p.1 p.2 v

@[simp, grind =] theorem nodalNetInflowLinearMap_apply (R M : Type*) [Semiring R] [AddCommGroup M]
    [Module R M] (E : Finset ε) (src tgt : ε → ι) (p : (ε → M) × (ε → M)) (v : ι) :
    nodalNetInflowLinearMap R M E src tgt p v = nodalNetInflow E src tgt p.1 p.2 v := rfl

/-- Bundled `R`-linear map `(fIn, fOut) ↦ nodalNetOutflow E src tgt fIn fOut`. -/
@[expose] def nodalNetOutflowLinearMap (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]
    (E : Finset ε) (src tgt : ε → ι) : ((ε → M) × (ε → M)) →ₗ[R] (ι → M) where
  toFun p v := nodalNetOutflow E src tgt p.1 p.2 v
  map_add' p q := funext fun v ↦ nodalNetOutflow_add E src tgt p.1 q.1 p.2 q.2 v
  map_smul' c p := funext fun v ↦ nodalNetOutflow_smul E src tgt c p.1 p.2 v

@[simp, grind =] theorem nodalNetOutflowLinearMap_apply (R M : Type*) [Semiring R] [AddCommGroup M]
    [Module R M] (E : Finset ε) (src tgt : ε → ι) (p : (ε → M) × (ε → M)) (v : ι) :
    nodalNetOutflowLinearMap R M E src tgt p v = nodalNetOutflow E src tgt p.1 p.2 v := rfl

/-- The bundled nodal net outflow linear map is `-nodalNetInflowLinearMap`. -/
theorem nodalNetOutflowLinearMap_eq_neg (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]
    (E : Finset ε) (src tgt : ε → ι) :
    nodalNetOutflowLinearMap R M E src tgt = -nodalNetInflowLinearMap R M E src tgt :=
  LinearMap.ext fun p ↦ funext fun v ↦ nodalNetOutflow_eq_neg_nodalNetInflow E src tgt p.1 p.2 v

end LinearMaps

end SplitEndpointOperators

/-! ### Cut-balance and global conservation laws -/

section ConservationLaws

variable {ι ε M : Type*} [DecidableEq ι] [AddCommGroup M]

private lemma sum_filter_split (E : Finset ε) (p q : ε → Prop) [DecidablePred p] [DecidablePred q]
    (f : ε → M) :
    ∑ e ∈ E.filter p, f e =
      ∑ e ∈ E.filter (fun e ↦ p e ∧ q e), f e + ∑ e ∈ E.filter (fun e ↦ p e ∧ ¬ q e), f e := by
  rw [← Finset.sum_filter_add_sum_filter_not (E.filter p) q f]
  congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;>
    ext e <;> simp only [Finset.mem_filter] <;> tauto

/-- Discrete divergence (cut-balance) identity for `nodalNetInflow` on any subset `S`: internal arc
discrepancies plus boundary inflow arriving from outside `S` minus boundary outflow leaving `S`. -/
theorem sum_nodalNetInflow_cut_balance (S : Finset ι) (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) :
    ∑ v ∈ S, nodalNetInflow E src tgt fIn fOut v =
      ∑ e ∈ E.filter (fun e ↦ src e ∈ S ∧ tgt e ∈ S), arcDiscrepancy fIn fOut e +
        ∑ e ∈ E.filter (fun e ↦ src e ∉ S ∧ tgt e ∈ S), fOut e -
        ∑ e ∈ E.filter (fun e ↦ src e ∈ S ∧ tgt e ∉ S), fIn e := by
  simp only [nodalNetInflow_def, Finset.sum_sub_distrib, sum_inEdges_eq_sum_filter,
    sum_outEdges_eq_sum_filter]
  rw [sum_filter_split E (fun e ↦ tgt e ∈ S) (fun e ↦ src e ∈ S) fOut,
    sum_filter_split E (fun e ↦ src e ∈ S) (fun e ↦ tgt e ∈ S) fIn]
  have h1 : E.filter (fun e ↦ tgt e ∈ S ∧ src e ∈ S) = E.filter (fun e ↦ src e ∈ S ∧ tgt e ∈ S) :=
    Finset.filter_congr fun _ _ ↦ and_comm
  have h2 : E.filter (fun e ↦ tgt e ∈ S ∧ src e ∉ S) = E.filter (fun e ↦ src e ∉ S ∧ tgt e ∈ S) :=
    Finset.filter_congr fun _ _ ↦ and_comm
  rw [h1, h2]; simp only [arcDiscrepancy_def, Finset.sum_sub_distrib]; abel

variable {V : Finset ι} {E : Finset ε} {src tgt : ε → ι}

/-- Global conservation law for nodal net inflow: when every edge in `E` has both endpoints in `V`,
the sum of nodal net inflows over `V` equals the sum of arc discrepancies over `E`. -/
theorem sum_nodalNetInflow_eq_sum_arcDiscrepancy (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V)
    (fIn fOut : ε → M) :
    ∑ v ∈ V, nodalNetInflow E src tgt fIn fOut v = ∑ e ∈ E, arcDiscrepancy fIn fOut e := by
  simp only [nodalNetInflow_def, arcDiscrepancy_def, Finset.sum_sub_distrib,
    sum_inEdges_eq_sum (fun e he ↦ (hE e he).2), sum_outEdges_eq_sum (fun e he ↦ (hE e he).1)]

/-- Global conservation law for nodal net outflow: when every edge in `E` has both endpoints in `V`,
the sum of nodal net outflows over `V` equals `∑ e ∈ E, (fIn e - fOut e)`. -/
theorem sum_nodalNetOutflow_eq_sum_sub (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (fIn fOut : ε → M) :
    ∑ v ∈ V, nodalNetOutflow E src tgt fIn fOut v = ∑ e ∈ E, (fIn e - fOut e) := by
  simp only [nodalNetOutflow_def, Finset.sum_sub_distrib,
    sum_inEdges_eq_sum (fun e he ↦ (hE e he).2), sum_outEdges_eq_sum (fun e he ↦ (hE e he).1)]

/-- Global sum of nodal net outflows is the negative total arc discrepancy. -/
theorem sum_nodalNetOutflow_eq_neg_sum_arcDiscrepancy (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V)
    (fIn fOut : ε → M) :
    ∑ v ∈ V, nodalNetOutflow E src tgt fIn fOut v = -∑ e ∈ E, arcDiscrepancy fIn fOut e := by
  simp only [nodalNetOutflow_eq_neg_nodalNetInflow, Finset.sum_neg_distrib,
    sum_nodalNetInflow_eq_sum_arcDiscrepancy hE]

/-- Global edge-weighted conservation law for `nodalNetInflow`. -/
theorem sum_nodalNetInflow_smul_edge_eq_sum {R : Type*} [Semiring R] [Module R M]
    (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (w : ε → R) (fIn fOut : ε → M) :
    ∑ v ∈ V, nodalNetInflow E src tgt (fun e ↦ w e • fIn e) (fun e ↦ w e • fOut e) v =
      ∑ e ∈ E, w e • arcDiscrepancy fIn fOut e := by
  rw [sum_nodalNetInflow_eq_sum_arcDiscrepancy hE]
  exact Finset.sum_congr rfl fun e _ ↦ arcDiscrepancy_smul_edge w fIn fOut e

/-- Kirchhoff specialization when `fOut e = fIn e` for all `e ∈ E`. -/
theorem sum_nodalNetInflow_eq_zero_of_conserved (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V)
    {fIn fOut : ε → M} (hcons : ∀ e ∈ E, fOut e = fIn e) :
    ∑ v ∈ V, nodalNetInflow E src tgt fIn fOut v = 0 := by
  rw [sum_nodalNetInflow_eq_sum_arcDiscrepancy hE]
  exact Finset.sum_eq_zero fun e he ↦ (arcDiscrepancy_eq_zero_iff fIn fOut e).mpr (hcons e he)

/-- Kirchhoff conservation for identical endpoint flows `fIn = fOut = f`. -/
theorem sum_nodalNetInflow_conserved_eq_zero (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (f : ε → M) :
    ∑ v ∈ V, nodalNetInflow E src tgt f f v = 0 :=
  sum_nodalNetInflow_eq_zero_of_conserved hE fun _ _ ↦ rfl

/-- Kirchhoff outflow specialization when `fOut e = fIn e` for all `e ∈ E`. -/
theorem sum_nodalNetOutflow_eq_zero_of_conserved (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V)
    {fIn fOut : ε → M} (hcons : ∀ e ∈ E, fOut e = fIn e) :
    ∑ v ∈ V, nodalNetOutflow E src tgt fIn fOut v = 0 := by
  rw [sum_nodalNetOutflow_eq_neg_sum_arcDiscrepancy hE,
    Finset.sum_eq_zero fun e he ↦ (arcDiscrepancy_eq_zero_iff fIn fOut e).mpr (hcons e he),
    neg_zero]

/-- Kirchhoff outflow conservation for identical endpoint flows `fIn = fOut = f`. -/
theorem sum_nodalNetOutflow_conserved_eq_zero (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (f : ε → M) :
    ∑ v ∈ V, nodalNetOutflow E src tgt f f v = 0 :=
  sum_nodalNetOutflow_eq_zero_of_conserved hE fun _ _ ↦ rfl

end ConservationLaws

/-! ### Swapped-endpoint outflow diagnostic operator -/

section SwappedOutflow

variable {ι ε M : Type*} [DecidableEq ι] [AddCommGroup M]

/-- Diagnostic operator obtained by exchanging `fIn` and `fOut` inside `nodalNetOutflow`: sums
`fOut` over `outEdges E src v` and subtracts `fIn` over `inEdges E tgt v`. Coincides with
`nodalNetOutflow` in steady state, but reverses the global sign in non-conservative regimes. -/
@[expose]
def swappedNodalOutflow (E : Finset ε) (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) : M :=
  nodalNetOutflow E src tgt fOut fIn v

theorem swappedNodalOutflow_def (E : Finset ε) (src tgt : ε → ι) (fIn fOut : ε → M) (v : ι) :
    swappedNodalOutflow E src tgt fIn fOut v =
      ∑ e ∈ outEdges E src v, fOut e - ∑ e ∈ inEdges E tgt v, fIn e := rfl

/-- Duality: `swappedNodalOutflow` equals `nodalNetOutflow` with `(fIn, fOut)` swapped. -/
theorem swappedNodalOutflow_eq_nodalNetOutflow_swap (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) (v : ι) :
    swappedNodalOutflow E src tgt fIn fOut v = nodalNetOutflow E src tgt fOut fIn v := rfl

@[simp, grind =] theorem swappedNodalOutflow_zero (E : Finset ε) (src tgt : ε → ι) (v : ι) :
    swappedNodalOutflow E src tgt (0 : ε → M) 0 v = 0 := nodalNetOutflow_zero E src tgt v

@[simp, grind =] theorem swappedNodalOutflow_add (E : Finset ε) (src tgt : ε → ι)
    (fIn₁ fIn₂ fOut₁ fOut₂ : ε → M) (v : ι) :
    swappedNodalOutflow E src tgt (fIn₁ + fIn₂) (fOut₁ + fOut₂) v =
      swappedNodalOutflow E src tgt fIn₁ fOut₁ v + swappedNodalOutflow E src tgt fIn₂ fOut₂ v :=
  nodalNetOutflow_add E src tgt fOut₁ fOut₂ fIn₁ fIn₂ v

@[simp, grind =] theorem swappedNodalOutflow_smul {R : Type*} [Semiring R] [Module R M]
    (E : Finset ε) (src tgt : ε → ι) (c : R) (fIn fOut : ε → M) (v : ι) :
    swappedNodalOutflow E src tgt (c • fIn) (c • fOut) v =
      c • swappedNodalOutflow E src tgt fIn fOut v :=
  nodalNetOutflow_smul E src tgt c fOut fIn v

/-- Exact pointwise error between `swappedNodalOutflow` and `nodalNetOutflow`: sum of incident
arc discrepancies (counting self-loops twice). -/
theorem swappedNodalOutflow_sub_nodalNetOutflow (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) (v : ι) :
    swappedNodalOutflow E src tgt fIn fOut v - nodalNetOutflow E src tgt fIn fOut v =
      ∑ e ∈ outEdges E src v, arcDiscrepancy fIn fOut e +
        ∑ e ∈ inEdges E tgt v, arcDiscrepancy fIn fOut e := by
  simp only [swappedNodalOutflow_def, nodalNetOutflow_def, arcDiscrepancy_def,
    Finset.sum_sub_distrib]; abel

/-- Pointwise agreement criterion for `swappedNodalOutflow` and `nodalNetOutflow`. -/
theorem swappedNodalOutflow_eq_nodalNetOutflow_iff (E : Finset ε) (src tgt : ε → ι)
    (fIn fOut : ε → M) (v : ι) :
    swappedNodalOutflow E src tgt fIn fOut v = nodalNetOutflow E src tgt fIn fOut v ↔
      ∑ e ∈ outEdges E src v, arcDiscrepancy fIn fOut e +
        ∑ e ∈ inEdges E tgt v, arcDiscrepancy fIn fOut e = 0 := by
  rw [← sub_eq_zero, swappedNodalOutflow_sub_nodalNetOutflow]

/-- On conservative networks (`fOut e = fIn e` on `E`), swapped and genuine outflows coincide. -/
theorem swappedNodalOutflow_eq_nodalNetOutflow_of_conserved {E : Finset ε} (src tgt : ε → ι)
    {fIn fOut : ε → M} (hcons : ∀ e ∈ E, fOut e = fIn e) (v : ι) :
    swappedNodalOutflow E src tgt fIn fOut v = nodalNetOutflow E src tgt fIn fOut v := by
  rw [swappedNodalOutflow_eq_nodalNetOutflow_iff]
  have hout : ∑ e ∈ outEdges E src v, arcDiscrepancy fIn fOut e = 0 := Finset.sum_eq_zero fun e he ↦
    (arcDiscrepancy_eq_zero_iff fIn fOut e).mpr (hcons e (outEdges_subset E src v he))
  have hin : ∑ e ∈ inEdges E tgt v, arcDiscrepancy fIn fOut e = 0 := Finset.sum_eq_zero fun e he ↦
    (arcDiscrepancy_eq_zero_iff fIn fOut e).mpr (hcons e (inEdges_subset E tgt v he))
  rw [hout, hin, add_zero]

/-- Global sum of `swappedNodalOutflow` equals `+ ∑ e ∈ E, arcDiscrepancy fIn fOut e`. -/
theorem sum_swappedNodalOutflow_eq_sum_arcDiscrepancy {V : Finset ι} {E : Finset ε}
    {src tgt : ε → ι} (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (fIn fOut : ε → M) :
    ∑ v ∈ V, swappedNodalOutflow E src tgt fIn fOut v = ∑ e ∈ E, arcDiscrepancy fIn fOut e := by
  simpa only [swappedNodalOutflow_eq_nodalNetOutflow_swap, arcDiscrepancy_def] using
    sum_nodalNetOutflow_eq_sum_sub hE fOut fIn

/-- Exact global sign flip: summing `swappedNodalOutflow` over `V` negates the global sum of
`nodalNetOutflow`. -/
theorem sum_swappedNodalOutflow_eq_neg_sum_nodalNetOutflow {V : Finset ι} {E : Finset ε}
    {src tgt : ε → ι} (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (fIn fOut : ε → M) :
    ∑ v ∈ V, swappedNodalOutflow E src tgt fIn fOut v =
      -∑ v ∈ V, nodalNetOutflow E src tgt fIn fOut v := by
  rw [sum_swappedNodalOutflow_eq_sum_arcDiscrepancy hE,
    sum_nodalNetOutflow_eq_neg_sum_arcDiscrepancy hE, neg_neg]

/-- Summing `swappedNodalOutflow` over `V` matches the global sum of `nodalNetInflow`. -/
theorem sum_swappedNodalOutflow_eq_sum_nodalNetInflow {V : Finset ι} {E : Finset ε}
    {src tgt : ε → ι} (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (fIn fOut : ε → M) :
    ∑ v ∈ V, swappedNodalOutflow E src tgt fIn fOut v =
      ∑ v ∈ V, nodalNetInflow E src tgt fIn fOut v := by
  rw [sum_swappedNodalOutflow_eq_sum_arcDiscrepancy hE, sum_nodalNetInflow_eq_sum_arcDiscrepancy hE]

/-- Global difference between swapped and genuine nodal outflow sums equals `2 • ∑ Δ`. -/
theorem sum_swappedNodalOutflow_sub_sum_nodalNetOutflow {V : Finset ι} {E : Finset ε}
    {src tgt : ε → ι} (hE : ∀ e ∈ E, src e ∈ V ∧ tgt e ∈ V) (fIn fOut : ε → M) :
    ∑ v ∈ V, swappedNodalOutflow E src tgt fIn fOut v -
        ∑ v ∈ V, nodalNetOutflow E src tgt fIn fOut v =
      2 • ∑ e ∈ E, arcDiscrepancy fIn fOut e := by
  rw [sum_swappedNodalOutflow_eq_sum_arcDiscrepancy hE,
    sum_nodalNetOutflow_eq_neg_sum_arcDiscrepancy hE, sub_neg_eq_add, two_nsmul]

end SwappedOutflow

/-! ### Serial chains and telescoping laws -/

section SerialChains

variable {ι ε : Type*}

/-- Directed serial chain of length `n`: each edge `edges k` runs from `nodes k.castSucc` to
`nodes k.succ`. -/
@[expose]
def IsSerialChain (n : ℕ) (nodes : Fin (n + 1) → ι) (edges : Fin n → ε) (src tgt : ε → ι) :
    Prop := ∀ k : Fin n, src (edges k) = nodes k.castSucc ∧ tgt (edges k) = nodes k.succ

theorem isSerialChain_def (n : ℕ) (nodes : Fin (n + 1) → ι) (edges : Fin n → ε) (src tgt : ε → ι) :
    IsSerialChain n nodes edges src tgt =
      (∀ k : Fin n, src (edges k) = nodes k.castSucc ∧ tgt (edges k) = nodes k.succ) := rfl

theorem isSerialChain_iff {n : ℕ} {nodes : Fin (n + 1) → ι} {edges : Fin n → ε}
    {src tgt : ε → ι} :
    IsSerialChain n nodes edges src tgt ↔
      ∀ k : Fin n, src (edges k) = nodes k.castSucc ∧ tgt (edges k) = nodes k.succ := Iff.rfl

section ChainStructure

variable {n : ℕ} {nodes : Fin (n + 1) → ι} {edges : Fin n → ε} {src tgt : ε → ι}

theorem IsSerialChain.src_eq (h : IsSerialChain n nodes edges src tgt) (k : Fin n) :
    src (edges k) = nodes k.castSucc := (h k).1

theorem IsSerialChain.tgt_eq (h : IsSerialChain n nodes edges src tgt) (k : Fin n) :
    tgt (edges k) = nodes k.succ := (h k).2

/-- Vertex injectivity along a serial chain automatically forces edge injectivity. -/
theorem IsSerialChain.injective_edges (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) : Function.Injective edges := fun j k hjk ↦
  Fin.castSucc_injective n (hinj (by rw [← h.src_eq j, ← h.src_eq k, hjk]))

/-- The head vertex `nodes 0` of a vertex-injective serial chain has no incoming edges. -/
theorem IsSerialChain.inEdges_head_eq_empty [DecidableEq ι] [DecidableEq ε]
    (h : IsSerialChain n nodes edges src tgt) (hinj : Function.Injective nodes) :
    inEdges (Finset.univ.image edges) tgt (nodes 0) = ∅ := by
  rw [inEdges_eq_empty_iff]; intro e he; rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
  rw [h.tgt_eq k]; exact fun hEq ↦ Fin.succ_ne_zero k (hinj hEq)

/-- The tail vertex `nodes (Fin.last n)` of a vertex-injective serial chain has no outgoing
edges. -/
theorem IsSerialChain.outEdges_tail_eq_empty [DecidableEq ι] [DecidableEq ε]
    (h : IsSerialChain n nodes edges src tgt) (hinj : Function.Injective nodes) :
    outEdges (Finset.univ.image edges) src (nodes (Fin.last n)) = ∅ := by
  rw [outEdges_eq_empty_iff]; intro e he; rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
  rw [h.src_eq k]; exact fun hEq ↦ Fin.castSucc_ne_last k (hinj hEq)

/-- In a vertex-injective serial chain, the unique incoming edge at `nodes k.succ` is `edges k`. -/
theorem IsSerialChain.inEdges_succ_eq_singleton [DecidableEq ι] [DecidableEq ε]
    (h : IsSerialChain n nodes edges src tgt) (hinj : Function.Injective nodes) (k : Fin n) :
    inEdges (Finset.univ.image edges) tgt (nodes k.succ) = {edges k} := by
  ext e; simp only [mem_inEdges, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨by rintro ⟨⟨j, rfl⟩, ht⟩; exact congrArg edges (Fin.succ_injective n
    (hinj (by rw [← h.tgt_eq j, ht]))), by rintro rfl; exact ⟨⟨k, rfl⟩, h.tgt_eq k⟩⟩

/-- In a vertex-injective serial chain, the unique outgoing edge at `nodes k.castSucc` is
`edges k`. -/
theorem IsSerialChain.outEdges_castSucc_eq_singleton [DecidableEq ι] [DecidableEq ε]
    (h : IsSerialChain n nodes edges src tgt) (hinj : Function.Injective nodes) (k : Fin n) :
    outEdges (Finset.univ.image edges) src (nodes k.castSucc) = {edges k} := by
  ext e; simp only [mem_outEdges, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨by rintro ⟨⟨j, rfl⟩, hs⟩; exact congrArg edges (Fin.castSucc_injective n
    (hinj (by rw [← h.src_eq j, hs]))), by rintro rfl; exact ⟨⟨k, rfl⟩, h.src_eq k⟩⟩

/-- For `n ≥ 1`, the unique outgoing edge at the head `nodes 0` is `edges ⟨0, hn⟩`. -/
theorem IsSerialChain.outEdges_head_eq_singleton [DecidableEq ι] [DecidableEq ε]
    (h : IsSerialChain n nodes edges src tgt) (hinj : Function.Injective nodes) (hn : 0 < n) :
    outEdges (Finset.univ.image edges) src (nodes 0) = {edges ⟨0, hn⟩} := by
  have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  simpa only [h0] using h.outEdges_castSucc_eq_singleton hinj ⟨0, hn⟩

/-- For `n ≥ 1`, the unique incoming edge at the tail `nodes (Fin.last n)` is `edges ⟨n - 1, _⟩`. -/
theorem IsSerialChain.inEdges_tail_eq_singleton [DecidableEq ι] [DecidableEq ε]
    (h : IsSerialChain n nodes edges src tgt) (hinj : Function.Injective nodes) (hn : 0 < n) :
    inEdges (Finset.univ.image edges) tgt (nodes (Fin.last n)) =
      {edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} := by
  have hLast : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).succ = Fin.last n :=
    Fin.ext (Nat.sub_add_cancel hn)
  simpa only [hLast] using
    h.inEdges_succ_eq_singleton hinj ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

end ChainStructure

section ChainTelescoping

variable {M : Type*} [AddCommGroup M]

/-- Pure indexed telescoping law for an arbitrary sequence of `n > 0` edges satisfying intermediate
continuity `fOut (edges k) = fIn (edges (k + 1))`. -/
theorem out_sub_in_eq_sum_arcDiscrepancy {n : ℕ} (edges : Fin n → ε) (fIn fOut : ε → M)
    (hn : 0 < n)
    (hcont : ∀ (k : Fin n) (hk : k.1 + 1 < n), fOut (edges k) = fIn (edges ⟨k.1 + 1, hk⟩)) :
    fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) - fIn (edges ⟨0, hn⟩) =
      ∑ k : Fin n, arcDiscrepancy fIn fOut (edges k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => rw [Fin.sum_univ_one, arcDiscrepancy_def]; rfl
  | succ m ih =>
    have hStep := ih (edges ∘ Fin.castSucc) (Nat.succ_pos m)
      (fun k hk ↦ hcont k.castSucc (Nat.lt_succ_of_lt hk))
    simp only [Function.comp_apply] at hStep
    have hJoin : fOut (edges ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) =
        fIn (edges ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) :=
      hcont ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ (Nat.lt_succ_self (m + 1))
    rw [Fin.sum_univ_castSucc, ← hStep, arcDiscrepancy_def]
    change fOut (edges ⟨m + 1, _⟩) - fIn (edges ⟨0, _⟩) =
      (fOut (edges ⟨m, _⟩) - fIn (edges ⟨0, _⟩)) +
        (fOut (edges ⟨m + 1, _⟩) - fIn (edges ⟨m + 1, _⟩))
    rw [hJoin]; abel

/-- Negated form of `out_sub_in_eq_sum_arcDiscrepancy`. -/
theorem in_sub_out_eq_sum_sub {n : ℕ} (edges : Fin n → ε) (fIn fOut : ε → M) (hn : 0 < n)
    (hcont : ∀ (k : Fin n) (hk : k.1 + 1 < n), fOut (edges k) = fIn (edges ⟨k.1 + 1, hk⟩)) :
    fIn (edges ⟨0, hn⟩) - fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) =
      ∑ k : Fin n, (fIn (edges k) - fOut (edges k)) := by
  have h := congrArg Neg.neg (out_sub_in_eq_sum_arcDiscrepancy edges fIn fOut hn hcont)
  rw [neg_sub, ← Finset.sum_neg_distrib] at h
  exact h.trans (Finset.sum_congr rfl fun k _ ↦ by rw [arcDiscrepancy_def, neg_sub])

/-- Steady-state endpoint invariance along a continuous edge sequence. -/
theorem out_eq_in_of_conserved {n : ℕ} (edges : Fin n → ε) (fIn fOut : ε → M) (hn : 0 < n)
    (hcont : ∀ (k : Fin n) (hk : k.1 + 1 < n), fOut (edges k) = fIn (edges ⟨k.1 + 1, hk⟩))
    (hcons : ∀ k : Fin n, fOut (edges k) = fIn (edges k)) :
    fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) = fIn (edges ⟨0, hn⟩) := by
  rw [← sub_eq_zero, out_sub_in_eq_sum_arcDiscrepancy edges fIn fOut hn hcont]
  exact Finset.sum_eq_zero fun k _ ↦ (arcDiscrepancy_eq_zero_iff fIn fOut (edges k)).mpr (hcons k)

/-- Edge-set image telescoping law for a vertex-injective serial chain with intermediate
continuity: `fOut (edges last) - fIn (edges 0)` equals the sum over `Finset.univ.image edges`. -/
theorem IsSerialChain.out_sub_in_eq_sum_image_arcDiscrepancy [DecidableEq ε]
    {n : ℕ} {nodes : Fin (n + 1) → ι} {edges : Fin n → ε} {src tgt : ε → ι}
    (h : IsSerialChain n nodes edges src tgt) (hinj : Function.Injective nodes)
    (fIn fOut : ε → M) (hn : 0 < n)
    (hcont : ∀ (k : Fin n) (hk : k.1 + 1 < n), fOut (edges k) = fIn (edges ⟨k.1 + 1, hk⟩)) :
    fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) - fIn (edges ⟨0, hn⟩) =
      ∑ e ∈ Finset.univ.image edges, arcDiscrepancy fIn fOut e := by
  rw [Finset.sum_image fun j _ k _ hjk ↦ h.injective_edges hinj hjk]
  exact SplitEndpointFlow.out_sub_in_eq_sum_arcDiscrepancy edges fIn fOut hn hcont

variable [DecidableEq ι] [DecidableEq ε]
variable {n : ℕ} {nodes : Fin (n + 1) → ι} {edges : Fin n → ε} {src tgt : ε → ι}

/-- Nodal net inflow at the head `nodes 0` of a nonempty vertex-injective serial chain. -/
theorem IsSerialChain.nodalNetInflow_head (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) (hn : 0 < n) (fIn fOut : ε → M) :
    nodalNetInflow (Finset.univ.image edges) src tgt fIn fOut (nodes 0) = -fIn (edges ⟨0, hn⟩) := by
  rw [nodalNetInflow_def, h.inEdges_head_eq_empty hinj, h.outEdges_head_eq_singleton hinj hn,
    Finset.sum_empty, Finset.sum_singleton, zero_sub]

/-- Nodal net inflow at the tail `nodes (Fin.last n)` of a nonempty vertex-injective serial
chain. -/
theorem IsSerialChain.nodalNetInflow_tail (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) (hn : 0 < n) (fIn fOut : ε → M) :
    nodalNetInflow (Finset.univ.image edges) src tgt fIn fOut (nodes (Fin.last n)) =
      fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) := by
  rw [nodalNetInflow_def, h.inEdges_tail_eq_singleton hinj hn, h.outEdges_tail_eq_empty hinj,
    Finset.sum_singleton, Finset.sum_empty, sub_zero]

/-- Nodal net inflow at an interior vertex of a vertex-injective serial chain. -/
theorem IsSerialChain.nodalNetInflow_interior (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) (fIn fOut : ε → M) (k : Fin n) (hk : k.1 + 1 < n) :
    nodalNetInflow (Finset.univ.image edges) src tgt fIn fOut
      (nodes ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩) = fOut (edges k) - fIn (edges ⟨k.1 + 1, hk⟩) := by
  have hIn : k.succ = ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩ := Fin.ext rfl
  have hOut : (⟨k.1 + 1, hk⟩ : Fin n).castSucc = ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩ := Fin.ext rfl
  rw [nodalNetInflow_def, ← hIn, h.inEdges_succ_eq_singleton hinj k, hIn, ← hOut,
    h.outEdges_castSucc_eq_singleton hinj ⟨k.1 + 1, hk⟩, Finset.sum_singleton, Finset.sum_singleton]

/-- Interior nodal balance at `nodes ⟨k + 1, _⟩` is equivalent to intermediate continuity. -/
theorem IsSerialChain.nodalNetInflow_interior_eq_zero_iff (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) (fIn fOut : ε → M) (k : Fin n) (hk : k.1 + 1 < n) :
    nodalNetInflow (Finset.univ.image edges) src tgt fIn fOut
      (nodes ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩) = 0 ↔
      fOut (edges k) = fIn (edges ⟨k.1 + 1, hk⟩) := by
  rw [h.nodalNetInflow_interior hinj fIn fOut k hk, sub_eq_zero]

/-- Telescoping law for a vertex-injective serial chain under interior nodal balance. -/
theorem IsSerialChain.out_sub_in_eq_sum_arcDiscrepancy (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) (fIn fOut : ε → M) (hn : 0 < n)
    (hbal : ∀ (k : Fin n) (hk : k.1 + 1 < n), nodalNetInflow (Finset.univ.image edges) src tgt
      fIn fOut (nodes ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩) = 0) :
    fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) - fIn (edges ⟨0, hn⟩) =
      ∑ k : Fin n, arcDiscrepancy fIn fOut (edges k) :=
  SplitEndpointFlow.out_sub_in_eq_sum_arcDiscrepancy edges fIn fOut hn
    (fun k hk ↦ (h.nodalNetInflow_interior_eq_zero_iff hinj fIn fOut k hk).mp (hbal k hk))

/-- Negated telescoping law for a vertex-injective serial chain under interior nodal balance. -/
theorem IsSerialChain.in_sub_out_eq_sum_sub (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) (fIn fOut : ε → M) (hn : 0 < n)
    (hbal : ∀ (k : Fin n) (hk : k.1 + 1 < n), nodalNetInflow (Finset.univ.image edges) src tgt
      fIn fOut (nodes ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩) = 0) :
    fIn (edges ⟨0, hn⟩) - fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) =
      ∑ k : Fin n, (fIn (edges k) - fOut (edges k)) :=
  SplitEndpointFlow.in_sub_out_eq_sum_sub edges fIn fOut hn
    (fun k hk ↦ (h.nodalNetInflow_interior_eq_zero_iff hinj fIn fOut k hk).mp (hbal k hk))

/-- Steady-state endpoint invariance for a vertex-injective serial chain under interior nodal
balance and arc conservation. -/
theorem IsSerialChain.out_eq_in_of_conserved (h : IsSerialChain n nodes edges src tgt)
    (hinj : Function.Injective nodes) (fIn fOut : ε → M) (hn : 0 < n)
    (hbal : ∀ (k : Fin n) (hk : k.1 + 1 < n), nodalNetInflow (Finset.univ.image edges) src tgt
      fIn fOut (nodes ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩) = 0)
    (hcons : ∀ k : Fin n, fOut (edges k) = fIn (edges k)) :
    fOut (edges ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) = fIn (edges ⟨0, hn⟩) :=
  SplitEndpointFlow.out_eq_in_of_conserved edges fIn fOut hn
    (fun k hk ↦ (h.nodalNetInflow_interior_eq_zero_iff hinj fIn fOut k hk).mp (hbal k hk)) hcons

end ChainTelescoping

end SerialChains

/-! ### Examples and counterexamples -/

section Examples

/-- Pointwise separation example on `Fin 2` over `ℤ`: single edge `0 → 1` with `fIn = 3` and
`fOut = 5`. -/
theorem exists_swappedNodalOutflow_ne_nodalNetOutflow :
    ∃ (src tgt : Fin 1 → Fin 2) (fIn fOut : Fin 1 → ℤ),
      arcDiscrepancy fIn fOut 0 = 2 ∧
      swappedNodalOutflow Finset.univ src tgt fIn fOut 0 ≠
        nodalNetOutflow Finset.univ src tgt fIn fOut 0 ∧
      swappedNodalOutflow Finset.univ src tgt fIn fOut 1 ≠
        nodalNetOutflow Finset.univ src tgt fIn fOut 1 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 3, fun _ ↦ 5, by decide, by decide, by decide⟩

/-- Global separation example on `Fin 2` over `ℤ`: swapped sum `+2` vs. genuine sum `-2`. -/
theorem exists_sum_swappedNodalOutflow_ne_sum_nodalNetOutflow :
    ∃ (src tgt : Fin 1 → Fin 2) (fIn fOut : Fin 1 → ℤ),
      (∀ e ∈ (Finset.univ : Finset (Fin 1)), src e ∈ (Finset.univ : Finset (Fin 2)) ∧
        tgt e ∈ (Finset.univ : Finset (Fin 2))) ∧
      ∑ v : Fin 2, swappedNodalOutflow Finset.univ src tgt fIn fOut v = 2 ∧
      ∑ v : Fin 2, nodalNetOutflow Finset.univ src tgt fIn fOut v = -2 ∧
      ∑ v : Fin 2, swappedNodalOutflow Finset.univ src tgt fIn fOut v ≠
        ∑ v : Fin 2, nodalNetOutflow Finset.univ src tgt fIn fOut v :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 3, fun _ ↦ 5,
    fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by decide, by decide, by decide⟩

/-- Conservative flow example on `Fin 2` over `ℤ`: with `fIn = fOut = 4`, swapped and genuine
nodal outflows coincide everywhere and sum to `0`. -/
theorem exists_conserved_swappedNodalOutflow_eq_nodalNetOutflow :
    ∃ (src tgt : Fin 1 → Fin 2) (fIn fOut : Fin 1 → ℤ),
      (∀ e : Fin 1, fOut e = fIn e ∧ fIn e ≠ 0) ∧
      (∀ v : Fin 2, swappedNodalOutflow Finset.univ src tgt fIn fOut v =
        nodalNetOutflow Finset.univ src tgt fIn fOut v) ∧
      ∑ v : Fin 2, nodalNetOutflow Finset.univ src tgt fIn fOut v = 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 4,
    fun _ ↦ ⟨rfl, by norm_num⟩, fun _ ↦ rfl, by decide⟩

/-- Concrete example of `IsSerialChain` on `Fin 3` (`0 → 1 → 2`) over `ℤ`, verifying interior
nodal balance (`5 - 5 = 0`) and telescoping `9 - 2 = (5 - 2) + (9 - 5) = 7`. -/
theorem exists_nontrivial_isSerialChain :
    ∃ (nodes : Fin 3 → Fin 3) (edges : Fin 2 → Fin 2) (src tgt : Fin 2 → Fin 3)
      (fIn fOut : Fin 2 → ℤ),
      Function.Injective nodes ∧ IsSerialChain 2 nodes edges src tgt ∧
      nodalNetInflow (Finset.univ.image edges) src tgt fIn fOut (nodes 1) = 0 ∧
      fOut (edges 1) - fIn (edges 0) = ∑ k : Fin 2, arcDiscrepancy fIn fOut (edges k) ∧
      fOut (edges 1) - fIn (edges 0) = 7 :=
  ⟨id, id, Fin.castSucc, Fin.succ, fun k ↦ if k.1 = 0 then 2 else 5,
    fun k ↦ if k.1 = 0 then 5 else 9,
    Function.injective_id, fun _ ↦ ⟨rfl, rfl⟩, by decide, by decide, by decide⟩

/-- Example of a vertex-injective configuration on `Fin 3` (`0 → 1 ← 2`) failing
`IsSerialChain`. -/
theorem exists_nontrivial_not_isSerialChain :
    ∃ (nodes : Fin 3 → Fin 3) (edges : Fin 2 → Fin 2) (src tgt : Fin 2 → Fin 3),
      Function.Injective nodes ∧ ¬ IsSerialChain 2 nodes edges src tgt :=
  ⟨id, id, fun k ↦ if k.1 = 0 then 0 else 2, fun _ ↦ 1, Function.injective_id,
    fun h ↦ absurd (h 1).1 (by decide)⟩

/-- Sharpness counterexample for `Function.Injective nodes` in
`IsSerialChain.out_sub_in_eq_sum_image_arcDiscrepancy`: the `2`-cycle walk `0 → 1 → 0 → 1`
satisfies `IsSerialChain` and intermediate continuity, yet `1 ≠ 0`. -/
theorem exists_isSerialChain_not_injective_image_sum_ne :
    ∃ (nodes : Fin 4 → Fin 2) (edges : Fin 3 → Fin 2) (src tgt : Fin 2 → Fin 2)
      (fIn fOut : Fin 2 → ℤ),
      IsSerialChain 3 nodes edges src tgt ∧ ¬ Function.Injective nodes ∧
      (∀ (k : Fin 3) (hk : k.1 + 1 < 3), fOut (edges k) = fIn (edges ⟨k.1 + 1, hk⟩)) ∧
      fOut (edges ⟨2, by omega⟩) - fIn (edges ⟨0, by omega⟩) = 1 ∧
      ∑ e ∈ Finset.univ.image edges, arcDiscrepancy fIn fOut e = 0 ∧
      fOut (edges ⟨2, by omega⟩) - fIn (edges ⟨0, by omega⟩) ≠
        ∑ e ∈ Finset.univ.image edges, arcDiscrepancy fIn fOut e := by
  refine ⟨fun k ↦ if k.1 % 2 = 0 then 0 else 1, fun k ↦ if k.1 % 2 = 0 then 0 else 1, id,
    fun e ↦ if e.1 = 0 then 1 else 0, fun e ↦ if e.1 = 0 then 0 else 1,
    fun e ↦ if e.1 = 0 then 1 else 0, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · rw [isSerialChain_iff]; decide
  · intro hinj; exact absurd (hinj rfl : (0 : Fin 4) = 2) (by decide)
  · decide

end Examples

end PaperLib.SplitEndpointFlow
