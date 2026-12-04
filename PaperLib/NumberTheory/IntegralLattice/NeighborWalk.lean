/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.LinearAlgebra.IntegralLattice.Neighbor.Isotropic
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.D8Plus.Isometry
public import TauCeti.NumberTheory.IntegralLattice.Genus

import TauCeti.LinearAlgebra.IntegralLattice.Neighbor.Two
import TauCeti.NumberTheory.IntegralLattice.EvenUnimodularGenus
import TauCeti.NumberTheory.IntegralLattice.Neighbor
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Kneser Neighbor Graphs, Walk Invariants, Isotropic Existence, and the Rank-`16` Bridge

This module organizes Kneser's `p`-neighbor relation on integral symmetric lattices in a rational
vector space `V` into an undirected simple graph `PaperLib.IntegralLattice.neighborGraph`, proves
functoriality and walk-level arithmetic/genus invariance, establishes universal odd-prime isotropic
neighbor existence in rank `≥ 4` via finite-field quadric point counts, and constructs an explicit
`2`-neighbor edge in rank `16` between `D₁₆⁺` and a lattice isometric to `E₈ ⊕ E₈`. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IntegralLattice.neighborGraph`, `PaperLib.IntegralLattice.IsNeighborReachable`,
  `PaperLib.IntegralLattice.IsEvenNeighborReachable`: Kneser's `p`-neighbor simple graph and its
  walk and even-walk reachability relations.
* `PaperLib.IntegralLattice.neighborGraphIso`: simple-graph isomorphism induced by lattice
  transport along `f : V ≃ₗ[ℚ] W`.
* `PaperLib.IntegralLattice.d16PlusFirstBlockOnes`,
  `PaperLib.IntegralLattice.d16PlusTwoNeighbor`,
  `PaperLib.IntegralLattice.e8PowTwoGlueVector`,
  `PaperLib.IntegralLattice.e8PowTwoIsometryD16PlusTwoNeighbor`: explicit rank-`16` `2`-neighbor
  of `D₁₆⁺` and its isometry with `E₈ ⊕ E₈`.

## Main results

* `PaperLib.IntegralLattice.IsNeighborReachable.form_eq`,
  `PaperLib.IntegralLattice.IsNeighborReachable.signature_eq`,
  `PaperLib.IntegralLattice.IsNeighborReachable.finrank_eq`,
  `PaperLib.IntegralLattice.IsNeighborReachable.determinant_eq`,
  `PaperLib.IntegralLattice.IsNeighborReachable.discriminant_eq`,
  `PaperLib.IntegralLattice.IsNeighborReachable.isUnimodular_iff`,
  `PaperLib.IntegralLattice.IsNeighborReachable.isPosDef_iff`,
  `PaperLib.IntegralLattice.IsNeighborReachable.isNondegenerate_iff`,
  `PaperLib.IntegralLattice.IsNeighborReachable.sameGenus`,
  `PaperLib.IntegralLattice.IsNeighborReachable.isEven_iff`: invariants along `p`-neighbor walks.
* `PaperLib.IntegralLattice.exists_isotropic_mod_prime_of_four_le_finrank`,
  `PaperLib.IntegralLattice.exists_adj_neighborGraph_of_four_le_finrank`: universal existence of
  primitive mod-`p` isotropic vectors and same-genus `p`-neighbor edges at odd primes
  `p ∤ L.discriminant` in rank `≥ 4`.
* `PaperLib.IntegralLattice.adj_checkerboardPlusLattice_d16PlusTwoNeighbor`,
  `PaperLib.IntegralLattice.isEmpty_isometry_checkerboardPlusLattice_d16PlusTwoNeighbor`:
  explicit rank-`16` `2`-neighbor edge between `D₁₆⁺` and a non-isometric copy of `E₈ ⊕ E₈`.

## References

* M. Kneser, *Klassenzahlen definiter quadratischer Formen* (1957), Archiv der Mathematik 8,
  241--250, §§1--2.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms* (1973), Springer, Chapter II.
* [J.-P. Serre, *A Course in Arithmetic*][serre1973] (1973), Graduate Texts in Mathematics 7,
  Chapter V, §1.4 and §2, MR344216.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Chapter 8, §6, doi:10.1007/978-1-4757-2103-4, ISBN
  0-387-97329-X.
* R. Lidl and H. Niederreiter, *Finite Fields* (1997), Encyclopedia of Mathematics and its
  Applications 20, Theorems 6.26 and 6.27.
* M. Kneser, *Quadratische Formen* (2002), Springer, §28.
-/

public section

namespace PaperLib.IntegralLattice

open Finset Matrix Module
open TauCeti
open TauCeti.IntegralLattice

/-! ### Kneser `p`-Neighbor Graph and Reachability -/

section NeighborGraph

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- The **Kneser `p`-neighbor graph** on the integral symmetric lattices in a rational vector space
`V`: two lattices `L` and `M` are adjacent when `L ≠ M` and `L.IsNeighbor M p`. -/
def neighborGraph (p : ℕ) : SimpleGraph (IntegralLattice V) where
  Adj L M := L ≠ M ∧ L.IsNeighbor M p
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `neighborGraph V p`. -/
theorem neighborGraph_def (p : ℕ) :
    neighborGraph V p =
      { Adj := fun L M ↦ L ≠ M ∧ L.IsNeighbor M p
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  (rfl)

/-- At `p = 0`, no two integral lattices are `0`-neighbors, so `neighborGraph V 0` is empty. -/
@[simp]
theorem neighborGraph_zero_eq_bot : neighborGraph V 0 = ⊥ := by
  ext L M
  simp only [SimpleGraph.bot_adj, iff_false]
  exact fun h ↦ h.2.ne_zero rfl

/-- At `p = 1`, `1`-neighbors are equal (`isNeighbor_one_iff`), so irreflexivity forces
`neighborGraph V 1` to have no edges. -/
@[simp]
theorem neighborGraph_one_eq_bot : neighborGraph V 1 = ⊥ := by
  ext L M
  change (L ≠ M ∧ L.IsNeighbor M 1) ↔ False
  simp

variable {V}

/-- Two lattices are adjacent in `neighborGraph V p` iff they are distinct Kneser `p`-neighbors. -/
@[simp, grind =]
theorem neighborGraph_adj {p : ℕ} {L M : IntegralLattice V} :
    (neighborGraph V p).Adj L M ↔ L ≠ M ∧ L.IsNeighbor M p :=
  (Iff.rfl)

/-- For `p ≠ 1`, irreflexivity holds automatically for Kneser `p`-neighbors because
`[L : L ∩ L] = 1 ≠ p`, so adjacency in `neighborGraph V p` coincides with `IsNeighbor`. -/
theorem neighborGraph_adj_iff_isNeighbor_of_ne_one {p : ℕ} (hp : p ≠ 1)
    {L M : IntegralLattice V} :
    (neighborGraph V p).Adj L M ↔ L.IsNeighbor M p := by
  rw [neighborGraph_adj, and_iff_right_iff_imp]
  rintro h rfl
  exact hp (by simpa using h.relIndex_inf_left.symm)

/-- Two integral lattices `L` and `M` in `V` are **`p`-neighbor reachable** if they are connected
by a finite walk in `neighborGraph V p`. -/
def IsNeighborReachable (p : ℕ) (L M : IntegralLattice V) : Prop :=
  (neighborGraph V p).Reachable L M

/-- Definitional equation for `IsNeighborReachable p L M`. -/
theorem isNeighborReachable_def (p : ℕ) (L M : IntegralLattice V) :
    IsNeighborReachable p L M = (neighborGraph V p).Reachable L M :=
  (rfl)

/-- Two lattices are `p`-neighbor reachable iff they are reachable in `neighborGraph V p`. -/
@[simp, grind =]
theorem isNeighborReachable_iff {p : ℕ} {L M : IntegralLattice V} :
    IsNeighborReachable p L M ↔ (neighborGraph V p).Reachable L M :=
  (Iff.rfl)

/-- Every integral lattice is `p`-neighbor reachable from itself. -/
@[refl]
theorem IsNeighborReachable.refl {p : ℕ} (L : IntegralLattice V) :
    IsNeighborReachable p L L :=
  SimpleGraph.Reachable.refl L

/-- `p`-neighbor reachability is symmetric. -/
@[symm]
theorem IsNeighborReachable.symm {p : ℕ} {L M : IntegralLattice V}
    (h : IsNeighborReachable p L M) : IsNeighborReachable p M L :=
  SimpleGraph.Reachable.symm h

/-- Symmetry equivalence for `p`-neighbor reachability. -/
theorem isNeighborReachable_comm {p : ℕ} {L M : IntegralLattice V} :
    IsNeighborReachable p L M ↔ IsNeighborReachable p M L :=
  ⟨IsNeighborReachable.symm, IsNeighborReachable.symm⟩

/-- `p`-neighbor reachability is transitive. -/
@[trans]
theorem IsNeighborReachable.trans {p : ℕ} {L M N : IntegralLattice V}
    (hLM : IsNeighborReachable p L M) (hMN : IsNeighborReachable p M N) :
    IsNeighborReachable p L N :=
  SimpleGraph.Reachable.trans hLM hMN

/-- Every Kneser `p`-neighbor pair is `p`-neighbor reachable: for `L = M` by the empty walk, and
for `L ≠ M` by a single edge in `neighborGraph V p`. -/
theorem IsNeighborReachable.of_isNeighbor {p : ℕ} {L M : IntegralLattice V}
    (h : L.IsNeighbor M p) : IsNeighborReachable p L M := by
  rcases eq_or_ne L M with rfl | hne
  · exact .refl L
  · exact SimpleGraph.Adj.reachable ⟨hne, h⟩

/-- Two integral lattices are `0`-neighbor reachable iff they are equal. -/
theorem isNeighborReachable_zero_iff {L M : IntegralLattice V} :
    IsNeighborReachable 0 L M ↔ L = M := by
  simp [isNeighborReachable_iff]

/-- Two integral lattices are `1`-neighbor reachable iff they are equal. -/
theorem isNeighborReachable_one_iff {L M : IntegralLattice V} :
    IsNeighborReachable 1 L M ↔ L = M := by
  simp [isNeighborReachable_iff]

/-- Two integral lattices `L` and `M` in `V` are **evenly `p`-neighbor reachable** if there exists
a finite walk from `L` to `M` in `neighborGraph V p` every vertex of whose support is an even
lattice. -/
def IsEvenNeighborReachable (p : ℕ) (L M : IntegralLattice V) : Prop :=
  ∃ w : (neighborGraph V p).Walk L M, ∀ N ∈ w.support, N.IsEven

/-- Definitional equation for `IsEvenNeighborReachable p L M`. -/
theorem isEvenNeighborReachable_def (p : ℕ) (L M : IntegralLattice V) :
    IsEvenNeighborReachable p L M =
      (∃ w : (neighborGraph V p).Walk L M, ∀ N ∈ w.support, N.IsEven) :=
  (rfl)

/-- Two lattices are evenly `p`-neighbor reachable iff they are joined by a walk in
`neighborGraph V p` whose support consists of even lattices. -/
@[grind =]
theorem isEvenNeighborReachable_iff {p : ℕ} {L M : IntegralLattice V} :
    IsEvenNeighborReachable p L M ↔
      ∃ w : (neighborGraph V p).Walk L M, ∀ N ∈ w.support, N.IsEven :=
  (Iff.rfl)

/-- Every even integral lattice is evenly `p`-neighbor reachable from itself. -/
theorem IsEvenNeighborReachable.refl {p : ℕ} {L : IntegralLattice V} (hL : L.IsEven) :
    IsEvenNeighborReachable p L L :=
  ⟨.nil, by simp [hL]⟩

/-- Even `p`-neighbor reachability is symmetric. -/
@[symm]
theorem IsEvenNeighborReachable.symm {p : ℕ} {L M : IntegralLattice V}
    (h : IsEvenNeighborReachable p L M) : IsEvenNeighborReachable p M L := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, fun N hN ↦ hw N (by simpa using hN)⟩

/-- Symmetry equivalence for even `p`-neighbor reachability. -/
theorem isEvenNeighborReachable_comm {p : ℕ} {L M : IntegralLattice V} :
    IsEvenNeighborReachable p L M ↔ IsEvenNeighborReachable p M L :=
  ⟨IsEvenNeighborReachable.symm, IsEvenNeighborReachable.symm⟩

/-- Even `p`-neighbor reachability is transitive. -/
@[trans]
theorem IsEvenNeighborReachable.trans {p : ℕ} {L M N : IntegralLattice V}
    (hLM : IsEvenNeighborReachable p L M) (hMN : IsEvenNeighborReachable p M N) :
    IsEvenNeighborReachable p L N := by
  obtain ⟨w₁, hw₁⟩ := hLM
  obtain ⟨w₂, hw₂⟩ := hMN
  refine ⟨w₁.append w₂, fun K hK ↦ ?_⟩
  rcases (w₁.mem_support_append_iff w₂).mp hK with h1 | h2
  · exact hw₁ K h1
  · exact hw₂ K h2

/-- Even `p`-neighbor reachability implies `p`-neighbor reachability. -/
theorem IsEvenNeighborReachable.to_isNeighborReachable {p : ℕ} {L M : IntegralLattice V}
    (h : IsEvenNeighborReachable p L M) : IsNeighborReachable p L M := by
  obtain ⟨w, -⟩ := h
  exact ⟨w⟩

/-- The starting lattice of an even `p`-neighbor walk is even. -/
theorem IsEvenNeighborReachable.isEven_left {p : ℕ} {L M : IntegralLattice V}
    (h : IsEvenNeighborReachable p L M) : L.IsEven := by
  obtain ⟨w, hw⟩ := h
  exact hw L w.start_mem_support

/-- The ending lattice of an even `p`-neighbor walk is even. -/
theorem IsEvenNeighborReachable.isEven_right {p : ℕ} {L M : IntegralLattice V}
    (h : IsEvenNeighborReachable p L M) : M.IsEven := by
  obtain ⟨w, hw⟩ := h
  exact hw M w.end_mem_support

/-- Two even lattices adjacent in `neighborGraph V p` are evenly `p`-neighbor reachable. -/
theorem IsEvenNeighborReachable.of_adj {p : ℕ} {L M : IntegralLattice V}
    (hadj : (neighborGraph V p).Adj L M) (hL : L.IsEven) (hM : M.IsEven) :
    IsEvenNeighborReachable p L M := by
  refine ⟨hadj.toWalk, fun N hN ↦ ?_⟩
  simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl <;> assumption

/-- Two even Kneser `p`-neighbor lattices are evenly `p`-neighbor reachable. -/
theorem IsEvenNeighborReachable.of_isNeighbor {p : ℕ} {L M : IntegralLattice V}
    (h : L.IsNeighbor M p) (hL : L.IsEven) (hM : M.IsEven) :
    IsEvenNeighborReachable p L M := by
  rcases eq_or_ne L M with rfl | hne
  · exact .refl hL
  · exact .of_adj ⟨hne, h⟩ hL hM

end NeighborGraph

/-! ### Functoriality and Walk Invariants of Kneser Neighbor Graphs -/

section FunctorialityAndInvariants

variable {V W U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U]

private lemma transport_symm_transport (L : IntegralLattice V) (f : V ≃ₗ[ℚ] W) :
    (L.transport f).transport f.symm = L := by
  have h : ((L.transportIsometry f : Isometry L (L.transport f)) : V ≃ₗ[ℚ] W) = f :=
    LinearEquiv.ext (L.transportIsometry_apply f)
  simpa only [h] using (L.transportIsometry f).transport_symm_eq

private lemma transport_trans (L : IntegralLattice V) (f : V ≃ₗ[ℚ] W) (g : W ≃ₗ[ℚ] U) :
    (L.transport f).transport g = L.transport (f.trans g) := by
  apply IntegralLattice.ext
  · rw [transport_carrier, transport_carrier, transport_carrier, ← Submodule.map_comp]
    rfl
  · ext x y
    simp [transport_form]

/-- Every rational linear equivalence `f : V ≃ₗ[ℚ] W` induces a canonical simple-graph isomorphism
`neighborGraph V p ≃g neighborGraph W p` via lattice transport `L ↦ L.transport f`. -/
noncomputable def neighborGraphIso (p : ℕ) (f : V ≃ₗ[ℚ] W) :
    neighborGraph V p ≃g neighborGraph W p where
  toFun L := L.transport f
  invFun M := M.transport f.symm
  left_inv L := transport_symm_transport L f
  right_inv M := by simpa using transport_symm_transport M f.symm
  map_rel_iff' {L M} := by
    have hinj : Function.Injective (fun N : IntegralLattice V ↦ N.transport f) :=
      Function.LeftInverse.injective (g := fun K ↦ K.transport f.symm)
        (fun N ↦ transport_symm_transport N f)
    simp only [Equiv.coe_fn_mk, neighborGraph_adj, hinj.ne_iff]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.transport f⟩
    have h' := h.transport f.symm
    rwa [transport_symm_transport, transport_symm_transport] at h'

/-- The underlying function of `neighborGraphIso p f` is lattice transport `L ↦ L.transport f`. -/
theorem neighborGraphIso_def (p : ℕ) (f : V ≃ₗ[ℚ] W) :
    ⇑(neighborGraphIso p f) = fun L : IntegralLattice V ↦ L.transport f :=
  (rfl)

/-- Evaluation of `neighborGraphIso p f` on a lattice `L` yields `L.transport f`. -/
@[simp, grind =]
theorem neighborGraphIso_apply (p : ℕ) (f : V ≃ₗ[ℚ] W) (L : IntegralLattice V) :
    neighborGraphIso p f L = L.transport f :=
  (rfl)

/-- Evaluation of `(neighborGraphIso p f).symm` on `M` yields `M.transport f.symm`. -/
@[simp, grind =]
theorem neighborGraphIso_symm_apply (p : ℕ) (f : V ≃ₗ[ℚ] W) (M : IntegralLattice W) :
    (neighborGraphIso p f).symm M = M.transport f.symm :=
  (rfl)

/-- The inverse graph isomorphism `(neighborGraphIso p f).symm` equals
`neighborGraphIso p f.symm`. -/
theorem neighborGraphIso_symm (p : ℕ) (f : V ≃ₗ[ℚ] W) :
    (neighborGraphIso p f).symm = neighborGraphIso p f.symm :=
  RelIso.ext fun _ ↦ rfl

/-- Transport along the identity linear equivalence induces the identity isomorphism of
`neighborGraph V p`. -/
@[simp]
theorem neighborGraphIso_refl (p : ℕ) :
    neighborGraphIso p (LinearEquiv.refl ℚ V) = SimpleGraph.Iso.refl :=
  RelIso.ext fun L ↦ L.transport_refl

/-- `neighborGraphIso p` is functorial with respect to composition of linear equivalences. -/
@[simp]
theorem neighborGraphIso_trans (p : ℕ) (f : V ≃ₗ[ℚ] W) (g : W ≃ₗ[ℚ] U) :
    (neighborGraphIso p f).trans (neighborGraphIso p g) =
      neighborGraphIso p (f.trans g) :=
  RelIso.ext fun L ↦ transport_trans L f g

/-- Lattice transport along `f : V ≃ₗ[ℚ] W` preserves and reflects `p`-neighbor reachability. -/
theorem isNeighborReachable_transport_iff (f : V ≃ₗ[ℚ] W) {p : ℕ} {L M : IntegralLattice V} :
    IsNeighborReachable p (L.transport f) (M.transport f) ↔ IsNeighborReachable p L M :=
  (neighborGraphIso p f).reachable_iff

private lemma IsEvenNeighborReachable.transport (f : V ≃ₗ[ℚ] W) {p : ℕ}
    {L M : IntegralLattice V} (h : IsEvenNeighborReachable p L M) :
    IsEvenNeighborReachable p (L.transport f) (M.transport f) := by
  obtain ⟨w, hw⟩ := h
  induction w with
  | @nil N => exact .refl ((N.transportIsometry f).isEven_iff.mp (hw N (by simp)))
  | @cons A B C hadj w' ih =>
    have hA : (A.transport f).IsEven :=
      (A.transportIsometry f).isEven_iff.mp (hw A (by simp))
    have hB : (B.transport f).IsEven :=
      (B.transportIsometry f).isEven_iff.mp (hw B (by simp))
    have hadj' : (neighborGraph W p).Adj (A.transport f) (B.transport f) :=
      (neighborGraphIso p f).map_adj_iff.mpr hadj
    exact (IsEvenNeighborReachable.of_adj hadj' hA hB).trans
      (ih fun N hN ↦ hw N (List.mem_cons_of_mem _ hN))

/-- Lattice transport along `f : V ≃ₗ[ℚ] W` preserves and reflects even `p`-neighbor
reachability. -/
theorem isEvenNeighborReachable_transport_iff (f : V ≃ₗ[ℚ] W) {p : ℕ} {L M : IntegralLattice V} :
    IsEvenNeighborReachable p (L.transport f) (M.transport f) ↔
      IsEvenNeighborReachable p L M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transport f⟩
  have h' := h.transport f.symm
  rwa [transport_symm_transport, transport_symm_transport] at h'

namespace IsNeighborReachable

variable {p : ℕ} {L M : IntegralLattice V}

/-- Two `p`-neighbor reachable lattices carry the exact same ambient rational bilinear form. -/
theorem form_eq (h : IsNeighborReachable p L M) : L.form = M.form := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.form_eq.trans ih

/-- Two `p`-neighbor reachable lattices have identical bilinear radicals in `V`. -/
theorem radical_eq (h : IsNeighborReachable p L M) : L.radical = M.radical := by
  ext x
  simp only [mem_radical_iff, h.form_eq]

/-- Two `p`-neighbor reachable lattices have equal real signatures `(n₊, n₀, n₋)`. -/
theorem signature_eq (h : IsNeighborReachable p L M) : L.signature = M.signature := by
  simp only [signature, TauCeti.IntegralLattice.sigPos, sigNull, TauCeti.IntegralLattice.sigNeg,
    h.form_eq]
  rw [h.radical_eq]

/-- Two `p`-neighbor reachable lattices have equal `ℤ`-ranks. -/
theorem finrank_eq (h : IsNeighborReachable p L M) :
    Module.finrank ℤ L = Module.finrank ℤ M :=
  L.finrank_eq_of_signature_eq h.signature_eq

/-- Two `p`-neighbor reachable lattices have equal signed Gram determinants. -/
theorem determinant_eq (h : IsNeighborReachable p L M) : L.determinant = M.determinant := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.determinant_eq.trans ih

/-- Two `p`-neighbor reachable lattices have equal discriminants. -/
theorem discriminant_eq (h : IsNeighborReachable p L M) : L.discriminant = M.discriminant := by
  rw [discriminant_def, discriminant_def, h.determinant_eq]

/-- Unimodularity is invariant along arbitrary `p`-neighbor walks. -/
theorem isUnimodular_iff (h : IsNeighborReachable p L M) :
    L.IsUnimodular ↔ M.IsUnimodular := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.isUnimodular_iff.trans ih

/-- Positive definiteness is invariant along arbitrary `p`-neighbor walks. -/
theorem isPosDef_iff (h : IsNeighborReachable p L M) : L.IsPosDef ↔ M.IsPosDef := by
  simp only [IsPosDef, h.form_eq]

/-- Nondegeneracy is invariant along arbitrary `p`-neighbor walks. -/
theorem isNondegenerate_iff (h : IsNeighborReachable p L M) :
    L.IsNondegenerate ↔ M.IsNondegenerate := by
  refine ⟨fun ⟨hL⟩ ↦ ⟨h.form_eq ▸ hL⟩, fun ⟨hM⟩ ↦ ⟨h.form_eq.symm ▸ hM⟩⟩

/-- When `p` is coprime to `2 * |det L|`, every lattice `p`-neighbor reachable from `L` belongs
to the genus of `L`. -/
theorem sameGenus (h : IsNeighborReachable p L M)
    (hp : p.Coprime (2 * L.determinant.natAbs)) : L.SameGenus M := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SameGenus.refl _
  | @cons A B _ hadj _ ih =>
    exact (hadj.2.sameGenus hp).trans (ih (by rwa [← hadj.2.determinant_eq]))

/-- When `p` is coprime to `2 * |det L|`, parity (`IsEven`) is preserved along arbitrary
`p`-neighbor walks from `L`. -/
theorem isEven_iff (h : IsNeighborReachable p L M)
    (hp : p.Coprime (2 * L.determinant.natAbs)) : L.IsEven ↔ M.IsEven :=
  (h.sameGenus hp).isEven_iff

end IsNeighborReachable

end FunctorialityAndInvariants

/-! ### Universal Odd-Prime Isotropic Neighbor Existence in Rank at Least Four -/

section IsotropicExistence

/-- Over `ZMod p` for an odd prime `p`, every nondegenerate symmetric `n × n` matrix in rank
`n ≥ 4` has strictly more than one solution to `x ⬝ᵥ A *ᵥ x = 0`. -/
private lemma card_quadric_zero_gt_one {p n : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) (hn : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    1 < #{x : Fin n → ZMod p | x ⬝ᵥ A *ᵥ x = 0} := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp₂
  suffices h : (1 : ℤ) < (#{x : Fin n → ZMod p | x ⬝ᵥ A *ᵥ x = 0} : ℤ) by exact_mod_cast h
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · -- Step 1: Even rank `n = 2 * m + 2` (`m ≥ 1`).
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hcard : Fintype.card (Fin n) = 2 * m + 2 := by rw [Fintype.card_fin]; omega
    rw [hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two hchar hdet hcard 0]
    simp only [ZMod.card, ↓reduceIte]
    have hχ_ge : -1 ≤ quadraticChar (ZMod p) ((-1) ^ (m + 1) * A.det) := by
      have hne : (-1 : ZMod p) ^ (m + 1) * A.det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet
      rcases quadraticChar_dichotomy hne with h1 | hneg1 <;> omega
    have hpm_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by omega) m
    have hmul_ge : -((p : ℤ) ^ m * ((p : ℤ) - 1)) ≤
        quadraticChar (ZMod p) ((-1) ^ (m + 1) * A.det) * (p : ℤ) ^ m * ((p : ℤ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hχ_ge
        (mul_nonneg hpm_pos.le (show (0 : ℤ) ≤ (p : ℤ) - 1 by omega))
      linarith
    have hpm_ge : (p : ℤ) ≤ (p : ℤ) ^ m := by
      simpa using pow_le_pow_right₀ (a := (p : ℤ)) (by omega) hm1
    have hfactor : (p : ℤ) ^ (2 * m + 1) - (p : ℤ) ^ m * ((p : ℤ) - 1) =
        (p : ℤ) ^ m * ((p : ℤ) ^ m * (p : ℤ) - (p : ℤ) + 1) := by ring
    have hinner : (7 : ℤ) ≤ (p : ℤ) ^ m * (p : ℤ) - (p : ℤ) + 1 := by
      have hp2 := mul_le_mul_of_nonneg_right hpm_ge (show (0 : ℤ) ≤ p by omega)
      nlinarith
    nlinarith
  · -- Step 2: Odd rank `n = 2 * k + 1` (`k ≥ 2`).
    have hcard : Fintype.card (Fin n) = 2 * k + 1 := by rw [Fintype.card_fin]; omega
    rw [hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_one hchar hdet hcard 0]
    simp only [ZMod.card, mul_zero, quadraticChar_zero, zero_mul, add_zero]
    have hpk : (3 : ℤ) ^ 4 ≤ (p : ℤ) ^ (2 * k) :=
      (pow_le_pow_left₀ (by norm_num) (by omega) 4).trans (pow_le_pow_right₀ (by omega) (by omega))
    linarith [show (3 : ℤ) ^ 4 = 81 by norm_num]

/-- **Existence of primitive mod-`p` isotropic vectors in rank at least four.** Let `L` be an
integral lattice in `V` of `ℤ`-rank `n ≥ 4`, and let `p` be an odd prime not dividing
`L.discriminant`. Then there exists a lattice vector `v : L` outside `p L`
(`(p : ℚ)⁻¹ • (v : V) ∉ L.carrier`) whose integral norm is divisible by `p`. -/
theorem exists_isotropic_mod_prime_of_four_le_finrank {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hrank : 4 ≤ Module.finrank ℤ L) {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hdisc : ¬ p ∣ L.discriminant) :
    ∃ v : L, (p : ℤ) ∣ L.integralNorm v ∧ (p : ℚ)⁻¹ • (v : V) ∉ L.carrier := by
  let hfact : Fact p.Prime := ⟨hp⟩
  -- Step 1: Reduce the Gram matrix mod `p` and find a nonzero isotropic vector over `ZMod p`.
  let b := Module.finBasis ℤ L
  let G := L.gramMatrix b
  let A : Matrix (Fin (Module.finrank ℤ L)) (Fin (Module.finrank ℤ L)) (ZMod p) :=
    (Int.castRingHom (ZMod p)).mapMatrix G
  have hAdet : A.det ≠ 0 := by
    rw [← RingHom.map_det, Int.coe_castRingHom, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hdvd ↦ hdisc <| by
      rw [L.discriminant_eq_natAbs_gramDet b, gramDet_def]
      exact Int.natCast_dvd.mp hdvd
  let S : Finset (Fin (Module.finrank ℤ L) → ZMod p) := {x | x ⬝ᵥ A *ᵥ x = 0}
  have hcard : 1 < #S := card_quadric_zero_gt_one hp₂ hrank A ((L.isSymm_gramMatrix b).map _) hAdet
  have hne_sub : (S \ {0}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle1 : #S ≤ 1 := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans
      (by simp)
    omega
  obtain ⟨x, hx_sdiff⟩ := hne_sub
  obtain ⟨hx_mem, hx_ne⟩ := Finset.mem_sdiff.mp hx_sdiff
  rw [Finset.mem_singleton] at hx_ne
  simp only [S, mem_filter, mem_univ, true_and] at hx_mem
  -- Step 2: Lift the nonzero `ZMod p`-solution to `v ∈ L \ p L` with `p ∣ L.integralNorm v`.
  let c : Fin (Module.finrank ℤ L) → ℤ := fun i ↦ (x i).val
  let v : L := b.equivFun.symm c
  refine ⟨v, ?_, ?_⟩
  · have hnorm : L.integralNorm v = c ⬝ᵥ G *ᵥ c := by
      rw [integralNorm_apply, ← LinearMap.BilinForm.dotProduct_toMatrix_mulVec b L.integralForm,
        ← L.gramMatrix_eq_toMatrix b]
    rw [hnorm, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : ((c ⬝ᵥ G *ᵥ c : ℤ) : ZMod p) = x ⬝ᵥ A *ᵥ x := by
      simp only [dotProduct, mulVec, A, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom, c, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast, hx_mem]
  · intro hmem
    have hne_i : ∃ i, x i ≠ 0 := by
      by_contra! hall
      exact hx_ne (funext hall)
    obtain ⟨i, hi⟩ := hne_i
    let w : L := ⟨(p : ℚ)⁻¹ • (v : V), hmem⟩
    have hvw : v = (p : ℤ) • w := Subtype.ext (by simp [w, ← Nat.cast_smul_eq_nsmul ℚ, hp.ne_zero])
    have hrepr := congr_arg (fun u : L ↦ b.equivFun u i) hvw
    rw [congr_fun (b.equivFun.apply_symm_apply c) i, map_zsmul, Pi.smul_apply, smul_eq_mul] at hrepr
    have hdvd : (p : ℤ) ∣ c i := ⟨b.equivFun w i, hrepr⟩
    refine hi ?_
    rw [← ZMod.natCast_zmod_val (x i)]
    simpa [c] using (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).mpr hdvd

/-- **Universal odd-prime neighbor existence in rank at least four.** Let `L` be an integral
lattice in `V` of `ℤ`-rank `n ≥ 4`, and let `p` be an odd prime not dividing `L.discriminant`.
Then `L` admits an adjacent vertex `M` in `neighborGraph V p` belonging to `SameGenus L` and
preserving evenness (`L.IsEven → M.IsEven`). -/
theorem exists_adj_neighborGraph_of_four_le_finrank {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hrank : 4 ≤ Module.finrank ℤ L) {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hdisc : ¬ p ∣ L.discriminant) :
    ∃ M : IntegralLattice V, (neighborGraph V p).Adj L M ∧ L.SameGenus M ∧
      (L.IsEven → M.IsEven) := by
  obtain ⟨v, hv_dvd, hv_notMem⟩ :=
    exists_isotropic_mod_prime_of_four_le_finrank L hrank hp hp₂ hdisc
  obtain ⟨M, hM_neigh, -, hM_even⟩ :=
    L.exists_isNeighbor_of_not_dvd_discriminant hp hp₂ hdisc hv_dvd hv_notMem
  have hadj : (neighborGraph V p).Adj L M :=
    (neighborGraph_adj_iff_isNeighbor_of_ne_one hp.ne_one).mpr hM_neigh
  have hcop2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hp₂ ((Nat.le_of_dvd (by decide) hdvd).antisymm hp.two_le)
  have hcop_det : p.Coprime L.determinant.natAbs := by
    rw [← discriminant_def]
    exact hp.coprime_iff_not_dvd.mpr hdisc
  exact ⟨M, hadj, hM_neigh.sameGenus (hcop2.mul_right hcop_det), hM_even⟩

end IsotropicExistence

/-! ### Explicit Rank-`16` `2`-Neighbor Bridge Between `D₁₆⁺` and `E₈ ⊕ E₈` -/

section Rank16Bridge

/-- The vector in `ℚ¹⁶` equal to `g` on the `8`-coordinate block `a : Fin 2` and `0` on the
complementary block. -/
private def d16BlockVec (a : Fin 2) (g : Fin 8 → ℚ) : Fin (8 * 2) → ℚ :=
  fun j ↦ if (e8PowIndexEquiv 2 j).1 = a then g (e8PowIndexEquiv 2 j).2 else 0

private lemma d16BlockVec_apply_symm (a b : Fin 2) (g : Fin 8 → ℚ) (i : Fin 8) :
    d16BlockVec a g ((e8PowIndexEquiv 2).symm (b, i)) = if b = a then g i else 0 := by
  simp [d16BlockVec]

private lemma sum_fin16_eq_sum_blocks (f : Fin (8 * 2) → ℚ) :
    ∑ j, f j = ∑ i, f ((e8PowIndexEquiv 2).symm (0, i)) +
      ∑ i, f ((e8PowIndexEquiv 2).symm (1, i)) := by
  rw [← (e8PowIndexEquiv 2).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma forall_exists_intCast_of_d16Blocks {x : Fin (8 * 2) → ℚ}
    (h : ∀ b i, ∃ z : ℤ, x ((e8PowIndexEquiv 2).symm (b, i)) = z) :
    ∀ j, ∃ z : ℤ, x j = z := fun j ↦ by
  rw [← (e8PowIndexEquiv 2).symm_apply_apply j]
  exact h _ _

private lemma mem_d16Plus_of_blocks {x : Fin (8 * 2) → ℚ}
    (h : ∀ b i, ∃ z : ℤ, x ((e8PowIndexEquiv 2).symm (b, i)) = z) (m : ℤ)
    (hm : ∑ j, x j = 2 * m) :
    x ∈ (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).carrier := by
  rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff _ (by decide)]
  exact Or.inl ((mem_checkerboardLattice_carrier_iff x).mpr
    ⟨forall_exists_intCast_of_d16Blocks h, m, hm⟩)

private lemma mem_d16Plus_of_sub_spinor_blocks {x : Fin (8 * 2) → ℚ}
    (h : ∀ b i, ∃ z : ℤ, x ((e8PowIndexEquiv 2).symm (b, i)) - 1 / 2 = z) (m : ℤ)
    (hm : ∑ j, (x j - 1 / 2) = 2 * m) :
    x ∈ (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).carrier := by
  rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff _ (by decide)]
  refine Or.inr ((mem_checkerboardLattice_carrier_iff _).mpr
    ⟨forall_exists_intCast_of_d16Blocks fun b i ↦ ?_, m, ?_⟩)
  · simpa only [Pi.sub_apply, checkerboardSpinor_apply] using h b i
  · simpa only [Pi.sub_apply, checkerboardSpinor_apply] using hm

/-- The isotropic glue direction `(1^8, 0^8)` inside `D₁₆⁺`, of integral norm `8`. -/
noncomputable def d16PlusFirstBlockOnes :
    checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2) :=
  ⟨fun j ↦ if (e8PowIndexEquiv 2 j).1 = 0 then 1 else 0,
    mem_d16Plus_of_blocks
      (fun b _ ↦ ⟨if b = 0 then 1 else 0, by simp⟩) 4
      (by simp only [sum_fin16_eq_sum_blocks, Equiv.apply_symm_apply]; simp; norm_num)⟩

/-- Ambient vector formula for `d16PlusFirstBlockOnes` in `ℚ¹⁶`. -/
theorem coe_d16PlusFirstBlockOnes :
    ((d16PlusFirstBlockOnes : checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) :
        Fin (8 * 2) → ℚ) =
      fun j ↦ if (e8PowIndexEquiv 2 j).1 = 0 then 1 else 0 :=
  (rfl)

/-- Coordinate formula for `d16PlusFirstBlockOnes` in the two `8`-coordinate blocks of `ℚ¹⁶`. -/
@[simp, grind =]
theorem d16PlusFirstBlockOnes_apply_symm (b : Fin 2) (i : Fin 8) :
    (d16PlusFirstBlockOnes : Fin (8 * 2) → ℚ) ((e8PowIndexEquiv 2).symm (b, i)) =
      if b = 0 then 1 else 0 := by
  rw [coe_d16PlusFirstBlockOnes]
  simp

private lemma form_d16PlusFirstBlockOnes (x : Fin (8 * 2) → ℚ) :
    (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).form d16PlusFirstBlockOnes x =
      ∑ i, x ((e8PowIndexEquiv 2).symm (0, i)) := by
  rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply, sum_fin16_eq_sum_blocks]
  simp [coe_d16PlusFirstBlockOnes]

/-- The vector `(1^8, 0^8) ∈ D₁₆⁺` has integral norm `8`. -/
@[simp]
theorem integralNorm_d16PlusFirstBlockOnes :
    (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).integralNorm d16PlusFirstBlockOnes =
      8 := by
  have h := form_d16PlusFirstBlockOnes (d16PlusFirstBlockOnes : Fin (8 * 2) → ℚ)
  rw [← integralForm_cast, ← integralNorm_apply] at h
  have h' : ((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).integralNorm
      d16PlusFirstBlockOnes : ℚ) = 8 := by
    rw [h]
    simp [coe_d16PlusFirstBlockOnes]
  exact_mod_cast h'

/-- The integral norm of `d16PlusFirstBlockOnes` is divisible by `2 ^ 2`. -/
theorem two_sq_dvd_integralNorm_d16PlusFirstBlockOnes :
    (2 : ℤ) ^ 2 ∣ (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).integralNorm
      d16PlusFirstBlockOnes := by
  rw [integralNorm_d16PlusFirstBlockOnes]
  norm_num

/-- The explicit Kneser `2`-neighbor `(D₁₆⁺)_{2, v}` of `D₁₆⁺` along `v = (1^8, 0^8)`, which
is even, unimodular, positive definite, and isometric to `E₈ ⊕ E₈`. -/
noncomputable def d16PlusTwoNeighbor : IntegralLattice (Fin (8 * 2) → ℚ) :=
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).neighbor 2 d16PlusFirstBlockOnes
    two_sq_dvd_integralNorm_d16PlusFirstBlockOnes

/-- Definitional equation for `d16PlusTwoNeighbor`. -/
theorem d16PlusTwoNeighbor_def :
    d16PlusTwoNeighbor =
      (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).neighbor 2 d16PlusFirstBlockOnes
        two_sq_dvd_integralNorm_d16PlusFirstBlockOnes :=
  (rfl)

/-- `d16PlusTwoNeighbor` shares the ambient rational bilinear form of `D₁₆⁺`. -/
@[simp]
theorem d16PlusTwoNeighbor_form :
    d16PlusTwoNeighbor.form =
      (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).form :=
  neighbor_form _

/-- `d16PlusTwoNeighbor` is a Kneser `2`-neighbor of `D₁₆⁺`. -/
theorem isNeighbor_checkerboardPlusLattice_d16PlusTwoNeighbor :
    (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).IsNeighbor d16PlusTwoNeighbor 2 := by
  let w : Fin (8 * 2) → ℚ := fun j ↦ if (e8PowIndexEquiv 2 j).2 = 0 then 1 else 0
  have hw' (b : Fin 2) (i : Fin 8) :
      w ((e8PowIndexEquiv 2).symm (b, i)) = if i = 0 then 1 else 0 := by
    simp only [w, Equiv.apply_symm_apply]
  have hw : w ∈ (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).carrier := by
    refine mem_d16Plus_of_blocks
      (fun _ i ↦ ⟨if i = 0 then 1 else 0, by rw [hw']; split_ifs <;> simp⟩) 1 ?_
    simp only [sum_fin16_eq_sum_blocks, hw']
    simp
    norm_num
  have hvw : (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).integralForm
      d16PlusFirstBlockOnes ⟨w, hw⟩ = 1 := by
    have h : (((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).integralForm
        d16PlusFirstBlockOnes ⟨w, hw⟩ : ℤ) : ℚ) = 1 := by
      rw [integralForm_cast, form_d16PlusFirstBlockOnes]
      simp [hw']
    exact_mod_cast h
  exact (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).isNeighbor_neighbor
    two_sq_dvd_integralNorm_d16PlusFirstBlockOnes (w := ⟨w, hw⟩)
    (by rw [hvw]; exact isCoprime_one_left)

/-- `D₁₆⁺` and `d16PlusTwoNeighbor` are joined by an edge in `neighborGraph (Fin (8 * 2) → ℚ) 2`. -/
theorem adj_checkerboardPlusLattice_d16PlusTwoNeighbor :
    (neighborGraph (Fin (8 * 2) → ℚ) 2).Adj
      (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) d16PlusTwoNeighbor :=
  (neighborGraph_adj_iff_isNeighbor_of_ne_one (by decide)).mpr
    isNeighbor_checkerboardPlusLattice_d16PlusTwoNeighbor

/-- `d16PlusTwoNeighbor` is an even integral lattice. -/
theorem isEven_d16PlusTwoNeighbor : d16PlusTwoNeighbor.IsEven := by
  refine (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).isEven_neighbor
    two_sq_dvd_integralNorm_d16PlusFirstBlockOnes (isEven_checkerboardPlusLattice _ _) ?_
  rw [integralNorm_d16PlusFirstBlockOnes]
  norm_num

/-- `d16PlusTwoNeighbor` is unimodular. -/
theorem isUnimodular_d16PlusTwoNeighbor : d16PlusTwoNeighbor.IsUnimodular :=
  isNeighbor_checkerboardPlusLattice_d16PlusTwoNeighbor.isUnimodular
    (isUnimodular_checkerboardPlusLattice _ _)

/-- `d16PlusTwoNeighbor` is positive definite. -/
theorem isPosDef_d16PlusTwoNeighbor : d16PlusTwoNeighbor.IsPosDef :=
  (isPosDef_neighbor_iff two_sq_dvd_integralNorm_d16PlusFirstBlockOnes).mpr
    (isPosDef_checkerboardPlusLattice _ _)

/-- `D₁₆⁺` and `d16PlusTwoNeighbor` are evenly `2`-neighbor reachable. -/
theorem isEvenNeighborReachable_checkerboardPlusLattice_d16PlusTwoNeighbor :
    IsEvenNeighborReachable 2
      (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) d16PlusTwoNeighbor :=
  IsEvenNeighborReachable.of_adj adj_checkerboardPlusLattice_d16PlusTwoNeighbor
    (isEven_checkerboardPlusLattice _ _) isEven_d16PlusTwoNeighbor

private lemma mem_d16NeighborKernel_of {x : Fin (8 * 2) → ℚ}
    (hx : x ∈ (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).carrier) (m : ℤ)
    (hm : ∑ i, x ((e8PowIndexEquiv 2).symm (0, i)) = 2 * m) :
    x ∈ (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).neighborKernel 2
      d16PlusFirstBlockOnes := by
  rw [mem_neighborKernel_iff]
  refine ⟨⟨x, hx⟩, rfl, m, ?_⟩
  have h : (((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).integralForm
      d16PlusFirstBlockOnes ⟨x, hx⟩ : ℤ) : ℚ) = 2 * m := by
    rw [integralForm_cast, form_d16PlusFirstBlockOnes, hm]
  exact_mod_cast h

private lemma mem_d16PlusTwoNeighbor_of {x : Fin (8 * 2) → ℚ}
    (hx : x ∈ (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).carrier) (m : ℤ)
    (hm : ∑ i, x ((e8PowIndexEquiv 2).symm (0, i)) = 2 * m) :
    x ∈ d16PlusTwoNeighbor.carrier :=
  (mem_neighbor_two_carrier_iff_mem_or_sub_mem _ _ x).mpr
    (Or.inl (mem_d16NeighborKernel_of hx m hm))

private lemma mem_d16PlusTwoNeighbor_of_sub {x : Fin (8 * 2) → ℚ}
    (hx : x - d16BlockVec 0 (fun _ ↦ 1 / 2) ∈
      (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).carrier) (m : ℤ)
    (hm : ∑ i, (x - d16BlockVec 0 (fun _ ↦ 1 / 2)) ((e8PowIndexEquiv 2).symm (0, i)) = 2 * m) :
    x ∈ d16PlusTwoNeighbor.carrier := by
  have h : x - (2 : ℚ)⁻¹ • (d16PlusFirstBlockOnes : Fin (8 * 2) → ℚ) =
      x - d16BlockVec 0 (fun _ ↦ 1 / 2) := by
    funext j
    rw [Pi.sub_apply, Pi.smul_apply, coe_d16PlusFirstBlockOnes, Pi.sub_apply, d16BlockVec,
      smul_eq_mul]
    by_cases hj : (e8PowIndexEquiv 2 j).1 = 0 <;> simp [hj]
  refine (mem_neighbor_two_carrier_iff_mem_or_sub_mem _ _ x).mpr (Or.inr ?_)
  rw [h]
  exact mem_d16NeighborKernel_of hx m hm

private lemma d16BlockVec_e8GlueRoot_mem (a : Fin 2) (i : Fin 8) :
    d16BlockVec a (e8GlueRoot i) ∈ d16PlusTwoNeighbor.carrier := by
  have hg := e8GlueRoot_mem_d8PlusCarrier i
  rw [mem_checkerboardPlusCarrier_iff _ (by decide), mem_checkerboardLattice_carrier_iff,
    mem_checkerboardLattice_carrier_iff] at hg
  simp only [Pi.sub_apply, checkerboardSpinor_apply] at hg
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  all_goals rcases hg with ⟨hz, m, hm⟩ | ⟨hz, m, hm⟩
  · refine mem_d16PlusTwoNeighbor_of (mem_d16Plus_of_blocks (fun b j ↦ ?_) m ?_) m ?_
    · rw [d16BlockVec_apply_symm]; split_ifs
      exacts [(hz j).imp fun _ h ↦ h, ⟨0, by simp⟩]
    · simp only [sum_fin16_eq_sum_blocks, d16BlockVec_apply_symm]; simpa using hm
    · simp only [d16BlockVec_apply_symm]; simpa using hm
  · refine mem_d16PlusTwoNeighbor_of_sub (mem_d16Plus_of_blocks (fun b j ↦ ?_) m ?_) m ?_
    · simp only [Pi.sub_apply, d16BlockVec_apply_symm]; split_ifs
      exacts [(hz j).imp fun _ h ↦ h, ⟨0, by simp⟩]
    · simp only [sum_fin16_eq_sum_blocks, Pi.sub_apply, d16BlockVec_apply_symm]; simpa using hm
    · simp only [Pi.sub_apply, d16BlockVec_apply_symm]; simpa using hm
  · refine mem_d16PlusTwoNeighbor_of (mem_d16Plus_of_blocks (fun b j ↦ ?_) m ?_) 0 ?_
    · rw [d16BlockVec_apply_symm]; split_ifs
      exacts [(hz j).imp fun _ h ↦ h, ⟨0, by simp⟩]
    · simp only [sum_fin16_eq_sum_blocks, d16BlockVec_apply_symm]; simpa using hm
    · simp only [d16BlockVec_apply_symm]; simp
  · refine mem_d16PlusTwoNeighbor_of_sub
      (mem_d16Plus_of_sub_spinor_blocks (fun b j ↦ ?_) (m - 4) ?_) (-2) ?_
    · simp only [Pi.sub_apply, d16BlockVec_apply_symm]; fin_cases b
      · exact ⟨-1, by norm_num⟩
      · simpa using hz j
    · simp only [sum_fin16_eq_sum_blocks, Pi.sub_apply, d16BlockVec_apply_symm]
      simp only [Finset.sum_sub_distrib] at hm
      simp [-e8GlueRoot_apply, Finset.sum_sub_distrib]
      linear_combination hm
    · simp only [Pi.sub_apply, d16BlockVec_apply_symm]; simp; norm_num

/-- The `k`-th simple-root glue vector of `E₈ ⊕ E₈` embedded into the two `8`-coordinate blocks
of `ℚ¹⁶`. -/
def e8PowTwoGlueVector (k : Fin (8 * 2)) : Fin (8 * 2) → ℚ :=
  fun j ↦
    if (e8PowIndexEquiv 2 j).1 = (e8PowIndexEquiv 2 k).1 then
      e8GlueRoot (e8PowIndexEquiv 2 k).2 (e8PowIndexEquiv 2 j).2
    else 0

/-- Definitional equation for `e8PowTwoGlueVector k`. -/
theorem e8PowTwoGlueVector_def (k : Fin (8 * 2)) :
    e8PowTwoGlueVector k =
      fun j ↦
        if (e8PowIndexEquiv 2 j).1 = (e8PowIndexEquiv 2 k).1 then
          e8GlueRoot (e8PowIndexEquiv 2 k).2 (e8PowIndexEquiv 2 j).2
        else 0 :=
  (rfl)

private lemma e8PowTwoGlueVector_eq_d16BlockVec (k : Fin (8 * 2)) :
    e8PowTwoGlueVector k =
      d16BlockVec (e8PowIndexEquiv 2 k).1 (e8GlueRoot (e8PowIndexEquiv 2 k).2) := by
  rfl

/-- Block-coordinate evaluation of `e8PowTwoGlueVector` via `e8PowIndexEquiv 2`. -/
@[simp, grind =]
theorem e8PowTwoGlueVector_apply_symm (a b : Fin 2) (i j : Fin 8) :
    e8PowTwoGlueVector ((e8PowIndexEquiv 2).symm (a, i)) ((e8PowIndexEquiv 2).symm (b, j)) =
      if b = a then e8GlueRoot i j else 0 := by
  simp [e8PowTwoGlueVector_def]

private lemma form_e8PowTwoGlueVector (k l : Fin (8 * 2)) :
    d16PlusTwoNeighbor.form (e8PowTwoGlueVector k) (e8PowTwoGlueVector l) =
      (e8PowLattice 2).form (Pi.basisFun ℚ _ k) (Pi.basisFun ℚ _ l) := by
  obtain ⟨⟨a, i⟩, rfl⟩ := (e8PowIndexEquiv 2).symm.surjective k
  obtain ⟨⟨b, j⟩, rfl⟩ := (e8PowIndexEquiv 2).symm.surjective l
  have key := form_e8GlueRoot_e8GlueRoot i j
  rw [checkerboardLattice_form_apply] at key
  rw [Pi.basisFun_apply, Pi.basisFun_apply, form_e8PowLattice_basisFun]
  simp only [e8PowTwoGlueVector_eq_d16BlockVec, Equiv.apply_symm_apply, d16PlusTwoNeighbor_form,
    checkerboardPlusLattice_form, checkerboardLattice_form_apply, sum_fin16_eq_sum_blocks,
    d16BlockVec_apply_symm]
  fin_cases a <;> fin_cases b <;> simp [key, -e8GlueRoot_apply]

private noncomputable def e8PowTwoGlueMap : (Fin (8 * 2) → ℚ) →ₗ[ℚ] (Fin (8 * 2) → ℚ) :=
  (Pi.basisFun ℚ (Fin (8 * 2))).constr ℚ e8PowTwoGlueVector

private lemma e8PowTwoGlueMap_basisFun (k : Fin (8 * 2)) :
    e8PowTwoGlueMap (Pi.basisFun ℚ _ k) = e8PowTwoGlueVector k :=
  (Pi.basisFun ℚ (Fin (8 * 2))).constr_basis ℚ e8PowTwoGlueVector k

private lemma form_e8PowTwoGlueMap (x y : Fin (8 * 2) → ℚ) :
    d16PlusTwoNeighbor.form (e8PowTwoGlueMap x) (e8PowTwoGlueMap y) =
      (e8PowLattice 2).form x y := by
  have h : d16PlusTwoNeighbor.form.comp e8PowTwoGlueMap e8PowTwoGlueMap =
      (e8PowLattice 2).form :=
    LinearMap.BilinForm.ext_basis (Pi.basisFun ℚ (Fin (8 * 2))) fun k l ↦ by
      rw [LinearMap.BilinForm.comp_apply, e8PowTwoGlueMap_basisFun, e8PowTwoGlueMap_basisFun,
        form_e8PowTwoGlueVector]
  rw [← h, LinearMap.BilinForm.comp_apply]

private lemma e8PowTwoGlueMap_injective : Function.Injective e8PowTwoGlueMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine (isUnimodular_e8PowLattice 2).nondegenerate.1 x fun y ↦ ?_
  rw [← form_e8PowTwoGlueMap x y, hx, map_zero, LinearMap.zero_apply]

private noncomputable def e8PowTwoGlueEquiv : (Fin (8 * 2) → ℚ) ≃ₗ[ℚ] (Fin (8 * 2) → ℚ) :=
  LinearEquiv.ofBijective e8PowTwoGlueMap
    ⟨e8PowTwoGlueMap_injective, LinearMap.injective_iff_surjective.mp e8PowTwoGlueMap_injective⟩

private lemma e8PowTwoGlueEquiv_apply (x : Fin (8 * 2) → ℚ) :
    e8PowTwoGlueEquiv x = e8PowTwoGlueMap x :=
  LinearEquiv.ofBijective_apply _ _

private lemma map_carrier_e8PowTwoGlueEquiv :
    (e8PowLattice 2).carrier.map (e8PowTwoGlueEquiv.restrictScalars ℤ).toLinearMap =
      Submodule.span ℤ (Set.range e8PowTwoGlueVector) := by
  have hrange : ⇑(e8PowTwoGlueEquiv.restrictScalars ℤ).toLinearMap ∘
      ⇑(Pi.basisFun ℚ (Fin (8 * 2))) = e8PowTwoGlueVector :=
    funext fun k ↦ (e8PowTwoGlueEquiv_apply _).trans (e8PowTwoGlueMap_basisFun k)
  rw [e8PowLattice_carrier, Submodule.map_span, ← Set.range_comp, hrange]

private lemma span_range_e8PowTwoGlueVector_le :
    Submodule.span ℤ (Set.range e8PowTwoGlueVector) ≤ d16PlusTwoNeighbor.carrier := by
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [e8PowTwoGlueVector_eq_d16BlockVec]
  exact d16BlockVec_e8GlueRoot_mem _ _

private lemma span_range_e8PowTwoGlueVector :
    Submodule.span ℤ (Set.range e8PowTwoGlueVector) = d16PlusTwoNeighbor.carrier := by
  refine le_antisymm span_range_e8PowTwoGlueVector_le fun x hx ↦ ?_
  have hxu : e8PowTwoGlueMap (e8PowTwoGlueEquiv.symm x) = x :=
    (e8PowTwoGlueEquiv_apply _).symm.trans (e8PowTwoGlueEquiv.apply_symm_apply x)
  have hdual : e8PowTwoGlueEquiv.symm x ∈ (e8PowLattice 2).dualCarrier := by
    intro y hy
    have hy' : e8PowTwoGlueMap y ∈ d16PlusTwoNeighbor.carrier :=
      span_range_e8PowTwoGlueVector_le (by rw [← map_carrier_e8PowTwoGlueEquiv]; exact ⟨y, hy,
        e8PowTwoGlueEquiv_apply y⟩)
    have hpair := d16PlusTwoNeighbor.le_dual hx (e8PowTwoGlueMap y) hy'
    rwa [← form_e8PowTwoGlueMap _ y, hxu]
  rw [← (isUnimodular_def _).mp (isUnimodular_e8PowLattice 2)] at hdual
  rw [← map_carrier_e8PowTwoGlueEquiv]
  exact ⟨e8PowTwoGlueEquiv.symm x, hdual, (e8PowTwoGlueEquiv_apply _).trans hxu⟩

/-- Explicit integral-lattice isometry from `E₈ ⊕ E₈` (`e8PowLattice 2`) onto the `2`-neighbor
`d16PlusTwoNeighbor` of `D₁₆⁺` along `(1^8, 0^8)`. -/
noncomputable def e8PowTwoIsometryD16PlusTwoNeighbor :
    Isometry (e8PowLattice 2) d16PlusTwoNeighbor where
  toIsometryEquiv :=
    { toLinearEquiv := e8PowTwoGlueEquiv
      map_app' := form_e8PowTwoGlueMap }
  map_carrier := by rw [map_carrier_e8PowTwoGlueEquiv, span_range_e8PowTwoGlueVector]

/-- Explicit coordinate-combination formula for `e8PowTwoIsometryD16PlusTwoNeighbor`. -/
theorem e8PowTwoIsometryD16PlusTwoNeighbor_apply (x : Fin (8 * 2) → ℚ) :
    e8PowTwoIsometryD16PlusTwoNeighbor x = ∑ k, x k • e8PowTwoGlueVector k := by
  change e8PowTwoGlueEquiv x = _
  rw [e8PowTwoGlueEquiv_apply, e8PowTwoGlueMap, Basis.constr_apply_fintype]
  simp [Pi.basisFun_equivFun]

/-- `e8PowTwoIsometryD16PlusTwoNeighbor` sends the `k`-th standard basis vector `Pi.single k 1` to
`e8PowTwoGlueVector k`. -/
@[simp]
theorem e8PowTwoIsometryD16PlusTwoNeighbor_basisFun (k : Fin (8 * 2)) :
    e8PowTwoIsometryD16PlusTwoNeighbor (Pi.single k (1 : ℚ)) = e8PowTwoGlueVector k := by
  change e8PowTwoGlueEquiv (Pi.single k 1) = e8PowTwoGlueVector k
  rw [e8PowTwoGlueEquiv_apply, ← Pi.basisFun_apply, e8PowTwoGlueMap_basisFun]

/-- `D₁₆⁺` and its `2`-neighbor `d16PlusTwoNeighbor` are not isometric as integral lattices. -/
theorem isEmpty_isometry_checkerboardPlusLattice_d16PlusTwoNeighbor :
    IsEmpty (Isometry (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2))
      d16PlusTwoNeighbor) :=
  ⟨fun e ↦ (isEmpty_isometry_e8PowLattice_checkerboardPlusLattice (k := 2) le_rfl).false
    (e8PowTwoIsometryD16PlusTwoNeighbor.trans e.symm)⟩

end Rank16Bridge

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- On the nontrivial ambient space `Fin (8 * 2) → ℚ`, there exist distinct integral lattices
that are `2`-neighbor reachable (and adjacent in `neighborGraph`). -/
theorem exists_nontrivial_isNeighborReachable :
    Nontrivial (Fin (8 * 2) → ℚ) ∧
      ∃ L M : IntegralLattice (Fin (8 * 2) → ℚ), L ≠ M ∧ IsNeighborReachable 2 L M :=
  ⟨inferInstance, checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2), d16PlusTwoNeighbor,
    adj_checkerboardPlusLattice_d16PlusTwoNeighbor.ne,
    adj_checkerboardPlusLattice_d16PlusTwoNeighbor.reachable⟩

/-- On the nontrivial ambient space `Fin (8 * 2) → ℚ`, `p`-neighbor reachability is
non-tautological: two lattices of unequal discriminants (such as `D₁₆⁺` and `2 • D₁₆⁺`) cannot
be `p`-neighbor reachable for any `p : ℕ`. -/
theorem exists_not_isNeighborReachable :
    Nontrivial (Fin (8 * 2) → ℚ) ∧
      ∃ L M : IntegralLattice (Fin (8 * 2) → ℚ), ∀ p : ℕ, ¬ IsNeighborReachable p L M := by
  refine ⟨inferInstance, checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2),
    (2 : ℤ) • checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2), fun p h ↦ ?_⟩
  have hdet := h.determinant_eq
  rw [determinant_smul, finrank_checkerboardPlusLattice] at hdet
  let D := checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)
  have hpos : D.determinant ≠ 0 :=
    (D.isUnimodular_iff_isUnit_determinant.mp (isUnimodular_checkerboardPlusLattice _ _)).ne_zero
  have h1 : (1 : ℤ) = (2 : ℤ) ^ (8 * 2) := mul_right_cancel₀ hpos (by simpa using hdet)
  norm_num at h1

/-- On the nontrivial ambient space `Fin (8 * 2) → ℚ`, there exist distinct even unimodular
lattices (`D₁₆⁺` and `d16PlusTwoNeighbor ≅ E₈ ⊕ E₈`) that are evenly `2`-neighbor reachable. -/
theorem exists_nontrivial_isEvenNeighborReachable :
    Nontrivial (Fin (8 * 2) → ℚ) ∧
      ∃ L M : IntegralLattice (Fin (8 * 2) → ℚ), L ≠ M ∧ IsEvenNeighborReachable 2 L M :=
  ⟨inferInstance, checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2), d16PlusTwoNeighbor,
    adj_checkerboardPlusLattice_d16PlusTwoNeighbor.ne,
    isEvenNeighborReachable_checkerboardPlusLattice_d16PlusTwoNeighbor⟩

/-- On the nontrivial ambient space `Fin 2 → ℚ`, even `p`-neighbor reachability is
non-tautological: the odd standard unit lattice `I₂` is not evenly `p`-neighbor reachable even
from itself. -/
theorem exists_not_isEvenNeighborReachable :
    Nontrivial (Fin 2 → ℚ) ∧
      ∃ L M : IntegralLattice (Fin 2 → ℚ), ∀ p : ℕ, ¬ IsEvenNeighborReachable p L M :=
  ⟨inferInstance, unitLattice (Fin 2), unitLattice (Fin 2),
    fun _ h ↦ not_isEven_unitLattice (Fin 2) h.isEven_left⟩

end Witnesses

end PaperLib.IntegralLattice
