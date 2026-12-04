/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Commuting Graphs of Lie Algebras

For a Lie algebra `L` over a commutative ring `R` with center `LieAlgebra.center R L`, the
*commuting graph* `Γ(L)` (`LieAlgebra.commutingGraph R L`, following Wang and Xia (2017)) is
the simple graph whose vertex set consists of all noncentral elements `{x : L // x ∉ center R L}`
and in which two vertices are adjacent if and only if they are distinct and commute
(`⁅(u : L), (v : L)⁆ = 0`).

All definitions and results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Carrier, adjacency, and abelian degeneracy**: `LieAlgebra.commutingGraph`, its `@[simp]`
   and definitional adjacency characterizations, decidable adjacency, emptiness/nonemptiness of the
   noncentral vertex set via `IsLieAbelian`, and disconnectedness when `L` is abelian.
2. **Central-translation and unit-scaling invariance**: stability of `L \ Z(L)` under addition
   of central elements and scaling by `Rˣ`, vanishing of `⁅x, (c : R) • x + z⁆` for `c : Rˣ`
   and `z ∈ center R L`, and reachability / connected-component invariance between `u` and
   `(c : R) • (u : L) + z` in `Γ(L)`.
3. **Functoriality under `LieEquiv`**: preservation of `LieAlgebra.center`, the induced graph
   isomorphism `LieEquiv.commutingGraphIso`, functoriality for `refl`/`symm`/`trans`, and invariance
   of connectivity, extended diameter, diameter, and the `Nat.card` of connected components.
4. **Disconnected solvable and nilpotent benchmarks**: over any integral domain `K`, exact center
   characterizations and disconnectedness of `Γ(L)` for both the two-dimensional nonabelian
   affine-line Lie algebra `TauCeti.LieAlgebra.AffineLine K` and the three-dimensional Heisenberg
   Lie algebra `TauCeti.heisenberg K`.

## Main definitions

* `LieAlgebra.commutingGraph`: the simple graph on `{x : L // x ∉ LieAlgebra.center R L}` where
  distinct elements are adjacent iff their Lie bracket vanishes.
* `LieAlgebra.instDecidableRelCommutingGraphAdj`: decidable adjacency when `[DecidableEq L]`.
* `LieEquiv.commutingGraphIso`: canonical graph isomorphism
  `LieAlgebra.commutingGraph R L₁ ≃g LieAlgebra.commutingGraph R L₂` induced by `e : L₁ ≃ₗ⁅R⁆ L₂`.

## Main results

* `LieAlgebra.commutingGraph_def`, `LieAlgebra.commutingGraph_adj`,
  `LieAlgebra.commutingGraph_adj_mk`: definitional and `@[simp]`/`@[grind]` adjacency API.
* `LieAlgebra.isEmpty_noncentral_iff`, `LieAlgebra.nonempty_noncentral_iff`,
  `LieAlgebra.not_connected_commutingGraph_of_isLieAbelian`: abelianness equivalence for empty
  vertex set and disconnectedness.
* `LieAlgebra.add_center_not_mem_center`, `LieAlgebra.units_smul_not_mem_center`,
  `LieAlgebra.units_smul_add_center_not_mem_center`, `LieAlgebra.lie_units_smul_add_center_self`,
  `LieAlgebra.reachable_commutingGraph_units_smul_add_center`,
  `LieAlgebra.connectedComponentMk_units_smul_add_center`: central-translation and unit-scaling
  invariance on noncentral elements and connected components.
* `LieEquiv.map_mem_center_iff`, `LieEquiv.coe_commutingGraphIso_apply`,
  `LieEquiv.coe_commutingGraphIso_symm_apply`, `LieEquiv.commutingGraphIso_refl`,
  `LieEquiv.commutingGraphIso_symm`, `LieEquiv.commutingGraphIso_trans`,
  `LieEquiv.commutingGraph_connected_iff`, `LieEquiv.commutingGraph_ediam_eq`,
  `LieEquiv.commutingGraph_diam_eq`, `LieEquiv.natCard_connectedComponent_commutingGraph_eq`:
  isomorphism invariance and metric/connectivity functoriality.
* `LieAlgebra.mem_center_affineLine_iff`, `LieAlgebra.dilation_not_mem_center_affineLine`,
  `LieAlgebra.translation_not_mem_center_affineLine`,
  `LieAlgebra.not_reachable_commutingGraph_dilation_translation`,
  `LieAlgebra.not_connected_commutingGraph_affineLine`: center and disconnectedness of the
  affine-line Lie algebra `TauCeti.LieAlgebra.AffineLine K`.
* `LieAlgebra.mem_center_heisenberg_iff`, `LieAlgebra.heisenbergX_not_mem_center`,
  `LieAlgebra.heisenbergY_not_mem_center`,
  `LieAlgebra.not_reachable_commutingGraph_heisenbergX_heisenbergY`,
  `LieAlgebra.not_connected_commutingGraph_heisenberg`: center and disconnectedness of the
  three-dimensional Heisenberg Lie algebra `TauCeti.heisenberg K`.

## References

* D. Wang and C. Xia, *Diameters of the Commuting Graphs of Simple Lie Algebras*, J. Lie Theory
  **27** (2017), no. 1, 139–154, `doi:10.5802/jolt.937`.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer-Verlag, New York, 1972, `doi:10.1007/978-1-4612-6398-2`.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Elements of Mathematics,
  Springer-Verlag, Berlin, 1998, ISBN `3-540-64242-0`.

## Tags

Lie algebra, commuting graph, center, Lie isomorphism, affine-line Lie algebra, Heisenberg algebra
-/

public section

universe u v w

namespace LieAlgebra

/-! ### Carrier, Adjacency, and Abelian Degeneracy -/

section Defs

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The commuting graph $\Gamma(L)$ of an `R`-Lie algebra `L`: its vertices are the noncentral
elements `{x : L // x ∉ LieAlgebra.center R L}`, and two vertices are adjacent if and only if
their underlying elements in `L` are distinct and commute (`⁅(u : L), (v : L)⁆ = 0`). -/
@[expose] def commutingGraph : SimpleGraph {x : L // x ∉ LieAlgebra.center R L} where
  Adj u v := (u : L) ≠ (v : L) ∧ ⁅(u : L), (v : L)⁆ = 0
  symm.symm _ _ h := ⟨h.1.symm, by rw [← lie_skew, h.2, neg_zero]⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `LieAlgebra.commutingGraph`. -/
theorem commutingGraph_def :
    commutingGraph R L =
      { Adj := fun u v ↦ (u : L) ≠ (v : L) ∧ ⁅(u : L), (v : L)⁆ = 0
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by rw [← lie_skew, h.2, neg_zero]⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Decidable adjacency instance for `LieAlgebra.commutingGraph`. -/
instance instDecidableRelCommutingGraphAdj [DecidableEq L] :
    DecidableRel (commutingGraph R L).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u : L) ≠ (v : L) ∧ ⁅(u : L), (v : L)⁆ = 0))

end Defs

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Two noncentral elements are adjacent in `LieAlgebra.commutingGraph R L` if and only if they are
distinct in `L` and their Lie bracket vanishes. -/
@[simp, grind =]
theorem commutingGraph_adj {u v : {x : L // x ∉ center R L}} :
    (commutingGraph R L).Adj u v ↔ (u : L) ≠ (v : L) ∧ ⁅(u : L), (v : L)⁆ = 0 :=
  Iff.rfl

/-- Adjacency in `LieAlgebra.commutingGraph R L` on explicit subtype constructors `⟨x, hx⟩` and
`⟨y, hy⟩`. -/
@[grind =]
theorem commutingGraph_adj_mk {x y : L} (hx : x ∉ center R L) (hy : y ∉ center R L) :
    (commutingGraph R L).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ x ≠ y ∧ ⁅x, y⁆ = 0 :=
  Iff.rfl

/-- The vertex type `{x : L // x ∉ center R L}` of `commutingGraph R L` is empty if and only if `L`
is an abelian Lie algebra. -/
theorem isEmpty_noncentral_iff :
    IsEmpty {x : L // x ∉ center R L} ↔ IsLieAbelian L := by
  rw [isEmpty_subtype, isLieAbelian_iff_center_eq_top (R := R) (L := L), eq_top_iff]
  exact ⟨fun h x _ ↦ Classical.not_not.mp (h x), fun h x hx ↦ hx (h (LieSubmodule.mem_top x))⟩

/-- The vertex type `{x : L // x ∉ center R L}` of `commutingGraph R L` is nonempty if and only if
`L` is not abelian. -/
theorem nonempty_noncentral_iff :
    Nonempty {x : L // x ∉ center R L} ↔ ¬ IsLieAbelian L := by
  rw [← not_isEmpty_iff, isEmpty_noncentral_iff]

/-- The commuting graph of an abelian Lie algebra is not connected, because its vertex set is
empty. -/
theorem not_connected_commutingGraph_of_isLieAbelian [IsLieAbelian L] :
    ¬ (commutingGraph R L).Connected :=
  fun h ↦ nonempty_noncentral_iff.mp h.nonempty ‹IsLieAbelian L›

/-! ### Central-Translation and Unit-Scaling Invariance -/

/-- Translating a noncentral element of `L` by a central element preserves noncentrality. -/
theorem add_center_not_mem_center {x z : L} (hx : x ∉ center R L) (hz : z ∈ center R L) :
    x + z ∉ center R L :=
  fun h ↦ hx (add_sub_cancel_right x z ▸ sub_mem h hz)

/-- Scaling a noncentral element of `L` by a unit `c : Rˣ` preserves noncentrality. -/
theorem units_smul_not_mem_center (c : Rˣ) {x : L} (hx : x ∉ center R L) :
    (c : R) • x ∉ center R L := by
  intro h
  refine hx ?_
  simpa [smul_smul] using (center R L).smul_mem (↑c⁻¹ : R) h

/-- Scaling a noncentral element of `L` by a unit `c : Rˣ` and translating by a central element
preserves noncentrality. -/
theorem units_smul_add_center_not_mem_center (c : Rˣ) {x z : L}
    (hx : x ∉ center R L) (hz : z ∈ center R L) :
    (c : R) • x + z ∉ center R L :=
  add_center_not_mem_center (units_smul_not_mem_center c hx) hz

/-- Any element `x : L` commutes with `(c : R) • x + z` whenever `c : Rˣ` and `z ∈ center R L`. -/
theorem lie_units_smul_add_center_self (c : Rˣ) (x : L) {z : L} (hz : z ∈ center R L) :
    ⁅x, (c : R) • x + z⁆ = 0 := by
  rw [lie_add, lie_smul, lie_self, smul_zero, zero_add, hz x]

/-- Every noncentral vertex `u` of `commutingGraph R L` can reach `(c : R) • u + z` for any unit
`c : Rˣ` and central element `z ∈ center R L` (in zero steps when equal and one edge when
distinct). -/
theorem reachable_commutingGraph_units_smul_add_center (c : Rˣ)
    (u : {x : L // x ∉ center R L}) {z : L} (hz : z ∈ center R L) :
    (commutingGraph R L).Reachable u
      ⟨(c : R) • (u : L) + z, units_smul_add_center_not_mem_center c u.2 hz⟩ := by
  classical
  let v : {x : L // x ∉ center R L} :=
    ⟨(c : R) • (u : L) + z, units_smul_add_center_not_mem_center c u.2 hz⟩
  change (commutingGraph R L).Reachable u v
  by_cases huv : (u : L) = (v : L)
  · rw [Subtype.ext huv]
  · exact SimpleGraph.Adj.reachable ⟨huv, lie_units_smul_add_center_self c u.1 hz⟩

/-- Unit scaling and central translation preserve the connected component of any vertex in
`commutingGraph R L`. -/
theorem connectedComponentMk_units_smul_add_center (c : Rˣ)
    (u : {x : L // x ∉ center R L}) {z : L} (hz : z ∈ center R L) :
    (commutingGraph R L).connectedComponentMk
        ⟨(c : R) • (u : L) + z, units_smul_add_center_not_mem_center c u.2 hz⟩ =
      (commutingGraph R L).connectedComponentMk u :=
  SimpleGraph.ConnectedComponent.sound
    (reachable_commutingGraph_units_smul_add_center c u hz).symm

end Basic

end LieAlgebra

/-! ### Functoriality under `LieEquiv` -/

namespace LieEquiv

section Functoriality

variable {R : Type u} {L₁ : Type v} {L₂ : Type w}
  [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]

/-- A Lie algebra isomorphism preserves membership in `LieAlgebra.center`. -/
theorem map_mem_center_iff (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) :
    e x ∈ LieAlgebra.center R L₂ ↔ x ∈ LieAlgebra.center R L₁ := by
  simp only [LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h y ↦ (map_eq_zero_iff e e.injective).mp ?_, fun h y ↦ ?_⟩
  · rw [e.map_lie, h (e y)]
  · rw [← e.apply_symm_apply y, ← e.map_lie, h, map_zero]

/-- The graph isomorphism between commuting graphs induced by a Lie algebra isomorphism
`e : L₁ ≃ₗ⁅R⁆ L₂`. -/
@[expose] def commutingGraphIso (e : L₁ ≃ₗ⁅R⁆ L₂) :
    LieAlgebra.commutingGraph R L₁ ≃g LieAlgebra.commutingGraph R L₂ where
  toFun u := ⟨e u.1, mt (e.map_mem_center_iff u.1).mp u.2⟩
  invFun v := ⟨e.symm v.1, mt (e.symm.map_mem_center_iff v.1).mp v.2⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_rel_iff' {u v} := by
    simp [LieAlgebra.commutingGraph_adj, ← e.map_lie]

/-- Coercion to `L₂` of `LieEquiv.commutingGraphIso` acts by `e`. -/
@[simp]
theorem coe_commutingGraphIso_apply (e : L₁ ≃ₗ⁅R⁆ L₂)
    (u : {x : L₁ // x ∉ LieAlgebra.center R L₁}) :
    ((e.commutingGraphIso u : {y : L₂ // y ∉ LieAlgebra.center R L₂}) : L₂) = e (u : L₁) :=
  rfl

/-- Coercion to `L₁` of `(LieEquiv.commutingGraphIso e).symm` acts by `e.symm`. -/
@[simp]
theorem coe_commutingGraphIso_symm_apply (e : L₁ ≃ₗ⁅R⁆ L₂)
    (v : {y : L₂ // y ∉ LieAlgebra.center R L₂}) :
    ((e.commutingGraphIso.symm v : {x : L₁ // x ∉ LieAlgebra.center R L₁}) : L₁) =
      e.symm (v : L₂) :=
  rfl

/-- The identity Lie equivalence induces the identity graph isomorphism on `commutingGraph`. -/
@[simp]
theorem commutingGraphIso_refl :
    (LieEquiv.refl : L₁ ≃ₗ⁅R⁆ L₁).commutingGraphIso = SimpleGraph.Iso.refl := by
  ext u
  rfl

/-- Symmetry commutes with `LieEquiv.commutingGraphIso`. -/
@[simp]
theorem commutingGraphIso_symm (e : L₁ ≃ₗ⁅R⁆ L₂) :
    e.symm.commutingGraphIso = e.commutingGraphIso.symm := by
  ext v
  rfl

/-- Composition of Lie equivalences commutes with `LieEquiv.commutingGraphIso`. -/
@[simp]
theorem commutingGraphIso_trans {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃]
    (e₁ : L₁ ≃ₗ⁅R⁆ L₂) (e₂ : L₂ ≃ₗ⁅R⁆ L₃) :
    (e₁.trans e₂).commutingGraphIso = e₁.commutingGraphIso.trans e₂.commutingGraphIso := by
  ext u
  rfl

/-- Isomorphic Lie algebras have equiconnected commuting graphs. -/
theorem commutingGraph_connected_iff (e : L₁ ≃ₗ⁅R⁆ L₂) :
    (LieAlgebra.commutingGraph R L₁).Connected ↔ (LieAlgebra.commutingGraph R L₂).Connected :=
  e.commutingGraphIso.connected_iff

/-- Isomorphic Lie algebras have equal extended commuting-graph diameters. -/
theorem commutingGraph_ediam_eq (e : L₁ ≃ₗ⁅R⁆ L₂) :
    (LieAlgebra.commutingGraph R L₁).ediam = (LieAlgebra.commutingGraph R L₂).ediam :=
  le_antisymm
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦
      (e.commutingGraphIso.edist_eq u v).symm.trans_le SimpleGraph.edist_le_ediam)
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦
      (e.commutingGraphIso.symm.edist_eq u v).symm.trans_le SimpleGraph.edist_le_ediam)

/-- Isomorphic Lie algebras have equal commuting-graph diameters. -/
theorem commutingGraph_diam_eq (e : L₁ ≃ₗ⁅R⁆ L₂) :
    (LieAlgebra.commutingGraph R L₁).diam = (LieAlgebra.commutingGraph R L₂).diam :=
  congrArg ENat.toNat e.commutingGraph_ediam_eq

/-- Isomorphic Lie algebras have the same `Nat.card` of commuting-graph connected components. -/
theorem natCard_connectedComponent_commutingGraph_eq (e : L₁ ≃ₗ⁅R⁆ L₂) :
    Nat.card (LieAlgebra.commutingGraph R L₁).ConnectedComponent =
      Nat.card (LieAlgebra.commutingGraph R L₂).ConnectedComponent :=
  Nat.card_congr e.commutingGraphIso.connectedComponentEquiv

end Functoriality

end LieEquiv

/-! ### Concrete Disconnected Benchmarks: Affine-Line and Heisenberg Lie Algebras -/

namespace LieAlgebra

section AffineLine

open TauCeti.LieAlgebra TauCeti.LieAlgebra.AffineLine

/-- Over any commutative ring `K`, the center of the two-dimensional nonabelian Lie algebra
`TauCeti.LieAlgebra.AffineLine K` is trivial: an element is central if and only if it is `0`. -/
theorem mem_center_affineLine_iff {K : Type u} [CommRing K] {u : AffineLine K} :
    u ∈ center K (AffineLine K) ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rw [LieModule.mem_maxTrivSubmodule] at hu
    have h₁ := congrArg Prod.snd (hu (translation K))
    have h₂ := congrArg Prod.snd (hu (dilation K))
    simp only [snd_lie, fst_translation, zero_mul, snd_translation, one_mul, zero_sub,
      Prod.snd_zero, neg_eq_zero] at h₁
    simp only [snd_lie, fst_dilation, one_mul, snd_dilation, zero_mul, sub_zero,
      Prod.snd_zero] at h₂
    exact AffineLine.ext h₁ h₂
  · rintro rfl
    exact zero_mem _

/-- Over a nontrivial commutative ring `K`, the dilation generator `(1, 0)` of `AffineLine K` is
noncentral. -/
theorem dilation_not_mem_center_affineLine {K : Type u} [CommRing K] [Nontrivial K] :
    dilation K ∉ center K (AffineLine K) := by
  rw [mem_center_affineLine_iff]
  intro h
  have h1 := congrArg Prod.fst h
  simp at h1

/-- Over a nontrivial commutative ring `K`, the translation generator `(0, 1)` of `AffineLine K` is
noncentral. -/
theorem translation_not_mem_center_affineLine {K : Type u} [CommRing K] [Nontrivial K] :
    translation K ∉ center K (AffineLine K) := by
  rw [mem_center_affineLine_iff]
  exact translation_ne_zero K

private lemma fst_eq_zero_of_walk_affineLine {K : Type u} [CommRing K] [IsDomain K]
    {u v : {x : AffineLine K // x ∉ center K (AffineLine K)}}
    (p : (commutingGraph K (AffineLine K)).Walk u v) (hu : (u : AffineLine K).1 = 0) :
    (v : AffineLine K).1 = 0 := by
  induction p with
  | nil => exact hu
  | @cons a b _c hab _ ih =>
    apply ih
    have ha0 : (a : AffineLine K) ≠ 0 := mt mem_center_affineLine_iff.mpr a.2
    have ha2 : (a : AffineLine K).2 ≠ 0 := fun h2 ↦ ha0 (AffineLine.ext hu h2)
    have hcomm := (congrArg Prod.snd (commutingGraph_adj.mp hab).2)
    simp only [snd_lie, hu, zero_mul, zero_sub, Prod.snd_zero, neg_eq_zero, mul_eq_zero] at hcomm
    exact hcomm.resolve_left ha2

/-- Over any integral domain `K`, the dilation and translation generators of `AffineLine K` lie in
distinct connected components of `commutingGraph K (AffineLine K)`. -/
theorem not_reachable_commutingGraph_dilation_translation {K : Type u} [CommRing K] [IsDomain K] :
    ¬ (commutingGraph K (AffineLine K)).Reachable
        ⟨dilation K, dilation_not_mem_center_affineLine⟩
        ⟨translation K, translation_not_mem_center_affineLine⟩ := by
  intro h
  obtain ⟨p⟩ := h.symm
  have h1 := fst_eq_zero_of_walk_affineLine p fst_translation
  simp at h1

/-- Over any integral domain `K`, the commuting graph of the two-dimensional nonabelian solvable
Lie algebra `TauCeti.LieAlgebra.AffineLine K` is not connected. -/
theorem not_connected_commutingGraph_affineLine {K : Type u} [CommRing K] [IsDomain K] :
    ¬ (commutingGraph K (AffineLine K)).Connected :=
  fun h ↦ not_reachable_commutingGraph_dilation_translation (h _ _)

end AffineLine

section Heisenberg

open TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any commutative ring `K`, an element `A` of the three-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg K` is central if and only if both superdiagonal entries `A 0 1` and `A 1 2`
vanish. -/
theorem mem_center_heisenberg_iff {K : Type u} [CommRing K] {A : heisenberg K} :
    A ∈ center K (heisenberg K) ↔
      (A : Matrix (Fin 3) (Fin 3) K) 0 1 = 0 ∧
        (A : Matrix (Fin 3) (Fin 3) K) 1 2 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h
    have hy := h (heisenbergY K)
    have hx := h (heisenbergX K)
    rw [lie_eq_smul_heisenbergZ, smul_heisenbergZ_eq_zero_iff] at hx hy
    simp only [coe_heisenbergX, coe_heisenbergY, Matrix.single_apply] at hx hy
    constructor
    · simpa using hy
    · simpa using hx
  · rintro ⟨h01, h12⟩ B
    rw [lie_eq_smul_heisenbergZ, h01, h12]
    simp

/-- Over a nontrivial commutative ring `K`, the generator `heisenbergX K = E₀₁` of
`TauCeti.heisenberg K` is noncentral. -/
theorem heisenbergX_not_mem_center {K : Type u} [CommRing K] [Nontrivial K] :
    heisenbergX K ∉ center K (heisenberg K) := by
  rw [mem_center_heisenberg_iff]
  rintro ⟨h01, -⟩
  simp at h01

/-- Over a nontrivial commutative ring `K`, the generator `heisenbergY K = E₁₂` of
`TauCeti.heisenberg K` is noncentral. -/
theorem heisenbergY_not_mem_center {K : Type u} [CommRing K] [Nontrivial K] :
    heisenbergY K ∉ center K (heisenberg K) := by
  rw [mem_center_heisenberg_iff]
  rintro ⟨-, h12⟩
  simp at h12

private lemma entry_one_two_eq_zero_of_walk_heisenberg {K : Type u} [CommRing K] [IsDomain K]
    {u v : {x : heisenberg K // x ∉ center K (heisenberg K)}}
    (p : (commutingGraph K (heisenberg K)).Walk u v)
    (hu : ((u : heisenberg K) : Matrix (Fin 3) (Fin 3) K) 1 2 = 0) :
    ((v : heisenberg K) : Matrix (Fin 3) (Fin 3) K) 1 2 = 0 := by
  induction p with
  | nil => exact hu
  | @cons a b _c hab _ ih =>
    apply ih
    have ha01 : ((a : heisenberg K) : Matrix (Fin 3) (Fin 3) K) 0 1 ≠ 0 := fun h01 ↦
      a.2 (mem_center_heisenberg_iff.mpr ⟨h01, hu⟩)
    have hcomm := (commutingGraph_adj.mp hab).2
    rw [lie_eq_smul_heisenbergZ, smul_heisenbergZ_eq_zero_iff, hu, mul_zero, sub_zero,
      mul_eq_zero] at hcomm
    exact hcomm.resolve_left ha01

/-- Over any integral domain `K`, the generators `heisenbergX K` and `heisenbergY K` lie in
distinct connected components of `commutingGraph K (TauCeti.heisenberg K)`. -/
theorem not_reachable_commutingGraph_heisenbergX_heisenbergY {K : Type u} [CommRing K]
    [IsDomain K] :
    ¬ (commutingGraph K (heisenberg K)).Reachable
        ⟨heisenbergX K, heisenbergX_not_mem_center⟩
        ⟨heisenbergY K, heisenbergY_not_mem_center⟩ := by
  intro h
  obtain ⟨p⟩ := h
  have h12 : ((heisenbergX K : heisenberg K) : Matrix (Fin 3) (Fin 3) K) 1 2 = 0 := by
    simp
  have hy := entry_one_two_eq_zero_of_walk_heisenberg p h12
  simp at hy

/-- Over any integral domain `K`, the commuting graph of the three-dimensional nilpotent Heisenberg
Lie algebra `TauCeti.heisenberg K` is not connected. -/
theorem not_connected_commutingGraph_heisenberg {K : Type u} [CommRing K] [IsDomain K] :
    ¬ (commutingGraph K (heisenberg K)).Connected :=
  fun h ↦ not_reachable_commutingGraph_heisenbergX_heisenbergY (h _ _)

end Heisenberg

end LieAlgebra
