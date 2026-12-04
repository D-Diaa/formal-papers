/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.RepresentationType.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.PositiveSemidefinite
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Gabriel
public import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.PositiveRoot

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import TauCeti.RepresentationTheory.Quiver.Reflection.Existence

/-!
# Dynkin Quivers, Euclidean Quivers, Cyclomatic Bounds, and Kac Roots

This module develops infrastructure (under standard Lean axioms) (`namespace RepresentationType`)
for the
combinatorial classification of finite quivers, cyclomatic bounds, and Kac's root system on
canonical `TauCeti` carriers:

1. **Dynkin and Euclidean quivers (`IsDynkinQuiver`, `IsEuclideanQuiver`)**:
   - `IsDynkinQuiver Q` characterizes connected finite quivers with at most one arrow between any
     two vertices (counting both directions) whose underlying simple graph is a simply-laced Dynkin
     diagram `Aₙ`, `Dₙ`, `E₆`, `E₇`, or `E₈`, bridging directly to `TauCeti.IsFiniteRepType` via
     `isFiniteRepType_iff_isDynkinQuiver`.
   - `IsEuclideanQuiver Q` covers all simply-laced affine (extended Dynkin) multigraphs: `Ã₀`
     (`OneLoop`), `Ã₁` (`Kronecker (Fin 2)` and the oriented `2`-cycle), and graphical affine
     types `Ãₙ` (`n ≥ 2`), `D̃ₙ` (`n ≥ 4`), `Ẽ₆`, `Ẽ₇`, `Ẽ₈`.
   - Proves orientation/reindexing invariance (`isDynkinQuiver_iff_of_equiv`,
     `isEuclideanQuiver_iff_of_equiv`), connectedness of Euclidean quivers, existence of a strictly
     positive null vector of the Tits form on every Euclidean quiver
     (`IsEuclideanQuiver.exists_pos_titsForm_eq_zero`), disjointness
     (`IsEuclideanQuiver.not_isDynkinQuiver`), infinite representation type
     (`IsEuclideanQuiver.not_isFiniteRepType`), and concrete positive/negative classifications on
     `OneLoop`, `Kronecker (Fin 2)`, `Kronecker Bool`, `TwoLoop`, and `Kronecker (Fin 3)`.
2. **Cyclomatic number (`quiverEdgeCount`, `cyclomaticNumber`)**:
   - Proves `IsDynkinQuiver.cyclomaticNumber_eq_zero`, `IsEuclideanQuiver.cyclomaticNumber_le_one`
     (`c = 1` in type `Ãₙ` for `n ≥ 0` and `c = 0` in types `D̃ₙ, Ẽ₆, Ẽ₇, Ẽ₈`), and
     `not_isDynkinQuiver_and_not_isEuclideanQuiver_of_two_le_cyclomaticNumber`.
3. **Kac's root system (`kacSimpleReflection`, `InKacWeylOrbit`, `HasConnectedSupport`,
   `InKacFundamentalSet`, `IsKacPositiveRealRoot`, `IsKacPositiveImaginaryRoot`,
   `IsKacPositiveRoot`)**:
   - Proves real vs. imaginary disjointness (`IsKacPositiveRealRoot.titsForm_eq_one`,
     `IsKacPositiveImaginaryRoot.titsForm_nonpos`, `IsKacPositiveRealRoot.not_imaginary`),
     unconditional Kac's theorem for positive-definite quivers over **every** field
     (`isKacPositiveRoot_iff_titsForm_eq_one_of_posDef`,
     `exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_posDef`), and the disconnected
     sharpness witness on `OneLoop ⊕ OneLoop`.

## Main declarations

- `RepresentationType.IsDynkinQuiver`, `RepresentationType.isFiniteRepType_iff_isDynkinQuiver`,
  `RepresentationType.IsEuclideanQuiver`, `RepresentationType.IsEuclideanQuiver.connected`,
  `RepresentationType.IsEuclideanQuiver.not_isDynkinQuiver`,
  `RepresentationType.IsEuclideanQuiver.not_isFiniteRepType`
- `RepresentationType.quiverEdgeCount`, `RepresentationType.cyclomaticNumber`,
  `RepresentationType.IsDynkinQuiver.cyclomaticNumber_eq_zero`,
  `RepresentationType.IsEuclideanQuiver.cyclomaticNumber_le_one`,
  `RepresentationType.not_isDynkinQuiver_and_not_isEuclideanQuiver_of_two_le_cyclomaticNumber`
- `RepresentationType.kacSimpleReflection`, `RepresentationType.InKacWeylOrbit`,
  `RepresentationType.HasConnectedSupport`, `RepresentationType.InKacFundamentalSet`,
  `RepresentationType.IsKacPositiveRealRoot`, `RepresentationType.IsKacPositiveImaginaryRoot`,
  `RepresentationType.IsKacPositiveRoot`,
  `RepresentationType.exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_posDef`
-/

@[expose] public section

namespace RepresentationType

open TauCeti CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v w v' w'

/-! ### 1. Dynkin Quivers, Euclidean Quivers, and Orientation Invariance -/

section DynkinEuclidean

variable (Q : Type v) [_root_.Quiver.{w} Q]

/-- A finite quiver `Q` is a **Dynkin quiver** if its underlying graph is connected, it has at most
one arrow between any two vertices (counting both directions, and no loops), and its underlying
simple graph is isomorphic to the diagram of a valid simply-laced Dynkin type (`Aₙ`, `Dₙ`, `E₆`,
`E₇`, `E₈`). -/
def IsDynkinQuiver [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  (Quiver.underlyingGraph Q).Connected ∧
    (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
    ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      Nonempty (Quiver.underlyingGraph Q ≃g diagramGraph t.cartanMatrix)

variable {Q}

theorem isDynkinQuiver_def [∀ a b : Q, Fintype (a ⟶ b)] :
    IsDynkinQuiver Q ↔
      (Quiver.underlyingGraph Q).Connected ∧
        (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
        ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
          Nonempty (Quiver.underlyingGraph Q ≃g diagramGraph t.cartanMatrix) :=
  Iff.rfl

@[simp, grind =]
theorem isDynkinQuiver_iff [∀ a b : Q, Fintype (a ⟶ b)] :
    IsDynkinQuiver Q ↔
      (Quiver.underlyingGraph Q).Connected ∧
        (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
        ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
          Nonempty (Quiver.underlyingGraph Q ≃g diagramGraph t.cartanMatrix) :=
  Iff.rfl

/-- Every Dynkin quiver has connected underlying graph. -/
theorem IsDynkinQuiver.connected [∀ a b : Q, Fintype (a ⟶ b)] (h : IsDynkinQuiver Q) :
    (Quiver.underlyingGraph Q).Connected :=
  h.1

/-- **Gabriel's theorem** phrased via `IsDynkinQuiver`: for a finite connected quiver `Q`,
`IsFiniteRepType k Q` holds if and only if `IsDynkinQuiver Q`. -/
theorem isFiniteRepType_iff_isDynkinQuiver [Finite Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (k : Type u) [Field k] (hconn : (Quiver.underlyingGraph Q).Connected) :
    IsFiniteRepType.{u, v, w, u} k Q ↔ IsDynkinQuiver Q := by
  rw [isDynkinQuiver_iff,
    isFiniteRepType_iff_card_hom_add_card_hom_le_one_and_exists_dynkinType_iso (k := k) hconn]
  exact ⟨fun h ↦ ⟨hconn, h⟩, fun h ↦ h.2⟩

variable (Q) in
/-- A finite quiver `Q` is a **Euclidean** (or **extended Dynkin**) **quiver** if its underlying
undirected multigraph belongs to one of the simply-laced affine Dynkin types `Ãₙ` (`n ≥ 0`),
`D̃ₙ` (`n ≥ 4`), `Ẽ₆`, `Ẽ₇`, or `Ẽ₈`:
- type `Ã₀`: a single vertex with a single loop (`OneLoop`);
- type `Ã₁`: two vertices, no loops, and two arrows between them in either orientation;
- graphical affine type (`Ãₙ` for `n ≥ 2`, `D̃ₙ` for `n ≥ 4`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈`): at most one
  arrow between any pair of vertices and underlying simple graph isomorphic to a valid graphical
  `AffineDynkinType`. -/
def IsEuclideanQuiver [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  (Fintype.card Q = 1 ∧ ∀ i : Q, Fintype.card (i ⟶ i) = 1) ∨
    (Fintype.card Q = 2 ∧ (∀ i : Q, IsEmpty (i ⟶ i)) ∧
      ∀ a b : Q, a ≠ b → Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) = 2) ∨
    ((∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
      ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧
        Nonempty (Quiver.underlyingGraph Q ≃g t.graph))

theorem isEuclideanQuiver_def [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    IsEuclideanQuiver Q ↔
      (Fintype.card Q = 1 ∧ ∀ i : Q, Fintype.card (i ⟶ i) = 1) ∨
        (Fintype.card Q = 2 ∧ (∀ i : Q, IsEmpty (i ⟶ i)) ∧
          ∀ a b : Q, a ≠ b → Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) = 2) ∨
        ((∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
          ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧
            Nonempty (Quiver.underlyingGraph Q ≃g t.graph)) :=
  Iff.rfl

@[simp, grind =]
theorem isEuclideanQuiver_iff [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    IsEuclideanQuiver Q ↔
      (Fintype.card Q = 1 ∧ ∀ i : Q, Fintype.card (i ⟶ i) = 1) ∨
        (Fintype.card Q = 2 ∧ (∀ i : Q, IsEmpty (i ⟶ i)) ∧
          ∀ a b : Q, a ≠ b → Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) = 2) ∨
        ((∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
          ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧
            Nonempty (Quiver.underlyingGraph Q ≃g t.graph)) :=
  Iff.rfl

/-- Every Euclidean quiver has connected underlying simple graph. -/
theorem IsEuclideanQuiver.connected [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (h : IsEuclideanQuiver Q) : (Quiver.underlyingGraph Q).Connected := by
  rcases h with ⟨h1, _⟩ | ⟨h2, _, hadj⟩ | ⟨_, t, ht, _, ⟨φ⟩⟩
  · have hne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨fun u v ↦ by rw [hsub.elim u v]⟩
  · have hne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun u v ↦ ?_⟩
    rcases eq_or_ne u v with rfl | huv
    · rfl
    · have hsum := hadj u v huv
      have hed : Nonempty (u ⟶ v) ∨ Nonempty (v ⟶ u) := by
        by_contra hnone
        push Not at hnone
        have c1 : Fintype.card (u ⟶ v) = 0 := Fintype.card_eq_zero_iff.mpr hnone.1
        have c2 : Fintype.card (v ⟶ u) = 0 := Fintype.card_eq_zero_iff.mpr hnone.2
        omega
      exact (Quiver.underlyingGraph_adj.mpr ⟨huv, hed⟩).reachable
  · have htconn := AffineDynkinType.graph_connected ht
    have hne : Nonempty Q := ⟨φ.symm 0⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := htconn.preconnected (φ u) (φ v)
    exact ⟨(w.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)⟩

/-- Every Euclidean quiver admits a strictly positive integral vector `δ` on which the Tits form
vanishes (`titsForm Q δ = 0`). -/
theorem IsEuclideanQuiver.exists_pos_titsForm_eq_zero [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (h : IsEuclideanQuiver Q) :
    ∃ δ : Q → ℤ, (∀ i : Q, 0 < δ i) ∧ titsForm Q δ = 0 := by
  classical
  rcases h with ⟨h1, hloop⟩ | ⟨h2, hloop, hadj⟩ | ⟨hle, t, ht, hg, ⟨φ⟩⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    have hne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    let u0 := Classical.arbitrary Q
    have huniv : Finset.univ = ({u0} : Finset Q) :=
      (Finset.eq_univ_of_card _ (by rw [Finset.card_singleton, h1])).symm
    rw [titsForm_def, eulerForm_eq_sum_card]
    simp [huniv, hloop u0]
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    obtain ⟨u, v, huv, huniv⟩ : ∃ u v : Q, u ≠ v ∧ Finset.univ = ({u, v} : Finset Q) := by
      have hnt : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne Q
      have hsub : ({u, v} : Finset Q) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, h2])
      exact ⟨u, v, huv, hsub.symm⟩
    rw [titsForm_def, eulerForm_eq_sum_card]
    have hdiag : (∑ _x : Q, (1 : ℤ) * 1) = 2 := by
      rw [Finset.sum_const, Finset.card_univ, h2]
      norm_num
    have hhom : (∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (1 * 1)) = 2 := by
      simp only [mul_one, huniv]
      rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
      have cuu : Fintype.card (u ⟶ u) = 0 := Fintype.card_eq_zero_iff.mpr (hloop u)
      have cvv : Fintype.card (v ⟶ v) = 0 := Fintype.card_eq_zero_iff.mpr (hloop v)
      have htot := hadj u v huv
      omega
    linarith
  · refine ⟨fun i ↦ t.marks (φ i), fun i ↦ AffineDynkinType.marks_pos (φ i), ?_⟩
    let δ : Q → ℤ := fun i ↦ t.marks (φ i)
    have hbal : ∀ i : Q, titsPolarForm Q δ (Pi.single i 1) = 0 := by
      intro i
      rw [titsPolarForm_single_right]
      have hgraph : ∑ j ∈ (Quiver.underlyingGraph Q).neighborFinset i, δ j =
          ∑ v : Q, ((Fintype.card (i ⟶ v) : ℤ) + (Fintype.card (v ⟶ i) : ℤ)) * δ v := by
        have hpart : ∑ v : Q, ((Fintype.card (i ⟶ v) : ℤ) + (Fintype.card (v ⟶ i) : ℤ)) * δ v =
            ∑ j ∈ Finset.univ.filter (fun j ↦ (Quiver.underlyingGraph Q).Adj i j),
              ((Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ)) * δ j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j ↦ (Quiver.underlyingGraph Q).Adj i j)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ (Quiver.underlyingGraph Q).Adj i j),
              ((Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ)) * δ j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hn : ¬ (Quiver.underlyingGraph Q).Adj i j := (Finset.mem_filter.mp hj).2
            rcases eq_or_ne i j with rfl | hij
            · have hii := hle i i
              have hc : Fintype.card (i ⟶ i) = 0 := by omega
              simp [hc]
            · rw [Quiver.underlyingGraph_adj] at hn
              push Not at hn
              obtain ⟨h1, h2⟩ := hn hij
              rw [Fintype.card_eq_zero_iff.mpr h1, Fintype.card_eq_zero_iff.mpr h2]
              simp
          rw [hzero, add_zero]
        rw [hpart]
        refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun j hj ↦ ?_
        · simp [SimpleGraph.mem_neighborFinset]
        · have hij := hle i j
          have hadj : (Quiver.underlyingGraph Q).Adj i j := (Finset.mem_filter.mp hj).2
          have hpos : 0 < Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) := by
            rcases (Quiver.underlyingGraph_adj.mp hadj).2 with e | e
            · exact Nat.add_pos_left (Fintype.card_pos_iff.mpr e) _
            · exact Nat.add_pos_right _ (Fintype.card_pos_iff.mpr e)
          have h1 : Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) = 1 := by omega
          have h1Z : (Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ) = 1 := by
            exact_mod_cast h1
          rw [h1Z, one_mul]
      have hmap : ∑ j ∈ (Quiver.underlyingGraph Q).neighborFinset i, δ j =
          ∑ w ∈ t.graph.neighborFinset (φ i), t.marks w := by
        refine Finset.sum_bij (fun j _ ↦ φ j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ φ.injective h)
          (fun w hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩) (fun _ _ ↦ rfl)
        · rw [SimpleGraph.mem_neighborFinset] at hj ⊢
          exact φ.map_rel_iff.mpr hj
        · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hw)
      have hmarks := AffineDynkinType.sum_marks_neighborFinset_eq_two_mul ht hg (φ i)
      rw [← hgraph, hmap, hmarks]
      change 2 * δ i - 2 * δ i = 0
      ring
    have hsum : δ = ∑ i : Q, δ i • Pi.single i (1 : ℤ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hpolar : titsPolarForm Q δ δ = 0 := by
      conv_lhs => rhs; rw [hsum]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, hbal i, mul_zero]
    have htwo : 2 * titsForm Q δ = titsPolarForm Q δ δ := by
      rw [titsPolarForm_def, ← titsForm_def]
      ring
    linarith

/-- Every Euclidean quiver fails positive definiteness of its Tits form. -/
theorem IsEuclideanQuiver.not_posDef_titsForm [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (h : IsEuclideanQuiver Q) : ¬ (titsForm Q).PosDef := by
  intro hpd
  obtain ⟨δ, hpos, hzero⟩ := h.exists_pos_titsForm_eq_zero
  have hneQ : Nonempty Q := (h.connected).nonempty
  have hne : δ ≠ 0 := fun h0 ↦ (hpos (Classical.arbitrary Q)).ne' (congrFun h0 _)
  exact (hpd δ hne).ne' hzero

/-- No quiver is simultaneously Dynkin and Euclidean. -/
theorem IsEuclideanQuiver.not_isDynkinQuiver [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (h : IsEuclideanQuiver Q) : ¬ IsDynkinQuiver Q := by
  intro hd
  have hpd := (titsForm_posDef_iff_card_hom_add_card_hom_le_one_and_exists_dynkinType_iso
    hd.connected).mpr hd.2
  exact h.not_posDef_titsForm hpd

/-- Every Euclidean quiver has infinite representation type over every field `k`. -/
theorem IsEuclideanQuiver.not_isFiniteRepType [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {k : Type u} [Field k] (h : IsEuclideanQuiver Q) :
    ¬ IsFiniteRepType.{u, v, w, u} k Q := by
  rw [isFiniteRepType_iff_isDynkinQuiver k h.connected]
  exact h.not_isDynkinQuiver

/-- `IsDynkinQuiver` is invariant under bijections preserving diagonal loop counts and undirected
off-diagonal arrow counts (in particular, under arbitrary arrow reversals). -/
theorem isDynkinQuiver_iff_of_equiv [∀ a b : Q, Fintype (a ⟶ b)]
    {Q' : Type v'} [_root_.Quiver.{w'} Q'] [∀ a b : Q', Fintype (a ⟶ b)] (e : Q ≃ Q')
    (hdiag : ∀ i : Q, Fintype.card (i ⟶ i) = Fintype.card (e i ⟶ e i))
    (hoff : ∀ a b : Q, a ≠ b →
      Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) =
        Fintype.card (e a ⟶ e b) + Fintype.card (e b ⟶ e a)) :
    IsDynkinQuiver Q ↔ IsDynkinQuiver Q' := by
  have hiso : Quiver.underlyingGraph Q ≃g Quiver.underlyingGraph Q' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [Quiver.underlyingGraph_adj, ne_eq, e.injective.eq_iff, ← Fintype.card_pos_iff]
        refine and_congr_right fun hab ↦ ?_
        have h := hoff a b hab
        omega }
  have hle : (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ↔
      (∀ a' b' : Q', Fintype.card (a' ⟶ b') + Fintype.card (b' ⟶ a') ≤ 1) := by
    refine ⟨fun h a' b' ↦ ?_, fun h a b ↦ ?_⟩
    · rcases eq_or_ne a' b' with rfl | hne
      · have hd := hdiag (e.symm a')
        rw [e.apply_symm_apply] at hd
        have h0 := h (e.symm a') (e.symm a')
        omega
      · have ho := hoff (e.symm a') (e.symm b') (e.symm.injective.ne hne)
        rw [e.apply_symm_apply, e.apply_symm_apply] at ho
        have h0 := h (e.symm a') (e.symm b')
        omega
    · rcases eq_or_ne a b with rfl | hne
      · have hd := hdiag a
        have h0 := h (e a) (e a)
        omega
      · have ho := hoff a b hne
        have h0 := h (e a) (e b)
        omega
  simp only [isDynkinQuiver_iff]
  refine and_congr hiso.connected_iff (and_congr hle ?_)
  exact ⟨fun ⟨t, ht, hsl, ⟨φ⟩⟩ ↦ ⟨t, ht, hsl, ⟨hiso.symm.trans φ⟩⟩,
    fun ⟨t, ht, hsl, ⟨φ⟩⟩ ↦ ⟨t, ht, hsl, ⟨hiso.trans φ⟩⟩⟩

/-- `IsEuclideanQuiver` is invariant under bijections preserving diagonal loop counts and
undirected off-diagonal arrow counts (in particular, under arbitrary arrow reversals). -/
theorem isEuclideanQuiver_iff_of_equiv [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {Q' : Type v'} [_root_.Quiver.{w'} Q'] [Fintype Q'] [∀ a b : Q', Fintype (a ⟶ b)]
    (e : Q ≃ Q')
    (hdiag : ∀ i : Q, Fintype.card (i ⟶ i) = Fintype.card (e i ⟶ e i))
    (hoff : ∀ a b : Q, a ≠ b →
      Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) =
        Fintype.card (e a ⟶ e b) + Fintype.card (e b ⟶ e a)) :
    IsEuclideanQuiver Q ↔ IsEuclideanQuiver Q' := by
  have hcard : Fintype.card Q = Fintype.card Q' := Fintype.card_congr e
  have hiso : Quiver.underlyingGraph Q ≃g Quiver.underlyingGraph Q' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [Quiver.underlyingGraph_adj, ne_eq, e.injective.eq_iff, ← Fintype.card_pos_iff]
        refine and_congr_right fun hab ↦ ?_
        have h := hoff a b hab
        omega }
  have ha0 : (Fintype.card Q = 1 ∧ ∀ i : Q, Fintype.card (i ⟶ i) = 1) ↔
      (Fintype.card Q' = 1 ∧ ∀ i' : Q', Fintype.card (i' ⟶ i') = 1) := by
    rw [hcard]
    refine and_congr_right fun _ ↦ ⟨fun h i' ↦ ?_, fun h i ↦ ?_⟩
    · have hd := hdiag (e.symm i')
      rw [e.apply_symm_apply] at hd
      rw [← hd]
      exact h (e.symm i')
    · rw [hdiag i]
      exact h (e i)
  have ha1 : (Fintype.card Q = 2 ∧ (∀ i : Q, IsEmpty (i ⟶ i)) ∧
        ∀ a b : Q, a ≠ b → Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) = 2) ↔
      (Fintype.card Q' = 2 ∧ (∀ i' : Q', IsEmpty (i' ⟶ i')) ∧
        ∀ a' b' : Q', a' ≠ b' → Fintype.card (a' ⟶ b') + Fintype.card (b' ⟶ a') = 2) := by
    rw [hcard]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · simp only [← Fintype.card_eq_zero_iff]
      refine ⟨fun h i' ↦ ?_, fun h i ↦ ?_⟩
      · have hd := hdiag (e.symm i')
        rw [e.apply_symm_apply] at hd
        rw [← hd]
        exact h (e.symm i')
      · rw [hdiag i]
        exact h (e i)
    · refine ⟨fun h a' b' hne ↦ ?_, fun h a b hne ↦ ?_⟩
      · have ho := hoff (e.symm a') (e.symm b') (e.symm.injective.ne hne)
        rw [e.apply_symm_apply, e.apply_symm_apply] at ho
        rw [← ho]
        exact h (e.symm a') (e.symm b') (e.symm.injective.ne hne)
      · rw [hoff a b hne]
        exact h (e a) (e b) (e.injective.ne hne)
  have hgr : ((∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
        ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧
          Nonempty (Quiver.underlyingGraph Q ≃g t.graph)) ↔
      ((∀ a' b' : Q', Fintype.card (a' ⟶ b') + Fintype.card (b' ⟶ a') ≤ 1) ∧
        ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧
          Nonempty (Quiver.underlyingGraph Q' ≃g t.graph)) := by
    refine and_congr ⟨fun h a' b' ↦ ?_, fun h a b ↦ ?_⟩ ?_
    · rcases eq_or_ne a' b' with rfl | hne
      · have hd := hdiag (e.symm a')
        rw [e.apply_symm_apply] at hd
        have h0 := h (e.symm a') (e.symm a')
        omega
      · have ho := hoff (e.symm a') (e.symm b') (e.symm.injective.ne hne)
        rw [e.apply_symm_apply, e.apply_symm_apply] at ho
        have h0 := h (e.symm a') (e.symm b')
        omega
    · rcases eq_or_ne a b with rfl | hne
      · have hd := hdiag a
        have h0 := h (e a) (e a)
        omega
      · have ho := hoff a b hne
        have h0 := h (e a) (e b)
        omega
    · exact ⟨fun ⟨t, ht, hg, ⟨φ⟩⟩ ↦ ⟨t, ht, hg, ⟨hiso.symm.trans φ⟩⟩,
        fun ⟨t, ht, hg, ⟨φ⟩⟩ ↦ ⟨t, ht, hg, ⟨hiso.trans φ⟩⟩⟩
  simp only [isEuclideanQuiver_iff]
  exact or_congr ha0 (or_congr ha1 hgr)

/-- The one-loop quiver `TauCeti.Quiver.OneLoop` is Euclidean (type `Ã₀`). -/
theorem isEuclideanQuiver_oneLoop :
    let _ : ∀ a b : Quiver.OneLoop, Fintype (a ⟶ b) :=
      fun _ _ ↦ inferInstanceAs (Fintype.{0} PUnit)
    IsEuclideanQuiver Quiver.OneLoop := by
  let _ : ∀ a b : Quiver.OneLoop, Fintype (a ⟶ b) :=
    fun _ _ ↦ inferInstanceAs (Fintype.{0} PUnit)
  refine Or.inl ⟨Fintype.card_unique, fun i ↦ ?_⟩
  cases i
  exact Fintype.card_punit

/-- The generalized Kronecker quiver on two arrows (`Fintype.card A = 2`) is Euclidean (type
`Ã₁`). -/
theorem isEuclideanQuiver_kronecker_of_card_eq_two {A : Type*} [Fintype A]
    (hA : Fintype.card A = 2) :
    IsEuclideanQuiver (Quiver.Kronecker A) := by
  refine Or.inr (Or.inl ⟨Quiver.Kronecker.card_eq_two, fun i ↦ ?_, fun a b hab ↦ ?_⟩)
  · cases i <;> infer_instance
  · cases a <;> cases b
    · exact (hab rfl).elim
    · simp [hA]
    · simp [hA]
    · exact (hab rfl).elim

/-- `TauCeti.Quiver.Kronecker Bool` is Euclidean (type `Ã₁`). -/
theorem isEuclideanQuiver_kronecker_bool : IsEuclideanQuiver (Quiver.Kronecker Bool) :=
  isEuclideanQuiver_kronecker_of_card_eq_two Fintype.card_bool

/-- `TauCeti.Quiver.Kronecker (Fin 2)` is Euclidean (type `Ã₁`). -/
theorem isEuclideanQuiver_kronecker_fin_two : IsEuclideanQuiver (Quiver.Kronecker (Fin 2)) :=
  isEuclideanQuiver_kronecker_of_card_eq_two (Fintype.card_fin 2)

/-- Any loopless `2`-vertex quiver with total edge count `2` between its two distinct vertices
(including the oriented `2`-cycle `0 ⇄ 1`) is Euclidean (type `Ã₁`). -/
theorem isEuclideanQuiver_of_card_eq_two_and_isEmpty_hom_self
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hcard : Fintype.card Q = 2) (hloop : ∀ i : Q, IsEmpty (i ⟶ i))
    (hadj : ∀ a b : Q, a ≠ b → Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) = 2) :
    IsEuclideanQuiver Q :=
  Or.inr (Or.inl ⟨hcard, hloop, hadj⟩)

/-- The `2`-loop quiver `TauCeti.Quiver.TwoLoop` is neither Dynkin nor Euclidean. -/
theorem not_isDynkinQuiver_twoLoop_and_not_isEuclideanQuiver_twoLoop :
    ¬ IsDynkinQuiver TauCeti.Quiver.TwoLoop ∧ ¬ IsEuclideanQuiver TauCeti.Quiver.TwoLoop := by
  have hloop : Fintype.card (TauCeti.Quiver.TwoLoop.vertex ⟶ TauCeti.Quiver.TwoLoop.vertex) = 2 :=
    by change Fintype.card (Fin 2) = 2; exact Fintype.card_fin 2
  refine ⟨fun hd ↦ ?_, fun he ↦ ?_⟩
  · have hle := hd.2.1 TauCeti.Quiver.TwoLoop.vertex TauCeti.Quiver.TwoLoop.vertex
    omega
  · rcases he with ⟨_, hl⟩ | ⟨h2, _⟩ | ⟨hle, _⟩
    · have h1 := hl TauCeti.Quiver.TwoLoop.vertex
      omega
    · have hcard : Fintype.card TauCeti.Quiver.TwoLoop = 1 := Fintype.card_unique
      omega
    · have h1 := hle TauCeti.Quiver.TwoLoop.vertex TauCeti.Quiver.TwoLoop.vertex
      omega

/-- The `3`-Kronecker quiver `TauCeti.Quiver.Kronecker (Fin 3)` is neither Dynkin nor Euclidean. -/
theorem not_isDynkinQuiver_threeKronecker_and_not_isEuclideanQuiver_threeKronecker :
    ¬ IsDynkinQuiver (Quiver.Kronecker (Fin 3)) ∧
      ¬ IsEuclideanQuiver (Quiver.Kronecker (Fin 3)) := by
  have h3 : Fintype.card ((Quiver.Kronecker.src : Quiver.Kronecker (Fin 3)) ⟶
      Quiver.Kronecker.tgt) = 3 := by
    simp
  refine ⟨fun hd ↦ ?_, fun he ↦ ?_⟩
  · have hle := hd.2.1 Quiver.Kronecker.src Quiver.Kronecker.tgt
    omega
  · rcases he with ⟨h1, _⟩ | ⟨_, _, hadj⟩ | ⟨hle, _⟩
    · simp only [Quiver.Kronecker.card_eq_two] at h1
      omega
    · have h2 := hadj Quiver.Kronecker.src Quiver.Kronecker.tgt Quiver.Kronecker.src_ne_tgt
      omega
    · have h1 := hle Quiver.Kronecker.src Quiver.Kronecker.tgt
      omega

end DynkinEuclidean

/-! ### 2. Cyclomatic Number of a Finite Quiver -/

section Cyclomatic

variable (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Total number of arrows of a finite quiver `Q`. -/
def quiverEdgeCount : ℕ := ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b)

/-- **Cyclomatic number** `|Q₁| - |Q₀| + 1` of a finite quiver `Q` (first Betti number of the
underlying undirected multigraph when `Q` is connected). -/
def cyclomaticNumber : ℤ := (quiverEdgeCount Q : ℤ) - (Fintype.card Q : ℤ) + 1

theorem quiverEdgeCount_def :
    quiverEdgeCount Q = ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) :=
  rfl

theorem cyclomaticNumber_def :
    cyclomaticNumber Q = (quiverEdgeCount Q : ℤ) - (Fintype.card Q : ℤ) + 1 :=
  rfl

/-- For a simple quiver (`∀ a b, card (a ⟶ b) + card (b ⟶ a) ≤ 1`), the quiver arrow count equals
the edge count of `Quiver.underlyingGraph Q`. -/
private theorem quiverEdgeCount_eq_card_edgeFinset
    [DecidableRel (Quiver.underlyingGraph Q).Adj]
    (hle : ∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) :
    quiverEdgeCount Q = (Quiver.underlyingGraph Q).edgeFinset.card := by
  classical
  have htwice : 2 * quiverEdgeCount Q = 2 * (Quiver.underlyingGraph Q).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, quiverEdgeCount_def]
    have hswap : ∑ a : Q, ∑ b : Q, Fintype.card (b ⟶ a) =
        ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) := Finset.sum_comm
    have hsum2 : 2 * ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) =
        ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a)) := by
      calc 2 * ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b)
          = ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) +
              ∑ a : Q, ∑ b : Q, Fintype.card (b ⟶ a) := by
            rw [two_mul, hswap]
        _ = ∑ a : Q, (∑ b : Q, Fintype.card (a ⟶ b) +
              ∑ b : Q, Fintype.card (b ⟶ a)) := by
            rw [← Finset.sum_add_distrib]
        _ = ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_add_distrib]
    rw [hsum2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def]
    calc ∑ b : Q, (Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a))
        = ∑ b : Q, if (Quiver.underlyingGraph Q).Adj a b then 1 else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hadj : (Quiver.underlyingGraph Q).Adj a b
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim)]
            have hpos : 0 < Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) := by
              rcases (Quiver.underlyingGraph_adj.mp hadj).2 with ⟨e⟩ | ⟨e⟩
              · exact Nat.add_pos_left (Fintype.card_pos_iff.mpr e) _
              · exact Nat.add_pos_right _ (Fintype.card_pos_iff.mpr e)
            have hleab := hle a b
            omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hadj h).elim)]
            rcases eq_or_ne a b with rfl | hne
            · have hleaa := hle a a
              omega
            · rw [Quiver.underlyingGraph_adj] at hadj
              push Not at hadj
              obtain ⟨h1, h2⟩ := hadj hne
              rw [Fintype.card_eq_zero_iff.mpr h1, Fintype.card_eq_zero_iff.mpr h2]
      _ = ((Quiver.underlyingGraph Q).neighborSet a).toFinset.card := by
          rw [← Finset.sum_filter]
          have hcard : (Finset.univ.filter (fun b : Q ↦ (Quiver.underlyingGraph Q).Adj a b)).card =
              ((Quiver.underlyingGraph Q).neighborSet a).toFinset.card := by
            congr 1; ext b; simp [SimpleGraph.mem_neighborSet]
          rw [← hcard, Finset.card_eq_sum_ones]
  omega

/-- Every simply-laced Dynkin quiver has `quiverEdgeCount Q + 1 = Fintype.card Q` and
`cyclomaticNumber Q = 0`. -/
theorem IsDynkinQuiver.cyclomaticNumber_eq_zero (h : IsDynkinQuiver Q) :
    quiverEdgeCount Q + 1 = Fintype.card Q ∧ cyclomaticNumber Q = 0 := by
  classical
  obtain ⟨hconn, hle, t, ht, hsl, ⟨φ⟩⟩ := h
  have hacyc_t : (diagramGraph t.cartanMatrix).IsAcyclic :=
    (isFiniteType_of_posDef_map_intCast
      (fun i ↦ DynkinType.cartanMatrix_apply_same t i)
      (fun i j hij ↦ DynkinType.cartanMatrix_apply_le_zero_of_ne t hij)
      hsl.posDef_map_intCast_cartanMatrix).isAcyclic_diagramGraph
  have hacyc : (Quiver.underlyingGraph Q).IsAcyclic := fun _ c hc ↦
    hacyc_t (c.map φ.toHom) (hc.map φ.injective)
  have htree : (Quiver.underlyingGraph Q).IsTree := ⟨hconn, hacyc⟩
  have hedge := htree.card_edgeFinset
  rw [← quiverEdgeCount_eq_card_edgeFinset Q hle] at hedge
  refine ⟨hedge, ?_⟩
  rw [cyclomaticNumber_def]
  omega

/-- Edge counts of valid graphical affine Dynkin diagrams: `n + 1` for `Ãₙ` (`n ≥ 2`), and `n`
for `D̃ₙ`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈`. -/
private theorem affineDynkinType_card_edgeFinset (t : AffineDynkinType)
    (ht : t.Valid) (hg : t.IsGraphical) [DecidableRel t.graph.Adj] :
    (t = AffineDynkinType.A (t.nodes - 1) ∧ t.graph.edgeFinset.card = t.nodes) ∨
      t.graph.edgeFinset.card + 1 = t.nodes := by
  cases t with
  | A n =>
    have hvn : 1 ≤ n := AffineDynkinType.valid_A.mp ht
    have hgn : n ≠ 1 := AffineDynkinType.isGraphical_A.mp hg
    refine Or.inl ⟨by simp, ?_⟩
    have h2 : ∑ v : Fin (AffineDynkinType.A n).nodes,
        (AffineDynkinType.A n).graph.degree v =
        2 * (AffineDynkinType.A n).graph.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges _
    have hdeg : ∀ v : Fin (AffineDynkinType.A n).nodes,
        (AffineDynkinType.A n).graph.degree v = 2 := by
      intro v
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      let v' : Fin (m + 3) := Fin.cast (AffineDynkinType.nodes_A (m + 2)) v
      have heq : (AffineDynkinType.A (m + 2)).graph = SimpleGraph.cycleGraph (m + 3) :=
        AffineDynkinType.graph_A (m + 2)
      have hcard_eq : ((AffineDynkinType.A (m + 2)).graph.neighborFinset v).card =
          ((SimpleGraph.cycleGraph (m + 3)).neighborFinset v').card := by
        refine Finset.card_bij (fun w _ ↦ Fin.cast (AffineDynkinType.nodes_A (m + 2)) w)
          (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ Fin.cast_injective _ h)
          (fun w' hw' ↦ ⟨Fin.cast (AffineDynkinType.nodes_A (m + 2)).symm w', ?_, by simp⟩)
        · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          rw [← heq]; exact hw
        · rw [SimpleGraph.mem_neighborFinset] at hw' ⊢
          rw [heq]; exact hw'
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard_eq,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_degree_three_le]
    have hsum : ∑ v : Fin (AffineDynkinType.A n).nodes,
        (AffineDynkinType.A n).graph.degree v = 2 * (AffineDynkinType.A n).nodes := by
      calc ∑ v : Fin (AffineDynkinType.A n).nodes, (AffineDynkinType.A n).graph.degree v
          = ∑ _v : Fin (AffineDynkinType.A n).nodes, 2 := Finset.sum_congr rfl fun v _ ↦ hdeg v
        _ = 2 * (AffineDynkinType.A n).nodes := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm, smul_eq_mul]
    omega
  | D n =>
    have hvn : 4 ≤ n := AffineDynkinType.valid_D.mp ht
    refine Or.inr ?_
    have hconn : (AffineDynkinType.D n).graph.Connected := AffineDynkinType.graph_connected ht
    have hacyc : (AffineDynkinType.D n).graph.IsAcyclic := by
      let ht_graph := (AffineDynkinType.D n).graph
      have htree : ht_graph.IsTree := by
        refine (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, ?_⟩
        have hedge : ht_graph.edgeFinset.card + 1 = n + 1 := by
          let f : {j : Fin (n + 1) // 0 < (j : ℕ)} → Sym2 (Fin (n + 1)) := fun j ↦
            if (j.1 : ℕ) ≤ n - 2 then s(⟨(j.1 : ℕ) - 1, by omega⟩, j.1)
            else if (j.1 : ℕ) = n - 1 then s(⟨1, by omega⟩, j.1)
            else s(⟨n - 3, by omega⟩, j.1)
          have hmem : ∀ j : {j : Fin (n + 1) // 0 < (j : ℕ)}, f j ∈ ht_graph.edgeFinset := by
            rintro ⟨j, hj⟩
            have hjlt := j.isLt
            simp only [f, ht_graph]
            split_ifs with h1 h2
            · refine SimpleGraph.mem_edgeFinset.mpr ((AffineDynkinType.graph_D_adj hvn).2 ?_)
              left; exact ⟨by simp; omega, h1⟩
            · refine SimpleGraph.mem_edgeFinset.mpr ((AffineDynkinType.graph_D_adj hvn).2 ?_)
              right; right; left; exact ⟨by simp, h2⟩
            · refine SimpleGraph.mem_edgeFinset.mpr ((AffineDynkinType.graph_D_adj hvn).2 ?_)
              right; right; right; right; left; exact ⟨by simp, by change (j : ℕ) = n; omega⟩
          have hinj : Function.Injective f := by
            rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
            have hj₁lt := j₁.isLt
            have hj₂lt := j₂.isLt
            have hmax : ∀ j : {j : Fin (n + 1) // 0 < (j : ℕ)},
                Sym2.lift ⟨fun a b : Fin (n + 1) ↦ max (a : ℕ) (b : ℕ), fun a b ↦ max_comm _ _⟩
                  (f j) = (j.1 : ℕ) := by
              rintro ⟨j, hj⟩
              have hjlt := j.isLt
              simp only [f]
              split_ifs with h1 h2
              · simp
              · simp only [Sym2.lift_mk]
                change max 1 (j : ℕ) = (j : ℕ)
                exact max_eq_right (by omega)
              · simp only [Sym2.lift_mk]
                change max (n - 3) (j : ℕ) = (j : ℕ)
                exact max_eq_right (by omega)
            have h1 := hmax ⟨j₁, hj₁⟩
            have h2 := hmax ⟨j₂, hj₂⟩
            rw [heq] at h1
            exact Subtype.ext (Fin.ext (h1.symm.trans h2))
          have hsurj : ∀ e ∈ ht_graph.edgeFinset, ∃ j, f j = e := by
            intro e he
            induction e using Sym2.ind with | _ a b =>
            rw [SimpleGraph.mem_edgeFinset] at he
            have hadj := (AffineDynkinType.graph_D_adj hvn (i := a) (j := b)).1 he
            have halt := a.isLt
            have hblt := b.isLt
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine ⟨⟨b, by omega⟩, ?_⟩
              simp only [f]
              rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
              apply Sym2.eq_iff.mpr; left
              exact ⟨Fin.ext (by simp; omega), rfl⟩
            · refine ⟨⟨a, by omega⟩, ?_⟩
              simp only [f]
              rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
              apply Sym2.eq_iff.mpr; right
              exact ⟨Fin.ext (by simp; omega), rfl⟩
            · refine ⟨⟨b, by omega⟩, ?_⟩
              have hn1 : ¬ (b : ℕ) ≤ n - 2 := by omega
              simp only [f]
              rw [ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim),
                ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
              apply Sym2.eq_iff.mpr; left
              exact ⟨Fin.ext (by simp; omega), rfl⟩
            · refine ⟨⟨a, by omega⟩, ?_⟩
              have hn1 : ¬ (a : ℕ) ≤ n - 2 := by omega
              simp only [f]
              rw [ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim),
                ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
              apply Sym2.eq_iff.mpr; right
              exact ⟨Fin.ext (by simp; omega), rfl⟩
            · refine ⟨⟨b, by omega⟩, ?_⟩
              have hn1 : ¬ (b : ℕ) ≤ n - 2 := by omega
              have hn2 : ¬ (b : ℕ) = n - 1 := by omega
              simp only [f]
              rw [ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim),
                ite_eq_right_iff.mpr (fun h ↦ (hn2 h).elim)]
              apply Sym2.eq_iff.mpr; left
              exact ⟨Fin.ext (by simp; omega), rfl⟩
            · refine ⟨⟨a, by omega⟩, ?_⟩
              have hn1 : ¬ (a : ℕ) ≤ n - 2 := by omega
              have hn2 : ¬ (a : ℕ) = n - 1 := by omega
              simp only [f]
              rw [ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim),
                ite_eq_right_iff.mpr (fun h ↦ (hn2 h).elim)]
              apply Sym2.eq_iff.mpr; right
              exact ⟨Fin.ext (by simp; omega), rfl⟩
          have hcard_sub : Fintype.card {j : Fin (n + 1) // 0 < (j : ℕ)} = n := by
            rw [Fintype.card_subtype]
            have hfint : Finset.filter (fun j : Fin (n + 1) ↦ 0 < (j : ℕ)) Finset.univ =
                Finset.univ.erase 0 := by
              ext j
              simp [Fin.pos_iff_ne_zero]
            rw [hfint, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
            omega
          have hcard_e : ht_graph.edgeFinset.card =
              Fintype.card {j : Fin (n + 1) // 0 < (j : ℕ)} := by
            refine (Finset.card_bij (fun j _ ↦ f j) (fun j _ ↦ hmem j)
              (fun j₁ _ j₂ _ heq ↦ hinj heq) (fun e he ↦ ?_)).symm
            obtain ⟨j, hj⟩ := hsurj e he
            exact ⟨j, Finset.mem_univ j, hj⟩
          rw [hcard_e, hcard_sub]
        have hncard : Nat.card ↑ht_graph.edgeSet = ht_graph.edgeFinset.card := by
          rw [← ht_graph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
        have hnodes : Nat.card (Fin (AffineDynkinType.D n).nodes) = n + 1 := by simp
        rw [hncard, hnodes]
        exact hedge
      exact htree.isAcyclic
    have hres : (AffineDynkinType.D n).graph.edgeFinset.card + 1 =
        Fintype.card (Fin (AffineDynkinType.D n).nodes) :=
      SimpleGraph.IsTree.card_edgeFinset ⟨hconn, hacyc⟩
    change (AffineDynkinType.D n).graph.edgeFinset.card + 1 = (AffineDynkinType.D n).nodes
    rw [Fintype.card_fin] at hres
    exact hres
  | E6 =>
    refine Or.inr ?_
    have h6 : AffineDynkinType.E6.graph.edgeFinset.card = 6 := by
      have h2 : ∑ v : Fin AffineDynkinType.E6.nodes, AffineDynkinType.E6.graph.degree v =
          2 * AffineDynkinType.E6.graph.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges _
      have hsum : (∑ v : Fin 7, (Finset.filter (fun w : Fin 7 ↦
          (min (v : ℕ) (w : ℕ), max (v : ℕ) (w : ℕ)) ∈
            [((0 : ℕ), (1 : ℕ)), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)])
          Finset.univ).card) = 12 := by
        decide
      have hdeg : ∀ v : Fin AffineDynkinType.E6.nodes, AffineDynkinType.E6.graph.degree v =
          (Finset.filter (fun w : Fin 7 ↦
            (min (Fin.cast AffineDynkinType.nodes_E6 v : ℕ) (w : ℕ),
              max (Fin.cast AffineDynkinType.nodes_E6 v : ℕ) (w : ℕ)) ∈
              [((0 : ℕ), (1 : ℕ)), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)])
            Finset.univ).card := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ Fin.cast AffineDynkinType.nodes_E6 w)
          (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Fin.cast_injective _ h) (fun w' hw' ↦ ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hw
          have hadj : AffineDynkinType.E6.graph.Adj v w := hw
          rw [AffineDynkinType.graph_E6_adj] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        · refine ⟨Fin.cast AffineDynkinType.nodes_E6.symm w', ?_, by simp⟩
          rw [SimpleGraph.mem_neighborFinset, AffineDynkinType.graph_E6_adj]
          exact (Finset.mem_filter.mp hw').2
      have hsum' : ∑ v : Fin AffineDynkinType.E6.nodes,
          AffineDynkinType.E6.graph.degree v = 12 := by
        calc ∑ v : Fin AffineDynkinType.E6.nodes, AffineDynkinType.E6.graph.degree v
            = ∑ v : Fin 7, (Finset.filter (fun w : Fin 7 ↦
                (min (v : ℕ) (w : ℕ), max (v : ℕ) (w : ℕ)) ∈
                  [((0 : ℕ), (1 : ℕ)), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)])
                Finset.univ).card := by
              refine Finset.sum_congr rfl fun v _ ↦ hdeg v
          _ = 12 := hsum
      omega
    simpa [AffineDynkinType.nodes_E6] using h6
  | E7 =>
    refine Or.inr ?_
    have h7 : AffineDynkinType.E7.graph.edgeFinset.card = 7 := by
      have h2 : ∑ v : Fin AffineDynkinType.E7.nodes, AffineDynkinType.E7.graph.degree v =
          2 * AffineDynkinType.E7.graph.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges _
      have hsum : (∑ v : Fin 8, (Finset.filter (fun w : Fin 8 ↦
          (min (v : ℕ) (w : ℕ), max (v : ℕ) (w : ℕ)) ∈
            [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)])
          Finset.univ).card) = 14 := by
        decide
      have hdeg : ∀ v : Fin AffineDynkinType.E7.nodes, AffineDynkinType.E7.graph.degree v =
          (Finset.filter (fun w : Fin 8 ↦
            (min (Fin.cast AffineDynkinType.nodes_E7 v : ℕ) (w : ℕ),
              max (Fin.cast AffineDynkinType.nodes_E7 v : ℕ) (w : ℕ)) ∈
              [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)])
            Finset.univ).card := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ Fin.cast AffineDynkinType.nodes_E7 w)
          (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Fin.cast_injective _ h) (fun w' hw' ↦ ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hw
          have hadj : AffineDynkinType.E7.graph.Adj v w := hw
          rw [AffineDynkinType.graph_E7_adj] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        · refine ⟨Fin.cast AffineDynkinType.nodes_E7.symm w', ?_, by simp⟩
          rw [SimpleGraph.mem_neighborFinset, AffineDynkinType.graph_E7_adj]
          exact (Finset.mem_filter.mp hw').2
      have hsum' : ∑ v : Fin AffineDynkinType.E7.nodes,
          AffineDynkinType.E7.graph.degree v = 14 := by
        calc ∑ v : Fin AffineDynkinType.E7.nodes, AffineDynkinType.E7.graph.degree v
            = ∑ v : Fin 8, (Finset.filter (fun w : Fin 8 ↦
                (min (v : ℕ) (w : ℕ), max (v : ℕ) (w : ℕ)) ∈
                  [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)])
                Finset.univ).card := by
              refine Finset.sum_congr rfl fun v _ ↦ hdeg v
          _ = 14 := hsum
      omega
    simpa [AffineDynkinType.nodes_E7] using h7
  | E8 =>
    refine Or.inr ?_
    have h8 : AffineDynkinType.E8.graph.edgeFinset.card = 8 := by
      have h2 : ∑ v : Fin AffineDynkinType.E8.nodes, AffineDynkinType.E8.graph.degree v =
          2 * AffineDynkinType.E8.graph.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges _
      have hsum : (∑ v : Fin 9, (Finset.filter (fun w : Fin 9 ↦
          (min (v : ℕ) (w : ℕ), max (v : ℕ) (w : ℕ)) ∈
            [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)])
          Finset.univ).card) = 16 := by
        decide
      have hdeg : ∀ v : Fin AffineDynkinType.E8.nodes, AffineDynkinType.E8.graph.degree v =
          (Finset.filter (fun w : Fin 9 ↦
            (min (Fin.cast AffineDynkinType.nodes_E8 v : ℕ) (w : ℕ),
              max (Fin.cast AffineDynkinType.nodes_E8 v : ℕ) (w : ℕ)) ∈
              [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)])
            Finset.univ).card := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ Fin.cast AffineDynkinType.nodes_E8 w)
          (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Fin.cast_injective _ h) (fun w' hw' ↦ ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hw
          have hadj : AffineDynkinType.E8.graph.Adj v w := hw
          rw [AffineDynkinType.graph_E8_adj] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        · refine ⟨Fin.cast AffineDynkinType.nodes_E8.symm w', ?_, by simp⟩
          rw [SimpleGraph.mem_neighborFinset, AffineDynkinType.graph_E8_adj]
          exact (Finset.mem_filter.mp hw').2
      have hsum' : ∑ v : Fin AffineDynkinType.E8.nodes,
          AffineDynkinType.E8.graph.degree v = 16 := by
        calc ∑ v : Fin AffineDynkinType.E8.nodes, AffineDynkinType.E8.graph.degree v
            = ∑ v : Fin 9, (Finset.filter (fun w : Fin 9 ↦
                (min (v : ℕ) (w : ℕ), max (v : ℕ) (w : ℕ)) ∈
                  [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)])
                Finset.univ).card := by
              refine Finset.sum_congr rfl fun v _ ↦ hdeg v
          _ = 16 := hsum
      omega
    simpa [AffineDynkinType.nodes_E8] using h8

/-- Every Euclidean quiver satisfies `cyclomaticNumber Q ≤ 1` (specifically `c = 1` in types
`Ãₙ`, `n ≥ 0`, and `c = 0` in types `D̃ₙ`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈`). -/
theorem IsEuclideanQuiver.cyclomaticNumber_le_one (h : IsEuclideanQuiver Q) :
    cyclomaticNumber Q ≤ 1 := by
  classical
  rcases h with ⟨h1, hloop⟩ | ⟨h2, hloop, hadj⟩ | ⟨hle, t, ht, hg, ⟨φ⟩⟩
  · have hne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    let u0 := Classical.arbitrary Q
    have huniv : Finset.univ = ({u0} : Finset Q) :=
      (Finset.eq_univ_of_card _ (by rw [Finset.card_singleton, h1])).symm
    have hedge : quiverEdgeCount Q = 1 := by
      rw [quiverEdgeCount_def]
      simp [huniv, hloop u0]
    rw [cyclomaticNumber_def, hedge, h1]
    norm_num
  · obtain ⟨u, v, huv, huniv⟩ : ∃ u v : Q, u ≠ v ∧ Finset.univ = ({u, v} : Finset Q) := by
      have hnt : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne Q
      exact ⟨u, v, huv, (Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, h2])).symm⟩
    have hedge : quiverEdgeCount Q = 2 := by
      rw [quiverEdgeCount_def]
      simp only [huniv]
      rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
      have cuu : Fintype.card (u ⟶ u) = 0 := Fintype.card_eq_zero_iff.mpr (hloop u)
      have cvv : Fintype.card (v ⟶ v) = 0 := Fintype.card_eq_zero_iff.mpr (hloop v)
      have htot := hadj u v huv
      omega
    rw [cyclomaticNumber_def, hedge, h2]
    norm_num
  · have hq : quiverEdgeCount Q = (Quiver.underlyingGraph Q).edgeFinset.card :=
      quiverEdgeCount_eq_card_edgeFinset Q hle
    have hcard : Fintype.card Q = t.nodes := by
      simpa using Fintype.card_congr φ.toEquiv
    have hedge_iso : (Quiver.underlyingGraph Q).edgeFinset.card = t.graph.edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ e.map φ) (fun e he ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_)
        (fun e' he' ↦ ?_)
      · induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, Sym2.map_mk] at he ⊢
        exact φ.map_rel_iff.mpr he
      · exact Sym2.map.injective φ.injective heq
      · refine ⟨e'.map φ.symm, ?_, ?_⟩
        · induction e' using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, Sym2.map_mk] at he' ⊢
          exact φ.symm.map_rel_iff.mpr he'
        · simp [Sym2.map_map]
    rw [cyclomaticNumber_def, hq, hedge_iso, hcard]
    rcases affineDynkinType_card_edgeFinset t ht hg with ⟨_, hA⟩ | htree
    · omega
    · omega

/-- Every Euclidean quiver of type `D̃ₙ`, `Ẽ₆`, `Ẽ₇`, or `Ẽ₈` has `cyclomaticNumber Q = 0`. -/
theorem IsEuclideanQuiver.cyclomaticNumber_eq_zero_of_tree
    (hle : ∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1)
    {t : AffineDynkinType} (ht : t.Valid) (hg : t.IsGraphical)
    (hnotA : ∀ n, t ≠ AffineDynkinType.A n)
    (φ : Quiver.underlyingGraph Q ≃g t.graph) :
    cyclomaticNumber Q = 0 := by
  classical
  have hq : quiverEdgeCount Q = (Quiver.underlyingGraph Q).edgeFinset.card :=
    quiverEdgeCount_eq_card_edgeFinset Q hle
  have hcard : Fintype.card Q = t.nodes := by simpa using Fintype.card_congr φ.toEquiv
  have hedge_iso : (Quiver.underlyingGraph Q).edgeFinset.card = t.graph.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ e.map φ) (fun e he ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_)
      (fun e' he' ↦ ?_)
    · induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, Sym2.map_mk] at he ⊢
      exact φ.map_rel_iff.mpr he
    · exact Sym2.map.injective φ.injective heq
    · refine ⟨e'.map φ.symm, ?_, ?_⟩
      · induction e' using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, Sym2.map_mk] at he' ⊢
        exact φ.symm.map_rel_iff.mpr he'
      · simp [Sym2.map_map]
  rw [cyclomaticNumber_def, hq, hedge_iso, hcard]
  rcases affineDynkinType_card_edgeFinset t ht hg with ⟨htA, _⟩ | htree
  · exact (hnotA _ htA).elim
  · omega

/-- Any finite quiver with cyclomatic number at least `2` (equivalently `|Q₀| + 1 ≤ |Q₁|`) is
neither Dynkin nor Euclidean. -/
theorem not_isDynkinQuiver_and_not_isEuclideanQuiver_of_two_le_cyclomaticNumber
    (hcyc : 2 ≤ cyclomaticNumber Q) :
    ¬ IsDynkinQuiver Q ∧ ¬ IsEuclideanQuiver Q :=
  ⟨fun hd ↦ by linarith [hd.cyclomaticNumber_eq_zero.2],
   fun he ↦ by linarith [he.cyclomaticNumber_le_one]⟩

end Cyclomatic

/-! ### 3. Kac's Weyl Group, Fundamental Set, and Positive Roots -/

section KacRoots

variable (Q : Type v) [_root_.Quiver.{w} Q]

/-- Kac's simple reflection `sᵢ` at vertex `i : Q` (equal to `TauCeti.vertexPreReflection Q i`,
used at loop-free vertices `IsEmpty (i ⟶ i)`). -/
noncomputable def kacSimpleReflection [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (i : Q) : Module.End ℤ (Q → ℤ) :=
  vertexPreReflection Q i

/-- Orbit equivalence under Kac's Weyl group `W(Q)` generated by simple reflections at loop-free
vertices `i : Q` (`IsEmpty (i ⟶ i)`). -/
inductive InKacWeylOrbit [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q] :
    (Q → ℤ) → (Q → ℤ) → Prop
  | refl (x : Q → ℤ) : InKacWeylOrbit x x
  | step {x y : Q → ℤ} (i : Q) (hi : IsEmpty (i ⟶ i)) :
      InKacWeylOrbit x y → InKacWeylOrbit x (vertexPreReflection Q i y)

variable {Q}

theorem InKacWeylOrbit.trans [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    {a b c : Q → ℤ} (hab : InKacWeylOrbit Q a b) (hbc : InKacWeylOrbit Q b c) :
    InKacWeylOrbit Q a c := by
  induction hbc with
  | refl => exact hab
  | step i hi _ ih => exact InKacWeylOrbit.step i hi ih

theorem InKacWeylOrbit.symm [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    {x y : Q → ℤ} (h : InKacWeylOrbit Q x y) : InKacWeylOrbit Q y x := by
  induction h with
  | refl => exact InKacWeylOrbit.refl _
  | @step z i hi _ ih =>
    have hinv : InKacWeylOrbit Q (vertexPreReflection Q i z) z := by
      have hself : vertexPreReflection Q i (vertexPreReflection Q i z) = z :=
        involutive_vertexPreReflection Q hi z
      simpa [hself] using InKacWeylOrbit.step i hi (InKacWeylOrbit.refl (vertexPreReflection Q i z))
    exact hinv.trans ih

theorem inKacWeylOrbit_vertexPreReflectionList [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] (l : List Q) (hloop : ∀ i ∈ l, IsEmpty (i ⟶ i)) (x : Q → ℤ) :
    InKacWeylOrbit Q x (vertexPreReflectionList Q l x) := by
  induction l generalizing x with
  | nil => simp [InKacWeylOrbit.refl]
  | cons i l ih =>
    rw [vertexPreReflectionList_apply_cons]
    have hi : IsEmpty (i ⟶ i) := hloop i (by simp)
    have hl : ∀ j ∈ l, IsEmpty (j ⟶ j) := fun j hj ↦ hloop j (by simp [hj])
    exact (InKacWeylOrbit.step i hi (InKacWeylOrbit.refl x)).trans
      (ih hl (vertexPreReflection Q i x))

theorem InKacWeylOrbit.exists_vertexPreReflectionList [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] {x y : Q → ℤ} (h : InKacWeylOrbit Q x y) :
    ∃ l : List Q, (∀ i ∈ l, IsEmpty (i ⟶ i)) ∧ vertexPreReflectionList Q l x = y := by
  induction h with
  | refl => exact ⟨[], fun _ hmem ↦ (List.not_mem_nil hmem).elim, by simp⟩
  | @step z i hi _ ih =>
    obtain ⟨l, hl, hxz_eq⟩ := ih
    refine ⟨l ++ [i], fun j hj ↦ ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact hl j hj
      · exact hi
    · rw [vertexPreReflectionList_append, mul_apply_eq_comp, hxz_eq]
      simp

theorem InKacWeylOrbit.titsForm_eq [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    {x y : Q → ℤ} (h : InKacWeylOrbit Q x y) : titsForm Q y = titsForm Q x := by
  induction h with
  | refl => rfl
  | step i hi _ ih =>
    rw [titsForm_vertexPreReflection Q hi, ih]

theorem InKacWeylOrbit.ne_zero [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    {x y : Q → ℤ} (h : InKacWeylOrbit Q x y) (hx : x ≠ 0) : y ≠ 0 := by
  induction h with
  | refl => exact hx
  | step i hi _ ih =>
    intro h0
    have := congrArg (vertexPreReflection Q i) h0
    rw [involutive_vertexPreReflection Q hi, map_zero] at this
    exact ih this

variable (Q) in
/-- Connectedness of the support `{i : Q | β i ≠ 0}` inside `Quiver.underlyingGraph Q`: the
support is nonempty and the induced subgraph on it is connected. -/
def HasConnectedSupport (β : Q → ℤ) : Prop :=
  {i : Q | β i ≠ 0}.Nonempty ∧
    ((Quiver.underlyingGraph Q).induce {i : Q | β i ≠ 0}).Connected

theorem hasConnectedSupport_def (β : Q → ℤ) :
    HasConnectedSupport Q β ↔
      {i : Q | β i ≠ 0}.Nonempty ∧
        ((Quiver.underlyingGraph Q).induce {i : Q | β i ≠ 0}).Connected :=
  Iff.rfl

variable (Q) in
/-- **Kac's fundamental set** `K(Q)`: nonzero nonnegative vectors `β : Q → ℤ` with connected
support satisfying `(β, αᵢ)_Q ≤ 0` (`titsPolarForm Q β (Pi.single i 1) ≤ 0`) at every loop-free
vertex `i : Q`. -/
def InKacFundamentalSet [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (β : Q → ℤ) : Prop :=
  0 ≤ β ∧ HasConnectedSupport Q β ∧
    ∀ i : Q, IsEmpty (i ⟶ i) → titsPolarForm Q β (Pi.single i 1) ≤ 0

theorem inKacFundamentalSet_def [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (β : Q → ℤ) :
    InKacFundamentalSet Q β ↔
      0 ≤ β ∧ HasConnectedSupport Q β ∧
        ∀ i : Q, IsEmpty (i ⟶ i) → titsPolarForm Q β (Pi.single i 1) ≤ 0 :=
  Iff.rfl

/-- Every vector in Kac's fundamental set `K(Q)` is nonzero and satisfies `titsForm Q β ≤ 0`. -/
theorem InKacFundamentalSet.titsForm_nonpos [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] {β : Q → ℤ} (hβ : InKacFundamentalSet Q β) :
    β ≠ 0 ∧ titsForm Q β ≤ 0 := by
  obtain ⟨⟨i0, hi0⟩, -⟩ := hβ.2.1
  have hne : β ≠ 0 := fun h0 ↦ hi0 (congrFun h0 i0)
  have hle_all : ∀ i : Q, titsPolarForm Q β (Pi.single i 1) ≤ 0 := by
    intro i
    by_cases hloop : IsEmpty (i ⟶ i)
    · exact hβ.2.2 i hloop
    · rw [titsPolarForm_single_right]
      have hcard_pos : 1 ≤ Fintype.card (i ⟶ i) := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        exact hloop (Fintype.card_eq_zero_iff.mp h0)
      have hbi : 0 ≤ β i := hβ.1 i
      have hdiag : (2 : ℤ) * β i -
          ((Fintype.card (i ⟶ i) : ℤ) + (Fintype.card (i ⟶ i) : ℤ)) * β i ≤ 0 := by
        have h2 : (2 : ℤ) ≤ (Fintype.card (i ⟶ i) : ℤ) + (Fintype.card (i ⟶ i) : ℤ) := by
          omega
        nlinarith
      have hsplit : ∑ v : Q, ((Fintype.card (i ⟶ v) : ℤ) + (Fintype.card (v ⟶ i) : ℤ)) * β v =
          ((Fintype.card (i ⟶ i) : ℤ) + (Fintype.card (i ⟶ i) : ℤ)) * β i +
            ∑ v ∈ Finset.univ.erase i,
              ((Fintype.card (i ⟶ v) : ℤ) + (Fintype.card (v ⟶ i) : ℤ)) * β v :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hrest : 0 ≤ ∑ v ∈ Finset.univ.erase i,
          ((Fintype.card (i ⟶ v) : ℤ) + (Fintype.card (v ⟶ i) : ℤ)) * β v :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (by positivity) (hβ.1 v)
      linarith
  have hsum : β = ∑ i : Q, β i • Pi.single i (1 : ℤ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hpolar : titsPolarForm Q β β ≤ 0 := by
    conv_lhs => rhs; rw [hsum]
    rw [map_sum]
    exact Finset.sum_nonpos fun i _ ↦ by
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hβ.1 i) (hle_all i)
  have htwo : 2 * titsForm Q β = titsPolarForm Q β β := by
    rw [titsPolarForm_def, ← titsForm_def]
    ring
  exact ⟨hne, by linarith⟩

variable (Q) in
/-- A dimension vector `d : Q → ℕ` is a **positive real Kac root** if `fun i ↦ (d i : ℤ)` lies
in the Kac Weyl orbit of a simple root `Pi.single i 1` for some loop-free vertex `i : Q`. -/
def IsKacPositiveRealRoot [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (d : Q → ℕ) : Prop :=
  ∃ i : Q, IsEmpty (i ⟶ i) ∧ InKacWeylOrbit Q (Pi.single i 1) (fun v ↦ (d v : ℤ))

variable (Q) in
/-- A dimension vector `d : Q → ℕ` is a **positive imaginary Kac root** if `fun i ↦ (d i : ℤ)`
lies in the Kac Weyl orbit of some `β` in Kac's fundamental set `K(Q)`. -/
def IsKacPositiveImaginaryRoot [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (d : Q → ℕ) : Prop :=
  ∃ β : Q → ℤ, InKacFundamentalSet Q β ∧ InKacWeylOrbit Q β (fun v ↦ (d v : ℤ))

variable (Q) in
/-- A dimension vector `d : Q → ℕ` is a **positive Kac root** (`Δ₊(Q)`) if it is either a
positive real Kac root or a positive imaginary Kac root. -/
def IsKacPositiveRoot [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (d : Q → ℕ) : Prop :=
  IsKacPositiveRealRoot Q d ∨ IsKacPositiveImaginaryRoot Q d

theorem isKacPositiveRoot_def [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (d : Q → ℕ) :
    IsKacPositiveRoot Q d ↔ IsKacPositiveRealRoot Q d ∨ IsKacPositiveImaginaryRoot Q d :=
  Iff.rfl

theorem IsKacPositiveRealRoot.titsForm_eq_one [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] {d : Q → ℕ} (h : IsKacPositiveRealRoot Q d) :
    d ≠ 0 ∧ titsForm Q (fun v ↦ (d v : ℤ)) = 1 := by
  obtain ⟨i, hi, horb⟩ := h
  have h1 : titsForm Q (Pi.single i 1) = 1 := titsForm_single_of_isEmpty Q hi
  have hneZ : (Pi.single i 1 : Q → ℤ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 i
  refine ⟨fun h0 ↦ horb.ne_zero hneZ (funext fun v ↦ by simp [h0]), ?_⟩
  rw [horb.titsForm_eq, h1]

theorem IsKacPositiveImaginaryRoot.titsForm_nonpos [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] {d : Q → ℕ} (h : IsKacPositiveImaginaryRoot Q d) :
    d ≠ 0 ∧ titsForm Q (fun v ↦ (d v : ℤ)) ≤ 0 := by
  obtain ⟨β, hβ, horb⟩ := h
  obtain ⟨hneβ, hle⟩ := hβ.titsForm_nonpos
  refine ⟨fun h0 ↦ horb.ne_zero hneβ (funext fun v ↦ by simp [h0]), ?_⟩
  rw [horb.titsForm_eq]
  exact hle

theorem IsKacPositiveRealRoot.not_imaginary [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] {d : Q → ℕ} (h : IsKacPositiveRealRoot Q d) :
    ¬ IsKacPositiveImaginaryRoot Q d := by
  intro him
  have h1 := h.titsForm_eq_one.2
  have h0 := him.titsForm_nonpos.2
  linarith

theorem IsKacPositiveRoot.ne_zero [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    {d : Q → ℕ} (h : IsKacPositiveRoot Q d) : d ≠ 0 := by
  rcases h with hre | him
  · exact hre.titsForm_eq_one.1
  · exact him.titsForm_nonpos.1

/-- When `(titsForm Q).PosDef`, the Kac fundamental set `K(Q)` and positive imaginary roots are
empty, and `IsKacPositiveRoot Q d ↔ titsForm Q (fun v ↦ (d v : ℤ)) = 1`. -/
theorem isKacPositiveRoot_iff_titsForm_eq_one_of_posDef [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] (hpd : (titsForm Q).PosDef) (d : Q → ℕ) :
    IsKacPositiveRoot Q d ↔ titsForm Q (fun v ↦ (d v : ℤ)) = 1 := by
  have him_empty : ¬ IsKacPositiveImaginaryRoot Q d := fun him ↦ by
    obtain ⟨hne, hle⟩ := him.titsForm_nonpos
    have hneZ : (fun v ↦ (d v : ℤ)) ≠ 0 := fun h0 ↦ hne (funext fun v ↦ by
      have hv := congrFun h0 v
      simp only [Pi.zero_apply, Int.natCast_eq_zero] at hv
      exact hv)
    linarith [hpd _ hneZ]
  constructor
  · rintro (hre | him)
    · exact hre.titsForm_eq_one.2
    · exact (him_empty him).elim
  · intro hroot
    left
    have hnonneg : 0 ≤ fun v ↦ (d v : ℤ) := fun v ↦ Int.natCast_nonneg (d v)
    obtain ⟨w, j, hw⟩ :=
      (titsForm_eq_one_iff_exists_vertexPreReflectionList_single Q hpd hnonneg).mp hroot
    have hj : IsEmpty (j ⟶ j) := isEmpty_hom_self_of_titsForm_posDef Q hpd j
    have hw_orb : InKacWeylOrbit Q (Pi.single j 1) (fun v ↦ (d v : ℤ)) := by
      rw [← hw]
      exact inKacWeylOrbit_vertexPreReflectionList w
        (fun i _ ↦ isEmpty_hom_self_of_titsForm_posDef Q hpd i) (Pi.single j 1)
    exact ⟨j, hj, hw_orb⟩

/-- **Unconditional Kac's theorem in the positive-definite case** over **every** field `k`:
for a finite quiver `Q` with positive definite Tits form, there exists a finite-dimensional
indecomposable representation `M : QuiverRep.{u, v, w, max u v w} k Q` of dimension vector `d` if
and only if `d` is a positive Kac root (`IsKacPositiveRoot Q d`). -/
theorem exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_posDef
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] {k : Type u} [Field k] [DecidableEq Q]
    (hpd : (titsForm Q).PosDef) (d : Q → ℕ) :
    (∃ M : QuiverRep.{u, v, w, max u v w} k Q,
        Indecomposable M ∧ IsFinDim k Q M ∧ dimVector M = d) ↔
      IsKacPositiveRoot Q d := by
  rw [isKacPositiveRoot_iff_titsForm_eq_one_of_posDef hpd]
  constructor
  · rintro ⟨M, hM, hfd, rfl⟩
    exact titsForm_dimVector_eq_one_of_indecomposable.{u, v, w, u} hpd M hM hfd
  · intro hroot
    have hnonneg : 0 ≤ fun v ↦ (d v : ℤ) := fun v ↦ Int.natCast_nonneg (d v)
    obtain ⟨M, hM, hfd, hdim⟩ :=
      exists_indecomposable_dimVector_eq.{u, v, w, u} k Q hpd hnonneg hroot
    refine ⟨M, hM, hfd, funext fun v ↦ ?_⟩
    exact_mod_cast congrFun hdim v

/-- Disjoint union of two copies of `OneLoop`, equipped with the disjoint-union quiver structure. -/
inductive OneLoopSumVertex : Type
  | inl
  | inr
  deriving DecidableEq

instance instFintypeOneLoopSumVertex : Fintype OneLoopSumVertex where
  elems := {.inl, .inr}
  complete x := by cases x <;> simp

instance oneLoopSumQuiver : _root_.Quiver.{0} OneLoopSumVertex :=
  ⟨fun a b ↦ match a, b with
    | .inl, .inl => Quiver.OneLoop.vertex ⟶ Quiver.OneLoop.vertex
    | .inr, .inr => Quiver.OneLoop.vertex ⟶ Quiver.OneLoop.vertex
    | _, _ => PEmpty⟩

instance oneLoopSumFintype (a b : OneLoopSumVertex) : Fintype (a ⟶ b) :=
  match a, b with
  | .inl, .inl => inferInstanceAs (Fintype.{0} PUnit)
  | .inr, .inr => inferInstanceAs (Fintype.{0} PUnit)
  | .inl, .inr => inferInstanceAs (Fintype PEmpty)
  | .inr, .inl => inferInstanceAs (Fintype PEmpty)

/-- **Sharpness of connected support in `InKacFundamentalSet`**: on the disconnected union
`OneLoop ⊕ OneLoop`, `d = (1, 1)` satisfies `0 ≤ d`, `d ≠ 0`, and `(d, αᵢ) ≤ 0` at every vertex,
yet over every field `k` there is no indecomposable representation of dimension vector `(1, 1)`. -/
theorem not_exists_indecomposable_oneLoop_sum_one (k : Type u) [Field k] :
    (∀ i : OneLoopSumVertex,
        titsPolarForm OneLoopSumVertex (fun _ ↦ (1 : ℤ)) (Pi.single i 1) ≤ 0) ∧
      ¬ ∃ M : QuiverRep.{u, 0, 0, u} k OneLoopSumVertex,
        Indecomposable M ∧ dimVector M = fun _ ↦ 1 := by
  classical
  constructor
  · intro i
    rw [titsPolarForm_single_right]
    cases i with
    | inl =>
      have hsum : ∑ x : OneLoopSumVertex,
          ((Fintype.card (OneLoopSumVertex.inl ⟶ x) : ℤ) +
            (Fintype.card (x ⟶ OneLoopSumVertex.inl) : ℤ)) * 1 = 2 := by
        have huniv : (Finset.univ : Finset OneLoopSumVertex) = {.inl, .inr} := by
          ext x
          cases x <;> simp
        rw [huniv, Finset.sum_pair (by decide)]
        have c1 : Fintype.card (OneLoopSumVertex.inl ⟶ OneLoopSumVertex.inl) = 1 := by
          change Fintype.card PUnit = 1; exact Fintype.card_punit
        have c2 : Fintype.card (OneLoopSumVertex.inl ⟶ OneLoopSumVertex.inr) = 0 := by
          change Fintype.card PEmpty = 0; exact Fintype.card_empty
        have c3 : Fintype.card (OneLoopSumVertex.inr ⟶ OneLoopSumVertex.inl) = 0 := by
          change Fintype.card PEmpty = 0; exact Fintype.card_empty
        omega
      omega
    | inr =>
      have hsum : ∑ x : OneLoopSumVertex,
          ((Fintype.card (OneLoopSumVertex.inr ⟶ x) : ℤ) +
            (Fintype.card (x ⟶ OneLoopSumVertex.inr) : ℤ)) * 1 = 2 := by
        have huniv : (Finset.univ : Finset OneLoopSumVertex) = {.inl, .inr} := by
          ext x
          cases x <;> simp
        rw [huniv, Finset.sum_pair (by decide)]
        have c1 : Fintype.card (OneLoopSumVertex.inr ⟶ OneLoopSumVertex.inr) = 1 := by
          change Fintype.card PUnit = 1; exact Fintype.card_punit
        have c2 : Fintype.card (OneLoopSumVertex.inr ⟶ OneLoopSumVertex.inl) = 0 := by
          change Fintype.card PEmpty = 0; exact Fintype.card_empty
        have c3 : Fintype.card (OneLoopSumVertex.inl ⟶ OneLoopSumVertex.inr) = 0 := by
          change Fintype.card PEmpty = 0; exact Fintype.card_empty
        omega
      omega
  · rintro ⟨M, hM, hdim⟩
    have hno_cross : ∀ {a b : OneLoopSumVertex}, Quiver.Path a b →
        a = .inl → b = .inr → False := by
      intro a b p ha hb
      induction p with
      | nil =>
        rw [ha] at hb
        cases hb
      | @cons b' c' p' e ih =>
        cases b' with
        | inl =>
          subst hb
          exact PEmpty.elim e
        | inr =>
          exact ih rfl
    have hno_cross' : ∀ {a b : OneLoopSumVertex}, Quiver.Path a b →
        a = .inr → b = .inl → False := by
      intro a b p ha hb
      induction p with
      | nil =>
        rw [ha] at hb
        cases hb
      | @cons b' c' p' e ih =>
        cases b' with
        | inl =>
          exact ih rfl
        | inr =>
          subst hb
          exact PEmpty.elim e
    let appMap : ∀ v : Paths OneLoopSumVertex, M.obj v ⟶ M.obj v
      | .inl => 𝟙 _
      | .inr => 0
    let pHom : M ⟶ M :=
      { app := appMap
        naturality := fun {a b} p ↦ by
          change OneLoopSumVertex at a
          change OneLoopSumVertex at b
          cases a with
          | inl =>
            cases b with
            | inl => simp [appMap]
            | inr => exact (hno_cross p rfl rfl).elim
          | inr =>
            cases b with
            | inl => exact (hno_cross' p rfl rfl).elim
            | inr => simp [appMap] }
    have hidem : pHom ≫ pHom = pHom := by
      apply NatTrans.ext; funext v
      cases v with
      | inl =>
        change pHom.app .inl ≫ pHom.app .inl = pHom.app .inl
        simp [pHom, appMap]
      | inr =>
        change pHom.app .inr ≫ pHom.app .inr = pHom.app .inr
        simp [pHom, appMap]
    rcases idempotent_eq_zero_or_id_of_indecomposable hM hidem with h0 | h1
    · have happ := congrArg (fun η : M ⟶ M ↦ η.app .inl) h0
      simp only [pHom, appMap] at happ
      change 𝟙 (M.obj .inl) = 0 at happ
      have hr : Module.finrank k (M.obj ((Paths.of OneLoopSumVertex).obj .inl)) = 1 := by
        have hd := congrFun hdim .inl
        rwa [dimVector_apply] at hd
      have hnt : Nontrivial (M.obj ((Paths.of OneLoopSumVertex).obj .inl)) :=
        Module.nontrivial_of_finrank_pos (by rw [hr]; exact zero_lt_one)
      obtain ⟨x, hx0⟩ := exists_ne (0 : M.obj ((Paths.of OneLoopSumVertex).obj .inl))
      have hfx := congrArg (fun f : M.obj .inl ⟶ M.obj .inl ↦ f.hom x) happ
      simp only [ModuleCat.hom_id, ModuleCat.hom_zero] at hfx
      exact hx0 hfx
    · have happ := congrArg (fun η : M ⟶ M ↦ η.app .inr) h1
      simp only [pHom, appMap] at happ
      change 0 = 𝟙 (M.obj .inr) at happ
      have hr : Module.finrank k (M.obj ((Paths.of OneLoopSumVertex).obj .inr)) = 1 := by
        have hd := congrFun hdim .inr
        rwa [dimVector_apply] at hd
      have hnt : Nontrivial (M.obj ((Paths.of OneLoopSumVertex).obj .inr)) :=
        Module.nontrivial_of_finrank_pos (by rw [hr]; exact zero_lt_one)
      obtain ⟨x, hx0⟩ := exists_ne (0 : M.obj ((Paths.of OneLoopSumVertex).obj .inr))
      have hfx := congrArg (fun f : M.obj .inr ⟶ M.obj .inr ↦ f.hom x) happ
      simp only [ModuleCat.hom_zero, ModuleCat.hom_id] at hfx
      exact hx0 hfx.symm

end KacRoots

end RepresentationType
