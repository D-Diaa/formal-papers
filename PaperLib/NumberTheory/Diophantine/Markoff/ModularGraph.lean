/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.NumberTheory.Markoff.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.Markoff.Descent

/-!
# Generalized Markoff Surfaces, Modular Solution Graphs, and the Baragar–BGS Conjecture

Graph-theoretic and arithmetic foundations for generalized Markoff surfaces
`x₀² + x₁² + x₂² = A x₀ x₁ x₂ + B` and their modular solution graphs over commutative rings,
fields, and `ZMod p`, extending `TauCeti.NumberTheory.Markoff.{Basic,Descent,Tree}`.

## Main definitions

* `PaperLib.SimpleGraph.ConnectedComponent.card`, `complementCard`: component and complement
  cardinalities.
* `PaperLib.SimpleGraph.AllComponentsLarge`, `AllComponentsStrictLarge`, `HasGiantComponent`:
  minimum component-size and giant-component predicates.
* `PaperLib.NumberTheory.Diophantine.genMarkoffForm`, `genMarkoffSet`, `genMarkoffSetNonzero`,
  `genMarkoffVieta`, `IsGenMarkoffStep`, `genMarkoffGraph`, `oneGenMarkoffNonzero`,
  `basisZeroGenMarkoffOne`: generalized Markoff form, loci, Vieta moves, and solution graphs.
* `PaperLib.NumberTheory.Diophantine.BaragarBgsConjectureAt`, `BaragarBgsConjecture`: pointwise
  and global Baragar–Bourgain–Gamburd–Sarnak connectivity conjecture.
* `PaperLib.NumberTheory.Diophantine.cayleySquareLocus`: invariant squareness locus on `9 * B = 4`.

## Main results

* `PaperLib.SimpleGraph.ConnectedComponent.eq_of_two_mul_complementCard_lt`,
  `connected_of_dvd_card_of_complementCard_lt`, `hasGiantComponent_zero_iff_connected`:
  giant-component uniqueness and divisibility connectivity upgrade.
* `PaperLib.NumberTheory.Diophantine.markoffGraphToGenHom`, `genMarkoffGraph_int_connected`:
  connectivity of `genMarkoffGraph (3 : ℤ) 0`.
* `PaperLib.NumberTheory.Diophantine.genMarkoffGraphUnitIso`, `genMarkoffGraphIso`,
  `nine_mul_div_three_sq_mul_ne_four_iff`: unit-scaling and field-scaling graph isomorphisms.
* `PaperLib.NumberTheory.Diophantine.baragarBgsConjectureAt_two`, `baragarBgsConjectureAt_three`,
  `baragarBgsConjectureAt_five`, `not_baragarBgsConjectureAt_four`: small-modulus connectivity
  and failure at `m = 4`.
* `PaperLib.NumberTheory.Diophantine.not_isTree_genMarkoffGraph_mod_prime`,
  `two_dvd_card_connectedComponent_zmod_two`, `not_three_dvd_card_connectedComponent_zmod_three`,
  `card_connectedComponent_genMarkoffGraph_zero_le_48`,
  `card_connectedComponent_basis_genMarkoffGraph_one_le_six`,
  `not_allComponentsLarge_genMarkoffGraph_one`, `not_forall_allComponentsLarge_log_rpow`:
  cycles and small-component obstructions at `p = 3`, `A = 0`, and `B = 1`.
* `PaperLib.NumberTheory.Diophantine.mem_cayleySquareLocus_of_reachable`,
  `mem_cayleySquareLocus_iff_of_reachable`, `card_cayleySquareLocus_and_compl_ge`,
  `cayley_complementCard_ge`, `not_hasGiantComponent_cayley`,
  `not_forall_hasGiantComponent_rpow`, `not_forall_hasGiantComponent_exp`: Cayley cubic splitting
  and sharpness of the non-Cayley hypothesis.

## Implementation notes

All results are proved unconditionally under standard Lean axioms.

## References

* A. Baragar (1996), *Canad. Math. Bull.*, DOI: 10.4153/cmb-1996-001-x.
* J. Bourgain, A. Gamburd, and P. Sarnak (2016), *C. R. Math. Acad. Sci. Paris*,
  DOI: 10.1016/j.crma.2015.12.006.
* B. H. Bowditch (1998), *Proc. London Math. Soc.*, DOI: 10.1112/s0024611598000604.
* W. Y. Chen (2024), *Ann. of Math.*, DOI: 10.4007/annals.2024.199.1.5.
-/

public section

/-! ### 1. General `SimpleGraph` Component-Size API -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section GeneralCard

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The cardinality of the vertex support of a connected component `C` of a simple graph `G`. -/
@[expose] noncomputable def ConnectedComponent.card (C : G.ConnectedComponent) : ℕ :=
  Nat.card C.supp
lemma ConnectedComponent.card_def (C : G.ConnectedComponent) :
    ConnectedComponent.card C = Nat.card C.supp := rfl
lemma ConnectedComponent.card_eq_ncard (C : G.ConnectedComponent) :
    ConnectedComponent.card C = C.supp.ncard := rfl.symm

/-- Every connected component of a finite-vertex simple graph has positive cardinality. -/
theorem ConnectedComponent.card_pos [Finite V] (C : G.ConnectedComponent) :
    0 < ConnectedComponent.card C := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype; exact Nat.card_pos

/-- An injective graph homomorphism into a finite-vertex graph does not decrease component
cardinalities. -/
theorem ConnectedComponent.card_le_of_injective_hom [Finite W] (φ : G →g H)
    (hφ : Function.Injective φ) (C : G.ConnectedComponent) :
    ConnectedComponent.card C ≤ ConnectedComponent.card (C.map φ) :=
  Nat.card_le_card_of_injective
    (fun v : C.supp ↦ ⟨φ v.1, by
      rw [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff,
        ← _root_.SimpleGraph.ConnectedComponent.map_mk, v.2]⟩)
    fun _ _ huv ↦ Subtype.ext (hφ (congrArg Subtype.val huv))

/-- Connected-component cardinality is invariant under graph isomorphisms. -/
@[simp] theorem ConnectedComponent.card_map_iso (φ : G ≃g H) (C : G.ConnectedComponent) :
    ConnectedComponent.card (C.map φ.toHom) = ConnectedComponent.card C :=
  (Nat.card_congr (C.isoEquivSupp φ)).symm

/-- Every connected component of `G` has cardinality at least `m`. -/
@[expose] def AllComponentsLarge (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ C : G.ConnectedComponent, m ≤ (ConnectedComponent.card C : ℝ)
lemma allComponentsLarge_def (G : SimpleGraph V) (m : ℝ) :
    AllComponentsLarge G m = (∀ C : G.ConnectedComponent, m ≤ (ConnectedComponent.card C : ℝ)) :=
  rfl
/-- Equivalence unfolding `AllComponentsLarge G m`. -/
@[grind =] theorem allComponentsLarge_iff {G : SimpleGraph V} {m : ℝ} :
    AllComponentsLarge G m ↔ ∀ C : G.ConnectedComponent, m ≤ (ConnectedComponent.card C : ℝ) :=
  Iff.rfl

/-- Every connected component of `G` has cardinality strictly greater than `m`. -/
@[expose] def AllComponentsStrictLarge (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ C : G.ConnectedComponent, m < (ConnectedComponent.card C : ℝ)
lemma allComponentsStrictLarge_def (G : SimpleGraph V) (m : ℝ) :
    AllComponentsStrictLarge G m =
      (∀ C : G.ConnectedComponent, m < (ConnectedComponent.card C : ℝ)) := rfl
/-- Equivalence unfolding `AllComponentsStrictLarge G m`. -/
@[grind =] theorem allComponentsStrictLarge_iff {G : SimpleGraph V} {m : ℝ} :
    AllComponentsStrictLarge G m ↔
      ∀ C : G.ConnectedComponent, m < (ConnectedComponent.card C : ℝ) := Iff.rfl

/-- `AllComponentsStrictLarge` implies `AllComponentsLarge` at the same threshold. -/
theorem AllComponentsStrictLarge.allComponentsLarge {G : SimpleGraph V} {m : ℝ}
    (h : AllComponentsStrictLarge G m) : AllComponentsLarge G m := fun C ↦ (h C).le
/-- Antitone monotonicity of `AllComponentsLarge` in the lower-bound threshold. -/
theorem AllComponentsLarge.mono {G : SimpleGraph V} {m₁ m₂ : ℝ}
    (h : AllComponentsLarge G m₁) (hle : m₂ ≤ m₁) : AllComponentsLarge G m₂ :=
      fun C ↦ hle.trans (h C)
/-- Antitone monotonicity of `AllComponentsStrictLarge` in the lower-bound threshold. -/
theorem AllComponentsStrictLarge.mono {G : SimpleGraph V} {m₁ m₂ : ℝ}
    (h : AllComponentsStrictLarge G m₁) (hle : m₂ ≤ m₁) : AllComponentsStrictLarge G m₂ :=
  fun C ↦ hle.trans_lt (h C)
/-- Strict threshold lowering promotes `AllComponentsLarge` to `AllComponentsStrictLarge`. -/
theorem AllComponentsLarge.strict_of_lt {G : SimpleGraph V} {m₁ m₂ : ℝ}
    (h : AllComponentsLarge G m₁) (hlt : m₂ < m₁) : AllComponentsStrictLarge G m₂ :=
  fun C ↦ hlt.trans_le (h C)
/-- Transport of `AllComponentsLarge` along a graph isomorphism. -/
theorem AllComponentsLarge.congr (φ : G ≃g H) {m : ℝ} (h : AllComponentsLarge G m) :
    AllComponentsLarge H m := fun D ↦ by
  have hD : D = (D.map φ.symm.toHom).map φ.toHom := by
    rw [_root_.SimpleGraph.ConnectedComponent.map_comp]; exact D.ind fun _ ↦ by simp
  rw [hD, ConnectedComponent.card_map_iso]; exact h (D.map φ.symm.toHom)
/-- Equivalence of `AllComponentsLarge` across a graph isomorphism. -/
theorem allComponentsLarge_congr (φ : G ≃g H) (m : ℝ) :
    AllComponentsLarge G m ↔ AllComponentsLarge H m := ⟨fun h ↦ h.congr φ, fun h ↦ h.congr φ.symm⟩
/-- Transport of `AllComponentsStrictLarge` along a graph isomorphism. -/
theorem AllComponentsStrictLarge.congr (φ : G ≃g H) {m : ℝ}
    (h : AllComponentsStrictLarge G m) : AllComponentsStrictLarge H m := fun D ↦ by
  have hD : D = (D.map φ.symm.toHom).map φ.toHom := by
    rw [_root_.SimpleGraph.ConnectedComponent.map_comp]; exact D.ind fun _ ↦ by simp
  rw [hD, ConnectedComponent.card_map_iso]; exact h (D.map φ.symm.toHom)
/-- Equivalence of `AllComponentsStrictLarge` across a graph isomorphism. -/
theorem allComponentsStrictLarge_congr (φ : G ≃g H) (m : ℝ) :
    AllComponentsStrictLarge G m ↔ AllComponentsStrictLarge H m :=
  ⟨fun h ↦ h.congr φ, fun h ↦ h.congr φ.symm⟩

end GeneralCard

section FintypeCard

variable {V W : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every connected component of `G` has cardinality at most `Fintype.card V`. -/
theorem ConnectedComponent.card_le_card (C : G.ConnectedComponent) :
    ConnectedComponent.card C ≤ Fintype.card V := by
  rw [ConnectedComponent.card_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The number of vertices of `G` lying outside a connected component `C`. -/
@[expose] noncomputable def ConnectedComponent.complementCard (C : G.ConnectedComponent) : ℕ :=
  Fintype.card V - ConnectedComponent.card C
lemma ConnectedComponent.complementCard_def (C : G.ConnectedComponent) :
    ConnectedComponent.complementCard C = Fintype.card V - ConnectedComponent.card C := rfl

/-- Partition identity
`ConnectedComponent.card C + ConnectedComponent.complementCard C = Fintype.card V`. -/
@[simp] theorem ConnectedComponent.card_add_complementCard (C : G.ConnectedComponent) :
    ConnectedComponent.card C + ConnectedComponent.complementCard C = Fintype.card V :=
  Nat.add_sub_of_le (ConnectedComponent.card_le_card C)

/-- `ConnectedComponent.complementCard C` equals the `Set.ncard` of the complement `C.suppᶜ`. -/
theorem ConnectedComponent.ncard_compl_supp (C : G.ConnectedComponent) :
    C.suppᶜ.ncard = ConnectedComponent.complementCard C := by
  have hsum : C.supp.ncard + C.suppᶜ.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [ConnectedComponent.complementCard_def, ConnectedComponent.card_eq_ncard]; omega

/-- Complement cardinality of a connected component is invariant under graph isomorphisms. -/
@[simp] theorem ConnectedComponent.complementCard_map_iso [Fintype W] {H : SimpleGraph W}
    (φ : G ≃g H) (C : G.ConnectedComponent) :
    ConnectedComponent.complementCard (C.map φ.toHom) = ConnectedComponent.complementCard C := by
  rw [ConnectedComponent.complementCard_def, ConnectedComponent.complementCard_def,
    ConnectedComponent.card_map_iso, Fintype.card_congr φ.toEquiv]

/-- Two distinct connected components have disjoint supports, so their cardinalities sum to at most
`Fintype.card V`. -/
theorem ConnectedComponent.card_add_card_le {C₁ C₂ : G.ConnectedComponent} (h : C₁ ≠ C₂) :
    ConnectedComponent.card C₁ + ConnectedComponent.card C₂ ≤ Fintype.card V := by
  have hsum : (C₁.supp ∪ C₂.supp).ncard =
      ConnectedComponent.card C₁ + ConnectedComponent.card C₂ := by
    rw [Set.ncard_union_eq (G.pairwise_disjoint_supp_connectedComponent h) (Set.toFinite _)
      (Set.toFinite _), ConnectedComponent.card_eq_ncard, ConnectedComponent.card_eq_ncard]
  rw [← hsum, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- If `complementCard C₁ + complementCard C₂ < Fintype.card V`, then `C₁ = C₂`. -/
theorem ConnectedComponent.eq_of_add_complementCard_lt {C₁ C₂ : G.ConnectedComponent}
    (h : ConnectedComponent.complementCard C₁ + ConnectedComponent.complementCard C₂ <
      Fintype.card V) : C₁ = C₂ := by
  by_contra hne; have := ConnectedComponent.card_add_card_le hne
  have := ConnectedComponent.card_add_complementCard C₁
  have := ConnectedComponent.card_add_complementCard C₂; omega

/-- Uniqueness of a giant connected component: any two components whose complements each contain
strictly fewer than half the vertices must coincide. -/
theorem ConnectedComponent.eq_of_two_mul_complementCard_lt {C₁ C₂ : G.ConnectedComponent}
    (h₁ : 2 * ConnectedComponent.complementCard C₁ < Fintype.card V)
    (h₂ : 2 * ConnectedComponent.complementCard C₂ < Fintype.card V) : C₁ = C₂ :=
  ConnectedComponent.eq_of_add_complementCard_lt (by omega)

/-- **Chen-style divisibility connectivity criterion.** If every connected component of a finite
simple graph `G` has cardinality divisible by `d`, and some connected component `C` has strictly
fewer than `d` vertices outside it, then `G` is connected. -/
theorem connected_of_dvd_card_of_complementCard_lt {d : ℕ} (C : G.ConnectedComponent)
    (hdvd : ∀ D : G.ConnectedComponent, d ∣ ConnectedComponent.card D)
    (hlt : ConnectedComponent.complementCard C < d) : G.Connected := by
  have huniq : ∀ D : G.ConnectedComponent, D = C := fun D ↦ by
    by_contra hne; have := ConnectedComponent.card_add_card_le hne
    have := ConnectedComponent.card_add_complementCard C
    have := Nat.le_of_dvd (ConnectedComponent.card_pos D) (hdvd D); omega
  have : Nonempty V := C.nonempty_supp.nonempty
  exact Connected.mk fun u v ↦
    _root_.SimpleGraph.ConnectedComponent.exact ((huniq _).trans (huniq _).symm)

/-- If a connected component has empty complement (`complementCard C = 0`), then `G` is
connected. -/
theorem connected_of_complementCard_eq_zero (C : G.ConnectedComponent)
    (h : ConnectedComponent.complementCard C = 0) : G.Connected :=
  connected_of_dvd_card_of_complementCard_lt (d := 1) C (fun _ ↦ one_dvd _) (by omega)

/-- Predicate asserting that `G` possesses a connected component whose complement has cardinality
at most `E`. -/
@[expose] def HasGiantComponent (G : SimpleGraph V) (E : ℝ) : Prop :=
  ∃ C : G.ConnectedComponent, (ConnectedComponent.complementCard C : ℝ) ≤ E
lemma hasGiantComponent_def (G : SimpleGraph V) (E : ℝ) :
    HasGiantComponent G E =
      (∃ C : G.ConnectedComponent, (ConnectedComponent.complementCard C : ℝ) ≤ E) := rfl
/-- Equivalence unfolding `HasGiantComponent G E`. -/
@[grind =] theorem hasGiantComponent_iff {G : SimpleGraph V} {E : ℝ} :
    HasGiantComponent G E ↔
      ∃ C : G.ConnectedComponent, (ConnectedComponent.complementCard C : ℝ) ≤ E := Iff.rfl

/-- Monotonicity of `HasGiantComponent` in the complement-size bound `E`. -/
theorem HasGiantComponent.mono {G : SimpleGraph V} {E₁ E₂ : ℝ}
    (h : HasGiantComponent G E₁) (hle : E₁ ≤ E₂) : HasGiantComponent G E₂ :=
  let ⟨C, hC⟩ := h; ⟨C, hC.trans hle⟩
/-- Transport of `HasGiantComponent` along a graph isomorphism. -/
theorem HasGiantComponent.congr [Fintype W] {H : SimpleGraph W} (φ : G ≃g H) {E : ℝ}
    (h : HasGiantComponent G E) : HasGiantComponent H E :=
  let ⟨C, hC⟩ := h
  ⟨C.map φ.toHom, by simpa only [ConnectedComponent.complementCard_map_iso] using hC⟩
/-- Equivalence of `HasGiantComponent` across a graph isomorphism. -/
theorem hasGiantComponent_congr [Fintype W] {H : SimpleGraph W} (φ : G ≃g H) (E : ℝ) :
    HasGiantComponent G E ↔ HasGiantComponent H E := ⟨fun h ↦ h.congr φ, fun h ↦ h.congr φ.symm⟩

/-- On a connected finite graph, `ConnectedComponent.card C = Fintype.card V` for every connected
component `C`. -/
theorem Connected.card_connectedComponent (hG : G.Connected) (C : G.ConnectedComponent) :
    ConnectedComponent.card C = Fintype.card V := by
  have hsupp : C.supp = Set.univ := by
    rcases C.nonempty_supp with ⟨v, hv⟩
    rw [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff] at hv; subst hv; ext u
    simp only [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact _root_.SimpleGraph.ConnectedComponent.sound (hG u v)
  rw [ConnectedComponent.card_def, hsupp, Nat.card_congr (Equiv.Set.univ V),
    Nat.card_eq_fintype_card]

/-- A finite simple graph satisfies `HasGiantComponent G 0` if and only if it is connected. -/
theorem hasGiantComponent_zero_iff_connected : HasGiantComponent G 0 ↔ G.Connected := by
  refine ⟨fun ⟨C, hC⟩ ↦ connected_of_complementCard_eq_zero C (Nat.cast_nonpos.mp hC), fun hG ↦ ?_⟩
  rcases hG.nonempty with ⟨v⟩; refine ⟨G.connectedComponentMk v, ?_⟩
  rw [ConnectedComponent.complementCard_def, Connected.card_connectedComponent hG, Nat.sub_self,
    Nat.cast_zero]

/-- Every connected finite graph satisfies `HasGiantComponent G E` for any `E ≥ 0`. -/
theorem Connected.hasGiantComponent (hG : G.Connected) {E : ℝ} (hE : 0 ≤ E) :
    HasGiantComponent G E := (hasGiantComponent_zero_iff_connected.mpr hG).mono hE

private lemma connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  Connected.mk fun u v ↦ if huv : u = v then huv ▸ .refl u else Adj.reachable huv

private lemma not_reachable_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := by
  rintro ⟨w⟩; cases w with | cons hadj _ => exact hadj

-- Sanity witnesses on `Fin 2`.
private theorem hasGiantComponent_top_fin_two : HasGiantComponent (⊤ : SimpleGraph (Fin 2)) 0 :=
  hasGiantComponent_zero_iff_connected.mpr connected_top_fin_two
private theorem not_hasGiantComponent_bot_fin_two :
    ¬ HasGiantComponent (⊥ : SimpleGraph (Fin 2)) 0 :=
  fun h ↦ not_reachable_bot_fin_two (hasGiantComponent_zero_iff_connected.mp h 0 1)
private theorem allComponentsLarge_top_fin_two : AllComponentsLarge (⊤ : SimpleGraph (Fin 2)) 2 :=
  fun C ↦ by simp [Connected.card_connectedComponent connected_top_fin_two C]
private theorem allComponentsStrictLarge_top_fin_two :
    AllComponentsStrictLarge (⊤ : SimpleGraph (Fin 2)) 1 :=
  allComponentsLarge_top_fin_two.strict_of_lt (by norm_num)
private theorem not_allComponentsLarge_bot_fin_two :
    ¬ AllComponentsLarge (⊥ : SimpleGraph (Fin 2)) 2 := fun h ↦ by
  let G : SimpleGraph (Fin 2) := ⊥
  have h0 : 2 ≤ ConnectedComponent.card (G.connectedComponentMk 0) := by exact_mod_cast h _
  have hne : G.connectedComponentMk 0 ≠ G.connectedComponentMk 1 :=
    fun heq ↦ not_reachable_bot_fin_two (_root_.SimpleGraph.ConnectedComponent.exact heq)
  have := ConnectedComponent.card_add_card_le hne
  have := ConnectedComponent.card_pos (G.connectedComponentMk 1)
  have := Fintype.card_fin 2; omega
private theorem not_allComponentsStrictLarge_bot_fin_two :
    ¬ AllComponentsStrictLarge (⊥ : SimpleGraph (Fin 2)) 1 := fun h ↦
  not_allComponentsLarge_bot_fin_two fun C ↦ by
    have hgt : 1 < ConnectedComponent.card C := by exact_mod_cast h C
    exact_mod_cast (by omega : 2 ≤ ConnectedComponent.card C)

end FintypeCard

end PaperLib.SimpleGraph

/-! ### 2. Generalized Markoff Surface, Symmetries, Vieta Moves, and Modular Graph -/

namespace PaperLib.NumberTheory.Diophantine

open Finset TauCeti PaperLib.SimpleGraph

section GenMarkoffRing

variable {R : Type*} [CommRing R]

/-- The generalized Markoff polynomial `Φ_{A,B}(x) = x₀² + x₁² + x₂² - A x₀ x₁ x₂ - B`. -/
@[expose] def genMarkoffForm (A B : R) (x : Fin 3 → R) : R :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - A * x 0 * x 1 * x 2 - B
lemma genMarkoffForm_def (A B : R) (x : Fin 3 → R) :
    genMarkoffForm A B x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - A * x 0 * x 1 * x 2 - B := rfl

/-- Symmetric sum-and-product expression for `genMarkoffForm`. -/
theorem genMarkoffForm_eq_sum_sub_prod (A B : R) (x : Fin 3 → R) :
    genMarkoffForm A B x = ∑ i, x i ^ 2 - A * ∏ i, x i - B := by
  rw [genMarkoffForm_def, Fin.sum_univ_three, Fin.prod_univ_three]; ring

@[simp] theorem genMarkoffForm_three_zero (x : Fin 3 → R) :
    genMarkoffForm (3 : R) 0 x = markoffForm x := by
      rw [genMarkoffForm_def, markoffForm_eq, sub_zero]

@[simp] theorem genMarkoffForm_comp_perm (A B : R) (x : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) :
    genMarkoffForm A B (x ∘ σ) = genMarkoffForm A B x := by
  simp only [genMarkoffForm_eq_sum_sub_prod, Function.comp_apply,
    Equiv.sum_comp σ fun i ↦ x i ^ 2, Equiv.prod_comp σ x]

/-- `genMarkoffForm` commutes with ring homomorphisms. -/
theorem genMarkoffForm_comp_ringHom {S : Type*} [CommRing S] (A B : R) (x : Fin 3 → R)
    (f : R →+* S) : genMarkoffForm (f A) (f B) (f ∘ x) = f (genMarkoffForm A B x) := by
  simp [genMarkoffForm_def]

/-- The generalized Markoff surface `X_{A,B}(R) = {x : Fin 3 → R | genMarkoffForm A B x = 0}`. -/
@[expose] def genMarkoffSet (A B : R) : Set (Fin 3 → R) := {x | genMarkoffForm A B x = 0}
lemma genMarkoffSet_def (A B : R) : genMarkoffSet A B = {x | genMarkoffForm A B x = 0} := rfl
/-- Membership in `genMarkoffSet A B` unfolds to vanishing of `genMarkoffForm A B`. -/
theorem mem_genMarkoffSet_iff_form_eq_zero {A B : R} {x : Fin 3 → R} :
    x ∈ genMarkoffSet A B ↔ genMarkoffForm A B x = 0 := Iff.rfl

/-- Equation characterization `x₀² + x₁² + x₂² = A x₀ x₁ x₂ + B` of `genMarkoffSet`. -/
theorem mem_genMarkoffSet_iff {A B : R} {x : Fin 3 → R} :
    x ∈ genMarkoffSet A B ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = A * x 0 * x 1 * x 2 + B := by
  rw [mem_genMarkoffSet_iff_form_eq_zero, genMarkoffForm_def]; constructor <;> intro h <;>
    linear_combination h

/-- Membership in `genMarkoffSet A B` is decidable when `R` has decidable equality. -/
instance instDecidablePredMemGenMarkoffSet [DecidableEq R] (A B : R) :
    DecidablePred (· ∈ genMarkoffSet A B) :=
  fun x ↦ inferInstanceAs (Decidable (genMarkoffForm A B x = 0))

@[simp] theorem genMarkoffSet_three_zero : genMarkoffSet (3 : R) 0 = markoffSet R := by
  ext x; simp [mem_genMarkoffSet_iff_form_eq_zero, mem_markoffSet_iff_markoffForm_eq_zero]

@[simp] theorem zero_mem_genMarkoffSet_iff {A B : R} :
    (0 : Fin 3 → R) ∈ genMarkoffSet A B ↔ B = 0 := by simp [mem_genMarkoffSet_iff, eq_comm]

/-- The non-zero generalized Markoff locus `X*_{A,B}(R) = {x ∈ genMarkoffSet A B | x ≠ 0}`. -/
@[expose] def genMarkoffSetNonzero (A B : R) : Set (Fin 3 → R) := {x ∈ genMarkoffSet A B | x ≠ 0}
lemma genMarkoffSetNonzero_def (A B : R) :
    genMarkoffSetNonzero A B = {x ∈ genMarkoffSet A B | x ≠ 0} := rfl
/-- Membership characterization of `genMarkoffSetNonzero A B`. -/
@[grind =] theorem mem_genMarkoffSetNonzero_iff {A B : R} {x : Fin 3 → R} :
    x ∈ genMarkoffSetNonzero A B ↔ x ∈ genMarkoffSet A B ∧ x ≠ 0 := Iff.rfl

/-- Membership in `genMarkoffSetNonzero A B` is decidable when `R` has decidable equality. -/
instance instDecidablePredMemGenMarkoffSetNonzero [DecidableEq R] (A B : R) :
    DecidablePred (· ∈ genMarkoffSetNonzero A B) :=
  fun x ↦ decidable_of_iff (genMarkoffForm A B x = 0 ∧ ¬ ∀ i, x i = 0)
    (by simp [mem_genMarkoffSetNonzero_iff, mem_genMarkoffSet_iff_form_eq_zero, funext_iff])

@[simp] theorem genMarkoffSetNonzero_three_zero :
    genMarkoffSetNonzero (3 : R) 0 = markoffSetNonzero R := by
  ext x; simp [mem_genMarkoffSetNonzero_iff, mem_markoffSetNonzero]

/-- The generalized Vieta involution `R_{A,i}` replacing coordinate `i` by
`A * x (i + 1) * x (i + 2) - x i`. -/
@[expose] def genMarkoffVieta (A : R) (i : Fin 3) (x : Fin 3 → R) : Fin 3 → R :=
  Function.update x i (A * x (i + 1) * x (i + 2) - x i)
lemma genMarkoffVieta_def (A : R) (i : Fin 3) (x : Fin 3 → R) :
    genMarkoffVieta A i x = Function.update x i (A * x (i + 1) * x (i + 2) - x i) := rfl
@[simp, grind =] theorem genMarkoffVieta_apply_self (A : R) (i : Fin 3) (x : Fin 3 → R) :
    genMarkoffVieta A i x i = A * x (i + 1) * x (i + 2) - x i := by simp [genMarkoffVieta]
@[simp, grind =] theorem genMarkoffVieta_apply_of_ne (A : R) {i j : Fin 3} (h : j ≠ i)
    (x : Fin 3 → R) : genMarkoffVieta A i x j = x j := by simp [genMarkoffVieta, h]
@[simp] theorem genMarkoffVieta_three (i : Fin 3) (x : Fin 3 → R) :
    genMarkoffVieta (3 : R) i x = markoffVieta i x := by
  ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
@[simp] theorem genMarkoffVieta_genMarkoffVieta (A : R) (i : Fin 3) (x : Fin 3 → R) :
    genMarkoffVieta A i (genMarkoffVieta A i x) = x := by
  ext j; rcases eq_or_ne j i with rfl | h
  · simp [show j + 1 ≠ j by fin_cases j <;> decide, show j + 2 ≠ j by fin_cases j <;> decide]
  · simp [h]

/-- Each generalized Vieta move is an involution on `Fin 3 → R`. -/
theorem genMarkoffVieta_involutive (A : R) (i : Fin 3) :
    Function.Involutive (genMarkoffVieta A i) := genMarkoffVieta_genMarkoffVieta A i

@[simp] theorem genMarkoffVieta_zero (A : R) (i : Fin 3) :
    genMarkoffVieta A i (0 : Fin 3 → R) = 0 := by
  ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
@[simp] theorem genMarkoffVieta_eq_zero_iff {A : R} {i : Fin 3} {x : Fin 3 → R} :
    genMarkoffVieta A i x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa using congrArg (genMarkoffVieta A i) h, fun h ↦ by simp [h]⟩
@[simp] theorem genMarkoffForm_genMarkoffVieta (A B : R) (i : Fin 3) (x : Fin 3 → R) :
    genMarkoffForm A B (genMarkoffVieta A i x) = genMarkoffForm A B x := by
  fin_cases i <;> simp [genMarkoffForm_def, genMarkoffVieta] <;> ring

/-- Elementary symmetry or Vieta step for the generalized Markoff equation with cubic parameter
`A`: coordinate permutation, double sign flip, or Vieta involution. -/
@[expose] def IsGenMarkoffStep (A : R) (x y : Fin 3 → R) : Prop :=
  (∃ σ : Equiv.Perm (Fin 3), y = x ∘ σ) ∨
    (∃ i : Fin 3, y = fun j ↦ if j = i then x j else -x j) ∨
    (∃ i : Fin 3, y = genMarkoffVieta A i x)
lemma isGenMarkoffStep_def (A : R) (x y : Fin 3 → R) :
    IsGenMarkoffStep A x y = ((∃ σ : Equiv.Perm (Fin 3), y = x ∘ σ) ∨
      (∃ i : Fin 3, y = fun j ↦ if j = i then x j else -x j) ∨
      (∃ i : Fin 3, y = genMarkoffVieta A i x)) := rfl
/-- Equivalence unfolding `IsGenMarkoffStep A x y`. -/
@[grind =] theorem isGenMarkoffStep_iff {A : R} {x y : Fin 3 → R} :
    IsGenMarkoffStep A x y ↔
      (∃ σ : Equiv.Perm (Fin 3), y = x ∘ σ) ∨
        (∃ i : Fin 3, y = fun j ↦ if j = i then x j else -x j) ∨
        (∃ i : Fin 3, y = genMarkoffVieta A i x) := Iff.rfl

omit [CommRing R] in
private lemma exists_perm_comp_iff (x y : Fin 3 → R) :
    (∃ σ : Equiv.Perm (Fin 3), y = x ∘ σ) ↔
      ∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        y 0 = x i₀ ∧ y 1 = x i₁ ∧ y 2 = x i₂ := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨σ 0, σ 1, σ 2, σ.injective.ne (by decide),
    σ.injective.ne (by decide), σ.injective.ne (by decide), rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨i₀, i₁, i₂, h01, h02, h12, hy0, hy1, hy2⟩
  have hinj : Function.Injective ![i₀, i₁, i₂] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
  refine ⟨Equiv.ofBijective ![i₀, i₁, i₂] (Finite.injective_iff_bijective.mp hinj), ?_⟩
  ext j; fin_cases j <;> simp [Equiv.ofBijective, hy0, hy1, hy2]

/-- `IsGenMarkoffStep` is decidable when `R` has decidable equality. -/
instance instDecidableIsGenMarkoffStep [DecidableEq R] (A : R) (x y : Fin 3 → R) :
    Decidable (IsGenMarkoffStep A x y) :=
  decidable_of_iff
    ((∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        y 0 = x i₀ ∧ y 1 = x i₁ ∧ y 2 = x i₂) ∨
      (∃ i : Fin 3, ∀ j, y j = if j = i then x j else -x j) ∨
      (∃ i : Fin 3, ∀ j, y j = genMarkoffVieta A i x j))
    (by rw [isGenMarkoffStep_iff, exists_perm_comp_iff]; simp [funext_iff])

/-- Symmetry of `IsGenMarkoffStep`. -/
theorem IsGenMarkoffStep.symm {A : R} {x y : Fin 3 → R} (h : IsGenMarkoffStep A x y) :
    IsGenMarkoffStep A y x := by
  rcases h with ⟨σ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨σ.symm, by ext j; simp⟩
  · refine Or.inr (Or.inl ⟨i, ?_⟩); ext j; by_cases hj : j = i <;> simp [hj]
  · exact Or.inr (Or.inr ⟨i, (genMarkoffVieta_genMarkoffVieta A i x).symm⟩)
/-- Every `IsGenMarkoffStep` preserves `genMarkoffForm`. -/
theorem IsGenMarkoffStep.genMarkoffForm_eq {A : R} (B : R) {x y : Fin 3 → R}
    (h : IsGenMarkoffStep A x y) : genMarkoffForm A B y = genMarkoffForm A B x := by
  rcases h with ⟨σ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact genMarkoffForm_comp_perm A B x σ
  · fin_cases i <;> simp [genMarkoffForm_def]
  · exact genMarkoffForm_genMarkoffVieta A B i x
/-- Every `IsGenMarkoffStep` preserves membership in `genMarkoffSet A B`. -/
theorem IsGenMarkoffStep.mem_genMarkoffSet_iff {A B : R} {x y : Fin 3 → R}
    (h : IsGenMarkoffStep A x y) : y ∈ genMarkoffSet A B ↔ x ∈ genMarkoffSet A B := by
  simp only [mem_genMarkoffSet_iff_form_eq_zero, h.genMarkoffForm_eq B]
/-- Every `IsGenMarkoffStep` preserves non-vanishing `x ≠ 0`. -/
theorem IsGenMarkoffStep.eq_zero_iff {A : R} {x y : Fin 3 → R} (h : IsGenMarkoffStep A x y) :
    y = 0 ↔ x = 0 := by
  have fwd : ∀ {u v : Fin 3 → R}, IsGenMarkoffStep A u v → u = 0 → v = 0 := by
    rintro u _ (⟨σ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩) rfl
    · rfl
    · ext j; by_cases hj : j = i <;> simp [hj]
    · exact genMarkoffVieta_zero A i
  exact ⟨fwd h.symm, fwd h⟩
/-- Every `IsGenMarkoffStep` preserves membership in `genMarkoffSetNonzero A B`. -/
theorem IsGenMarkoffStep.mem_genMarkoffSetNonzero_iff {A B : R} {x y : Fin 3 → R}
    (h : IsGenMarkoffStep A x y) :
    y ∈ genMarkoffSetNonzero A B ↔ x ∈ genMarkoffSetNonzero A B := by
  simp only [PaperLib.NumberTheory.Diophantine.mem_genMarkoffSetNonzero_iff,
    h.mem_genMarkoffSet_iff, ne_eq, h.eq_zero_iff]

/-- The generalized Markoff solution graph on `genMarkoffSetNonzero A B`, joining distinct
non-zero solutions related by a coordinate permutation, double sign flip, or Vieta involution. -/
@[expose] def genMarkoffGraph (A B : R) : SimpleGraph (genMarkoffSetNonzero A B) where
  Adj u v := u ≠ v ∧ IsGenMarkoffStep A u.1 v.1
  symm := ⟨fun _ _ ⟨hne, hstep⟩ ↦ ⟨hne.symm, hstep.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency characterization in `genMarkoffGraph A B`. -/
@[grind =] theorem genMarkoffGraph_adj {A B : R} {u v : genMarkoffSetNonzero A B} :
    (genMarkoffGraph A B).Adj u v ↔ u ≠ v ∧ IsGenMarkoffStep A u.1 v.1 := Iff.rfl
/-- Adjacency in `genMarkoffGraph` is decidable when `R` has decidable equality. -/
instance instDecidableRelGenMarkoffGraphAdj [DecidableEq R] (A B : R) :
    DecidableRel (genMarkoffGraph A B).Adj := fun u v ↦
  decidable_of_iff ((¬ ∀ i, u.1 i = v.1 i) ∧ IsGenMarkoffStep A u.1 v.1)
    (by simp [genMarkoffGraph_adj, Subtype.ext_iff, funext_iff])
/-- Any `IsGenMarkoffStep` between vertices implies reachability in `genMarkoffGraph A B`. -/
theorem reachable_genMarkoffGraph_of_step {A B : R} {u v : genMarkoffSetNonzero A B}
    (h : IsGenMarkoffStep A u.1 v.1) : (genMarkoffGraph A B).Reachable u v := by
  classical exact if huv : u = v then huv ▸ .refl u else SimpleGraph.Adj.reachable ⟨huv, h⟩
/-- The distinguished all-ones vertex `fun _ ↦ 1` in `genMarkoffSetNonzero (3 : R) 0` over any
nontrivial commutative ring `R`. -/
@[expose] def oneGenMarkoffNonzero [Nontrivial R] : genMarkoffSetNonzero (3 : R) 0 :=
  ⟨1, mem_genMarkoffSet_iff.mpr (by simp; ring), fun h ↦ one_ne_zero (α := R) (congrFun h 0)⟩
@[simp] lemma oneGenMarkoffNonzero_coe [Nontrivial R] :
    (oneGenMarkoffNonzero : genMarkoffSetNonzero (3 : R) 0).1 = 1 := rfl
/-- Over any nontrivial commutative ring `R`, `genMarkoffSetNonzero (3 : R) 0` is nonempty. -/
instance instNonemptyGenMarkoffSetNonzeroThreeZero [Nontrivial R] :
    Nonempty (genMarkoffSetNonzero (3 : R) 0) := ⟨oneGenMarkoffNonzero⟩
/-- Explicit theorem witnessing `Nonempty (genMarkoffSetNonzero (3 : R) 0)` when
`[Nontrivial R]`. -/
theorem nonempty_genMarkoffSetNonzero_three_zero [Nontrivial R] :
    Nonempty (genMarkoffSetNonzero (3 : R) 0) := ⟨oneGenMarkoffNonzero⟩

end GenMarkoffRing

/-! ### 3. Full Integer Markoff Graph Connectivity -/

section IntegerConnectivity

/-- Inclusion of `positiveMarkoffTriples` into `genMarkoffSetNonzero (3 : ℤ) 0` as a graph
homomorphism from `markoffGraph` to `genMarkoffGraph (3 : ℤ) 0`. -/
def markoffGraphToGenHom : markoffGraph →g genMarkoffGraph (3 : ℤ) 0 where
  toFun u := ⟨u.1, (genMarkoffSetNonzero_three_zero (R := ℤ)).symm ▸
    positiveMarkoffTriples_subset_markoffSetNonzero u.2⟩
  map_rel' {_ _} hadj :=
    let ⟨hne, i, hi⟩ := markoffGraph_adj.mp hadj
    ⟨fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)),
      Or.inr (Or.inr ⟨i, by rw [genMarkoffVieta_three]; exact hi.symm⟩)⟩

@[simp] theorem markoffGraphToGenHom_apply (u : positiveMarkoffTriples) :
    (markoffGraphToGenHom u).1 = u.1 := by unfold markoffGraphToGenHom; rfl

/-- The full non-zero integer Markoff graph `genMarkoffGraph (3 : ℤ) 0` is connected: every
non-zero integer solution reaches `(1, 1, 1)` via at most one double sign flip and positive Vieta
descent (`markoffGraph_connected`). -/
theorem genMarkoffGraph_int_connected : (genMarkoffGraph (3 : ℤ) 0).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨oneGenMarkoffNonzero, fun u ↦ ?_⟩
  have hpos : ∀ {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples),
      (genMarkoffGraph (3 : ℤ) 0).Reachable oneGenMarkoffNonzero (markoffGraphToGenHom ⟨x, hx⟩) :=
    fun hx ↦ (markoffGraph_connected ⟨1, one_mem_positiveMarkoffTriples⟩ ⟨_, hx⟩).map
      markoffGraphToGenHom
  have hsol : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 3 * u.1 0 * u.1 1 * u.1 2 := by
    simpa using mem_genMarkoffSet_iff.mp u.2.1
  have hprod : 0 < u.1 0 * u.1 1 * u.1 2 := by
    have hsq : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 := by
      by_contra hle; apply u.2.2; ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1), sq_nonneg (u.1 2)]
    linarith
  have h0 : u.1 0 ≠ 0 := fun h ↦ by simp [h] at hprod
  have h1 : u.1 1 ≠ 0 := fun h ↦ by simp [h] at hprod
  have h2 : u.1 2 ≠ 0 := fun h ↦ by simp [h] at hprod
  have step_flip : ∀ i : Fin 3, (∀ j, 0 < (if j = i then u.1 j else -u.1 j)) →
      (genMarkoffGraph (3 : ℤ) 0).Reachable oneGenMarkoffNonzero u := fun i hi ↦ by
    have hstep : IsGenMarkoffStep (3 : ℤ) u.1 (fun j ↦ if j = i then u.1 j else -u.1 j) :=
      Or.inr (Or.inl ⟨i, rfl⟩)
    exact (hpos (mem_positiveMarkoffTriples.mpr
      ⟨(genMarkoffSet_three_zero (R := ℤ)) ▸ hstep.mem_genMarkoffSet_iff.mpr u.2.1, hi⟩)).trans
      (reachable_genMarkoffGraph_of_step hstep.symm)
  rcases lt_or_gt_of_ne h0 with hx0 | hx0 <;> rcases lt_or_gt_of_ne h1 with hx1 | hx1 <;>
    rcases lt_or_gt_of_ne h2 with hx2 | hx2
  · exact absurd (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx0 hx1) hx2) hprod.not_gt
  · exact step_flip 2 fun j ↦ by fin_cases j <;> simp <;> omega
  · exact step_flip 1 fun j ↦ by fin_cases j <;> simp <;> omega
  · exact absurd (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx0 hx1) hx2) hprod.not_gt
  · exact step_flip 0 fun j ↦ by fin_cases j <;> simp <;> omega
  · exact absurd (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx0 hx1) hx2) hprod.not_gt
  · exact absurd (mul_neg_of_pos_of_neg (mul_pos hx0 hx1) hx2) hprod.not_gt
  · exact hpos (mem_positiveMarkoffTriples.mpr
      ⟨(genMarkoffSet_three_zero (R := ℤ)) ▸ u.2.1, fun j ↦ by fin_cases j <;> assumption⟩)

end IntegerConnectivity

/-! ### 4. Unit-Scaling and Field-Scaling Graph Isomorphisms -/

section ScalingIso

section CommRingUnits

variable {R : Type*} [CommRing R]

private lemma genMarkoffForm_unit_smul (u : Rˣ) (A B : R) (x : Fin 3 → R) :
    genMarkoffForm ((↑u⁻¹ : R) * A) ((u : R) ^ 2 * B) ((u : R) • x) =
      (u : R) ^ 2 * genMarkoffForm A B x := by
  simp only [genMarkoffForm_def, Pi.smul_apply, smul_eq_mul]
  linear_combination -(A * (u : R) ^ 2 * x 0 * x 1 * x 2) * (Units.inv_mul u : (↑u⁻¹ : R) * u = 1)

private lemma mem_genMarkoffSetNonzero_unit_smul_iff (u : Rˣ) (A B : R) (x : Fin 3 → R) :
    (u : R) • x ∈ genMarkoffSetNonzero ((↑u⁻¹ : R) * A) ((u : R) ^ 2 * B) ↔
      x ∈ genMarkoffSetNonzero A B := by
  have hform : genMarkoffForm ((↑u⁻¹ : R) * A) ((u : R) ^ 2 * B) ((u : R) • x) = 0 ↔
      genMarkoffForm A B x = 0 := by
    rw [genMarkoffForm_unit_smul]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩
    have h1 := congrArg (((↑u⁻¹ : R) ^ 2) * ·) h
    have hcancel : (↑u⁻¹ : R) ^ 2 * (u : R) ^ 2 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
    simpa [← mul_assoc, hcancel] using h1
  have hne : (u : R) • x = 0 ↔ x = 0 :=
    ⟨fun h ↦ by simpa [smul_smul] using congrArg ((↑u⁻¹ : R) • ·) h, fun h ↦ by rw [h, smul_zero]⟩
  simp only [mem_genMarkoffSetNonzero_iff, mem_genMarkoffSet_iff_form_eq_zero, hform, ne_eq, hne]

private lemma isGenMarkoffStep_unit_smul (u : Rˣ) {A A' : R} (hA' : (↑u⁻¹ : R) * A = A')
    {x y : Fin 3 → R} (h : IsGenMarkoffStep A x y) :
    IsGenMarkoffStep A' ((u : R) • x) ((u : R) • y) := by
  rcases h with ⟨σ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨σ, rfl⟩
  · refine Or.inr (Or.inl ⟨i, ?_⟩); ext j; by_cases hj : j = i <;> simp [hj]
  · refine Or.inr (Or.inr ⟨i, ?_⟩); ext j; rcases eq_or_ne j i with rfl | hj
    · simp only [Pi.smul_apply, smul_eq_mul, genMarkoffVieta_apply_self, ← hA']
      linear_combination -((u : R) * A * x (j + 1) * x (j + 2)) *
        (Units.inv_mul u : (↑u⁻¹ : R) * u = 1)
    · simp [hj]

/-- Coordinatewise scaling `x ↦ (u : R) • x` by a ring unit `u : Rˣ` defines a graph isomorphism
`genMarkoffGraph A B ≃g genMarkoffGraph (↑u⁻¹ * A) ((u : R) ^ 2 * B)`. -/
def genMarkoffGraphUnitIso (u : Rˣ) (A B : R) :
    genMarkoffGraph A B ≃g genMarkoffGraph ((↑u⁻¹ : R) * A) ((u : R) ^ 2 * B) where
  toFun v := ⟨(u : R) • v.1, (mem_genMarkoffSetNonzero_unit_smul_iff u A B v.1).mpr v.2⟩
  invFun w := ⟨(↑u⁻¹ : R) • w.1, by
    have hmem := (mem_genMarkoffSetNonzero_unit_smul_iff u⁻¹ ((↑u⁻¹ : R) * A)
      ((u : R) ^ 2 * B) w.1).mpr w.2
    have hA : ((↑u⁻¹⁻¹ : R) * ((↑u⁻¹ : R) * A)) = A := by
      rw [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
    have hB : (↑u⁻¹ : R) ^ 2 * ((u : R) ^ 2 * B) = B := by
      rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    rwa [hA, hB] at hmem⟩
  left_inv v := by ext j; simp [← mul_assoc, Units.inv_mul]
  right_inv w := by ext j; simp [← mul_assoc, Units.mul_inv]
  map_rel_iff' {v₁ v₂} := by
    simp only [Equiv.coe_fn_mk, genMarkoffGraph_adj, ne_eq, Subtype.ext_iff]
    have hinj : (u : R) • v₁.1 = (u : R) • v₂.1 ↔ v₁.1 = v₂.1 :=
      ⟨fun h ↦ by simpa [smul_smul, Units.inv_mul] using congrArg ((↑u⁻¹ : R) • ·) h,
        fun h ↦ by rw [h]⟩
    rw [hinj]; refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, isGenMarkoffStep_unit_smul u rfl⟩
    simpa [smul_smul, Units.inv_mul] using isGenMarkoffStep_unit_smul u⁻¹
      (A' := A) (by rw [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]) h

@[simp] theorem genMarkoffGraphUnitIso_apply (u : Rˣ) (A B : R) (v : genMarkoffSetNonzero A B) :
    (genMarkoffGraphUnitIso u A B v).1 = (u : R) • v.1 := rfl.symm
@[simp] theorem genMarkoffGraphUnitIso_symm_apply (u : Rˣ) (A B : R)
    (w : genMarkoffSetNonzero ((↑u⁻¹ : R) * A) ((u : R) ^ 2 * B)) :
    ((genMarkoffGraphUnitIso u A B).symm w).1 = (↑u⁻¹ : R) • w.1 := rfl.symm

end CommRingUnits

section FieldScale

variable {K : Type*} [Field K]

/-- Over a field `K` with `(3 : K) ≠ 0` and `A ≠ 0`, coordinatewise scaling `x ↦ (A / 3) • x`
yields a graph isomorphism `genMarkoffGraph A B ≃g genMarkoffGraph 3 ((A / 3) ^ 2 * B)`. -/
def genMarkoffGraphIso {A : K} (h3 : (3 : K) ≠ 0) (hA : A ≠ 0) (B : K) :
    genMarkoffGraph A B ≃g genMarkoffGraph 3 ((A / 3) ^ 2 * B) := by
  let u : Kˣ := Units.mk0 (A / 3) (div_ne_zero hA h3); have hu : (u : K) = A / 3 := rfl
  have hu_inv : (↑u⁻¹ : K) = 3 / A := mul_left_cancel₀ (div_ne_zero hA h3)
    (by rw [← hu, Units.mul_inv, hu, div_mul_div_comm, mul_comm A 3, div_self (mul_ne_zero h3 hA)])
  have hA_eq : (↑u⁻¹ : K) * A = 3 := by rw [hu_inv, div_mul_cancel₀ 3 hA]
  exact
    { toFun := fun v ↦ ⟨(A / 3) • v.1, by
        have hmem := (genMarkoffGraphUnitIso u A B v).2
        rwa [genMarkoffGraphUnitIso_apply, hu, hA_eq] at hmem⟩
      invFun := fun w ↦ ⟨(3 / A) • w.1, by
        simpa [hu_inv] using ((genMarkoffGraphUnitIso u A B).symm
          ⟨w.1, by rw [hu, hA_eq]; exact w.2⟩).2⟩
      left_inv := fun v ↦ by ext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h3, hA]
      right_inv := fun w ↦ by ext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h3, hA]
      map_rel_iff' := fun {v₁ v₂} ↦ by
        have hrel := (genMarkoffGraphUnitIso u A B).map_rel_iff (a := v₁) (b := v₂)
        simpa only [Equiv.coe_fn_mk, genMarkoffGraph_adj, ne_eq, Subtype.ext_iff,
          genMarkoffGraphUnitIso_apply, hu, hA_eq] using hrel }

@[simp] theorem genMarkoffGraphIso_apply {A : K} (h3 : (3 : K) ≠ 0) (hA : A ≠ 0) (B : K)
    (v : genMarkoffSetNonzero A B) : (genMarkoffGraphIso h3 hA B v).1 = (A / 3) • v.1 := rfl.symm
@[simp] theorem genMarkoffGraphIso_symm_apply {A : K} (h3 : (3 : K) ≠ 0) (hA : A ≠ 0) (B : K)
    (w : genMarkoffSetNonzero 3 ((A / 3) ^ 2 * B)) :
    ((genMarkoffGraphIso h3 hA B).symm w).1 = (3 / A) • w.1 := rfl.symm

private lemma nine_mul_div_three_sq_mul_eq (h3 : (3 : K) ≠ 0) (A B : K) :
    (9 : K) * ((A / 3) ^ 2 * B) = A ^ 2 * B := by
  rw [div_pow, show (9 : K) = (3 : K) ^ 2 by norm_num]; field_simp [h3]

/-- Preservation of the non-Cayley locus condition `(9 : K) * B' ≠ 4 ↔ A ^ 2 * B ≠ 4` under
`B' = (A / 3) ^ 2 * B`. -/
theorem nine_mul_div_three_sq_mul_ne_four_iff (h3 : (3 : K) ≠ 0) (A B : K) :
    (9 : K) * ((A / 3) ^ 2 * B) ≠ 4 ↔ A ^ 2 * B ≠ 4 := by rw [nine_mul_div_three_sq_mul_eq h3]

end FieldScale

end ScalingIso

/-! ### 5. The Baragar–Bourgain–Gamburd–Sarnak Conjecture -/

section BaragarBgs

/-- Object-wise Baragar–Bourgain–Gamburd–Sarnak connectivity predicate at modulus `p`. -/
@[expose] def BaragarBgsConjectureAt (p : ℕ) : Prop :=
  (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).Connected
lemma baragarBgsConjectureAt_def (p : ℕ) :
    BaragarBgsConjectureAt p = (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).Connected := rfl
/-- Equivalence unfolding `BaragarBgsConjectureAt p`. -/
@[grind =] theorem baragarBgsConjectureAt_iff {p : ℕ} :
    BaragarBgsConjectureAt p ↔ (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).Connected := Iff.rfl

/-- **Baragar–Bourgain–Gamburd–Sarnak Conjecture** (Baragar 1991; Bourgain–Gamburd–Sarnak 2016):
for every prime `p`, `genMarkoffGraph (3 : ZMod p) (0 : ZMod p)` is connected. -/
@[expose] def BaragarBgsConjecture : Prop := ∀ p : ℕ, p.Prime → BaragarBgsConjectureAt p
lemma baragarBgsConjecture_def :
    BaragarBgsConjecture = (∀ p : ℕ, p.Prime → BaragarBgsConjectureAt p) := rfl
/-- Equivalence unfolding `BaragarBgsConjecture`. -/
@[grind =] theorem baragarBgsConjecture_iff :
    BaragarBgsConjecture ↔ ∀ p : ℕ, p.Prime → BaragarBgsConjectureAt p := Iff.rfl

/-- For `p ≠ 0`, `BaragarBgsConjectureAt p` is equivalent to `HasGiantComponent ... 0`. -/
theorem baragarBgsConjectureAt_iff_hasGiantComponent_zero {p : ℕ} [NeZero p] :
    BaragarBgsConjectureAt p ↔ HasGiantComponent (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)) 0 :=
  hasGiantComponent_zero_iff_connected.symm
/-- Assuming `BaragarBgsConjecture`, `genMarkoffGraph (3 : ZMod p) 0` is connected for prime `p`. -/
theorem BaragarBgsConjecture.connected (h : BaragarBgsConjecture) {p : ℕ} (hp : p.Prime) :
    (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).Connected := h p hp
/-- Assuming `BaragarBgsConjecture`, every non-zero Markoff triple mod `p` reaches `(1, 1, 1)`. -/
theorem BaragarBgsConjecture.reachable_one (h : BaragarBgsConjecture) {p : ℕ} [Fact p.Prime]
    (u : genMarkoffSetNonzero (3 : ZMod p) (0 : ZMod p)) :
    (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).Reachable oneGenMarkoffNonzero u :=
  (h.connected Fact.out) oneGenMarkoffNonzero u
/-- Assuming `BaragarBgsConjecture`, `genMarkoffGraph (3 : ZMod p) 0` satisfies
`HasGiantComponent ... 0`. -/
theorem BaragarBgsConjecture.hasGiantComponent_zero (h : BaragarBgsConjecture) {p : ℕ}
    [Fact p.Prime] : HasGiantComponent (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)) 0 :=
  baragarBgsConjectureAt_iff_hasGiantComponent_zero.mp (h p Fact.out)

end BaragarBgs

/-! ### 6. Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SmallModuliAndTrees

private lemma coords_ne_zero {R : Type*} [Zero R] {x : Fin 3 → R} (hx : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  by_contra! h; exact hx (by ext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
private def zmodTripleEquiv (p : ℕ) :
    genMarkoffSetNonzero (3 : ZMod p) 0 ≃
      {t : ZMod p × ZMod p × ZMod p //
        genMarkoffForm 3 0 ![t.1, t.2.1, t.2.2] = 0 ∧ (t.1 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.2.2 ≠ 0)} where
  toFun u := ⟨(u.1 0, u.1 1, u.1 2), u.2.1, coords_ne_zero u.2.2⟩
  invFun t := ⟨![t.1.1, t.1.2.1, t.1.2.2], t.2.1, fun h ↦ by
    rcases t.2.2 with ha | hb | hc
    · exact ha (by simpa using congrFun h 0)
    · exact hb (by simpa using congrFun h 1)
    · exact hc (by simpa using congrFun h 2)⟩
  left_inv u := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv t := Subtype.ext (by ext <;> rfl)
/-- Exact vertex count at `p = 2`: `genMarkoffSetNonzero (3 : ZMod 2) 0` has cardinality `4`. -/
theorem card_genMarkoffSetNonzero_zmod_two :
    Fintype.card (genMarkoffSetNonzero (3 : ZMod 2) (0 : ZMod 2)) = 4 := by
  rw [Fintype.card_congr (zmodTripleEquiv 2), Fintype.card_subtype]; decide
/-- Exact vertex count at `p = 3`: `genMarkoffSetNonzero (3 : ZMod 3) 0` has cardinality `8`. -/
theorem card_genMarkoffSetNonzero_zmod_three :
    Fintype.card (genMarkoffSetNonzero (3 : ZMod 3) (0 : ZMod 3)) = 8 := by
  rw [Fintype.card_congr (zmodTripleEquiv 3), Fintype.card_subtype]; decide

/-- Unconditional verification of the Baragar–BGS conjecture at `p = 2`. -/
theorem baragarBgsConjectureAt_two : BaragarBgsConjectureAt 2 := by
  rw [baragarBgsConjectureAt_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  let r0 : genMarkoffSetNonzero (3 : ZMod 2) 0 := ⟨![1, 1, 0], by decide, by decide⟩
  have hstep : ∀ a b c : ZMod 2, genMarkoffForm 3 0 ![a, b, c] = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (a = 1 ∧ b = 1 ∧ c = 0) ∨
        IsGenMarkoffStep 3 (![1, 1, 0] : Fin 3 → ZMod 2) ![a, b, c] := by decide
  refine ⟨r0, fun u ↦ ?_⟩
  have hu : u.1 = ![u.1 0, u.1 1, u.1 2] := by ext i; fin_cases i <;> rfl
  rcases hstep (u.1 0) (u.1 1) (u.1 2) (hu ▸ u.2.1) (coords_ne_zero u.2.2) with ⟨h0, h1, h2⟩ | h
  · rw [show u = r0 from Subtype.ext (by ext i; fin_cases i <;> simp [r0, *])]
  · exact reachable_genMarkoffGraph_of_step (hu ▸ h)

/-- Unconditional verification of the Baragar–BGS conjecture at `p = 3`. -/
theorem baragarBgsConjectureAt_three : BaragarBgsConjectureAt 3 := by
  rw [baragarBgsConjectureAt_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  let r0 : genMarkoffSetNonzero (3 : ZMod 3) 0 := ⟨1, by decide, by decide⟩
  let r1 : genMarkoffSetNonzero (3 : ZMod 3) 0 := ⟨![2, 1, 1], by decide, by decide⟩
  have h01 : (genMarkoffGraph (3 : ZMod 3) 0).Reachable r0 r1 :=
    reachable_genMarkoffGraph_of_step (Or.inr (Or.inr ⟨0, by ext i; fin_cases i <;> decide⟩))
  have hstep : ∀ a b c : ZMod 3, genMarkoffForm 3 0 ![a, b, c] = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (a = 1 ∧ b = 1 ∧ c = 1) ∨ IsGenMarkoffStep 3 (1 : Fin 3 → ZMod 3) ![a, b, c] ∨
        IsGenMarkoffStep 3 (![2, 1, 1] : Fin 3 → ZMod 3) ![a, b, c] := by decide
  refine ⟨r0, fun u ↦ ?_⟩
  have hu : u.1 = ![u.1 0, u.1 1, u.1 2] := by ext i; fin_cases i <;> rfl
  rcases hstep (u.1 0) (u.1 1) (u.1 2) (hu ▸ u.2.1) (coords_ne_zero u.2.2) with ⟨h0, h1, h2⟩ | h | h
  · rw [show u = r0 from Subtype.ext (by ext i; fin_cases i <;> simp [r0, *])]
  · exact reachable_genMarkoffGraph_of_step (hu ▸ h)
  · exact h01.trans (reachable_genMarkoffGraph_of_step (hu ▸ h))

private lemma exists_reachable_of_eq_or_step {R : Type*} [CommRing R] {A B : R}
    (u : genMarkoffSetNonzero A B) {y : Fin 3 → R} (h : y = u.1 ∨ IsGenMarkoffStep A u.1 y) :
    ∃ v : genMarkoffSetNonzero A B, v.1 = y ∧ (genMarkoffGraph A B).Reachable u v :=
  h.elim (fun hy ↦ ⟨u, hy.symm, .refl u⟩) fun hstep ↦
    ⟨⟨y, hstep.mem_genMarkoffSetNonzero_iff.mpr u.2⟩, rfl, reachable_genMarkoffGraph_of_step hstep⟩

private def sortStep5 (x : Fin 3 → ZMod 5) : Fin 3 → ZMod 5 :=
  if (x 0).val ≤ (x 1).val then
    if (x 1).val ≤ (x 2).val then x
    else if (x 0).val ≤ (x 2).val then x ∘ Equiv.swap (1 : Fin 3) 2
    else x ∘ ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1))
  else if (x 0).val ≤ (x 2).val then x ∘ Equiv.swap (0 : Fin 3) 1
  else if (x 1).val ≤ (x 2).val then
    x ∘ ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2))
  else x ∘ Equiv.swap (0 : Fin 3) 2

private def negStep5 (x : Fin 3 → ZMod 5) : Fin 3 → ZMod 5 :=
  if 3 ≤ (x 1).val ∧ 3 ≤ (x 2).val then fun j ↦ if j = 0 then x j else -x j
  else if x 0 = 0 ∧ 3 ≤ (x 2).val then fun j ↦ if j = 1 then x j else -x j
  else if x 0 = 0 ∧ 3 ≤ (x 1).val then fun j ↦ if j = 2 then x j else -x j
  else x

private def norm5 (x : Fin 3 → ZMod 5) : Fin 3 → ZMod 5 := sortStep5 (negStep5 (sortStep5 x))

private lemma sortStep5_step (x : Fin 3 → ZMod 5) :
    sortStep5 x = x ∨ IsGenMarkoffStep (3 : ZMod 5) x (sortStep5 x) := by
  dsimp only [sortStep5]; split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inl ⟨_, rfl⟩),
    Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inl ⟨_, rfl⟩)]

private lemma negStep5_step (x : Fin 3 → ZMod 5) :
    negStep5 x = x ∨ IsGenMarkoffStep (3 : ZMod 5) x (negStep5 x) := by
  dsimp only [negStep5]; split_ifs
  exacts [Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)),
    Or.inr (Or.inr (Or.inl ⟨2, rfl⟩)), Or.inl rfl]

/-- Unconditional verification of the Baragar–BGS conjecture at `p = 5`. -/
theorem baragarBgsConjectureAt_five : BaragarBgsConjectureAt 5 := by
  rw [baragarBgsConjectureAt_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  let r0 : genMarkoffSetNonzero (3 : ZMod 5) 0 := ⟨![0, 1, 2], by decide, by decide⟩
  let r1 : genMarkoffSetNonzero (3 : ZMod 5) 0 := ⟨![1, 1, 2], by decide, by decide⟩
  let r2 : genMarkoffSetNonzero (3 : ZMod 5) 0 := ⟨1, by decide, by decide⟩
  have h01 : (genMarkoffGraph (3 : ZMod 5) 0).Reachable r0 r1 :=
    reachable_genMarkoffGraph_of_step (Or.inr (Or.inr ⟨0, by ext i; fin_cases i <;> decide⟩))
  have h12 : (genMarkoffGraph (3 : ZMod 5) 0).Reachable r1 r2 :=
    reachable_genMarkoffGraph_of_step (Or.inr (Or.inr ⟨2, by ext i; fin_cases i <;> decide⟩))
  have hcov : ∀ a b c : ZMod 5, genMarkoffForm 3 0 ![a, b, c] = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (norm5 ![a, b, c] 0 = 0 ∧ norm5 ![a, b, c] 1 = 1 ∧ norm5 ![a, b, c] 2 = 2) ∨
        (norm5 ![a, b, c] 0 = 1 ∧ norm5 ![a, b, c] 1 = 1 ∧ norm5 ![a, b, c] 2 = 2) ∨
        (norm5 ![a, b, c] 0 = 1 ∧ norm5 ![a, b, c] 1 = 1 ∧ norm5 ![a, b, c] 2 = 1) := by decide
  refine ⟨r0, fun u ↦ ?_⟩
  have hu : u.1 = ![u.1 0, u.1 1, u.1 2] := by ext i; fin_cases i <;> rfl
  obtain ⟨u₁, hu₁, hr₁⟩ := exists_reachable_of_eq_or_step u (sortStep5_step u.1)
  obtain ⟨u₂, hu₂, hr₂⟩ := exists_reachable_of_eq_or_step u₁ (negStep5_step u₁.1)
  obtain ⟨w, hw, hr₃⟩ := exists_reachable_of_eq_or_step u₂ (sortStep5_step u₂.1)
  have hreach : (genMarkoffGraph (3 : ZMod 5) 0).Reachable w u := ((hr₁.trans hr₂).trans hr₃).symm
  have hwnorm : w.1 = norm5 ![u.1 0, u.1 1, u.1 2] := by rw [hw, hu₂, hu₁, ← hu]; rfl
  rcases hcov (u.1 0) (u.1 1) (u.1 2) (hu ▸ u.2.1) (coords_ne_zero u.2.2) with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact (show w = r0 from
      Subtype.ext (by ext i; rw [hwnorm]; fin_cases i <;> assumption)) ▸ hreach
  · exact h01.trans ((show w = r1 from
      Subtype.ext (by ext i; rw [hwnorm]; fin_cases i <;> assumption)) ▸ hreach)
  · exact (h01.trans h12).trans ((show w = r2 from
      Subtype.ext (by ext i; rw [hwnorm]; fin_cases i <;> assumption)) ▸ hreach)

/-- Composite-modulus sharpness counterexample: `BaragarBgsConjectureAt 4` is false because
`![2, 2, 0]` and `1` both lie in `genMarkoffSetNonzero (3 : ZMod 4) 0`, while having all
coordinates in `{0, 2}` is invariant under `IsGenMarkoffStep`. -/
theorem not_baragarBgsConjectureAt_four : ¬ BaragarBgsConjectureAt 4 := by
  intro hconn
  let u : genMarkoffSetNonzero (3 : ZMod 4) 0 := ⟨![2, 2, 0], by decide, by decide⟩
  let v : genMarkoffSetNonzero (3 : ZMod 4) 0 := ⟨1, by decide, by decide⟩
  let EvenTriple (x : Fin 3 → ZMod 4) : Prop := ∀ i, x i = 0 ∨ x i = 2
  have hstep : ∀ x y : Fin 3 → ZMod 4, EvenTriple x → IsGenMarkoffStep 3 x y → EvenTriple y := by
    rintro x _ hx (⟨σ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩) j
    · exact hx (σ j)
    · by_cases hj : j = i
      · simpa [hj] using hx j
      · simp only [hj, ↓reduceIte]; rcases hx j with h | h <;> rw [h] <;> decide
    · rcases eq_or_ne j i with rfl | hj
      · rw [genMarkoffVieta_apply_self]
        rcases hx (j + 1) with h1 | h1 <;> rcases hx (j + 2) with h2 | h2 <;>
          rcases hx j with h0 | h0 <;> rw [h1, h2, h0] <;> decide
      · rw [genMarkoffVieta_apply_of_ne _ hj]; exact hx j
  have hwalk : ∀ {a b : genMarkoffSetNonzero (3 : ZMod 4) 0},
      (genMarkoffGraph (3 : ZMod 4) 0).Walk a b → EvenTriple a.1 → EvenTriple b.1 := by
    intro a b w; induction w with
    | nil => exact id
    | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hstep x.1 y.1 hx hxy.2)
  rcases baragarBgsConjectureAt_iff.mp hconn u v with ⟨w⟩
  exact absurd ((hwalk w (by decide)) 0) (by decide)

/-- At `p = 2`, every connected component of `genMarkoffGraph (3 : ZMod 2) 0` has cardinality `4`,
hence is divisible by `2`. -/
theorem two_dvd_card_connectedComponent_zmod_two
    (C : (genMarkoffGraph (3 : ZMod 2) (0 : ZMod 2)).ConnectedComponent) :
    2 ∣ ConnectedComponent.card C := by
  rw [Connected.card_connectedComponent baragarBgsConjectureAt_two C,
    card_genMarkoffSetNonzero_zmod_two]; decide

/-- **Chen `p ≠ 3` sharpness.** On `ZMod 3`, the unique connected component of
`genMarkoffGraph (3 : ZMod 3) 0` has cardinality `8`, which is not divisible by `3`. -/
theorem not_three_dvd_card_connectedComponent_zmod_three
    (C : (genMarkoffGraph (3 : ZMod 3) (0 : ZMod 3)).ConnectedComponent) :
    ¬ 3 ∣ ConnectedComponent.card C := by
  rw [Connected.card_connectedComponent baragarBgsConjectureAt_three C,
    card_genMarkoffSetNonzero_zmod_three]; decide

private lemma not_isAcyclic_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : ¬ G.IsAcyclic := fun hG ↦
  hvw.ne' (hG.eq_snd_of_adj_start (p := SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw .nil))
    (by simp [huv.ne, hvw.ne, hwu.ne']) hwu.symm (by simp))

private lemma not_isAcyclic_zmod_two : ¬ (genMarkoffGraph (3 : ZMod 2) (0 : ZMod 2)).IsAcyclic :=
  not_isAcyclic_of_triangle
    (u := (⟨![1, 1, 0], by decide, by decide⟩ : genMarkoffSetNonzero (3 : ZMod 2) 0))
    (v := ⟨![1, 0, 1], by decide, by decide⟩) (w := ⟨![0, 1, 1], by decide, by decide⟩)
    ⟨by decide, Or.inl ⟨Equiv.swap 1 2, by ext i; fin_cases i <;> decide⟩⟩
    ⟨by decide, Or.inl ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> decide⟩⟩
    ⟨by decide, Or.inl ⟨Equiv.swap 0 2, by ext i; fin_cases i <;> decide⟩⟩

/-- Unlike the positive integer Markoff tree (`TauCeti.markoffGraph_isTree`), the modular Markoff
graph `genMarkoffGraph (3 : ZMod p) 0` contains a `3`-cycle for every prime `p`. -/
theorem not_isAcyclic_genMarkoffGraph_mod_prime (p : ℕ) [Fact p.Prime] :
    ¬ (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).IsAcyclic := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact not_isAcyclic_zmod_two
  · have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out
      Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
    have h1ne : (1 : ZMod p) ≠ -1 := fun h ↦ h2 (by linear_combination h)
    have hmem : ∀ x : Fin 3 → ZMod p, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 * x 0 * x 1 * x 2 →
        x 0 ≠ 0 → x ∈ genMarkoffSetNonzero (3 : ZMod p) 0 := fun x heq h0 ↦
      ⟨mem_genMarkoffSet_iff.mpr (by simpa using heq), fun hz ↦ h0 (by simp [hz])⟩
    exact not_isAcyclic_of_triangle
      (u := ⟨![1, -1, -1], hmem _ (by simp; ring) one_ne_zero⟩)
      (v := ⟨![-1, 1, -1], hmem _ (by simp; ring) (neg_ne_zero.mpr one_ne_zero)⟩)
      (w := ⟨![-1, -1, 1], hmem _ (by simp; ring) (neg_ne_zero.mpr one_ne_zero)⟩)
      ⟨fun h ↦ h1ne (congrFun (congrArg Subtype.val h) 0),
        Or.inl ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> rfl⟩⟩
      ⟨fun h ↦ h1ne (congrFun (congrArg Subtype.val h) 1),
        Or.inl ⟨Equiv.swap 1 2, by ext i; fin_cases i <;> rfl⟩⟩
      ⟨fun h ↦ h1ne (congrFun (congrArg Subtype.val h) 2),
        Or.inl ⟨Equiv.swap 0 2, by ext i; fin_cases i <;> rfl⟩⟩

/-- Modulo every prime `p`, `genMarkoffGraph (3 : ZMod p) (0 : ZMod p)` is not a tree. -/
theorem not_isTree_genMarkoffGraph_mod_prime :
    ∀ (p : ℕ) [Fact p.Prime], ¬ (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).IsTree :=
  fun p _ htree ↦ not_isAcyclic_genMarkoffGraph_mod_prime p htree.2

end SmallModuliAndTrees

/-! ### 7. Degenerate `A = 0` Component Bound and Non-Zero `B = 1` Small Component -/

section DegenerateAndShiftObstructions

private lemma card_connectedComponent_le_of_step_closed {R α : Type*} [CommRing R] [Fintype α]
    {A B : R} (g : α → Fin 3 → R)
    (hstep : ∀ {x y : Fin 3 → R}, (∃ a, x = g a) → IsGenMarkoffStep A x y → ∃ b, y = g b)
    {u : genMarkoffSetNonzero A B} (hu : ∃ a, u.1 = g a) :
    ConnectedComponent.card ((genMarkoffGraph A B).connectedComponentMk u) ≤ Fintype.card α := by
  have hwalk : ∀ {a b : genMarkoffSetNonzero A B},
      (genMarkoffGraph A B).Walk a b → (∃ p, a.1 = g p) → ∃ q, b.1 = g q := by
    intro a b w; induction w with
    | nil => exact id | @cons _ _ _ hab _ ih => exact fun ha ↦ ih (hstep ha hab.2)
  let C := (genMarkoffGraph A B).connectedComponentMk u
  have hmem : ∀ v : C.supp, ∃ p : α, v.1.1 = g p := fun v ↦
    let ⟨w⟩ := SimpleGraph.ConnectedComponent.exact v.2.symm; hwalk w hu
  rw [ConnectedComponent.card_def, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun v : C.supp ↦ (hmem v).choose) fun v₁ v₂ h ↦ ?_
  dsimp only at h
  exact Subtype.ext (Subtype.ext ((hmem v₁).choose_spec.trans (h ▸ (hmem v₂).choose_spec.symm)))

/-- **Degenerate `A = 0` component bound.** Over any commutative ring `R` and any `B : R`, every
connected component of `genMarkoffGraph (0 : R) B` has cardinality at most `48`. -/
theorem card_connectedComponent_genMarkoffGraph_zero_le_48 {R : Type*} [CommRing R] {B : R}
    (C : (genMarkoffGraph (0 : R) B).ConnectedComponent) : ConnectedComponent.card C ≤ 48 := by
  obtain ⟨u, hu⟩ := C.nonempty_supp; rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
  subst hu; let g (x : Fin 3 → R) (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : Fin 3 → R :=
    fun i ↦ if p.2 i then -x (p.1 i) else x (p.1 i)
  have hle := card_connectedComponent_le_of_step_closed (g u.1)
    (fun ⟨⟨σ, ε⟩, hx⟩ hyz ↦ by
      subst hx; rcases hyz with ⟨τ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨(τ.trans σ, ε ∘ τ), rfl⟩
      · refine ⟨(σ, fun j ↦ if j = i then ε j else !ε j), ?_⟩
        ext j; by_cases hj : j = i
        · simp [g, hj]
        · simp only [g, hj, ↓reduceIte]; cases ε j <;> simp
      · refine ⟨(σ, fun j ↦ if j = i then !ε j else ε j), ?_⟩
        ext j; by_cases hj : j = i
        · subst hj; simp only [g, genMarkoffVieta_apply_self, zero_mul, zero_sub, ↓reduceIte]
          cases ε j <;> simp
        · simp [g, hj])
    (u := u) ⟨(Equiv.refl _, fun _ ↦ false), rfl⟩
  exact hle.trans_eq (by rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]; decide)

/-- The standard basis vector `Pi.single 0 1` as a vertex of `genMarkoffSetNonzero A (1 : R)`. -/
@[expose] def basisZeroGenMarkoffOne {R : Type*} [CommRing R] [Nontrivial R] (A : R) :
    genMarkoffSetNonzero A (1 : R) :=
  ⟨Pi.single (0 : Fin 3) (1 : R), mem_genMarkoffSet_iff.mpr (by simp),
    fun h ↦ one_ne_zero (α := R) (by simpa using congrFun h 0)⟩
@[simp] lemma basisZeroGenMarkoffOne_coe {R : Type*} [CommRing R] [Nontrivial R] (A : R) :
    (basisZeroGenMarkoffOne A).1 = Pi.single (0 : Fin 3) (1 : R) := rfl

/-- **Non-zero `B = 1` small-component witness.** Over any nontrivial commutative ring `R` and any
`A : R`, the connected component of `basisZeroGenMarkoffOne A` in `genMarkoffGraph A 1` lies inside
`{±e₀, ±e₁, ±e₂}` and therefore has cardinality at most `6`. -/
theorem card_connectedComponent_basis_genMarkoffGraph_one_le_six {R : Type*} [CommRing R]
    [Nontrivial R] (A : R) :
    ConnectedComponent.card
      ((genMarkoffGraph A (1 : R)).connectedComponentMk (basisZeroGenMarkoffOne A)) ≤ 6 := by
  let g (p : Fin 3 × Bool) : Fin 3 → R := Pi.single p.1 (if p.2 then 1 else -1)
  have hle := card_connectedComponent_le_of_step_closed g
    (fun ⟨⟨k, b⟩, hx⟩ hstep ↦ by
      subst hx; rcases hstep with ⟨σ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨(σ.symm k, b), ?_⟩; ext j; by_cases hj : j = σ.symm k
        · subst hj; simp [g]
        · simp [g, hj, show σ j ≠ k from fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply])]
      · refine ⟨(k, if k = i then b else !b), ?_⟩; ext j; by_cases hjk : j = k
        · subst hjk; by_cases hji : j = i
          · simp [g, hji]
          · simp only [g, hji, ↓reduceIte, Pi.single_eq_same]; cases b <;> simp
        · by_cases hji : j = i <;> [subst hji; skip] <;> simp [g, *]
      · have hprod : g (k, b) (i + 1) * g (k, b) (i + 2) = 0 := by
          have hne : i + 1 ≠ k ∨ i + 2 ≠ k := by fin_cases i <;> fin_cases k <;> decide
          rcases hne with h1 | h2 <;> simp [g, Pi.single_eq_of_ne, *]
        refine ⟨(k, if k = i then !b else b), ?_⟩; ext j; by_cases hji : j = i
        · subst hji; rw [genMarkoffVieta_apply_self, mul_assoc, hprod, mul_zero, zero_sub]
          by_cases hkj : k = j
          · subst hkj; simp only [g, ↓reduceIte, Pi.single_eq_same]; cases b <;> simp
          · simp [g, hkj]
        · rw [genMarkoffVieta_apply_of_ne A hji]
          by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [g, Pi.single_eq_of_ne, *])
    (u := basisZeroGenMarkoffOne A) ⟨(0, true), by simp [g]⟩
  exact hle.trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool])

/-- For every prime `p` and threshold `m > 6`, `AllComponentsLarge` fails on
`genMarkoffGraph (3 : ZMod p) 1`. -/
theorem not_allComponentsLarge_genMarkoffGraph_one {p : ℕ} [Fact p.Prime] {m : ℝ} (hm : 6 < m) :
    ¬ AllComponentsLarge (genMarkoffGraph (3 : ZMod p) 1) m := fun hall ↦
  (hm.trans_le (hall ((genMarkoffGraph (3 : ZMod p) 1).connectedComponentMk
    (basisZeroGenMarkoffOne (3 : ZMod p))))).not_ge
    (by exact_mod_cast card_connectedComponent_basis_genMarkoffGraph_one_le_six (3 : ZMod p))

/-- Asymptotic `B = 0` sharpness: no `c > 0`, `α > 0`, and `p₀` make
`∀ B : ZMod p, AllComponentsLarge (genMarkoffGraph (3 : ZMod p) B) (c * (log p) ^ α)` hold for
all primes `p ≥ p₀`. -/
theorem not_forall_allComponentsLarge_log_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ¬ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : ZMod p, AllComponentsLarge (genMarkoffGraph (3 : ZMod p) B)
        (c * (Real.log p) ^ α) := by
  rintro ⟨p₀, hp₀⟩
  set K : ℝ := max 1 ((7 / c) ^ ((1 : ℝ) / α))
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max p₀ (Nat.ceil (Real.exp K)))
  have : Fact p.Prime := ⟨hp⟩
  have hlog : (7 / c) ^ ((1 : ℝ) / α) ≤ Real.log (p : ℝ) := (le_max_right 1 _).trans
    ((Real.log_exp K).symm.trans_le (Real.log_le_log (Real.exp_pos K)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hge))))
  have hrpow : 7 / c ≤ (Real.log (p : ℝ)) ^ α := by
    have h1 := Real.rpow_le_rpow (by positivity) hlog hα.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  have hmul : (7 : ℝ) ≤ c * (Real.log (p : ℝ)) ^ α := by
    simpa [mul_div_cancel₀ 7 hc.ne'] using mul_le_mul_of_nonneg_left hrpow hc.le
  exact not_allComponentsLarge_genMarkoffGraph_one (p := p) (by linarith)
    (hp₀ p ((le_max_left _ _).trans hge) 1)

end DegenerateAndShiftObstructions

/-! ### 8. Cayley Cubic `9 * B = 4` Splitting Witness (`p ≥ 5`) -/

section CayleyCubicSplitting

private lemma zmod_ne_zero_of_prime_ne {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q) :
    (q : ZMod p) ≠ 0 :=
  fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))

/-- On the Cayley cubic `genMarkoffGraph (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)`, the invariant subset
of solutions whose scaled coordinates all satisfy `IsSquare ((3 * x i) ^ 2 - 4)`. -/
@[expose] def cayleySquareLocus (p : ℕ) :
    Set (genMarkoffSetNonzero (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)) :=
  {u | ∀ i : Fin 3, IsSquare ((3 * u.1 i) ^ 2 - 4)}
/-- Membership characterization of `cayleySquareLocus p`. -/
@[grind =] theorem mem_cayleySquareLocus_iff {p : ℕ}
    {u : genMarkoffSetNonzero (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)} :
    u ∈ cayleySquareLocus p ↔ ∀ i : Fin 3, IsSquare ((3 * u.1 i) ^ 2 - 4) := Iff.rfl

private lemma cayley_eq_scaled {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {x : Fin 3 → ZMod p} (hsol : x ∈ genMarkoffSet (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)) :
    (3 * x 0) ^ 2 + (3 * x 1) ^ 2 + (3 * x 2) ^ 2 - (3 * x 0) * (3 * x 1) * (3 * x 2) = 4 := by
  rw [mem_genMarkoffSet_iff] at hsol
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  linear_combination 9 * hsol + 4 * mul_inv_cancel₀ h9

private lemma cayley_vieta_sq_preserve {p : ℕ} [Fact p.Prime]
    {X Y Z : ZMod p} (heq : X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z = 4)
    (hX : IsSquare (X ^ 2 - 4)) (hY : IsSquare (Y ^ 2 - 4)) :
    IsSquare ((Y * Z - X) ^ 2 - 4) := by
  set X' := Y * Z - X
  have hid : (X' ^ 2 - 4) * (Y ^ 2 - 4) = (X' * Y - 2 * Z) ^ 2 := by
    linear_combination -4 * (by linear_combination heq : X' ^ 2 + Y ^ 2 + Z ^ 2 - X' * Y * Z = 4)
  rcases hY with ⟨s, hs⟩; by_cases hs0 : s = 0
  · rcases mul_eq_zero.mp
      (by linear_combination hs + s * hs0 : (Y - 2) * (Y + 2) = 0) with h | h
    · have hYeq : Y = 2 := sub_eq_zero.mp h; rw [hYeq] at heq
      have hXeq : X = Z := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination heq))
      rwa [show X' = X by dsimp only [X']; rw [hYeq, hXeq]; ring]
    · have hYeq : Y = -2 := eq_neg_of_add_eq_zero_left h; rw [hYeq] at heq
      have hXeq := eq_neg_of_add_eq_zero_left
        (sq_eq_zero_iff.mp (by linear_combination heq : (X + Z) ^ 2 = 0))
      rwa [show X' = X by dsimp only [X']; rw [hYeq, hXeq]; ring]
  · refine ⟨(X' * Y - 2 * Z) / s, ?_⟩
    rw [show Y ^ 2 - 4 = s ^ 2 by rw [hs, sq]] at hid; field_simp [hs0]; linear_combination hid

private lemma mul_three_genMarkoffVieta_self {R : Type*} [CommRing R] (a : Fin 3 → R)
    (j : Fin 3) : 3 * genMarkoffVieta (3 : R) j a j =
      (3 * a (j + 1)) * (3 * a (j + 2)) - 3 * a j := by rw [genMarkoffVieta_apply_self]; ring

/-- For prime `p ≠ 3`, reachability preserves membership in `cayleySquareLocus p`. -/
theorem mem_cayleySquareLocus_of_reachable {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {u v : genMarkoffSetNonzero (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)}
    (h : (genMarkoffGraph (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)).Reachable u v)
    (hu : u ∈ cayleySquareLocus p) : v ∈ cayleySquareLocus p := by
  have hstep : ∀ {a b : genMarkoffSetNonzero (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)},
      a ∈ cayleySquareLocus p → IsGenMarkoffStep 3 a.1 b.1 → b ∈ cayleySquareLocus p := by
    intro a b ha hab; have hscaled := cayley_eq_scaled hp3 a.2.1
    rcases hab with ⟨σ, hσ⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · intro j; rw [hσ]; exact ha (σ j)
    · intro j; rw [hi]; by_cases hj : j = i <;> simpa [hj, mul_neg, neg_sq] using ha j
    · intro j; rw [hi]; rcases eq_or_ne j i with rfl | hj
      · rw [mul_three_genMarkoffVieta_self]
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> norm_num
        exacts [cayley_vieta_sq_preserve hscaled (ha 0) (ha 1),
          cayley_vieta_sq_preserve (by linear_combination hscaled) (ha 1) (ha 2),
          cayley_vieta_sq_preserve (by linear_combination hscaled) (ha 2) (ha 0)]
      · rw [genMarkoffVieta_apply_of_ne _ hj]; exact ha j
  rcases h with ⟨w⟩; induction w with
  | nil => exact hu
  | @cons _ _ _ hab _ ih => exact ih (hstep hu hab.2)

/-- For `p ≠ 3`, `cayleySquareLocus p` (and its complement) is a union of connected components. -/
theorem mem_cayleySquareLocus_iff_of_reachable {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {u v : genMarkoffSetNonzero (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)}
    (h : (genMarkoffGraph (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)).Reachable u v) :
    u ∈ cayleySquareLocus p ↔ v ∈ cayleySquareLocus p :=
  ⟨mem_cayleySquareLocus_of_reachable hp3 h, mem_cayleySquareLocus_of_reachable hp3 h.symm⟩

private lemma card_sq_sub_four_sets {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let sqX := Finset.univ.filter (fun X : ZMod p ↦ X ^ 2 ≠ 4 ∧ IsSquare (X ^ 2 - 4))
    let nsqX := Finset.univ.filter (fun X : ZMod p ↦ ¬ IsSquare (X ^ 2 - 4))
    sqX.card = (p - 3) / 2 ∧ nsqX.card = (p - 1) / 2 := by
  intro sqX nsqX
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_prime_ne Nat.prime_two (by omega)
  let phi : (ZMod p)ˣ → ZMod p := fun t ↦ (t : ZMod p) + ((t⁻¹ : (ZMod p)ˣ) : ZMod p)
  let U : Finset (ZMod p)ˣ := Finset.univ \ ({1, -1} : Finset (ZMod p)ˣ)
  have h1ne : (1 : (ZMod p)ˣ) ≠ -1 := fun h ↦
    h2 (by linear_combination (by simpa using congrArg Units.val h : (1 : ZMod p) = -1))
  have hUcard : U.card = p - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_units, ZMod.card,
      Finset.card_pair h1ne]; omega
  have hmemU : ∀ t : (ZMod p)ˣ, t ≠ t⁻¹ → t ∈ U := fun t hne ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hne (by rw [h]; simp), fun h ↦ hne (by rw [h]; simp)⟩⟩
  have hmaps : ∀ t ∈ U, phi t ∈ sqX := fun t ht ↦ by
    have ht1 : t ≠ 1 := fun h ↦ (Finset.mem_sdiff.mp ht).2 (by simp [h])
    have htn1 : t ≠ -1 := fun h ↦ (Finset.mem_sdiff.mp ht).2 (by simp [h])
    have hmul : (t : ZMod p) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by exact_mod_cast Units.mul_inv t
    have hsq : phi t ^ 2 - 4 = ((t : ZMod p) - ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 := by
      dsimp only [phi]; linear_combination 4 * hmul
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h4 ↦ ?_, ⟨_, by rw [← sq]; exact hsq⟩⟩
    have hdiff0 := sq_eq_zero_iff.mp (hsq.symm.trans (sub_eq_zero.mpr h4))
    rcases mul_eq_zero.mp (by linear_combination (t : ZMod p) * hdiff0 + hmul :
      ((t : ZMod p) - 1) * ((t : ZMod p) + 1) = 0) with h | h
    · exact ht1 (Units.ext (sub_eq_zero.mp h))
    · exact htn1 (Units.ext (eq_neg_of_add_eq_zero_left h))
  have hfib : ∀ X ∈ sqX, (U.filter (fun t ↦ phi t = X)).card = 2 := fun X hX ↦ by
    have hX4 : X ^ 2 ≠ 4 := (Finset.mem_filter.mp hX).2.1
    rcases (Finset.mem_filter.mp hX).2.2 with ⟨s, hs⟩
    have hs2 : X ^ 2 - 4 = s ^ 2 := by rw [hs, sq]
    have hs0 : s ≠ 0 := fun h ↦ hX4 (by linear_combination hs2 + s * h)
    have hprod1 : ((X + s) / 2) * ((X - s) / 2) = 1 := by field_simp [h2]; linear_combination hs2
    let t₀ : (ZMod p)ˣ := ⟨(X + s) / 2, (X - s) / 2, hprod1, by rw [mul_comm]; exact hprod1⟩
    have ht₀_phi : phi t₀ = X := by change (X + s) / 2 + (X - s) / 2 = X; field_simp [h2]; ring
    have ht₀_ne_inv : t₀ ≠ t₀⁻¹ := fun h ↦ hs0 <| by
      have hv : (X + s) / 2 = (X - s) / 2 := congrArg Units.val h
      have hmul2 := congrArg (2 * ·) hv; field_simp [h2] at hmul2
      exact (mul_eq_zero.mp (by linear_combination hmul2 : (2 : ZMod p) * s = 0)).resolve_left h2
    have hfilt : U.filter (fun t ↦ phi t = X) = {t₀, t₀⁻¹} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, hpt⟩ ↦ ?_, ?_⟩
      · have hmul : (t : ZMod p) * (t⁻¹ : (ZMod p)ˣ) = 1 := by exact_mod_cast Units.mul_inv t
        have hmul0 : (t₀ : ZMod p) * (t₀⁻¹ : (ZMod p)ˣ) = 1 := by exact_mod_cast Units.mul_inv t₀
        have hquad : ((t : ZMod p) - (t₀ : ZMod p)) *
            ((t : ZMod p) - ((t₀⁻¹ : (ZMod p)ˣ) : ZMod p)) = 0 := by
          dsimp only [phi] at hpt ht₀_phi
          linear_combination (t : ZMod p) * (hpt - ht₀_phi) - hmul + hmul0
        exact (mul_eq_zero.mp hquad).imp (fun h ↦ Units.ext (sub_eq_zero.mp h))
          fun h ↦ Units.ext (sub_eq_zero.mp h)
      · rintro (rfl | rfl)
        · exact ⟨hmemU t₀ ht₀_ne_inv, ht₀_phi⟩
        · exact ⟨hmemU t₀⁻¹ (by simpa [eq_comm] using ht₀_ne_inv),
            by dsimp only [phi] at ht₀_phi ⊢; rw [inv_inv, add_comm]; exact ht₀_phi⟩
    rw [hfilt, Finset.card_pair ht₀_ne_inv]
  have h2sq : 2 * sqX.card = p - 3 := by
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum; omega
  have hpart : sqX ∪ nsqX ∪ ({2, -2} : Finset (ZMod p)) = Finset.univ := by
    ext X; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, iff_true, sqX, nsqX]
    by_cases h4 : X ^ 2 = 4
    · exact Or.inr ((mul_eq_zero.mp (by linear_combination h4 : (X - 2) * (X + 2) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left)
    · exact Or.inl (if hs : IsSquare (X ^ 2 - 4) then Or.inl ⟨h4, hs⟩ else Or.inr hs)
  have hdisj1 : Disjoint sqX nsqX := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.2
  have hdisj2 : Disjoint (sqX ∪ nsqX) ({2, -2} : Finset (ZMod p)) := Finset.disjoint_right.mpr
    fun X hX ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sqX, nsqX, not_or]
      rcases hX with rfl | rfl <;> exact ⟨fun h ↦ h.1 (by norm_num), not_not.mpr ⟨0, by norm_num⟩⟩
  have h2ne : (2 : ZMod p) ≠ -2 := fun h ↦ mul_ne_zero h2 h2 (by linear_combination h)
  have htot : sqX.card + nsqX.card + 2 = p := by
    have hcard := congrArg Finset.card hpart
    rwa [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_pair h2ne, Finset.card_univ, ZMod.card] at hcard
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left (by omega)
  omega

private lemma isSquare_mul_of_not_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have ha0 : a ≠ 0 := fun h ↦ ha ⟨0, by simp [h]⟩; have hb0 : b ≠ 0 := fun h ↦ hb ⟨0, by simp [h]⟩
  refine (FiniteField.isSquare_iff hchar (mul_ne_zero ha0 hb0)).mpr ?_
  rw [mul_pow, (FiniteField.pow_dichotomy hchar ha0).resolve_left
    (mt (FiniteField.isSquare_iff hchar ha0).mpr ha),
    (FiniteField.pow_dichotomy hchar hb0).resolve_left
    (mt (FiniteField.isSquare_iff hchar hb0).mpr hb), neg_one_mul, neg_neg]

private def cayleyFibZ {p : ℕ} [NeZero p] (X Y : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun Z ↦ (2 * Z - X * Y) ^ 2 = (X ^ 2 - 4) * (Y ^ 2 - 4))

private lemma mem_cayleyFibZ_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {X Y Z : ZMod p} :
    Z ∈ cayleyFibZ X Y ↔ X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z = 4 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  simp only [cayleyFibZ, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ mul_left_cancel₀ h4 (by linear_combination h), fun h ↦ by linear_combination 4 * h⟩

private lemma card_cayleyFibZ_of_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {X Y : ZMod p}
    (h0 : (X ^ 2 - 4) * (Y ^ 2 - 4) = 0) : (cayleyFibZ X Y).card = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  rw [show cayleyFibZ X Y = {(X * Y) / 2} by
    ext Z; simp only [cayleyFibZ, Finset.mem_filter, Finset.mem_univ, true_and, h0, sq_eq_zero_iff,
      Finset.mem_singleton]
    exact ⟨fun h ↦ by field_simp [h2]; linear_combination h,
      fun h ↦ by rw [h]; field_simp [h2]; ring⟩, Finset.card_singleton]

private lemma card_cayleyFibZ_of_isSquare_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {X Y : ZMod p} (hne : (X ^ 2 - 4) * (Y ^ 2 - 4) ≠ 0)
    (hsq : IsSquare ((X ^ 2 - 4) * (Y ^ 2 - 4))) : (cayleyFibZ X Y).card = 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  rcases hsq with ⟨s, hs⟩; have hs0 : s ≠ 0 := fun h ↦ hne (by rw [hs, h, mul_zero])
  have hpair : (X * Y + s) / 2 ≠ (X * Y - s) / 2 := fun h ↦ mul_ne_zero h2 hs0 <| by
    have hmul := congrArg (2 * ·) h; field_simp [h2] at hmul; linear_combination hmul
  rw [show cayleyFibZ X Y = {(X * Y + s) / 2, (X * Y - s) / 2} by
    ext Z; simp only [cayleyFibZ, Finset.mem_filter, Finset.mem_univ, true_and, hs, ← sq s,
      sq_eq_sq_iff_eq_or_eq_neg, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.imp (fun h1 ↦ by field_simp [h2]; linear_combination h1)
        fun h1 ↦ by field_simp [h2]; linear_combination h1,
      fun h ↦ h.imp (fun h1 ↦ by rw [h1]; field_simp [h2]; ring)
        fun h1 ↦ by rw [h1]; field_simp [h2]; ring⟩, Finset.card_pair hpair]

/-- Lower bounds on the cardinalities of `cayleySquareLocus p` and its complement for `p ≥ 5`. -/
theorem card_cayleySquareLocus_and_compl_ge {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((p - 3) / 2) * (p - 1) ≤ (cayleySquareLocus p).ncard ∧
      ((p - 1) / 2) * (p + 1) ≤ ((cayleySquareLocus p)ᶜ).ncard := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have h2ne : (2 : ZMod p) ≠ -2 := fun h ↦ mul_ne_zero h2 h2 (by linear_combination h)
  have h3div : ∀ w : ZMod p, (3 : ZMod p) * (w / 3) = w := fun w ↦ mul_div_cancel₀ w h3
  let mkSol : (X Y Z : ZMod p) → Z ∈ cayleyFibZ X Y →
      genMarkoffSetNonzero (3 : ZMod p) (4 * (9 : ZMod p)⁻¹) := fun X Y Z hZ ↦
    ⟨![X / 3, Y / 3, Z / 3], by
      have hcon := (mem_cayleyFibZ_iff hp2).mp hZ
      refine ⟨mem_genMarkoffSet_iff.mpr ?_, fun h0 ↦ ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [show (9 : ZMod p) = 3 ^ 2 by norm_num]; field_simp [h3]; linear_combination hcon
      · have hxyz : ∀ w, (w / 3 : ZMod p) = 0 → w = 0 := fun w hw ↦ by
          simpa [h3div] using congrArg ((3 : ZMod p) * ·) hw
        rw [hxyz X (congrFun h0 0), hxyz Y (congrFun h0 1), hxyz Z (congrFun h0 2)] at hcon
        exact mul_ne_zero h2 h2 (by linear_combination -hcon)⟩
  have hmk_inj : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ZMod p},
      (![X₁ / 3, Y₁ / 3, Z₁ / 3] : Fin 3 → ZMod p) = ![X₂ / 3, Y₂ / 3, Z₂ / 3] →
        X₁ = X₂ ∧ Y₁ = Y₂ ∧ Z₁ = Z₂ := fun hval ↦
    ⟨by simpa [h3div] using congrArg ((3 : ZMod p) * ·) (congrFun hval 0),
      by simpa [h3div] using congrArg ((3 : ZMod p) * ·) (congrFun hval 1),
      by simpa [h3div] using congrArg ((3 : ZMod p) * ·) (congrFun hval 2)⟩
  obtain ⟨hsqCard, hnsqCard⟩ := card_sq_sub_four_sets (p := p) hp5
  let sqX := Finset.univ.filter (fun X : ZMod p ↦ X ^ 2 ≠ 4 ∧ IsSquare (X ^ 2 - 4))
  let nsqX := Finset.univ.filter (fun X : ZMod p ↦ ¬ IsSquare (X ^ 2 - 4))
  let twoSet : Finset (ZMod p) := {2, -2}
  have hdisj_sq : Disjoint sqX twoSet := Finset.disjoint_right.mpr fun X hX h ↦ by
    simp only [twoSet, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> exact (Finset.mem_filter.mp h).2.1 (by norm_num)
  have hdisj_nsq : Disjoint nsqX twoSet := Finset.disjoint_right.mpr fun X hX h ↦ by
    simp only [twoSet, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> exact (Finset.mem_filter.mp h).2 ⟨0, by norm_num⟩
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
  let S₁ := sqX.sigma (fun X ↦ (sqX ∪ twoSet).sigma (fun Y ↦ cayleyFibZ X Y))
  let S₂ := nsqX.sigma (fun X ↦ (nsqX ∪ twoSet).sigma (fun Y ↦ cayleyFibZ X Y))
  have htwo_sum : ∀ X : ZMod p, ∑ Y ∈ twoSet, (cayleyFibZ X Y).card = 2 := fun X ↦ by
    have ht : ∀ Y ∈ twoSet, (cayleyFibZ X Y).card = 1 := fun Y hY ↦ by
      simp only [twoSet, Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl <;> exact card_cayleyFibZ_of_zero hp2 (by norm_num)
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair h2ne]
  have hS₁_card : S₁.card = ((p - 3) / 2) * (p - 1) := by
    simp only [S₁, Finset.card_sigma]
    have hinner : ∀ X ∈ sqX, ∑ Y ∈ sqX ∪ twoSet, (cayleyFibZ X Y).card = p - 1 := fun X hX ↦ by
      have hX4 : X ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hX).2.1
      rw [Finset.sum_union hdisj_sq, htwo_sum X, Finset.sum_congr rfl fun Y hY ↦
        card_cayleyFibZ_of_isSquare_ne_zero hp2
          (mul_ne_zero hX4 (sub_ne_zero.mpr (Finset.mem_filter.mp hY).2.1))
          ((Finset.mem_filter.mp hX).2.2.mul (Finset.mem_filter.mp hY).2.2),
        Finset.sum_const, smul_eq_mul, hsqCard]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hsqCard]
  have hS₂_card : S₂.card = ((p - 1) / 2) * (p + 1) := by
    simp only [S₂, Finset.card_sigma]
    have hinner : ∀ X ∈ nsqX, ∑ Y ∈ nsqX ∪ twoSet, (cayleyFibZ X Y).card = p + 1 := fun X hX ↦ by
      have hXnsq : ¬ IsSquare (X ^ 2 - 4) := (Finset.mem_filter.mp hX).2
      have hX4 : X ^ 2 - 4 ≠ 0 := fun h ↦ hXnsq ⟨0, by simp [h]⟩
      rw [Finset.sum_union hdisj_nsq, htwo_sum X, Finset.sum_congr rfl fun Y hY ↦ by
        have hYnsq : ¬ IsSquare (Y ^ 2 - 4) := (Finset.mem_filter.mp hY).2
        have hmul0 : (X ^ 2 - 4) * (Y ^ 2 - 4) ≠ 0 := mul_ne_zero hX4 fun h ↦ hYnsq ⟨0, by simp [h]⟩
        exact card_cayleyFibZ_of_isSquare_ne_zero hp2 hmul0
          (isSquare_mul_of_not_isSquare_zmod hp2 hXnsq hYnsq),
        Finset.sum_const, smul_eq_mul, hnsqCard]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hnsqCard]
  refine ⟨?_, ?_⟩
  · rw [← hS₁_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    let f : S₁ → cayleySquareLocus p := fun q ↦
      ⟨mkSol q.1.1 q.1.2.1 q.1.2.2 (Finset.mem_sigma.mp (Finset.mem_sigma.mp q.2).2).2, fun i ↦ by
        have hX := (Finset.mem_filter.mp (Finset.mem_sigma.mp q.2).1).2
        have hY := (Finset.mem_sigma.mp (Finset.mem_sigma.mp q.2).2).1
        have hZ := (mem_cayleyFibZ_iff hp2).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp q.2).2).2
        fin_cases i
        · simpa [mkSol, h3div] using hX.2
        · simp only [Fin.mk_one, mkSol, Matrix.cons_val_one, Matrix.cons_val_zero, h3div]
          rcases Finset.mem_union.mp hY with hY1 | hY2
          · exact (Finset.mem_filter.mp hY1).2.2
          · simp only [twoSet, Finset.mem_insert, Finset.mem_singleton] at hY2
            rcases hY2 with hYeq | hYeq <;> exact ⟨0, by rw [hYeq]; norm_num⟩
        · simp only [Fin.reduceFinMk, mkSol, Matrix.cons_val, h3div]
          rcases hX.2 with ⟨s, hs⟩; have hs2 : q.1.1 ^ 2 - 4 = s ^ 2 := by rw [hs, sq]
          have hs0 : s ≠ 0 := fun h ↦ hX.1 (by linear_combination hs2 + s * h)
          refine ⟨(q.1.1 * q.1.2.2 - 2 * q.1.2.1) / s, ?_⟩; field_simp [hs0]
          have hid : (q.1.1 ^ 2 - 4) * (q.1.2.2 ^ 2 - 4) =
              (q.1.1 * q.1.2.2 - 2 * q.1.2.1) ^ 2 := by linear_combination -4 * hZ
          rw [hs2] at hid; linear_combination hid⟩
    refine Nat.card_le_card_of_injective f fun ⟨⟨x₁, y₁, z₁⟩, hq₁⟩ ⟨⟨x₂, y₂, z₂⟩, hq₂⟩ h ↦ ?_
    obtain ⟨rfl, rfl, rfl⟩ := hmk_inj (congrArg Subtype.val (congrArg Subtype.val h)); rfl
  · rw [← hS₂_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    let g : S₂ → ((cayleySquareLocus p)ᶜ : Set _) := fun q ↦
      ⟨mkSol q.1.1 q.1.2.1 q.1.2.2 (Finset.mem_sigma.mp (Finset.mem_sigma.mp q.2).2).2, by
        rw [Set.mem_compl_iff, mem_cayleySquareLocus_iff]
        exact fun hall ↦ (Finset.mem_filter.mp (Finset.mem_sigma.mp q.2).1).2
          (by simpa [mkSol, h3div] using hall 0)⟩
    refine Nat.card_le_card_of_injective g fun ⟨⟨x₁, y₁, z₁⟩, hq₁⟩ ⟨⟨x₂, y₂, z₂⟩, hq₂⟩ h ↦ ?_
    obtain ⟨rfl, rfl, rfl⟩ := hmk_inj (congrArg Subtype.val (congrArg Subtype.val h)); rfl

/-- **Cayley cubic `9 * B = 4` splitting.** For every prime `p ≥ 5` and every connected component
`C` of `genMarkoffGraph (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)`, at least `((p - 3) / 2) * (p - 1)`
vertices lie outside `C`. -/
theorem cayley_complementCard_ge {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (C : (genMarkoffGraph (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)).ConnectedComponent) :
    ((p - 3) / 2) * (p - 1) ≤ ConnectedComponent.complementCard C := by
  obtain ⟨hsq, hnsq⟩ := card_cayleySquareLocus_and_compl_ge (p := p) hp5
  rw [← ConnectedComponent.ncard_compl_supp C]; rcases C.nonempty_supp with ⟨u, hu⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
  by_cases hmem : u ∈ cayleySquareLocus p
  · refine ((Nat.mul_le_mul (Nat.div_le_div_right (by omega)) (by omega)).trans hnsq).trans
      (Set.ncard_le_ncard (fun v hv hvc ↦ hv (mem_cayleySquareLocus_of_reachable (by omega)
        (SimpleGraph.ConnectedComponent.exact (hu.trans
          (by rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvc : _ = C).symm)) hmem))
        (Set.toFinite _))
  · exact hsq.trans (Set.ncard_le_ncard (fun v hv hvc ↦ hmem (mem_cayleySquareLocus_of_reachable
      (by omega) (SimpleGraph.ConnectedComponent.exact
        ((by rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvc : _ = C).trans hu.symm)) hv))
      (Set.toFinite _))

/-- On the Cayley cubic `B = 4 * (9 : ZMod p)⁻¹` (`5 ≤ p`), `HasGiantComponent` fails for every
threshold `E < ((p - 3) / 2) * (p - 1)`. -/
theorem not_hasGiantComponent_cayley {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {E : ℝ}
    (hE : E < ((((p - 3) / 2) * (p - 1) : ℕ) : ℝ)) :
    ¬ HasGiantComponent (genMarkoffGraph (3 : ZMod p) (4 * (9 : ZMod p)⁻¹)) E :=
  fun ⟨C, hC⟩ ↦ (hE.trans_le (Nat.cast_le.mpr (cayley_complementCard_ge hp5 C))).not_ge hC

/-- Sharpness of `9 * B ≠ 4` for power-saving giant components: for every `ε < 2`, no threshold
`p₀` makes `∀ B : ZMod p, HasGiantComponent (genMarkoffGraph (3 : ZMod p) B) (p ^ ε)` hold for
all primes `p ≥ p₀`. -/
theorem not_forall_hasGiantComponent_rpow {ε : ℝ} (hε : ε < 2) :
    ¬ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : ZMod p, HasGiantComponent (genMarkoffGraph (3 : ZMod p) B) ((p : ℝ) ^ ε) := by
  rintro ⟨p₀, hp₀⟩; have hpos : 0 < (2 : ℝ) - ε := by linarith
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes
    (max (max p₀ 9) (Nat.ceil ((4 : ℝ) ^ ((1 : ℝ) / (2 - ε))) + 1))
  have : Fact p.Prime := ⟨hp⟩
  have hp9 : 9 ≤ p := (le_max_right p₀ 9).trans ((le_max_left _ _).trans hge)
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hquadR : (p : ℝ) ^ 2 / 4 ≤ ((((p - 3) / 2) * (p - 1) : ℕ) : ℝ) := by
    have hquad : p ^ 2 ≤ 4 * (((p - 3) / 2) * (p - 1)) := by
      rw [show 4 * (((p - 3) / 2) * (p - 1)) = 2 * (2 * ((p - 3) / 2)) * (p - 1) by ring,
        show 2 * ((p - 3) / 2) = p - 3 by omega]
      zify [show 3 ≤ p by omega, show 1 ≤ p by omega]; nlinarith
    have hcast : ((p ^ 2 : ℕ) : ℝ) ≤ ((4 * (((p - 3) / 2) * (p - 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hquad
    push_cast at hcast ⊢; linarith
  have hp_gt : (4 : ℝ) ^ ((1 : ℝ) / (2 - ε)) < (p : ℝ) := by
    have h2 : ((Nat.ceil ((4 : ℝ) ^ ((1 : ℝ) / (2 - ε))) : ℝ)) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hge
    linarith [Nat.le_ceil ((4 : ℝ) ^ ((1 : ℝ) / (2 - ε)))]
  have h4lt : (4 : ℝ) < (p : ℝ) ^ ((2 : ℝ) - ε) := by
    simpa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), inv_mul_cancel₀ hpos.ne'] using
      Real.rpow_lt_rpow (by positivity) hp_gt hpos
  have hpe_lt : (p : ℝ) ^ ε < (p : ℝ) ^ 2 / 4 := by
    have hmul := mul_lt_mul_of_pos_right h4lt (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < p) ε)
    rw [← Real.rpow_add (by positivity), sub_add_cancel, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast] at hmul; linarith
  exact not_hasGiantComponent_cayley (p := p) (by omega) (by linarith)
    (hp₀ p ((le_max_left p₀ 9).trans ((le_max_left _ _).trans hge)) (4 * (9 : ZMod p)⁻¹))

/-- Sharpness of `9 * B ≠ 4` for subexponential KSV giant components: for every `δ < 1 / 2`, no
threshold `p₀` makes
`∀ B : ZMod p, HasGiantComponent (genMarkoffGraph (3 : ZMod p) B) (exp ((log p) ^ (1 / 2 + δ)))`
hold for all primes `p ≥ p₀`. -/
theorem not_forall_hasGiantComponent_exp {δ : ℝ} (hδ : δ < (1 : ℝ) / 2) :
    ¬ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : ZMod p, HasGiantComponent (genMarkoffGraph (3 : ZMod p) B)
        (Real.exp ((Real.log p) ^ ((1 : ℝ) / 2 + δ))) := by
  rintro ⟨p₀, hp₀⟩
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max (max p₀ 7) (Nat.ceil (Real.exp 2)))
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := (le_max_right p₀ 7).trans ((le_max_left _ _).trans hge)
  have hlog2 : (2 : ℝ) ≤ Real.log (p : ℝ) := (Real.log_exp 2).symm.trans_le (Real.log_le_log
    (Real.exp_pos 2) ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hge)))
  have hrpow_lt : (Real.log (p : ℝ)) ^ ((1 : ℝ) / 2 + δ) < Real.log (p : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < Real.log (p : ℝ))
      (by linarith : (1 : ℝ) / 2 + δ < 1)
  have hexp_lt : Real.exp ((Real.log (p : ℝ)) ^ ((1 : ℝ) / 2 + δ)) < (p : ℝ) :=
    (Real.exp_lt_exp.mpr hrpow_lt).trans_eq (Real.exp_log (by positivity))
  have hp_leR : (p : ℝ) ≤ ((((p - 3) / 2) * (p - 1) : ℕ) : ℝ) := Nat.cast_le.mpr
    (by have := Nat.mul_le_mul_right (p - 1) (by omega : 2 ≤ (p - 3) / 2); omega)
  exact not_hasGiantComponent_cayley (p := p) (by omega) (by linarith)
    (hp₀ p ((le_max_left p₀ 7).trans ((le_max_left _ _).trans hge)) (4 * (9 : ZMod p)⁻¹))

end CayleyCubicSplitting

end PaperLib.NumberTheory.Diophantine
