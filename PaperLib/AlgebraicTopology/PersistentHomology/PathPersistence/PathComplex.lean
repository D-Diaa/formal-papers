module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Path Precomplexes, Max-Extension Filtrations, and Degree-0 Betti Formulas

This module develops the one-dimensional path simplicial precomplex $P_n$ on `Fin (n + 1)`,
max-extension vertex weights, the degree-`0` persistent homology diagram over `ZMod 2`, strict
sublevel precomplexes, and exact zeroth Betti formulas via boundary injectivity and
left-endpoint roots.

## Main declarations

- `PreAbstractSimplicialComplex.pathComplex`,
  `PreAbstractSimplicialComplex.maxExtensionWeight`,
  `PreAbstractSimplicialComplex.pathSublevelHomologyDiagram`,
  `PreAbstractSimplicialComplex.pathStrictSublevel`: path simplicial precomplex on `Fin (n + 1)`,
  max-extension vertex weight, sublevel homology diagram over `ZMod 2`, and strict sublevel
  precomplex.
- `PreAbstractSimplicialComplex.simplexZeroEquiv`,
  `PreAbstractSimplicialComplex.simplexOneEquivOfLePathComplex`,
  `PreAbstractSimplicialComplex.natCard_simplex_zero`,
  `PreAbstractSimplicialComplex.natCard_simplex_one_of_le_pathComplex`: simplex-counting
  identifications for subcomplexes of `pathComplex n`.
- `PreAbstractSimplicialComplex.injective_zmodTwoBoundary_zero_of_le_pathComplex`,
  `PreAbstractSimplicialComplex.finrank_zmodTwoHomology_zero_add_natCard_of_le_pathComplex`,
  `PreAbstractSimplicialComplex.finrank_pathSublevelHomologyDiagram_add_edges`,
  `PreAbstractSimplicialComplex.finrank_pathSublevelHomologyDiagram_eq_sub`,
  `PreAbstractSimplicialComplex.finrank_pathSublevelHomologyDiagram_eq_rootCard`: degree-`0`
  boundary injectivity and exact zeroth Betti formulas.
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory

namespace PreAbstractSimplicialComplex

/-! ### Path precomplex, max-extension weight, and sublevel homology diagram -/

section PathComplex

/-- The path simplicial precomplex $P_n$ on `Fin (n + 1)` with vertex singletons `{j}` and
adjacent edges `{j.castSucc, j.succ}`. -/
def pathComplex (n : ℕ) : PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {σ : Finset (Fin (n + 1)) | σ.card = 1 ∨ ∃ j : Fin n, σ = {j.castSucc, j.succ}}
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    have hσne : σ.Nonempty := by
      rcases hσ with h | ⟨j, rfl⟩
      · exact Finset.card_pos.mp (by omega)
      · exact Finset.insert_nonempty _ _
    refine ⟨hσne, fun τ hτσ hτ ↦ ?_⟩
    rcases hσ with hcard | ⟨j, rfl⟩
    · have := (Finset.card_le_card hτσ).trans_eq hcard
      have := Finset.card_pos.mpr hτ; exact Or.inl (by omega)
    · have hle : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans Finset.card_le_two
      have hpos : 0 < τ.card := Finset.card_pos.mpr hτ
      have hpair : ({j.castSucc, j.succ} : Finset (Fin (n + 1))).card = 2 :=
        Finset.card_pair j.castSucc_lt_succ.ne
      rcases Nat.lt_or_eq_of_le hle with _ | _
      · exact Or.inl (by omega)
      · exact Or.inr ⟨j, Finset.eq_of_subset_of_card_le hτσ (by omega)⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.pathComplex`. -/
lemma pathComplex_def (n : ℕ) :
    pathComplex n =
      { faces := {σ | σ.card = 1 ∨ ∃ j : Fin n, σ = {j.castSucc, j.succ}}
        isRelLowerSet_faces := (pathComplex n).isRelLowerSet_faces } := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.pathComplex`. -/
@[simp, grind =]
lemma mem_pathComplex_iff {n : ℕ} {σ : Finset (Fin (n + 1))} :
    σ ∈ pathComplex n ↔ σ.card = 1 ∨ ∃ j : Fin n, σ = {j.castSucc, j.succ} := Iff.rfl

/-- `PreAbstractSimplicialComplex.pathComplex n` has finitely many faces. -/
theorem finite_faces_pathComplex (n : ℕ) : (pathComplex n).faces.Finite := Set.toFinite _

/-- Any subcomplex `L ≤ pathComplex n` has no `(k + 2)`-simplices. -/
theorem isEmpty_simplex_of_le_pathComplex {n : ℕ}
    {L : PreAbstractSimplicialComplex (Fin (n + 1))} (hL : L ≤ pathComplex n) (k : ℕ) :
    IsEmpty (L.Simplex (k + 2)) := ⟨fun ⟨_, hσ, hcard⟩ ↦ by
  rcases mem_pathComplex_iff.mp (hL hσ) with _ | ⟨j, rfl⟩
  · omega
  · have : ({j.castSucc, j.succ} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two; omega⟩

/-- Bijection between `0`-simplices of `L` and active vertex singletons `{v} ∈ L`. -/
noncomputable def simplexZeroEquiv {V : Type*} (L : PreAbstractSimplicialComplex V) :
    L.Simplex 0 ≃ {v : V // ({v} : Finset V) ∈ L} where
  toFun σ := ⟨(Finset.card_eq_one.mp σ.2.2).choose,
    by rw [← (Finset.card_eq_one.mp σ.2.2).choose_spec]; exact σ.2.1⟩
  invFun v := ⟨{v.1}, v.2, Finset.card_singleton v.1⟩
  left_inv σ := Subtype.ext ((Finset.card_eq_one.mp σ.2.2).choose_spec).symm
  right_inv v := Subtype.ext (Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton v.1)).choose_spec.symm)

/-- Coefficient-set identity for the inverse of `PreAbstractSimplicialComplex.simplexZeroEquiv`. -/
@[simp]
lemma simplexZeroEquiv_symm_apply_coe {V : Type*} (L : PreAbstractSimplicialComplex V)
    (v : {v : V // ({v} : Finset V) ∈ L}) : ((simplexZeroEquiv L).symm v).1 = {v.1} := rfl

lemma pair_castSucc_succ_inj {n : ℕ} {j k : Fin n}
    (h : ({j.castSucc, j.succ} : Finset (Fin (n + 1))) = {k.castSucc, k.succ}) : j = k := by
  have h1 : j.castSucc ∈ ({k.castSucc, k.succ} : Finset (Fin (n + 1))) :=
    h ▸ Finset.mem_insert_self _ _
  have h2 : k.castSucc ∈ ({j.castSucc, j.succ} : Finset (Fin (n + 1))) :=
    h.symm ▸ Finset.mem_insert_self _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have h1' := congrArg Fin.val h1 <;> have h2' := congrArg Fin.val h2 <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2' <;> omega

/-- Bijection between `1`-simplices of any `L ≤ pathComplex n` and active edge indices. -/
noncomputable def simplexOneEquivOfLePathComplex {n : ℕ}
    {L : PreAbstractSimplicialComplex (Fin (n + 1))} (hL : L ≤ pathComplex n) :
    L.Simplex 1 ≃ {j : Fin n // ({j.castSucc, j.succ} : Finset (Fin (n + 1))) ∈ L} where
  toFun σ := have h : ∃ j : Fin n, σ.1 = {j.castSucc, j.succ} :=
      (mem_pathComplex_iff.mp (hL σ.2.1)).resolve_left (by have := σ.2.2; omega)
    ⟨h.choose, h.choose_spec ▸ σ.2.1⟩
  invFun j := ⟨{j.1.castSucc, j.1.succ}, j.2, Finset.card_pair j.1.castSucc_lt_succ.ne⟩
  left_inv σ := Subtype.ext <|
    ((mem_pathComplex_iff.mp (hL σ.2.1)).resolve_left (by have := σ.2.2; omega)).choose_spec.symm
  right_inv j := Subtype.ext <| (pair_castSucc_succ_inj (⟨j.1, rfl⟩ : ∃ k : Fin n,
    ({j.1.castSucc, j.1.succ} : Finset (Fin (n + 1))) = {k.castSucc, k.succ}).choose_spec).symm

/-- Underlying finset of the inverse of
`PreAbstractSimplicialComplex.simplexOneEquivOfLePathComplex`. -/
@[simp]
lemma simplexOneEquivOfLePathComplex_symm_apply_coe {n : ℕ}
    {L : PreAbstractSimplicialComplex (Fin (n + 1))} (hL : L ≤ pathComplex n)
    (j : {j : Fin n // ({j.castSucc, j.succ} : Finset (Fin (n + 1))) ∈ L}) :
    ((simplexOneEquivOfLePathComplex hL).symm j).1 = {j.1.castSucc, j.1.succ} := rfl

/-- Cardinality of `0`-simplices in `L : PreAbstractSimplicialComplex (Fin (n + 1))`. -/
theorem natCard_simplex_zero {n : ℕ} (L : PreAbstractSimplicialComplex (Fin (n + 1))) :
    Nat.card (L.Simplex 0) = (by classical exact (Finset.univ.filter
      fun j : Fin (n + 1) ↦ ({j} : Finset (Fin (n + 1))) ∈ L).card) := by
  classical
  let s := Finset.univ.filter fun j : Fin (n + 1) ↦ ({j} : Finset (Fin (n + 1))) ∈ L
  have e : L.Simplex 0 ≃ s := (simplexZeroEquiv L).trans
    { toFun := fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
      invFun := fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Cardinality of `1`-simplices in any subcomplex `L ≤ pathComplex n`. -/
theorem natCard_simplex_one_of_le_pathComplex {n : ℕ}
    {L : PreAbstractSimplicialComplex (Fin (n + 1))} (hL : L ≤ pathComplex n) :
    Nat.card (L.Simplex 1) = (by classical exact (Finset.univ.filter
      fun j : Fin n ↦ ({j.castSucc, j.succ} : Finset (Fin (n + 1))) ∈ L).card) := by
  classical
  let s := Finset.univ.filter fun j : Fin n ↦ ({j.castSucc, j.succ} : Finset (Fin (n + 1))) ∈ L
  have e : L.Simplex 1 ≃ s := (simplexOneEquivOfLePathComplex hL).trans
    { toFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      invFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Max-extension weight `w_q(σ) = max_{j ∈ σ} q(j)` on nonempty finite subsets (`0` on `∅`). -/
noncomputable def maxExtensionWeight {V : Type*} (q : V → ℝ) (σ : Finset V) : ℝ :=
  if h : σ.Nonempty then σ.sup' h q else 0

/-- Definitional unfolding of `PreAbstractSimplicialComplex.maxExtensionWeight`. -/
lemma maxExtensionWeight_def {V : Type*} (q : V → ℝ) (σ : Finset V) :
    maxExtensionWeight q σ = if h : σ.Nonempty then σ.sup' h q else 0 := rfl

/-- Evaluation of `PreAbstractSimplicialComplex.maxExtensionWeight` on the empty finset. -/
@[simp, grind =]
lemma maxExtensionWeight_empty {V : Type*} (q : V → ℝ) : maxExtensionWeight q ∅ = 0 := by
  simp [maxExtensionWeight_def]

/-- Evaluation of `PreAbstractSimplicialComplex.maxExtensionWeight` on a singleton `{v}`. -/
@[simp, grind =]
lemma maxExtensionWeight_singleton {V : Type*} (q : V → ℝ) (v : V) :
    maxExtensionWeight q {v} = q v := by simp [maxExtensionWeight_def]

/-- Evaluation of `PreAbstractSimplicialComplex.maxExtensionWeight` on a pair `{u, v}`. -/
@[simp, grind =]
lemma maxExtensionWeight_pair {V : Type*} [DecidableEq V] (q : V → ℝ) (u v : V) :
    maxExtensionWeight q {u, v} = max (q u) (q v) := by
  rw [maxExtensionWeight_def, dite_eq_left (Finset.insert_nonempty u {v})]
  simp [Finset.sup'_insert]

/-- Characterization of `maxExtensionWeight q σ ≤ c` for nonempty `σ`. -/
lemma maxExtensionWeight_le_iff {V : Type*} (q : V → ℝ) {σ : Finset V} (hσ : σ.Nonempty)
    {c : ℝ} : maxExtensionWeight q σ ≤ c ↔ ∀ v ∈ σ, q v ≤ c := by
  rw [maxExtensionWeight_def, dite_eq_left hσ, Finset.sup'_le_iff]

/-- Characterization of `maxExtensionWeight q σ < c` for nonempty `σ`. -/
lemma maxExtensionWeight_lt_iff {V : Type*} (q : V → ℝ) {σ : Finset V} (hσ : σ.Nonempty)
    {c : ℝ} : maxExtensionWeight q σ < c ↔ ∀ v ∈ σ, q v < c := by
  rw [maxExtensionWeight_def, dite_eq_left hσ, Finset.sup'_lt_iff]

/-- The max-extension weight `maxExtensionWeight q` is face-monotone on every precomplex `K`. -/
theorem isFaceMonotone_maxExtensionWeight {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : V → ℝ) : K.IsFaceMonotone (maxExtensionWeight q) := fun _ _ _ hτ hτσ ↦ by
  rw [maxExtensionWeight_def, dite_eq_left hτ, maxExtensionWeight_def, dite_eq_left (hτ.mono hτσ)]
  exact Finset.sup'_mono q hτσ hτ

/-- Path sublevel persistent homology diagram `c ↦ H_0((P_n)_{≤ c}(w_q); ZMod 2)`. -/
noncomputable def pathSublevelHomologyDiagram {n : ℕ} (q : Fin (n + 1) → ℝ) :
    Preorder.Diagram ℝ (ModuleCat.{0} (ZMod 2)) :=
  (pathComplex n).persistentHomologyDiagram (isFaceMonotone_maxExtensionWeight (pathComplex n) q) 0

/-- Definitional unfolding of `PreAbstractSimplicialComplex.pathSublevelHomologyDiagram`. -/
lemma pathSublevelHomologyDiagram_def {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pathSublevelHomologyDiagram q = (pathComplex n).persistentHomologyDiagram
      (isFaceMonotone_maxExtensionWeight (pathComplex n) q) 0 := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.pathSublevelHomologyDiagram` at `c`. -/
@[simp, grind =]
lemma pathSublevelHomologyDiagram_obj {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    (pathSublevelHomologyDiagram q).obj c = (zmodTwoHomologyFunctor (Fin (n + 1)) 0).obj
      ((pathComplex n).weightSublevel
        (isFaceMonotone_maxExtensionWeight (pathComplex n) q) c) := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.pathSublevelHomologyDiagram`. -/
@[simp]
lemma pathSublevelHomologyDiagram_map {n : ℕ} (q : Fin (n + 1) → ℝ) {a b : ℝ} (h : a ⟶ b) :
    (pathSublevelHomologyDiagram q).map h = (zmodTwoHomologyFunctor (Fin (n + 1)) 0).map
      (homOfLE ((pathComplex n).weightSublevel_mono
        (isFaceMonotone_maxExtensionWeight (pathComplex n) q) h.le)) := rfl

/-- Strict weight sublevel precomplex `(pathComplex n)_{< c}(w_q)`. -/
def pathStrictSublevel {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {σ ∈ (pathComplex n).faces | maxExtensionWeight q σ < c}
  isRelLowerSet_faces := fun {_} ⟨hσ, hlt⟩ ↦
    ⟨((pathComplex n).isRelLowerSet_faces hσ).1, fun _ hτσ hτ ↦
      ⟨((pathComplex n).isRelLowerSet_faces hσ).2 hτσ hτ,
        lt_of_le_of_lt (isFaceMonotone_maxExtensionWeight (pathComplex n) q hσ hτ hτσ) hlt⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.pathStrictSublevel`. -/
lemma pathStrictSublevel_def {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    pathStrictSublevel q c =
      { faces := {σ ∈ (pathComplex n).faces | maxExtensionWeight q σ < c}
        isRelLowerSet_faces := (pathStrictSublevel q c).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.pathStrictSublevel`. -/
@[simp, grind =]
lemma mem_pathStrictSublevel_iff {n : ℕ} {q : Fin (n + 1) → ℝ} {c : ℝ}
    {σ : Finset (Fin (n + 1))} :
    σ ∈ pathStrictSublevel q c ↔ σ ∈ pathComplex n ∧ maxExtensionWeight q σ < c := Iff.rfl

/-- Every strict sublevel `pathStrictSublevel q c` is a subcomplex of `pathComplex n`. -/
theorem pathStrictSublevel_le_pathComplex {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    pathStrictSublevel q c ≤ pathComplex n := fun _ hσ ↦ hσ.1

end PathComplex

/-! ### Boundary injectivity and zeroth Betti formula -/

section BettiZero

private lemma zmodTwo_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a <;> [exact (ha rfl).elim; rfl]

/-- For every subcomplex `L ≤ pathComplex n`, `∂_0 : C_1(L; ZMod 2) → C_0(L; ZMod 2)` is
injective. -/
theorem injective_zmodTwoBoundary_zero_of_le_pathComplex {n : ℕ}
    {L : PreAbstractSimplicialComplex (Fin (n + 1))} (hL : L ≤ pathComplex n) :
    Function.Injective (L.zmodTwoBoundary 0) := by
  classical rw [injective_iff_map_eq_zero]; intro z hz; by_contra hz0
  let idx : L.Simplex 1 → Fin n := fun e ↦ (simplexOneEquivOfLePathComplex hL e).1
  obtain ⟨e₀, he₀_mem, he₀_max⟩ := Finset.exists_max_image z.support idx
    (Finsupp.support_nonempty_iff.mpr hz0)
  let j₀ : Fin n := idx e₀
  have he₀_eq : e₀.1 = {j₀.castSucc, j₀.succ} := (congrArg (fun x : L.Simplex 1 ↦ x.1)
    ((simplexOneEquivOfLePathComplex hL).symm_apply_apply e₀)).symm
  let τ : L.Simplex 0 := ⟨{j₀.succ}, singleton_mem_of_mem e₀.2.1
    (he₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), Finset.card_singleton _⟩
  have hval : (L.zmodTwoBoundary 0 z) τ = 0 := by rw [hz, Finsupp.zero_apply]
  have hsum : L.zmodTwoBoundary 0 z = ∑ e ∈ z.support, z e • L.zmodTwoBoundaryCell e := by
    conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ zmodTwoBoundary_single L 0 e (z e)
  rw [hsum, Finsupp.finsetSum_apply] at hval
  change ∑ e ∈ z.support, z e * (L.zmodTwoBoundaryCell e) τ = 0 at hval
  rw [Finset.sum_eq_single e₀] at hval
  · have hsub : τ.1 ⊆ e₀.1 := fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx, he₀_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [zmodTwoBoundaryCell_apply_of_subset hsub,
      zmodTwo_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp he₀_mem), mul_one] at hval
    exact one_ne_zero hval
  · intro e he_mem he_ne
    have hij : idx e < j₀ := lt_of_le_of_ne (he₀_max e he_mem) fun heq ↦
      he_ne ((simplexOneEquivOfLePathComplex hL).injective (Subtype.ext heq))
    have he_eq : e.1 = {(idx e).castSucc, (idx e).succ} := (congrArg (fun x : L.Simplex 1 ↦ x.1)
      ((simplexOneEquivOfLePathComplex hL).symm_apply_apply e)).symm
    have hnot : ¬ τ.1 ⊆ e.1 := fun hsub ↦ by
      have hmem := hsub (Finset.mem_singleton_self _)
      rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hij_nat : (idx e).1 < j₀.1 := hij
      rcases hmem with hmem | hmem <;> have hm := congrArg Fin.val hmem <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at hm <;> omega
    rw [zmodTwoBoundaryCell_apply_of_not_subset hnot, mul_zero]
  · intro habs; exact (habs he₀_mem).elim

/-- Euler-type dimension formula for any subcomplex `L ≤ pathComplex n`:
`finrank H_0(L; ZMod 2) + |L_1| = |L_0|`. -/
theorem finrank_zmodTwoHomology_zero_add_natCard_of_le_pathComplex {n : ℕ}
    {L : PreAbstractSimplicialComplex (Fin (n + 1))} (hL : L ≤ pathComplex n) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor (Fin (n + 1)) 0).obj L) +
        Nat.card (L.Simplex 1) = Nat.card (L.Simplex 0) := by
  have hfinL : L.faces.Finite := (finite_faces_pathComplex n).subset hL
  have : Finite (L.Simplex 0) := finite_simplex_of_finite hfinL 0
  have : Finite (L.Simplex 1) := finite_simplex_of_finite hfinL 1
  let : Fintype (L.Simplex 0) := Fintype.ofFinite _
  let : Fintype (L.Simplex 1) := Fintype.ofFinite _
  let S := L.zmodTwoChainComplex.sc 0; have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  let isoS := L.zmodTwoChainComplex.isoSc' 1 0 ((ComplexShape.down ℕ).next 0) hprev rfl
  have hinj_d10 : Function.Injective (L.zmodTwoChainComplex.d 1 0).hom := by
    have hcomp := congrArg (fun f ↦ f.hom) (L.zmodTwoChainComplex_d 0)
    have h1 : Function.Injective (eqToHom (zmodTwoChainComplex_X L 0).symm).hom :=
      ((ModuleCat.mono_iff_injective (eqToHom _)).mp inferInstance)
    have h2 : Function.Injective (eqToHom (zmodTwoChainComplex_X L (0 + 1))).hom :=
      ((ModuleCat.mono_iff_injective (eqToHom _)).mp inferInstance)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom] at hcomp
    rw [hcomp]
    exact h1.comp ((injective_zmodTwoBoundary_zero_of_le_pathComplex hL).comp h2)
  have hinj_f : Function.Injective S.f.hom := by
    have hcomm := congrArg (fun f ↦ f.hom) isoS.hom.comm₁₂
    simp only [ModuleCat.hom_comp] at hcomm
    have hτ₁ : Function.Injective isoS.hom.τ₁.hom :=
      ((ModuleCat.mono_iff_injective isoS.hom.τ₁).mp inferInstance)
    have hinj_rhs : Function.Injective ((L.zmodTwoChainComplex.d 1 0).hom.comp isoS.hom.τ₁.hom) :=
      hinj_d10.comp hτ₁
    change Function.Injective
        ((L.zmodTwoChainComplex.sc' 1 0 _).f.hom.comp isoS.hom.τ₁.hom) at hinj_rhs
    rw [hcomm] at hinj_rhs
    exact Function.Injective.of_comp (f := isoS.hom.τ₂.hom) hinj_rhs
  have hker : LinearMap.ker S.g.hom = ⊤ := by
    have hg0 : S.g = 0 := L.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
    ext x; simp [hg0]
  let eH := S.moduleCatHomologyIso.toLinearEquiv
  let eK : LinearMap.ker S.g.hom ≃ₗ[ZMod 2] S.X₂ := LinearEquiv.ofTop _ hker
  let eX2 : S.X₂ ≃ₗ[ZMod 2] (L.Simplex 0 → ZMod 2) :=
    Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (L.Simplex 0)
  let eX1 : S.X₁ ≃ₗ[ZMod 2] (L.Simplex 1 → ZMod 2) :=
    (L.zmodTwoChainComplex.XIsoOfEq hprev).toLinearEquiv.trans
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (L.Simplex 1))
  let eR := LinearEquiv.ofInjective S.moduleCatToCycles
    (fun _ _ hxy ↦ hinj_f (congrArg Subtype.val hxy))
  have hfdK : FiniteDimensional (ZMod 2) (LinearMap.ker S.g.hom) :=
    (eK.trans eX2).symm.finiteDimensional
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  change Module.finrank (ZMod 2) S.moduleCatLeftHomologyData.H +
      Module.finrank (ZMod 2) (LinearMap.range S.moduleCatToCycles) =
    Module.finrank (ZMod 2) (LinearMap.ker S.g.hom) at hadd
  rw [← eH.finrank_eq, ← eR.finrank_eq, eX1.finrank_eq, eK.finrank_eq, eX2.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hadd
  rw [zmodTwoHomologyFunctor_obj]
  change Module.finrank (ZMod 2) S.homology + Nat.card (L.Simplex 1) = Nat.card (L.Simplex 0)
  simpa [Nat.card_eq_fintype_card] using hadd

/-- Active vertices `V_c = {j : Fin (n + 1) | q j ≤ c}` at sublevel `c`. -/
noncomputable def pathSublevelVertices {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    Finset (Fin (n + 1)) := by classical exact Finset.univ.filter fun j ↦ q j ≤ c

/-- Definitional unfolding of `PreAbstractSimplicialComplex.pathSublevelVertices`. -/
lemma pathSublevelVertices_def {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    pathSublevelVertices q c = (by classical exact Finset.univ.filter fun j ↦ q j ≤ c) := rfl

/-- Membership in `PreAbstractSimplicialComplex.pathSublevelVertices`. -/
@[simp, grind =]
lemma mem_pathSublevelVertices {n : ℕ} {q : Fin (n + 1) → ℝ} {c : ℝ} {j : Fin (n + 1)} :
    j ∈ pathSublevelVertices q c ↔ q j ≤ c := by classical simp [pathSublevelVertices]

/-- Indicator sum formula for `|(pathSublevelVertices q c)|` in `ℝ`. -/
lemma card_pathSublevelVertices_eq_sum {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    ((pathSublevelVertices q c).card : ℝ) = ∑ j : Fin (n + 1), if q j ≤ c then 1 else 0 := by
  classical rw [pathSublevelVertices, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- Active edges `E_c = {j : Fin n | max (q j.castSucc) (q j.succ) ≤ c}` at sublevel `c`. -/
noncomputable def pathSublevelEdges {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ max (q j.castSucc) (q j.succ) ≤ c

/-- Definitional unfolding of `PreAbstractSimplicialComplex.pathSublevelEdges`. -/
lemma pathSublevelEdges_def {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    pathSublevelEdges q c =
      (by classical exact Finset.univ.filter fun j ↦ max (q j.castSucc) (q j.succ) ≤ c) := rfl

/-- Membership in `PreAbstractSimplicialComplex.pathSublevelEdges`. -/
@[simp, grind =]
lemma mem_pathSublevelEdges {n : ℕ} {q : Fin (n + 1) → ℝ} {c : ℝ} {j : Fin n} :
    j ∈ pathSublevelEdges q c ↔ max (q j.castSucc) (q j.succ) ≤ c := by
  classical simp [pathSublevelEdges]

/-- Indicator sum formula for `|(pathSublevelEdges q c)|` in `ℝ`. -/
lemma card_pathSublevelEdges_eq_sum {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    ((pathSublevelEdges q c).card : ℝ) =
      ∑ e : Fin n, if max (q e.castSucc) (q e.succ) ≤ c then 1 else 0 := by
  classical rw [pathSublevelEdges, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- Component left-endpoint roots `R_c = {j ∈ V_c | j = 0 ∨ q (j - 1) > c}` at sublevel `c`. -/
noncomputable def pathSublevelRoots {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun j ↦ q j ≤ c ∧ ∀ h : 0 < j.1, c < q ⟨j.1 - 1, by omega⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.pathSublevelRoots`. -/
lemma pathSublevelRoots_def {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    pathSublevelRoots q c = by
      classical
      exact Finset.univ.filter fun j ↦ q j ≤ c ∧ ∀ h : 0 < j.1, c < q ⟨j.1 - 1, by omega⟩ := rfl

/-- Membership in `PreAbstractSimplicialComplex.pathSublevelRoots`. -/
@[simp, grind =]
lemma mem_pathSublevelRoots {n : ℕ} {q : Fin (n + 1) → ℝ} {c : ℝ} {j : Fin (n + 1)} :
    j ∈ pathSublevelRoots q c ↔ q j ≤ c ∧ ∀ h : 0 < j.1, c < q ⟨j.1 - 1, by omega⟩ := by
  classical simp [pathSublevelRoots]

/-- Zeroth Betti number plus active edges equals active vertices for
`(pathComplex n)_{≤ c}(w_q)`. -/
theorem finrank_pathSublevelHomologyDiagram_add_edges {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    Module.finrank (ZMod 2) ((pathSublevelHomologyDiagram q).obj c) +
        (pathSublevelEdges q c).card = (pathSublevelVertices q c).card := by
  classical
  let hw := isFaceMonotone_maxExtensionWeight (pathComplex n) q
  let L := (pathComplex n).weightSublevel hw c
  have hmain := finrank_zmodTwoHomology_zero_add_natCard_of_le_pathComplex
    ((pathComplex n).weightSublevel_le_self hw c)
  rw [natCard_simplex_zero L,
    natCard_simplex_one_of_le_pathComplex ((pathComplex n).weightSublevel_le_self hw c)] at hmain
  have hV : (Finset.univ.filter fun j : Fin (n + 1) ↦ ({j} : Finset (Fin (n + 1))) ∈ L) =
      pathSublevelVertices q c := by ext j; simp [L, mem_weightSublevel_iff, mem_pathComplex_iff]
  have hE : (Finset.univ.filter fun j : Fin n ↦
        ({j.castSucc, j.succ} : Finset (Fin (n + 1))) ∈ L) = pathSublevelEdges q c := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pathSublevelEdges, L,
      mem_weightSublevel_iff, mem_pathComplex_iff, maxExtensionWeight_pair]
    exact and_iff_right (Or.inr ⟨j, rfl⟩)
  rw [hV, hE] at hmain; exact hmain

/-- Number of active edges never exceeds the number of active vertices. -/
theorem pathSublevelEdges_card_le_pathSublevelVertices_card {n : ℕ} (q : Fin (n + 1) → ℝ)
    (c : ℝ) : (pathSublevelEdges q c).card ≤ (pathSublevelVertices q c).card := by
  have := finrank_pathSublevelHomologyDiagram_add_edges q c; omega

/-- Zeroth Betti number of `(pathComplex n)_{≤ c}(w_q)` equals `|V_c| - |E_c|`. -/
theorem finrank_pathSublevelHomologyDiagram_eq_sub {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    Module.finrank (ZMod 2) ((pathSublevelHomologyDiagram q).obj c) =
      (pathSublevelVertices q c).card - (pathSublevelEdges q c).card := by
  have := finrank_pathSublevelHomologyDiagram_add_edges q c; omega

/-- Zeroth Betti number of `(pathComplex n)_{≤ c}(w_q)` equals the left-endpoint root count. -/
theorem finrank_pathSublevelHomologyDiagram_eq_rootCard {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ) :
    Module.finrank (ZMod 2) ((pathSublevelHomologyDiagram q).obj c) =
      (pathSublevelRoots q c).card := by
  classical
  let nonRoots := Finset.univ.filter fun j : Fin (n + 1) ↦
    q j ≤ c ∧ ∃ h : 0 < j.1, q ⟨j.1 - 1, by omega⟩ ≤ c
  have hdisj : Disjoint (pathSublevelRoots q c) nonRoots :=
    Finset.disjoint_left.mpr fun j hR hN ↦ by
      simp only [mem_pathSublevelRoots] at hR; simp only [nonRoots, Finset.mem_filter] at hN
      exact absurd hN.2.2.choose_spec (not_le_of_gt (hR.2 hN.2.2.choose))
  have hunion : pathSublevelRoots q c ∪ nonRoots = pathSublevelVertices q c := by
    ext j; simp only [Finset.mem_union, mem_pathSublevelRoots, nonRoots, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_pathSublevelVertices]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hq ↦ ?_⟩
    by_cases hpos : 0 < j.1
    · rcases lt_or_ge c (q ⟨j.1 - 1, by omega⟩) with hlt | hle <;>
        [exact Or.inl ⟨hq, fun _ ↦ hlt⟩; exact Or.inr ⟨hq, hpos, hle⟩]
    · exact Or.inl ⟨hq, fun h ↦ absurd h hpos⟩
  have hcard_bij : nonRoots.card = (pathSublevelEdges q c).card := by
    refine Finset.card_bij (fun j hj ↦ ⟨j.1 - 1, by
        simp only [nonRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with ⟨_, hpos, _⟩; have := j.isLt; omega⟩)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun e he ↦ ?_)
    · simp only [nonRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨hq, _, hprev⟩; rw [mem_pathSublevelEdges, max_le_iff]
      refine ⟨hprev, ?_⟩; convert hq using 2; ext; simp; omega
    · simp only [nonRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      rcases hj₁ with ⟨_, _, _⟩; rcases hj₂ with ⟨_, _, _⟩
      have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val h; ext; omega
    · rw [mem_pathSublevelEdges, max_le_iff] at he; refine ⟨e.succ, ?_, by ext; simp⟩
      simp only [nonRoots, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨he.2, e.succ_pos, ?_⟩; convert he.1 using 2; ext; simp
  have hcard_part : (pathSublevelRoots q c).card + nonRoots.card =
      (pathSublevelVertices q c).card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have := finrank_pathSublevelHomologyDiagram_add_edges q c; omega

end BettiZero

end PreAbstractSimplicialComplex
