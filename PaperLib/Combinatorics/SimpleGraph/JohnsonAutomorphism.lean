module

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric

import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Automorphism Group of Johnson Graphs

This module proves the Ramras--Donovan (2011) / Ganesan (2018) classification of graph
automorphisms of finite Johnson graphs `SimpleGraph.johnsonGraph V k`:

1. **Self-complementation for `|V| = 2k`**: `SimpleGraph.johnsonGraphComplIsoSelf` packages set
   complementation `s ↦ sᶜ` as an automorphism of `johnsonGraph V k` whenever
   `Fintype.card V = 2 * k`.
2. **Star and co-star cliques**: `SimpleGraph.johnsonStarClique` (sets containing a fixed
   `(k - 1)`-subset) and `SimpleGraph.johnsonCoStarClique` (sets contained in a fixed
   `(k + 1)`-subset), their clique proofs and exact cardinalities, intersection laws, and
   `SimpleGraph.johnsonGraph_clique_subset_star_or_coStar` showing every clique of size at least
   `3` in `johnsonGraph V k` lies in a star or co-star clique.
3. **Ramras--Donovan classification and injectivity**:
   `SimpleGraph.johnsonGraph_aut_eq_iso_of_two_mul_ne` proves that for `1 ≤ k < Fintype.card V`
   with `Fintype.card V ≠ 2 * k`, every automorphism of `johnsonGraph V k` equals
   `johnsonGraphIso π k` for some permutation `π : Equiv.Perm V`;
   `SimpleGraph.johnsonGraph_aut_classification` includes the `Fintype.card V = 2 * k`
   complementation coset; and `SimpleGraph.johnsonGraphIso_injective` proves uniqueness of `π`.
4. **Concrete `[Nontrivial]` witnesses**: `johnsonGraphComplIsoSelf` on `Fin 4` (`k = 2`) is
   not induced by any vertex permutation, whereas every automorphism of `johnsonGraph (Fin 5) 2`
   is induced by a permutation of `Fin 5`.

## Main declarations

- `SimpleGraph.johnsonGraphComplIsoSelf`, `SimpleGraph.johnsonGraphComplIsoSelf_apply_val`,
  `SimpleGraph.johnsonGraphComplIsoSelf_symm_eq`
- `SimpleGraph.johnsonStarClique`, `SimpleGraph.johnsonStarClique_def`,
  `SimpleGraph.mem_johnsonStarClique`, `SimpleGraph.johnsonCoStarClique`,
  `SimpleGraph.johnsonCoStarClique_def`, `SimpleGraph.mem_johnsonCoStarClique`,
  `SimpleGraph.isClique_johnsonStarClique`, `SimpleGraph.isClique_johnsonCoStarClique`,
  `SimpleGraph.ncard_johnsonStarClique`, `SimpleGraph.ncard_johnsonCoStarClique`,
  `SimpleGraph.johnsonGraph_clique_subset_star_or_coStar`
- `SimpleGraph.johnsonGraphIso_injective`, `SimpleGraph.johnsonGraph_aut_eq_iso_of_two_mul_ne`,
  `SimpleGraph.johnsonGraph_aut_classification`
- `SimpleGraph.exists_johnsonGraph_aut_fin_four_two_not_induced`,
  `SimpleGraph.johnsonGraph_aut_fin_five_two`
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Self-Complementation Automorphism for `|V| = 2k` -/

section SelfCompl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `Fintype.card V = 2 * k`, set complementation `s ↦ sᶜ` defines a graph automorphism of
`johnsonGraph V k`. -/
def johnsonGraphComplIsoSelf {k : ℕ} (hcard : Fintype.card V = 2 * k) :
    johnsonGraph V k ≃g johnsonGraph V k where
  toFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]; omega⟩
  invFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv s := Subtype.ext (compl_compl s.1)
  map_rel_iff' {s t} := by
    change (s.1ᶜ ∩ t.1ᶜ).card + 1 = k ↔ (s.1 ∩ t.1).card + 1 = k
    have hcomp : s.1ᶜ ∩ t.1ᶜ = (s.1 ∪ t.1)ᶜ := (Finset.compl_union s.1 t.1).symm
    have hcard_c : (s.1ᶜ ∩ t.1ᶜ).card = Fintype.card V - (s.1 ∪ t.1).card := by
      rw [hcomp, Finset.card_compl]
    have hcard_ui := Finset.card_union_add_card_inter s.1 t.1
    rw [s.2, t.2] at hcard_ui
    have huniv : (s.1 ∪ t.1).card ≤ Fintype.card V := Finset.card_le_univ _
    omega

/-- Value characterization of `SimpleGraph.johnsonGraphComplIsoSelf`. -/
@[simp, grind =]
theorem johnsonGraphComplIsoSelf_apply_val {k : ℕ} (hcard : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) :
    (johnsonGraphComplIsoSelf hcard s).1 = s.1ᶜ := rfl

/-- `SimpleGraph.johnsonGraphComplIsoSelf` is an involution. -/
@[simp]
theorem johnsonGraphComplIsoSelf_symm_eq {k : ℕ} (hcard : Fintype.card V = 2 * k) :
    (johnsonGraphComplIsoSelf hcard).symm = johnsonGraphComplIsoSelf hcard := rfl

end SelfCompl

/-! ### 2. Star and Co-Star Cliques in Johnson Graphs -/

section Cliques

variable {V : Type*}

/-- The star clique in `johnsonGraph V k` centered at a `(k - 1)`-subset `I`: all `k`-subsets of
`V` containing `I.1`. -/
def johnsonStarClique (V : Type*) (k : ℕ)
    (I : {I : Finset V // I.card = k - 1}) : Set {s : Finset V // s.card = k} :=
  {s | I.1 ⊆ s.1}

/-- Definitional unfolding of `SimpleGraph.johnsonStarClique`. -/
theorem johnsonStarClique_def (V : Type*) (k : ℕ)
    (I : {I : Finset V // I.card = k - 1}) :
    johnsonStarClique V k I = {s | I.1 ⊆ s.1} := rfl

/-- Membership characterization for `SimpleGraph.johnsonStarClique`. -/
@[simp, grind =]
theorem mem_johnsonStarClique {k : ℕ}
    {I : {I : Finset V // I.card = k - 1}} {s : {s : Finset V // s.card = k}} :
    s ∈ johnsonStarClique V k I ↔ I.1 ⊆ s.1 := Iff.rfl

/-- The co-star clique in `johnsonGraph V k` inside a `(k + 1)`-subset `U`: all `k`-subsets of
`U.1`. -/
def johnsonCoStarClique (V : Type*) (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) : Set {s : Finset V // s.card = k} :=
  {s | s.1 ⊆ U.1}

/-- Definitional unfolding of `SimpleGraph.johnsonCoStarClique`. -/
theorem johnsonCoStarClique_def (V : Type*) (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) :
    johnsonCoStarClique V k U = {s | s.1 ⊆ U.1} := rfl

/-- Membership characterization for `SimpleGraph.johnsonCoStarClique`. -/
@[simp, grind =]
theorem mem_johnsonCoStarClique {k : ℕ}
    {U : {U : Finset V // U.card = k + 1}} {s : {s : Finset V // s.card = k}} :
    s ∈ johnsonCoStarClique V k U ↔ s.1 ⊆ U.1 := Iff.rfl

/-- Every `johnsonStarClique V k I` is a clique in `johnsonGraph V k`. -/
theorem isClique_johnsonStarClique [DecidableEq V] {k : ℕ}
    (I : {I : Finset V // I.card = k - 1}) :
    (johnsonGraph V k).IsClique (johnsonStarClique V k I) := by
  intro s hs t ht hne
  rw [johnsonGraph_adj]
  have hsub : I.1 ⊆ s.1 ∩ t.1 := Finset.subset_inter hs ht
  have hge : k - 1 ≤ (s.1 ∩ t.1).card := I.2 ▸ Finset.card_le_card hsub
  have hss : s.1 ∩ t.1 ⊂ s.1 := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq ↦ hne <| Subtype.ext <|
      Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by rw [s.2, t.2])⟩
  have hlt : (s.1 ∩ t.1).card < k := (Finset.card_lt_card hss).trans_eq s.2
  omega

/-- Every `johnsonCoStarClique V k U` is a clique in `johnsonGraph V k`. -/
theorem isClique_johnsonCoStarClique [DecidableEq V] {k : ℕ}
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonGraph V k).IsClique (johnsonCoStarClique V k U) := by
  intro s hs t ht hne
  rw [johnsonGraph_adj_iff_card_union]
  have hsub : s.1 ∪ t.1 ⊆ U.1 := Finset.union_subset hs ht
  have hle : (s.1 ∪ t.1).card ≤ k + 1 := U.2 ▸ Finset.card_le_card hsub
  have hss : s.1 ⊂ s.1 ∪ t.1 := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun heq ↦ hne <| Subtype.ext <|
      (Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans heq.symm.subset) (by rw [s.2, t.2])).symm⟩
  have hlt : k < (s.1 ∪ t.1).card := s.2.symm.trans_lt (Finset.card_lt_card hss)
  omega

/-- When `V` is finite and `1 ≤ k`, the star clique `johnsonStarClique V k I` has cardinality
`Fintype.card V - (k - 1)`. -/
theorem ncard_johnsonStarClique [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (I : {I : Finset V // I.card = k - 1}) :
    (johnsonStarClique V k I).ncard = Fintype.card V - (k - 1) := by
  classical
  let e : {s : {s : Finset V // s.card = k} // s ∈ johnsonStarClique V k I} ≃
      {x : V // x ∉ I.1} :=
    { toFun := fun ⟨s, hs⟩ ↦ by
        have hsdiff : (s.1 \ I.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, s.2, I.2]; omega
        let h1 := Finset.card_eq_one.mp hsdiff
        exact ⟨h1.choose, by
          have hx : h1.choose ∈ ({h1.choose} : Finset V) := Finset.mem_singleton_self _
          rw [← h1.choose_spec] at hx
          exact (Finset.mem_sdiff.mp hx).2⟩
      invFun := fun x ↦ ⟨⟨insert x.1 I.1, by
        rw [Finset.card_insert_of_notMem x.2, I.2]; omega⟩, Finset.subset_insert x.1 I.1⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hsdiff : (s.1 \ I.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, s.2, I.2]; omega
        have hx := (Finset.card_eq_one.mp hsdiff).choose_spec
        calc insert (Finset.card_eq_one.mp hsdiff).choose I.1
            = ({(Finset.card_eq_one.mp hsdiff).choose} : Finset V) ∪ I.1 :=
              (Finset.singleton_union _ _).symm
          _ = s.1 \ I.1 ∪ I.1 := by rw [← hx]
          _ = s.1 := Finset.sdiff_union_of_subset hs
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have heq : insert x I.1 \ I.1 = {x} := by ext z; simp [hx]
        have hsdiff : (insert x I.1 \ I.1).card = 1 := by rw [heq, Finset.card_singleton]
        have h1 := (Finset.card_eq_one.mp hsdiff).choose_spec
        exact Finset.singleton_injective (h1.symm.trans heq) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card]
  have hc : Fintype.card {x : V // x ∉ I.1} = #(I.1ᶜ) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hc, Finset.card_compl, I.2]

private lemma finite_johnsonCoStarClique (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonCoStarClique V k U).Finite := by
  classical
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.coe_injective.injOn
  refine (U.1.powersetCard k).finite_toSet.subset ?_
  rintro _ ⟨s, hs, rfl⟩
  exact Finset.mem_powersetCard.mpr ⟨hs, s.2⟩

/-- The co-star clique `johnsonCoStarClique V k U` has cardinality `k + 1`. -/
theorem ncard_johnsonCoStarClique (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonCoStarClique V k U).ncard = k + 1 := by
  classical
  let e : {s : {s : Finset V // s.card = k} // s ∈ johnsonCoStarClique V k U} ≃
      {x : V // x ∈ U.1} :=
    { toFun := fun ⟨s, hs⟩ ↦ by
        have hsdiff : (U.1 \ s.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, U.2, s.2]; omega
        let h1 := Finset.card_eq_one.mp hsdiff
        exact ⟨h1.choose, by
          have hx : h1.choose ∈ ({h1.choose} : Finset V) := Finset.mem_singleton_self _
          rw [← h1.choose_spec] at hx
          exact (Finset.mem_sdiff.mp hx).1⟩
      invFun := fun x ↦ ⟨⟨U.1.erase x.1, by
        rw [Finset.card_erase_of_mem x.2, U.2]; omega⟩, Finset.erase_subset x.1 U.1⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hsdiff : (U.1 \ s.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, U.2, s.2]; omega
        have hx := (Finset.card_eq_one.mp hsdiff).choose_spec
        ext z
        simp only [Finset.mem_erase]
        constructor
        · intro ⟨hzne, hzU⟩
          by_contra hzs
          have hz_sdiff : z ∈ U.1 \ s.1 := Finset.mem_sdiff.mpr ⟨hzU, hzs⟩
          rw [hx, Finset.mem_singleton] at hz_sdiff
          exact hzne hz_sdiff
        · intro hzs
          refine ⟨fun hzeq ↦ ?_, hs hzs⟩
          have hmem : (Finset.card_eq_one.mp hsdiff).choose ∈
              ({(Finset.card_eq_one.mp hsdiff).choose} : Finset V) := Finset.mem_singleton_self _
          rw [← hx] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 (hzeq ▸ hzs)
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have heq : U.1 \ U.1.erase x = {x} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hzU, hz⟩; by_contra hne; exact hz ⟨hne, hzU⟩
          · rintro rfl; exact ⟨hx, fun h ↦ h.1 rfl⟩
        have hsdiff : (U.1 \ U.1.erase x).card = 1 := by rw [heq, Finset.card_singleton]
        exact Finset.singleton_injective
          ((Finset.card_eq_one.mp hsdiff).choose_spec.symm.trans heq) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, U.2]

private lemma star_or_coStar_of_adj_pair [DecidableEq V] {k : ℕ}
    {A B X : {s : Finset V // s.card = k}} (hab : (johnsonGraph V k).Adj A B)
    (hxa : X = A ∨ (johnsonGraph V k).Adj A X) (hxb : X = B ∨ (johnsonGraph V k).Adj B X) :
    (A.1 ∩ B.1 ⊆ X.1) ∨ (X.1 ⊆ A.1 ∪ B.1) := by
  by_cases hI : A.1 ∩ B.1 ⊆ X.1
  · exact Or.inl hI
  · refine Or.inr ?_
    obtain ⟨z, hzI, hzX⟩ := Finset.not_subset.mp hI
    have hzA : z ∈ A.1 := (Finset.mem_inter.mp hzI).1
    have hzB : z ∈ B.1 := (Finset.mem_inter.mp hzI).2
    have hneA : X ≠ A := fun h ↦ hzX (h ▸ hzA)
    have hneB : X ≠ B := fun h ↦ hzX (h ▸ hzB)
    have hadjA : (johnsonGraph V k).Adj A X := hxa.resolve_left hneA
    have hadjB : (johnsonGraph V k).Adj B X := hxb.resolve_left hneB
    have hAX : A.1 ∩ X.1 ⊆ A.1.erase z := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun hzw ↦ hzX (hzw ▸ (Finset.mem_inter.mp hw).2),
        (Finset.mem_inter.mp hw).1⟩
    have hBX : B.1 ∩ X.1 ⊆ B.1.erase z := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun hzw ↦ hzX (hzw ▸ (Finset.mem_inter.mp hw).2),
        (Finset.mem_inter.mp hw).1⟩
    have hcA : (A.1 ∩ X.1).card = (A.1.erase z).card := by
      rw [Finset.card_erase_of_mem hzA, A.2]
      have h1 := (johnsonGraph_adj k A X).mp hadjA
      omega
    have hcB : (B.1 ∩ X.1).card = (B.1.erase z).card := by
      rw [Finset.card_erase_of_mem hzB, B.2]
      have h1 := (johnsonGraph_adj k B X).mp hadjB
      omega
    have heqA : A.1 ∩ X.1 = A.1.erase z := Finset.eq_of_subset_of_card_le hAX hcA.ge
    have heqB : B.1 ∩ X.1 = B.1.erase z := Finset.eq_of_subset_of_card_le hBX hcB.ge
    have hsub : (A.1 ∪ B.1).erase z ⊆ X.1 := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_union] at hw
      rcases hw.2 with hwA | hwB
      · exact (Finset.mem_inter.mp (heqA ▸ Finset.mem_erase.mpr ⟨hw.1, hwA⟩)).2
      · exact (Finset.mem_inter.mp (heqB ▸ Finset.mem_erase.mpr ⟨hw.1, hwB⟩)).2
    have hUcard : (A.1 ∪ B.1).card = k + 1 :=
      (johnsonGraph_adj_iff_card_union k A B).mp hab
    have hzU : z ∈ A.1 ∪ B.1 := Finset.mem_union_left B.1 hzA
    have heqU : (A.1 ∪ B.1).erase z = X.1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hzU, hUcard, X.2]; omega)
    rw [← heqU]
    exact Finset.erase_subset z (A.1 ∪ B.1)

private lemma not_both_star_and_coStar_of_ne [DecidableEq V] {k : ℕ}
    {A B D : {s : Finset V // s.card = k}} (hab : (johnsonGraph V k).Adj A B)
    (hda : D ≠ A) (hdb : D ≠ B) :
    ¬ (A.1 ∩ B.1 ⊆ D.1 ∧ D.1 ⊆ A.1 ∪ B.1) := by
  rintro ⟨hI, hU⟩
  have hIU : A.1 ∩ B.1 ⊆ A.1 ∪ B.1 := Finset.inter_subset_left.trans Finset.subset_union_left
  have hUcard : (A.1 ∪ B.1).card = k + 1 := (johnsonGraph_adj_iff_card_union k A B).mp hab
  have hIcard : (A.1 ∩ B.1).card = k - 1 := by
    have := (johnsonGraph_adj k A B).mp hab; omega
  have hD_sdiff : (D.1 \ (A.1 ∩ B.1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hI, D.2, hIcard]
    have h1 := (johnsonGraph_adj k A B).mp hab
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hD_sdiff
  have hw_mem : w ∈ D.1 \ (A.1 ∩ B.1) := hw ▸ Finset.mem_singleton_self w
  have hwU : w ∈ A.1 ∪ B.1 := hU (Finset.mem_sdiff.mp hw_mem).1
  have hD_eq : D.1 = insert w (A.1 ∩ B.1) := by
    have : D.1 = D.1 \ (A.1 ∩ B.1) ∪ (A.1 ∩ B.1) := (Finset.sdiff_union_of_subset hI).symm
    rw [this, hw, Finset.singleton_union]
  have hA_sdiff : (A.1 \ (A.1 ∩ B.1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, A.2, hIcard]
    have h1 := (johnsonGraph_adj k A B).mp hab
    omega
  have hB_sdiff : (B.1 \ (A.1 ∩ B.1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, B.2, hIcard]
    have h1 := (johnsonGraph_adj k A B).mp hab
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA_sdiff
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB_sdiff
  have hA_eq : A.1 = insert a (A.1 ∩ B.1) := calc
    A.1 = A.1 \ (A.1 ∩ B.1) ∪ (A.1 ∩ B.1) :=
      (Finset.sdiff_union_of_subset Finset.inter_subset_left).symm
    _ = {a} ∪ (A.1 ∩ B.1) := by rw [ha]
    _ = insert a (A.1 ∩ B.1) := Finset.singleton_union a _
  have hB_eq : B.1 = insert b (A.1 ∩ B.1) := calc
    B.1 = B.1 \ (A.1 ∩ B.1) ∪ (A.1 ∩ B.1) :=
      (Finset.sdiff_union_of_subset Finset.inter_subset_right).symm
    _ = {b} ∪ (A.1 ∩ B.1) := by rw [hb]
    _ = insert b (A.1 ∩ B.1) := Finset.singleton_union b _
  rcases Finset.mem_union.mp hwU with hwA | hwB
  · have hwa : w ∈ A.1 \ (A.1 ∩ B.1) := Finset.mem_sdiff.mpr ⟨hwA, (Finset.mem_sdiff.mp hw_mem).2⟩
    rw [ha, Finset.mem_singleton] at hwa
    exact hda (Subtype.ext (by rw [hD_eq, hwa]; exact hA_eq.symm))
  · have hwb : w ∈ B.1 \ (A.1 ∩ B.1) := Finset.mem_sdiff.mpr ⟨hwB, (Finset.mem_sdiff.mp hw_mem).2⟩
    rw [hb, Finset.mem_singleton] at hwb
    exact hdb (Subtype.ext (by rw [hD_eq, hwb]; exact hB_eq.symm))

private lemma card_inter_lt_of_star_and_coStar_witness [DecidableEq V] {k : ℕ}
    {A B D X : {s : Finset V // s.card = k}} (hab : (johnsonGraph V k).Adj A B)
    (hID : A.1 ∩ B.1 ⊆ D.1) (hnUD : ¬ D.1 ⊆ A.1 ∪ B.1)
    (hUX : X.1 ⊆ A.1 ∪ B.1) (hnIX : ¬ A.1 ∩ B.1 ⊆ X.1) :
    ¬ (johnsonGraph V k).Adj D X := by
  obtain ⟨d, hdD, hdU⟩ := Finset.not_subset.mp hnUD
  obtain ⟨z, hzI, hzX⟩ := Finset.not_subset.mp hnIX
  have hk2 : 2 ≤ k := by
    have hpos : 0 < (A.1 ∩ B.1).card := Finset.card_pos.mpr ⟨z, hzI⟩
    have := (johnsonGraph_adj k A B).mp hab
    omega
  have hDI_card : (D.1 \ (A.1 ∩ B.1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hID, D.2,
      show (A.1 ∩ B.1).card = k - 1 by have := (johnsonGraph_adj k A B).mp hab; omega]
    omega
  have hd_mem : d ∈ D.1 \ (A.1 ∩ B.1) :=
    Finset.mem_sdiff.mpr ⟨hdD, fun h ↦ hdU (Finset.inter_subset_left.trans
      Finset.subset_union_left h)⟩
  have hD_sdiff_eq : D.1 \ (A.1 ∩ B.1) = {d} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hDI_card
    have hwd : d = w := Finset.mem_singleton.mp (hw ▸ hd_mem)
    exact hwd ▸ hw
  have hD_eq : D.1 = insert d (A.1 ∩ B.1) := by
    have : D.1 = D.1 \ (A.1 ∩ B.1) ∪ (A.1 ∩ B.1) := (Finset.sdiff_union_of_subset hID).symm
    rw [this, hD_sdiff_eq, Finset.singleton_union]
  have hsub : D.1 ∩ X.1 ⊆ (A.1 ∩ B.1).erase z := by
    intro w hw
    rw [Finset.mem_inter, hD_eq, Finset.mem_insert] at hw
    rw [Finset.mem_erase]
    refine ⟨fun hzw ↦ hzX (hzw ▸ hw.2), ?_⟩
    rcases hw.1 with rfl | hwI
    · exact (hdU (hUX hw.2)).elim
    · exact hwI
  have hle : (D.1 ∩ X.1).card ≤ k - 2 := by
    calc (D.1 ∩ X.1).card ≤ ((A.1 ∩ B.1).erase z).card := Finset.card_le_card hsub
      _ = (A.1 ∩ B.1).card - 1 := Finset.card_erase_of_mem hzI
      _ = k - 2 := by have := (johnsonGraph_adj k A B).mp hab; omega
  intro h
  rw [johnsonGraph_adj] at h
  omega

/-- **Johnson clique classification**: any clique of cardinality at least `3` in `johnsonGraph V k`
is contained either in a star clique `johnsonStarClique V k I` or in a co-star clique
`johnsonCoStarClique V k U`. -/
theorem johnsonGraph_clique_subset_star_or_coStar [DecidableEq V] {k : ℕ}
    {C : Set {s : Finset V // s.card = k}} (hC : (johnsonGraph V k).IsClique C)
    (h3 : ∃ A ∈ C, ∃ B ∈ C, ∃ D ∈ C, A ≠ B ∧ A ≠ D ∧ B ≠ D) :
    (∃ I : {I : Finset V // I.card = k - 1}, C ⊆ johnsonStarClique V k I) ∨
      (∃ U : {U : Finset V // U.card = k + 1}, C ⊆ johnsonCoStarClique V k U) := by
  obtain ⟨A, hA, B, hB, D, hD, hab_ne, had_ne, hbd_ne⟩ := h3
  have hab : (johnsonGraph V k).Adj A B := hC hA hB hab_ne
  have hI_card : (A.1 ∩ B.1).card = k - 1 := by
    have := (johnsonGraph_adj k A B).mp hab; omega
  have hU_card : (A.1 ∪ B.1).card = k + 1 := (johnsonGraph_adj_iff_card_union k A B).mp hab
  have hD_cases := star_or_coStar_of_adj_pair hab
    (if h : D = A then Or.inl h else Or.inr (hC hA hD (Ne.symm h)))
    (if h : D = B then Or.inl h else Or.inr (hC hB hD (Ne.symm h)))
  have hnb := not_both_star_and_coStar_of_ne hab had_ne.symm hbd_ne.symm
  rcases hD_cases with hID | hUD
  · refine Or.inl ⟨⟨A.1 ∩ B.1, hI_card⟩, fun X hX ↦ ?_⟩
    rw [mem_johnsonStarClique]
    rcases star_or_coStar_of_adj_pair hab
        (if h : X = A then Or.inl h else Or.inr (hC hA hX (Ne.symm h)))
        (if h : X = B then Or.inl h else Or.inr (hC hB hX (Ne.symm h))) with hIX | hUX
    · exact hIX
    · by_contra hnIX
      have hneXD : D ≠ X := fun heq ↦ hnIX (heq ▸ hID)
      exact card_inter_lt_of_star_and_coStar_witness hab hID (fun h ↦ hnb ⟨hID, h⟩) hUX hnIX
        (hC hD hX hneXD)
  · refine Or.inr ⟨⟨A.1 ∪ B.1, hU_card⟩, fun X hX ↦ ?_⟩
    rw [mem_johnsonCoStarClique]
    rcases star_or_coStar_of_adj_pair hab
        (if h : X = A then Or.inl h else Or.inr (hC hA hX (Ne.symm h)))
        (if h : X = B then Or.inl h else Or.inr (hC hB hX (Ne.symm h))) with hIX | hUX
    · by_contra hnUX
      have hnID : ¬ A.1 ∩ B.1 ⊆ D.1 := fun h ↦ hnb ⟨h, hUD⟩
      have hneXD : X ≠ D := fun heq ↦ hnUX (heq ▸ hUD)
      exact card_inter_lt_of_star_and_coStar_witness hab hIX hnUX hUD hnID (hC hX hD hneXD)
    · exact hUX

private lemma starClique_inter_ncard_eq_one_iff [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card V) (I₁ I₂ : {I : Finset V // I.card = k - 1}) :
    (johnsonStarClique V k I₁ ∩ johnsonStarClique V k I₂).ncard = 1 ↔
      (johnsonGraph V (k - 1)).Adj I₁ I₂ := by
  constructor
  · intro hcard
    obtain ⟨s, hs⟩ :=
      (Set.ncard_pos (Set.toFinite (johnsonStarClique V k I₁ ∩ johnsonStarClique V k I₂))).mp
        (hcard ▸ Nat.zero_lt_one)
    have hs1 : I₁.1 ⊆ s.1 := hs.1
    have hs2 : I₂.1 ⊆ s.1 := hs.2
    have hsub : I₁.1 ∪ I₂.1 ⊆ s.1 := Finset.union_subset hs1 hs2
    have hle : (I₁.1 ∪ I₂.1).card ≤ k := (Finset.card_le_card hsub).trans_eq s.2
    have hne : I₁ ≠ I₂ := by
      rintro rfl
      rw [Set.inter_self, ncard_johnsonStarClique (by omega) I₁] at hcard
      omega
    have hlt : k - 1 < (I₁.1 ∪ I₂.1).card := by
      have hss : I₁.1 ⊂ I₁.1 ∪ I₂.1 := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun heq ↦ hne <| Subtype.ext <|
          (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans heq.symm.subset)
            (by rw [I₁.2, I₂.2])).symm⟩
      simpa [I₁.2] using Finset.card_lt_card hss
    have heq : (I₁.1 ∪ I₂.1).card = k := by omega
    rw [johnsonGraph_adj_iff_card_union]
    omega
  · intro hadj
    have hU : (I₁.1 ∪ I₂.1).card = k := by
      have := (johnsonGraph_adj_iff_card_union (k - 1) I₁ I₂).mp hadj
      omega
    let s₀ : {s : Finset V // s.card = k} := ⟨I₁.1 ∪ I₂.1, hU⟩
    have hinter : johnsonStarClique V k I₁ ∩ johnsonStarClique V k I₂ = {s₀} := by
      ext s
      simp only [Set.mem_inter_iff, mem_johnsonStarClique, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2)
          (by rw [hU, s.2])).symm
      · rintro rfl
        exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    rw [hinter, Set.ncard_singleton]

private lemma starClique_inter_coStarClique_ncard_ne_one {k : ℕ}
    (hk : 1 ≤ k) (I : {I : Finset V // I.card = k - 1})
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonStarClique V k I ∩ johnsonCoStarClique V k U).ncard ≠ 1 := by
  classical
  by_cases hsub : I.1 ⊆ U.1
  · have hdiff : (U.1 \ I.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, U.2, I.2]; omega
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hdiff
    have haU : a ∈ U.1 := (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self a {b})).1
    have haI : a ∉ I.1 := (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self a {b})).2
    have hbU : b ∈ U.1 :=
      (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hbI : b ∉ I.1 :=
      (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    let s₁ : {s : Finset V // s.card = k} :=
      ⟨insert a I.1, by rw [Finset.card_insert_of_notMem haI, I.2]; omega⟩
    let s₂ : {s : Finset V // s.card = k} :=
      ⟨insert b I.1, by rw [Finset.card_insert_of_notMem hbI, I.2]; omega⟩
    have hne : s₁ ≠ s₂ := fun h ↦ by
      have ha1 : a ∈ s₁.1 := Finset.mem_insert_self a I.1
      rw [h] at ha1
      rcases Finset.mem_insert.mp ha1 with rfl | haI'
      · exact hab rfl
      · exact haI haI'
    have hs1 : s₁ ∈ johnsonStarClique V k I ∩ johnsonCoStarClique V k U :=
      ⟨Finset.subset_insert a I.1, Finset.insert_subset haU hsub⟩
    have hs2 : s₂ ∈ johnsonStarClique V k I ∩ johnsonCoStarClique V k U :=
      ⟨Finset.subset_insert b I.1, Finset.insert_subset hbU hsub⟩
    have hsub2 : ({s₁, s₂} : Set {s : Finset V // s.card = k}) ⊆
        johnsonStarClique V k I ∩ johnsonCoStarClique V k U := by
      rintro x (rfl | rfl) <;> assumption
    have hge2 : 2 ≤ (johnsonStarClique V k I ∩ johnsonCoStarClique V k U).ncard := by
      calc 2 = ({s₁, s₂} : Set {s : Finset V // s.card = k}).ncard := Set.ncard_pair hne |>.symm
        _ ≤ _ :=
          Set.ncard_le_ncard hsub2 ((finite_johnsonCoStarClique k U).subset Set.inter_subset_right)
    omega
  · have hempty : johnsonStarClique V k I ∩ johnsonCoStarClique V k U = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, mem_johnsonStarClique, mem_johnsonCoStarClique,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hsub (h1.trans h2)
    rw [hempty, Set.ncard_empty]
    omega

private lemma not_starClique_subset_coStarClique [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (I : {I : Finset V // I.card = k - 1}) (U : {U : Finset V // U.card = k + 1}) :
    ¬ (johnsonStarClique V k I ⊆ johnsonCoStarClique V k U) := by
  classical
  intro hsub
  have hcomp : 3 ≤ (I.1ᶜ).card := by rw [Finset.card_compl, I.2]; omega
  obtain ⟨T, hTsub, hTcard⟩ := (I.1ᶜ).exists_subset_card_eq hcomp
  have hdisj : Disjoint T I.1 := Finset.disjoint_left.mpr fun x hxT hxI ↦
    Finset.mem_compl.mp (hTsub hxT) hxI
  have hTU : T ⊆ U.1 := by
    intro x hxT
    have hxI : x ∉ I.1 := Finset.disjoint_left.mp hdisj hxT
    let s : {s : Finset V // s.card = k} :=
      ⟨insert x I.1, by rw [Finset.card_insert_of_notMem hxI, I.2]; omega⟩
    have hs : s ∈ johnsonStarClique V k I := Finset.subset_insert x I.1
    exact (hsub hs) (Finset.mem_insert_self x I.1)
  have hIU : I.1 ⊆ U.1 := by
    obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hxI : x ∉ I.1 := Finset.disjoint_left.mp hdisj hxT
    let s : {s : Finset V // s.card = k} :=
      ⟨insert x I.1, by rw [Finset.card_insert_of_notMem hxI, I.2]; omega⟩
    have hs : s ∈ johnsonStarClique V k I := Finset.subset_insert x I.1
    exact (Finset.subset_insert x I.1).trans (hsub hs)
  have hle := Finset.card_le_card (Finset.union_subset hTU hIU)
  rw [Finset.card_union_of_disjoint hdisj, hTcard, I.2, U.2] at hle
  omega

private lemma not_coStarClique_subset_starClique {k : ℕ} (hk : 2 ≤ k)
    (U : {U : Finset V // U.card = k + 1}) (I : {I : Finset V // I.card = k - 1}) :
    ¬ (johnsonCoStarClique V k U ⊆ johnsonStarClique V k I) := by
  classical
  intro hsub
  obtain ⟨T, hTU, hTcard⟩ := U.1.exists_subset_card_eq (by rw [U.2]; omega : 3 ≤ U.1.card)
  have hIT : ∀ x ∈ T, I.1 ⊆ U.1.erase x := fun x hxT ↦ by
    have hxU : x ∈ U.1 := hTU hxT
    let s : {s : Finset V // s.card = k} :=
      ⟨U.1.erase x, by rw [Finset.card_erase_of_mem hxU, U.2]; omega⟩
    have hs : s ∈ johnsonCoStarClique V k U := Finset.erase_subset x U.1
    exact hsub hs
  have hsub' : I.1 ⊆ U.1 \ T := fun y hyI ↦ Finset.mem_sdiff.mpr
    ⟨Finset.erase_subset _ _ (hIT _ (Finset.card_pos.mp (by omega : 0 < T.card)).choose_spec hyI),
      fun hyT ↦ (Finset.mem_erase.mp (hIT y hyT hyI)).1 rfl⟩
  have hle := Finset.card_le_card hsub'
  rw [Finset.card_sdiff_of_subset hTU, U.2, hTcard, I.2] at hle
  omega

private lemma starClique_eq_starClique_of_subset {k : ℕ}
    (I₁ I₂ : {I : Finset V // I.card = k - 1})
    (h : johnsonStarClique V k I₁ ⊆ johnsonStarClique V k I₂)
    (h2 : ∃ s₁ ∈ johnsonStarClique V k I₁, ∃ s₂ ∈ johnsonStarClique V k I₁, s₁ ≠ s₂) :
    I₁ = I₂ := by
  classical
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := h2
  have hI1 : I₁.1 ⊆ s₁.1 ∩ s₂.1 := Finset.subset_inter hs₁ hs₂
  have hI2 : I₂.1 ⊆ s₁.1 ∩ s₂.1 := Finset.subset_inter (h hs₁) (h hs₂)
  have hss : s₁.1 ∩ s₂.1 ⊂ s₁.1 := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq ↦ hne <| Subtype.ext <|
      Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by rw [s₁.2, s₂.2])⟩
  have hlt : (s₁.1 ∩ s₂.1).card < k := (Finset.card_lt_card hss).trans_eq s₁.2
  have heq1 : I₁.1 = s₁.1 ∩ s₂.1 :=
    Finset.eq_of_subset_of_card_le hI1 (by rw [I₁.2]; omega)
  have heq2 : I₂.1 = s₁.1 ∩ s₂.1 :=
    Finset.eq_of_subset_of_card_le hI2 (by rw [I₂.2]; omega)
  exact Subtype.ext (heq1.trans heq2.symm)

private lemma exists_pair_mem_starClique [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card V) (I : {I : Finset V // I.card = k - 1}) :
    ∃ s₁ ∈ johnsonStarClique V k I, ∃ s₂ ∈ johnsonStarClique V k I, s₁ ≠ s₂ := by
  classical
  have h2 : 2 ≤ (johnsonStarClique V k I).ncard := by
    rw [ncard_johnsonStarClique hk]; omega
  exact (Set.one_lt_ncard (Set.toFinite (johnsonStarClique V k I))).mp (by omega)

private lemma exists_three_mem_starClique [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V) (I : {I : Finset V // I.card = k - 1}) :
    ∃ A ∈ johnsonStarClique V k I, ∃ B ∈ johnsonStarClique V k I,
      ∃ D ∈ johnsonStarClique V k I, A ≠ B ∧ A ≠ D ∧ B ≠ D := by
  classical
  have h3 : 3 ≤ (I.1ᶜ).card := by rw [Finset.card_compl, I.2]; omega
  obtain ⟨T, hTc, hT3⟩ := (I.1ᶜ).exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
  have ha : a ∉ I.1 := Finset.mem_compl.mp (hTc (Finset.mem_insert_self a _))
  have hb : b ∉ I.1 :=
    Finset.mem_compl.mp (hTc (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))
  have hc : c ∉ I.1 := Finset.mem_compl.mp
    (hTc (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))))
  refine ⟨⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]; omega⟩,
    Finset.subset_insert _ _,
    ⟨insert b I.1, by rw [Finset.card_insert_of_notMem hb, I.2]; omega⟩,
    Finset.subset_insert _ _,
    ⟨insert c I.1, by rw [Finset.card_insert_of_notMem hc, I.2]; omega⟩,
    Finset.subset_insert _ _, ?_, ?_, ?_⟩
  · intro h; exact hab (by
      have ha' : a ∈ insert b I.1 :=
        (congrArg (fun t : {s : Finset V // s.card = k} ↦ a ∈ t.1) h).mp
          (Finset.mem_insert_self a I.1)
      rcases Finset.mem_insert.mp ha' with rfl | haI
      · rfl
      · exact (ha haI).elim)
  · intro h; exact hac (by
      have ha' : a ∈ insert c I.1 :=
        (congrArg (fun t : {s : Finset V // s.card = k} ↦ a ∈ t.1) h).mp
          (Finset.mem_insert_self a I.1)
      rcases Finset.mem_insert.mp ha' with rfl | haI
      · rfl
      · exact (ha haI).elim)
  · intro h; exact hbc (by
      have hb' : b ∈ insert c I.1 :=
        (congrArg (fun t : {s : Finset V // s.card = k} ↦ b ∈ t.1) h).mp
          (Finset.mem_insert_self b I.1)
      rcases Finset.mem_insert.mp hb' with rfl | hbI
      · rfl
      · exact (hb hbI).elim)

private lemma image_starClique_eq_star_or_coStar [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (α : johnsonGraph V k ≃g johnsonGraph V k) (I : {I : Finset V // I.card = k - 1}) :
    (∃ I' : {I : Finset V // I.card = k - 1},
      α '' johnsonStarClique V k I = johnsonStarClique V k I') ∨
      (∃ U' : {U : Finset V // U.card = k + 1},
        α '' johnsonStarClique V k I = johnsonCoStarClique V k U') := by
  have hclq : (johnsonGraph V k).IsClique (α '' johnsonStarClique V k I) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    exact α.map_rel_iff.mpr (isClique_johnsonStarClique I hs ht (fun h ↦ hne (congrArg α h)))
  obtain ⟨A, hA, B, hB, D, hD, hab, had, hbd⟩ := exists_three_mem_starClique hk hkn I
  have h3 : ∃ A' ∈ α '' johnsonStarClique V k I, ∃ B' ∈ α '' johnsonStarClique V k I,
      ∃ D' ∈ α '' johnsonStarClique V k I, A' ≠ B' ∧ A' ≠ D' ∧ B' ≠ D' :=
    ⟨α A, ⟨A, hA, rfl⟩, α B, ⟨B, hB, rfl⟩, α D, ⟨D, hD, rfl⟩,
      fun h ↦ hab (α.injective h), fun h ↦ had (α.injective h), fun h ↦ hbd (α.injective h)⟩
  rcases johnsonGraph_clique_subset_star_or_coStar hclq h3 with ⟨I', hsub⟩ | ⟨U', hsub⟩
  · refine Or.inl ⟨I', Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)⟩
    rw [Set.ncard_image_of_injective _ α.injective, ncard_johnsonStarClique (by omega),
      ncard_johnsonStarClique (by omega)]
  · have hle : (α '' johnsonStarClique V k I).ncard ≤ (johnsonCoStarClique V k U').ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ α.injective, ncard_johnsonStarClique (by omega),
      ncard_johnsonCoStarClique] at hle
    have heq_nc : (johnsonCoStarClique V k U').ncard ≤ (α '' johnsonStarClique V k I).ncard := by
      rw [Set.ncard_image_of_injective _ α.injective, ncard_johnsonStarClique (by omega),
        ncard_johnsonCoStarClique]
      omega
    exact Or.inr ⟨U', Set.eq_of_subset_of_ncard_le hsub heq_nc (Set.toFinite _)⟩

private lemma compl_image_coStarClique [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k) (U : {U : Finset V // U.card = k + 1}) :
    (johnsonGraphComplIsoSelf hcard) '' johnsonCoStarClique V k U =
      johnsonStarClique V k ⟨U.1ᶜ, by rw [Finset.card_compl, U.2]; omega⟩ := by
  ext s
  simp only [Set.mem_image, mem_johnsonCoStarClique, mem_johnsonStarClique]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact Finset.compl_subset_compl.mpr ht
  · intro hs
    refine ⟨johnsonGraphComplIsoSelf hcard s, ?_, ?_⟩
    · simp only [johnsonGraphComplIsoSelf_apply_val]
      calc s.1ᶜ ⊆ U.1ᶜᶜ := Finset.compl_subset_compl.mpr hs
        _ = U.1 := compl_compl U.1
    · ext x; simp

end Cliques

/-! ### 3. Ramras--Donovan Classification and Injectivity -/

section Classification

private lemma johnsonGraph_aut_one {V : Type*} [DecidableEq V]
    (α : johnsonGraph V 1 ≃g johnsonGraph V 1) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π 1 := by
  let single (v : V) : {s : Finset V // s.card = 1} := ⟨{v}, Finset.card_singleton v⟩
  let f (v : V) : V := (Finset.card_eq_one.mp (α (single v)).2).choose
  let g (v : V) : V := (Finset.card_eq_one.mp (α.symm (single v)).2).choose
  have hf (v : V) : (α (single v)).1 = {f v} :=
    (Finset.card_eq_one.mp (α (single v)).2).choose_spec
  have hg (v : V) : (α.symm (single v)).1 = {g v} :=
    (Finset.card_eq_one.mp (α.symm (single v)).2).choose_spec
  let π : Equiv.Perm V :=
    { toFun := f
      invFun := g
      left_inv := fun v ↦ by
        have h1 : α (single v) = single (f v) := Subtype.ext (hf v)
        have h2 : single v = α.symm (single (f v)) := by
          rw [← h1, RelIso.symm_apply_apply]
        exact Finset.singleton_injective ((congrArg Subtype.val h2).trans (hg (f v))).symm
      right_inv := fun v ↦ by
        have h1 : α.symm (single v) = single (g v) := Subtype.ext (hg v)
        have h2 : single v = α (single (g v)) := by
          rw [← h1, RelIso.apply_symm_apply]
        exact Finset.singleton_injective ((congrArg Subtype.val h2).trans (hf (g v))).symm }
  refine ⟨π, ?_⟩
  ext s x
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.2
  have hs : s = single v := Subtype.ext hv
  rw [hs, hf v, johnsonGraphIso_apply_val]
  simp [single, π]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Uniqueness of induced permutation**: for `1 ≤ k < Fintype.card V`, the map
`π ↦ johnsonGraphIso π k` from `Equiv.Perm V` to `johnsonGraph V k ≃g johnsonGraph V k` is
injective. -/
theorem johnsonGraphIso_injective {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) :
    Function.Injective (fun π : Equiv.Perm V ↦ johnsonGraphIso π k) := by
  intro π₁ π₂ heq
  ext v
  by_contra hne
  have hle : k - 1 ≤ ((Finset.univ.erase v).erase (π₂⁻¹ (π₁ v))).card := by
    have h1 : (Finset.univ.erase v).card = Fintype.card V - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ v)
    by_cases he : π₂⁻¹ (π₁ v) ∈ Finset.univ.erase v
    · rw [Finset.card_erase_of_mem he, h1]; omega
    · rw [Finset.erase_eq_of_notMem he, h1]; omega
  obtain ⟨R, hRsub, hRcard⟩ := ((Finset.univ.erase v).erase (π₂⁻¹ (π₁ v))).exists_subset_card_eq hle
  have hvR : v ∉ R := fun hv ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hRsub hv)).2).1 rfl
  let s : {s : Finset V // s.card = k} :=
    ⟨insert v R, by rw [Finset.card_insert_of_notMem hvR, hRcard]; omega⟩
  have h12 : (johnsonGraphIso π₁ k s).1 = (johnsonGraphIso π₂ k s).1 :=
    congrArg (fun f : johnsonGraph V k ≃g johnsonGraph V k ↦ (f s).1) heq
  have hv1 : π₁ v ∈ (johnsonGraphIso π₁ k s).1 := by
    rw [johnsonGraphIso_apply_val, Finset.mem_map]
    exact ⟨v, Finset.mem_insert_self v R, rfl⟩
  rw [h12, johnsonGraphIso_apply_val, Finset.mem_map] at hv1
  obtain ⟨w, hw, hw_eq⟩ := hv1
  rcases Finset.mem_insert.mp hw with rfl | hwR
  · exact hne (by simpa using hw_eq.symm)
  · have hw_ne : w ≠ π₂⁻¹ (π₁ v) := (Finset.mem_erase.mp (hRsub hwR)).1
    apply hw_ne
    apply π₂.injective
    rw [Equiv.Perm.inv_def, π₂.apply_symm_apply]
    exact hw_eq

private lemma johnsonGraph_aut_of_all_star {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (ih : ∀ β : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1),
      ∃ π : Equiv.Perm V, β = johnsonGraphIso π (k - 1))
    (α : johnsonGraph V k ≃g johnsonGraph V k)
    (hstar : ∀ I : {I : Finset V // I.card = k - 1},
      ∃ I' : {I : Finset V // I.card = k - 1},
        α '' johnsonStarClique V k I = johnsonStarClique V k I')
    (hstar_inv : ∀ I' : {I : Finset V // I.card = k - 1},
      ∃ I : {I : Finset V // I.card = k - 1},
        α.symm '' johnsonStarClique V k I' = johnsonStarClique V k I) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π k := by
  let f : {I : Finset V // I.card = k - 1} → {I : Finset V // I.card = k - 1} :=
    fun I ↦ (hstar I).choose
  let g : {I : Finset V // I.card = k - 1} → {I : Finset V // I.card = k - 1} :=
    fun I' ↦ (hstar_inv I').choose
  have hf_spec : ∀ I, α '' johnsonStarClique V k I = johnsonStarClique V k (f I) :=
    fun I ↦ (hstar I).choose_spec
  have hg_spec : ∀ I', α.symm '' johnsonStarClique V k I' = johnsonStarClique V k (g I') :=
    fun I' ↦ (hstar_inv I').choose_spec
  have hgf : ∀ I, g (f I) = I := fun I ↦ by
    have heq : johnsonStarClique V k (g (f I)) = johnsonStarClique V k I := by
      rw [← hg_spec, ← hf_spec, Set.image_image]
      simp
    exact (starClique_eq_starClique_of_subset _ _ heq.subset
      (exists_pair_mem_starClique (by omega) (by omega) _))
  have hfg : ∀ I', f (g I') = I' := fun I' ↦ by
    have heq : johnsonStarClique V k (f (g I')) = johnsonStarClique V k I' := by
      rw [← hf_spec, ← hg_spec, Set.image_image]
      simp
    exact (starClique_eq_starClique_of_subset _ _ heq.subset
      (exists_pair_mem_starClique (by omega) (by omega) _))
  let β : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1) :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_rel_iff' := fun {I₁ I₂} ↦ by
        change (johnsonGraph V (k - 1)).Adj (f I₁) (f I₂) ↔ (johnsonGraph V (k - 1)).Adj I₁ I₂
        rw [← starClique_inter_ncard_eq_one_iff hk (by omega),
          ← starClique_inter_ncard_eq_one_iff hk (by omega),
          ← hf_spec I₁, ← hf_spec I₂, ← Set.image_inter α.injective,
          Set.ncard_image_of_injective _ α.injective] }
  obtain ⟨π, hπ⟩ := ih β
  refine ⟨π, ?_⟩
  ext s
  suffices hsub : s.1.map π.toEmbedding ⊆ (α s).1 by
    have heq := Finset.eq_of_subset_of_card_le hsub (by simp [s.2, (α s).2])
    exact (Finset.ext_iff.mp heq.symm) _
  intro y hy
  rw [Finset.mem_map] at hy
  obtain ⟨x, hxs, rfl⟩ := hy
  have hge2 : 2 ≤ s.1.card := by rw [s.2]; exact hk
  obtain ⟨a, has, b, hbs, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.1.card)
  let c := if x = a then b else a
  have hcs : c ∈ s.1 := by dsimp [c]; split_ifs <;> assumption
  have hcx : c ≠ x := by
    dsimp [c]
    split_ifs with h
    · exact fun hb ↦ hab (hb.trans h).symm
    · exact Ne.symm h
  let I : {I : Finset V // I.card = k - 1} :=
    ⟨s.1.erase c, by rw [Finset.card_erase_of_mem hcs, s.2]⟩
  have hxI : x ∈ I.1 := Finset.mem_erase.mpr ⟨hcx.symm, hxs⟩
  have hsI : s ∈ johnsonStarClique V k I := Finset.erase_subset c s.1
  have hasI : α s ∈ johnsonStarClique V k (f I) := by
    rw [← hf_spec I]; exact ⟨s, hsI, rfl⟩
  have hfI : (f I).1 = I.1.map π.toEmbedding := by
    have := congrArg (fun φ : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1) ↦ (φ I).1) hπ
    simpa [β, johnsonGraphIso_apply_val] using this
  rw [mem_johnsonStarClique, hfI] at hasI
  exact hasI (Finset.mem_map_of_mem _ hxI)

private lemma johnsonGraph_aut_two_mul_lt {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k < Fintype.card V)
    (ih : ∀ β : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1),
      ∃ π : Equiv.Perm V, β = johnsonGraphIso π (k - 1))
    (α : johnsonGraph V k ≃g johnsonGraph V k) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π k := by
  have hstar : ∀ (γ : johnsonGraph V k ≃g johnsonGraph V k)
      (I : {I : Finset V // I.card = k - 1}),
      ∃ I' : {I : Finset V // I.card = k - 1},
        γ '' johnsonStarClique V k I = johnsonStarClique V k I' := fun γ I ↦ by
    rcases image_starClique_eq_star_or_coStar hk hkn.le γ I with ⟨I', hI'⟩ | ⟨U', hU'⟩
    · exact ⟨I', hI'⟩
    · have hcard := congrArg Set.ncard hU'
      rw [Set.ncard_image_of_injective _ γ.injective, ncard_johnsonStarClique (by omega),
        ncard_johnsonCoStarClique] at hcard
      omega
  exact johnsonGraph_aut_of_all_star hk hkn.le ih α (hstar α) (hstar α.symm)

private lemma walk_star_of_star {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card V = 2 * k) (α : johnsonGraph V k ≃g johnsonGraph V k)
    {I J : {I : Finset V // I.card = k - 1}} (w : (johnsonGraph V (k - 1)).Walk I J)
    (hI : ∃ I', α '' johnsonStarClique V k I = johnsonStarClique V k I') :
    ∃ J', α '' johnsonStarClique V k J = johnsonStarClique V k J' := by
  induction w with
  | nil => exact hI
  | @cons A B C hab _ ih =>
    apply ih
    obtain ⟨A', hA'⟩ := hI
    rcases image_starClique_eq_star_or_coStar hk hcard.ge α B with ⟨B', hB'⟩ | ⟨U', hU'⟩
    · exact ⟨B', hB'⟩
    · exfalso
      have hnc1 : (johnsonStarClique V k A ∩ johnsonStarClique V k B).ncard = 1 :=
        (starClique_inter_ncard_eq_one_iff hk (by omega) A B).mpr hab
      have hnc2 : (johnsonStarClique V k A' ∩ johnsonCoStarClique V k U').ncard = 1 := by
        rw [← hA', ← hU', ← Set.image_inter α.injective,
          Set.ncard_image_of_injective _ α.injective, hnc1]
      exact starClique_inter_coStarClique_ncard_ne_one (by omega) A' U' hnc2

private lemma johnsonGraph_aut_le_half_aux :
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ Fintype.card V → ∀ α : johnsonGraph V k ≃g johnsonGraph V k,
      (∃ π : Equiv.Perm V, α = johnsonGraphIso π k) ∨
        (∃ h : Fintype.card V = 2 * k, ∃ π : Equiv.Perm V,
          α = (johnsonGraphIso π k).trans (johnsonGraphComplIsoSelf h))
  | 0, hk, _, _ => by omega
  | 1, _, _, α => Or.inl (johnsonGraph_aut_one α)
  | k + 2, _, hkn, α => by
    have ih : ∀ β : johnsonGraph V (k + 1) ≃g johnsonGraph V (k + 1),
        ∃ π : Equiv.Perm V, β = johnsonGraphIso π (k + 1) := fun β ↦ by
      rcases johnsonGraph_aut_le_half_aux (k + 1) (by omega) (by omega) β with
        h | ⟨hbad, _⟩
      · exact h
      · omega
    rcases lt_or_eq_of_le hkn with hlt | heq
    · exact Or.inl (johnsonGraph_aut_two_mul_lt (by omega) hlt ih α)
    · have hconn : (johnsonGraph V (k + 1)).Connected :=
        connected_johnsonGraph (by omega : k + 1 ≤ Fintype.card V)
      have hI0_le : k + 1 ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      obtain ⟨I0_set, -, hI0_card⟩ := (Finset.univ : Finset V).exists_subset_card_eq hI0_le
      let I0 : {I : Finset V // I.card = k + 1} := ⟨I0_set, hI0_card⟩
      have hstar_of_seed : ∀ (γ : johnsonGraph V (k + 2) ≃g johnsonGraph V (k + 2)),
          (∃ I0', γ '' johnsonStarClique V (k + 2) I0 = johnsonStarClique V (k + 2) I0') →
          (∃ π : Equiv.Perm V, γ = johnsonGraphIso π (k + 2)) := fun γ h0 ↦ by
        have hst : ∀ I, ∃ I', γ '' johnsonStarClique V (k + 2) I = johnsonStarClique V (k + 2) I' :=
          fun I ↦ walk_star_of_star (by omega) heq.symm γ
            (preconnected_johnsonGraph V (k + 1) I0 I).some h0
        have hst_inv : ∀ I',
            ∃ I, γ.symm '' johnsonStarClique V (k + 2) I' = johnsonStarClique V (k + 2) I :=
          fun I' ↦ by
            obtain ⟨I0', hI0'⟩ := h0
            have h0_inv : γ.symm '' johnsonStarClique V (k + 2) I0' =
                johnsonStarClique V (k + 2) I0 := by
              rw [← hI0', Set.image_image]
              simp
            exact walk_star_of_star (by omega) heq.symm γ.symm
              (preconnected_johnsonGraph V (k + 1) I0' I').some ⟨I0, h0_inv⟩
        exact johnsonGraph_aut_of_all_star (by omega) hkn ih γ hst hst_inv
      rcases image_starClique_eq_star_or_coStar (by omega) hkn α I0 with hstar0 | ⟨U0', hco0⟩
      · exact Or.inl (hstar_of_seed α hstar0)
      · refine Or.inr ⟨heq.symm, ?_⟩
        let β : johnsonGraph V (k + 2) ≃g johnsonGraph V (k + 2) :=
          α.trans (johnsonGraphComplIsoSelf heq.symm)
        have hβ0 : β '' johnsonStarClique V (k + 2) I0 =
            johnsonStarClique V (k + 2)
              ⟨U0'.1ᶜ, by rw [Finset.card_compl, U0'.2, heq.symm]; omega⟩ := by
          have hcomp : β '' johnsonStarClique V (k + 2) I0 =
              (johnsonGraphComplIsoSelf heq.symm) '' (α '' johnsonStarClique V (k + 2) I0) := by
            ext t
            constructor
            · rintro ⟨s, hs, rfl⟩; exact ⟨α s, ⟨s, hs, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
          rw [hcomp, hco0, compl_image_coStarClique]
        obtain ⟨π, hπ⟩ := hstar_of_seed β ⟨_, hβ0⟩
        refine ⟨π, ?_⟩
        ext s x
        have hβs : (β s).1 = (johnsonGraphIso π (k + 2) s).1 :=
          congrArg (fun φ : johnsonGraph V (k + 2) ≃g johnsonGraph V (k + 2) ↦ (φ s).1) hπ
        have hcompl : (α s).1 = ((β s).1)ᶜ := by
          have h1 : (β s).1 = (α s).1ᶜ := rfl
          rw [h1, compl_compl]
        rw [RelIso.trans_apply, johnsonGraphComplIsoSelf_apply_val, hcompl, hβs]

/-- **Ramras--Donovan Theorem (non-half case)**: for `1 ≤ k < Fintype.card V` with
`Fintype.card V ≠ 2 * k`, every automorphism of `johnsonGraph V k` is induced by a vertex
permutation `π : Equiv.Perm V`. -/
theorem johnsonGraph_aut_eq_iso_of_two_mul_ne {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V)
    (hne : Fintype.card V ≠ 2 * k) (α : johnsonGraph V k ≃g johnsonGraph V k) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π k := by
  by_cases hle : 2 * k ≤ Fintype.card V
  · rcases johnsonGraph_aut_le_half_aux k hk hle α with h | ⟨hbad, _⟩
    · exact h
    · exact (hne hbad).elim
  · let k' := Fintype.card V - k
    have hk' : 1 ≤ k' := by omega
    have h2k' : 2 * k' ≤ Fintype.card V := by omega
    have hk_le : k ≤ Fintype.card V := hkn.le
    let c := johnsonGraphComplIso hk_le
    let β : johnsonGraph V k' ≃g johnsonGraph V k' := (c.symm.trans α).trans c
    have hne' : Fintype.card V ≠ 2 * k' := by omega
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm V, β = johnsonGraphIso π k' := by
      rcases johnsonGraph_aut_le_half_aux k' hk' h2k' β with h | ⟨hbad, _⟩
      · exact h
      · exact (hne' hbad).elim
    refine ⟨π, ?_⟩
    ext s x
    have hβ : (β (c s)).1 = (johnsonGraphIso π k' (c s)).1 :=
      congrArg (fun φ : johnsonGraph V k' ≃g johnsonGraph V k' ↦ (φ (c s)).1) hπ
    have hlhs : (β (c s)).1 = (α s).1ᶜ := by
      dsimp [β]
      simp [c]
    have hrhs : (johnsonGraphIso π k' (c s)).1 = (s.1.map π.toEmbedding)ᶜ := by
      rw [johnsonGraphIso_apply_val, johnsonGraphComplIso_apply_val]
      ext y
      simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩ hmem
        obtain ⟨b, hb, hba⟩ := hmem
        exact ha (π.injective hba ▸ hb)
      · intro hnot
        refine ⟨π.symm y, fun hmem ↦ hnot ⟨π.symm y, hmem, by simp⟩, by simp⟩
    have heq : (α s).1 = s.1.map π.toEmbedding := by
      have hc : (α s).1ᶜ = (s.1.map π.toEmbedding)ᶜ := hlhs.symm.trans (hβ.trans hrhs)
      exact compl_injective hc
    rw [heq, johnsonGraphIso_apply_val]

/-- **Ramras--Donovan Classification Theorem**: for `1 ≤ k < Fintype.card V`, every automorphism
of `johnsonGraph V k` is either `johnsonGraphIso π k` for some `π : Equiv.Perm V`, or
`Fintype.card V = 2 * k` and the automorphism equals `johnsonGraphIso π k` followed by
complementation `johnsonGraphComplIsoSelf`. -/
theorem johnsonGraph_aut_classification {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V)
    (α : johnsonGraph V k ≃g johnsonGraph V k) :
    (∃ π : Equiv.Perm V, α = johnsonGraphIso π k) ∨
      (∃ h : Fintype.card V = 2 * k, ∃ π : Equiv.Perm V,
        α = (johnsonGraphIso π k).trans (johnsonGraphComplIsoSelf h)) := by
  by_cases hne : Fintype.card V = 2 * k
  · exact johnsonGraph_aut_le_half_aux k hk hne.ge α
  · exact Or.inl (johnsonGraph_aut_eq_iso_of_two_mul_ne hk hkn hne α)

end Classification

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: complementation on `johnsonGraph (Fin 4) 2` is not induced
by any permutation of `Fin 4`. -/
theorem exists_johnsonGraph_aut_fin_four_two_not_induced :
    ∃ α : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2,
      ∀ π : Equiv.Perm (Fin 4), α ≠ johnsonGraphIso π 2 := by
  have hcard : Fintype.card (Fin 4) = 2 * 2 := by decide
  refine ⟨johnsonGraphComplIsoSelf hcard, fun π heq ↦ ?_⟩
  let s₁ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let s₂ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 2}, by decide⟩
  let s₃ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 3}, by decide⟩
  have h1 := congrArg (fun φ : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦ (φ s₁).1) heq
  have h2 := congrArg (fun φ : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦ (φ s₂).1) heq
  have h3 := congrArg (fun φ : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦ (φ s₃).1) heq
  have h0_1 : π 0 ∈ (johnsonGraphComplIsoSelf hcard s₁).1 := by
    rw [h1, johnsonGraphIso_apply_val]; exact Finset.mem_map_of_mem _ (by decide)
  have h0_2 : π 0 ∈ (johnsonGraphComplIsoSelf hcard s₂).1 := by
    rw [h2, johnsonGraphIso_apply_val]; exact Finset.mem_map_of_mem _ (by decide)
  have h0_3 : π 0 ∈ (johnsonGraphComplIsoSelf hcard s₃).1 := by
    rw [h3, johnsonGraphIso_apply_val]; exact Finset.mem_map_of_mem _ (by decide)
  have h0123 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h0123 (π 0) with h | h | h | h <;>
    simp [h, s₁, s₂, s₃] at h0_1 h0_2 h0_3

/-- Negative-exception `[Nontrivial]` witness: every automorphism of `johnsonGraph (Fin 5) 2` is
induced by a permutation of `Fin 5`. -/
theorem johnsonGraph_aut_fin_five_two
    (α : johnsonGraph (Fin 5) 2 ≃g johnsonGraph (Fin 5) 2) :
    ∃ π : Equiv.Perm (Fin 5), α = johnsonGraphIso π 2 :=
  johnsonGraph_aut_eq_iso_of_two_mul_ne (by decide) (by decide) (by decide) α

end Witnesses

end SimpleGraph
