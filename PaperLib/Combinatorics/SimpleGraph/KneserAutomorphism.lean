module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.JohnsonAutomorphism
public import PaperLib.Combinatorics.SimpleGraph.OddGraph
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

/-!
# Automorphism Group of Kneser Graphs, Line Graph of $K_n$, Odd Graphs, and the Petersen Graph

This module proves the automorphism classification for finite Kneser graphs (`kneserGraph`)
above the middle-layer threshold `2 * k < Fintype.card V`, identifies `(kneserGraph V 2)ᶜ`
with the line graph of the complete graph `(⊤ : SimpleGraph V).lineGraph`, computes the
automorphism group of the odd graphs `SimpleGraph.oddGraph`, and establishes the explicit
isomorphism between `SimpleGraph.petersenGraph` and `kneserGraph (Fin 5) 2` together with
`Aut(petersenGraph) ≃* Equiv.Perm (Fin 5)`.

## Main declarations

* `SimpleGraph.kneserGraphAutHom`: canonical group homomorphism
  `Equiv.Perm V →* (kneserGraph V k ≃g kneserGraph V k)` sending `π ↦ kneserGraphIso π k`.
* `SimpleGraph.kneserGraphIso_injective`: injectivity of `kneserGraphAutHom V k` for
  `1 ≤ k < Fintype.card V`.
* `SimpleGraph.kneserGraph_aut_eq_iso_of_two_mul_lt`: for `1 ≤ k` and `2 * k < Fintype.card V`,
  every automorphism of `kneserGraph V k` equals `kneserGraphIso π k` for some `π : Equiv.Perm V`.
* `SimpleGraph.kneserGraphAutMulEquiv`: group isomorphism
  `Equiv.Perm V ≃* (kneserGraph V k ≃g kneserGraph V k)` for `1 ≤ k` and `2 * k < Fintype.card V`.
* `SimpleGraph.kneserGraphOneAutMulEquiv`: unconditional `k = 1` group isomorphism
  `Equiv.Perm V ≃* (kneserGraph V 1 ≃g kneserGraph V 1)`.
* `SimpleGraph.lineGraphTopIsoComplKneserGraphTwo`,
  `SimpleGraph.complKneserGraphTwoIsoLineGraphTop`: canonical graph isomorphism
  `(kneserGraph V 2)ᶜ ≃g (⊤ : SimpleGraph V).lineGraph`.
* `SimpleGraph.oddGraphAutMulEquiv`: the odd graph
  `oddGraph k = kneserGraph (Fin (2 * k + 1)) k` has automorphism group `S_{2k + 1}` (`1 ≤ k`).
* `SimpleGraph.petersenGraphIsoKneserGraph`, `SimpleGraph.petersenGraphAutMulEquiv`,
  `SimpleGraph.card_aut_petersenGraph`: explicit graph isomorphism
  `petersenGraph ≃g kneserGraph (Fin 5) 2` and `Aut(petersenGraph) ≃* Equiv.Perm (Fin 5)` of order
  `120`.
* `SimpleGraph.kneserGraphComplIsoSelf`,
  `SimpleGraph.exists_kneserGraph_aut_fin_four_two_not_induced`,
  `SimpleGraph.card_aut_kneserGraph_fin_four_two`: sharpness at `|V| = 2 * k` (`(n, k) = (4, 2)`),
  where set complementation gives a non-induced automorphism and `|Aut(KG(4, 2))| = 48 ≠ 24`.
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Induced Permutation Automorphisms and Uniqueness -/

section InducedHom

variable {V : Type*}

/-- Canonical group homomorphism `Equiv.Perm V →* (kneserGraph V k ≃g kneserGraph V k)` sending a
vertex permutation `π` to `SimpleGraph.kneserGraphIso π k`. -/
def kneserGraphAutHom (V : Type*) (k : ℕ) :
    Equiv.Perm V →* (kneserGraph V k ≃g kneserGraph V k) where
  toFun π := kneserGraphIso π k
  map_one' := kneserGraphIso_refl V k
  map_mul' π₁ π₂ := by
    rw [Equiv.Perm.mul_def, kneserGraphIso_trans]
    rfl

@[simp, grind =]
theorem kneserGraphAutHom_apply (k : ℕ) (π : Equiv.Perm V) :
    kneserGraphAutHom V k π = kneserGraphIso π k := by rfl

/-- Unconditional group isomorphism `Equiv.Perm V ≃* (kneserGraph V 1 ≃g kneserGraph V 1)` via
`kneserGraphOneIsoTop V : kneserGraph V 1 ≃g (⊤ : SimpleGraph V)`. -/
noncomputable def kneserGraphOneAutMulEquiv (V : Type*) :
    Equiv.Perm V ≃* (kneserGraph V 1 ≃g kneserGraph V 1) where
  toFun π := kneserGraphIso π 1
  invFun α := ((kneserGraphOneIsoTop V).symm.trans (α.trans (kneserGraphOneIsoTop V))).toEquiv
  left_inv π := by
    ext v
    change kneserGraphOneIsoTop V
      (kneserGraphIso π 1 ((kneserGraphOneIsoTop V).symm v)) = π v
    have hmap : kneserGraphIso π 1 ((kneserGraphOneIsoTop V).symm v) =
        ⟨{π v}, Finset.card_singleton (π v)⟩ := by
      ext x
      simp [kneserGraphOneIsoTop_symm_apply, kneserGraphIso_apply_val]
    rw [hmap, kneserGraphOneIsoTop_apply_singleton]
  right_inv α := by
    ext s x
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.2
    have hs : s = (kneserGraphOneIsoTop V).symm v := Subtype.ext hv
    rw [hs]
    set w := kneserGraphOneIsoTop V (α ((kneserGraphOneIsoTop V).symm v))
    have hα : α ((kneserGraphOneIsoTop V).symm v) = ⟨{w}, Finset.card_singleton w⟩ :=
      ((kneserGraphOneIsoTop V).symm_apply_apply (α ((kneserGraphOneIsoTop V).symm v))).symm
    rw [hα]
    simp [kneserGraphOneIsoTop_symm_apply, kneserGraphIso_apply_val, w]
  map_mul' := (kneserGraphAutHom V 1).map_mul'

@[simp]
theorem kneserGraphOneAutMulEquiv_apply (π : Equiv.Perm V) :
    kneserGraphOneAutMulEquiv V π = kneserGraphIso π 1 := by
  rfl

/-- For `1 ≤ k < Fintype.card V`, the induced homomorphism `π ↦ kneserGraphIso π k` is
injective. -/
theorem kneserGraphIso_injective [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < Fintype.card V) :
    Function.Injective (fun π : Equiv.Perm V ↦ kneserGraphIso π k) := by
  classical
  intro π₁ π₂ heq
  apply johnsonGraphIso_injective hk hkn
  ext s x
  have hval := congrArg (fun f : kneserGraph V k ≃g kneserGraph V k ↦ (f s).1) heq
  simpa [johnsonGraphIso_apply_val, kneserGraphIso_apply_val] using congrArg (x ∈ ·) hval

end InducedHom

/-! ### 2. Common-Neighbor Reduction to Johnson Graphs and Full Automorphism Group -/

section CommonNeighborClassification

private lemma choose_lt_choose_of_lt {k m n : ℕ} (hk : 1 ≤ k) (hmn : m < n) (hkn : k ≤ n) :
    m.choose k < n.choose k := by
  by_cases hmk : m < k
  · rw [Nat.choose_eq_zero_of_lt hmk]
    exact Nat.choose_pos hkn
  · push Not at hmk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hle1 : m.choose (k' + 1) ≤ n'.choose (k' + 1) :=
      Nat.choose_le_choose (k' + 1) (by omega)
    have hpos : 0 < n'.choose k' := Nat.choose_pos (by omega)
    have hrec : (n' + 1).choose (k' + 1) = n'.choose k' + n'.choose (k' + 1) :=
      Nat.choose_succ_succ n' k'
    rw [hrec]
    omega

private lemma card_commonNeighbors_kneserGraph {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (s t : {s : Finset V // s.card = k}) :
    (Finset.univ.filter fun u : {u : Finset V // u.card = k} ↦
      (kneserGraph V k).Adj s u ∧ (kneserGraph V k).Adj t u).card =
      (Fintype.card V - (s.1 ∪ t.1).card).choose k := by
  let F := Finset.univ.filter fun u : {u : Finset V // u.card = k} ↦
    (kneserGraph V k).Adj s u ∧ (kneserGraph V k).Adj t u
  let P := ((s.1 ∪ t.1)ᶜ).powersetCard k
  have hbij : F.card = P.card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ?_)
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
        kneserGraph_adj_iff_disjoint hk] at hu
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hxu ↦ Finset.mem_compl.mpr fun hxst ↦ ?_, u.2⟩
      rcases Finset.mem_union.mp hxst with hxs | hxt
      · exact Finset.disjoint_left.mp hu.1 hxs hxu
      · exact Finset.disjoint_left.mp hu.2 hxt hxu
    · rw [Finset.mem_powersetCard] at ha
      refine ⟨⟨a, ha.2⟩, ?_, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
        kneserGraph_adj_iff_disjoint hk]
      refine ⟨Finset.disjoint_left.mpr fun x hxs hxa ↦
        (Finset.mem_compl.mp (ha.1 hxa)) (Finset.mem_union_left _ hxs),
        Finset.disjoint_left.mpr fun x hxt hxa ↦
          (Finset.mem_compl.mp (ha.1 hxa)) (Finset.mem_union_right _ hxt)⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_compl]

private lemma johnsonGraph_adj_iff_kneserGraph_commonNeighbors {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < Fintype.card V)
    {s t : {s : Finset V // s.card = k}} (hne : s ≠ t) :
    (johnsonGraph V k).Adj s t ↔
      (Fintype.card V - k - 1).choose k ≤
        (Finset.univ.filter fun u : {u : Finset V // u.card = k} ↦
          (kneserGraph V k).Adj s u ∧ (kneserGraph V k).Adj t u).card := by
  rw [card_commonNeighbors_kneserGraph hk s t, johnsonGraph_adj_iff_card_union]
  have hsub_gt : k < (s.1 ∪ t.1).card := by
    by_contra hle
    push Not at hle
    have hs_sub : s.1 ⊆ s.1 ∪ t.1 := Finset.subset_union_left
    have hseq : s.1 = s.1 ∪ t.1 :=
      Finset.eq_of_subset_of_card_le hs_sub (by rw [s.2]; exact hle)
    have hteq : t.1 = s.1 ∪ t.1 :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [t.2]; exact hle)
    exact hne (Subtype.ext (hseq.trans hteq.symm))
  refine ⟨fun heq ↦ ?_, fun hge ↦ ?_⟩
  · rw [heq]
    have hsub : Fintype.card V - (k + 1) = Fintype.card V - k - 1 := by omega
    rw [hsub]
  · by_contra hne_card
    have hge2 : k + 2 ≤ (s.1 ∪ t.1).card := by omega
    have hlt_rem : Fintype.card V - (s.1 ∪ t.1).card < Fintype.card V - k - 1 := by omega
    have hlt_ch : (Fintype.card V - (s.1 ∪ t.1).card).choose k <
        (Fintype.card V - k - 1).choose k :=
      choose_lt_choose_of_lt hk hlt_rem (by omega)
    omega

variable {V : Type*} [Fintype V]

/-- **Erdős--Ko--Rado / Lovász Kneser Automorphism Theorem**: for `1 ≤ k` and
`2 * k < Fintype.card V`, every graph automorphism of `kneserGraph V k` is induced by a vertex
permutation `π : Equiv.Perm V`. -/
theorem kneserGraph_aut_eq_iso_of_two_mul_lt {k : ℕ} (hk : 1 ≤ k)
    (hkn : 2 * k < Fintype.card V) (α : kneserGraph V k ≃g kneserGraph V k) :
    ∃ π : Equiv.Perm V, α = kneserGraphIso π k := by
  classical
  let β : johnsonGraph V k ≃g johnsonGraph V k :=
    { toEquiv := α.toEquiv
      map_rel_iff' := fun {s t} ↦ by
        change (johnsonGraph V k).Adj (α s) (α t) ↔ (johnsonGraph V k).Adj s t
        by_cases hst : s = t
        · subst hst
          simp
        · have hα_ne : α s ≠ α t := α.injective.ne hst
          rw [johnsonGraph_adj_iff_kneserGraph_commonNeighbors hk hkn hα_ne,
            johnsonGraph_adj_iff_kneserGraph_commonNeighbors hk hkn hst]
          have hcard_eq :
              (Finset.univ.filter fun u ↦
                (kneserGraph V k).Adj (α s) u ∧ (kneserGraph V k).Adj (α t) u).card =
              (Finset.univ.filter fun u ↦
                (kneserGraph V k).Adj s u ∧ (kneserGraph V k).Adj t u).card := by
            refine Finset.card_bij (fun u _ ↦ α.symm u) (fun u hu ↦ ?_)
              (fun _ _ _ _ h ↦ α.symm.injective h) (fun v hv ↦ ⟨α v, ?_, α.symm_apply_apply v⟩)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact ⟨α.map_adj_iff.mp (by simpa using hu.1),
                α.map_adj_iff.mp (by simpa using hu.2)⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              exact ⟨α.map_adj_iff.mpr hv.1, α.map_adj_iff.mpr hv.2⟩
          rw [hcard_eq] }
  obtain ⟨π, hπ⟩ := johnsonGraph_aut_eq_iso_of_two_mul_ne hk (by omega) (by omega) β
  refine ⟨π, ?_⟩
  ext s x
  have hval := congrArg (fun f : johnsonGraph V k ≃g johnsonGraph V k ↦ (f s).1) hπ
  simpa [β, johnsonGraphIso_apply_val, kneserGraphIso_apply_val] using congrArg (x ∈ ·) hval

/-- Full automorphism group isomorphism `Equiv.Perm V ≃* (kneserGraph V k ≃g kneserGraph V k)`
whenever `1 ≤ k` and `2 * k < Fintype.card V`. -/
noncomputable def kneserGraphAutMulEquiv {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < Fintype.card V) :
    Equiv.Perm V ≃* (kneserGraph V k ≃g kneserGraph V k) :=
  MulEquiv.ofBijective (kneserGraphAutHom V k)
    ⟨kneserGraphIso_injective hk (by omega), fun α ↦ by
      obtain ⟨π, rfl⟩ := kneserGraph_aut_eq_iso_of_two_mul_lt hk hkn α
      exact ⟨π, rfl⟩⟩

@[simp]
theorem kneserGraphAutMulEquiv_apply {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < Fintype.card V)
    (π : Equiv.Perm V) :
    kneserGraphAutMulEquiv hk hkn π = kneserGraphIso π k := by
  rfl

end CommonNeighborClassification

/-! ### 3. Line Graph of $K_n$, Odd Graphs, and the Petersen Graph -/

section LineOddPetersen

/-- Canonical graph isomorphism from the line graph of the complete graph `(⊤ : SimpleGraph V)` to
`(kneserGraph V 2)ᶜ`. -/
noncomputable def lineGraphTopIsoComplKneserGraphTwo (V : Type*) [DecidableEq V] :
    (⊤ : SimpleGraph V).lineGraph ≃g (kneserGraph V 2)ᶜ where
  toFun e := ⟨e.1.toFinset, by
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
        have hab : a ≠ b := by simpa [mem_edgeSet] using hz
        rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]⟩
  invFun s :=
    let a := (Finset.card_eq_two.mp s.2).choose
    let b := (Finset.card_eq_two.mp s.2).choose_spec.choose
    have hab : a ≠ b := (Finset.card_eq_two.mp s.2).choose_spec.choose_spec.1
    ⟨s(a, b), by simp [hab]⟩
  left_inv e := by
    rcases e with ⟨z, hz⟩
    apply Subtype.ext
    dsimp only
    induction z using Sym2.ind with
    | _ u v =>
        have huv : u ≠ v := by simpa [mem_edgeSet] using hz
        have hcard2 : (s(u, v) : Sym2 V).toFinset.card = 2 := by
          rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
        let a := (Finset.card_eq_two.mp hcard2).choose
        let b := (Finset.card_eq_two.mp hcard2).choose_spec.choose
        have hne_ab : a ≠ b := (Finset.card_eq_two.mp hcard2).choose_spec.choose_spec.1
        have heq_set : ({u, v} : Finset V) = {a, b} := by
          rw [← Sym2.toFinset_mk_eq]
          exact (Finset.card_eq_two.mp hcard2).choose_spec.choose_spec.2
        have ha : a ∈ ({u, v} : Finset V) := by rw [heq_set]; simp
        have hb : b ∈ ({u, v} : Finset V) := by rw [heq_set]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        change s(a, b) = s(u, v)
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact False.elim (hne_ab (ha.trans hb.symm))
        · rw [ha, hb]
        · rw [ha, hb]; exact Sym2.eq_swap
        · exact False.elim (hne_ab (ha.trans hb.symm))
  right_inv s := by
    apply Subtype.ext
    dsimp only
    rw [Sym2.toFinset_mk_eq]
    exact (Finset.card_eq_two.mp s.2).choose_spec.choose_spec.2.symm
  map_rel_iff' {e₁ e₂} := by
    let f : (⊤ : SimpleGraph V).edgeSet → {s : Finset V // s.card = 2} :=
      fun e ↦ ⟨e.1.toFinset, by
        rcases e with ⟨z, hz⟩
        induction z using Sym2.ind with
        | _ a b =>
            have hab : a ≠ b := by simpa [mem_edgeSet] using hz
            rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]⟩
    change (kneserGraph V 2)ᶜ.Adj (f e₁) (f e₂) ↔ (⊤ : SimpleGraph V).lineGraph.Adj e₁ e₂
    rw [compl_adj, kneserGraph_adj, lineGraph_adj_iff_exists]
    have hinj : f e₁ = f e₂ ↔ e₁ = e₂ := by
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
      rcases e₁ with ⟨z₁, hz₁⟩
      rcases e₂ with ⟨z₂, hz₂⟩
      apply Subtype.ext
      have hfs : z₁.toFinset = z₂.toFinset := congrArg Subtype.val h
      induction z₁ using Sym2.ind with
      | _ a b =>
        induction z₂ using Sym2.ind with
        | _ c d =>
          have hab : a ≠ b := by simpa [mem_edgeSet] using hz₁
          have ha : a ∈ ({c, d} : Finset V) := by
            have hmem : a ∈ (s(a, b) : Sym2 V).toFinset := by simp
            rw [hfs, Sym2.toFinset_mk_eq] at hmem
            exact hmem
          have hb : b ∈ ({c, d} : Finset V) := by
            have hmem : b ∈ (s(a, b) : Sym2 V).toFinset := by simp
            rw [hfs, Sym2.toFinset_mk_eq] at hmem
            exact hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact False.elim (hab rfl)
          · rfl
          · exact Sym2.eq_swap
          · exact False.elim (hab rfl)
    have hne_iff : f e₁ ≠ f e₂ ↔ e₁ ≠ e₂ := not_congr hinj
    refine ⟨fun ⟨hne', hnot⟩ ↦ ⟨hne_iff.mp hne', ?_⟩,
      fun ⟨hne, v, hv₁, hv₂⟩ ↦ ⟨hne_iff.mpr hne, fun ⟨_, hdisj⟩ ↦ ?_⟩⟩
    · have hndisj : ¬ Disjoint e₁.1.toFinset e₂.1.toFinset := fun hd ↦ hnot ⟨hne', hd⟩
      obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hndisj
      exact ⟨v, Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩
    · exact Finset.disjoint_left.mp hdisj
        (Sym2.mem_toFinset.mpr hv₁) (Sym2.mem_toFinset.mpr hv₂)

/-- Canonical graph isomorphism `(kneserGraph V 2)ᶜ ≃g (⊤ : SimpleGraph V).lineGraph`. -/
noncomputable def complKneserGraphTwoIsoLineGraphTop (V : Type*) [DecidableEq V] :
    (kneserGraph V 2)ᶜ ≃g (⊤ : SimpleGraph V).lineGraph :=
  (lineGraphTopIsoComplKneserGraphTwo V).symm

/-- For every `k ≥ 1`, the automorphism group of the odd graph
`SimpleGraph.oddGraph k = kneserGraph (Fin (2 * k + 1)) k` is canonically isomorphic to
`Equiv.Perm (Fin (2 * k + 1))`. -/
noncomputable def oddGraphAutMulEquiv {k : ℕ} (hk : 1 ≤ k) :
    Equiv.Perm (Fin (2 * k + 1)) ≃* (oddGraph k ≃g oddGraph k) := by
  rw [oddGraph_eq_kneserGraph]
  exact kneserGraphAutMulEquiv hk (by rw [Fintype.card_fin]; omega)

private def petersenToKneserFun (x : Fin 5 × Bool) : {s : Finset (Fin 5) // s.card = 2} :=
  match x.2 with
  | false => ⟨{3 * x.1 + 1, 3 * x.1 + 2}, by decide +revert⟩
  | true => ⟨{3 * x.1, 3 * x.1 + 3}, by decide +revert⟩

/-- Explicit graph isomorphism between `SimpleGraph.petersenGraph` (outer 5-cycle + inner
pentagram + 5 spokes on `Fin 5 × Bool`) and `SimpleGraph.kneserGraph (Fin 5) 2`. -/
noncomputable def petersenGraphIsoKneserGraph :
    petersenGraph ≃g kneserGraph (Fin 5) 2 := by
  have hbij : Function.Bijective petersenToKneserFun := by decide
  refine
    { toEquiv := Equiv.ofBijective petersenToKneserFun hbij
      map_rel_iff' := fun {x y} ↦ ?_ }
  change (kneserGraph (Fin 5) 2).Adj (petersenToKneserFun x) (petersenToKneserFun y) ↔
    petersenGraph.Adj x y
  revert x y
  decide

/-- Group isomorphism `Equiv.Perm (Fin 5) ≃* (petersenGraph ≃g petersenGraph)`. -/
noncomputable def petersenGraphAutMulEquiv :
    Equiv.Perm (Fin 5) ≃* (petersenGraph ≃g petersenGraph) :=
  (kneserGraphAutMulEquiv (V := Fin 5) (k := 2) (by decide) (by decide)).trans
    { toFun := fun α ↦ petersenGraphIsoKneserGraph.trans (α.trans petersenGraphIsoKneserGraph.symm)
      invFun := fun β ↦ petersenGraphIsoKneserGraph.symm.trans (β.trans petersenGraphIsoKneserGraph)
      left_inv := fun _ ↦ RelIso.ext fun _ ↦ by simp
      right_inv := fun _ ↦ RelIso.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ RelIso.ext fun _ ↦ by simp [RelIso.mul_def] }

/-- The Petersen graph has exactly `5! = 120` graph automorphisms. -/
theorem card_aut_petersenGraph : Nat.card (petersenGraph ≃g petersenGraph) = 120 := by
  rw [(Nat.card_congr petersenGraphAutMulEquiv.toEquiv).symm, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  decide

end LineOddPetersen

/-! ### 4. Sharpness at the Middle Layer `|V| = 2 * k` -/

section Sharpness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `Fintype.card V = 2 * k`, set complementation `s ↦ sᶜ` defines a graph automorphism of
`kneserGraph V k`. -/
def kneserGraphComplIsoSelf {k : ℕ} (hcard : Fintype.card V = 2 * k) :
    kneserGraph V k ≃g kneserGraph V k where
  toFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]; omega⟩
  invFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv s := Subtype.ext (compl_compl s.1)
  map_rel_iff' {s t} := by
    change (⟨s.1ᶜ, _⟩ : {u : Finset V // u.card = k}) ≠ ⟨t.1ᶜ, _⟩ ∧ Disjoint s.1ᶜ t.1ᶜ ↔
      s ≠ t ∧ Disjoint s.1 t.1
    have hne_iff : (⟨s.1ᶜ, by rw [Finset.card_compl, s.2]; omega⟩ :
        {u : Finset V // u.card = k}) ≠ ⟨t.1ᶜ, by rw [Finset.card_compl, t.2]; omega⟩ ↔ s ≠ t :=
      not_congr ⟨fun h ↦ Subtype.ext (compl_injective (congrArg Subtype.val h)),
        fun h ↦ by subst h; rfl⟩
    refine and_congr hne_iff ?_
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty,
      ← Finset.compl_union, ← Finset.card_eq_zero, Finset.card_compl, ← Finset.card_eq_zero]
    have hui := Finset.card_union_add_card_inter s.1 t.1
    rw [s.2, t.2] at hui
    have huniv : (s.1 ∪ t.1).card ≤ Fintype.card V := Finset.card_le_univ _
    omega

@[simp]
theorem kneserGraphComplIsoSelf_apply_val {k : ℕ} (hcard : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) :
    (kneserGraphComplIsoSelf hcard s).1 = s.1ᶜ := by
  rfl

private lemma kneserGraph_compl_fin_four_two_ne_iso (π : Equiv.Perm (Fin 4)) :
    kneserGraphComplIsoSelf (V := Fin 4) (k := 2) (by decide) ≠ kneserGraphIso π 2 := by
  intro hEq
  let s₀₁ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let s₀₂ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 2}, by decide⟩
  have h₁ : ({0, 1}ᶜ : Finset (Fin 4)) = ({0, 1} : Finset (Fin 4)).map π.toEmbedding :=
    congrArg (fun f : kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2 ↦ (f s₀₁).1) hEq
  have h₂ : ({0, 2}ᶜ : Finset (Fin 4)) = ({0, 2} : Finset (Fin 4)).map π.toEmbedding :=
    congrArg (fun f : kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2 ↦ (f s₀₂).1) hEq
  have hmem₁ : π 0 ∈ ({2, 3} : Finset (Fin 4)) := by
    have hmem : π 0 ∈ ({0, 1} : Finset (Fin 4)).map π.toEmbedding :=
      Finset.mem_map_of_mem _ (by decide)
    have hc : ({0, 1}ᶜ : Finset (Fin 4)) = {2, 3} := by decide
    rwa [← h₁, hc] at hmem
  have hmem₂ : π 0 ∈ ({1, 3} : Finset (Fin 4)) := by
    have hmem : π 0 ∈ ({0, 2} : Finset (Fin 4)).map π.toEmbedding :=
      Finset.mem_map_of_mem _ (by decide)
    have hc : ({0, 2}ᶜ : Finset (Fin 4)) = {1, 3} := by decide
    rwa [← h₂, hc] at hmem
  have hπ0 : π 0 = 3 := by
    have hinter : π 0 ∈ ({2, 3} : Finset (Fin 4)) ∩ {1, 3} := Finset.mem_inter.mpr ⟨hmem₁, hmem₂⟩
    have heq3 : ({2, 3} : Finset (Fin 4)) ∩ {1, 3} = {3} := by decide
    exact Finset.mem_singleton.mp (heq3 ▸ hinter)
  let s₀₃ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 3}, by decide⟩
  have h₃ : ({0, 3}ᶜ : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)).map π.toEmbedding :=
    congrArg (fun f : kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2 ↦ (f s₀₃).1) hEq
  have hmem₃ : π 0 ∈ ({1, 2} : Finset (Fin 4)) := by
    have hmem : π 0 ∈ ({0, 3} : Finset (Fin 4)).map π.toEmbedding :=
      Finset.mem_map_of_mem _ (by decide)
    have hc : ({0, 3}ᶜ : Finset (Fin 4)) = {1, 2} := by decide
    rwa [← h₃, hc] at hmem
  rw [hπ0] at hmem₃
  exact absurd hmem₃ (by decide)

/-- Sharpness of `2 * k < Fintype.card V`: at `(n, k) = (4, 2)`, `kneserGraph (Fin 4) 2` has an
automorphism (`s ↦ sᶜ`) not induced by any permutation in `Equiv.Perm (Fin 4)`. -/
theorem exists_kneserGraph_aut_fin_four_two_not_induced :
    ∃ α : kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2,
      ∀ π : Equiv.Perm (Fin 4), α ≠ kneserGraphIso π 2 :=
  ⟨kneserGraphComplIsoSelf (by decide), kneserGraph_compl_fin_four_two_ne_iso⟩

/-- At `(n, k) = (4, 2)`, `Nat.card (kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2) = 48`,
strictly larger than `Nat.card (Equiv.Perm (Fin 4)) = 24`. -/
theorem card_aut_kneserGraph_fin_four_two :
    Nat.card (kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2) = 48 ∧
      Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  have hperm : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨?_, hperm⟩
  let complAutEquiv : (kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2) ≃
      (johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2) :=
    { toFun := fun α ↦
        { toEquiv := α.toEquiv
          map_rel_iff' := fun {s t} ↦ by
            change (johnsonGraph (Fin 4) 2).Adj (α s) (α t) ↔
              (johnsonGraph (Fin 4) 2).Adj s t
            rw [← compl_kneserGraph_two, compl_adj, compl_adj, α.injective.ne_iff, α.map_adj_iff] }
      invFun := fun β ↦
        { toEquiv := β.toEquiv
          map_rel_iff' := fun {s t} ↦ by
            have h1 : (johnsonGraph (Fin 4) 2).Adj (β s) (β t) ↔
                (johnsonGraph (Fin 4) 2).Adj s t := @RelIso.map_rel_iff' _ _ _ _ β s t
            have h2 : (kneserGraph (Fin 4) 2)ᶜ.Adj (β s) (β t) ↔
                (kneserGraph (Fin 4) 2)ᶜ.Adj s t := by rwa [compl_kneserGraph_two]
            rw [compl_adj, compl_adj, β.injective.ne_iff] at h2
            change (kneserGraph (Fin 4) 2).Adj (β s) (β t) ↔ (kneserGraph (Fin 4) 2).Adj s t
            by_cases hst : s = t
            · subst hst; simp
            · exact not_iff_not.mp ⟨fun hn ↦ (h2.mp ⟨hst, hn⟩).2,
                fun hn ↦ (h2.mpr ⟨hst, hn⟩).2⟩ }
      left_inv := fun _ ↦ RelIso.ext fun _ ↦ rfl
      right_inv := fun _ ↦ RelIso.ext fun _ ↦ rfl }
  let c4 : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 :=
    johnsonGraphComplIsoSelf (by decide)
  have hdisj : ∀ π₁ π₂ : Equiv.Perm (Fin 4),
      johnsonGraphIso π₁ 2 ≠ (johnsonGraphIso π₂ 2).trans c4 := by
    intro π₁ π₂ heq
    apply kneserGraph_compl_fin_four_two_ne_iso (π₂.symm.trans π₁)
    apply RelIso.ext
    intro s
    apply Subtype.ext
    have hj := congrArg (fun f : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦
      (f ((johnsonGraphIso π₂.symm 2) s)).1) heq
    have hmap : ((johnsonGraphIso π₂ 2) ((johnsonGraphIso π₂.symm 2) s)).1 = s.1 := by
      ext y
      simp [johnsonGraphIso_apply_val]
    have hrhs : (((johnsonGraphIso π₂ 2).trans c4) ((johnsonGraphIso π₂.symm 2) s)).1 = s.1ᶜ := by
      change (c4 ((johnsonGraphIso π₂ 2) ((johnsonGraphIso π₂.symm 2) s))).1 = s.1ᶜ
      rw [johnsonGraphComplIsoSelf_apply_val, hmap]
    have hlhs : ((johnsonGraphIso π₁ 2) ((johnsonGraphIso π₂.symm 2) s)).1 =
        (kneserGraphIso (π₂.symm.trans π₁) 2 s).1 := by
      ext y
      simp only [johnsonGraphIso_apply_val, kneserGraphIso_apply_val, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨π₂.symm b, ⟨b, hb, rfl⟩, rfl⟩
    exact hrhs.symm.trans (hj.symm.trans hlhs)
  let f : Equiv.Perm (Fin 4) ⊕ Equiv.Perm (Fin 4) →
      (johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2)
    | Sum.inl π => johnsonGraphIso π 2
    | Sum.inr π => (johnsonGraphIso π 2).trans c4
  have hinj : Function.Injective f := by
    rintro (π₁ | π₁) (π₂ | π₂) h
    · exact congrArg Sum.inl (johnsonGraphIso_injective (k := 2) (by decide) (by decide) h)
    · exact False.elim (hdisj π₁ π₂ h)
    · exact False.elim (hdisj π₂ π₁ h.symm)
    · refine congrArg Sum.inr (johnsonGraphIso_injective (k := 2) (by decide) (by decide) ?_)
      apply RelIso.ext
      intro s
      apply Subtype.ext
      have hc := congrArg (fun g : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦
        (c4 (g s)).1) h
      simpa [f, c4, compl_compl] using hc
  have hsurj : Function.Surjective f := fun α ↦ by
    rcases johnsonGraph_aut_classification (by decide) (by decide) α with
      ⟨π, rfl⟩ | ⟨_, π, rfl⟩
    · exact ⟨Sum.inl π, rfl⟩
    · exact ⟨Sum.inr π, rfl⟩
  let totEquiv : Equiv.Perm (Fin 4) ⊕ Equiv.Perm (Fin 4) ≃
      (kneserGraph (Fin 4) 2 ≃g kneserGraph (Fin 4) 2) :=
    (Equiv.ofBijective f ⟨hinj, hsurj⟩).trans complAutEquiv.symm
  rw [(Nat.card_congr totEquiv).symm, Nat.card_sum, hperm]

end Sharpness

end SimpleGraph
