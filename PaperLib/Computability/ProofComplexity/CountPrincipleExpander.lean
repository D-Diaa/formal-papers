module

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace

import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded-Degree Simple Expander Multigraphs

This module transforms the `120`-regular expander multigraph `Cslib.RotationMap.expander` into a
connected simple multigraph of vertex degree in `{1, 2, 3}` (no self-loops, no parallel edges) with
linear minimum balanced cut (`minBalancedCut ≥ k / 1000000000`).

All definitions and results are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProofComplexity.exists_deg3_expander`: for every `k ≥ 2`, constructs a connected simple
  multigraph on `2 ≤ V ≤ 120 * k` vertices and `E ≤ 240 * k` edges with degrees in `{1, 2, 3}` and
  `minBalancedCut ≥ k / 1000000000`.

## References

* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155(1), 2002, pp. 157–187.
* S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bulletin of the
  American Mathematical Society 43(4), 2006, pp. 439–561.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib Finset

section Deg3Expander

/-- On a path `Fin d`, if some index satisfies `P` and some index fails `P`, then there exists an
adjacent crossing `r` with `P r ↔ ¬ P (r + 1)`. -/
private theorem exists_path_crossing {d : ℕ} (P : Fin d → Prop)
    (h1 : ∃ i, P i) (h2 : ∃ j, ¬ P j) :
    ∃ r : Fin (d - 1),
      (P ⟨r.1, by omega⟩ ↔ ¬ P ⟨r.1 + 1, by omega⟩) := by
  classical
  by_contra hno
  push Not at hno
  have hd0 : 0 < d := by
    obtain ⟨i, _⟩ := h1
    have hi : i.1 < d := i.2
    omega
  have hall : ∀ k : Fin d, P k ↔ P ⟨0, hd0⟩ := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hr := hno ⟨k, by omega⟩
      have hstep : P ⟨k, by omega⟩ ↔ P ⟨k + 1, hk⟩ := by tauto
      exact hstep.symm.trans (ih (by omega))
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact hj ((hall j).2 ((hall i).1 hi))

/-- Vertex type of the path-cloud subdivision of a `120`-regular `RotationMap` on `Fin k`. -/
private abbrev SubdivV {k : ℕ} (G : RotationMap (Fin k) (Fin 120)) : Type :=
  Σ v : Fin k, Fin #(Multigraph.incidence G.edgeEnds v)

/-- Edge type of the path-cloud subdivision of `G`: non-loop edges of `G` plus path edges. -/
private abbrev SubdivE {k : ℕ} (G : RotationMap (Fin k) (Fin 120)) : Type :=
  { e : G.edges // ¬ (G.edgeEnds e).IsDiag } ⊕
    (Σ v : Fin k, Fin (#(Multigraph.incidence G.edgeEnds v) - 1))

/-- Canonical numbering of incident edges at `v`. -/
private noncomputable def subdivPort {k : ℕ} (G : RotationMap (Fin k) (Fin 120)) (v : Fin k) :
    Fin #(Multigraph.incidence G.edgeEnds v) ≃ Multigraph.incidence G.edgeEnds v :=
  ((Multigraph.incidence G.edgeEnds v).equivFin).symm

/-- Endpoint map of the path-cloud subdivision of `G`. -/
private noncomputable def subdivEnds {k : ℕ} (G : RotationMap (Fin k) (Fin 120)) :
    SubdivE G → Sym2 (SubdivV G)
  | Sum.inl ⟨e, hne⟩ =>
    let p := Quot.out (G.edgeEnds e)
    have hp : G.edgeEnds e = s(p.1, p.2) := (Quot.out_eq (G.edgeEnds e)).symm
    have hab : p.1 ≠ p.2 := by
      intro h; apply hne; rw [hp, h]; exact Sym2.mk_isDiag_iff.2 rfl
    have h1 : e ∈ Multigraph.incidence G.edgeEnds p.1 :=
      (Multigraph.mem_incidence_of_ends_eq hp).2 ⟨Or.inl rfl, hab⟩
    have h2 : e ∈ Multigraph.incidence G.edgeEnds p.2 :=
      (Multigraph.mem_incidence_of_ends_eq hp).2 ⟨Or.inr rfl, hab⟩
    s(⟨p.1, (subdivPort G p.1).symm ⟨e, h1⟩⟩, ⟨p.2, (subdivPort G p.2).symm ⟨e, h2⟩⟩)
  | Sum.inr ⟨v, r⟩ =>
    s(⟨v, ⟨r.1, by have := r.2; omega⟩⟩, ⟨v, ⟨r.1 + 1, by have := r.2; omega⟩⟩)

private theorem subdivEnds_inl {k : ℕ} (G : RotationMap (Fin k) (Fin 120))
    (e : G.edges) (hne : ¬ (G.edgeEnds e).IsDiag) (a b : Fin k)
    (hab : G.edgeEnds e = s(a, b)) :
    ∃ (ha : e ∈ Multigraph.incidence G.edgeEnds a) (hb : e ∈ Multigraph.incidence G.edgeEnds b),
      subdivEnds G (Sum.inl ⟨e, hne⟩) =
        s(⟨a, (subdivPort G a).symm ⟨e, ha⟩⟩, ⟨b, (subdivPort G b).symm ⟨e, hb⟩⟩) := by
  let p := Quot.out (G.edgeEnds e)
  have hp : G.edgeEnds e = s(p.1, p.2) := (Quot.out_eq (G.edgeEnds e)).symm
  have hpab : p.1 ≠ p.2 := by
    intro h; apply hne; rw [hp, h]; exact Sym2.mk_isDiag_iff.2 rfl
  have h1 : e ∈ Multigraph.incidence G.edgeEnds p.1 :=
    (Multigraph.mem_incidence_of_ends_eq hp).2 ⟨Or.inl rfl, hpab⟩
  have h2 : e ∈ Multigraph.incidence G.edgeEnds p.2 :=
    (Multigraph.mem_incidence_of_ends_eq hp).2 ⟨Or.inr rfl, hpab⟩
  have heq : s(p.1, p.2) = s(a, b) := hp.symm.trans hab
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2, rfl⟩
  · exact ⟨h2, h1, by dsimp only [subdivEnds]; exact Sym2.eq_swap⟩

private theorem subdivEnds_no_diag {k : ℕ} (G : RotationMap (Fin k) (Fin 120))
    (e : SubdivE G) : ¬ (subdivEnds G e).IsDiag := by
  rcases e with ⟨e, hne⟩ | ⟨v, r⟩
  · intro h
    let p := Quot.out (G.edgeEnds e)
    have hp : G.edgeEnds e = s(p.1, p.2) := (Quot.out_eq (G.edgeEnds e)).symm
    have hab : p.1 ≠ p.2 := by
      intro heq; apply hne; rw [hp, heq]; exact Sym2.mk_isDiag_iff.2 rfl
    dsimp only [subdivEnds] at h
    rw [Sym2.mk_isDiag_iff] at h
    exact hab (congrArg Sigma.fst h)
  · intro h
    dsimp only [subdivEnds] at h
    rw [Sym2.mk_isDiag_iff] at h
    have h2 := congrArg (fun x : SubdivV G => x.2.1) h
    dsimp only at h2
    omega

private theorem subdivEnds_injective {k : ℕ} (G : RotationMap (Fin k) (Fin 120)) :
    Function.Injective (subdivEnds G) := by
  rintro (⟨e₁, hne₁⟩ | ⟨v₁, r₁⟩) (⟨e₂, hne₂⟩ | ⟨v₂, r₂⟩) h
  · dsimp only [subdivEnds] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hval := congrArg (fun x : SubdivV G => (subdivPort G x.1 x.2).1) h1
      simp only [Equiv.apply_symm_apply] at hval
      exact congrArg Sum.inl (Subtype.ext hval)
    · have hval := congrArg (fun x : SubdivV G => (subdivPort G x.1 x.2).1) h1
      simp only [Equiv.apply_symm_apply] at hval
      exact congrArg Sum.inl (Subtype.ext hval)
  · exfalso
    let p := Quot.out (G.edgeEnds e₁)
    have hp : G.edgeEnds e₁ = s(p.1, p.2) := (Quot.out_eq (G.edgeEnds e₁)).symm
    have hab : p.1 ≠ p.2 := by
      intro he; apply hne₁; rw [hp, he]; exact Sym2.mk_isDiag_iff.2 rfl
    dsimp only [subdivEnds] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm)
    · exact hab ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm)
  · exfalso
    let p := Quot.out (G.edgeEnds e₂)
    have hp : G.edgeEnds e₂ = s(p.1, p.2) := (Quot.out_eq (G.edgeEnds e₂)).symm
    have hab : p.1 ≠ p.2 := by
      intro he; apply hne₂; rw [hp, he]; exact Sym2.mk_isDiag_iff.2 rfl
    dsimp only [subdivEnds] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))
    · exact hab ((congrArg Sigma.fst h2).symm.trans (congrArg Sigma.fst h1))
  · dsimp only [subdivEnds] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hv : v₁ = v₂ := congrArg Sigma.fst h1
      subst hv
      have hr : r₁.1 = r₂.1 := congrArg (fun x : SubdivV G => x.2.1) h1
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hr)))
    · have hv : v₁ = v₂ := congrArg Sigma.fst h1
      subst hv
      have hr1 : r₁.1 = r₂.1 + 1 := congrArg (fun x : SubdivV G => x.2.1) h1
      have hr2 : r₁.1 + 1 = r₂.1 := congrArg (fun x : SubdivV G => x.2.1) h2
      omega

private theorem subdivEnds_deg_bounds {k : ℕ} (G : RotationMap (Fin k) (Fin 120))
    (w : SubdivV G) :
    1 ≤ #(Multigraph.incidence (subdivEnds G) w) ∧
      #(Multigraph.incidence (subdivEnds G) w) ≤ 3 := by
  classical
  rcases w with ⟨v, r⟩
  let eExt : G.edges := (subdivPort G v r).1
  have heExt_mem : eExt ∈ Multigraph.incidence G.edgeEnds v := (subdivPort G v r).2
  have heExt_nd : ¬ (G.edgeEnds eExt).IsDiag := (Multigraph.mem_incidence.1 heExt_mem).2
  have hmem_ext : Sum.inl ⟨eExt, heExt_nd⟩ ∈ Multigraph.incidence (subdivEnds G) ⟨v, r⟩ := by
    rw [Multigraph.mem_incidence]
    refine ⟨?_, subdivEnds_no_diag G (Sum.inl ⟨eExt, heExt_nd⟩)⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, G.edgeEnds eExt = s(a, b) := by
      obtain ⟨a, b⟩ := G.edgeEnds eExt; exact ⟨a, b, rfl⟩
    obtain ⟨ha, hb, hend⟩ := subdivEnds_inl G eExt heExt_nd a b hab
    rw [hend, Sym2.mem_iff]
    rcases (Multigraph.mem_incidence_of_ends_eq hab).1 heExt_mem with ⟨hva | hvb, _⟩
    · left; subst hva; exact Sigma.ext rfl (heq_of_eq (by
        apply (subdivPort G v).injective; apply Subtype.ext; simp [eExt]))
    · right; subst hvb; exact Sigma.ext rfl (heq_of_eq (by
        apply (subdivPort G v).injective; apply Subtype.ext; simp [eExt]))
  refine ⟨Finset.one_le_card.2 ⟨_, hmem_ext⟩, ?_⟩
  let S3 : Finset (SubdivE G) :=
    ({Sum.inl ⟨eExt, heExt_nd⟩} : Finset (SubdivE G)) ∪
    (if hr : 0 < r.1 then {Sum.inr ⟨v, ⟨r.1 - 1, by have := r.2; omega⟩⟩} else ∅) ∪
    (if hr : r.1 + 1 < #(Multigraph.incidence G.edgeEnds v) then
      {Sum.inr ⟨v, ⟨r.1, by omega⟩⟩} else ∅)
  have hsub : Multigraph.incidence (subdivEnds G) ⟨v, r⟩ ⊆ S3 := by
    rintro (⟨e, hne⟩ | ⟨u, t⟩) hm
    · rw [Multigraph.mem_incidence] at hm
      have heq : e = eExt := by
        simp only [subdivEnds, Sym2.mem_iff] at hm
        rcases hm.1 with h1 | h1
        · have := congrArg (fun x : SubdivV G => (subdivPort G x.1 x.2).1) h1
          simpa [eExt] using this.symm
        · have := congrArg (fun x : SubdivV G => (subdivPort G x.1 x.2).1) h1
          simpa [eExt] using this.symm
      subst heq
      simp [S3]
    · rw [Multigraph.mem_incidence] at hm
      simp only [subdivEnds, Sym2.mem_iff] at hm
      rcases hm.1 with h1 | h1
      · have hvu : v = u := congrArg Sigma.fst h1
        subst hvu
        have ht' : r.1 = t.1 := congrArg (fun x : SubdivV G => x.2.1) h1
        have hrlt : r.1 + 1 < #(Multigraph.incidence G.edgeEnds v) := by have := t.2; omega
        simp only [S3, mem_union, hrlt, ↓reduceDIte, mem_singleton]
        right; exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ht'.symm)))
      · have hvu : v = u := congrArg Sigma.fst h1
        subst hvu
        have ht' : r.1 = t.1 + 1 := congrArg (fun x : SubdivV G => x.2.1) h1
        have hrpos : 0 < r.1 := by omega
        simp only [S3, mem_union, hrpos, ↓reduceDIte, mem_singleton]
        left; right
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
  refine (card_le_card hsub).trans ?_
  have h1 : #(if hr : 0 < r.1 then
      ({Sum.inr ⟨v, ⟨r.1 - 1, by have := r.2; omega⟩⟩} : Finset (SubdivE G)) else ∅) ≤ 1 := by
    split_ifs <;> simp
  have h2 : #(if hr : r.1 + 1 < #(Multigraph.incidence G.edgeEnds v) then
      ({Sum.inr ⟨v, ⟨r.1, by omega⟩⟩} : Finset (SubdivE G)) else ∅) ≤ 1 := by
    split_ifs <;> simp
  have hu := card_union_le (({Sum.inl ⟨eExt, heExt_nd⟩} : Finset (SubdivE G)) ∪
    (if hr : 0 < r.1 then {Sum.inr ⟨v, ⟨r.1 - 1, by have := r.2; omega⟩⟩} else ∅))
    (if hr : r.1 + 1 < #(Multigraph.incidence G.edgeEnds v) then
      {Sum.inr ⟨v, ⟨r.1, by omega⟩⟩} else ∅)
  have hu2 := card_union_le ({Sum.inl ⟨eExt, heExt_nd⟩} : Finset (SubdivE G))
    (if hr : 0 < r.1 then {Sum.inr ⟨v, ⟨r.1 - 1, by have := r.2; omega⟩⟩} else ∅)
  rw [card_singleton] at hu2
  dsimp only [S3]
  omega

private theorem subdivEnds_connected {k : ℕ} (hk : 2 ≤ k)
    (G : RotationMap (Fin k) (Fin 120))
    (hGconn : (Multigraph.toSimpleGraph G.edgeEnds).Connected)
    (hinc_pos : ∀ v : Fin k, 1 ≤ #(Multigraph.incidence G.edgeEnds v)) :
    (Multigraph.toSimpleGraph (subdivEnds G)).Connected := by
  classical
  have : NeZero k := ⟨by omega⟩
  rw [Multigraph.connected_toSimpleGraph_iff]
  refine ⟨⟨⟨0, ⟨0, hinc_pos 0⟩⟩⟩, fun S hSne hSu => ?_⟩
  by_cases hsplit : ∃ v : Fin k,
      (∃ r, (⟨v, r⟩ : SubdivV G) ∈ S) ∧ (∃ r, (⟨v, r⟩ : SubdivV G) ∉ S)
  · obtain ⟨v, h1, h2⟩ := hsplit
    obtain ⟨r, hr⟩ := exists_path_crossing
      (fun i : Fin #(Multigraph.incidence G.edgeEnds v) => (⟨v, i⟩ : SubdivV G) ∈ S) h1 h2
    have hend : subdivEnds G (Sum.inr ⟨v, r⟩) =
        s(⟨v, ⟨r.1, by have := r.2; omega⟩⟩, ⟨v, ⟨r.1 + 1, by have := r.2; omega⟩⟩) := rfl
    refine ⟨Sum.inr ⟨v, r⟩, (Multigraph.mem_edgeCut_of_ends_eq hend).2 ?_⟩
    simpa using hr
  · push Not at hsplit
    let A : Finset (Fin k) := univ.filter fun v => ∀ r, (⟨v, r⟩ : SubdivV G) ∈ S
    have hA_ne : A.Nonempty := by
      obtain ⟨⟨v, r⟩, hvr⟩ := hSne
      exact ⟨v, mem_filter.2 ⟨mem_univ _, fun r' => hsplit v ⟨r, hvr⟩ r'⟩⟩
    have hA_nu : A ≠ univ := by
      intro hAu
      apply hSu
      ext ⟨v, r⟩
      have hv : v ∈ A := hAu ▸ mem_univ v
      simp [(mem_filter.1 hv).2 r]
    obtain ⟨e, he⟩ :=
      ((Multigraph.connected_toSimpleGraph_iff G.edgeEnds).1 hGconn).2 A hA_ne hA_nu
    obtain ⟨a, ha, b, hb, hab⟩ := Multigraph.mem_edgeCut.1 he
    have hne_ab : a ≠ b := fun h => mem_compl.1 hb (h ▸ ha)
    have hnd : ¬ (G.edgeEnds e).IsDiag := by rw [hab]; exact Sym2.mk_isDiag_iff.not.2 hne_ab
    obtain ⟨ha', hb', hend⟩ := subdivEnds_inl G e hnd a b hab
    refine ⟨Sum.inl ⟨e, hnd⟩, (Multigraph.mem_edgeCut_of_ends_eq hend).2 ?_⟩
    have haS : (⟨a, (subdivPort G a).symm ⟨e, ha'⟩⟩ : SubdivV G) ∈ S := (mem_filter.1 ha).2 _
    have hbS : (⟨b, (subdivPort G b).symm ⟨e, hb'⟩⟩ : SubdivV G) ∉ S := by
      intro hmem
      apply mem_compl.1 hb
      exact mem_filter.2 ⟨mem_univ _, fun r' => hsplit b ⟨_, hmem⟩ r'⟩
    tauto

private theorem subdivEnds_cut_from_monochromatic {k : ℕ}
    (G : RotationMap (Fin k) (Fin 120))
    (hinc_pos : ∀ v : Fin k, 1 ≤ #(Multigraph.incidence G.edgeEnds v))
    (hinc_le : ∀ v : Fin k, #(Multigraph.incidence G.edgeEnds v) ≤ 120)
    (S : Finset (SubdivV G))
    (A B C : Finset (Fin k))
    (hA : A = univ.filter fun v => ∀ r, (⟨v, r⟩ : SubdivV G) ∈ S)
    (hB : B = univ.filter fun v => ∀ r, (⟨v, r⟩ : SubdivV G) ∉ S)
    (hC : C = (A ∪ B)ᶜ) :
    #(Multigraph.edgeCut G.edgeEnds A) ≤
      #(Multigraph.edgeCut (subdivEnds G) S) + 120 * #C := by
  classical
  let cutAB : Finset G.edges := (Multigraph.edgeCut G.edgeEnds A).filter fun e =>
    ∃ a ∈ A, ∃ b ∈ B, G.edgeEnds e = s(a, b)
  let cutAC : Finset G.edges := (Multigraph.edgeCut G.edgeEnds A).filter fun e =>
    ∃ c ∈ C, e ∈ Multigraph.incidence G.edgeEnds c
  have hcut_sub : Multigraph.edgeCut G.edgeEnds A ⊆ cutAB ∪ cutAC := by
    intro e he
    obtain ⟨a, ha, w, hw, haw⟩ := Multigraph.mem_edgeCut.1 he
    by_cases hwB : w ∈ B
    · exact mem_union_left _ (mem_filter.2 ⟨he, a, ha, w, hwB, haw⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨he, w, ?_, ?_⟩)
      · rw [hC]; exact mem_compl.2 (by simp [mem_compl.1 hw, hwB])
      · exact (Multigraph.mem_incidence_of_ends_eq haw).2
          ⟨Or.inr rfl, fun h => mem_compl.1 hw (h ▸ ha)⟩
  have hAC_le : #cutAC ≤ 120 * #C := by
    have hsub : cutAC ⊆ C.biUnion (Multigraph.incidence G.edgeEnds) := fun e he => by
      obtain ⟨c, hc, hce⟩ := (mem_filter.1 he).2
      exact mem_biUnion.2 ⟨c, hc, hce⟩
    calc #cutAC ≤ #(C.biUnion (Multigraph.incidence G.edgeEnds)) := card_le_card hsub
      _ ≤ ∑ c ∈ C, #(Multigraph.incidence G.edgeEnds c) := card_biUnion_le
      _ ≤ ∑ _ ∈ C, 120 := sum_le_sum fun c _ => hinc_le c
      _ = 120 * #C := by rw [sum_const, smul_eq_mul, mul_comm]
  have hAB_le : #cutAB ≤ #(Multigraph.edgeCut (subdivEnds G) S) := by
    have hnd_AB : ∀ e ∈ cutAB, ¬ (G.edgeEnds e).IsDiag := fun e he => by
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_filter.1 he).2
      have hne : a ≠ b := fun h => by
        subst h
        rw [hA] at ha; rw [hB] at hb
        exact (mem_filter.1 hb).2 ⟨0, hinc_pos a⟩ ((mem_filter.1 ha).2 ⟨0, hinc_pos a⟩)
      rw [hab]; exact Sym2.mk_isDiag_iff.not.2 hne
    have hmem_AB : ∀ e (he : e ∈ cutAB),
        Sum.inl ⟨e, hnd_AB e he⟩ ∈ Multigraph.edgeCut (subdivEnds G) S := by
      intro e he
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_filter.1 he).2
      obtain ⟨ha', hb', hend⟩ := subdivEnds_inl G e (hnd_AB e he) a b hab
      rw [Multigraph.mem_edgeCut_of_ends_eq hend]
      rw [hA] at ha; rw [hB] at hb
      have haS : (⟨a, (subdivPort G a).symm ⟨e, ha'⟩⟩ : SubdivV G) ∈ S := (mem_filter.1 ha).2 _
      have hbS : (⟨b, (subdivPort G b).symm ⟨e, hb'⟩⟩ : SubdivV G) ∉ S := (mem_filter.1 hb).2 _
      tauto
    have hinj_AB : Function.Injective (fun e : {x // x ∈ cutAB} =>
        (Sum.inl ⟨e.1, hnd_AB e.1 e.2⟩ : SubdivE G)) := by
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
      dsimp only at heq
      have hsub : (⟨e₁, hnd_AB e₁ h₁⟩ : { e : G.edges // ¬ (G.edgeEnds e).IsDiag }) =
          ⟨e₂, hnd_AB e₂ h₂⟩ := Sum.inl.inj heq
      have he : e₁ = e₂ := congrArg (fun x : { e : G.edges // ¬ (G.edgeEnds e).IsDiag } => x.1) hsub
      exact Subtype.ext he
    let imgAB : Finset (SubdivE G) :=
      cutAB.attach.map ⟨fun e => Sum.inl ⟨e.1, hnd_AB e.1 e.2⟩, hinj_AB⟩
    have hsub_AB : imgAB ⊆ Multigraph.edgeCut (subdivEnds G) S := by
      intro e he
      obtain ⟨x, _, rfl⟩ := mem_map.1 he
      exact hmem_AB x.1 x.2
    calc #cutAB = #cutAB.attach := card_attach.symm
      _ = #imgAB := (card_map _).symm
      _ ≤ #(Multigraph.edgeCut (subdivEnds G) S) := card_le_card hsub_AB
  calc #(Multigraph.edgeCut G.edgeEnds A) ≤ #(cutAB ∪ cutAC) := card_le_card hcut_sub
    _ ≤ #cutAB + #cutAC := card_union_le _ _
    _ ≤ #(Multigraph.edgeCut (subdivEnds G) S) + 120 * #C := Nat.add_le_add hAB_le hAC_le

private theorem subdivEnds_split_clouds_le_cut {k : ℕ}
    (G : RotationMap (Fin k) (Fin 120))
    (S : Finset (SubdivV G))
    (A B C : Finset (Fin k))
    (hA : A = univ.filter fun v => ∀ r, (⟨v, r⟩ : SubdivV G) ∈ S)
    (hB : B = univ.filter fun v => ∀ r, (⟨v, r⟩ : SubdivV G) ∉ S)
    (hC : C = (A ∪ B)ᶜ) :
    #C ≤ #(Multigraph.edgeCut (subdivEnds G) S) := by
  classical
  have hsplitC : ∀ v ∈ C, ∃ r : Fin (#(Multigraph.incidence G.edgeEnds v) - 1),
      Sum.inr ⟨v, r⟩ ∈ Multigraph.edgeCut (subdivEnds G) S := by
    intro v hv
    have hnotAB : v ∉ A ∧ v ∉ B := by simpa [hC] using hv
    have h1 : ∃ r, (⟨v, r⟩ : SubdivV G) ∈ S := by
      by_contra h; push Not at h; exact hnotAB.2 (by rw [hB]; exact mem_filter.2 ⟨mem_univ _, h⟩)
    have h2 : ∃ r, (⟨v, r⟩ : SubdivV G) ∉ S := by
      by_contra h; push Not at h; exact hnotAB.1 (by rw [hA]; exact mem_filter.2 ⟨mem_univ _, h⟩)
    obtain ⟨r, hr⟩ := exists_path_crossing
      (fun i : Fin #(Multigraph.incidence G.edgeEnds v) => (⟨v, i⟩ : SubdivV G) ∈ S) h1 h2
    have hend : subdivEnds G (Sum.inr ⟨v, r⟩) =
        s(⟨v, ⟨r.1, by have := r.2; omega⟩⟩, ⟨v, ⟨r.1 + 1, by have := r.2; omega⟩⟩) := rfl
    exact ⟨r, (Multigraph.mem_edgeCut_of_ends_eq hend).2 (by simpa using hr)⟩
  choose f hf using hsplitC
  have hinjC : Function.Injective (fun v : {x // x ∈ C} =>
      (Sum.inr ⟨v.1, f v.1 v.2⟩ : SubdivE G)) := by
    rintro ⟨v₁, _⟩ ⟨v₂, _⟩ heq
    dsimp only at heq
    exact Subtype.ext (congrArg Sigma.fst (Sum.inr.inj heq))
  let imgC : Finset (SubdivE G) := C.attach.map ⟨fun v => Sum.inr ⟨v.1, f v.1 v.2⟩, hinjC⟩
  have hsubC : imgC ⊆ Multigraph.edgeCut (subdivEnds G) S := by
    intro e he
    obtain ⟨v, _, rfl⟩ := mem_map.1 he
    exact hf v.1 v.2
  calc #C = #C.attach := card_attach.symm
    _ = #imgC := (card_map _).symm
    _ ≤ #(Multigraph.edgeCut (subdivEnds G) S) := card_le_card hsubC

private theorem subdivEnds_minBalancedCut {k : ℕ} (hk : 2 ≤ k)
    (G : RotationMap (Fin k) (Fin 120))
    (hh : (1 : ℝ) / 6000 ≤ G.edgeExpansion)
    (hinc_pos : ∀ v : Fin k, 1 ≤ #(Multigraph.incidence G.edgeEnds v))
    (hinc_le : ∀ v : Fin k, #(Multigraph.incidence G.edgeEnds v) ≤ 120)
    (hcardV_lo : k ≤ Fintype.card (SubdivV G)) :
    (k : ℝ) / 1000000000 ≤ (Multigraph.minBalancedCut (subdivEnds G) : ℝ) := by
  classical
  have hV2 : 2 ≤ Fintype.card (SubdivV G) := le_trans hk hcardV_lo
  obtain ⟨S, hS1, hS2, hSeq⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut (subdivEnds G) hV2
  rw [← hSeq]
  let A : Finset (Fin k) := univ.filter fun v => ∀ r, (⟨v, r⟩ : SubdivV G) ∈ S
  let B : Finset (Fin k) := univ.filter fun v => ∀ r, (⟨v, r⟩ : SubdivV G) ∉ S
  let C : Finset (Fin k) := (A ∪ B)ᶜ
  have hC_cut := subdivEnds_split_clouds_le_cut G S A B C rfl rfl rfl
  by_cases hCbig : (k : ℝ) / 1000000000 ≤ (#C : ℝ)
  · exact hCbig.trans (by exact_mod_cast hC_cut)
  push Not at hCbig
  have hS_le : #S ≤ 120 * (#A + #C) := by
    have hsub : S ⊆ (A ∪ C).biUnion fun v => univ.map ⟨fun r => (⟨v, r⟩ : SubdivV G),
        fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
      intro ⟨v, r⟩ hvr
      refine mem_biUnion.2 ⟨v, ?_, mem_map.2 ⟨r, mem_univ _, rfl⟩⟩
      by_cases hvA : v ∈ A
      · exact mem_union_left _ hvA
      · refine mem_union_right _ (mem_compl.2 ?_)
        simp only [mem_union, hvA, false_or]
        intro hvB
        exact (mem_filter.1 hvB).2 r hvr
    calc #S ≤ #((A ∪ C).biUnion fun v => univ.map ⟨fun r => (⟨v, r⟩ : SubdivV G),
            fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩) := card_le_card hsub
      _ ≤ ∑ v ∈ A ∪ C, #(Multigraph.incidence G.edgeEnds v) :=
            card_biUnion_le.trans (sum_le_sum fun v _ => by rw [card_map, card_univ,
              Fintype.card_fin])
      _ ≤ ∑ _ ∈ A ∪ C, 120 := sum_le_sum fun v _ => hinc_le v
      _ = #(A ∪ C) * 120 := by rw [sum_const, smul_eq_mul]
      _ ≤ (#A + #C) * 120 := Nat.mul_le_mul_right 120 (card_union_le A C)
      _ = 120 * (#A + #C) := by ring
  have hSc_le : #Sᶜ ≤ 120 * (#B + #C) := by
    have hsub : Sᶜ ⊆ (B ∪ C).biUnion fun v => univ.map ⟨fun r => (⟨v, r⟩ : SubdivV G),
        fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
      intro ⟨v, r⟩ hvr
      have hnot : (⟨v, r⟩ : SubdivV G) ∉ S := mem_compl.1 hvr
      refine mem_biUnion.2 ⟨v, ?_, mem_map.2 ⟨r, mem_univ _, rfl⟩⟩
      by_cases hvB : v ∈ B
      · exact mem_union_left _ hvB
      · refine mem_union_right _ (mem_compl.2 ?_)
        simp only [mem_union, hvB, or_false]
        intro hvA
        exact hnot ((mem_filter.1 hvA).2 r)
    calc #Sᶜ ≤ #((B ∪ C).biUnion fun v => univ.map ⟨fun r => (⟨v, r⟩ : SubdivV G),
            fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩) := card_le_card hsub
      _ ≤ ∑ v ∈ B ∪ C, #(Multigraph.incidence G.edgeEnds v) :=
            card_biUnion_le.trans (sum_le_sum fun v _ => by rw [card_map, card_univ,
              Fintype.card_fin])
      _ ≤ ∑ _ ∈ B ∪ C, 120 := sum_le_sum fun v _ => hinc_le v
      _ = #(B ∪ C) * 120 := by rw [sum_const, smul_eq_mul]
      _ ≤ (#B + #C) * 120 := Nat.mul_le_mul_right 120 (card_union_le B C)
      _ = 120 * (#B + #C) := by ring
  have hSc_ge : Fintype.card (SubdivV G) ≤ 3 * #Sᶜ := by
    have := card_add_card_compl S; omega
  have hA_lo : (k : ℝ) / 400 ≤ (#A : ℝ) := by
    have h1 : (k : ℝ) ≤ 3 * (#S : ℝ) := by exact_mod_cast hcardV_lo.trans hS1
    have h2 : (#S : ℝ) ≤ 120 * ((#A : ℝ) + (#C : ℝ)) := by exact_mod_cast hS_le
    linarith only [h1, h2, hCbig]
  have hB_lo : (k : ℝ) / 400 ≤ (#B : ℝ) := by
    have h1 : (k : ℝ) ≤ 3 * (#Sᶜ : ℝ) := by exact_mod_cast hcardV_lo.trans hSc_ge
    have h2 : (#Sᶜ : ℝ) ≤ 120 * ((#B : ℝ) + (#C : ℝ)) := by exact_mod_cast hSc_le
    linarith only [h1, h2, hCbig]
  have hAc_lo : (k : ℝ) / 400 ≤ (#Aᶜ : ℝ) := by
    have hBAc : B ⊆ Aᶜ := fun v hvB => mem_compl.2 fun hvA =>
      (mem_filter.1 hvB).2 ⟨0, hinc_pos v⟩ ((mem_filter.1 hvA).2 ⟨0, hinc_pos v⟩)
    have hle : (#B : ℝ) ≤ (#Aᶜ : ℝ) := by exact_mod_cast card_le_card hBAc
    linarith only [hB_lo, hle]
  have hh0 : (0 : ℝ) ≤ G.edgeExpansion := by linarith only [hh]
  have hk400 : (0 : ℝ) ≤ (k : ℝ) / 400 := by positivity
  have hcutG_A : (k : ℝ) / 2400000 ≤ (#(Multigraph.edgeCut G.edgeEnds A) : ℝ) := by
    rw [G.card_edgeCut_edgeEnds]
    rcases le_or_gt (2 * #A) k with hle | hgt
    · have hexp := G.edgeExpansion_mul_card_le (S := A) (by simpa using hle)
      calc (k : ℝ) / 2400000 = (1 / 6000 : ℝ) * ((k : ℝ) / 400) := by ring
        _ ≤ G.edgeExpansion * (#A : ℝ) := mul_le_mul hh hA_lo hk400 hh0
        _ ≤ (#(G.interedges A Aᶜ) : ℝ) := hexp
    · have hAc_le : 2 * #Aᶜ ≤ Fintype.card (Fin k) := by
        have := card_add_card_compl A; simp only [Fintype.card_fin] at this ⊢; omega
      have hexp := G.edgeExpansion_mul_card_le (S := Aᶜ) hAc_le
      rw [compl_compl, RotationMap.card_interedges_comm] at hexp
      calc (k : ℝ) / 2400000 = (1 / 6000 : ℝ) * ((k : ℝ) / 400) := by ring
        _ ≤ G.edgeExpansion * (#Aᶜ : ℝ) := mul_le_mul hh hAc_lo hk400 hh0
        _ ≤ (#(G.interedges A Aᶜ) : ℝ) := hexp
  have hcomb := subdivEnds_cut_from_monochromatic G hinc_pos hinc_le S A B C rfl rfl rfl
  have hcombR : (#(Multigraph.edgeCut G.edgeEnds A) : ℝ) ≤
      (#(Multigraph.edgeCut (subdivEnds G) S) : ℝ) + 120 * (#C : ℝ) := by exact_mod_cast hcomb
  linarith only [hcutG_A, hcombR, hCbig]

private theorem exists_deg3_of_expander {k : ℕ} (hk : 2 ≤ k)
    (G : RotationMap (Fin k) (Fin 120)) (hh : (1 : ℝ) / 6000 ≤ G.edgeExpansion) :
    ∃ (V E : ℕ) (ends : Fin E → Sym2 (Fin V)),
      2 ≤ V ∧ V ≤ 120 * k ∧ E ≤ 240 * k ∧
      (∀ e, ¬ (ends e).IsDiag) ∧
      Function.Injective ends ∧
      (∀ v, 1 ≤ #(Multigraph.incidence ends v) ∧ #(Multigraph.incidence ends v) ≤ 3) ∧
      (Multigraph.toSimpleGraph ends).Connected ∧
      (k : ℝ) / 1000000000 ≤ (Multigraph.minBalancedCut ends : ℝ) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have hGconn : (Multigraph.toSimpleGraph G.edgeEnds).Connected := by
    rw [G.toSimpleGraph_edgeEnds]
    exact G.connected_toSimpleGraph_of_edgeExpansion_pos (by linarith)
  have hinc_pos : ∀ v : Fin k, 1 ≤ #(Multigraph.incidence G.edgeEnds v) := fun v => by
    have hcut : (Multigraph.edgeCut G.edgeEnds ({v} : Finset (Fin k))).Nonempty := by
      refine ((Multigraph.connected_toSimpleGraph_iff G.edgeEnds).1 hGconn).2 {v}
        (singleton_nonempty v) fun h => ?_
      have hc : #({v} : Finset (Fin k)) = k := by rw [h, card_univ, Fintype.card_fin]
      rw [card_singleton] at hc
      omega
    rw [Multigraph.edgeCut_singleton] at hcut
    exact Finset.one_le_card.2 hcut
  have hinc_le : ∀ v : Fin k, #(Multigraph.incidence G.edgeEnds v) ≤ 120 := fun v =>
    G.card_incidence_edgeEnds_le v
  have hcardV_lo : k ≤ Fintype.card (SubdivV G) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc k = ∑ _ : Fin k, 1 := by simp
      _ ≤ ∑ v : Fin k, #(Multigraph.incidence G.edgeEnds v) := sum_le_sum fun v _ => hinc_pos v
  have hcardV_hi : Fintype.card (SubdivV G) ≤ 120 * k := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc ∑ v : Fin k, #(Multigraph.incidence G.edgeEnds v) ≤ ∑ _ : Fin k, 120 :=
          sum_le_sum fun v _ => hinc_le v
      _ = 120 * k := by simp [mul_comm]
  have hcardE_hi : Fintype.card (SubdivE G) ≤ 240 * k := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : Fintype.card { e : G.edges // ¬ (G.edgeEnds e).IsDiag } ≤ 120 * k := by
      calc Fintype.card { e : G.edges // ¬ (G.edgeEnds e).IsDiag }
          ≤ Fintype.card G.edges := Fintype.card_subtype_le _
        _ = #G.edges := Fintype.card_coe _
        _ ≤ k * 120 := by simpa using G.card_edges_le
        _ = 120 * k := by ring
    have h2 : ∑ v : Fin k, (#(Multigraph.incidence G.edgeEnds v) - 1) ≤ 120 * k := by
      calc ∑ v : Fin k, (#(Multigraph.incidence G.edgeEnds v) - 1) ≤ ∑ _ : Fin k, 120 :=
            sum_le_sum fun v _ => (Nat.sub_le _ _).trans (hinc_le v)
        _ = 120 * k := by simp [mul_comm]
    omega
  have hconn := subdivEnds_connected hk G hGconn hinc_pos
  have hcut_lb := subdivEnds_minBalancedCut hk G hh hinc_pos hinc_le hcardV_lo
  let eV : SubdivV G ≃ Fin (Fintype.card (SubdivV G)) := Fintype.equivFin (SubdivV G)
  let eE : SubdivE G ≃ Fin (Fintype.card (SubdivE G)) := Fintype.equivFin (SubdivE G)
  let ends : Fin (Fintype.card (SubdivE G)) → Sym2 (Fin (Fintype.card (SubdivV G))) :=
    fun e => (subdivEnds G (eE.symm e)).map eV
  have hdiag_t : ∀ e, ¬ (ends e).IsDiag := fun e h => by
    apply subdivEnds_no_diag G (eE.symm e)
    obtain ⟨a, b, hab⟩ : ∃ a b, subdivEnds G (eE.symm e) = s(a, b) := by
      obtain ⟨a, b⟩ := subdivEnds G (eE.symm e); exact ⟨a, b, rfl⟩
    have hmap : Sym2.map eV s(a, b) = s(eV a, eV b) := rfl
    simp only [ends, hab, hmap, Sym2.mk_isDiag_iff] at h ⊢
    exact eV.injective h
  have hinj_t : Function.Injective ends := fun e₁ e₂ h => by
    apply eE.symm.injective
    apply subdivEnds_injective G
    have hm := congrArg (Sym2.map eV.symm) h
    simpa [ends, Sym2.map_map] using hm
  have hinc_t : ∀ v : Fin (Fintype.card (SubdivV G)),
      #(Multigraph.incidence ends v) = #(Multigraph.incidence (subdivEnds G) (eV.symm v)) := by
    intro v
    refine card_equiv eE.symm fun e => ?_
    simp only [Multigraph.mem_incidence, ends]
    obtain ⟨a, b, hab⟩ : ∃ a b, subdivEnds G (eE.symm e) = s(a, b) := by
      obtain ⟨a, b⟩ := subdivEnds G (eE.symm e); exact ⟨a, b, rfl⟩
    have hmap : Sym2.map eV s(a, b) = s(eV a, eV b) := rfl
    simp only [hab, hmap, Sym2.mem_iff, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨Or.inl (eV.injective (by simpa using h1)), fun h => h2 (congrArg eV h)⟩
      · exact ⟨Or.inr (eV.injective (by simpa using h1)), fun h => h2 (congrArg eV h)⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨Or.inl (by rw [← h1, eV.apply_symm_apply]), fun h => h2 (eV.injective h)⟩
      · exact ⟨Or.inr (by rw [← h1, eV.apply_symm_apply]), fun h => h2 (eV.injective h)⟩
  have hcut_t : ∀ S : Finset (Fin (Fintype.card (SubdivV G))),
      #(Multigraph.edgeCut ends S) =
        #(Multigraph.edgeCut (subdivEnds G) (S.map eV.symm.toEmbedding)) := by
    intro S
    refine card_equiv eE.symm fun e => ?_
    simp only [Multigraph.mem_edgeCut, ends]
    obtain ⟨a, b, hab⟩ : ∃ a b, subdivEnds G (eE.symm e) = s(a, b) := by
      obtain ⟨a, b⟩ := subdivEnds G (eE.symm e); exact ⟨a, b, rfl⟩
    have hmap : Sym2.map eV s(a, b) = s(eV a, eV b) := rfl
    simp only [hab, hmap, Sym2.eq_iff, mem_compl, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, y, hy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨a, ⟨x, hx, by simp [← h1]⟩, b, fun ⟨z, hz, hza⟩ =>
          hy (by rw [← h2, ← hza, eV.apply_symm_apply]; exact hz), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, ⟨x, hx, by simp [← h2]⟩, a, fun ⟨z, hz, hza⟩ =>
          hy (by rw [← h1, ← hza, eV.apply_symm_apply]; exact hz), Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, ⟨u, hu, rfl⟩, y, hy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨u, hu, eV y, fun hmem => hy ⟨eV y, hmem, eV.symm_apply_apply y⟩, Or.inl ?_⟩
        exact ⟨by simp [h1], by simp [h2]⟩
      · refine ⟨u, hu, eV y, fun hmem => hy ⟨eV y, hmem, eV.symm_apply_apply y⟩, Or.inr ?_⟩
        exact ⟨by rw [h1], by rw [h2, eV.apply_symm_apply]⟩
  have hconn_t : (Multigraph.toSimpleGraph ends).Connected := by
    rw [Multigraph.connected_toSimpleGraph_iff]
    refine ⟨⟨eV ⟨0, ⟨0, hinc_pos 0⟩⟩⟩, fun S hSne hSu => ?_⟩
    rw [← Finset.card_pos, hcut_t, Finset.card_pos]
    refine ((Multigraph.connected_toSimpleGraph_iff (subdivEnds G)).1 hconn).2
      (S.map eV.symm.toEmbedding) (Finset.Nonempty.map hSne) fun h => hSu ?_
    ext x
    have hx : eV.symm x ∈ S.map eV.symm.toEmbedding := h ▸ mem_univ _
    obtain ⟨y, hy, hyx⟩ := mem_map.1 hx
    simpa [eV.symm.injective hyx] using hy
  have hmbc_t : Multigraph.minBalancedCut (subdivEnds G) ≤ Multigraph.minBalancedCut ends := by
    have hV2 : 2 ≤ Fintype.card (Fin (Fintype.card (SubdivV G))) := by
      rw [Fintype.card_fin]; exact le_trans hk hcardV_lo
    rw [Multigraph.le_minBalancedCut_iff _ hV2]
    intro S h1 h2
    rw [hcut_t]
    refine Multigraph.minBalancedCut_le_card_edgeCut (subdivEnds G) ?_ ?_
    · simpa using h1
    · simpa using h2
  refine ⟨Fintype.card (SubdivV G), Fintype.card (SubdivE G), ends, le_trans hk hcardV_lo,
    hcardV_hi, hcardE_hi, hdiag_t, hinj_t, fun v => by rw [hinc_t]; exact subdivEnds_deg_bounds G _,
    hconn_t, hcut_lb.trans (by exact_mod_cast hmbc_t)⟩

/-- For every `k ≥ 2`, there exists a connected simple multigraph on `V` vertices (`2 ≤ V ≤ 120 k`)
with `E ≤ 240 k` edges, every vertex of degree in `{1, 2, 3}`, no self-loops, no parallel edges,
and `minBalancedCut ≥ k / 1000000000`. -/
theorem exists_deg3_expander (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V E : ℕ) (ends : Fin E → Sym2 (Fin V)),
      2 ≤ V ∧ V ≤ 120 * k ∧ E ≤ 240 * k ∧
      (∀ e, ¬ (ends e).IsDiag) ∧
      Function.Injective ends ∧
      (∀ v, 1 ≤ #(Multigraph.incidence ends v) ∧ #(Multigraph.incidence ends v) ≤ 3) ∧
      (Multigraph.toSimpleGraph ends).Connected ∧
      (k : ℝ) / 1000000000 ≤ (Multigraph.minBalancedCut ends : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact exists_deg3_of_expander hk (RotationMap.expander (Fin k))
    (RotationMap.le_edgeExpansion_expander (Fin k))

end Deg3Expander

end PaperLib.ProofComplexity
