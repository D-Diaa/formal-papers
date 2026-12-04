module

public import PaperLib.CategoryTheory.HigherToposAlgebra.PosetGluing
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular

/-!
# Inner Anodyne Extensions for Poset Nerves

Proves that the boundary-plus-faces inclusions
`(WSubcomplex.{u} n).ι : WSubcomplex n ⟶ nerve (Q'Poset n)` and
`(KPlainSubcomplex.{u} n).ι : KPlainSubcomplex n ⟶ nerve (QPlain' n)` are inner anodyne
extensions for every `n : ℕ`, each via a single regular inner `Subcomplex.PairingCore`.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

private lemma exists_nerve_insert {α : Type u} [PartialOrder α] {d : ℕ}
    (s : (nerve α) _⦋d⦌) (hsND : s ∈ (nerve α).nonDegenerate d)
    (v : α) (hv0 : s.obj 0 < v) (hvl : v < s.obj (Fin.last d))
    (hcomp : ∀ a : Fin (d + 1), s.obj a ≤ v ∨ v ≤ s.obj a)
    (hnot : v ∉ Set.range s.obj) :
    ∃ (t : (nerve α) _⦋d + 1⦌) (idx : Fin (d + 2)),
      t ∈ (nerve α).nonDegenerate (d + 1) ∧
      t.obj idx = v ∧
      t.obj (Fin.last (d + 1)) = s.obj (Fin.last d) ∧
      (nerve α).δ idx t = s := by
  classical
  have hst : StrictMono s.obj := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).1 hsND
  let below : Finset (Fin (d + 1)) := Finset.univ.filter fun a ↦ s.obj a < v
  let k : ℕ := below.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, hv0⟩⟩
  have hlast_not : Fin.last d ∉ below := fun hmem ↦
    not_lt_of_gt hvl (Finset.mem_filter.1 hmem).2
  have hk_le : k ≤ d := by
    have hsub : below ⊆ Finset.univ.erase (Fin.last d) :=
      fun a ha ↦ Finset.mem_erase.2 ⟨fun heq ↦ hlast_not (heq ▸ ha), Finset.mem_univ a⟩
    simpa [Finset.card_erase_of_mem] using Finset.card_le_card hsub
  have hbelow_iff : ∀ a : Fin (d + 1), a ∈ below ↔ a.val < k := by
    have hdown : ∀ a b : Fin (d + 1), a ≤ b → b ∈ below → a ∈ below := fun a b hab hb ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ a,
        lt_of_le_of_lt (s.monotone hab) (Finset.mem_filter.1 hb).2⟩
    intro a
    constructor
    · intro ha
      have hsub : Finset.univ.filter (fun b : Fin (d + 1) ↦ b.val ≤ a.val) ⊆ below :=
        fun b hb ↦ hdown b a (Finset.mem_filter.1 hb).2 ha
      have hcard :
          (Finset.univ.filter (fun b : Fin (d + 1) ↦ b.val ≤ a.val)).card = a.val + 1 := by
        rw [← Finset.card_range (a.val + 1)]
        refine Finset.card_bij (fun b _ ↦ b.val)
          (fun b hb ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hb).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.1 hm; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.1 hm)⟩,
            rfl⟩)
      have := Finset.card_le_card hsub; omega
    · intro hlt
      by_contra hnotmem
      have hsub : below ⊆ Finset.univ.filter (fun b : Fin (d + 1) ↦ b.val < a.val) := by
        intro b hb
        refine Finset.mem_filter.2 ⟨Finset.mem_univ b, ?_⟩
        by_contra hge
        exact hnotmem (hdown a b (not_lt.mp hge) hb)
      have hcard :
          (Finset.univ.filter (fun b : Fin (d + 1) ↦ b.val < a.val)).card = a.val := by
        refine (Finset.card_bij (t := Finset.range a.val) (fun b _ ↦ b.val)
          (fun b hb ↦ Finset.mem_range.2 (Finset.mem_filter.1 hb).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.1 hm; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩)).trans
          (Finset.card_range a.val)
      have := Finset.card_le_card hsub; omega
  have hlt_of_lt : ∀ a : Fin (d + 1), a.val < k → s.obj a < v := fun a ha ↦
    (Finset.mem_filter.1 ((hbelow_iff a).2 ha)).2
  have hgt_of_ge : ∀ a : Fin (d + 1), k ≤ a.val → v < s.obj a := fun a ha ↦ by
    have hnotlt : ¬ s.obj a < v := fun h ↦
      (not_lt_of_ge ha) ((hbelow_iff a).1 (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩))
    have hne : s.obj a ≠ v := fun heq ↦ hnot ⟨a, heq⟩
    rcases hcomp a with hle | hge
    · exact False.elim (hnotlt (lt_of_le_of_ne hle hne))
    · exact lt_of_le_of_ne hge hne.symm
  let idx : Fin (d + 2) := ⟨k, by omega⟩
  let f : Fin (d + 2) → α := fun a ↦
    if h1 : a.val < k then s.obj (⟨a.val, by omega⟩ : Fin (d + 1))
    else if h2 : a.val = k then v
    else s.obj (⟨a.val - 1, by omega⟩ : Fin (d + 1))
  have hf_strict : StrictMono f := by
    intro a b hab
    have hav : a.val < b.val := hab
    dsimp [f]
    split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 ha3 hb5
    · exact hst (show (⟨a.val, by omega⟩ : Fin (d + 1)) < ⟨b.val, by omega⟩ from hav)
    · exact hlt_of_lt ⟨a.val, by omega⟩ ha1
    · exact hst (show (⟨a.val, by omega⟩ : Fin (d + 1)) < ⟨b.val - 1, by omega⟩ from by
        change a.val < b.val - 1; omega)
    · omega
    · omega
    · exact hgt_of_ge ⟨b.val - 1, by omega⟩ (by change k ≤ b.val - 1; omega)
    · omega
    · omega
    · exact hst (show (⟨a.val - 1, by omega⟩ : Fin (d + 1)) < ⟨b.val - 1, by omega⟩ from by
        change a.val - 1 < b.val - 1; omega)
  let t : (nerve α) _⦋d + 1⦌ := hf_strict.monotone.functor
  have htND : t ∈ (nerve α).nonDegenerate (d + 1) :=
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t).2 hf_strict
  have hδ : (nerve α).δ idx t = s := by
    refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change f (idx.succAbove j) = s.obj j
    by_cases hj : j.val < k
    · have h1 : idx.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt idx j (show j.castSucc < idx from hj)
      rw [h1]; simp [f, hj]
    · have h1 : idx.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc idx j (show idx ≤ j.castSucc from not_lt.mp hj)
      rw [h1]; dsimp [f]; split_ifs <;> first | rfl | omega
  have ht_idx : t.obj idx = v := by
    change f idx = v; dsimp [f, idx]; split_ifs <;> first | rfl | omega
  have ht_last : t.obj (Fin.last (d + 1)) = s.obj (Fin.last d) := by
    change f (Fin.last (d + 1)) = s.obj (Fin.last d); dsimp [f]; split_ifs <;> first | rfl | omega
  exact ⟨t, idx, htND, ht_idx, ht_last, hδ⟩

/-! ### 1. Regular inner `PairingCore` for `WSubcomplex n` -/

section WPairing

private def activeMaxR {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌) : Fin (n + 1) :=
  match (s.obj (Fin.last d)).down.1 with
  | .inr k => k
  | .inl _ _ _ => 0

private lemma active_obj_zero_isLeft {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) :
    (s.obj 0).down.1.isLeft := by
  by_contra hnot
  apply hs; right; left
  intro a hL
  have hle : (s.obj 0).down.1 ≤ (s.obj a).down.1 := s.monotone (Fin.zero_le a)
  cases h0 : (s.obj 0).down.1 with
  | inl _ _ _ => exact hnot (by rw [h0]; trivial)
  | inr k =>
    cases ha : (s.obj a).down.1 with
    | inl i j h => rw [h0, ha] at hle; exact hle
    | inr _ => rw [ha] at hL; exact hL

private lemma active_obj_last_eq_inr {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) :
    (s.obj (Fin.last d)).down.1 = .inr (activeMaxR s) := by
  have hnotL : ¬ (s.obj (Fin.last d)).down.1.isLeft := by
    intro hL
    apply hs; left; intro a
    have hle : (s.obj a).down.1 ≤ (s.obj (Fin.last d)).down.1 := s.monotone (Fin.le_last a)
    cases ha : (s.obj a).down.1 with
    | inl _ _ _ => trivial
    | inr k =>
      cases hl : (s.obj (Fin.last d)).down.1 with
      | inl i j h => rw [ha, hl] at hle; exact False.elim hle
      | inr _ => rw [hl] at hL; exact False.elim hL
  unfold activeMaxR
  cases hl : (s.obj (Fin.last d)).down.1 with
  | inl _ _ _ => exact False.elim (hnotL (by rw [hl]; trivial))
  | inr k => rfl

private lemma active_le_maxR {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (a : Fin (d + 1)) :
    ∀ k, (s.obj a).down.1 = .inr k → k ≤ activeMaxR s := by
  intro k hk
  have hle : (s.obj a).down.1 ≤ (s.obj (Fin.last d)).down.1 := s.monotone (Fin.le_last a)
  rw [hk, active_obj_last_eq_inr s hs] at hle
  exact QPoset0.inr_le_inr.1 hle

private lemma active_inl_j_le_maxR {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (a : Fin (d + 1))
    {i j : Fin (n + 1)} {h : j ≤ i} (ha : (s.obj a).down.1 = .inl i j h) :
    j ≤ activeMaxR s := by
  have hle : (s.obj a).down.1 ≤ (s.obj (Fin.last d)).down.1 := s.monotone (Fin.le_last a)
  rw [ha, active_obj_last_eq_inr s hs] at hle
  exact QPoset0.inl_le_inr.1 hle

private def leftJFinset {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌) : Finset (Fin (n + 1)) :=
  Finset.univ.biUnion fun a : Fin (d + 1) ↦
    match (s.obj a).down.1 with
    | .inl _ j _ => {j}
    | .inr _ => ∅

private lemma mem_leftJFinset_iff {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌) (j : Fin (n + 1)) :
    j ∈ leftJFinset s ↔ ∃ (a : Fin (d + 1)) (i : Fin (n + 1)) (h : j ≤ i),
      (s.obj a).down.1 = .inl i j h := by
  simp only [leftJFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    cases hq : (s.obj a).down.1 with
    | inl i j' h =>
      rw [hq, Finset.mem_singleton] at ha
      subst ha; exact ⟨a, i, h, hq⟩
    | inr _ => rw [hq] at ha; exact False.elim (Finset.notMem_empty j ha)
  · rintro ⟨a, i, h, ha⟩
    exact ⟨a, by rw [ha]; exact Finset.mem_singleton_self j⟩

private lemma leftJFinset_nonempty {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) : (leftJFinset s).Nonempty := by
  have h0 := active_obj_zero_isLeft s hs
  cases hq : (s.obj 0).down.1 with
  | inl i j h => exact ⟨j, (mem_leftJFinset_iff s j).2 ⟨0, i, h, hq⟩⟩
  | inr _ => rw [hq] at h0; exact False.elim h0

private def activeMaxJ {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌) : Fin (n + 1) :=
  if h : (leftJFinset s).Nonempty then (leftJFinset s).max' h else 0

private lemma activeMaxJ_mem {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) :
    activeMaxJ s ∈ leftJFinset s := by
  have hne := leftJFinset_nonempty s hs
  unfold activeMaxJ
  simp only [hne, ↓reduceDIte]
  exact Finset.max'_mem _ _

private lemma le_activeMaxJ {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    {j : Fin (n + 1)} (hj : j ∈ leftJFinset s) : j ≤ activeMaxJ s := by
  have hne : (leftJFinset s).Nonempty := ⟨j, hj⟩
  unfold activeMaxJ
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ j hj

private lemma activeMaxJ_le_maxR {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) :
    activeMaxJ s ≤ activeMaxR s := by
  obtain ⟨a, i, h, ha⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
  exact active_inl_j_le_maxR s hs a ha

private lemma activeMaxJ_lt_last {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) :
    activeMaxJ s < Fin.last n := by
  obtain ⟨a, i, h, ha⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
  exact QPoset0.j_lt_last_of_ne (ha ▸ (s.obj a).down.2)

private def strictLeftJFinset {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌) :
    Finset (Fin (n + 1)) :=
  Finset.univ.biUnion fun a : Fin (d + 1) ↦
    match (s.obj a).down.1 with
    | .inl i j _ => if activeMaxR s < i then {j} else ∅
    | .inr _ => ∅

private lemma mem_strictLeftJFinset_iff {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (j : Fin (n + 1)) :
    j ∈ strictLeftJFinset s ↔ ∃ (a : Fin (d + 1)) (i : Fin (n + 1)) (h : j ≤ i),
      (s.obj a).down.1 = .inl i j h ∧ activeMaxR s < i := by
  simp only [strictLeftJFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    cases hq : (s.obj a).down.1 with
    | inl i j' h =>
      rw [hq] at ha
      by_cases hlt : activeMaxR s < i
      · simp only [hlt, ↓reduceIte, Finset.mem_singleton] at ha
        subst ha; exact ⟨a, i, h, hq, hlt⟩
      · simp only [hlt, ↓reduceIte] at ha; exact False.elim (Finset.notMem_empty j ha)
    | inr _ => rw [hq] at ha; exact False.elim (Finset.notMem_empty j ha)
  · rintro ⟨a, i, h, ha, hlt⟩
    exact ⟨a, by rw [ha]; simp only [hlt, ↓reduceIte]; exact Finset.mem_singleton_self j⟩

private lemma active_obj_zero_fst_eq_last_of_eq {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (heq : activeMaxJ s = activeMaxR s) :
    ∃ (j₀ : Fin (n + 1)) (h₀ : j₀ ≤ Fin.last n),
      (s.obj 0).down.1 = .inl (Fin.last n) j₀ h₀ := by
  have hrlt : activeMaxR s < Fin.last n := heq ▸ activeMaxJ_lt_last s hs
  have hlast : ∃ a : Fin (d + 1), Fin.last n ∈ (s.obj a).down.1.supp := by
    by_contra h
    push Not at h
    exact hs (Or.inr (Or.inr ⟨Fin.last n, h⟩))
  obtain ⟨a, ha⟩ := hlast
  have ha_i : ∃ (j : Fin (n + 1)) (h : j ≤ Fin.last n),
      (s.obj a).down.1 = .inl (Fin.last n) j h := by
    cases hq : (s.obj a).down.1 with
    | inl i j h =>
      rw [hq, QPoset0.supp_inl, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with hi | hj
      · subst hi; exact ⟨j, h, rfl⟩
      · subst hj
        exact False.elim ((ne_of_lt (QPoset0.j_lt_last_of_ne (hq ▸ (s.obj a).down.2))) rfl)
    | inr k =>
      rw [hq, QPoset0.supp_inr, Finset.mem_singleton] at ha
      subst ha
      exact False.elim ((not_le_of_gt hrlt) (active_le_maxR s hs a (Fin.last n) hq))
  obtain ⟨j, h, hqa⟩ := ha_i
  have hle : (s.obj 0).down.1 ≤ (s.obj a).down.1 := s.monotone (Fin.zero_le a)
  cases h0 : (s.obj 0).down.1 with
  | inl i₀ j₀ h₀ =>
    rw [h0, hqa, QPoset0.inl_le_inl] at hle
    have hi₀ : i₀ = Fin.last n := le_antisymm (Fin.le_last i₀) hle.1
    subst hi₀; exact ⟨j₀, h₀, rfl⟩
  | inr _ =>
    have hL := active_obj_zero_isLeft s hs
    rw [h0] at hL; exact False.elim hL

private lemma strictLeftJFinset_nonempty {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (heq : activeMaxJ s = activeMaxR s) :
    (strictLeftJFinset s).Nonempty := by
  obtain ⟨j₀, h₀, h0⟩ := active_obj_zero_fst_eq_last_of_eq s hs heq
  exact ⟨j₀, (mem_strictLeftJFinset_iff s j₀).2 ⟨0, Fin.last n, h₀, h0,
    heq ▸ activeMaxJ_lt_last s hs⟩⟩

private def activeML {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌) : Fin (n + 1) :=
  if h : (strictLeftJFinset s).Nonempty then (strictLeftJFinset s).max' h else 0

private lemma activeML_mem {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (heq : activeMaxJ s = activeMaxR s) :
    activeML s ∈ strictLeftJFinset s := by
  have hne := strictLeftJFinset_nonempty s hs heq
  unfold activeML
  simp only [hne, ↓reduceDIte]
  exact Finset.max'_mem _ _

private lemma le_activeML {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    {j : Fin (n + 1)} (hj : j ∈ strictLeftJFinset s) : j ≤ activeML s := by
  have hne : (strictLeftJFinset s).Nonempty := ⟨j, hj⟩
  unfold activeML
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ j hj

private lemma activeML_le_maxR {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (heq : activeMaxJ s = activeMaxR s) :
    activeML s ≤ activeMaxR s := by
  obtain ⟨a, i, h, ha, _⟩ := (mem_strictLeftJFinset_iff s (activeML s)).1 (activeML_mem s hs heq)
  exact active_inl_j_le_maxR s hs a ha

private def toggleVert {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) : Q'Poset.{u} n :=
  if hlt : activeMaxJ s < activeMaxR s then
    ULift.up ⟨.inr (activeMaxJ s), by intro h; cases h⟩
  else
    have heq : activeMaxJ s = activeMaxR s :=
      le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
    ULift.up ⟨.inl (activeMaxR s) (activeML s) (activeML_le_maxR s hs heq), fun h ↦ by
      have hi : activeMaxR s = Fin.last n := by injection h
      exact (ne_of_lt (heq ▸ activeMaxJ_lt_last s hs)) hi⟩

private lemma toggleVert_gt_zero {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) :
    s.obj 0 < toggleVert s hs := by
  unfold toggleVert
  by_cases hlt : activeMaxJ s < activeMaxR s
  · simp only [hlt, ↓reduceDIte]
    cases h0 : (s.obj 0).down.1 with
    | inl i₀ j₀ h₀ =>
      have hj₀ : j₀ ≤ activeMaxJ s :=
        le_activeMaxJ s ((mem_leftJFinset_iff s j₀).2 ⟨0, i₀, h₀, h0⟩)
      refine lt_of_le_of_ne ?_ ?_
      · change (s.obj 0).down.1 ≤ .inr (activeMaxJ s)
        rw [h0]; exact QPoset0.inl_le_inr.2 hj₀
      · intro heq
        have h1 : (s.obj 0).down.1 = .inr (activeMaxJ s) := congrArg (fun x ↦ x.down.1) heq
        rw [h0] at h1; cases h1
    | inr _ =>
      have hL := active_obj_zero_isLeft s hs
      rw [h0] at hL; exact False.elim hL
  · simp only [hlt, ↓reduceDIte]
    have heq : activeMaxJ s = activeMaxR s :=
      le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
    obtain ⟨j₀, h₀, h0⟩ := active_obj_zero_fst_eq_last_of_eq s hs heq
    have hrlt : activeMaxR s < Fin.last n := heq ▸ activeMaxJ_lt_last s hs
    have hj₀ : j₀ ≤ activeML s :=
      le_activeML s ((mem_strictLeftJFinset_iff s j₀).2 ⟨0, Fin.last n, h₀, h0, hrlt⟩)
    refine lt_of_le_of_ne ?_ ?_
    · change (s.obj 0).down.1 ≤ .inl (activeMaxR s) (activeML s) _
      rw [h0, QPoset0.inl_le_inl]
      exact ⟨hrlt.le, hj₀⟩
    · intro h1
      have h2 : (s.obj 0).down.1 = .inl (activeMaxR s) (activeML s) _ :=
        congrArg (fun x ↦ x.down.1) h1
      rw [h0] at h2
      injection h2 with hi
      exact (ne_of_gt hrlt) hi

private lemma toggleVert_lt_last {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) :
    toggleVert s hs < s.obj (Fin.last d) := by
  unfold toggleVert
  have hlast := active_obj_last_eq_inr s hs
  by_cases hlt : activeMaxJ s < activeMaxR s
  · simp only [hlt, ↓reduceDIte]
    refine lt_of_le_of_ne ?_ ?_
    · change QPoset0.inr (activeMaxJ s) ≤ (s.obj (Fin.last d)).down.1
      rw [hlast]; exact QPoset0.inr_le_inr.2 hlt.le
    · intro h1
      have h2 : QPoset0.inr (activeMaxJ s) = (s.obj (Fin.last d)).down.1 :=
        congrArg (fun x ↦ x.down.1) h1
      rw [hlast] at h2; injection h2 with hk
      exact (ne_of_lt hlt) hk
  · simp only [hlt, ↓reduceDIte]
    have heq : activeMaxJ s = activeMaxR s :=
      le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
    refine lt_of_le_of_ne ?_ ?_
    · change QPoset0.inl (activeMaxR s) (activeML s) _ ≤ (s.obj (Fin.last d)).down.1
      rw [hlast]; exact QPoset0.inl_le_inr.2 (activeML_le_maxR s hs heq)
    · intro h1
      have h2 : QPoset0.inl (activeMaxR s) (activeML s) _ = (s.obj (Fin.last d)).down.1 :=
        congrArg (fun x ↦ x.down.1) h1
      rw [hlast] at h2; cases h2

private lemma active_inr_eq_of_eq {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (heq : activeMaxJ s = activeMaxR s)
    (a : Fin (d + 1)) {k : Fin (n + 1)} (ha : (s.obj a).down.1 = .inr k) :
    k = activeMaxR s := by
  obtain ⟨b, ib, hb, hqb⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
  have hle : activeMaxR s ≤ k := by
    rcases le_total a b with hab | hba
    · have h1 := s.monotone hab
      change (s.obj a).down.1 ≤ (s.obj b).down.1 at h1
      rw [ha, hqb] at h1; exact False.elim h1
    · have h1 := s.monotone hba
      change (s.obj b).down.1 ≤ (s.obj a).down.1 at h1
      rw [ha, hqb, QPoset0.inl_le_inr, heq] at h1; exact h1
  exact le_antisymm (active_le_maxR s hs a k ha) hle

private lemma active_inl_i_ge_of_eq {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (heq : activeMaxJ s = activeMaxR s)
    (a : Fin (d + 1)) {i j : Fin (n + 1)} {h : j ≤ i} (ha : (s.obj a).down.1 = .inl i j h) :
    activeMaxR s ≤ i := by
  obtain ⟨b, ib, hb, hqb⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
  rcases le_total a b with hab | hba
  · have hle : (s.obj a).down.1 ≤ (s.obj b).down.1 := s.monotone hab
    rw [ha, hqb, QPoset0.inl_le_inl] at hle
    exact le_trans (heq ▸ hb) hle.1
  · have hle : (s.obj b).down.1 ≤ (s.obj a).down.1 := s.monotone hba
    rw [ha, hqb, QPoset0.inl_le_inl] at hle
    exact le_trans (heq ▸ hle.2) h

private lemma toggleVert_comparable {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌)) (a : Fin (d + 1)) :
    s.obj a ≤ toggleVert s hs ∨ toggleVert s hs ≤ s.obj a := by
  unfold toggleVert
  by_cases hlt : activeMaxJ s < activeMaxR s
  · simp only [hlt, ↓reduceDIte]
    cases ha : (s.obj a).down.1 with
    | inl i j h =>
      left
      change (s.obj a).down.1 ≤ .inr (activeMaxJ s)
      rw [ha]
      exact QPoset0.inl_le_inr.2 (le_activeMaxJ s ((mem_leftJFinset_iff s j).2 ⟨a, i, h, ha⟩))
    | inr k =>
      rcases le_total k (activeMaxJ s) with hle | hge
      · left; change (s.obj a).down.1 ≤ .inr (activeMaxJ s)
        rw [ha]; exact QPoset0.inr_le_inr.2 hle
      · right; change QPoset0.inr (activeMaxJ s) ≤ (s.obj a).down.1
        rw [ha]; exact QPoset0.inr_le_inr.2 hge
  · simp only [hlt, ↓reduceDIte]
    have heq : activeMaxJ s = activeMaxR s :=
      le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
    cases ha : (s.obj a).down.1 with
    | inr k =>
      right
      have hk := active_inr_eq_of_eq s hs heq a ha
      change QPoset0.inl (activeMaxR s) (activeML s) _ ≤ (s.obj a).down.1
      rw [ha, hk]; exact QPoset0.inl_le_inr.2 (activeML_le_maxR s hs heq)
    | inl i j h =>
      have hi := active_inl_i_ge_of_eq s hs heq a ha
      rcases lt_or_eq_of_le hi with hilt | hieq
      · left
        change (s.obj a).down.1 ≤ .inl (activeMaxR s) (activeML s) _
        rw [ha, QPoset0.inl_le_inl]
        exact ⟨hilt.le, le_activeML s ((mem_strictLeftJFinset_iff s j).2 ⟨a, i, h, ha, hilt⟩)⟩
      · subst hieq
        rcases le_total j (activeML s) with hjle | hjge
        · left
          change (s.obj a).down.1 ≤ .inl (activeMaxR s) (activeML s) _
          rw [ha, QPoset0.inl_le_inl]; exact ⟨le_rfl, hjle⟩
        · right
          change QPoset0.inl (activeMaxR s) (activeML s) _ ≤ (s.obj a).down.1
          rw [ha, QPoset0.inl_le_inl]; exact ⟨le_rfl, hjge⟩

private lemma active_dim_ge_two_of_mem_toggleVert {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌))
    {idx : Fin (d + 1)} (hidx : s.obj idx = toggleVert s hs) :
    0 < idx ∧ idx < Fin.last d ∧ 2 ≤ d := by
  have h0 : 0 < idx := by
    by_contra h
    have hi0 : idx = 0 := le_antisymm (not_lt.mp h) (Fin.zero_le idx)
    subst hi0
    exact (ne_of_lt (toggleVert_gt_zero s hs)) hidx
  have hl : idx < Fin.last d := by
    by_contra h
    have hil : idx = Fin.last d := le_antisymm (Fin.le_last idx) (not_lt.mp h)
    subst hil
    exact (ne_of_gt (toggleVert_lt_last s hs)) hidx
  exact ⟨h0, hl, by omega⟩

private lemma delete_toggleVert_notMem {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d + 1⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d + 1⦌))
    {idx : Fin (d + 2)} (hidx : s.obj idx = toggleVert s hs) :
    (nerve (Q'Poset.{u} n)).δ idx s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌) := by
  obtain ⟨h0, hl, _⟩ := active_dim_ge_two_of_mem_toggleVert s hs hidx
  have h0_mem : s.obj 0 = ((nerve (Q'Poset.{u} n)).δ idx s).obj 0 := by
    change s.obj 0 = s.obj (idx.succAbove 0)
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using h0)]; rfl
  have hl_mem : s.obj (Fin.last (d + 1)) = ((nerve (Q'Poset.{u} n)).δ idx s).obj (Fin.last d) := by
    change s.obj (Fin.last (d + 1)) = s.obj (idx.succAbove (Fin.last d))
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.mpr hl)]; rfl
  rintro (hL | hR | ⟨k, hk⟩)
  · have hlast := hL (Fin.last d)
    rw [← hl_mem, active_obj_last_eq_inr s hs] at hlast
    exact hlast
  · exact hR 0 (h0_mem ▸ active_obj_zero_isLeft s hs)
  · have hk_in_s : ∃ a : Fin (d + 2), k ∈ (s.obj a).down.1.supp := by
      by_contra h; push Not at h; exact hs (Or.inr (Or.inr ⟨k, h⟩))
    obtain ⟨a, ha⟩ := hk_in_s
    have ha_eq : a = idx := by
      by_contra hne
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hne
      exact hk b ha
    subst a
    have htv : (s.obj idx).down.1 = (toggleVert s hs).down.1 := congrArg (fun x ↦ x.down.1) hidx
    rw [htv] at ha
    unfold toggleVert at ha
    by_cases hlt : activeMaxJ s < activeMaxR s
    · simp only [hlt, ↓reduceDIte, QPoset0.supp_inr, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨b, ib, hb, hqb⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
      have hne : b ≠ idx := fun h ↦ by
        subst b
        have h1 : (s.obj idx).down.1 = (toggleVert s hs).down.1 :=
          congrArg (fun x ↦ x.down.1) hidx
        rw [hqb] at h1
        unfold toggleVert at h1
        simp only [hlt, ↓reduceDIte] at h1
        cases h1
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
      exact hk b' (by
        change activeMaxJ s ∈ (s.obj (idx.succAbove b')).down.1.supp
        rw [hqb, QPoset0.supp_inl]; simp)
    · simp only [hlt, ↓reduceDIte, QPoset0.supp_inl, Finset.mem_insert,
        Finset.mem_singleton] at ha
      have heq : activeMaxJ s = activeMaxR s :=
        le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
      rcases ha with rfl | rfl
      · exact hk (Fin.last d) (by
          rw [← hl_mem, active_obj_last_eq_inr s hs, QPoset0.supp_inr]; simp)
      · obtain ⟨b, ib, hb, hqb, hilt⟩ :=
          (mem_strictLeftJFinset_iff s (activeML s)).1 (activeML_mem s hs heq)
        have hne : b ≠ idx := fun h ↦ by
          subst b
          have h1 : (s.obj idx).down.1 = (toggleVert s hs).down.1 :=
            congrArg (fun x ↦ x.down.1) hidx
          rw [hqb] at h1
          unfold toggleVert at h1
          simp only [hlt, ↓reduceDIte] at h1
          injection h1 with hi
          exact (ne_of_gt hilt) hi
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
        exact hk b' (by
          change _ ∈ (s.obj (idx.succAbove b')).down.1.supp
          rw [hqb, QPoset0.supp_inl]; simp)

private lemma delete_toggleVert_invariants {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d + 1⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d + 1⦌))
    {idx : Fin (d + 2)} (hidx : s.obj idx = toggleVert s hs) :
    let s' := (nerve (Q'Poset.{u} n)).δ idx s
    have hs' : s' ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌) :=
      delete_toggleVert_notMem s hs hidx
    activeMaxR s' = activeMaxR s ∧ activeMaxJ s' = activeMaxJ s ∧
      (activeMaxJ s = activeMaxR s → activeML s' = activeML s) ∧
      toggleVert s' hs' = toggleVert s hs := by
  intro s' hs'
  obtain ⟨_, hl, _⟩ := active_dim_ge_two_of_mem_toggleVert s hs hidx
  have hl_mem : s'.obj (Fin.last d) = s.obj (Fin.last (d + 1)) := by
    change s.obj (idx.succAbove (Fin.last d)) = _
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.mpr hl)]; rfl
  have hmaxR : activeMaxR s' = activeMaxR s := by
    unfold activeMaxR; rw [hl_mem]
  have hsubJ : leftJFinset s' ⊆ leftJFinset s := by
    intro j hj
    obtain ⟨b, i, h, hb⟩ := (mem_leftJFinset_iff s' j).1 hj
    exact (mem_leftJFinset_iff s j).2 ⟨idx.succAbove b, i, h, hb⟩
  have hmaxJ : activeMaxJ s' = activeMaxJ s := by
    refine le_antisymm ?_ ?_
    · exact le_activeMaxJ s (hsubJ (activeMaxJ_mem s' hs'))
    · by_cases hlt : activeMaxJ s < activeMaxR s
      · obtain ⟨b, i, h, hb⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
        have hne : b ≠ idx := fun heq ↦ by
          subst b
          have h1 : (s.obj idx).down.1 = (toggleVert s hs).down.1 :=
            congrArg (fun x ↦ x.down.1) hidx
          rw [hb] at h1; unfold toggleVert at h1; simp only [hlt, ↓reduceDIte] at h1; cases h1
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
        exact le_activeMaxJ s' ((mem_leftJFinset_iff s' (activeMaxJ s)).2 ⟨b', i, h, hb⟩)
      · have heq : activeMaxJ s = activeMaxR s :=
          le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
        by_cases hml : activeML s < activeMaxJ s
        · obtain ⟨b, i, h, hb⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
          have hne : b ≠ idx := fun h1 ↦ by
            subst b
            have h2 : (s.obj idx).down.1 = (toggleVert s hs).down.1 :=
              congrArg (fun x ↦ x.down.1) hidx
            rw [hb] at h2; unfold toggleVert at h2; simp only [hlt, ↓reduceDIte] at h2
            injection h2 with _ hj
            exact (ne_of_gt hml) hj
          obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
          exact le_activeMaxJ s' ((mem_leftJFinset_iff s' (activeMaxJ s)).2 ⟨b', i, h, hb⟩)
        · have hml_eq : activeML s = activeMaxJ s :=
            le_antisymm (heq.symm ▸ activeML_le_maxR s hs heq) (not_lt.mp hml)
          obtain ⟨b, i, h, hb, hilt⟩ :=
            (mem_strictLeftJFinset_iff s (activeML s)).1 (activeML_mem s hs heq)
          have hne : b ≠ idx := fun h1 ↦ by
            subst b
            have h2 : (s.obj idx).down.1 = (toggleVert s hs).down.1 :=
              congrArg (fun x ↦ x.down.1) hidx
            rw [hb] at h2; unfold toggleVert at h2; simp only [hlt, ↓reduceDIte] at h2
            injection h2 with hi
            exact (ne_of_gt hilt) hi
          obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
          have hmem : activeMaxJ s ∈ leftJFinset s' :=
            hml_eq ▸ (mem_leftJFinset_iff s' (activeML s)).2 ⟨b', i, h, hb⟩
          exact le_activeMaxJ s' hmem
  have hML : activeMaxJ s = activeMaxR s → activeML s' = activeML s := fun heq ↦ by
    have hsubM : strictLeftJFinset s' ⊆ strictLeftJFinset s := by
      intro j hj
      obtain ⟨b, i, h, hb, hilt⟩ := (mem_strictLeftJFinset_iff s' j).1 hj
      rw [hmaxR] at hilt
      exact (mem_strictLeftJFinset_iff s j).2 ⟨idx.succAbove b, i, h, hb, hilt⟩
    refine le_antisymm ?_ ?_
    · exact le_activeML s (hsubM (activeML_mem s' hs' (by rw [hmaxJ, hmaxR, heq])))
    · obtain ⟨b, i, h, hb, hilt⟩ :=
        (mem_strictLeftJFinset_iff s (activeML s)).1 (activeML_mem s hs heq)
      have hne : b ≠ idx := fun h1 ↦ by
        subst b
        have h2 : (s.obj idx).down.1 = (toggleVert s hs).down.1 :=
          congrArg (fun x ↦ x.down.1) hidx
        rw [hb] at h2; unfold toggleVert at h2
        simp only [not_lt_of_ge heq.ge, ↓reduceDIte] at h2
        injection h2 with hi
        exact (ne_of_gt hilt) hi
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
      exact le_activeML s' ((mem_strictLeftJFinset_iff s' (activeML s)).2
        ⟨b', i, h, hb, hmaxR.symm ▸ hilt⟩)
  refine ⟨hmaxR, hmaxJ, hML, ?_⟩
  unfold toggleVert
  by_cases hlt : activeMaxJ s < activeMaxR s
  · have hlt' : activeMaxJ s' < activeMaxR s' := by rwa [hmaxJ, hmaxR]
    simp only [hlt, hlt', ↓reduceDIte]
    apply Q'Poset.toQ_injective n; exact ULift.ext (congrArg QPoset0.inr hmaxJ)
  · have hlt' : ¬ activeMaxJ s' < activeMaxR s' := by rwa [hmaxJ, hmaxR]
    have heq : activeMaxJ s = activeMaxR s :=
      le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
    simp only [hlt, hlt', ↓reduceDIte]
    apply Q'Poset.toQ_injective n
    have hm := hML heq
    exact ULift.ext (by simp [hmaxR, hm])

private lemma exists_insert_toggleVert {n d : ℕ} (s : (nerve (Q'Poset.{u} n)) _⦋d⦌)
    (hs : s ∉ (WSubcomplex.{u} n).obj (op ⦋d⦌))
    (hsND : s ∈ (nerve (Q'Poset.{u} n)).nonDegenerate d)
    (hnot : toggleVert s hs ∉ Set.range s.obj) :
    ∃ (t : (nerve (Q'Poset.{u} n)) _⦋d + 1⦌) (ht : t ∉ (WSubcomplex.{u} n).obj (op ⦋d + 1⦌))
      (idx : Fin (d + 2)),
      t ∈ (nerve (Q'Poset.{u} n)).nonDegenerate (d + 1) ∧
      t.obj idx = toggleVert t ht ∧
      (nerve (Q'Poset.{u} n)).δ idx t = s := by
  let v : Q'Poset.{u} n := toggleVert s hs
  obtain ⟨t, idx, htND, ht_idx, ht_last, hδ⟩ :=
    exists_nerve_insert s hsND v (toggleVert_gt_zero s hs) (toggleVert_lt_last s hs)
      (toggleVert_comparable s hs) hnot
  have ht_notMem : t ∉ (WSubcomplex.{u} n).obj (op ⦋d + 1⦌) := fun htW ↦
    hs (hδ ▸ (WSubcomplex.{u} n).map (SimplexCategory.δ idx).op htW)
  have ht_maxR : activeMaxR t = activeMaxR s := by
    unfold activeMaxR; rw [ht_last]
  have ht_maxJ : activeMaxJ t = activeMaxJ s := by
    refine le_antisymm ?_ ?_
    · obtain ⟨a, i, h, ha⟩ := (mem_leftJFinset_iff t (activeMaxJ t)).1 (activeMaxJ_mem t ht_notMem)
      by_cases hne : a = idx
      · subst hne
        rw [ht_idx] at ha
        dsimp [v, toggleVert] at ha
        by_cases hlt : activeMaxJ s < activeMaxR s
        · simp only [hlt, ↓reduceDIte] at ha; cases ha
        · simp only [hlt, ↓reduceDIte] at ha
          have heq : activeMaxJ s = activeMaxR s :=
            le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
          injection ha with _ hj
          rw [← hj]
          exact heq.symm ▸ activeML_le_maxR s hs heq
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hne
        have hb : (s.obj b).down.1 = .inl i (activeMaxJ t) h := by
          rw [← hδ]; exact ha
        exact le_activeMaxJ s ((mem_leftJFinset_iff s (activeMaxJ t)).2 ⟨b, i, h, hb⟩)
    · obtain ⟨b, i, h, hb⟩ := (mem_leftJFinset_iff s (activeMaxJ s)).1 (activeMaxJ_mem s hs)
      have ha : (t.obj (idx.succAbove b)).down.1 = .inl i (activeMaxJ s) h := by
        change (((nerve (Q'Poset.{u} n)).δ idx t).obj b).down.1 = _
        rw [hδ]; exact hb
      exact le_activeMaxJ t ((mem_leftJFinset_iff t (activeMaxJ s)).2 ⟨idx.succAbove b, i, h, ha⟩)
  have ht_ML : activeMaxJ s = activeMaxR s → activeML t = activeML s := fun heq ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨a, i, h, ha, hilt⟩ :=
        (mem_strictLeftJFinset_iff t (activeML t)).1
          (activeML_mem t ht_notMem (by rw [ht_maxJ, ht_maxR, heq]))
      rw [ht_maxR] at hilt
      by_cases hne : a = idx
      · subst a
        rw [ht_idx] at ha
        dsimp [v, toggleVert] at ha
        simp only [not_lt_of_ge heq.ge, ↓reduceDIte] at ha
        injection ha with hi
        exact False.elim ((ne_of_gt hilt) hi.symm)
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hne
        have hb : (s.obj b).down.1 = .inl i (activeML t) h := by
          rw [← hδ]; exact ha
        exact le_activeML s ((mem_strictLeftJFinset_iff s (activeML t)).2 ⟨b, i, h, hb, hilt⟩)
    · obtain ⟨b, i, h, hb, hilt⟩ :=
        (mem_strictLeftJFinset_iff s (activeML s)).1 (activeML_mem s hs heq)
      have ha : (t.obj (idx.succAbove b)).down.1 = .inl i (activeML s) h := by
        change (((nerve (Q'Poset.{u} n)).δ idx t).obj b).down.1 = _
        rw [hδ]; exact hb
      exact le_activeML t ((mem_strictLeftJFinset_iff t (activeML s)).2
        ⟨idx.succAbove b, i, h, ha, ht_maxR.symm ▸ hilt⟩)
  have ht_tv : toggleVert t ht_notMem = v := by
    dsimp only [v]
    unfold toggleVert
    by_cases hlt : activeMaxJ s < activeMaxR s
    · have hlt' : activeMaxJ t < activeMaxR t := by rwa [ht_maxJ, ht_maxR]
      simp only [hlt, hlt', ↓reduceDIte]
      apply Q'Poset.toQ_injective n; exact ULift.ext (congrArg QPoset0.inr ht_maxJ)
    · have hlt' : ¬ activeMaxJ t < activeMaxR t := by rwa [ht_maxJ, ht_maxR]
      have heq : activeMaxJ s = activeMaxR s :=
        le_antisymm (activeMaxJ_le_maxR s hs) (not_lt.mp hlt)
      simp only [hlt, hlt', ↓reduceDIte]
      apply Q'Poset.toQ_injective n
      have hm := ht_ML heq
      exact ULift.ext (by simp [ht_maxR, hm])
  exact ⟨t, ht_notMem, idx, htND, ht_idx.trans ht_tv.symm, hδ⟩

private lemma w_dim_eq {n : ℕ}
    (s : { x : (WSubcomplex.{u} n).N // toggleVert x.simplex x.notMem ∈ Set.range x.simplex.obj }) :
    s.1.dim = s.1.dim - 1 + 1 := by
  obtain ⟨idx, hidx⟩ := s.2
  have hge := (active_dim_ge_two_of_mem_toggleVert s.1.simplex s.1.notMem hidx).2.2
  omega

private lemma w_cast_mem_toggleVert {n : ℕ} (x : (WSubcomplex.{u} n).N)
    (hmem : toggleVert x.simplex x.notMem ∈ Set.range x.simplex.obj)
    {d : ℕ} (hd : x.dim = d) :
    ∃ idx : Fin (d + 1), (x.cast hd).simplex.obj idx =
      toggleVert (x.cast hd).simplex (x.cast hd).notMem := by
  rcases x with ⟨⟨⟨d', sx⟩, hxND⟩, hxNM⟩
  dsimp only at hd
  subst hd
  exact hmem

private lemma toggleVert_eq_of_sMk_eq {n d₁ d₂ : ℕ}
    {s₁ : (nerve (Q'Poset.{u} n)) _⦋d₁⦌} {s₂ : (nerve (Q'Poset.{u} n)) _⦋d₂⦌}
    (hs₁ : s₁ ∉ (WSubcomplex.{u} n).obj (op ⦋d₁⦌))
    (hs₂ : s₂ ∉ (WSubcomplex.{u} n).obj (op ⦋d₂⦌))
    (h : SSet.S.mk s₁ = SSet.S.mk s₂) :
    toggleVert s₁ hs₁ = toggleVert s₂ hs₂ := by
  cases h; rfl

private lemma mem_range_toggleVert_of_sMk_eq {n d₁ d₂ : ℕ}
    {s₁ : (nerve (Q'Poset.{u} n)) _⦋d₁⦌} {s₂ : (nerve (Q'Poset.{u} n)) _⦋d₂⦌}
    (hs₁ : s₁ ∉ (WSubcomplex.{u} n).obj (op ⦋d₁⦌))
    (hs₂ : s₂ ∉ (WSubcomplex.{u} n).obj (op ⦋d₂⦌))
    (h : SSet.S.mk s₁ = SSet.S.mk s₂)
    (hm : toggleVert s₁ hs₁ ∈ Set.range s₁.obj) :
    toggleVert s₂ hs₂ ∈ Set.range s₂.obj := by
  cases h; exact hm

private noncomputable def wPairingCore (n : ℕ) :
    (WSubcomplex.{u} n).PairingCore where
  ι := { x : (WSubcomplex.{u} n).N // toggleVert x.simplex x.notMem ∈ Set.range x.simplex.obj }
  dim s := s.1.dim - 1
  simplex s := (s.1.cast (w_dim_eq s)).simplex
  index s := (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose
  nonDegenerate₁ s := (s.1.cast (w_dim_eq s)).nonDegenerate
  nonDegenerate₂ s := nonDegenerate_δ (s.1.cast (w_dim_eq s)).nonDegenerate _
  notMem₁ s := (s.1.cast (w_dim_eq s)).notMem
  notMem₂ s :=
    delete_toggleVert_notMem (s.1.cast (w_dim_eq s)).simplex (s.1.cast (w_dim_eq s)).notMem
      (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose_spec
  injective_type₁' {s t} h := by
    apply Subtype.ext
    rw [Subcomplex.N.ext_iff, SSet.N.ext_iff]
    have hs : s.1.toS = SSet.S.mk (s.1.cast (w_dim_eq s)).simplex :=
      congrArg (fun x : (WSubcomplex.{u} n).N ↦ x.toS)
        (Subcomplex.N.cast_eq_self s.1 (w_dim_eq s)).symm
    have ht : t.1.toS = SSet.S.mk (t.1.cast (w_dim_eq t)).simplex :=
      congrArg (fun x : (WSubcomplex.{u} n).N ↦ x.toS)
        (Subcomplex.N.cast_eq_self t.1 (w_dim_eq t)).symm
    exact hs.trans (h.trans ht.symm)
  injective_type₂' {s t} h := by
    let xs := s.1.cast (w_dim_eq s)
    let xt := t.1.cast (w_dim_eq t)
    let idxS := (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose
    let idxT := (w_cast_mem_toggleVert t.1 t.2 (w_dim_eq t)).choose
    have hidxS : xs.simplex.obj idxS = toggleVert xs.simplex xs.notMem :=
      (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose_spec
    have hidxT : xt.simplex.obj idxT = toggleVert xt.simplex xt.notMem :=
      (w_cast_mem_toggleVert t.1 t.2 (w_dim_eq t)).choose_spec
    have hinvS := delete_toggleVert_invariants xs.simplex xs.notMem hidxS
    have hinvT := delete_toggleVert_invariants xt.simplex xt.notMem hidxT
    have hrange_eq : Set.range ((nerve (Q'Poset.{u} n)).δ idxS xs.simplex).obj =
        Set.range ((nerve (Q'Poset.{u} n)).δ idxT xt.simplex).obj := by
      have heqS : Subcomplex.ofSimplex ((nerve (Q'Poset.{u} n)).δ idxS xs.simplex) =
          Subcomplex.ofSimplex ((nerve (Q'Poset.{u} n)).δ idxT xt.simplex) := by
        rw [SSet.S.ofSimplex_eq_subcomplex_mk, SSet.S.ofSimplex_eq_subcomplex_mk, h]
      exact Set.Subset.antisymm
        ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).1 heqS.le)
        ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).1 heqS.ge)
    have htv_eq : toggleVert xs.simplex xs.notMem = toggleVert xt.simplex xt.notMem :=
      hinvS.2.2.2.symm.trans ((toggleVert_eq_of_sMk_eq _ _ h).trans hinvT.2.2.2)
    have hrange1 : Set.range xs.simplex.obj =
        insert (toggleVert xs.simplex xs.notMem)
          (Set.range ((nerve (Q'Poset.{u} n)).δ idxS xs.simplex).obj) := by
      ext q
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases ha : a = idxS
        · left; rw [ha, hidxS]
        · right; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha; exact ⟨b, rfl⟩
      · rintro (rfl | ⟨b, rfl⟩)
        · exact ⟨idxS, hidxS⟩
        · exact ⟨idxS.succAbove b, rfl⟩
    have hrange2 : Set.range xt.simplex.obj =
        insert (toggleVert xt.simplex xt.notMem)
          (Set.range ((nerve (Q'Poset.{u} n)).δ idxT xt.simplex).obj) := by
      ext q
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases ha : a = idxT
        · left; rw [ha, hidxT]
        · right; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha; exact ⟨b, rfl⟩
      · rintro (rfl | ⟨b, rfl⟩)
        · exact ⟨idxT, hidxT⟩
        · exact ⟨idxT.succAbove b, rfl⟩
    have hreq : Set.range xs.simplex.obj = Set.range xt.simplex.obj := by
      rw [hrange1, hrange2, htv_eq, hrange_eq]
    have hle1 : xs ≤ xt := by
      rw [Subcomplex.N.le_iff, SSet.N.le_iff]
      exact (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hreq.le
    have hle2 : xt ≤ xs := by
      rw [Subcomplex.N.le_iff, SSet.N.le_iff]
      exact (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hreq.ge
    apply Subtype.ext
    rw [← Subcomplex.N.cast_eq_self s.1 (w_dim_eq s),
      ← Subcomplex.N.cast_eq_self t.1 (w_dim_eq t)]
    exact le_antisymm hle1 hle2
  type₁_ne_type₂' s t h := by
    let xs := s.1.cast (w_dim_eq s)
    let xt := t.1.cast (w_dim_eq t)
    let idxS := (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose
    let idxT := (w_cast_mem_toggleVert t.1 t.2 (w_dim_eq t)).choose
    have hidxS : xs.simplex.obj idxS = toggleVert xs.simplex xs.notMem :=
      (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose_spec
    have hidxT : xt.simplex.obj idxT = toggleVert xt.simplex xt.notMem :=
      (w_cast_mem_toggleVert t.1 t.2 (w_dim_eq t)).choose_spec
    have hinvT := delete_toggleVert_invariants xt.simplex xt.notMem hidxT
    have hmem : toggleVert ((nerve (Q'Poset.{u} n)).δ idxT xt.simplex)
        (delete_toggleVert_notMem xt.simplex xt.notMem hidxT) ∈
        Set.range ((nerve (Q'Poset.{u} n)).δ idxT xt.simplex).obj :=
      mem_range_toggleVert_of_sMk_eq xs.notMem _ h ⟨idxS, hidxS⟩
    rw [hinvT.2.2.2] at hmem
    rcases hmem with ⟨b, hb⟩
    change xt.simplex.obj (idxT.succAbove b) = _ at hb
    have hinj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_injective xt.simplex).1 xt.nonDegenerate
    exact Fin.succAbove_ne idxT b (hinj (hb.trans hidxT.symm))
  surjective' x := by
    by_cases hmem : toggleVert x.simplex x.notMem ∈ Set.range x.simplex.obj
    · refine ⟨⟨x, hmem⟩, Or.inl ?_⟩
      exact congrArg (fun y : (WSubcomplex.{u} n).N ↦ y.toS)
        (Subcomplex.N.cast_eq_self x (w_dim_eq ⟨x, hmem⟩)).symm
    · obtain ⟨t, htNM, idx, htND, htidx, hδ⟩ :=
        exists_insert_toggleVert x.simplex x.notMem x.nonDegenerate hmem
      let xt : (WSubcomplex.{u} n).N := Subcomplex.N.mk t htND htNM
      have hxt_mem : toggleVert xt.simplex xt.notMem ∈ Set.range xt.simplex.obj := ⟨idx, htidx⟩
      refine ⟨⟨xt, hxt_mem⟩, Or.inr ?_⟩
      have hspec : t.obj (w_cast_mem_toggleVert xt hxt_mem (w_dim_eq ⟨xt, hxt_mem⟩)).choose =
          toggleVert t htNM :=
        (w_cast_mem_toggleVert xt hxt_mem (w_dim_eq ⟨xt, hxt_mem⟩)).choose_spec
      have hidx_eq : (w_cast_mem_toggleVert xt hxt_mem (w_dim_eq ⟨xt, hxt_mem⟩)).choose = idx :=
        (PartialOrder.mem_nerve_nonDegenerate_iff_injective t).1 htND (hspec.trans htidx.symm)
      change x.toS = SSet.S.mk ((nerve (Q'Poset.{u} n)).δ _ t)
      rw [hidx_eq, hδ]

private instance wPairingCore_isInner (n : ℕ) : (wPairingCore.{u} n).IsInner where
  ne_zero s :=
    ne_of_gt (active_dim_ge_two_of_mem_toggleVert _ _
      (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose_spec).1
  ne_last s :=
    ne_of_lt (active_dim_ge_two_of_mem_toggleVert _ _
      (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose_spec).2.1

private noncomputable def wRank {n : ℕ} (s : (wPairingCore.{u} n).ι) : ℕ × (ℕ × (ℕ × ℕ)) :=
  let sx := (wPairingCore.{u} n).simplex s
  ((activeMaxR sx).val,
    ((activeMaxJ sx).val,
      (if activeMaxJ sx = activeMaxR sx then (activeML sx).val else 0, s.1.dim)))

private abbrev Lex4 : (ℕ × (ℕ × (ℕ × ℕ))) → (ℕ × (ℕ × (ℕ × ℕ))) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

private lemma wf_Lex4 : WellFounded Lex4 :=
  WellFounded.prod_lex wellFounded_lt
    (WellFounded.prod_lex wellFounded_lt
      (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

private instance wPairingCore_isRegular (n : ℕ) : (wPairingCore.{u} n).IsRegular where
  wf := by
    refine Subrelation.wf (r := InvImage Lex4 (wRank (n := n))) ?_ (InvImage.wf _ wf_Lex4)
    intro s t ⟨hne, hlt⟩
    let P := wPairingCore.{u} n
    have hsub : Set.range (P.type₂ s).simplex.obj ⊆ Set.range (P.type₁ t).simplex.obj :=
      (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).1
        (SSet.N.le_iff.1 (Subcomplex.N.le_iff.1 hlt.le))
    have hidxS : (P.simplex s).obj (P.index s) = toggleVert (P.simplex s) (P.notMem₁ s) :=
      (w_cast_mem_toggleVert s.1 s.2 (w_dim_eq s)).choose_spec
    have hidxT : (P.simplex t).obj (P.index t) = toggleVert (P.simplex t) (P.notMem₁ t) :=
      (w_cast_mem_toggleVert t.1 t.2 (w_dim_eq t)).choose_spec
    have hinvS := delete_toggleVert_invariants (P.simplex s) (P.notMem₁ s) hidxS
    have hmaxR_le : activeMaxR (P.simplex s) ≤ activeMaxR (P.simplex t) := by
      rw [← hinvS.1]
      have hlast_in : (P.type₂ s).simplex.obj (Fin.last _) ∈ Set.range (P.simplex t).obj :=
        hsub ⟨Fin.last _, rfl⟩
      obtain ⟨a, ha⟩ := hlast_in
      have hlast_eq := active_obj_last_eq_inr (P.type₂ s).simplex (P.notMem₂ s)
      exact active_le_maxR (P.simplex t) (P.notMem₁ t) a _
        ((congrArg (fun x ↦ x.down.1) ha).trans hlast_eq)
    rcases lt_or_eq_of_le hmaxR_le with hRlt | hReq
    · exact Prod.Lex.left _ _ hRlt
    · have hmaxJ_le : activeMaxJ (P.simplex s) ≤ activeMaxJ (P.simplex t) := by
        rw [← hinvS.2.1]
        obtain ⟨a, i, h, ha⟩ := (mem_leftJFinset_iff (P.type₂ s).simplex _).1
          (activeMaxJ_mem (P.type₂ s).simplex (P.notMem₂ s))
        obtain ⟨b, hb⟩ := hsub ⟨a, rfl⟩
        exact le_activeMaxJ (P.simplex t) ((mem_leftJFinset_iff (P.simplex t) _).2
          ⟨b, i, h, (congrArg (fun x ↦ x.down.1) hb).trans ha⟩)
      have hRval : (activeMaxR (P.simplex s)).val = (activeMaxR (P.simplex t)).val :=
        congrArg Fin.val hReq
      change Lex4 (wRank s) (wRank t)
      unfold wRank; dsimp only
      rw [hRval]
      refine Prod.Lex.right _ ?_
      rcases lt_or_eq_of_le hmaxJ_le with hJlt | hJeq
      · exact Prod.Lex.left _ _ hJlt
      · have hJval : (activeMaxJ (P.simplex s)).val = (activeMaxJ (P.simplex t)).val :=
          congrArg Fin.val hJeq
        rw [hJval]
        refine Prod.Lex.right _ ?_
        have hstep_dim : toggleVert (P.simplex s) (P.notMem₁ s) =
            toggleVert (P.simplex t) (P.notMem₁ t) → s.1.dim < t.1.dim := fun htv ↦ by
          have hsub2 : Set.range (P.type₂ s).simplex.obj ⊆ Set.range (P.type₂ t).simplex.obj := by
            rintro q ⟨a, rfl⟩
            obtain ⟨b, hb⟩ := hsub ⟨a, rfl⟩
            have hbne : b ≠ P.index t := fun heq ↦ by
              subst heq
              have h1 : (P.type₂ s).simplex.obj a = toggleVert (P.simplex s) (P.notMem₁ s) :=
                hb.symm.trans (hidxT.trans htv.symm)
              have h2 : (P.simplex s).obj ((P.index s).succAbove a) =
                  (P.simplex s).obj (P.index s) := h1.trans hidxS.symm
              exact Fin.succAbove_ne (P.index s) a
                ((PartialOrder.mem_nerve_nonDegenerate_iff_injective (P.simplex s)).1
                  (P.nonDegenerate₁ s) h2)
            obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbne
            exact ⟨b', hb⟩
          have hle2 : P.type₂ s ≤ P.type₂ t := by
            rw [Subcomplex.N.le_iff, SSet.N.le_iff]
            exact (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hsub2
          have hlt2 : P.type₂ s < P.type₂ t :=
            lt_of_le_of_ne hle2 fun heq ↦ hne (P.injective_type₂ heq)
          have hdimlt : (P.type₂ s).dim < (P.type₂ t).dim :=
            SSet.N.dim_lt_of_lt (Subcomplex.N.lt_iff.1 hlt2)
          have hds := w_dim_eq s; have hdt := w_dim_eq t
          change s.1.dim - 1 < t.1.dim - 1 at hdimlt
          omega
        by_cases hJR : activeMaxJ (P.simplex s) = activeMaxR (P.simplex s)
        · have hJRt : activeMaxJ (P.simplex t) = activeMaxR (P.simplex t) := by
            rw [← hJeq, ← hReq]; exact hJR
          change Prod.Lex _ _
            (if activeMaxJ (P.simplex s) = activeMaxR (P.simplex s) then
                (activeML (P.simplex s)).val else 0, s.1.dim)
            (if activeMaxJ (P.simplex t) = activeMaxR (P.simplex t) then
                (activeML (P.simplex t)).val else 0, t.1.dim)
          simp only [hJR, hJRt, ↓reduceIte]
          have hML_le : activeML (P.simplex s) ≤ activeML (P.simplex t) := by
            rw [← hinvS.2.2.1 hJR]
            have hJR2 : activeMaxJ (P.type₂ s).simplex = activeMaxR (P.type₂ s).simplex := by
              change activeMaxJ ((nerve (Q'Poset.{u} n)).δ (P.index s) (P.simplex s)) =
                activeMaxR ((nerve (Q'Poset.{u} n)).δ (P.index s) (P.simplex s))
              rw [hinvS.1, hinvS.2.1, hJR]
            obtain ⟨a, i, h, ha, hilt⟩ := (mem_strictLeftJFinset_iff (P.type₂ s).simplex _).1
              (activeML_mem (P.type₂ s).simplex (P.notMem₂ s) hJR2)
            have hilt' : activeMaxR (P.simplex t) < i := by
              change activeMaxR ((nerve (Q'Poset.{u} n)).δ (P.index s) (P.simplex s)) < i at hilt
              rwa [hinvS.1, hReq] at hilt
            obtain ⟨b, hb⟩ := hsub ⟨a, rfl⟩
            exact le_activeML (P.simplex t) ((mem_strictLeftJFinset_iff (P.simplex t) _).2
              ⟨b, i, h, (congrArg (fun x ↦ x.down.1) hb).trans ha, hilt'⟩)
          rcases lt_or_eq_of_le hML_le with hMlt | hMeq
          · exact Prod.Lex.left _ _ hMlt
          · rw [congrArg Fin.val hMeq]
            refine Prod.Lex.right _ (hstep_dim ?_)
            unfold toggleVert
            simp only [not_lt_of_ge hJR.ge, not_lt_of_ge hJRt.ge, ↓reduceDIte]
            apply Q'Poset.toQ_injective n
            exact ULift.ext (by simp [hReq, hMeq])
        · have hJRt : ¬ activeMaxJ (P.simplex t) = activeMaxR (P.simplex t) := by
            rwa [← hJeq, ← hReq]
          change Prod.Lex _ _
            (if activeMaxJ (P.simplex s) = activeMaxR (P.simplex s) then
                (activeML (P.simplex s)).val else 0, s.1.dim)
            (if activeMaxJ (P.simplex t) = activeMaxR (P.simplex t) then
                (activeML (P.simplex t)).val else 0, t.1.dim)
          simp only [hJR, hJRt, ↓reduceIte]
          refine Prod.Lex.right _ (hstep_dim ?_)
          unfold toggleVert
          have hltS : activeMaxJ (P.simplex s) < activeMaxR (P.simplex s) :=
            lt_of_le_of_ne (activeMaxJ_le_maxR _ (P.notMem₁ s)) hJR
          have hltT : activeMaxJ (P.simplex t) < activeMaxR (P.simplex t) :=
            lt_of_le_of_ne (activeMaxJ_le_maxR _ (P.notMem₁ t)) hJRt
          simp only [hltS, hltT, ↓reduceDIte]
          apply Q'Poset.toQ_injective n
          exact ULift.ext (congrArg QPoset0.inr hJeq)

/-- For every `n : ℕ`, the inclusion `(WSubcomplex.{u} n).ι : WSubcomplex n ⟶ nerve (Q'Poset n)`
is an inner anodyne extension. -/
theorem innerAnodyneExtensions_WSubcomplex (n : ℕ) :
    innerAnodyneExtensions (WSubcomplex.{u} n).ι :=
  (wPairingCore.{u} n).pairing.innerAnodyneExtensions

end WPairing

/-! ### 2. Regular inner `PairingCore` for `KPlainSubcomplex n` -/

section KPlainPairing

private lemma plain_obj_zero_snd {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌)) :
    (s.obj 0).down.1.2 = 0 := by
  by_contra h0
  have h01 : (s.obj 0).down.1.2 = 1 := by
    have : (s.obj 0).down.1.2.val < 2 := (s.obj 0).down.1.2.isLt
    apply Fin.ext; change (s.obj 0).down.1.2.val = 1
    have hne : (s.obj 0).down.1.2.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
    omega
  apply hs; left; intro a
  have hle : (s.obj 0).down.1.2 ≤ (s.obj a).down.1.2 := (s.monotone (Fin.zero_le a)).2
  rw [h01] at hle
  exact le_antisymm (Fin.le_last _) hle

private lemma plain_obj_last_eq {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌)) :
    (s.obj (Fin.last d)).down.1 = (Fin.last n, 1) := by
  have hex : ∃ a : Fin (d + 1), (s.obj a).down.1.1 = Fin.last n := by
    by_contra h; push Not at h; exact hs (Or.inr ⟨Fin.last n, h⟩)
  obtain ⟨a, ha⟩ := hex
  have hge : Fin.last n ≤ (s.obj (Fin.last d)).down.1.1 := by
    have hle := (s.monotone (Fin.le_last a)).1
    rwa [ha] at hle
  have hfst : (s.obj (Fin.last d)).down.1.1 = Fin.last n :=
    le_antisymm (Fin.le_last _) hge
  have hsnd : (s.obj (Fin.last d)).down.1.2 = 1 := by
    by_contra h1
    have h0 : (s.obj (Fin.last d)).down.1.2 = 0 := by
      have : (s.obj (Fin.last d)).down.1.2.val < 2 := (s.obj (Fin.last d)).down.1.2.isLt
      have hne : (s.obj (Fin.last d)).down.1.2.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
      exact Fin.ext (by omega)
    exact (s.obj (Fin.last d)).down.2 (Prod.ext hfst h0)
  exact Prod.ext hfst hsnd

private def plainJ0Finset {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌) : Finset (Fin (n + 1)) :=
  Finset.univ.biUnion fun a : Fin (d + 1) ↦
    if (s.obj a).down.1.2 = 0 then {(s.obj a).down.1.1} else ∅

private lemma mem_plainJ0Finset_iff {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌) (j : Fin (n + 1)) :
    j ∈ plainJ0Finset s ↔ ∃ a : Fin (d + 1), (s.obj a).down.1 = (j, 0) := by
  simp only [plainJ0Finset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    by_cases h0 : (s.obj a).down.1.2 = 0
    · simp only [h0, ↓reduceIte, Finset.mem_singleton] at ha
      exact ⟨a, Prod.ext ha.symm h0⟩
    · simp only [h0, ↓reduceIte] at ha; exact False.elim (Finset.notMem_empty j ha)
  · rintro ⟨a, ha⟩
    exact ⟨a, by simp [ha]⟩

private lemma plainJ0Finset_nonempty {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌)) : (plainJ0Finset s).Nonempty :=
  ⟨(s.obj 0).down.1.1, (mem_plainJ0Finset_iff s _).2 ⟨0, Prod.ext rfl (plain_obj_zero_snd s hs)⟩⟩

private def plainMaxJ0 {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌) : Fin (n + 1) :=
  if h : (plainJ0Finset s).Nonempty then (plainJ0Finset s).max' h else 0

private lemma plainMaxJ0_mem {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌)) :
    plainMaxJ0 s ∈ plainJ0Finset s := by
  have hne := plainJ0Finset_nonempty s hs
  unfold plainMaxJ0
  simp only [hne, ↓reduceDIte]
  exact Finset.max'_mem _ _

private lemma le_plainMaxJ0 {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    {j : Fin (n + 1)} (hj : j ∈ plainJ0Finset s) : j ≤ plainMaxJ0 s := by
  have hne : (plainJ0Finset s).Nonempty := ⟨j, hj⟩
  unfold plainMaxJ0
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ j hj

private lemma plainMaxJ0_lt_last {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌)) :
    plainMaxJ0 s < Fin.last n := by
  obtain ⟨a, ha⟩ := (mem_plainJ0Finset_iff s (plainMaxJ0 s)).1 (plainMaxJ0_mem s hs)
  refine lt_of_le_of_ne (Fin.le_last _) fun heq ↦ (s.obj a).down.2 ?_
  rw [ha, heq]

private def plainToggle {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌) : QPlain'.{u} n :=
  ULift.up ⟨(plainMaxJ0 s, 1),
    fun h ↦ absurd (congrArg Prod.snd h) (show (1 : Fin 2) ≠ 0 by decide)⟩

private lemma plainToggle_gt_zero {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌)) :
    s.obj 0 < plainToggle s := by
  have h0 := plain_obj_zero_snd s hs
  have hle : (s.obj 0).down.1.1 ≤ plainMaxJ0 s :=
    le_plainMaxJ0 s ((mem_plainJ0Finset_iff s _).2 ⟨0, Prod.ext rfl h0⟩)
  refine lt_of_le_of_ne ?_ ?_
  · exact ⟨hle, by rw [h0]; exact Fin.zero_le _⟩
  · intro heq
    have h2 : (s.obj 0).down.1.2 = 1 := congrArg (fun x : QPlain'.{u} n ↦ x.down.1.2) heq
    rw [h0] at h2; exact absurd h2 (by decide)

private lemma plainToggle_lt_last {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌)) :
    plainToggle s < s.obj (Fin.last d) := by
  have hlast := plain_obj_last_eq s hs
  have hlt := plainMaxJ0_lt_last s hs
  refine lt_of_le_of_ne ?_ ?_
  · change (plainMaxJ0 s, (1 : Fin 2)) ≤ (s.obj (Fin.last d)).down.1
    rw [hlast]; exact ⟨hlt.le, le_rfl⟩
  · intro heq
    have h1 : plainMaxJ0 s = (s.obj (Fin.last d)).down.1.1 :=
      congrArg (fun x : QPlain'.{u} n ↦ x.down.1.1) heq
    rw [hlast] at h1; exact (ne_of_lt hlt) h1

private lemma plainToggle_comparable {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (a : Fin (d + 1)) :
    s.obj a ≤ plainToggle s ∨ plainToggle s ≤ s.obj a := by
  by_cases h0 : (s.obj a).down.1.2 = 0
  · left
    have hle : (s.obj a).down.1.1 ≤ plainMaxJ0 s :=
      le_plainMaxJ0 s ((mem_plainJ0Finset_iff s _).2 ⟨a, Prod.ext rfl h0⟩)
    exact ⟨hle, by rw [h0]; exact Fin.zero_le _⟩
  · have h1 : (s.obj a).down.1.2 = 1 := by
      have : (s.obj a).down.1.2.val < 2 := (s.obj a).down.1.2.isLt
      have hne : (s.obj a).down.1.2.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      exact Fin.ext (by omega)
    rcases le_total (s.obj a).down.1.1 (plainMaxJ0 s) with hle | hge
    · left; exact ⟨hle, by rw [h1]; exact le_rfl⟩
    · right; exact ⟨hge, by rw [h1]; exact le_rfl⟩

private lemma plain_dim_ge_two {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌))
    {idx : Fin (d + 1)} (hidx : s.obj idx = plainToggle s) :
    0 < idx ∧ idx < Fin.last d ∧ 2 ≤ d := by
  have h0 : 0 < idx := by
    by_contra h
    have hi0 : idx = 0 := le_antisymm (not_lt.mp h) (Fin.zero_le idx)
    subst hi0; exact (ne_of_lt (plainToggle_gt_zero s hs)) hidx
  have hl : idx < Fin.last d := by
    by_contra h
    have hil : idx = Fin.last d := le_antisymm (Fin.le_last idx) (not_lt.mp h)
    subst hil; exact (ne_of_gt (plainToggle_lt_last s hs)) hidx
  exact ⟨h0, hl, by omega⟩

private lemma plain_delete_notMem {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d + 1⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d + 1⦌))
    {idx : Fin (d + 2)} (hidx : s.obj idx = plainToggle s) :
    (nerve (QPlain'.{u} n)).δ idx s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌) := by
  obtain ⟨h0, _, _⟩ := plain_dim_ge_two s hs hidx
  have h0_mem : s.obj 0 = ((nerve (QPlain'.{u} n)).δ idx s).obj 0 := by
    change s.obj 0 = s.obj (idx.succAbove 0)
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using h0)]; rfl
  rintro (hR | ⟨k, hk⟩)
  · have h1 := hR 0
    rw [← h0_mem, plain_obj_zero_snd s hs] at h1
    exact absurd h1 (by decide)
  · have hk_in : ∃ a : Fin (d + 2), (s.obj a).down.1.1 = k := by
      by_contra h; push Not at h; exact hs (Or.inr ⟨k, h⟩)
    obtain ⟨a, ha⟩ := hk_in
    have ha_eq : a = idx := by
      by_contra hne
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hne
      exact hk b ha
    subst a
    have hk_eq : k = plainMaxJ0 s := ha.symm.trans (congrArg (fun x ↦ x.down.1.1) hidx)
    subst hk_eq
    obtain ⟨b, hb⟩ := (mem_plainJ0Finset_iff s (plainMaxJ0 s)).1 (plainMaxJ0_mem s hs)
    have hne : b ≠ idx := fun h ↦ by
      subst b
      have h2 : (s.obj idx).down.1.2 = 1 := congrArg (fun x ↦ x.down.1.2) hidx
      rw [hb] at h2; dsimp only at h2; exact absurd h2 (by decide)
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
    exact hk b' (by change (s.obj (idx.succAbove b')).down.1.1 = _; rw [hb])

private lemma plain_delete_maxJ0 {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d + 1⦌)
    {idx : Fin (d + 2)} (hidx : s.obj idx = plainToggle s) :
    plainMaxJ0 ((nerve (QPlain'.{u} n)).δ idx s) = plainMaxJ0 s := by
  have hset : plainJ0Finset ((nerve (QPlain'.{u} n)).δ idx s) = plainJ0Finset s := by
    ext j
    simp only [mem_plainJ0Finset_iff]
    constructor
    · rintro ⟨b, hb⟩; exact ⟨idx.succAbove b, hb⟩
    · rintro ⟨a, ha⟩
      have hne : a ≠ idx := fun h ↦ by
        subst a
        have h2 : (s.obj idx).down.1.2 = 1 := congrArg (fun x ↦ x.down.1.2) hidx
        rw [ha] at h2; dsimp only at h2; exact absurd h2 (by decide)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨b, ha⟩
  unfold plainMaxJ0; rw [hset]

private lemma plain_delete_toggle {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d + 1⦌)
    {idx : Fin (d + 2)} (hidx : s.obj idx = plainToggle s) :
    plainToggle ((nerve (QPlain'.{u} n)).δ idx s) = plainToggle s := by
  apply QPlain'.toQ_injective n
  exact ULift.ext (Prod.ext (plain_delete_maxJ0 s hidx) rfl)

private lemma exists_insert_plainToggle {n d : ℕ} (s : (nerve (QPlain'.{u} n)) _⦋d⦌)
    (hs : s ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d⦌))
    (hsND : s ∈ (nerve (QPlain'.{u} n)).nonDegenerate d)
    (hnot : plainToggle s ∉ Set.range s.obj) :
    ∃ (t : (nerve (QPlain'.{u} n)) _⦋d + 1⦌) (idx : Fin (d + 2)),
      t ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d + 1⦌) ∧
      t ∈ (nerve (QPlain'.{u} n)).nonDegenerate (d + 1) ∧
      t.obj idx = plainToggle t ∧
      (nerve (QPlain'.{u} n)).δ idx t = s := by
  let v : QPlain'.{u} n := plainToggle s
  obtain ⟨t, idx, htND, ht_idx, _, hδ⟩ :=
    exists_nerve_insert s hsND v (plainToggle_gt_zero s hs) (plainToggle_lt_last s hs)
      (plainToggle_comparable s) hnot
  have ht_notMem : t ∉ (KPlainSubcomplex.{u} n).obj (op ⦋d + 1⦌) := fun htK ↦
    hs (hδ ▸ (KPlainSubcomplex.{u} n).map (SimplexCategory.δ idx).op htK)
  have ht_set : plainJ0Finset t = plainJ0Finset s := by
    ext j
    simp only [mem_plainJ0Finset_iff]
    constructor
    · rintro ⟨a, ha⟩
      have hne : a ≠ idx := fun h ↦ by
        subst a
        have h2 : (t.obj idx).down.1.2 = 1 := congrArg (fun x ↦ x.down.1.2) ht_idx
        rw [ha] at h2; dsimp only at h2; exact absurd h2 (by decide)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨b, by rw [← hδ]; exact ha⟩
    · rintro ⟨b, hb⟩
      exact ⟨idx.succAbove b, by
        change (((nerve (QPlain'.{u} n)).δ idx t).obj b).down.1 = _
        rw [hδ]; exact hb⟩
  have ht_tv : plainToggle t = v := by
    apply QPlain'.toQ_injective n
    exact ULift.ext (Prod.ext
      (by change plainMaxJ0 t = plainMaxJ0 s; unfold plainMaxJ0; rw [ht_set]) rfl)
  exact ⟨t, idx, ht_notMem, htND, ht_idx.trans ht_tv.symm, hδ⟩

private lemma kplain_dim_eq {n : ℕ}
    (s : { x : (KPlainSubcomplex.{u} n).N // plainToggle x.simplex ∈ Set.range x.simplex.obj }) :
    s.1.dim = s.1.dim - 1 + 1 := by
  obtain ⟨idx, hidx⟩ := s.2
  have hge := (plain_dim_ge_two s.1.simplex s.1.notMem hidx).2.2
  omega

private lemma kplain_cast_mem_toggle {n : ℕ} (x : (KPlainSubcomplex.{u} n).N)
    (hmem : plainToggle x.simplex ∈ Set.range x.simplex.obj)
    {d : ℕ} (hd : x.dim = d) :
    ∃ idx : Fin (d + 1), (x.cast hd).simplex.obj idx = plainToggle (x.cast hd).simplex := by
  rcases x with ⟨⟨⟨d', sx⟩, hxND⟩, hxNM⟩
  dsimp only at hd
  subst hd
  exact hmem

private lemma plainToggle_eq_of_sMk_eq {n d₁ d₂ : ℕ}
    {s₁ : (nerve (QPlain'.{u} n)) _⦋d₁⦌} {s₂ : (nerve (QPlain'.{u} n)) _⦋d₂⦌}
    (h : SSet.S.mk s₁ = SSet.S.mk s₂) :
    plainToggle s₁ = plainToggle s₂ := by
  cases h; rfl

private lemma mem_range_plainToggle_of_sMk_eq {n d₁ d₂ : ℕ}
    {s₁ : (nerve (QPlain'.{u} n)) _⦋d₁⦌} {s₂ : (nerve (QPlain'.{u} n)) _⦋d₂⦌}
    (h : SSet.S.mk s₁ = SSet.S.mk s₂)
    (hm : plainToggle s₁ ∈ Set.range s₁.obj) :
    plainToggle s₂ ∈ Set.range s₂.obj := by
  cases h; exact hm

private noncomputable def kPlainPairingCore (n : ℕ) :
    (KPlainSubcomplex.{u} n).PairingCore where
  ι := { x : (KPlainSubcomplex.{u} n).N // plainToggle x.simplex ∈ Set.range x.simplex.obj }
  dim s := s.1.dim - 1
  simplex s := (s.1.cast (kplain_dim_eq s)).simplex
  index s := (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose
  nonDegenerate₁ s := (s.1.cast (kplain_dim_eq s)).nonDegenerate
  nonDegenerate₂ s := nonDegenerate_δ (s.1.cast (kplain_dim_eq s)).nonDegenerate _
  notMem₁ s := (s.1.cast (kplain_dim_eq s)).notMem
  notMem₂ s :=
    plain_delete_notMem (s.1.cast (kplain_dim_eq s)).simplex (s.1.cast (kplain_dim_eq s)).notMem
      (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose_spec
  injective_type₁' {s t} h := by
    apply Subtype.ext
    rw [Subcomplex.N.ext_iff, SSet.N.ext_iff]
    have hs : s.1.toS = SSet.S.mk (s.1.cast (kplain_dim_eq s)).simplex :=
      congrArg (fun x : (KPlainSubcomplex.{u} n).N ↦ x.toS)
        (Subcomplex.N.cast_eq_self s.1 (kplain_dim_eq s)).symm
    have ht : t.1.toS = SSet.S.mk (t.1.cast (kplain_dim_eq t)).simplex :=
      congrArg (fun x : (KPlainSubcomplex.{u} n).N ↦ x.toS)
        (Subcomplex.N.cast_eq_self t.1 (kplain_dim_eq t)).symm
    exact hs.trans (h.trans ht.symm)
  injective_type₂' {s t} h := by
    let xs := s.1.cast (kplain_dim_eq s)
    let xt := t.1.cast (kplain_dim_eq t)
    let idxS := (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose
    let idxT := (kplain_cast_mem_toggle t.1 t.2 (kplain_dim_eq t)).choose
    have hidxS : xs.simplex.obj idxS = plainToggle xs.simplex :=
      (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose_spec
    have hidxT : xt.simplex.obj idxT = plainToggle xt.simplex :=
      (kplain_cast_mem_toggle t.1 t.2 (kplain_dim_eq t)).choose_spec
    have hrange_eq : Set.range ((nerve (QPlain'.{u} n)).δ idxS xs.simplex).obj =
        Set.range ((nerve (QPlain'.{u} n)).δ idxT xt.simplex).obj := by
      have heqS : Subcomplex.ofSimplex ((nerve (QPlain'.{u} n)).δ idxS xs.simplex) =
          Subcomplex.ofSimplex ((nerve (QPlain'.{u} n)).δ idxT xt.simplex) := by
        rw [SSet.S.ofSimplex_eq_subcomplex_mk, SSet.S.ofSimplex_eq_subcomplex_mk, h]
      exact Set.Subset.antisymm
        ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).1 heqS.le)
        ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).1 heqS.ge)
    have htv_eq : plainToggle xs.simplex = plainToggle xt.simplex :=
      (plain_delete_toggle xs.simplex hidxS).symm.trans
        ((plainToggle_eq_of_sMk_eq h).trans (plain_delete_toggle xt.simplex hidxT))
    have hrange1 : Set.range xs.simplex.obj =
        insert (plainToggle xs.simplex)
          (Set.range ((nerve (QPlain'.{u} n)).δ idxS xs.simplex).obj) := by
      ext q
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases ha : a = idxS
        · left; rw [ha, hidxS]
        · right; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha; exact ⟨b, rfl⟩
      · rintro (rfl | ⟨b, rfl⟩)
        · exact ⟨idxS, hidxS⟩
        · exact ⟨idxS.succAbove b, rfl⟩
    have hrange2 : Set.range xt.simplex.obj =
        insert (plainToggle xt.simplex)
          (Set.range ((nerve (QPlain'.{u} n)).δ idxT xt.simplex).obj) := by
      ext q
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases ha : a = idxT
        · left; rw [ha, hidxT]
        · right; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha; exact ⟨b, rfl⟩
      · rintro (rfl | ⟨b, rfl⟩)
        · exact ⟨idxT, hidxT⟩
        · exact ⟨idxT.succAbove b, rfl⟩
    have hreq : Set.range xs.simplex.obj = Set.range xt.simplex.obj := by
      rw [hrange1, hrange2, htv_eq, hrange_eq]
    have hle1 : xs ≤ xt := by
      rw [Subcomplex.N.le_iff, SSet.N.le_iff]
      exact (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hreq.le
    have hle2 : xt ≤ xs := by
      rw [Subcomplex.N.le_iff, SSet.N.le_iff]
      exact (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hreq.ge
    apply Subtype.ext
    rw [← Subcomplex.N.cast_eq_self s.1 (kplain_dim_eq s),
      ← Subcomplex.N.cast_eq_self t.1 (kplain_dim_eq t)]
    exact le_antisymm hle1 hle2
  type₁_ne_type₂' s t h := by
    let xs := s.1.cast (kplain_dim_eq s)
    let xt := t.1.cast (kplain_dim_eq t)
    let idxS := (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose
    let idxT := (kplain_cast_mem_toggle t.1 t.2 (kplain_dim_eq t)).choose
    have hidxS : xs.simplex.obj idxS = plainToggle xs.simplex :=
      (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose_spec
    have hidxT : xt.simplex.obj idxT = plainToggle xt.simplex :=
      (kplain_cast_mem_toggle t.1 t.2 (kplain_dim_eq t)).choose_spec
    have hmem : plainToggle ((nerve (QPlain'.{u} n)).δ idxT xt.simplex) ∈
        Set.range ((nerve (QPlain'.{u} n)).δ idxT xt.simplex).obj :=
      mem_range_plainToggle_of_sMk_eq h ⟨idxS, hidxS⟩
    rw [plain_delete_toggle xt.simplex hidxT] at hmem
    rcases hmem with ⟨b, hb⟩
    change xt.simplex.obj (idxT.succAbove b) = _ at hb
    have hinj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_injective xt.simplex).1 xt.nonDegenerate
    exact Fin.succAbove_ne idxT b (hinj (hb.trans hidxT.symm))
  surjective' x := by
    by_cases hmem : plainToggle x.simplex ∈ Set.range x.simplex.obj
    · refine ⟨⟨x, hmem⟩, Or.inl ?_⟩
      exact congrArg (fun y : (KPlainSubcomplex.{u} n).N ↦ y.toS)
        (Subcomplex.N.cast_eq_self x (kplain_dim_eq ⟨x, hmem⟩)).symm
    · obtain ⟨t, idx, htNM, htND, htidx, hδ⟩ :=
        exists_insert_plainToggle x.simplex x.notMem x.nonDegenerate hmem
      let xt : (KPlainSubcomplex.{u} n).N := Subcomplex.N.mk t htND htNM
      have hxt_mem : plainToggle xt.simplex ∈ Set.range xt.simplex.obj := ⟨idx, htidx⟩
      refine ⟨⟨xt, hxt_mem⟩, Or.inr ?_⟩
      have hspec : t.obj (kplain_cast_mem_toggle xt hxt_mem (kplain_dim_eq ⟨xt, hxt_mem⟩)).choose =
          plainToggle t :=
        (kplain_cast_mem_toggle xt hxt_mem (kplain_dim_eq ⟨xt, hxt_mem⟩)).choose_spec
      have hidx_eq :
          (kplain_cast_mem_toggle xt hxt_mem (kplain_dim_eq ⟨xt, hxt_mem⟩)).choose = idx :=
        (PartialOrder.mem_nerve_nonDegenerate_iff_injective t).1 htND (hspec.trans htidx.symm)
      change x.toS = SSet.S.mk ((nerve (QPlain'.{u} n)).δ _ t)
      rw [hidx_eq, hδ]

private instance kPlainPairingCore_isInner (n : ℕ) : (kPlainPairingCore.{u} n).IsInner where
  ne_zero s :=
    ne_of_gt (plain_dim_ge_two _ ((kPlainPairingCore.{u} n).notMem₁ s)
      (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose_spec).1
  ne_last s :=
    ne_of_lt (plain_dim_ge_two _ ((kPlainPairingCore.{u} n).notMem₁ s)
      (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose_spec).2.1

private noncomputable def kPlainRank {n : ℕ} (s : (kPlainPairingCore.{u} n).ι) : ℕ × ℕ :=
  ((plainMaxJ0 ((kPlainPairingCore.{u} n).simplex s)).val, s.1.dim)

private abbrev Lex2 : (ℕ × ℕ) → (ℕ × ℕ) → Prop := Prod.Lex (· < ·) (· < ·)

private lemma wf_Lex2 : WellFounded Lex2 := WellFounded.prod_lex wellFounded_lt wellFounded_lt

private instance kPlainPairingCore_isRegular (n : ℕ) : (kPlainPairingCore.{u} n).IsRegular where
  wf := by
    refine Subrelation.wf (r := InvImage Lex2 (kPlainRank (n := n))) ?_ (InvImage.wf _ wf_Lex2)
    intro s t ⟨hne, hlt⟩
    let P := kPlainPairingCore.{u} n
    have hsub : Set.range (P.type₂ s).simplex.obj ⊆ Set.range (P.type₁ t).simplex.obj :=
      (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).1
        (SSet.N.le_iff.1 (Subcomplex.N.le_iff.1 hlt.le))
    have hidxS : (P.simplex s).obj (P.index s) = plainToggle (P.simplex s) :=
      (kplain_cast_mem_toggle s.1 s.2 (kplain_dim_eq s)).choose_spec
    have hidxT : (P.simplex t).obj (P.index t) = plainToggle (P.simplex t) :=
      (kplain_cast_mem_toggle t.1 t.2 (kplain_dim_eq t)).choose_spec
    have hmax_le : plainMaxJ0 (P.simplex s) ≤ plainMaxJ0 (P.simplex t) := by
      rw [← plain_delete_maxJ0 (P.simplex s) hidxS]
      obtain ⟨a, ha⟩ := (mem_plainJ0Finset_iff (P.type₂ s).simplex _).1
        (plainMaxJ0_mem (P.type₂ s).simplex (P.notMem₂ s))
      obtain ⟨b, hb⟩ := hsub ⟨a, rfl⟩
      exact le_plainMaxJ0 (P.simplex t) ((mem_plainJ0Finset_iff (P.simplex t) _).2
        ⟨b, (congrArg (fun x ↦ x.down.1) hb).trans ha⟩)
    rcases lt_or_eq_of_le hmax_le with hJlt | hJeq
    · exact Prod.Lex.left _ _ hJlt
    · have htv : plainToggle (P.simplex s) = plainToggle (P.simplex t) := by
        apply QPlain'.toQ_injective n; exact ULift.ext (Prod.ext hJeq rfl)
      have hsub2 : Set.range (P.type₂ s).simplex.obj ⊆ Set.range (P.type₂ t).simplex.obj := by
        rintro q ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := hsub ⟨a, rfl⟩
        have hbne : b ≠ P.index t := fun heq ↦ by
          subst heq
          have h1 : (P.type₂ s).simplex.obj a = plainToggle (P.simplex s) :=
            hb.symm.trans (hidxT.trans htv.symm)
          have h2 : (P.simplex s).obj ((P.index s).succAbove a) =
              (P.simplex s).obj (P.index s) := h1.trans hidxS.symm
          exact Fin.succAbove_ne (P.index s) a
            ((PartialOrder.mem_nerve_nonDegenerate_iff_injective (P.simplex s)).1
              (P.nonDegenerate₁ s) h2)
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbne
        exact ⟨b', hb⟩
      have hle2 : P.type₂ s ≤ P.type₂ t := by
        rw [Subcomplex.N.le_iff, SSet.N.le_iff]
        exact (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 hsub2
      have hlt2 : P.type₂ s < P.type₂ t :=
        lt_of_le_of_ne hle2 fun heq ↦ hne (P.injective_type₂ heq)
      have hdimlt : (P.type₂ s).dim < (P.type₂ t).dim :=
        SSet.N.dim_lt_of_lt (Subcomplex.N.lt_iff.1 hlt2)
      have hds := kplain_dim_eq s; have hdt := kplain_dim_eq t
      change s.1.dim - 1 < t.1.dim - 1 at hdimlt
      change Lex2 (kPlainRank s) (kPlainRank t)
      unfold kPlainRank; dsimp only
      rw [congrArg Fin.val hJeq]
      exact Prod.Lex.right _ (by omega)

/-- For every `n : ℕ`, the inclusion
`(KPlainSubcomplex.{u} n).ι : KPlainSubcomplex n ⟶ nerve (QPlain' n)` is an inner anodyne
extension. -/
theorem innerAnodyneExtensions_KPlainSubcomplex (n : ℕ) :
    innerAnodyneExtensions (KPlainSubcomplex.{u} n).ι :=
  (kPlainPairingCore.{u} n).pairing.innerAnodyneExtensions

end KPlainPairing

end SSet
