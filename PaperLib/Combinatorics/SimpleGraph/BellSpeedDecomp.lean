module

public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedShelah
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Bipartite Shelah-Rank Decomposition and Bounded-Degree Flips Below the Bell Threshold

This module proves the bipartite Shelah-rank bounded-degree decomposition lemma and combines it
with the unipartite cochromatic lemma of `HereditarySpeedShelah` to establish the main structural
decomposition theorem below the Bell-number speed threshold under standard Lean axioms: every
finite simple graph avoiding the thirteen Bell-jump obstruction patterns admits a bounded-color
symmetric flip to a graph of uniformly bounded maximum degree.

## Main definitions

* `PaperLib.SimpleGraph.IsBipBoundedDegOrCodeg`: two-sided bounded degree or bounded co-degree
  between two finite vertex sets.

## Main results

* `PaperLib.SimpleGraph.exists_bounded_degree_complementation_of_avoiding_bell_obstructions`:
  for all `c, t : ℕ`, there exist `K, Δ : ℕ` with `1 ≤ K` such that every finite graph `G`
  satisfying `AvoidsBellObstructions G c t` admits a `K`-coloring `col` and a symmetric flip matrix
  `M : Fin K → Fin K → Bool` whose flipped graph has maximum degree at most `Δ`.

## References

* J. Balogh, B. Bollobás, and D. Weinreich, "A Jump to the Bell Number for Hereditary Graph
  Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48,
  `doi:10.1016/j.jctb.2005.02.005`.
* A. Atminas, A. Collins, J. Foniok, and V. V. Lozin, "Deciding the Bell Number for Hereditary
  Graph Properties", *SIAM J. Discrete Math.* **30**:1 (2016), 322–338,
  `doi:10.1137/15M1009992`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators

/-! ### 1. Two-Sided Bounded Degree / Co-Degree and Double Counting -/

/-- Two finite vertex subsets `A, B` satisfy `IsBipBoundedDegOrCodeg G A B Δ` if the bipartite
graph between `A` and `B` has two-sided maximum degree at most `Δ` or two-sided maximum co-degree
at most `Δ`. -/
@[expose]
def IsBipBoundedDegOrCodeg {V : Type*} (G : SimpleGraph V) (A B : Finset V) (Δ : ℕ) : Prop := by
  classical
  exact
    ((∀ x ∈ A, (B.filter fun y ↦ G.Adj x y).card ≤ Δ) ∧
     (∀ y ∈ B, (A.filter fun x ↦ G.Adj x y).card ≤ Δ)) ∨
    ((∀ x ∈ A, (B.filter fun y ↦ ¬G.Adj x y).card ≤ Δ) ∧
     (∀ y ∈ B, (A.filter fun x ↦ ¬G.Adj x y).card ≤ Δ))

private lemma isBipBoundedDegOrCodeg_symm {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    {Δ : ℕ} (h : IsBipBoundedDegOrCodeg G A B Δ) : IsBipBoundedDegOrCodeg G B A Δ := by
  classical
  have hc1 (S : Finset V) (u : V) :
      (S.filter fun v ↦ G.Adj v u) = (S.filter fun v ↦ G.Adj u v) := by
    ext v; simp [G.adj_comm]
  have hc2 (S : Finset V) (u : V) :
      (S.filter fun v ↦ ¬G.Adj v u) = (S.filter fun v ↦ ¬G.Adj u v) := by
    ext v; simp [G.adj_comm]
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl ⟨fun y hy ↦ by rw [← hc1]; exact hB y hy, fun x hx ↦ by rw [hc1]; exact hA x hx⟩
  · exact Or.inr ⟨fun y hy ↦ by rw [← hc2]; exact hB y hy, fun x hx ↦ by rw [hc2]; exact hA x hx⟩

private lemma isBipBoundedDegOrCodeg_mono {V : Type*} {G : SimpleGraph V}
    {A' A B' B : Finset V} {Δ₁ Δ₂ : ℕ} (hA : A' ⊆ A) (hB : B' ⊆ B) (hΔ : Δ₁ ≤ Δ₂)
    (h : IsBipBoundedDegOrCodeg G A B Δ₁) : IsBipBoundedDegOrCodeg G A' B' Δ₂ := by
  classical
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl
      ⟨fun x hx ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hB)).trans
        ((h1 x (hA hx)).trans hΔ),
       fun y hy ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hA)).trans
        ((h2 y (hB hy)).trans hΔ)⟩
  · exact Or.inr
      ⟨fun x hx ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hB)).trans
        ((h1 x (hA hx)).trans hΔ),
       fun y hy ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hA)).trans
        ((h2 y (hB hy)).trans hΔ)⟩

private lemma isBipBoundedDegOrCodeg_compl_of_disjoint {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {Δ : ℕ} (hdisj : Disjoint A B)
    (h : IsBipBoundedDegOrCodeg Gᶜ A B Δ) : IsBipBoundedDegOrCodeg G A B Δ := by
  classical
  have hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy heq ↦
    Finset.disjoint_left.mp hdisj hx (heq ▸ hy)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr
      ⟨fun x hx ↦ le_of_eq_of_le (by
          congr 1; ext y; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
          exact ⟨fun ⟨hy, hn⟩ ↦ ⟨hy, hAB x hx y hy, hn⟩, fun ⟨hy, _, hn⟩ ↦ ⟨hy, hn⟩⟩) (h1 x hx),
       fun y hy ↦ le_of_eq_of_le (by
          congr 1; ext x; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
          exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, hAB x hx y hy, hn⟩, fun ⟨hx, _, hn⟩ ↦ ⟨hx, hn⟩⟩) (h2 y hy)⟩
  · exact Or.inl
      ⟨fun x hx ↦ le_of_eq_of_le (by
          congr 1; ext y; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
          exact ⟨fun ⟨hy, ha⟩ ↦ ⟨hy, fun h ↦ h.2 ha⟩,
            fun ⟨hy, hn⟩ ↦ ⟨hy, by have := hAB x hx y hy; tauto⟩⟩) (h1 x hx),
       fun y hy ↦ le_of_eq_of_le (by
          congr 1; ext x; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
          exact ⟨fun ⟨hx, ha⟩ ↦ ⟨hx, fun h ↦ h.2 ha⟩,
            fun ⟨hx, hn⟩ ↦ ⟨hx, by have := hAB x hx y hy; tauto⟩⟩) (h2 y hy)⟩

private lemma isBipBoundedDegOrCodeg_of_deg_and_codeg {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {A B : Finset V} {M₁ M₂ : ℕ}
    (hBdeg : ∀ y ∈ B, (A.filter fun x ↦ G.Adj x y).card ≤ M₁)
    (hAcodeg : ∀ x ∈ A, (B.filter fun y ↦ ¬G.Adj x y).card ≤ M₂) :
    IsBipBoundedDegOrCodeg G A B (2 * max M₁ M₂) := by
  classical
  have hBdeg' : ∀ y ∈ B, (A.filter fun x ↦ G.Adj x y).card ≤ M₁ := fun y hy ↦ by convert hBdeg y hy
  have hAcodeg' : ∀ x ∈ A, (B.filter fun y ↦ ¬G.Adj x y).card ≤ M₂ :=
    fun x hx ↦ by convert hAcodeg x hx
  let M := max M₁ M₂
  have hM1 : M₁ ≤ M := le_max_left _ _
  have hM2 : M₂ ≤ M := le_max_right _ _
  by_cases hBsmall : B.card ≤ 2 * M
  · refine Or.inl
      ⟨fun x _ ↦ by convert (Finset.card_le_card (Finset.filter_subset _ _)).trans hBsmall,
       fun y hy ↦ by convert (hBdeg' y hy).trans (by omega : M₁ ≤ 2 * max M₁ M₂)⟩
  · have hsum_eq : (∑ x ∈ A, (B.filter fun y ↦ G.Adj x y).card) =
        ∑ y ∈ B, (A.filter fun x ↦ G.Adj x y).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hupper : (∑ y ∈ B, (A.filter fun x ↦ G.Adj x y).card) ≤ B.card * M := by
      calc (∑ y ∈ B, (A.filter fun x ↦ G.Adj x y).card)
          ≤ ∑ _y ∈ B, M := Finset.sum_le_sum fun y hy ↦ (hBdeg' y hy).trans hM1
        _ = B.card * M := by simp
    have hlower : A.card * (B.card - M) ≤ ∑ x ∈ A, (B.filter fun y ↦ G.Adj x y).card := by
      calc A.card * (B.card - M) = ∑ _x ∈ A, (B.card - M) := by simp
        _ ≤ ∑ x ∈ A, (B.filter fun y ↦ G.Adj x y).card := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hpart : (B.filter fun y ↦ G.Adj x y).card +
              (B.filter fun y ↦ ¬G.Adj x y).card = B.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
            · rw [Finset.disjoint_left]; intro y h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have := (hAcodeg' x hx).trans hM2
          omega
    have hAsmall : A.card ≤ 2 * M := by
      have hineq : A.card * (B.card - M) ≤ B.card * M := hlower.trans (hsum_eq ▸ hupper)
      have hBM : M < B.card - M := by omega
      by_contra hgt
      push Not at hgt
      have hmul1 : 2 * M * (B.card - M) < A.card * (B.card - M) :=
        Nat.mul_lt_mul_of_pos_right hgt (by omega)
      have hBsplit : B.card = (B.card - M) + M := by omega
      have hmul2 : B.card * M ≤ 2 * M * (B.card - M) := by nlinarith
      omega
    refine Or.inr
      ⟨fun x hx ↦ by convert (hAcodeg' x hx).trans (by omega : M₂ ≤ 2 * max M₁ M₂),
       fun y _ ↦ by convert (Finset.card_le_card (Finset.filter_subset _ _)).trans hAsmall⟩

/-! ### 2. Reusable Bipartite Greedy Star-Extraction Decomposition -/

private lemma exists_bip_greedy_decomp (c t : ℕ) :
    ∃ L M : ℕ, ∀ {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      AvoidsBellObstructions G c t →
      ∀ (A B : Finset V) (τA τB : Bool),
        Disjoint A B → IsHomogeneous G A τA → IsHomogeneous G B τB →
        ∃ (k : ℕ) (ys : Fin k → V) (As : Fin k → Finset V) (A_rem : Finset V),
          k < L ∧ (∀ i, ys i ∈ B) ∧ A_rem ⊆ A ∧
          (∀ i, As i ⊆ A.filter fun x ↦ G.Adj x (ys i)) ∧
          (∀ x ∈ A, x ∈ A_rem ∨ ∃ i : Fin k, x ∈ As i) ∧
          (∀ y ∈ B, (A_rem.filter fun x ↦ G.Adj x y).card < M) := by
  obtain ⟨L₀, M₀, hcontra⟩ := false_of_extracted_bip_stars c t
  let M : ℕ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨L₀ + 1, M, fun {V} _ {G} _ hav A B τA τB hdisjAB hAhom hBhom ↦ ?_⟩
  classical
  have hloop : ∀ (r : ℕ) (A_cur : Finset V), A_cur ⊆ A →
      (∃ (ys : Fin r → V) (W : Fin r → Finset V),
        Function.Injective ys ∧ (∀ i, ys i ∈ B) ∧ (∀ i, W i ⊆ A_cur) ∧
        (∀ i, M ≤ (W i).card) ∧ (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
        (∀ i, ∀ w ∈ W i, G.Adj (ys i) w) ∧
        (∀ i j, i < j → ∀ w ∈ W j, ¬G.Adj (ys i) w)) ∨
      (∃ (k : ℕ) (ys : Fin k → V) (As : Fin k → Finset V) (A_rem : Finset V),
        k ≤ r ∧ (∀ i, ys i ∈ B) ∧ A_rem ⊆ A_cur ∧
        (∀ i, As i ⊆ A_cur.filter fun x ↦ G.Adj x (ys i)) ∧
        (∀ x ∈ A_cur, x ∈ A_rem ∨ ∃ i : Fin k, x ∈ As i) ∧
        (∀ y ∈ B, (A_rem.filter fun x ↦ G.Adj x y).card < M)) := by
    intro r
    induction r with
    | zero =>
      intro _ _
      exact Or.inl ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ r ih =>
      intro A_cur hAsub
      by_cases hhigh : ∃ y ∈ B, M ≤ (A_cur.filter fun x ↦ G.Adj x y).card
      · obtain ⟨y₀, hy₀B, hy₀deg⟩ := hhigh
        let W₀ := A_cur.filter fun x ↦ G.Adj x y₀
        let A_next := A_cur.filter fun x ↦ ¬G.Adj x y₀
        have hAnext_sub : A_next ⊆ A_cur := Finset.filter_subset _ _
        rcases ih A_next (hAnext_sub.trans hAsub) with
          ⟨ys, W, hys_inj, hysB, hWA, hWcard, hWdisj, hcomp, hanti⟩ |
          ⟨k, ys, As, A_rem, hk, hysB, hArem_sub, hAs_sub, hcov, hdeg⟩
        · have hy₀_ne : ∀ j : Fin r, y₀ ≠ ys j := fun j heq ↦ by
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le hMpos (hWcard j))
            exact (Finset.mem_filter.mp (hWA j hw)).2 ((heq ▸ hcomp j w hw).symm)
          refine Or.inl ⟨Fin.cons y₀ ys, Fin.cons W₀ W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun k hk ↦ (hy₀_ne k hk).elim) j)
              (fun i' ↦ Fin.cases (fun hk ↦ (hy₀_ne i' hk.symm).elim)
                (fun j' hk ↦ congrArg Fin.succ (hys_inj hk)) j) i hij
          · intro i; exact Fin.cases hy₀B hysB i
          · intro i
            exact Fin.cases (Finset.filter_subset _ _) (fun j ↦ (hWA j).trans hAnext_sub) i
          · intro i; exact Fin.cases hy₀deg hWcard i
          · intro i j hij
            refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun k _ ↦ ?_) j)
              (fun i' ↦ Fin.cases (fun _ ↦ ?_)
                (fun j' h ↦ hWdisj i' j' (fun e ↦ h (congrArg Fin.succ e))) j) i hij
            · rw [Finset.disjoint_left]; intro x hx0 hxk
              exact (Finset.mem_filter.mp (hWA k hxk)).2 (Finset.mem_filter.mp hx0).2
            · rw [Finset.disjoint_left]; intro x hxk hx0
              exact (Finset.mem_filter.mp (hWA i' hxk)).2 (Finset.mem_filter.mp hx0).2
          · intro i
            exact Fin.cases (fun w hw ↦ (Finset.mem_filter.mp hw).2.symm) hcomp i
          · intro i j hij
            refine Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun k _ w hw ↦ ?_) j)
              (fun i' ↦ Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _))
                (fun j' h ↦ hanti i' j' (Fin.succ_lt_succ_iff.mp h)) j) i hij
            exact fun hadj ↦ (Finset.mem_filter.mp (hWA k hw)).2 hadj.symm
        · refine Or.inr ⟨k + 1, Fin.cons y₀ ys, Fin.cons W₀ As, A_rem, by omega,
            fun i ↦ Fin.cases hy₀B hysB i, hArem_sub.trans hAnext_sub, ?_, ?_, hdeg⟩
          · intro i
            refine Fin.cases Finset.Subset.rfl (fun j ↦ ?_) i
            exact (hAs_sub j).trans (Finset.filter_subset_filter _ hAnext_sub)
          · intro x hx
            by_cases hadj : G.Adj x y₀
            · exact Or.inr ⟨0, Finset.mem_filter.mpr ⟨hx, hadj⟩⟩
            · rcases hcov x (Finset.mem_filter.mpr ⟨hx, hadj⟩) with hrem | ⟨i, hi⟩
              · exact Or.inl hrem
              · exact Or.inr ⟨i.succ, hi⟩
      · push Not at hhigh
        exact Or.inr ⟨0, Fin.elim0, Fin.elim0, A_cur, Nat.zero_le _, fun i ↦ i.elim0,
          Finset.Subset.rfl, fun i ↦ i.elim0, fun _ hx ↦ Or.inl hx, hhigh⟩
  rcases hloop L₀ A Finset.Subset.rfl with
    ⟨ys, W, hys_inj, hysB, hWA, hWcard, hWdisj, hcomp, hanti⟩ |
    ⟨k, ys, As, A_rem, hk, hysB, hArem, hAs, hcov, hdeg⟩
  · exact (hcontra hav A B τA τB ys W hdisjAB hAhom hBhom hys_inj hysB hWA
      (fun i ↦ (le_max_left M₀ 1).trans (hWcard i)) hWdisj hcomp hanti).elim
  · exact ⟨k, ys, As, A_rem, by omega, hysB, hArem, hAs, hcov, hdeg⟩

/-! ### 3. Bipartite Shelah-Rank Bounded-Degree Decomposition -/

/-- Helper encoding a tuple of colorings into a single `Fin` coloring via `Fintype.equivFin`. -/
private noncomputable def encodeColoring {α : Type*} [Fintype α] : α ≃ Fin (Fintype.card α) :=
  Fintype.equivFin α

/-- Bipartite Shelah-rank induction: if two disjoint homogeneous sets `A, B` in a graph avoiding
Bell obstructions have no splitting trees of heights `rA, rB`, then `A` and `B` can be refined into
a bounded number of pieces so that every pair of pieces has two-sided degree or co-degree at most
`Δ`. -/
private lemma exists_bip_decomp_of_not_hasSplitTree.{u} :
    ∀ (s rA rB c t : ℕ), rA + rB = s →
      ∃ (P Δ : ℕ), 0 < P ∧ ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V)
        (A B : Finset V) (τA τB : Bool),
        AvoidsBellObstructions G c t → Disjoint A B →
        IsHomogeneous G A τA → IsHomogeneous G B τB →
        ¬HasSplitTree G.Adj A B rA → ¬HasSplitTree G.Adj B A rB →
        ∃ (colA : V → Fin P) (colB : V → Fin P),
          ∀ a b : Fin P,
            IsBipBoundedDegOrCodeg G (A.filter fun x ↦ colA x = a)
              (B.filter fun y ↦ colB y = b) Δ := by
  classical
  intro s
  induction s with
  | zero =>
    intro rA rB c t hs
    have hrA : rA = 0 := by omega
    subst hrA
    refine ⟨1, 0, by decide, fun G A B _ _ _ _ _ _ hnotA _ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun a _ ↦ Or.inl ⟨fun x hx ↦ False.elim (hnotA ⟨x, (Finset.mem_filter.mp hx).1⟩),
        fun y _ ↦ by
          have hemp : (A.filter fun _ ↦ (0 : Fin 1) = a) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
              hnotA ⟨x, (Finset.mem_filter.mp hx).1⟩
          exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hemp]; simp)⟩⟩⟩
  | succ s ih =>
    intro rA rB c t hs
    cases rA with
    | zero =>
      refine ⟨1, 0, by decide, fun G A B _ _ _ _ _ _ hnotA _ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0,
        fun a _ ↦ Or.inl ⟨fun x hx ↦ False.elim (hnotA ⟨x, (Finset.mem_filter.mp hx).1⟩),
          fun y _ ↦ by
            have hemp : (A.filter fun _ ↦ (0 : Fin 1) = a) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
                hnotA ⟨x, (Finset.mem_filter.mp hx).1⟩
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hemp]; simp)⟩⟩⟩
    | succ rA' =>
      cases rB with
      | zero =>
        refine ⟨1, 0, by decide, fun G A B _ _ _ _ _ _ _ hnotB ↦ ⟨fun _ ↦ 0, fun _ ↦ 0,
          fun _ b ↦ Or.inl ⟨fun x _ ↦ by
              have hemp : (B.filter fun _ ↦ (0 : Fin 1) = b) = ∅ :=
                Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
                  hnotB ⟨y, (Finset.mem_filter.mp hy).1⟩
              exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hemp]; simp),
            fun y hy ↦ False.elim (hnotB ⟨y, (Finset.mem_filter.mp hy).1⟩)⟩⟩⟩
      | succ rB' =>
        -- Obtain IH bounds for `(rA', rB' + 1)` and `(rA' + 1, rB')` at `c`, `c + 1`, `c + 2`
        obtain ⟨P1, Δ1, hP1, hIH1⟩ := ih rA' (rB' + 1) c t (by omega)
        obtain ⟨P2, Δ2, hP2, hIH2⟩ := ih (rA' + 1) rB' c t (by omega)
        obtain ⟨P3, Δ3, hP3, hIH3⟩ := ih (rA' + 1) rB' (c + 1) t (by omega)
        obtain ⟨P1c, Δ1c, hP1c, hIH1c⟩ := ih rA' (rB' + 1) (c + 1) t (by omega)
        obtain ⟨P2c, Δ2c, hP2c, hIH2c⟩ := ih (rA' + 1) rB' (c + 1) t (by omega)
        obtain ⟨P3c, Δ3c, hP3c, hIH3c⟩ := ih (rA' + 1) rB' (c + 2) t (by omega)
        -- Uniform sparse-right helper parameterized by `c'` and IH triples
        have hsparse_right : ∀ (c' : ℕ) (Pa Δa Pb Δb Pc Δc : ℕ),
            0 < Pa → 0 < Pb → 0 < Pc →
            (∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (τA τB : Bool),
              AvoidsBellObstructions G c' t → Disjoint A B →
              IsHomogeneous G A τA → IsHomogeneous G B τB →
              ¬HasSplitTree G.Adj A B rA' → ¬HasSplitTree G.Adj B A (rB' + 1) →
              ∃ (colA : V → Fin Pa) (colB : V → Fin Pa),
                ∀ a b : Fin Pa, IsBipBoundedDegOrCodeg G (A.filter fun x ↦ colA x = a)
                  (B.filter fun y ↦ colB y = b) Δa) →
            (∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (τA τB : Bool),
              AvoidsBellObstructions G c' t → Disjoint A B →
              IsHomogeneous G A τA → IsHomogeneous G B τB →
              ¬HasSplitTree G.Adj A B (rA' + 1) → ¬HasSplitTree G.Adj B A rB' →
              ∃ (colA : V → Fin Pb) (colB : V → Fin Pb),
                ∀ a b : Fin Pb, IsBipBoundedDegOrCodeg G (A.filter fun x ↦ colA x = a)
                  (B.filter fun y ↦ colB y = b) Δb) →
            (∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (τA τB : Bool),
              AvoidsBellObstructions G (c' + 1) t → Disjoint A B →
              IsHomogeneous G A τA → IsHomogeneous G B τB →
              ¬HasSplitTree G.Adj A B (rA' + 1) → ¬HasSplitTree G.Adj B A rB' →
              ∃ (colA : V → Fin Pc) (colB : V → Fin Pc),
                ∀ a b : Fin Pc, IsBipBoundedDegOrCodeg G (A.filter fun x ↦ colA x = a)
                  (B.filter fun y ↦ colB y = b) Δc) →
            ∃ (Ps Δs : ℕ), 0 < Ps ∧ ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V)
              (A B : Finset V) (τA τB : Bool),
              AvoidsBellObstructions G c' t → Disjoint A B →
              IsHomogeneous G A τA → IsHomogeneous G B τB →
              (∀ y ∈ B, ¬HasSplitTree G.Adj (A.filter fun x ↦ G.Adj x y) B rA') →
              ¬HasSplitTree G.Adj A B (rA' + 1) → ¬HasSplitTree G.Adj B A (rB' + 1) →
              ∃ (colA : V → Fin Ps) (colB : V → Fin Ps),
                ∀ a b : Fin Ps, IsBipBoundedDegOrCodeg G (A.filter fun x ↦ colA x = a)
                  (B.filter fun y ↦ colB y = b) Δs := by
          intro c' Pa Δa Pb Δb Pc Δc hPa hPb hPc hIa hIb hIc
          obtain ⟨L₁, M₁, hgr₁⟩ := exists_bip_greedy_decomp c' t
          obtain ⟨L₂, M₂, hgr₂⟩ := exists_bip_greedy_decomp (c' + 1) t
          -- Type bounds for encoding `colA` and `colB`:
          let TA := (Fin (L₁ + 2)) × Fin Pa × (Fin L₁ → Fin Pb) × (Fin L₂ → Fin Pc)
          let TB := (Fin L₁ → Fin Pa) × Fin (L₁ + 1) × Fin Pb × Fin (L₂ + 1) × Fin Pc
          let Ps := max (Fintype.card TA) (Fintype.card TB) + 1
          let Δs := max Δa (max Δb (max Δc (2 * max M₁ M₂)))
          refine ⟨Ps, Δs, by omega,
            fun {V} _ G A B τA τB hav hdisjAB hAhom hBhom hBsp hnotA hnotB ↦ ?_⟩
          classical
          -- Step 1: greedy extraction from `B` into `A`
          obtain ⟨k, ys, As, A_rem, hkL, hysB, hArem_sub, hAs_sub, hAcov, hArem_deg⟩ :=
            hgr₁ hav A B τA τB hdisjAB hAhom hBhom
          -- Apply `hIa` to each `As i` against `B`
          have hsliceA : ∀ i : Fin k, ∃ (cA : V → Fin Pa) (cB : V → Fin Pa),
              ∀ a b : Fin Pa, IsBipBoundedDegOrCodeg G ((As i).filter fun x ↦ cA x = a)
                (B.filter fun y ↦ cB y = b) Δa := fun i ↦ by
            have hAsA : As i ⊆ A := (hAs_sub i).trans (Finset.filter_subset _ _)
            exact hIa G (As i) B τA τB hav (Finset.disjoint_of_subset_left hAsA hdisjAB)
              (fun u hu v hv ↦ hAhom u (hAsA hu) v (hAsA hv)) hBhom
              (fun ht ↦ hBsp (ys i) (hysB i) (ht.mono (hAs_sub i) Finset.Subset.rfl))
              (fun ht ↦ hnotB (ht.mono Finset.Subset.rfl hAsA))
          choose cA_i cB_i hcAB_i using hsliceA
          -- Step 2: split `A_rem` into `A_sp` (sparse in `B`) and `A_dn` (dense in `B`)
          let A_sp := A_rem.filter fun x ↦
            ¬HasSplitTree G.Adj (B.filter fun y ↦ G.Adj y x) A_rem rB'
          let A_dn := A_rem \ A_sp
          have hAsp_sub : A_sp ⊆ A := (Finset.filter_subset _ _).trans hArem_sub
          have hAdn_sub : A_dn ⊆ A := Finset.sdiff_subset.trans hArem_sub
          -- Step 2a: greedy extraction from `A_sp` into `B` in `G`
          obtain ⟨k₁, xs₁, Bs₁, B_rem₁, hk₁L, hxs₁, hBrem₁_sub, hBs₁_sub, hBcov₁, hBrem₁_deg⟩ :=
            hgr₁ hav B A_sp τB τA (Finset.disjoint_of_subset_left hAsp_sub hdisjAB).symm
              hBhom (fun u hu v hv ↦ hAhom u (hAsp_sub hu) v (hAsp_sub hv))
          have hsliceB₁ : ∀ j : Fin k₁, ∃ (cA : V → Fin Pb) (cB : V → Fin Pb),
              ∀ a b : Fin Pb, IsBipBoundedDegOrCodeg G (A_sp.filter fun x ↦ cA x = a)
                ((Bs₁ j).filter fun y ↦ cB y = b) Δb := fun j ↦ by
            have hBsB : Bs₁ j ⊆ B := (hBs₁_sub j).trans (Finset.filter_subset _ _)
            have hnot_j : ¬HasSplitTree G.Adj (Bs₁ j) A_sp rB' := fun ht ↦
              (Finset.mem_filter.mp (hxs₁ j)).2
                (ht.mono (hBs₁_sub j) (Finset.filter_subset _ _))
            exact hIb G A_sp (Bs₁ j) τA τB hav
              (Finset.disjoint_of_subset_left hAsp_sub
                (Finset.disjoint_of_subset_right hBsB hdisjAB))
              (fun u hu v hv ↦ hAhom u (hAsp_sub hu) v (hAsp_sub hv))
              (fun u hu v hv ↦ hBhom u (hBsB hu) v (hBsB hv))
              (fun ht ↦ hnotA (ht.mono hAsp_sub hBsB)) hnot_j
          choose cA₁ cB₁ hcAB₁ using hsliceB₁
          -- Step 2b: greedy extraction from `A_dn` into `B` in `Gᶜ`
          have hAdn_compl_hom : IsHomogeneous Gᶜ A_dn (!τA) := fun u hu v hv huv ↦ by
            rw [SimpleGraph.compl_adj]
            have h1 := hAhom u (hAdn_sub hu) v (hAdn_sub hv) huv
            cases hτ : τA <;> simp only [hτ, Bool.not_false, Bool.not_true, Bool.false_eq_true,
              iff_false, iff_true] at h1 ⊢
            · exact ⟨huv, h1⟩
            · exact fun h ↦ h.2 h1
          have hB_compl_hom : IsHomogeneous Gᶜ B (!τB) := fun u hu v hv huv ↦ by
            rw [SimpleGraph.compl_adj]
            have h1 := hBhom u hu v hv huv
            cases hτ : τB <;> simp only [hτ, Bool.not_false, Bool.not_true, Bool.false_eq_true,
              iff_false, iff_true] at h1 ⊢
            · exact ⟨huv, h1⟩
            · exact fun h ↦ h.2 h1
          obtain ⟨k₂, xs₂, Bs₂, B_rem₂, hk₂L, hxs₂, hBrem₂_sub, hBs₂_sub, hBcov₂, hBrem₂_deg⟩ :=
            hgr₂ (avoidsBellObstructions_compl hav) B A_dn (!τB) (!τA)
              (Finset.disjoint_of_subset_left hAdn_sub hdisjAB).symm hB_compl_hom hAdn_compl_hom
          have hcompl_split : ∀ (h : ℕ) (U W : Finset V), Disjoint U W →
              HasSplitTree Gᶜ.Adj U W h → HasSplitTree G.Adj U W h := by
            intro h
            induction h with
            | zero => intro _ _ _ ht; exact ht
            | succ h ih =>
              intro U W hdisj ⟨y, hyW, hT, hF⟩
              have hT' : HasSplitTree Gᶜ.Adj (U.filter fun x ↦ ¬G.Adj x y) W h := by
                convert hT using 1
                ext x; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
                exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun e ↦ Finset.disjoint_left.mp hdisj hx (e ▸ hyW), hn⟩,
                  fun ⟨hx, _, hn⟩ ↦ ⟨hx, hn⟩⟩
              have hF' : HasSplitTree Gᶜ.Adj (U.filter fun x ↦ G.Adj x y) W h := by
                convert hF using 1
                ext x; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
                constructor
                · rintro ⟨hx, ha⟩; exact ⟨hx, fun h ↦ h.2 ha⟩
                · rintro ⟨hx, hn⟩
                  have hne : x ≠ y := fun e ↦ Finset.disjoint_left.mp hdisj hx (e ▸ hyW)
                  exact ⟨hx, by tauto⟩
              exact ⟨y, hyW,
                ih _ _ (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj) hF',
                ih _ _ (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj) hT'⟩
          have hsliceB₂ : ∀ j : Fin k₂, ∃ (cA : V → Fin Pc) (cB : V → Fin Pc),
              ∀ a b : Fin Pc, IsBipBoundedDegOrCodeg G (A_dn.filter fun x ↦ cA x = a)
                ((Bs₂ j).filter fun y ↦ cB y = b) Δc := fun j ↦ by
            have hBsB : Bs₂ j ⊆ B := fun y hy ↦ by
              have hmem : y ∈ B.filter fun y ↦ Gᶜ.Adj y (xs₂ j) := by convert hBs₂_sub j hy
              exact (Finset.mem_filter.mp hmem).1
            have hdisj_j : Disjoint A_dn (Bs₂ j) :=
              Finset.disjoint_of_subset_left hAdn_sub (Finset.disjoint_of_subset_right hBsB hdisjAB)
            have hnot_j : ¬HasSplitTree Gᶜ.Adj (Bs₂ j) A_dn rB' := by
              intro ht
              have hxrem : xs₂ j ∈ A_rem := (Finset.mem_sdiff.mp (hxs₂ j)).1
              have hxnotsp : HasSplitTree G.Adj (B.filter fun y ↦ G.Adj y (xs₂ j)) A_rem rB' := by
                by_contra h
                exact (Finset.mem_sdiff.mp (hxs₂ j)).2 (Finset.mem_filter.mpr ⟨hxrem, h⟩)
              have hsub_n : Bs₂ j ⊆ B.filter fun y ↦ ¬G.Adj y (xs₂ j) := fun y hy ↦ by
                have hmem : y ∈ B.filter fun y ↦ Gᶜ.Adj y (xs₂ j) := by convert hBs₂_sub j hy
                have hy' := Finset.mem_filter.mp hmem
                exact Finset.mem_filter.mpr ⟨hy'.1, ((SimpleGraph.compl_adj G _ _).mp hy'.2).2⟩
              have htG := hcompl_split rB' (Bs₂ j) A_dn hdisj_j.symm ht
              exact hnotB ⟨xs₂ j, hAdn_sub (hxs₂ j),
                hxnotsp.mono Finset.Subset.rfl hArem_sub,
                htG.mono hsub_n hAdn_sub⟩
            have hnotA_c : ¬HasSplitTree Gᶜ.Adj A_dn (Bs₂ j) (rA' + 1) := fun ht ↦
              hnotA ((hcompl_split _ _ _ hdisj_j ht).mono hAdn_sub hBsB)
            obtain ⟨cA, cB, hcAB⟩ := hIc Gᶜ A_dn (Bs₂ j) (!τA) (!τB)
              (avoidsBellObstructions_compl hav) hdisj_j hAdn_compl_hom
              (fun u hu v hv ↦ hB_compl_hom u (hBsB hu) v (hBsB hv)) hnotA_c hnot_j
            exact ⟨cA, cB, fun a b ↦ isBipBoundedDegOrCodeg_compl_of_disjoint
              (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
                (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_j)) (hcAB a b)⟩
          choose cA₂ cB₂ hcAB₂ using hsliceB₂
          -- Assemble product colorings `colA, colB : V → Fin Ps`
          let tagA (x : V) : Fin (L₁ + 2) :=
            if h : ∃ i : Fin k, x ∈ As i then
              ⟨(Classical.choose h).1, by have := (Classical.choose h).2; omega⟩
            else if x ∈ A_sp then ⟨L₁, by omega⟩
            else ⟨L₁ + 1, by omega⟩
          let pieceA (x : V) : Fin Pa :=
            if h : ∃ i : Fin k, x ∈ As i then cA_i (Classical.choose h) x else ⟨0, hPa⟩
          let refA1 (x : V) : Fin L₁ → Fin Pb := fun j ↦
            if hj : j.1 < k₁ then cA₁ ⟨j.1, hj⟩ x else ⟨0, hPb⟩
          let refA2 (x : V) : Fin L₂ → Fin Pc := fun j ↦
            if hj : j.1 < k₂ then cA₂ ⟨j.1, hj⟩ x else ⟨0, hPc⟩
          let refB0 (y : V) : Fin L₁ → Fin Pa := fun i ↦
            if hi : i.1 < k then cB_i ⟨i.1, hi⟩ y else ⟨0, hPa⟩
          let tagB1 (y : V) : Fin (L₁ + 1) :=
            if h : ∃ j : Fin k₁, y ∈ Bs₁ j then
              ⟨(Classical.choose h).1, by have := (Classical.choose h).2; omega⟩
            else ⟨L₁, by omega⟩
          let pieceB1 (y : V) : Fin Pb :=
            if h : ∃ j : Fin k₁, y ∈ Bs₁ j then cB₁ (Classical.choose h) y else ⟨0, hPb⟩
          let tagB2 (y : V) : Fin (L₂ + 1) :=
            if h : ∃ j : Fin k₂, y ∈ Bs₂ j then
              ⟨(Classical.choose h).1, by have := (Classical.choose h).2; omega⟩
            else ⟨L₂, by omega⟩
          let pieceB2 (y : V) : Fin Pc :=
            if h : ∃ j : Fin k₂, y ∈ Bs₂ j then cB₂ (Classical.choose h) y else ⟨0, hPc⟩
          let colA : V → Fin Ps := fun x ↦
            ⟨(encodeColoring (tagA x, pieceA x, refA1 x, refA2 x)).1,
              lt_of_lt_of_le (encodeColoring _).2
                (le_trans (le_max_left _ _) (Nat.le_succ _))⟩
          let colB : V → Fin Ps := fun y ↦
            ⟨(encodeColoring (refB0 y, tagB1 y, pieceB1 y, tagB2 y, pieceB2 y)).1,
              lt_of_lt_of_le (encodeColoring _).2
                (le_trans (le_max_right _ _) (Nat.le_succ _))⟩
          refine ⟨colA, colB, fun a b ↦ ?_⟩
          let FA := A.filter fun x ↦ colA x = a
          let FB := B.filter fun y ↦ colB y = b
          change IsBipBoundedDegOrCodeg G FA FB Δs
          by_cases hFA : FA.Nonempty
          · by_cases hFB : FB.Nonempty
            · obtain ⟨x₀, hx₀⟩ := hFA; obtain ⟨y₀, hy₀⟩ := hFB
              have hA_same : ∀ x ∈ FA, tagA x = tagA x₀ ∧ pieceA x = pieceA x₀ ∧
                  refA1 x = refA1 x₀ ∧ refA2 x = refA2 x₀ := fun x hx ↦ by
                have h1 : colA x = colA x₀ :=
                  (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm
                have hv : (encodeColoring (tagA x, pieceA x, refA1 x, refA2 x)).1 =
                    (encodeColoring (tagA x₀, pieceA x₀, refA1 x₀, refA2 x₀)).1 := Fin.mk.inj h1
                have h2 := encodeColoring.injective (Fin.ext hv)
                simpa [Prod.mk.injEq] using h2
              have hB_same : ∀ y ∈ FB, refB0 y = refB0 y₀ ∧ tagB1 y = tagB1 y₀ ∧
                  pieceB1 y = pieceB1 y₀ ∧ tagB2 y = tagB2 y₀ ∧ pieceB2 y = pieceB2 y₀ :=
                    fun y hy ↦ by
                have h1 : colB y = colB y₀ :=
                  (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hy₀).2.symm
                have hv : (encodeColoring (refB0 y, tagB1 y, pieceB1 y, tagB2 y, pieceB2 y)).1 =
                    (encodeColoring (refB0 y₀, tagB1 y₀, pieceB1 y₀, tagB2 y₀, pieceB2 y₀)).1 :=
                  Fin.mk.inj h1
                have h2 := encodeColoring.injective (Fin.ext hv)
                simpa [Prod.mk.injEq] using h2
              by_cases hx₀_as : ∃ i : Fin k, x₀ ∈ As i
              · let i₀ := Classical.choose hx₀_as
                have hFA_sub : FA ⊆ (As i₀).filter fun x ↦ cA_i i₀ x = cA_i i₀ x₀ := by
                  intro x hx
                  have ⟨htag, hpc, _, _⟩ := hA_same x hx
                  have hx_ex : ∃ i : Fin k, x ∈ As i := by
                    by_contra hno
                    have h1 : (tagA x₀).1 = i₀.1 := by simp [tagA, hx₀_as, i₀]
                    have h2 : L₁ ≤ (tagA x).1 := by
                      dsimp only [tagA]; simp only [hno, ↓reduceDIte]; split_ifs <;> dsimp <;> omega
                    have := congrArg Fin.val htag; have := i₀.2; omega
                  have hi_eq : Classical.choose hx_ex = i₀ := by
                    have h1 : (tagA x₀).1 = i₀.1 := by simp [tagA, hx₀_as, i₀]
                    have h2 : (tagA x).1 = (Classical.choose hx_ex).1 := by simp [tagA, hx_ex]
                    exact Fin.ext (h2.symm.trans ((congrArg Fin.val htag).trans h1))
                  have hx_mem : x ∈ As i₀ := hi_eq ▸ Classical.choose_spec hx_ex
                  have hpc' : cA_i (Classical.choose hx_ex) x = cA_i i₀ x₀ := by
                    simpa [pieceA, hx_ex, hx₀_as, i₀] using hpc
                  exact Finset.mem_filter.mpr ⟨hx_mem, by rwa [hi_eq] at hpc'⟩
                have hFB_sub : FB ⊆ B.filter fun y ↦ cB_i i₀ y = cB_i i₀ y₀ := fun y hy ↦ by
                  have h1 := congrFun (hB_same y hy).1 ⟨i₀.1, lt_trans i₀.2 hkL⟩
                  simp only [refB0, i₀.2, ↓reduceDIte] at h1
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, h1⟩
                exact isBipBoundedDegOrCodeg_mono hFA_sub hFB_sub (le_max_left _ _)
                  (hcAB_i i₀ (cA_i i₀ x₀) (cB_i i₀ y₀))
              · by_cases hx₀_sp : x₀ ∈ A_sp
                · have hFA_sp : FA ⊆ A_sp := fun x hx ↦ by
                    have htag := (hA_same x hx).1
                    have h1 : (tagA x₀).1 = L₁ := by simp [tagA, hx₀_as, hx₀_sp]
                    dsimp only [tagA] at htag
                    split_ifs at htag with h1x h2x
                    · exfalso; have hv := congrArg Fin.val htag; dsimp only at hv
                      have := (Classical.choose h1x).2; omega
                    · exact h2x
                    · exfalso; have hv := congrArg Fin.val htag; dsimp only at hv; omega
                  by_cases hy₀_bs : ∃ j : Fin k₁, y₀ ∈ Bs₁ j
                  · let j₀ := Classical.choose hy₀_bs
                    have hFA_sub : FA ⊆ A_sp.filter fun x ↦ cA₁ j₀ x = cA₁ j₀ x₀ := fun x hx ↦ by
                      have h1 := congrFun (hA_same x hx).2.2.1 ⟨j₀.1, lt_trans j₀.2 hk₁L⟩
                      simp only [refA1, j₀.2, ↓reduceDIte] at h1
                      exact Finset.mem_filter.mpr ⟨hFA_sp hx, h1⟩
                    have hFB_sub : FB ⊆ (Bs₁ j₀).filter fun y ↦ cB₁ j₀ y = cB₁ j₀ y₀ := by
                      intro y hy
                      have ⟨_, htag, hpc, _, _⟩ := hB_same y hy
                      have hy_ex : ∃ j : Fin k₁, y ∈ Bs₁ j := by
                        by_contra hno
                        have h1 : (tagB1 y₀).1 = j₀.1 := by simp [tagB1, hy₀_bs, j₀]
                        have h2 : (tagB1 y).1 = L₁ := by simp [tagB1, hno]
                        have := congrArg Fin.val htag; have := j₀.2; omega
                      have hj_eq : Classical.choose hy_ex = j₀ := by
                        have h1 : (tagB1 y₀).1 = j₀.1 := by simp [tagB1, hy₀_bs, j₀]
                        have h2 : (tagB1 y).1 = (Classical.choose hy_ex).1 := by simp [tagB1, hy_ex]
                        exact Fin.ext (h2.symm.trans ((congrArg Fin.val htag).trans h1))
                      have hpc' : cB₁ (Classical.choose hy_ex) y = cB₁ j₀ y₀ := by
                        simpa [pieceB1, hy_ex, hy₀_bs, j₀] using hpc
                      exact Finset.mem_filter.mpr ⟨hj_eq ▸ Classical.choose_spec hy_ex,
                        by rwa [hj_eq] at hpc'⟩
                    exact isBipBoundedDegOrCodeg_mono hFA_sub hFB_sub
                      ((le_max_left _ _).trans (le_max_right _ _))
                      (hcAB₁ j₀ (cA₁ j₀ x₀) (cB₁ j₀ y₀))
                  · have hFB_rem : FB ⊆ B_rem₁ := fun y hy ↦ by
                      have htag := (hB_same y hy).2.1
                      have h1 : (tagB1 y₀).1 = L₁ := by simp [tagB1, hy₀_bs]
                      have hno : ¬∃ j : Fin k₁, y ∈ Bs₁ j := fun hex ↦ by
                        have h2 : (tagB1 y).1 = (Classical.choose hex).1 := by simp [tagB1, hex]
                        have := congrArg Fin.val htag; have := (Classical.choose hex).2; omega
                      exact (hBcov₁ y (Finset.mem_filter.mp hy).1).resolve_right hno
                    refine Or.inl ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
                    · have h1 := hBrem₁_deg x (hFA_sp hx)
                      have hsub : (FB.filter fun y ↦ G.Adj x y) ⊆ (B_rem₁.filter fun y ↦ G.Adj y x)
                        :=
                        fun y hy' ↦ Finset.mem_filter.mpr
                          ⟨hFB_rem (Finset.mem_filter.mp hy').1, (Finset.mem_filter.mp hy').2.symm⟩
                      exact (Finset.card_le_card hsub).trans (by dsimp [Δs]; omega)
                    · have h1 := hArem_deg y (Finset.mem_filter.mp hy).1
                      have hsub : (FA.filter fun x ↦ G.Adj x y) ⊆ (A_rem.filter fun x ↦ G.Adj x y)
                        :=
                        Finset.filter_subset_filter _ (hFA_sp.trans (Finset.filter_subset _ _))
                      exact (Finset.card_le_card hsub).trans (by dsimp [Δs]; omega)
                · -- `x₀ ∈ A_dn`
                  have hFA_dn : FA ⊆ A_dn := fun x hx ↦ by
                    have htag := (hA_same x hx).1
                    have h1 : (tagA x₀).1 = L₁ + 1 := by simp [tagA, hx₀_as, hx₀_sp]
                    dsimp only [tagA] at htag
                    split_ifs at htag with h1x h2x
                    · exfalso; have hv := congrArg Fin.val htag; dsimp only at hv
                      have := (Classical.choose h1x).2; omega
                    · exfalso; have hv := congrArg Fin.val htag; dsimp only at hv; omega
                    · exact Finset.mem_sdiff.mpr
                        ⟨(hAcov x (Finset.mem_filter.mp hx).1).resolve_right h1x, h2x⟩
                  by_cases hy₀_bs : ∃ j : Fin k₂, y₀ ∈ Bs₂ j
                  · let j₀ := Classical.choose hy₀_bs
                    have hFA_sub : FA ⊆ A_dn.filter fun x ↦ cA₂ j₀ x = cA₂ j₀ x₀ := fun x hx ↦ by
                      have h1 := congrFun (hA_same x hx).2.2.2 ⟨j₀.1, lt_trans j₀.2 hk₂L⟩
                      simp only [refA2, j₀.2, ↓reduceDIte] at h1
                      exact Finset.mem_filter.mpr ⟨hFA_dn hx, h1⟩
                    have hFB_sub : FB ⊆ (Bs₂ j₀).filter fun y ↦ cB₂ j₀ y = cB₂ j₀ y₀ := by
                      intro y hy
                      have ⟨_, _, _, htag, hpc⟩ := hB_same y hy
                      have hy_ex : ∃ j : Fin k₂, y ∈ Bs₂ j := by
                        by_contra hno
                        have h1 : (tagB2 y₀).1 = j₀.1 := by simp [tagB2, hy₀_bs, j₀]
                        have h2 : (tagB2 y).1 = L₂ := by simp [tagB2, hno]
                        have := congrArg Fin.val htag; have := j₀.2; omega
                      have hj_eq : Classical.choose hy_ex = j₀ := by
                        have h1 : (tagB2 y₀).1 = j₀.1 := by simp [tagB2, hy₀_bs, j₀]
                        have h2 : (tagB2 y).1 = (Classical.choose hy_ex).1 := by simp [tagB2, hy_ex]
                        exact Fin.ext (h2.symm.trans ((congrArg Fin.val htag).trans h1))
                      have hpc' : cB₂ (Classical.choose hy_ex) y = cB₂ j₀ y₀ := by
                        simpa [pieceB2, hy_ex, hy₀_bs, j₀] using hpc
                      exact Finset.mem_filter.mpr ⟨hj_eq ▸ Classical.choose_spec hy_ex,
                        by rwa [hj_eq] at hpc'⟩
                    exact isBipBoundedDegOrCodeg_mono hFA_sub hFB_sub
                      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
                      (hcAB₂ j₀ (cA₂ j₀ x₀) (cB₂ j₀ y₀))
                  · have hFB_rem : FB ⊆ B_rem₂ := fun y hy ↦ by
                      have htag := (hB_same y hy).2.2.2.1
                      have h1 : (tagB2 y₀).1 = L₂ := by simp [tagB2, hy₀_bs]
                      have hno : ¬∃ j : Fin k₂, y ∈ Bs₂ j := fun hex ↦ by
                        have h2 : (tagB2 y).1 = (Classical.choose hex).1 := by simp [tagB2, hex]
                        have := congrArg Fin.val htag; have := (Classical.choose hex).2; omega
                      exact (hBcov₂ y (Finset.mem_filter.mp hy).1).resolve_right hno
                    have hdc := isBipBoundedDegOrCodeg_of_deg_and_codeg (G := G) (A := FA) (B := FB)
                      (M₁ := M₁) (M₂ := M₂)
                      (fun y hy ↦ by
                        have hsub : (FA.filter fun x ↦ G.Adj x y) ⊆
                            (A_rem.filter fun x ↦ G.Adj x y) :=
                          Finset.filter_subset_filter _ (hFA_dn.trans Finset.sdiff_subset)
                        exact (Finset.card_le_card hsub).trans (le_of_lt (hArem_deg y
                          (Finset.mem_filter.mp hy).1)))
                      (fun x hx ↦ by
                        have hsub : (FB.filter fun y ↦ ¬G.Adj x y) ⊆
                            (B_rem₂.filter fun y ↦ Gᶜ.Adj y x) := fun y hy ↦ by
                          have hy' := Finset.mem_filter.mp hy
                          have hne : y ≠ x := fun e ↦ Finset.disjoint_left.mp hdisjAB
                            (Finset.mem_filter.mp hx).1 (e ▸ (Finset.mem_filter.mp hy'.1).1)
                          exact Finset.mem_filter.mpr ⟨hFB_rem hy'.1,
                            (SimpleGraph.compl_adj G _ _).mpr ⟨hne, fun ha ↦ hy'.2 ha.symm⟩⟩
                        have hle := le_of_lt (hBrem₂_deg x (hFA_dn hx))
                        exact (Finset.card_le_card hsub).trans
                          (le_of_eq_of_le (by congr 1) hle))
                    exact isBipBoundedDegOrCodeg_mono Finset.Subset.rfl Finset.Subset.rfl
                      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdc
            · have hemp : FB = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFB
              exact Or.inl ⟨fun _ _ ↦ by simp [hemp], fun _ hy ↦ by simp [hemp] at hy⟩
          · have hemp : FA = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFA
            exact Or.inl ⟨fun _ hx ↦ by simp [hemp] at hx, fun _ _ ↦ by simp [hemp]⟩
        -- Combine `B_sp` (using `hsparse_right` in `G`) and `B_dn` (using `hsparse_right` in `Gᶜ`)
        obtain ⟨Ps1, Δs1, hPs1, hsp1⟩ :=
          hsparse_right c P1 Δ1 P2 Δ2 P3 Δ3 hP1 hP2 hP3 hIH1 hIH2 hIH3
        obtain ⟨Ps2, Δs2, hPs2, hsp2⟩ :=
          hsparse_right (c + 1) P1c Δ1c P2c Δ2c P3c Δ3c hP1c hP2c hP3c hIH1c hIH2c hIH3c
        let P := max (Ps1 * Ps2) (Ps1 + Ps2) + 1
        refine ⟨P, max Δs1 Δs2, by omega,
          fun {V} _ G A B τA τB hav hdisjAB hAhom hBhom hnotA hnotB ↦ ?_⟩
        classical
        let B_sp := B.filter fun y ↦ ¬HasSplitTree G.Adj (A.filter fun x ↦ G.Adj x y) B rA'
        let B_dn := B \ B_sp
        obtain ⟨cA1, cB1, hc1⟩ := hsp1 G A B_sp τA τB hav
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjAB) hAhom
          (fun u hu v hv ↦ hBhom u (Finset.filter_subset _ _ hu) v (Finset.filter_subset _ _ hv))
          (fun y hy ht ↦ (Finset.mem_filter.mp hy).2
            (ht.mono Finset.Subset.rfl (Finset.filter_subset _ _)))
          (fun ht ↦ hnotA (ht.mono Finset.Subset.rfl (Finset.filter_subset _ _)))
          (fun ht ↦ hnotB (ht.mono (Finset.filter_subset _ _) Finset.Subset.rfl))
        have hcompl_split : ∀ (h : ℕ) (U W : Finset V), Disjoint U W →
            HasSplitTree Gᶜ.Adj U W h → HasSplitTree G.Adj U W h := by
          intro h
          induction h with
          | zero => intro _ _ _ ht; exact ht
          | succ h ih =>
            intro U W hdisj ⟨y, hyW, hT, hF⟩
            have hT' : HasSplitTree Gᶜ.Adj (U.filter fun x ↦ ¬G.Adj x y) W h := by
              convert hT using 1
              ext x; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
              exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun e ↦ Finset.disjoint_left.mp hdisj hx (e ▸ hyW), hn⟩,
                fun ⟨hx, _, hn⟩ ↦ ⟨hx, hn⟩⟩
            have hF' : HasSplitTree Gᶜ.Adj (U.filter fun x ↦ G.Adj x y) W h := by
              convert hF using 1
              ext x; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
              constructor
              · rintro ⟨hx, ha⟩; exact ⟨hx, fun h ↦ h.2 ha⟩
              · rintro ⟨hx, hn⟩
                have hne : x ≠ y := fun e ↦ Finset.disjoint_left.mp hdisj hx (e ▸ hyW)
                exact ⟨hx, by tauto⟩
            exact ⟨y, hyW,
              ih _ _ (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj) hF',
              ih _ _ (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj) hT'⟩
        have hdisj_dn : Disjoint A B_dn :=
          Finset.disjoint_of_subset_right Finset.sdiff_subset hdisjAB
        obtain ⟨cA2, cB2, hc2⟩ := hsp2 Gᶜ A B_dn (!τA) (!τB) (avoidsBellObstructions_compl hav)
          hdisj_dn (fun u hu v hv huv ↦ by
            rw [SimpleGraph.compl_adj]; have h1 := hAhom u hu v hv huv
            cases hτ : τA <;> simp only [hτ, Bool.not_false, Bool.not_true, Bool.false_eq_true,
              iff_false, iff_true] at h1 ⊢
            · exact ⟨huv, h1⟩
            · exact fun h ↦ h.2 h1)
          (fun u hu v hv huv ↦ by
            rw [SimpleGraph.compl_adj]
            have h1 := hBhom u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv
            cases hτ : τB <;> simp only [hτ, Bool.not_false, Bool.not_true, Bool.false_eq_true,
              iff_false, iff_true] at h1 ⊢
            · exact ⟨huv, h1⟩
            · exact fun h ↦ h.2 h1)
          (fun y hy ht ↦ by
            have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
            have hyT : HasSplitTree G.Adj (A.filter fun x ↦ G.Adj x y) B rA' := by
              by_contra h
              exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyB, h⟩)
            have ht' : HasSplitTree Gᶜ.Adj (A.filter fun x ↦ Gᶜ.Adj x y) B_dn rA' := by
              convert ht
            have hsub : (A.filter fun x ↦ Gᶜ.Adj x y) ⊆ A.filter fun x ↦ ¬G.Adj x y := fun x hx ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                ((SimpleGraph.compl_adj G _ _).mp (Finset.mem_filter.mp hx).2).2⟩
            have htG := hcompl_split rA' _ B_dn
              (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_dn) ht'
            exact hnotA ⟨y, hyB, hyT, htG.mono hsub Finset.sdiff_subset⟩)
          (fun ht ↦ hnotA ((hcompl_split _ _ _ hdisj_dn ht).mono Finset.Subset.rfl
            Finset.sdiff_subset))
          (fun ht ↦ hnotB ((hcompl_split _ _ _ hdisj_dn.symm ht).mono Finset.sdiff_subset
            Finset.Subset.rfl))
        let colA : V → Fin P := fun x ↦
          ⟨(cA1 x).1 * Ps2 + (cA2 x).1, by
            have h1 := (cA1 x).2; have h2 := (cA2 x).2
            have hmul : (cA1 x).1 * Ps2 + (cA2 x).1 < Ps1 * Ps2 := by nlinarith
            dsimp [P]; omega⟩
        let colB : V → Fin P := fun y ↦
          if y ∈ B_sp then ⟨(cB1 y).1, by have := (cB1 y).2; dsimp [P]; omega⟩
          else ⟨Ps1 + (cB2 y).1, by have := (cB2 y).2; dsimp [P]; omega⟩
        refine ⟨colA, colB, fun a b ↦ ?_⟩
        by_cases hb : b.1 < Ps1
        · by_cases ha : a.1 < Ps1 * Ps2
          · let a1 : Fin Ps1 := ⟨a.1 / Ps2, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let b1 : Fin Ps1 := ⟨b.1, hb⟩
            have hFA : (A.filter fun x ↦ colA x = a) ⊆ A.filter fun x ↦ cA1 x = a1 := fun x hx ↦ by
              have hval := congrArg Fin.val (Finset.mem_filter.mp hx).2
              dsimp only [colA] at hval
              have hdiv : (cA1 x).1 = a.1 / Ps2 := by
                rw [← hval, mul_comm, Nat.mul_add_div hPs2, Nat.div_eq_of_lt (cA2 x).2, add_zero]
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, Fin.ext hdiv⟩
            have hFB : (B.filter fun y ↦ colB y = b) ⊆ B_sp.filter fun y ↦ cB1 y = b1 :=
              fun y hy ↦ by
              have hval := congrArg Fin.val (Finset.mem_filter.mp hy).2
              dsimp only [colB] at hval
              split_ifs at hval with hsp
              · dsimp only at hval; exact Finset.mem_filter.mpr ⟨hsp, Fin.ext hval⟩
              · dsimp only at hval; omega
            exact isBipBoundedDegOrCodeg_mono hFA hFB (le_max_left _ _) (hc1 a1 b1)
          · have hemp : (A.filter fun x ↦ colA x = a) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
                have hval := congrArg Fin.val (Finset.mem_filter.mp hx).2
                dsimp only [colA] at hval
                have := (cA1 x).2; have := (cA2 x).2; nlinarith
            exact Or.inl ⟨fun _ hx ↦ by simp [hemp] at hx, fun _ _ ↦ by simp [hemp]⟩
        · by_cases hb2 : b.1 < Ps1 + Ps2
          · by_cases ha : a.1 < Ps1 * Ps2
            · let a2 : Fin Ps2 := ⟨a.1 % Ps2, Nat.mod_lt _ hPs2⟩
              let b2 : Fin Ps2 := ⟨b.1 - Ps1, by omega⟩
              have hFA : (A.filter fun x ↦ colA x = a) ⊆ A.filter fun x ↦ cA2 x = a2 :=
                fun x hx ↦ by
                have hval := congrArg Fin.val (Finset.mem_filter.mp hx).2
                dsimp only [colA] at hval
                have hmod : (cA2 x).1 = a.1 % Ps2 := by
                  have h2 := (cA2 x).2
                  rw [← hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, Fin.ext hmod⟩
              have hFB : (B.filter fun y ↦ colB y = b) ⊆ B_dn.filter fun y ↦ cB2 y = b2 :=
                fun y hy ↦ by
                have hval := congrArg Fin.val (Finset.mem_filter.mp hy).2
                dsimp only [colB] at hval
                split_ifs at hval with hsp
                · dsimp only at hval; have := (cB1 y).2; omega
                · dsimp only at hval
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1, hsp⟩,
                      Fin.ext (by dsimp only [b2]; omega)⟩
              have hcompl := isBipBoundedDegOrCodeg_compl_of_disjoint
                (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
                  (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_dn)) (hc2 a2 b2)
              exact isBipBoundedDegOrCodeg_mono hFA hFB (le_max_right _ _) hcompl
            · have hemp : (A.filter fun x ↦ colA x = a) = ∅ :=
                Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
                  have hval := congrArg Fin.val (Finset.mem_filter.mp hx).2
                  dsimp only [colA] at hval
                  have := (cA1 x).2; have := (cA2 x).2; nlinarith
              exact Or.inl ⟨fun _ hx ↦ by simp [hemp] at hx, fun _ _ ↦ by simp [hemp]⟩
          · have hemp : (B.filter fun y ↦ colB y = b) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
                have hval := congrArg Fin.val (Finset.mem_filter.mp hy).2
                dsimp only [colB] at hval
                split_ifs at hval with hsp
                · dsimp only at hval; have := (cB1 y).2; omega
                · dsimp only at hval; have := (cB2 y).2; omega
            exact Or.inl ⟨fun _ _ ↦ by simp [hemp], fun _ hy ↦ by simp [hemp] at hy⟩

/-! ### 4. Main Bounded-Degree Complementation Theorem Below the Bell Threshold -/

/-- **Bounded-degree complementation decomposition below the Bell threshold**: for all `c, t : ℕ`,
there exist `K, Δ : ℕ` with `1 ≤ K` such that every finite simple graph `G` satisfying
`AvoidsBellObstructions G c t` admits a `K`-coloring `col : V → Fin K` and a symmetric flip matrix
`M : Fin K → Fin K → Bool` whose flipped graph `H` (adjacent on distinct `u, v` iff
`G.Adj u v ↔ M (col u) (col v) = false`) has maximum degree at most `Δ`. -/
theorem exists_bounded_degree_complementation_of_avoiding_bell_obstructions (c t : ℕ) :
    ∃ (K Δ : ℕ), 1 ≤ K ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      AvoidsBellObstructions G c t →
      ∃ (col : V → Fin K) (M : Fin K → Fin K → Bool),
        (∀ i j, M i j = M j i) ∧
        ∀ u : V, (Finset.univ.filter fun v : V ↦
          u ≠ v ∧ (G.Adj u v ↔ M (col u) (col v) = false)).card ≤ Δ := by
  obtain ⟨K₀, hK₀pos, hhom⟩ := exists_hom_cover_of_avoiding_bell_obstructions c t
  let R := shelahHeight (3 * c) (3 * c + 1)
  obtain ⟨P, Δ₀, hPpos, hbip⟩ := exists_bip_decomp_of_not_hasSplitTree (R + R) R R c t rfl
  let TCol := Fin K₀ × (Fin K₀ → Fin P)
  let K := Fintype.card TCol
  have hKpos : 1 ≤ K := by
    dsimp [K, TCol]; rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hK₀pos (Nat.pow_pos hPpos)
  refine ⟨K, K * Δ₀, hKpos, fun {V} _ _ G _ hav ↦ ?_⟩
  classical
  obtain ⟨col₀, τ₀, hhom₀⟩ := hhom G hav
  let part (i : Fin K₀) : Finset V := Finset.univ.filter fun v ↦ col₀ v = i
  have hpair : ∀ (i j : Fin K₀), i < j →
      ∃ (cA : V → Fin P) (cB : V → Fin P),
        ∀ a b : Fin P, IsBipBoundedDegOrCodeg G ((part i).filter fun x ↦ cA x = a)
          ((part j).filter fun y ↦ cB y = b) Δ₀ := fun i j hij ↦ by
    have hdisj : Disjoint (part i) (part j) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact ne_of_lt hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact hbip G (part i) (part j) (τ₀ i) (τ₀ j) hav hdisj (hhom₀ i) (hhom₀ j)
      (fun ht ↦ hav.1 (hasChainOfLength_of_hasSplitTree ht))
      (fun ht ↦ hav.1 (hasChainOfLength_of_hasSplitTree ht))
  let cLeft (i j : Fin K₀) : V → Fin P :=
    if h : i < j then Classical.choose (hpair i j h) else fun _ ↦ ⟨0, hPpos⟩
  let cRight (i j : Fin K₀) : V → Fin P :=
    if h : i < j then Classical.choose (Classical.choose_spec (hpair i j h)) else fun _ ↦ ⟨0, hPpos⟩
  have hcLR : ∀ (i j : Fin K₀), i < j → ∀ a b : Fin P,
      IsBipBoundedDegOrCodeg G ((part i).filter fun x ↦ cLeft i j x = a)
        ((part j).filter fun y ↦ cRight i j y = b) Δ₀ := fun i j hij a b ↦ by
    simp only [cLeft, cRight, hij, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hpair i j hij)) a b
  let eCol : TCol ≃ Fin K := Fintype.equivFin TCol
  let col : V → Fin K := fun v ↦
    eCol (col₀ v, fun j : Fin K₀ ↦
      if col₀ v < j then cLeft (col₀ v) j v
      else if j < col₀ v then cRight j (col₀ v) v
      else ⟨0, hPpos⟩)
  let cls (a : Fin K) : Finset V := Finset.univ.filter fun v ↦ col v = a
  let isDensePair (a b : Fin K) : Bool :=
    if (eCol.symm a).1 = (eCol.symm b).1 then τ₀ (eCol.symm a).1
    else decide ((∀ x ∈ cls a, ((cls b).filter fun y ↦ ¬G.Adj x y).card ≤ Δ₀) ∧
      (∀ y ∈ cls b, ((cls a).filter fun x ↦ ¬G.Adj x y).card ≤ Δ₀))
  let M : Fin K → Fin K → Bool := fun a b ↦
    if a ≤ b then isDensePair a b else isDensePair b a
  have hMsym : ∀ a b, M a b = M b a := fun a b ↦ by
    dsimp only [M]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [le_of_lt hlt, not_le_of_gt hlt]
    · rfl
    · simp [le_of_lt hgt, not_le_of_gt hgt]
  have hcls_deg : ∀ a b : Fin K, ∀ u ∈ cls a,
      ((cls b).filter fun v ↦ u ≠ v ∧ (G.Adj u v ↔ M a b = false)).card ≤ Δ₀ := by
    intro a b u hu
    have hpair_ord : ∀ a' b' : Fin K, a' ≤ b' →
        (∀ x ∈ cls a', ((cls b').filter fun y ↦ x ≠ y ∧ (G.Adj x y ↔
          isDensePair a' b' = false)).card ≤ Δ₀) ∧
        (∀ y ∈ cls b', ((cls a').filter fun x ↦ y ≠ x ∧ (G.Adj y x ↔
          isDensePair a' b' = false)).card ≤ Δ₀) := by
      intro a' b' _
      by_cases hbase : (eCol.symm a').1 = (eCol.symm b').1
      · have hzero : ∀ x ∈ cls a', ∀ y ∈ cls b', x ≠ y →
            ¬(G.Adj x y ↔ isDensePair a' b' = false) := by
          intro x hx y hy hxy
          have hx0 : col₀ x = (eCol.symm a').1 := by
            have := congrArg (fun z ↦ (eCol.symm z).1) (Finset.mem_filter.mp hx).2
            simpa [col] using this
          have hy0 : col₀ y = (eCol.symm a').1 := by
            have := congrArg (fun z ↦ (eCol.symm z).1) (Finset.mem_filter.mp hy).2
            rw [hbase]; simpa [col] using this
          have h1 := hhom₀ (eCol.symm a').1 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)
            y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩) hxy
          have hdp : isDensePair a' b' = τ₀ (eCol.symm a').1 := by simp [isDensePair, hbase]
          rw [hdp]
          intro hiff
          cases hτ : τ₀ (eCol.symm a').1 <;> simp [hτ] at h1 hiff <;> tauto
        refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
        · have hemp : ((cls b').filter fun y ↦ x ≠ y ∧ (G.Adj x y ↔
          isDensePair a' b' = false)) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
              have hy' := Finset.mem_filter.mp hy
              exact hzero x hx y hy'.1 hy'.2.1 hy'.2.2
          simp [hemp]
        · have hemp : ((cls a').filter fun x ↦ y ≠ x ∧ (G.Adj y x ↔
          isDensePair a' b' = false)) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              have hx' := Finset.mem_filter.mp hx
              exact hzero x hx'.1 y hy hx'.2.1.symm (by rw [G.adj_comm]; exact hx'.2.2)
          simp [hemp]
      · have hbdd : IsBipBoundedDegOrCodeg G (cls a') (cls b') Δ₀ := by
          let ia := (eCol.symm a').1
          let ib := (eCol.symm b').1
          rcases lt_or_gt_of_ne hbase with hlt | hgt
          · change ia < ib at hlt
            have hsubA : cls a' ⊆ (part ia).filter fun x ↦ cLeft ia ib x = (eCol.symm a').2 ib := by
              intro x hx
              have heq := congrArg eCol.symm (Finset.mem_filter.mp hx).2
              simp only [col, Equiv.symm_apply_apply] at heq
              have h1 : col₀ x = ia := congrArg Prod.fst heq
              have h2 := congrFun (congrArg Prod.snd heq) ib
              simp only [h1, hlt, ↓reduceIte] at h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
            have hsubB : cls b' ⊆ (part ib).filter fun y ↦ cRight ia ib y =
              (eCol.symm b').2 ia := by
              intro y hy
              have heq := congrArg eCol.symm (Finset.mem_filter.mp hy).2
              simp only [col, Equiv.symm_apply_apply] at heq
              have h1 : col₀ y = ib := congrArg Prod.fst heq
              have h2 := congrFun (congrArg Prod.snd heq) ia
              simp only [h1, not_lt_of_gt hlt, hlt, ↓reduceIte] at h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
            exact isBipBoundedDegOrCodeg_mono hsubA hsubB le_rfl (hcLR ia ib hlt _ _)
          · change ib < ia at hgt
            have hsubB : cls b' ⊆ (part ib).filter fun x ↦ cLeft ib ia x = (eCol.symm b').2 ia := by
              intro x hx
              have heq := congrArg eCol.symm (Finset.mem_filter.mp hx).2
              simp only [col, Equiv.symm_apply_apply] at heq
              have h1 : col₀ x = ib := congrArg Prod.fst heq
              have h2 := congrFun (congrArg Prod.snd heq) ia
              simp only [h1, hgt, ↓reduceIte] at h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
            have hsubA : cls a' ⊆ (part ia).filter fun y ↦ cRight ib ia y =
              (eCol.symm a').2 ib := by
              intro y hy
              have heq := congrArg eCol.symm (Finset.mem_filter.mp hy).2
              simp only [col, Equiv.symm_apply_apply] at heq
              have h1 : col₀ y = ia := congrArg Prod.fst heq
              have h2 := congrFun (congrArg Prod.snd heq) ib
              simp only [h1, not_lt_of_gt hgt, hgt, ↓reduceIte] at h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
            exact isBipBoundedDegOrCodeg_symm
              (isBipBoundedDegOrCodeg_mono hsubB hsubA le_rfl (hcLR ib ia hgt _ _))
        by_cases hd : isDensePair a' b' = true
        · have hcd : (∀ x ∈ cls a', ((cls b').filter fun y ↦ ¬G.Adj x y).card ≤ Δ₀) ∧
              (∀ y ∈ cls b', ((cls a').filter fun x ↦ ¬G.Adj x y).card ≤ Δ₀) := by
            simpa [isDensePair, hbase] using hd
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · have hsub : ((cls b').filter fun y ↦ x ≠ y ∧ (G.Adj x y ↔ isDensePair a' b' = false)) ⊆
                (cls b').filter fun y ↦ ¬G.Adj x y := fun y hy ↦ by
              have hy' := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨hy'.1, by
                have h2 := hy'.2.2; simp only [hd, Bool.true_eq_false, iff_false] at h2; exact h2⟩
            exact (Finset.card_le_card hsub).trans (hcd.1 x hx)
          · have hsub : ((cls a').filter fun x ↦ y ≠ x ∧ (G.Adj y x ↔ isDensePair a' b' = false)) ⊆
                (cls a').filter fun x ↦ ¬G.Adj x y := fun x hx ↦ by
              have hx' := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hx'.1, fun h ↦ by
                have h2 := hx'.2.2; simp only [hd, Bool.true_eq_false, iff_false] at h2
                exact h2 h.symm⟩
            exact (Finset.card_le_card hsub).trans (hcd.2 y hy)
        · have hdf : isDensePair a' b' = false := Bool.eq_false_iff.mpr hd
          have hdeg : (∀ x ∈ cls a', ((cls b').filter fun y ↦ G.Adj x y).card ≤ Δ₀) ∧
              (∀ y ∈ cls b', ((cls a').filter fun x ↦ G.Adj x y).card ≤ Δ₀) := by
            rcases hbdd with h1 | h2
            · exact ⟨fun x hx ↦ by convert h1.1 x hx, fun y hy ↦ by convert h1.2 y hy⟩
            · exfalso
              apply hd
              simp only [isDensePair, hbase, ↓reduceIte, decide_eq_true_eq]
              exact ⟨fun x hx ↦ by convert h2.1 x hx, fun y hy ↦ by convert h2.2 y hy⟩
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · have hsub : ((cls b').filter fun y ↦ x ≠ y ∧ (G.Adj x y ↔ isDensePair a' b' = false)) ⊆
                (cls b').filter fun y ↦ G.Adj x y := fun y hy ↦ by
              have hy' := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨hy'.1, by
                have h2 := hy'.2.2; simp only [hdf, iff_true] at h2; exact h2⟩
            exact (Finset.card_le_card hsub).trans (hdeg.1 x hx)
          · have hsub : ((cls a').filter fun x ↦ y ≠ x ∧ (G.Adj y x ↔ isDensePair a' b' = false)) ⊆
                (cls a').filter fun x ↦ G.Adj x y := fun x hx ↦ by
              have hx' := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hx'.1, by
                have h2 := hx'.2.2; simp only [hdf, iff_true] at h2; exact h2.symm⟩
            exact (Finset.card_le_card hsub).trans (hdeg.2 y hy)
    by_cases hab : a ≤ b
    · simpa [M, hab] using (hpair_ord a b hab).1 u hu
    · have hba : b ≤ a := le_of_not_ge hab
      simpa [M, hab] using (hpair_ord b a hba).2 u hu
  refine ⟨col, M, hMsym, fun u ↦ ?_⟩
  convert (show (Finset.univ.filter fun v : V ↦
      u ≠ v ∧ (G.Adj u v ↔ M (col u) (col v) = false)).card ≤ K * Δ₀ from ?_)
  have hsub : (Finset.univ.filter fun v : V ↦ u ≠ v ∧ (G.Adj u v ↔ M (col u) (col v) = false)) ⊆
      Finset.univ.biUnion fun b : Fin K ↦
        (cls b).filter fun v ↦ u ≠ v ∧ (G.Adj u v ↔ M (col u) b = false) := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine Finset.mem_biUnion.mpr ⟨col v, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hv'⟩⟩
  calc (Finset.univ.filter fun v : V ↦ u ≠ v ∧ (G.Adj u v ↔ M (col u) (col v) = false)).card
      ≤ (Finset.univ.biUnion fun b : Fin K ↦
          (cls b).filter fun v ↦ u ≠ v ∧ (G.Adj u v ↔ M (col u) b = false)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b : Fin K, ((cls b).filter fun v ↦ u ≠ v ∧ (G.Adj u v ↔ M (col u) b = false)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b : Fin K, Δ₀ :=
        Finset.sum_le_sum fun b _ ↦
          hcls_deg (col u) b u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    _ = K * Δ₀ := by simp

end PaperLib.SimpleGraph
