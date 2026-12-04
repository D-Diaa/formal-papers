module

public import PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Pairing

/-!
# Row-Template and Slot-Pinching Gadget for Longest Common Subsequence

Bodlaender, Downey, Fellows, and Wareham (1995) construct reductions into `LongestCommonSubsequence`
parameterized by the number of input strings by combining forward/reverse row-template strings with
forward/reverse slot-pinching strings. Under standard Lean axioms, we formalize a self-contained,
reusable `2 * M + 2`-string `LCS` gadget `pinchedLCS` over `2 * M + R` rows:

* `2` global template strings (`aFwd`, `aRev`) force any common subsequence of length `2 * M + R` to
  select exactly one symbol `Nat.pair row (ch row)` from each row `0 ≤ row < 2 * M + R`.
* `2 * M` slot strings (`m < M`, forward and reverse over candidate choices `u < slotCount m`) pinch
  header row `m` and footer row `M + R + m` to the same choice `u_m` and enforce compatibility
  `compat m u_m row (ch row) = true` on every intermediate row `m < row < M + R` (covering both
  later slots `m < m' < M` and all `R` body rows `M ≤ row < M + R`).

## Main definitions

* `PaperLib.Complexity.pinchedRowCount`: option count in row `row < 2 * M + R`.
* `PaperLib.Complexity.pinchedAllowed`: Boolean filter of values permitted in row `row` inside
  candidate block `(m, u)`.
* `PaperLib.Complexity.pinchedBlock`: candidate block `D(m, u)` across all `2 * M + R` rows.
* `PaperLib.Complexity.pinchedLCS`: `LCSInstance` with `2 * M + 2` strings and target length
  `2 * M + R`.

## Main results

* `PaperLib.Complexity.pinchedLCS_strings_length`: `(pinchedLCS ...).strings.length = 2 * M + 2`.
* `PaperLib.Complexity.pinchedLCS_mem_iff`: exact equivalence between common subsequences of length
  at least `2 * M + R` and slot/body choice functions satisfying all pairwise slot and slot-to-body
  compatibility constraints.
* `PaperLib.Complexity.computableInPolyTime_pinchedLCS`: polynomial-time computability of
  `pinchedLCS` from unary row/option bounds and a polynomial-time compatibility predicate.

## References

* H. L. Bodlaender, R. G. Downey, M. R. Fellows, and H. T. Wareham, *The parameterized complexity
  of sequence alignment and consensus*, Theoretical Computer Science 147(1–2):31–54, 1995,
  `doi:10.1016/0304-3975(94)00251-D`.
* R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  `doi:10.1007/978-1-4471-5559-1`.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

private theorem nat_pair_strictMono_right (r : ℕ) {v₁ v₂ : ℕ} (h : v₁ < v₂) :
    Nat.pair r v₁ < Nat.pair r v₂ := by
  simp only [Nat.pair]
  split_ifs with h1 h2 h2
  · have : v₁ * v₁ < v₂ * v₂ := Nat.mul_lt_mul_of_lt_of_le (by omega) h.le (by omega)
    omega
  · omega
  · have hrv₂ : r + 1 ≤ v₂ := h2
    have hsq : (r + 1) * (r + 1) ≤ v₂ * v₂ := Nat.mul_le_mul hrv₂ hrv₂
    have : r * r + r + v₁ < (r + 1) * (r + 1) + r := by
      calc r * r + r + v₁ ≤ r * r + r + r := by omega
        _ < (r + 1) * (r + 1) + r := by ring_nf; omega
    omega
  · omega

/-- Number of options in row `row < 2 * M + R` of a pinched `LCS` gadget. -/
def pinchedRowCount (M R : ℕ) (slotCount bodyCount : ℕ → ℕ) (row : ℕ) : ℕ :=
  if row < M then slotCount row
  else if row < M + R then bodyCount (row - M)
  else slotCount (row - (M + R))

/-- Allowed values in row `row` inside block `(m, u)` of a pinched `LCS` gadget. -/
def pinchedAllowed (M R : ℕ) (compat : ℕ → ℕ → ℕ → ℕ → Bool) (m u row val : ℕ) : Bool :=
  if row == m || row == M + R + m then val == u
  else if decide (row < m) || decide (M + R ≤ row) then true
  else compat m u row val

/-- One candidate block `D(m, u)` across all `2 * M + R` rows. -/
def pinchedBlock (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) (m u : ℕ) : List ℕ :=
  (List.range (M + R + M)).flatMap fun row ↦
    ((List.range (pinchedRowCount M R slotCount bodyCount row)).filter
      (pinchedAllowed M R compat m u row)).map (Nat.pair row)

/-- **Pinched `LCS` gadget**: `2` template strings forcing one choice per row plus `2 * M`
forward/reverse slot strings pinching header `m` and footer `m` to the same choice `u_m` and
enforcing `compat m u_m` on all intermediate rows `m < row < M + R`. -/
def pinchedLCS (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) : LCSInstance :=
  let L := M + R + M
  let rc := pinchedRowCount M R slotCount bodyCount
  let aFwd := (List.range L).flatMap fun row ↦ (List.range (rc row)).map (Nat.pair row)
  let aRev := (List.range L).flatMap fun row ↦ (List.range (rc row)).reverse.map (Nat.pair row)
  let slotPairs := (List.range M).flatMap fun m ↦
    [(List.range (slotCount m)).flatMap (pinchedBlock M R slotCount bodyCount compat m),
     (List.range (slotCount m)).reverse.flatMap (pinchedBlock M R slotCount bodyCount compat m)]
  ⟨aFwd :: aRev :: slotPairs, L⟩

/-- Number of strings in `pinchedLCS` is `2 * M + 2`. -/
@[simp]
theorem pinchedLCS_strings_length (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) :
    (pinchedLCS M R slotCount bodyCount compat).strings.length = 2 * M + 2 := by
  have hflat : ∀ l : List ℕ, ∀ f g : ℕ → List ℕ,
      (l.flatMap fun m ↦ [f m, g m]).length = 2 * l.length := by
    intro l f g
    induction l with
    | nil => simp
    | cons _ ls ih => simp [List.flatMap_cons, ih]; omega
  simp only [pinchedLCS, List.length_cons, hflat, List.length_range]

private theorem sublist_of_singleton_mem {α : Type*} {x : α} {l : List α} (hx : x ∈ l) :
    [x] <+ l :=
  List.singleton_sublist.2 hx

private theorem map_sublist_flatMap {α β : Type*} {l : List α} {f : α → β} {g : α → List β}
    (h : ∀ a ∈ l, f a ∈ g a) : l.map f <+ l.flatMap g := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    rw [List.map_cons, List.flatMap_cons, ← List.singleton_append]
    exact (sublist_of_singleton_mem (h a List.mem_cons_self)).append
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem length_le_one_of_inc_dec {s : List ℕ}
    (hinc : s.Pairwise (· < ·)) (hdec : s.Pairwise (· > ·)) : s.length ≤ 1 := by
  rcases s with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · simp
  · simp
  · simp only [List.pairwise_cons] at hinc hdec
    have h1 : x < y := hinc.1 y List.mem_cons_self
    have h2 : x > y := hdec.1 y List.mem_cons_self
    omega

private theorem append_eq_of_unpair_split {s₁ s₂ t₁ t₂ : List ℕ} {L : ℕ}
    (hs₁ : ∀ x ∈ s₁, (Nat.unpair x).1 < L) (hs₂ : ∀ x ∈ s₂, (Nat.unpair x).1 = L)
    (ht₁ : ∀ x ∈ t₁, (Nat.unpair x).1 < L) (ht₂ : ∀ x ∈ t₂, (Nat.unpair x).1 = L)
    (heq : s₁ ++ s₂ = t₁ ++ t₂) : s₁ = t₁ ∧ s₂ = t₂ := by
  have hlen : s₁.length = t₁.length := by
    rcases lt_trichotomy s₁.length t₁.length with hlt | heql | hgt
    · exfalso
      have hidx : s₁.length < (s₁ ++ s₂).length := by
        rw [heq, List.length_append]; omega
      have hs₂_pos : 0 < s₂.length := by rw [List.length_append] at hidx; omega
      have hx_lhs : (s₁ ++ s₂)[s₁.length]'hidx = s₂[0]'hs₂_pos := by
        simp [List.getElem_append_right le_rfl]
      have hx_rhs : (t₁ ++ t₂)[s₁.length]'(heq ▸ hidx) = t₁[s₁.length]'hlt := by
        simp [List.getElem_append_left hlt]
      have hv_eq : s₂[0]'hs₂_pos = t₁[s₁.length]'hlt := by
        rw [← hx_lhs, ← hx_rhs]; congr 1
      have hL1 := hs₂ _ (List.getElem_mem hs₂_pos)
      have hL2 := ht₁ _ (List.getElem_mem hlt)
      rw [hv_eq] at hL1
      omega
    · exact heql
    · exfalso
      have hidx : t₁.length < (t₁ ++ t₂).length := by
        rw [← heq, List.length_append]; omega
      have ht₂_pos : 0 < t₂.length := by rw [List.length_append] at hidx; omega
      have hx_rhs : (t₁ ++ t₂)[t₁.length]'hidx = t₂[0]'ht₂_pos := by
        simp [List.getElem_append_right le_rfl]
      have hx_lhs : (s₁ ++ s₂)[t₁.length]'(heq.symm ▸ hidx) = s₁[t₁.length]'hgt := by
        simp [List.getElem_append_left hgt]
      have hv_eq : t₂[0]'ht₂_pos = s₁[t₁.length]'hgt := by
        rw [← hx_rhs, ← hx_lhs]; congr 1; exact heq.symm
      have hL1 := ht₂ _ (List.getElem_mem ht₂_pos)
      have hL2 := hs₁ _ (List.getElem_mem hgt)
      rw [hv_eq] at hL1
      omega
  exact List.append_inj heq hlen

private theorem template_fwd_rev_spec (rc : ℕ → ℕ) :
    ∀ (L : ℕ) {s : List ℕ},
      s <+ (List.range L).flatMap (fun i ↦ (List.range (rc i)).map (Nat.pair i)) →
      s <+ (List.range L).flatMap (fun i ↦ (List.range (rc i)).reverse.map (Nat.pair i)) →
      s.length ≤ L ∧
        (L ≤ s.length → ∃ ch : ℕ → ℕ, (∀ i < L, ch i < rc i) ∧
          s = (List.range L).map fun i ↦ Nat.pair i (ch i)) := by
  intro L
  induction L with
  | zero =>
    intro s hfwd _
    simp only [List.range_zero, List.flatMap_nil, List.sublist_nil] at hfwd
    subst hfwd
    exact ⟨le_rfl, fun _ ↦ ⟨fun _ ↦ 0, fun _ h ↦ by simp at h, rfl⟩⟩
  | succ L ih =>
    intro s hfwd hrev
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hfwd hrev
    obtain ⟨s₁, s₂, hs, hs₁_f, hs₂_f⟩ := List.sublist_append_iff.1 hfwd
    obtain ⟨t₁, t₂, ht, ht₁_r, ht₂_r⟩ := List.sublist_append_iff.1 hrev
    have hunp_pre_f : ∀ x ∈ s₁, (Nat.unpair x).1 < L := by
      intro x hx
      have hmem := hs₁_f.subset hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
      obtain ⟨i, hi, v, -, rfl⟩ := hmem
      simpa using hi
    have hunp_last_f : ∀ x ∈ s₂, (Nat.unpair x).1 = L := by
      intro x hx
      have hmem := hs₂_f.subset hx
      simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨v, -, rfl⟩ := hmem
      simp
    have hunp_pre_r : ∀ x ∈ t₁, (Nat.unpair x).1 < L := by
      intro x hx
      have hmem := ht₁_r.subset hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse] at hmem
      obtain ⟨i, hi, v, -, rfl⟩ := hmem
      simpa using hi
    have hunp_last_r : ∀ x ∈ t₂, (Nat.unpair x).1 = L := by
      intro x hx
      have hmem := ht₂_r.subset hx
      simp only [List.mem_map, List.mem_reverse, List.mem_range] at hmem
      obtain ⟨v, -, rfl⟩ := hmem
      simp
    obtain ⟨rfl, rfl⟩ := append_eq_of_unpair_split hunp_pre_f hunp_last_f hunp_pre_r hunp_last_r
      (hs.symm.trans ht)
    obtain ⟨hlen₁, hch₁⟩ := ih hs₁_f ht₁_r
    have hinc₂ : s₂.Pairwise (· < ·) := by
      have hp : ((List.range (rc L)).map (Nat.pair L)).Pairwise (· < ·) :=
        List.pairwise_map.2 (List.pairwise_lt_range.imp fun h ↦ nat_pair_strictMono_right L h)
      exact hp.sublist hs₂_f
    have hdec₂ : s₂.Pairwise (· > ·) := by
      have hp_rev : (List.range (rc L)).reverse.Pairwise (· > ·) :=
        List.pairwise_reverse.2 (List.pairwise_lt_range.imp fun h ↦ h)
      have hp : ((List.range (rc L)).reverse.map (Nat.pair L)).Pairwise (· > ·) :=
        List.pairwise_map.2 (hp_rev.imp fun h ↦ nat_pair_strictMono_right L h)
      exact hp.sublist ht₂_r
    have hlen₂ : s₂.length ≤ 1 := length_le_one_of_inc_dec hinc₂ hdec₂
    have htot : s.length ≤ L + 1 := by
      subst hs; rw [List.length_append]; omega
    refine ⟨htot, fun hge ↦ ?_⟩
    subst hs
    rw [List.length_append] at hge
    have hs₁_eq : s₁.length = L := by omega
    have hs₂_eq : s₂.length = 1 := by omega
    obtain ⟨ch₀, hch₀_lt, hs₁_map⟩ := hch₁ hs₁_eq.ge
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hs₂_eq
    have hx_mem : x ∈ (List.range (rc L)).map (Nat.pair L) := hs₂_f.subset List.mem_cons_self
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx_mem
    have hv_lt : v < rc L := List.mem_range.1 hv
    let ch (i : ℕ) : ℕ := if i = L then v else ch₀ i
    refine ⟨ch, fun i hi ↦ ?_, ?_⟩
    · dsimp only [ch]
      split_ifs with hiL
      · subst hiL; exact hv_lt
      · exact hch₀_lt i (by omega)
    · rw [List.range_succ, List.map_append, List.map_singleton]
      have hmap_eq : (List.range L).map (fun i ↦ Nat.pair i (ch i)) =
          (List.range L).map (fun i ↦ Nat.pair i (ch₀ i)) := by
        refine List.map_congr_left fun i hi ↦ ?_
        have hne : i ≠ L := Nat.ne_of_lt (List.mem_range.1 hi)
        simp [ch, hne]
      rw [hmap_eq, ← hs₁_map]
      simp [ch]

private theorem mem_pinchedBlock_iff {M R : ℕ} {slotCount bodyCount : ℕ → ℕ}
    {compat : ℕ → ℕ → ℕ → ℕ → Bool} {m u row val : ℕ} :
    Nat.pair row val ∈ pinchedBlock M R slotCount bodyCount compat m u ↔
      row < M + R + M ∧ val < pinchedRowCount M R slotCount bodyCount row ∧
        pinchedAllowed M R compat m u row val = true := by
  simp only [pinchedBlock, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Nat.pair_eq_pair]
  constructor
  · rintro ⟨r', hr', v', ⟨hv', hall⟩, rfl, rfl⟩
    exact ⟨hr', hv', hall⟩
  · rintro ⟨hr, hv, hall⟩
    exact ⟨row, hr, val, ⟨hv, hall⟩, rfl, rfl⟩

private theorem mem_mid_of_three_sublist {α : Type*} {a b c : α} {pre mid post : List α}
    (ha : a ∉ pre) (hc : c ∉ post) (hsub : [a, b, c] <+ pre ++ mid ++ post) :
    b ∈ mid := by
  rw [List.append_assoc] at hsub
  obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := List.sublist_append_iff.1 hsub
  rcases w₁ with _ | ⟨x, w₁'⟩
  · simp only [List.nil_append] at hw
    subst hw
    obtain ⟨z₁, z₂, hz, hz₁, hz₂⟩ := List.sublist_append_iff.1 hw₂
    rcases z₁ with _ | ⟨y₁, _ | ⟨y₂, z₁'⟩⟩
    · simp only [List.nil_append] at hz
      subst hz
      exact absurd (hz₂.subset (by simp)) hc
    · simp only [List.cons_append, List.cons.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact absurd (hz₂.subset (by simp)) hc
    · simp only [List.cons_append, List.cons.injEq] at hz
      obtain ⟨rfl, rfl, _⟩ := hz
      exact hz₁.subset (by simp)
  · simp only [List.cons_append, List.cons.injEq] at hw
    obtain ⟨rfl, _⟩ := hw
    exact absurd (hw₁.subset (by simp)) ha

private theorem two_sublist_flatMap_order {α : Type*} {a c : α} {F : ℕ → List α} {l : List ℕ}
    (hsub : [a, c] <+ l.flatMap F) :
    ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i ≤ j ∧ a ∈ F l[i] ∧ c ∈ F l[j] := by
  induction l with
  | nil => simp at hsub
  | cons u us ih =>
    rw [List.flatMap_cons] at hsub
    obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := List.sublist_append_iff.1 hsub
    rcases w₁ with _ | ⟨x, _ | ⟨y, w₁'⟩⟩
    · simp only [List.nil_append] at hw
      subst hw
      obtain ⟨i, j, hi, hj, hij, ha, hc⟩ := ih hw₂
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
        Nat.succ_le_succ hij, by simpa using ha, by simpa using hc⟩
    · simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have ha_mem : a ∈ F u := hw₁.subset List.mem_cons_self
      have hc_mem : c ∈ us.flatMap F := hw₂.subset List.mem_cons_self
      obtain ⟨v, hv, hc_v⟩ := List.mem_flatMap.1 hc_mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, Nat.zero_le _,
        by simpa using ha_mem, by simpa using hc_v⟩
    · simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl, -⟩ := hw
      have ha_mem : a ∈ F u := hw₁.subset List.mem_cons_self
      have hc_mem : c ∈ F u := hw₁.subset (List.mem_cons_of_mem a List.mem_cons_self)
      exact ⟨0, 0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, le_rfl,
        by simpa using ha_mem, by simpa using hc_mem⟩

private theorem mem_drop_range_iff {k L x : ℕ} :
    x ∈ (List.range L).drop k ↔ k ≤ x ∧ x < L := by
  constructor
  · intro hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop, List.length_range] at hidx
    rw [List.getElem_drop, List.getElem_range]
    omega
  · rintro ⟨hkx, hxL⟩
    have hidx : x - k < ((List.range L).drop k).length := by
      simp only [List.length_drop, List.length_range]; omega
    have heq : ((List.range L).drop k)[x - k]'hidx = x := by
      rw [List.getElem_drop, List.getElem_range]; omega
    exact heq ▸ List.getElem_mem hidx

private theorem sublist_map_two {L i j : ℕ} (hij : i < j) (hj : j < L) (f : ℕ → ℕ) :
    [f i, f j] <+ (List.range L).map f := by
  have hsub : [i, j] <+ List.range L := by
    have hsplit : List.take (i + 1) (List.range L) ++ List.drop (i + 1) (List.range L) =
        List.range L := List.take_append_drop _ _
    have h1 : [i] <+ List.take (i + 1) (List.range L) := by
      have hi : i < (List.range L).length := by simp only [List.length_range]; omega
      rw [List.take_succ_eq_append_getElem hi, List.getElem_range]
      exact List.sublist_append_right _ _
    have h2 : [j] <+ List.drop (i + 1) (List.range L) :=
      sublist_of_singleton_mem (mem_drop_range_iff.2 ⟨by omega, hj⟩)
    have hcomb := h1.append h2
    rwa [hsplit] at hcomb
  simpa using hsub.map f

private theorem sublist_map_three {L i q j : ℕ} (hiq : i < q) (hqj : q < j) (hj : j < L)
    (f : ℕ → ℕ) : [f i, f q, f j] <+ (List.range L).map f := by
  have hsub : [i, q, j] <+ List.range L := by
    have hsplit : List.take (q + 1) (List.range L) ++ List.drop (q + 1) (List.range L) =
        List.range L := List.take_append_drop _ _
    have h12 : [i, q] <+ List.take (q + 1) (List.range L) := by
      rw [List.take_range, min_eq_left (by omega)]
      simpa using sublist_map_two hiq (Nat.lt_succ_self q) id
    have h3 : [j] <+ List.drop (q + 1) (List.range L) :=
      sublist_of_singleton_mem (mem_drop_range_iff.2 ⟨by omega, hj⟩)
    have hcomb : ([i, q] ++ [j]) <+ List.take (q + 1) (List.range L) ++
        List.drop (q + 1) (List.range L) := h12.append h3
    rwa [hsplit] at hcomb
  simpa using hsub.map f

/-- **Exact characterization of `pinchedLCS`**. -/
theorem pinchedLCS_mem_iff (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) :
    pinchedLCS M R slotCount bodyCount compat ∈ LongestCommonSubsequence ↔
      ∃ (uChoice bChoice : ℕ → ℕ),
        (∀ m < M, uChoice m < slotCount m) ∧
        (∀ r < R, bChoice r < bodyCount r) ∧
        (∀ m₁ < M, ∀ m₂ < M, m₁ < m₂ → compat m₁ (uChoice m₁) m₂ (uChoice m₂) = true) ∧
        (∀ m < M, ∀ r < R, compat m (uChoice m) (M + r) (bChoice r) = true) := by
  set L := M + R + M
  have hL_eq : L = M + R + M := rfl
  set rc := pinchedRowCount M R slotCount bodyCount
  rw [mem_LongestCommonSubsequence_iff]
  constructor
  · rintro ⟨s, hslen, hall⟩
    have haFwd : s <+ (List.range L).flatMap fun row ↦ (List.range (rc row)).map (Nat.pair row) :=
      hall _ (by simp [pinchedLCS, L, rc])
    have haRev : s <+ (List.range L).flatMap fun row ↦
        (List.range (rc row)).reverse.map (Nat.pair row) :=
      hall _ (by simp [pinchedLCS, L, rc])
    have hslen' : L ≤ s.length := by simpa [pinchedLCS, L] using hslen
    obtain ⟨-, hch_ex⟩ := template_fwd_rev_spec rc L haFwd haRev
    obtain ⟨ch, hch_lt, rfl⟩ := hch_ex hslen'
    have hu_lt : ∀ m < M, ch m < slotCount m := by
      intro m hm
      simpa [rc, pinchedRowCount, hm] using hch_lt m (by omega)
    have hb_lt : ∀ r < R, ch (M + r) < bodyCount r := by
      intro r hr
      have h1 : ¬M + r < M := by omega
      have h2 : M + r < M + R := by omega
      simpa [rc, pinchedRowCount, h1, h2] using hch_lt (M + r) (by omega)
    have hpinch : ∀ m < M, ∀ q, m < q → q < M + R → compat m (ch m) q (ch q) = true := by
      intro m hm q hmq hq_mr
      let blk := pinchedBlock M R slotCount bodyCount compat m
      have hCfwd : ((List.range L).map fun i ↦ Nat.pair i (ch i)) <+
          (List.range (slotCount m)).flatMap blk := by
        refine hall _ ?_
        simp only [pinchedLCS, List.mem_cons, List.mem_flatMap, List.mem_range]
        exact Or.inr (Or.inr ⟨m, hm, Or.inl rfl⟩)
      have hCrev : ((List.range L).map fun i ↦ Nat.pair i (ch i)) <+
          (List.range (slotCount m)).reverse.flatMap blk := by
        refine hall _ ?_
        simp only [pinchedLCS, List.mem_cons, List.mem_flatMap, List.mem_range]
        exact Or.inr (Or.inr ⟨m, hm, Or.inr (Or.inl rfl)⟩)
      have h2_sub : [Nat.pair m (ch m), Nat.pair (M + R + m) (ch (M + R + m))] <+
          (List.range L).map fun i ↦ Nat.pair i (ch i) :=
        sublist_map_two (L := L) (by omega) (by omega) (fun i ↦ Nat.pair i (ch i))
      have hle_fwd : ch m ≤ ch (M + R + m) := by
        obtain ⟨i, j, hi, hj, hij, hmi, hmj⟩ := two_sublist_flatMap_order (h2_sub.trans hCfwd)
        simp only [List.length_range] at hi hj
        simp only [List.getElem_range] at hmi hmj
        have hi_eq : ch m = i := by
          have := (mem_pinchedBlock_iff.1 hmi).2.2
          simpa [pinchedAllowed] using this
        have hj_eq : ch (M + R + m) = j := by
          have := (mem_pinchedBlock_iff.1 hmj).2.2
          simpa [pinchedAllowed] using this
        omega
      have hle_rev : ch (M + R + m) ≤ ch m := by
        obtain ⟨i, j, hi, hj, hij, hmi, hmj⟩ := two_sublist_flatMap_order (h2_sub.trans hCrev)
        simp only [List.length_reverse, List.length_range] at hi hj
        simp only [List.getElem_reverse, List.length_range, List.getElem_range] at hmi hmj
        have hi_eq : ch m = slotCount m - 1 - i := by
          have := (mem_pinchedBlock_iff.1 hmi).2.2
          simpa [pinchedAllowed] using this
        have hj_eq : ch (M + R + m) = slotCount m - 1 - j := by
          have := (mem_pinchedBlock_iff.1 hmj).2.2
          simpa [pinchedAllowed] using this
        omega
      have heq_ftr : ch (M + R + m) = ch m := le_antisymm hle_rev hle_fwd
      set u := ch m
      have hu_m : u < slotCount m := hu_lt m hm
      have hrange_split : List.range (slotCount m) =
          List.range u ++ [u] ++ (List.range (slotCount m)).drop (u + 1) := by
        have h1 := (List.take_append_drop (u + 1) (List.range (slotCount m))).symm
        have hu_len : u < (List.range (slotCount m)).length := by simp [hu_m]
        rw [List.take_succ_eq_append_getElem hu_len, List.getElem_range,
          List.take_range, min_eq_left (by omega)] at h1
        exact h1
      have h3_sub : [Nat.pair m u, Nat.pair q (ch q), Nat.pair (M + R + m) u] <+
          (List.range (slotCount m)).flatMap blk := by
        have h3 := sublist_map_three (L := L) (j := M + R + m) hmq (by omega) (by omega)
          (fun i ↦ Nat.pair i (ch i))
        rw [heq_ftr] at h3
        exact h3.trans hCfwd
      rw [hrange_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton] at h3_sub
      have hnot_pre : Nat.pair m u ∉ (List.range u).flatMap blk := by
        intro hmem
        obtain ⟨u', hu', hblk⟩ := List.mem_flatMap.1 hmem
        have hu'_lt : u' < u := List.mem_range.1 hu'
        have hall_u' := (mem_pinchedBlock_iff.1 hblk).2.2
        have : u = u' := by simpa [pinchedAllowed] using hall_u'
        omega
      have hnot_post : Nat.pair (M + R + m) u ∉
          ((List.range (slotCount m)).drop (u + 1)).flatMap blk := by
        intro hmem
        obtain ⟨u', hu', hblk⟩ := List.mem_flatMap.1 hmem
        have hu'_ge := (mem_drop_range_iff.1 hu').1
        have hall_u' := (mem_pinchedBlock_iff.1 hblk).2.2
        have : u = u' := by simpa [pinchedAllowed] using hall_u'
        omega
      have hmid := mem_mid_of_three_sublist hnot_pre hnot_post h3_sub
      have hall_q := (mem_pinchedBlock_iff.1 hmid).2.2
      have hne1 : ¬(q = m) := by omega
      have hne2 : ¬(q = M + R + m) := by omega
      have hnot1 : ¬(q < m) := by omega
      have hnot2 : ¬(M + R ≤ q) := by omega
      simpa [pinchedAllowed, hne1, hne2, hnot1, hnot2] using hall_q
    refine ⟨ch, fun r ↦ ch (M + r), hu_lt, hb_lt, ?_, ?_⟩
    · intro m₁ hm₁ m₂ hm₂ hm₁₂
      exact hpinch m₁ hm₁ m₂ hm₁₂ (by omega)
    · intro m hm r hr
      exact hpinch m hm (M + r) (by omega) (by omega)
  · rintro ⟨uChoice, bChoice, hu, hb, hcompat_slots, hcompat_body⟩
    let ch (row : ℕ) : ℕ :=
      if row < M then uChoice row
      else if row < M + R then bChoice (row - M)
      else uChoice (row - (M + R))
    have hch_rc : ∀ row < L, ch row < rc row := by
      intro row hrow
      dsimp only [ch, rc, pinchedRowCount]
      split_ifs with h1 h2
      · exact hu row h1
      · exact hb (row - M) (by omega)
      · exact hu (row - (M + R)) (by omega)
    let s := (List.range L).map fun row ↦ Nat.pair row (ch row)
    refine ⟨s, by simp [s, pinchedLCS, L], fun t ht ↦ ?_⟩
    simp only [pinchedLCS, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
    rcases ht with rfl | rfl | ⟨m, hm, hm_str⟩
    · refine map_sublist_flatMap fun row hrow ↦ ?_
      exact List.mem_map_of_mem (List.mem_range.2 (hch_rc row (List.mem_range.1 hrow)))
    · refine map_sublist_flatMap fun row hrow ↦ ?_
      exact List.mem_map_of_mem
        (List.mem_reverse.2 (List.mem_range.2 (hch_rc row (List.mem_range.1 hrow))))
    · have hs_blk : s <+ pinchedBlock M R slotCount bodyCount compat m (uChoice m) := by
        refine map_sublist_flatMap fun row hrow ↦ ?_
        have hrow_lt : row < L := List.mem_range.1 hrow
        refine List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 (hch_rc row hrow_lt), ?_⟩)
        unfold pinchedAllowed
        by_cases heq1 : row = m
        · subst heq1
          simp [ch, hm]
        · by_cases heq2 : row = M + R + m
          · subst heq2
            have h1 : ¬M + R + m < M := by omega
            have h2 : ¬M + R + m < M + R := by omega
            have h3 : M + R + m - (M + R) = m := by omega
            simp [ch, h1, h2, h3]
          · have hhdr_f : (row == m || row == M + R + m) = false := by
              simp [beq_eq_false_iff_ne, heq1, heq2]
            simp only [hhdr_f, Bool.false_eq_true, ↓reduceIte]
            by_cases hout : row < m ∨ M + R ≤ row
            · have hout_t : (decide (row < m) || decide (M + R ≤ row)) = true := by
                rcases hout with h | h <;> simp [h]
              simp [hout_t]
            · have hout_f : (decide (row < m) || decide (M + R ≤ row)) = false := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨fun h ↦ hout (Or.inl h), fun h ↦ hout (Or.inr h)⟩
              simp only [hout_f, Bool.false_eq_true, ↓reduceIte]
              have hgt : m < row := by omega
              have hlt : row < M + R := by omega
              by_cases hrowM : row < M
              · simp only [ch, hrowM, ↓reduceIte]
                exact hcompat_slots m hm row hrowM hgt
              · have heq_body : row = M + (row - M) := by omega
                have hr_lt : row - M < R := by omega
                have hbody_ch : ch row = bChoice (row - M) := by
                  simp [ch, hrowM, hlt]
                rw [hbody_ch]
                nth_rw 1 [heq_body]
                exact hcompat_body m hm (row - M) hr_lt
      have hu_mem : uChoice m ∈ List.range (slotCount m) := List.mem_range.2 (hu m hm)
      have hblk_sub_flat : ∀ l : List ℕ, uChoice m ∈ l →
          pinchedBlock M R slotCount bodyCount compat m (uChoice m) <+
            l.flatMap (pinchedBlock M R slotCount bodyCount compat m) := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons x xs ih =>
          rw [List.flatMap_cons]
          rcases List.mem_cons.1 hl with rfl | hxs
          · exact List.sublist_append_left _ _
          · exact (ih hxs).trans (List.sublist_append_right _ _)
      simp only [List.not_mem_nil, or_false] at hm_str
      rcases hm_str with rfl | rfl
      · exact hs_blk.trans (hblk_sub_flat _ hu_mem)
      · exact hs_blk.trans (hblk_sub_flat _ (List.mem_reverse.2 hu_mem))

private theorem computableInPolyTime_natPair {γ : Type} {encIn : γ ↪ List Bool}
    {r v : γ → ℕ} (hr : ComputableInPolyTime r encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ Nat.pair (r a) (v a)) encIn encNat := by
  have hu : ComputableInPolyTime
      (fun a ↦ if decide (r a < v a) then v a * v a + r a else r a * r a + r a + v a)
      encIn encUnary := by
    polytime
  have heq : (fun a ↦ Nat.pair (r a) (v a)) =
      fun a ↦ if decide (r a < v a) then v a * v a + r a else r a * r a + r a + v a := by
    funext a
    simp [Nat.pair]
  rw [heq]
  exact ComputableInPolyTime.unary_to_binary.comp hu

/-- **`pinchedLCS` is computable in polynomial time** when `M`, `R`, `slotCount`, and `bodyCount`
are polynomial-time computable in unary and `compat` is polynomial-time computable. -/
theorem computableInPolyTime_pinchedLCS {γ : Type} {encIn : γ ↪ List Bool}
    {M R : γ → ℕ} {slotCount bodyCount : γ → ℕ → ℕ}
    {compat : γ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hM : ComputableInPolyTime M encIn encUnary)
    (hR : ComputableInPolyTime R encIn encUnary)
    (hslot : ComputableInPolyTime (fun p : γ × ℕ ↦ slotCount p.1 p.2)
      (encPair encIn encUnary) encUnary)
    (hbody : ComputableInPolyTime (fun p : γ × ℕ ↦ bodyCount p.1 p.2)
      (encPair encIn encUnary) encUnary)
    (hcompat : ComputableInPolyTime
      (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ compat p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) encUnary) encBool) :
    ComputableInPolyTime
      (fun a ↦ pinchedLCS (M a) (R a) (slotCount a) (bodyCount a) (compat a))
      encIn encLCSInstance := by
  have hL : ComputableInPolyTime (fun a ↦ M a + R a + M a) encIn encUnary := by polytime
  have hrc : ComputableInPolyTime
      (fun p : γ × ℕ ↦ pinchedRowCount (M p.1) (R p.1) (slotCount p.1) (bodyCount p.1) p.2)
      (encPair encIn encUnary) encUnary := by
    have heq : (fun p : γ × ℕ ↦
        pinchedRowCount (M p.1) (R p.1) (slotCount p.1) (bodyCount p.1) p.2) =
      fun p ↦
        if decide (p.2 < M p.1) then slotCount p.1 p.2
        else if decide (p.2 < M p.1 + R p.1) then bodyCount p.1 (p.2 - M p.1)
        else slotCount p.1 (p.2 - (M p.1 + R p.1)) := by
      funext p; simp [pinchedRowCount]
    rw [heq]
    let encP := encPair encIn encUnary
    have hp1 := ComputableInPolyTime.fst encIn encUnary
    have hp2 := ComputableInPolyTime.snd encIn encUnary
    have hM1 := hM.comp hp1
    have hR1 := hR.comp hp1
    have hs_dir := hslot
    have hb_sub := hbody.comp (hp1.prod (ComputableInPolyTime.unary_sub' hp2 hM1))
    have hs_sub := hslot.comp (hp1.prod
      (ComputableInPolyTime.unary_sub' hp2 (ComputableInPolyTime.unary_add' hM1 hR1)))
    dsimp only [Function.comp_def] at hM1 hR1 hb_sub hs_sub
    polytime
  have haFwd : ComputableInPolyTime
      (fun a ↦ (List.range (M a + R a + M a)).flatMap fun row ↦
        (List.range (pinchedRowCount (M a) (R a) (slotCount a) (bodyCount a) row)).map
          (Nat.pair row))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
    let encP1 := encPair encIn encUnary
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hrc) ?_
    exact computableInPolyTime_natPair
      ((ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst encP1 encUnary))
      (ComputableInPolyTime.snd encP1 encUnary)
  have haRev : ComputableInPolyTime
      (fun a ↦ (List.range (M a + R a + M a)).flatMap fun row ↦
        (List.range (pinchedRowCount (M a) (R a) (slotCount a) (bodyCount a) row)).reverse.map
          (Nat.pair row))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
    let encP1 := encPair encIn encUnary
    have hrr := (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.range.comp hrc)
    refine ComputableInPolyTime.mapWithInput hrr ?_
    exact computableInPolyTime_natPair
      ((ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst encP1 encUnary))
      (ComputableInPolyTime.snd encP1 encUnary)
  have hblk : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ ↦
        pinchedBlock (M q.1.1) (R q.1.1) (slotCount q.1.1) (bodyCount q.1.1)
          (compat q.1.1) q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) (encList encNat) := by
    let encQ := encPair (encPair encIn encUnary) encUnary
    have hqa : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ ↦ q.1.1) encQ encIn := by fun_prop
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hL.comp hqa)) ?_
    let encQ1 := encPair encQ encUnary
    have hq1_a : ComputableInPolyTime (fun z : ((γ × ℕ) × ℕ) × ℕ ↦ z.1.1.1) encQ1 encIn := by
      fun_prop
    have hq1_row : ComputableInPolyTime (fun z : ((γ × ℕ) × ℕ) × ℕ ↦ z.2) encQ1 encUnary := by
      fun_prop
    have hrc_q1 := hrc.comp (hq1_a.prod hq1_row)
    have hfilt : ComputableInPolyTime
        (fun z : ((γ × ℕ) × ℕ) × ℕ ↦
          (List.range (pinchedRowCount (M z.1.1.1) (R z.1.1.1) (slotCount z.1.1.1)
            (bodyCount z.1.1.1) z.2)).filter
            (pinchedAllowed (M z.1.1.1) (R z.1.1.1) (compat z.1.1.1) z.1.1.2 z.1.2 z.2))
        encQ1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hrc_q1) ?_
      let encQ2 := encPair encQ1 encUnary
      have ha2 : ComputableInPolyTime (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.1.1)
          encQ2 encIn := by fun_prop
      have hm2 : ComputableInPolyTime (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.1.2)
          encQ2 encUnary := by fun_prop
      have hu2 : ComputableInPolyTime (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.2)
          encQ2 encUnary := by fun_prop
      have hrow2 : ComputableInPolyTime (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.2)
          encQ2 encUnary := by fun_prop
      have hval2 : ComputableInPolyTime (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ w.2)
          encQ2 encUnary := by fun_prop
      have hM2 := hM.comp ha2
      have hR2 := hR.comp ha2
      dsimp only [Function.comp_def] at hM2 hR2
      unfold pinchedAllowed
      polytime
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact computableInPolyTime_natPair
      (hq1_row.comp (ComputableInPolyTime.fst encQ1 encUnary))
      (ComputableInPolyTime.snd encQ1 encUnary)
  have hslotPairs : ComputableInPolyTime
      (fun a ↦ (List.range (M a)).flatMap fun m ↦
        [(List.range (slotCount a m)).flatMap
            (pinchedBlock (M a) (R a) (slotCount a) (bodyCount a) (compat a) m),
         (List.range (slotCount a m)).reverse.flatMap
            (pinchedBlock (M a) (R a) (slotCount a) (bodyCount a) (compat a) m)])
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM) ?_
    have hCf := ComputableInPolyTime.flatMapWithInput
      (f := fun (p : γ × ℕ) u ↦
        pinchedBlock (M p.1) (R p.1) (slotCount p.1) (bodyCount p.1) (compat p.1) p.2 u)
      (ComputableInPolyTime.range.comp hslot) hblk
    have hCr := ComputableInPolyTime.flatMapWithInput
      (f := fun (p : γ × ℕ) u ↦
        pinchedBlock (M p.1) (R p.1) (slotCount p.1) (bodyCount p.1) (compat p.1) p.2 u)
      ((ComputableInPolyTime.listReverse encUnary).comp (ComputableInPolyTime.range.comp hslot))
      hblk
    exact ComputableInPolyTime.cons' hCf
      (ComputableInPolyTime.cons' hCr (ComputableInPolyTime.const []))
  have hstrs : ComputableInPolyTime
      (fun a ↦ (pinchedLCS (M a) (R a) (slotCount a) (bodyCount a) (compat a)).strings)
      encIn (encList (encList encNat)) :=
    ComputableInPolyTime.cons' haFwd (ComputableInPolyTime.cons' haRev hslotPairs)
  exact computableInPolyTime_lcs_mk hstrs (ComputableInPolyTime.unary_to_binary.comp hL)

-- Non-vacuity benchmark: `pinchedLCS` with 1 slot (`M = 1`) and 1 body row (`R = 1`).
example : pinchedLCS 1 1 (fun _ ↦ 2) (fun _ ↦ 2) (fun _ u _ v ↦ u == v) ∈
    LongestCommonSubsequence :=
  (pinchedLCS_mem_iff 1 1 _ _ _).2
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ Nat.one_lt_two, fun _ _ ↦ Nat.one_lt_two,
      fun _ hm₁ _ hm₂ hlt ↦ by omega, fun _ _ _ _ ↦ rfl⟩

end Complexity

end PaperLib
