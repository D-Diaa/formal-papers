module

public import PaperLib.GroupTheory.SmallCancellation.FreeProductMinimal

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Dual Edge Contraction and Orbit-Filter Primitives

Develops combinatorial dual-map edge contraction (`dualMap`, `contractEdge`) on planar
combinatorial maps (`Group.CombMap`) together with general permutation-orbit filtering lemmas
(`orbit_filter_eq`, `first_surviving_orbit_filter`) and duplicate-free list deletion/merge
primitives used to eliminate degree-`2` same-factor vertices in minimal free-product van Kampen
diagrams.

## Main declarations

* `Monoid.CoprodI.orbit_filter_eq`: equates a contracted-map face cycle with the filtered parent
  face cycle when each contracted step jumps over a set `bad` of removed darts.
* `Monoid.CoprodI.first_surviving_orbit_filter`: shifts an orbit start dart to the first surviving
  dart without changing the filtered orbit list.
* `Monoid.CoprodI.dualMap`, `Monoid.CoprodI.contractEdge`: combinatorial dual map and dual edge
  contraction preserving planarity (`eulerChar = 2`) on each connected component.
* `Monoid.CoprodI.contractEdge_restrictComp`, `Monoid.CoprodI.contractEdge_restrictComp_step`,
  `Monoid.CoprodI.double_contract_step`: planarity and jump-step characterizations for single and
  double edge contractions.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section OrbitAndListFilter

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Clean cycle-filter lemma: tracks cumulative `p`-indices `pos i` along `(q ^ i) y`, showing
`pos 0 = 0 < pos 1 < ... < pos (K - 1) < L = pos K` and that `{pos i}` is the exact set of
indices `j < L` with `(p ^ j) (val y) ∉ bad`. -/
theorem orbit_filter_eq {α β : Type*} [Finite α] [Finite β] [DecidableEq α]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (val : β → α) (hval : Function.Injective val)
    (bad : Finset α) (hval_not_bad : ∀ z : β, val z ∉ bad)
    (hstep : ∀ z : β,
      ∃ k ≥ 1, (∀ t, 1 ≤ t → t < k → (p ^ t) (val z) ∈ bad) ∧ (p ^ k) (val z) = val (q z))
    (y : β) :
    ((List.finRange (cycleLen q y)).map fun i ↦ val ((q ^ i.1) y)) =
      (((List.finRange (cycleLen p (val y))).map fun j ↦ (p ^ j.1) (val y)).filter
        fun u ↦ u ∉ bad) := by
  classical
  set L := cycleLen p (val y)
  set K := cycleLen q y
  have hL_pos : 0 < L := cycleLen_pos p (val y)
  have hK_pos : 0 < K := cycleLen_pos q y
  have hstep_le : ∀ z : β, p.SameCycle (val y) (val z) →
      ∃ k, 1 ≤ k ∧ k ≤ L ∧ (∀ t, 1 ≤ t → t < k → (p ^ t) (val z) ∈ bad) ∧
        (p ^ k) (val z) = val (q z) := by
    intro z hsc
    obtain ⟨k, hk1, hbad, hEq⟩ := hstep z
    have hclz : cycleLen p (val z) = L := (cycleLen_of_sameCycle p hsc).symm
    by_cases hle : k ≤ L
    · exact ⟨k, hk1, hle, hbad, hEq⟩
    · exfalso
      have h1 := hbad L hL_pos (by omega)
      rw [← hclz, pow_cycleLen] at h1
      exact hval_not_bad z h1
  have hq_sc : ∀ i : ℕ, p.SameCycle (val y) (val ((q ^ i) y)) := by
    intro i; induction i with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      obtain ⟨k, _, _, hEq⟩ := hstep ((q ^ i) y)
      rw [pow_succ', Equiv.Perm.mul_apply, ← hEq]
      exact ih.trans ((sameCycle_iff_exists_nat_pow p _ _).mpr ⟨k, rfl⟩)
  choose stepK hstepK using fun i : ℕ ↦ hstep_le ((q ^ i) y) (hq_sc i)
  let pos : ℕ → ℕ := fun i ↦ ∑ r ∈ Finset.range i, stepK r
  have hpos_zero : pos 0 = 0 := by simp [pos]
  have hpos_succ : ∀ i, pos (i + 1) = pos i + stepK i := fun i ↦ Finset.sum_range_succ _ i
  have hpos_strict : StrictMono pos := strictMono_nat_of_lt_succ fun i ↦ by
    rw [hpos_succ]; have := (hstepK i).1; omega
  have hpos_val : ∀ i, (p ^ (pos i)) (val y) = val ((q ^ i) y) := by
    intro i; induction i with
    | zero => simp [pos]
    | succ i ih =>
      rw [hpos_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, (hstepK i).2.2.2,
        pow_succ', Equiv.Perm.mul_apply]
  have hgap_bad : ∀ i t, pos i < t → t < pos (i + 1) → (p ^ t) (val y) ∈ bad := by
    intro i t h1 h2
    rw [hpos_succ] at h2
    have h3 : (p ^ t) (val y) = (p ^ (t - pos i)) (val ((q ^ i) y)) := by
      rw [← hpos_val i, ← Equiv.Perm.mul_apply, ← pow_add, show t - pos i + pos i = t by omega]
    rw [h3]
    exact (hstepK i).2.2.1 (t - pos i) (by omega) (by omega)
  have hpos_lt : ∀ i < K, pos i < L := by
    intro i hi
    by_contra hge
    have hex : ∃ j, L ≤ pos j := ⟨i, by omega⟩
    let j := Nat.find hex
    have hj_ge : L ≤ pos j := Nat.find_spec hex
    have hj_le : j ≤ i := Nat.find_min' hex (by omega)
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
      rw [hj0, hpos_zero] at hj_ge
      omega
    have hj_prev : pos (j - 1) < L := by
      have hlt : ¬ L ≤ pos (j - 1) := Nat.find_min hex (by omega)
      omega
    have hj_eq : pos j = L := by
      by_contra hne
      have hnext : pos (j - 1 + 1) = pos j := congrArg pos (by omega)
      have hbadL := hgap_bad (j - 1) L hj_prev (by omega)
      rw [pow_cycleLen] at hbadL
      exact hval_not_bad y hbadL
    have hqy : (q ^ j) y = y := hval (by rw [← hpos_val j, hj_eq, pow_cycleLen])
    exact cycleLen_minimal q y hj_pos (by omega) hqy
  have hpos_K : pos K = L := by
    have hK_prev : pos (K - 1) < L := hpos_lt (K - 1) (by omega)
    have hK_ge : L ≤ pos K := by
      by_contra hlt
      have h1 : (p ^ (pos K)) (val y) = val y := by rw [hpos_val K, pow_cycleLen]
      exact cycleLen_minimal p (val y) (by
        have := hpos_strict hK_pos; rw [hpos_zero] at this; exact this) (by omega) h1
    by_contra hne
    have hnext : pos (K - 1 + 1) = pos K := congrArg pos (by omega)
    have hbadL := hgap_bad (K - 1) L hK_prev (by omega)
    rw [pow_cycleLen] at hbadL
    exact hval_not_bad y hbadL
  have hprefix : ∀ n ≤ K,
      ((List.range n).map fun i ↦ val ((q ^ i) y)) =
        (((List.range (pos n)).map fun j ↦ (p ^ j) (val y)).filter fun u ↦ u ∉ bad) := by
    intro n; induction n with
    | zero => intro _; simp [pos]
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.map_singleton, ih (by omega), hpos_succ]
      have hsplit : List.range (pos n + stepK n) =
          List.range (pos n) ++ [pos n] ++
            ((List.range (stepK n - 1)).map (fun t ↦ pos n + 1 + t)) := by
        have hstep1 := (hstepK n).1
        apply List.ext_getElem
        · simp; omega
        · intro r h1 h2
          simp only [List.getElem_range]
          by_cases hr1 : r < pos n
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          · by_cases hr2 : r = pos n
            · subst hr2
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_range, List.length_singleton,
                List.getElem_map, List.getElem_range]
              omega
      have hdec : decide ((p ^ (pos n)) (val y) ∉ bad) = true :=
        decide_eq_true (by rw [hpos_val n]; exact hval_not_bad _)
      rw [hsplit, List.map_append, List.map_append, List.filter_append, List.filter_append,
        List.map_singleton, List.filter_cons_of_pos (p := fun u ↦ decide (u ∉ bad)) hdec,
        List.filter_nil, hpos_val n]
      have hrest_nil :
          (((List.range (stepK n - 1)).map (fun t ↦ pos n + 1 + t)).map
            fun j ↦ (p ^ j) (val y)).filter (fun u ↦ u ∉ bad) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        simp only [List.mem_map, List.mem_range] at hu
        rcases hu with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        simp only [decide_eq_true_eq, not_not]
        exact hgap_bad n (pos n + 1 + t) (by omega) (by rw [hpos_succ]; omega)
      rw [hrest_nil, List.append_nil]
  have hfin_range : ∀ (m : ℕ) (f : ℕ → α),
      (List.finRange m).map (fun i ↦ f i.1) = (List.range m).map f := fun m f ↦ by
    apply List.ext_getElem <;> simp
  rw [hfin_range K (fun i ↦ val ((q ^ i) y)), hfin_range L (fun j ↦ (p ^ j) (val y)), ← hpos_K]
  exact hprefix K le_rfl

/-- Every orbit list of length `cycleLen p a` is duplicate-free. -/
theorem orbit_list_nodup {α : Type*} [Finite α] (p : Equiv.Perm α) (a : α) :
    ((List.finRange (cycleLen p a)).map fun i ↦ (p ^ i.1) a).Nodup :=
  (List.nodup_finRange _).map (pow_injOn_fin_cycleLen p a)

/-- Membership in the `M.φ`-orbit list of `a` is equivalent to lying in `faceOf M a`. -/
theorem orbit_mem_iff {M : CombMap} (a u : M.Dart) :
    u ∈ ((List.finRange (cycleLen M.φ a)).map fun j ↦ (M.φ ^ j.1) a) ↔
      faceOf M u = faceOf M a := by
  simp only [List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ faceOf_pow_φ M j.1 a, fun hu ↦ ?_⟩
  rcases (sameCycle_iff_exists_nat_pow M.φ a u).mp ((faceOf_eq_iff M _ _).mp hu.symm) with ⟨k, hk⟩
  exact ⟨⟨k % cycleLen M.φ a, Nat.mod_lt k (cycleLen_pos _ _)⟩, by rw [pow_mod_cycleLen, hk]⟩

/-- First-surviving-dart lemma: if `orbA` is the `M.φ`-orbit list of `a` and `bad` does not cover
all of `orbA`, then starting at the first element `u₀` of `orbA.filter (· ∉ bad)` keeps the
filtered orbit list identical to `orbA.filter (· ∉ bad)`. -/
theorem first_surviving_orbit_filter {M : CombMap} (a : M.Dart) (bad : Finset M.Dart)
    (hne : (((List.finRange (cycleLen M.φ a)).map fun j ↦ (M.φ ^ j.1) a).filter
      fun u ↦ u ∉ bad) ≠ []) :
    ∃ u₀ : M.Dart, faceOf M u₀ = faceOf M a ∧ u₀ ∉ bad ∧
      (((List.finRange (cycleLen M.φ u₀)).map fun j ↦ (M.φ ^ j.1) u₀).filter fun u ↦ u ∉ bad) =
        (((List.finRange (cycleLen M.φ a)).map fun j ↦ (M.φ ^ j.1) a).filter fun u ↦ u ∉ bad) := by
  set orbA := (List.finRange (cycleLen M.φ a)).map fun j ↦ (M.φ ^ j.1) a
  have hndA : orbA.Nodup := orbit_list_nodup M.φ a
  have hpos_f : 0 < (orbA.filter fun u ↦ u ∉ bad).length := List.length_pos_of_ne_nil hne
  let u₀ := (orbA.filter fun u ↦ u ∉ bad)[0]'hpos_f
  have hu₀_mem := List.mem_filter.mp (List.getElem_mem hpos_f)
  have hu₀_not : u₀ ∉ bad := of_decide_eq_true hu₀_mem.2
  rcases List.mem_map.mp hu₀_mem.1 with ⟨⟨m, hm⟩, _, hm_eq⟩
  have hm_u0 : (M.φ ^ m) a = u₀ := hm_eq
  have hu₀_face : faceOf M u₀ = faceOf M a := by rw [← hm_u0]; exact faceOf_pow_φ M m a
  refine ⟨u₀, hu₀_face, hu₀_not, ?_⟩
  have hcl_eq : cycleLen M.φ u₀ = cycleLen M.φ a :=
    cycleLen_of_sameCycle M.φ ((faceOf_eq_iff M _ _).mp hu₀_face)
  have hrot_orb : ((List.finRange (cycleLen M.φ u₀)).map fun j ↦ (M.φ ^ j.1) u₀) =
      orbA.drop m ++ orbA.take m := by
    apply List.ext_getElem
    · simp [orbA, hcl_eq]; omega
    · intro j h1 h2
      have hj_lt : j < cycleLen M.φ a := by
        simp only [List.length_map, List.length_finRange, hcl_eq] at h1; exact h1
      have hj_pow : (M.φ ^ j) u₀ = (M.φ ^ (j + m)) a := by
        rw [← hm_u0, ← Equiv.Perm.mul_apply, ← pow_add]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hj_pow]
      by_cases hjm : j + m < cycleLen M.φ a
      · rw [List.getElem_append_left (by simp [orbA]; omega), List.getElem_drop]
        simp only [orbA, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        congr 2; omega
      · rw [List.getElem_append_right (by simp [orbA]; omega), List.getElem_take]
        simp only [orbA, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        have hlen_d : (orbA.drop m).length = cycleLen M.φ a - m := by simp [orbA]
        have hsub_eq : j + m = (j - (orbA.drop m).length) + cycleLen M.φ a := by omega
        rw [hsub_eq, pow_add, Equiv.Perm.mul_apply, pow_cycleLen]
  have htake_bad : (orbA.take m).filter (fun u ↦ u ∉ bad) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx; by_contra hnot
    have hx_not : x ∉ bad := of_decide_eq_true (by simpa using hnot)
    have hpre_ne : (orbA.take m).filter (fun u ↦ u ∉ bad) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hx_not⟩)
    have hpre_pos : 0 < ((orbA.take m).filter fun u ↦ u ∉ bad).length :=
      List.length_pos_of_ne_nil hpre_ne
    have hsplit_f : orbA.filter (fun u ↦ u ∉ bad) =
        (orbA.take m).filter (fun u ↦ u ∉ bad) ++ (orbA.drop m).filter (fun u ↦ u ∉ bad) := by
      rw [← List.filter_append, List.take_append_drop]
    have h0_eq : u₀ = ((orbA.take m).filter fun u ↦ u ∉ bad)[0]'hpre_pos := by
      change (orbA.filter fun u ↦ u ∉ bad)[0]'hpos_f = _
      simp only [hsplit_f, List.getElem_append_left hpre_pos]
    have hu₀_in_take : u₀ ∈ orbA.take m :=
      (List.mem_filter.mp (h0_eq ▸ List.getElem_mem hpre_pos)).1
    have hnd_split : (orbA.take m ++ orbA.drop m).Nodup := by rwa [List.take_append_drop]
    have hu₀_drop : u₀ ∈ orbA.drop m := by
      have hm' : m < orbA.length := by
        simp only [orbA, List.length_map, List.length_finRange]; exact hm
      rw [List.drop_eq_getElem_cons hm']
      have hget : orbA[m]'hm' = u₀ := by simp [orbA, hm_u0]
      rw [hget]; exact List.mem_cons_self ..
    exact (List.nodup_append.mp hnd_split).2.2 u₀ hu₀_in_take u₀ hu₀_drop rfl
  rw [hrot_orb, List.filter_append, htake_bad, List.append_nil]
  conv_rhs => rw [← List.take_append_drop m orbA]
  rw [List.filter_append, htake_bad, List.nil_append]

/-- Deleting a list element at index `p` from a `Nodup` list `L` equals `L.filter (· ≠ L[p])`. -/
theorem filter_ne_of_nodup_getElem {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {p : ℕ} (hp : p < L.length) :
    L.filter (fun x ↦ x ≠ L[p]) = L.take p ++ L.drop (p + 1) := by
  set a := L[p]
  have hsplit : L = L.take p ++ a :: L.drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hnd' : (L.take p ++ a :: L.drop (p + 1)).Nodup := hsplit ▸ hnd
  rw [List.nodup_append] at hnd'
  have hnot_take : a ∉ L.take p := fun hm ↦ hnd'.2.2 a hm a (List.mem_cons_self ..) rfl
  have hnot_drop : a ∉ L.drop (p + 1) := (List.nodup_cons.mp hnd'.2.1).1
  have hft : (L.take p).filter (fun x ↦ x ≠ a) = L.take p :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun h : x = a ↦ hnot_take (h ▸ hx)
  have hfd : (L.drop (p + 1)).filter (fun x ↦ x ≠ a) = L.drop (p + 1) :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun h : x = a ↦ hnot_drop (h ▸ hx)
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.filter_cons_of_neg (by simp), hft, hfd]

/-- Filtering out `{L[p], L[p + 1]}` from a `Nodup` list `L` yields `L.take p ++ L.drop (p + 2)`. -/
theorem filter_pair_of_nodup {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {p : ℕ} (hp : p + 1 < L.length) :
    L.filter (fun x ↦ x ∉ ({L[p], L[p + 1]} : Finset α)) = L.take p ++ L.drop (p + 2) := by
  have h1 : L.filter (fun x ↦ x ∉ ({L[p], L[p + 1]} : Finset α)) =
      (L.filter (fun x ↦ x ≠ L[p + 1])).filter (fun x ↦ x ≠ L[p]) := by
    rw [List.filter_filter]; congr 1; funext x; simp
  have hnd₁ : (L.take (p + 1) ++ L.drop (p + 2)).Nodup := by
    rw [← filter_ne_of_nodup_getElem hnd hp]; exact hnd.filter _
  rw [h1, filter_ne_of_nodup_getElem hnd hp]
  set L₁ := L.take (p + 1) ++ L.drop (p + 2)
  have hp₁ : p < L₁.length := by simp [L₁]; omega
  have hget₁ : L₁[p]'hp₁ = L[p] := by
    simp only [L₁]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  have hfilt₁ := filter_ne_of_nodup_getElem hnd₁ hp₁
  rw [hget₁] at hfilt₁
  rw [hfilt₁]
  have htake : L₁.take p = L.take p := by
    simp only [L₁, List.take_append_of_le_length (by simp; omega : p ≤ (L.take (p + 1)).length),
      List.take_take, Nat.min_eq_left (by omega : p ≤ p + 1)]
  have hdrop : L₁.drop (p + 1) = L.drop (p + 2) := by
    simp only [L₁, List.drop_append]
    have hlen : (L.take (p + 1)).length = p + 1 := by simp; omega
    rw [hlen, Nat.sub_self, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_zero]
  rw [htake, hdrop]

/-- Length lower bound when filtering a duplicate-free list against a finite set `bad`. -/
theorem length_filter_not_mem_ge {α : Type*} [DecidableEq α] (L : List α) (bad : Finset α)
    (hnd : L.Nodup) :
    L.length - (bad.filter fun u ↦ u ∈ L).card ≤ (L.filter fun u ↦ u ∉ bad).length := by
  have hpart : ∀ xs : List α,
      xs.length = (xs.filter fun u ↦ u ∉ bad).length + (xs.filter fun u ↦ u ∈ bad).length := by
    intro xs; induction xs with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a ∈ bad
      · rw [List.length_cons, List.filter_cons_of_neg (by simp [ha]),
          List.filter_cons_of_pos (by simp [ha]), List.length_cons, ih]; omega
      · rw [List.length_cons, List.filter_cons_of_pos (by simp [ha]),
          List.filter_cons_of_neg (by simp [ha]), List.length_cons, ih]; omega
  have h1 := hpart L
  have h2 : (L.filter fun u ↦ u ∈ bad).length ≤ (bad.filter fun u ↦ u ∈ L).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    refine Finset.card_le_card fun u hu ↦ ?_
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
    exact Finset.mem_filter.mpr ⟨hu.2, hu.1⟩
  omega

/-- Filtering out `L[p + 1]` and setting `g L[p] = c` yields `(L.map f).take p ++ [c] ++ drop`. -/
theorem map_filter_eq_merge_pair {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {p : ℕ} (hp : p + 1 < L.length) (f g : α → Letter H) (c : Letter H) {u : α}
    (hu : L[p + 1] = u) (hg_p : g L[p] = c)
    (hg_ne : ∀ x ∈ L, x ≠ L[p] → x ≠ L[p + 1] → g x = f x) :
    (L.filter (fun x ↦ x ≠ u)).map g =
      (L.map f).take p ++ [c] ++ (L.map f).drop (p + 2) := by
  subst hu
  have hsplit : L = L.take p ++ [L[p], L[p + 1]] ++ L.drop (p + 2) := by
    have h1 := List.take_append_drop p L
    have h2 : L.drop p = L[p] :: L[p + 1] :: L.drop (p + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hp]
    rw [h2] at h1; exact h1.symm.trans (by simp [List.append_assoc])
  rw [filter_ne_of_nodup_getElem hnd hp]
  have htake1 : L.take (p + 1) = L.take p ++ [L[p]] := List.take_succ_eq_append_getElem (by omega)
  rw [htake1, List.map_append, List.map_append, List.map_singleton, hg_p]
  have hnd' : (L.take p ++ [L[p], L[p + 1]] ++ L.drop (p + 2)).Nodup := hsplit ▸ hnd
  rw [List.nodup_append, List.nodup_append] at hnd'
  have hmap_take : (L.take p).map g = (L.map f).take p := by
    rw [← List.map_take]
    exact List.map_congr_left fun x hx ↦ hg_ne x (List.mem_of_mem_take hx)
      (fun h ↦ hnd'.1.2.2 x hx L[p] (by simp) h)
      (fun h ↦ hnd'.1.2.2 x hx L[p + 1] (by simp) h)
  have hmap_drop : (L.drop (p + 2)).map g = (L.map f).drop (p + 2) := by
    rw [← List.map_drop]
    exact List.map_congr_left fun x hx ↦ hg_ne x (List.mem_of_mem_drop hx)
      (fun h ↦ hnd'.2.2 L[p] (by simp) x hx h.symm)
      (fun h ↦ hnd'.2.2 L[p + 1] (by simp) x hx h.symm)
  rw [hmap_take, hmap_drop]

/-- Symmetric version: filtering out `L[p]` and setting `g L[p + 1] = c` yields
`(L.map f).take p ++ [c] ++ (L.map f).drop (p + 2)`. -/
theorem map_filter_eq_merge_second {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {p : ℕ} (hp : p + 1 < L.length) (f g : α → Letter H) (c : Letter H) {u : α}
    (hu : L[p] = u) (hg_p1 : g L[p + 1] = c)
    (hg_ne : ∀ x ∈ L, x ≠ L[p] → x ≠ L[p + 1] → g x = f x) :
    (L.filter (fun x ↦ x ≠ u)).map g =
      (L.map f).take p ++ [c] ++ (L.map f).drop (p + 2) := by
  subst hu
  have hsplit : L = L.take p ++ [L[p], L[p + 1]] ++ L.drop (p + 2) := by
    have h1 := List.take_append_drop p L
    have h2 : L.drop p = L[p] :: L[p + 1] :: L.drop (p + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hp]
    rw [h2] at h1; exact h1.symm.trans (by simp [List.append_assoc])
  rw [filter_ne_of_nodup_getElem hnd (by omega : p < L.length),
    List.drop_eq_getElem_cons hp, List.map_append, List.map_cons, hg_p1]
  have hnd' : (L.take p ++ [L[p], L[p + 1]] ++ L.drop (p + 2)).Nodup := hsplit ▸ hnd
  rw [List.nodup_append, List.nodup_append] at hnd'
  have hmap_take : (L.take p).map g = (L.map f).take p := by
    rw [← List.map_take]
    exact List.map_congr_left fun x hx ↦ hg_ne x (List.mem_of_mem_take hx)
      (fun h ↦ hnd'.1.2.2 x hx L[p] (by simp) h)
      (fun h ↦ hnd'.1.2.2 x hx L[p + 1] (by simp) h)
  have hmap_drop : (L.drop (p + 2)).map g = (L.map f).drop (p + 2) := by
    rw [← List.map_drop]
    exact List.map_congr_left fun x hx ↦ hg_ne x (List.mem_of_mem_drop hx)
      (fun h ↦ hnd'.2.2 L[p] (by simp) x hx h.symm)
      (fun h ↦ hnd'.2.2 L[p + 1] (by simp) x hx h.symm)
  rw [hmap_take, hmap_drop]; simp [List.append_assoc]

end OrbitAndListFilter

section DualMapContract

/-- The combinatorial dual map obtained by setting `σ_dual := M.φ` and keeping `α_dual := M.α`,
so that `φ_dual = M.φ * M.α = M.σ`. -/
def dualMap (M : CombMap) : CombMap where
  Dart := M.Dart
  fintypeDart := M.fintypeDart
  decEqDart := M.decEqDart
  Iso := M.Iso
  fintypeIso := M.fintypeIso
  decEqIso := M.decEqIso
  α := M.α
  α_involution := M.α_involution
  α_no_fix := M.α_no_fix
  σ := M.φ

/-- Face permutation of `dualMap M` equals `M.σ`. -/
theorem dualMap_φ (M : CombMap) : (dualMap M).φ = M.σ := by
  ext x
  let y : M.Dart := x
  change M.φ (M.α y) = M.σ y
  rw [CombMap.φ_apply, M.α_involution]

/-- Connected-component equivalence relation of `dualMap M` coincides with `M.compSetoid`. -/
theorem dualMap_compSetoid (M : CombMap) : (dualMap M).compSetoid = M.compSetoid := by
  ext x y; constructor <;> intro h
  · induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel a (M.α a) (Or.inl rfl)
      · exact Relation.EqvGen.trans _ (M.α a) _
          (Relation.EqvGen.rel a (M.α a) (Or.inl rfl))
          (Relation.EqvGen.rel (M.α a) (M.σ (M.α a)) (Or.inr rfl))
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel a (M.α a) (Or.inl rfl)
      · have hstep : (dualMap M).σ (M.α a) = M.σ a := by
          let y : M.Dart := a
          change M.φ (M.α y) = M.σ y
          rw [CombMap.φ_apply, M.α_involution]
        exact Relation.EqvGen.trans _ (M.α a) _
          (Relation.EqvGen.rel a (M.α a) (Or.inl rfl))
          (Relation.EqvGen.rel (M.α a) (M.σ a) (Or.inr hstep))
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Dualizing swaps `numVerts` and `numFaces` while preserving `numEdges`, `numComps`, and
`eulerChar`. -/
theorem dualMap_invariants (M : CombMap) :
    (dualMap M).numVerts = M.numFaces ∧
    (dualMap M).numEdges = M.numEdges ∧
    (dualMap M).numFaces = M.numVerts ∧
    (dualMap M).numComps = M.numComps ∧
    (dualMap M).eulerChar = M.eulerChar := by
  have hV : (dualMap M).numVerts = M.numFaces := rfl
  have hE : (dualMap M).numEdges = M.numEdges := rfl
  have hF : (dualMap M).numFaces = M.numVerts := by
    change numCycles (dualMap M).φ + Fintype.card M.Iso = numCycles M.σ + Fintype.card M.Iso
    rw [dualMap_φ]; congr 1
  have hC : (dualMap M).numComps = M.numComps := by
    change Nat.card (Quotient (dualMap M).compSetoid) + Fintype.card M.Iso =
      Nat.card (Quotient M.compSetoid) + Fintype.card M.Iso
    rw [dualMap_compSetoid]; congr 1
  have hχ : (dualMap M).eulerChar = M.eulerChar := by
    change ((dualMap M).numVerts : ℤ) - (dualMap M).numEdges + (dualMap M).numFaces =
      (M.numVerts : ℤ) - M.numEdges + M.numFaces
    rw [hV, hE, hF]; ring
  exact ⟨hV, hE, hF, hC, hχ⟩

/-- Dual edge contraction on `(M.deleteEdge d).Dart`: deleting edge `d` in `dualMap M` and
dualizing back contracts edge `d` in `M`, puncturing `d` and `M.α d` from `M.φ`. -/
def contractEdge (M : CombMap) (d : M.Dart) : CombMap :=
  let Md := (dualMap M).deleteEdge d
  { Dart := (M.deleteEdge d).Dart
    fintypeDart := (M.deleteEdge d).fintypeDart
    decEqDart := (M.deleteEdge d).decEqDart
    Iso := Md.Iso
    fintypeIso := Md.fintypeIso
    decEqIso := Md.decEqIso
    α := (M.deleteEdge d).α
    α_involution := (M.deleteEdge d).α_involution
    α_no_fix := (M.deleteEdge d).α_no_fix
    σ := Md.φ }

/-- Explicit formula for the face permutation of `contractEdge M d` on underlying darts. -/
theorem contractEdge_φ_val (M : CombMap) (d : M.Dart) (x : (contractEdge M d).Dart) :
    ((contractEdge M d).φ x).1.1 =
      if M.φ x.1.1 = d then
        if M.φ d = M.α d then M.φ (M.α d) else M.φ d
      else if M.φ x.1.1 = M.α d then
        if M.φ (M.α d) = d then M.φ d else M.φ (M.α d)
      else M.φ x.1.1 := by
  let Md := dualMap M
  let d' : Md.Dart := d
  let x' : (Md.deleteEdge d').Dart := x
  have hφ : ((contractEdge M d).φ x).1.1 = ((Md.deleteEdge d').σ x').1.1 := by
    have h := dualMap_φ (Md.deleteEdge d')
    exact congrArg (fun p : Equiv.Perm (Md.deleteEdge d').Dart ↦ (p x').1.1) h
  have h := deleteEdge_σ_val Md d' x'
  rw [hφ, h]
  change (let s₁ := if M.φ x.1.1 = d then M.φ d else M.φ x.1.1
    if s₁ = M.α d then if M.φ (M.α d) = d then M.φ d else M.φ (M.α d) else s₁) = _
  by_cases h1 : M.φ x.1.1 = d
  · simp only [h1, ↓reduceIte]
    by_cases h2 : M.φ d = M.α d <;> simp only [h2, ↓reduceIte]
    by_cases h3 : M.φ (M.α d) = d
    · exfalso
      have hx_eq : x.1.1 = M.α d := M.φ.injective (h1.trans h3.symm)
      exact x.2 hx_eq
    · simp only [h3, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-- Surviving darts lie in the same face of `contractEdge M d` iff they lie in the same face
of `M`. -/
theorem contractEdge_φ_sameCycle_iff (M : CombMap) (d : M.Dart)
    (x y : (contractEdge M d).Dart) :
    (contractEdge M d).φ.SameCycle x y ↔ M.φ.SameCycle x.1.1 y.1.1 := by
  have hφ : (contractEdge M d).φ = ((dualMap M).deleteEdge d).σ :=
    dualMap_φ ((dualMap M).deleteEdge d)
  rw [hφ]
  let Md := dualMap M
  let d' : Md.Dart := d
  let x' : (Md.deleteEdge d').Dart := x
  let y' : (Md.deleteEdge d').Dart := y
  change (Md.deleteEdge d').σ.SameCycle x' y' ↔ Md.σ.SameCycle x'.1.1 y'.1.1
  let ad : {w : Md.Dart // w ≠ d'} := ⟨Md.α d', Md.α_no_fix d'⟩
  let e : (Md.deleteEdge d').Dart ≃ {z : {w : Md.Dart // w ≠ d'} // z ≠ ad} :=
    Equiv.subtypeEquivRight fun _ ↦
      ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
  have hpow : ∀ (a : (Md.deleteEdge d').Dart) (n : ℕ),
      e (((Md.deleteEdge d').σ ^ n) a) =
        ((puncturePerm (puncturePerm Md.σ d') ad) ^ n) (e a) := fun a n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  have hiff : (Md.deleteEdge d').σ.SameCycle x' y' ↔
      (puncturePerm (puncturePerm Md.σ d') ad).SameCycle (e x') (e y') := by
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (hpow x' k).symm.trans (congrArg e hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, e.injective ((hpow x' k).trans hk)⟩⟩
  rw [hiff, sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]
  rfl

/-- Contraction of an edge `d` with `M.φ d ≠ d`, `M.φ (M.α d) ≠ M.α d`, and
`¬ (M.φ (M.α d) = d ∧ M.φ d = M.α d)` yields a connected planar map with strictly fewer darts upon
restricting to the component of any surviving dart `x₀`. -/
theorem contractEdge_restrictComp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2) (d : M.Dart)
    (hφd : M.φ d ≠ d) (hφad : M.φ (M.α d) ≠ M.α d)
    (hnot_2 : ¬ (M.φ (M.α d) = d ∧ M.φ d = M.α d))
    (x₀ : (contractEdge M d).Dart) :
    IsEmpty ((contractEdge M d).restrictComp x₀).Iso ∧
    ((contractEdge M d).restrictComp x₀).numComps = 1 ∧
    ((contractEdge M d).restrictComp x₀).eulerChar = 2 ∧
    Fintype.card ((contractEdge M d).restrictComp x₀).Dart < Fintype.card M.Dart := by
  set C := (contractEdge M d).restrictComp x₀
  set M_d := dualMap M
  have hinv := dualMap_invariants M
  have hiso_d : IsEmpty M_d.Iso := hiso
  have hconn_d : M_d.numComps = 1 := hinv.2.2.2.1.trans hconn
  have hpl_d : M_d.eulerChar = 2 := hinv.2.2.2.2.trans hpl
  set M₁_d := M_d.deleteEdge d
  have hiso₁_d : IsEmpty M₁_d.Iso := deleteEdge_isEmpty_iso M_d d hiso_d hφd hφad hnot_2
  have hinv₁ := dualMap_invariants M₁_d
  have hiso₁ : IsEmpty (contractEdge M d).Iso := hiso₁_d
  have hcard_lt : Fintype.card C.Dart < Fintype.card M.Dart := by
    have h1 : Fintype.card C.Dart ≤ Fintype.card (contractEdge M d).Dart :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h2 : Fintype.card (contractEdge M d).Dart + 2 = Fintype.card M.Dart :=
      deleteEdge_card_dart M d
    omega
  refine ⟨(contractEdge M d).restrictComp_isEmpty_iso x₀,
    (contractEdge M d).restrictComp_numComps x₀, ?_, hcard_lt⟩
  by_cases hsc : M.σ.SameCycle d (M.α d)
  · have hsc_d : M_d.φ.SameCycle d (M_d.α d) := by rw [dualMap_φ]; exact hsc
    obtain ⟨hφ1, hφ2, _, h2c_d, hχ_d, _, hcover_d, hsep_d⟩ :=
      deleteEdge_sameFace_split_fp M_d hiso_d hconn_d hpl_d d hsc_d hφd hφad
    have h2c : (contractEdge M d).numComps = 2 := hinv₁.2.2.2.1.trans h2c_d
    have hχ : (contractEdge M d).eulerChar = 4 := hinv₁.2.2.2.2.trans hχ_d
    have hcs_iff : ∀ a b : (contractEdge M d).Dart,
        (contractEdge M d).compSetoid.r a b ↔ M₁_d.compSetoid.r a b := fun a b ↦ by
      change (dualMap M₁_d).compSetoid.r a b ↔ M₁_d.compSetoid.r a b
      rw [dualMap_compSetoid]; exact Iff.rfl
    let p₁ : (contractEdge M d).Dart := ⟨⟨M_d.φ d, hφ1.1⟩, hφ1.2⟩
    let p₂ : (contractEdge M d).Dart := ⟨⟨M_d.φ (M_d.α d), hφ2.1⟩, hφ2.2⟩
    have hcov : (contractEdge M d).compSetoid.r x₀ p₁ ∨ (contractEdge M d).compSetoid.r x₀ p₂ :=
      (hcover_d x₀).imp (hcs_iff x₀ p₁).mpr (hcs_iff x₀ p₂).mpr
    have hsep : ¬ (contractEdge M d).compSetoid.r p₁ p₂ := fun h ↦ hsep_d ((hcs_iff p₁ p₂).mp h)
    rcases hcov with h1 | h2
    · have hsep' : ¬ (contractEdge M d).compSetoid.r x₀ p₂ := fun hx ↦
        hsep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) hx)
      exact ((contractEdge M d).restrictComp_eulerChar_of_two_comps hiso₁ h2c hχ hsep').1
    · have hsep' : ¬ (contractEdge M d).compSetoid.r x₀ p₁ := fun hx ↦
        hsep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) h2)
      exact ((contractEdge M d).restrictComp_eulerChar_of_two_comps hiso₁ h2c hχ hsep').1
  · have hsc_d : ¬ M_d.φ.SameCycle d (M_d.α d) := by rw [dualMap_φ]; exact hsc
    have hdel := M_d.planar_deleteEdge_diffFace d (by rw [hpl_d, hconn_d]; norm_num) hsc_d
    have hconn₁ : (contractEdge M d).numComps = 1 := hinv₁.2.2.2.1.trans (hdel.1.trans hconn_d)
    have hpl₁ : (contractEdge M d).eulerChar = 2 := by
      change (dualMap M₁_d).eulerChar = 2
      rw [hinv₁.2.2.2.2, hdel.2, hdel.1, hconn_d]; norm_num
    have hall : ∀ y : (contractEdge M d).Dart, (contractEdge M d).compSetoid.r y x₀ :=
      fun y ↦ compSetoid_all (contractEdge M d) hiso₁ hconn₁ y x₀
    let e : C.Dart ≃ (contractEdge M d).Dart :=
      { toFun := Subtype.val, invFun := fun y ↦ ⟨y, hall y⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hbij_cycles : ∀ (q₁ : Equiv.Perm C.Dart) (q₂ : Equiv.Perm (contractEdge M d).Dart),
        (∀ y, e (q₁ y) = q₂ (e y)) → numCycles q₁ = numCycles q₂ := fun q₁ q₂ hq ↦ by
      have hpow : ∀ (k : ℕ) (a : C.Dart), (q₂ ^ k) (e a) = e ((q₁ ^ k) a) := fun k a ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, ← hq, ← Equiv.Perm.mul_apply, ← pow_succ']
      rw [numCycles_def, numCycles_def]
      exact Nat.card_congr
        { toFun := Quotient.lift (fun x ↦ Quotient.mk _ (e x)) fun a b hab ↦ Quotient.sound (by
            rcases (sameCycle_iff_exists_nat_pow q₁ a b).mp hab with ⟨k, rfl⟩
            exact (sameCycle_iff_exists_nat_pow _ _ _).mpr ⟨k, hpow k a⟩)
          invFun := Quotient.lift (fun x ↦ Quotient.mk _ (e.symm x)) fun a b hab ↦
            Quotient.sound (by
              rcases (sameCycle_iff_exists_nat_pow _ a b).mp hab with ⟨k, rfl⟩
              refine (sameCycle_iff_exists_nat_pow _ _ _).mpr ⟨k, e.injective ?_⟩
              rw [← hpow k (e.symm a), e.apply_symm_apply, e.apply_symm_apply])
          left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp [e]
          right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp [e] }
    have hiC : Fintype.card C.Iso = 0 :=
      @Fintype.card_eq_zero _ _ ((contractEdge M d).restrictComp_isEmpty_iso x₀)
    have hi1 : Fintype.card (contractEdge M d).Iso = 0 := @Fintype.card_eq_zero _ _ hiso₁
    have hV : C.numVerts = (contractEdge M d).numVerts := by
      change numCycles C.σ + Fintype.card C.Iso =
        numCycles (contractEdge M d).σ + Fintype.card (contractEdge M d).Iso
      rw [hiC, hi1, add_zero, add_zero]; exact hbij_cycles C.σ _ fun _ ↦ rfl
    have hF : C.numFaces = (contractEdge M d).numFaces := by
      change numCycles C.φ + Fintype.card C.Iso =
        numCycles (contractEdge M d).φ + Fintype.card (contractEdge M d).Iso
      rw [hiC, hi1, add_zero, add_zero]; exact hbij_cycles C.φ _ fun _ ↦ rfl
    have hE : C.numEdges = (contractEdge M d).numEdges := by
      have h1 := C.two_mul_numEdges; have h2 := (contractEdge M d).two_mul_numEdges
      have h3 : Fintype.card C.Dart = Fintype.card (contractEdge M d).Dart := Fintype.card_congr e
      omega
    change (C.numVerts : ℤ) - C.numEdges + C.numFaces = 2
    rw [hV, hE, hF]; exact hpl₁

/-- Single-step characterization of `((contractEdge M d).restrictComp x₀).φ` for `orbit_filter_eq`:
every `φ`-step jumps over `1` or `2` darts in `{d, M.α d}`. -/
theorem contractEdge_restrictComp_step (M : CombMap) (d : M.Dart)
    (x₀ : (contractEdge M d).Dart) (z : ((contractEdge M d).restrictComp x₀).Dart) :
    ∃ k ≥ 1,
      (∀ t, 1 ≤ t → t < k → (M.φ ^ t) z.1.1.1 ∈ ({d, M.α d} : Finset M.Dart)) ∧
      (M.φ ^ k) z.1.1.1 = (((contractEdge M d).restrictComp x₀).φ z).1.1.1 := by
  have hval := contractEdge_φ_val M d z.1
  change (((contractEdge M d).restrictComp x₀).φ z).1.1.1 = _ at hval
  by_cases h1 : M.φ z.1.1.1 = d
  · by_cases h2 : M.φ d = M.α d
    · refine ⟨3, by omega, fun t ht1 ht3 ↦ ?_, ?_⟩
      · have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl
        · rw [pow_one, h1]; simp
        · rw [pow_two, Equiv.Perm.mul_apply, h1, h2]; simp
      · rw [hval, ite_eq_left h1, ite_eq_left h2, show (3 : ℕ) = 2 + 1 by rfl, pow_succ',
          Equiv.Perm.mul_apply, pow_two, Equiv.Perm.mul_apply, h1, h2]
    · refine ⟨2, by omega, fun t ht1 ht2 ↦ ?_, ?_⟩
      · have ht : t = 1 := by omega
        rw [ht, pow_one, h1]; simp
      · rw [hval, ite_eq_left h1, ite_eq_right h2, pow_two, Equiv.Perm.mul_apply, h1]
  · by_cases h2 : M.φ z.1.1.1 = M.α d
    · by_cases h3 : M.φ (M.α d) = d
      · refine ⟨3, by omega, fun t ht1 ht3 ↦ ?_, ?_⟩
        · have : t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl
          · rw [pow_one, h2]; simp
          · rw [pow_two, Equiv.Perm.mul_apply, h2, h3]; simp
        · rw [hval, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, show (3 : ℕ) = 2 + 1 by rfl,
            pow_succ', Equiv.Perm.mul_apply, pow_two, Equiv.Perm.mul_apply, h2, h3]
      · refine ⟨2, by omega, fun t ht1 ht2 ↦ ?_, ?_⟩
        · have ht : t = 1 := by omega
          rw [ht, pow_one, h2]; simp
        · rw [hval, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, pow_two,
            Equiv.Perm.mul_apply, h2]
    · refine ⟨1, le_rfl, fun _ ht1 ht2 ↦ by omega, ?_⟩
      rw [hval, ite_eq_right h1, ite_eq_right h2, pow_one]

/-- Composing two successive edge contractions `e` and `dC` yields a jump step in `M.φ` over
`{d, e, M.α d, M.α e}` for `orbit_filter_eq`. -/
theorem double_contract_step {M : CombMap} {d e : M.Dart}
    {dStart₁ : (contractEdge M e).Dart}
    (dC : ((contractEdge M e).restrictComp dStart₁).Dart) (hdC : dC.1.1.1 = d)
    (dStart2 : (contractEdge ((contractEdge M e).restrictComp dStart₁) dC).Dart)
    (z : ((contractEdge ((contractEdge M e).restrictComp dStart₁) dC).restrictComp dStart2).Dart) :
    ∃ k ≥ 1,
      (∀ t, 1 ≤ t → t < k → (M.φ ^ t) z.1.1.1.1.1.1 ∈ ({d, e, M.α d, M.α e} : Finset M.Dart)) ∧
      (M.φ ^ k) z.1.1.1.1.1.1 =
        (((contractEdge ((contractEdge M e).restrictComp dStart₁) dC).restrictComp dStart2).φ
          z).1.1.1.1.1.1 := by
  let C := (contractEdge M e).restrictComp dStart₁
  let val1 : C.Dart → M.Dart := fun x ↦ x.1.1.1
  let bad4 : Finset M.Dart := {d, e, M.α d, M.α e}
  have hC_step := contractEdge_restrictComp_step M e dStart₁
  obtain ⟨m, hm1, hm_bad, hm_eq⟩ := contractEdge_restrictComp_step C dC dStart2 z
  have hmem_e : ∀ u, u ∈ ({e, M.α e} : Finset M.Dart) → u ∈ bad4 := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [bad4, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmem_d : ∀ x : C.Dart, x ∈ ({dC, C.α dC} : Finset C.Dart) → val1 x ∈ bad4 := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; change dC.1.1.1 ∈ bad4; rw [hdC]; simp [bad4]
    · rw [hx]; change M.α dC.1.1.1 ∈ bad4; rw [hdC]; simp [bad4]
  have hcomp : ∀ r : ℕ, 1 ≤ r →
      (∀ t, 1 ≤ t → t < r → (C.φ ^ t) z.1.1.1 ∈ ({dC, C.α dC} : Finset C.Dart)) →
      ∃ k ≥ 1, (∀ t, 1 ≤ t → t < k → (M.φ ^ t) (val1 z.1.1.1) ∈ bad4) ∧
        (M.φ ^ k) (val1 z.1.1.1) = val1 ((C.φ ^ r) z.1.1.1) := by
    intro r; induction r with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ hr_bad
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · obtain ⟨k, hk1, hk_bad, hk_eq⟩ := hC_step z.1.1.1
        exact ⟨k, hk1, fun t ht1 htk ↦ hmem_e _ (hk_bad t ht1 htk),
          hk_eq.trans (congrArg val1 (pow_one C.φ ▸ rfl))⟩
      · obtain ⟨k₁, hk₁, hk₁_bad, hk₁_eq⟩ :=
          ih hr_pos (fun t ht1 htr ↦ hr_bad t ht1 (by omega))
        obtain ⟨k₂, hk₂, hk₂_bad, hk₂_eq⟩ := hC_step ((C.φ ^ r) z.1.1.1)
        refine ⟨k₁ + k₂, by omega, fun t ht1 htk ↦ ?_, ?_⟩
        · by_cases ht_lt : t < k₁
          · exact hk₁_bad t ht1 ht_lt
          · by_cases ht_eq : t = k₁
            · subst ht_eq; rw [hk₁_eq]; exact hmem_d _ (hr_bad r hr_pos (by omega))
            · have hshift : (M.φ ^ t) (val1 z.1.1.1) =
                  (M.φ ^ (t - k₁)) (val1 ((C.φ ^ r) z.1.1.1)) := by
                rw [← hk₁_eq, ← Equiv.Perm.mul_apply, ← pow_add, show t - k₁ + k₁ = t by omega]
              rw [hshift]; exact hmem_e _ (hk₂_bad (t - k₁) (by omega) (by omega))
        · rw [add_comm, pow_add, Equiv.Perm.mul_apply, hk₁_eq, hk₂_eq]
          exact congrArg val1 (by rw [pow_succ', Equiv.Perm.mul_apply])
  obtain ⟨k, hk1, hk_bad, hk_eq⟩ := hcomp m hm1 hm_bad
  exact ⟨k, hk1, hk_bad, hk_eq.trans (congrArg val1 hm_eq)⟩

end DualMapContract

end Monoid.CoprodI
