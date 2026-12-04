module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Greedy Parking Outcomes, Parking Tables, and Outcome-Fiber Enumeration

This module formalizes the greedy sequential parking process on `Fin n → Fin n`, the induced
parking outcome permutation `parkPerm?` / `parkingPerm`, the parking run-length
`parkingRunLength` and parking table `parkingTable` of Colmenarejo et al., and the product
formula for the number of parking functions producing a given outcome permutation.

## Main declarations

* **Greedy sequential parking process**: `Combinatorics.parkFind?`, `Combinatorics.parkFind?_def`,
  `Combinatorics.parkFind?_eq_some_iff`, `Combinatorics.parkFind?_isSome_iff`,
  `Combinatorics.parkCars?`, `Combinatorics.parkCars?_zero`, `Combinatorics.parkCars?_succ_of_lt`,
  `Combinatorics.parkCarPos?`, `Combinatorics.parkCarPos?_def`,
  `Combinatorics.parkCarPos?_isSome_of_parkCars?_isSome`, `Combinatorics.parkCarPos?_inj`,
  `Combinatorics.parkCars?_isSome_iff_isParkingFunction`,
  `Combinatorics.parkCarPos?_isSome_iff_isParkingFunction`.
* **Parking outcome permutations**: `Combinatorics.parkPerm?`,
  `Combinatorics.parkPerm?_isSome_iff`,
  `Combinatorics.parkCarPos?_eq_some_of_parkPerm?_eq_some`,
  `Combinatorics.parkPerm?_eq_some_iff`, `Combinatorics.parkingPerm`,
  `Combinatorics.parkingPerm_def`, `Combinatorics.parkPerm?_eq_some_parkingPerm`,
  `Combinatorics.parkingPerm_eq_iff`, `Combinatorics.parkingPerm_spec`,
  `Combinatorics.parkPerm?_eq_some_iff_parkingPerm`.
* **Parking run-length and parking table**: `Combinatorics.parkingRunLength`,
  `Combinatorics.parkingRunLength_def`, `Combinatorics.one_le_parkingRunLength`,
  `Combinatorics.parkingRunLength_le`, `Combinatorics.le_of_le_parkingRunLength`,
  `Combinatorics.parkingRunLength_eq_iff`,
  `Combinatorics.parkingRunLength_eq_succ_of_forall_le`,
  `Combinatorics.parkingRunLength_eq_one_of_lt`,
  `Combinatorics.parkingRunLength_eq_one_of_val_eq_zero`,
  `Combinatorics.parkingRunLength_of_isOrderIsomorphic`, `Combinatorics.parkingTable`,
  `Combinatorics.parkingTable_def`, `Combinatorics.one_le_parkingTable`,
  `Combinatorics.parkingTable_le`, `Combinatorics.parkingTable_eq_iff`,
  `Combinatorics.apply_lt_of_le_parkingTable`,
  `Combinatorics.parkingTable_eq_of_isOrderIsomorphic`.
* **Outcome-fiber bijection and enumeration**:
  `Combinatorics.parkPerm?_eq_some_iff_le_parkingTable`,
  `Combinatorics.parkingPermFiberEquiv`, `Combinatorics.parkingPermFiberEquiv_apply`,
  `Combinatorics.parkingPermFiberEquiv_symm_apply`,
  `Combinatorics.card_filter_parkPerm?_eq_some`, `Combinatorics.card_filter_parkingPerm_eq`,
  `Combinatorics.sum_prod_parkingTable`.
* **Nontrivial witnesses**: `Combinatorics.parkCars?_witness_fin2`,
  `Combinatorics.parkCars?_none_witness_fin2`, `Combinatorics.parkPerm?_witness_fin2`,
  `Combinatorics.parkPerm?_swap_witness_fin2`,
  `Combinatorics.parkPerm?_none_witness_fin2`, `Combinatorics.perm23154`,
  `Combinatorics.perm23154_def`, `Combinatorics.parkingTable_perm23154`,
  `Combinatorics.prod_parkingTable_perm23154`,
  `Combinatorics.card_filter_parkPerm?_perm23154`,
  `Combinatorics.parkPerm?_fiber_witness_fin5`.
-/

@[expose] public section

namespace Combinatorics

/-! ### Greedy sequential parking process and outcome permutations -/

section GreedyParking

/-- Finds the smallest unoccupied slot `s ≥ p` not in `S`, or `none` if every slot `s ≥ p`
already belongs to `S`. Computable for evaluation via `decide`. -/
def parkFind? {n : ℕ} (S : Finset (Fin n)) (p : Fin n) : Option (Fin n) :=
  ((List.finRange n).filter fun s ↦ decide (p ≤ s ∧ s ∉ S)).head?

/-- Definitional unfolding of `Combinatorics.parkFind?`. -/
theorem parkFind?_def {n : ℕ} (S : Finset (Fin n)) (p : Fin n) :
    parkFind? S p = ((List.finRange n).filter fun s ↦ decide (p ≤ s ∧ s ∉ S)).head? := rfl

/-- Characterization of `Combinatorics.parkFind? S p = some s`. -/
theorem parkFind?_eq_some_iff {n : ℕ} {S : Finset (Fin n)} {p s : Fin n} :
    parkFind? S p = some s ↔ p ≤ s ∧ s ∉ S ∧ ∀ t : Fin n, p ≤ t → t < s → t ∈ S := by
  let L := (List.finRange n).filter fun u ↦ decide (p ≤ u ∧ u ∉ S)
  have hpw : L.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h).filter _
  have hmem : ∀ u : Fin n, u ∈ L ↔ p ≤ u ∧ u ∉ S := fun u ↦ by simp [L]
  change L.head? = some s ↔ _
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := List.head?_eq_some_iff.mp h
    obtain ⟨hps, hsS⟩ := (hmem s).mp (hl' ▸ List.mem_cons_self)
    refine ⟨hps, hsS, fun t hpt hts ↦ ?_⟩
    by_contra htS
    have ht_mem : t ∈ L := (hmem t).mpr ⟨hpt, htS⟩
    rw [hl'] at ht_mem hpw
    rcases List.mem_cons.mp ht_mem with rfl | htl
    · exact lt_irrefl _ hts
    · exact lt_asymm hts ((List.pairwise_cons.mp hpw).1 t htl)
  · rintro ⟨hps, hsS, hlt⟩
    have hs_mem : s ∈ L := (hmem s).mpr ⟨hps, hsS⟩
    cases hL : L with
    | nil => exact absurd (hL ▸ hs_mem) (by simp)
    | cons s' l' =>
      obtain ⟨hps', hs'S⟩ := (hmem s').mp (hL ▸ List.mem_cons_self)
      have hss' : s' ≤ s := by
        rw [hL] at hs_mem hpw
        rcases List.mem_cons.mp hs_mem with rfl | hsl
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 s hsl)
      rcases eq_or_lt_of_le hss' with rfl | hlt'
      · rfl
      · exact absurd (hlt s' hps' hlt') hs'S

/-- `Combinatorics.parkFind? S p` succeeds if and only if some slot `s ≥ p` lies outside `S`. -/
theorem parkFind?_isSome_iff {n : ℕ} {S : Finset (Fin n)} {p : Fin n} :
    (parkFind? S p).isSome ↔ ∃ s : Fin n, p ≤ s ∧ s ∉ S := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s, (parkFind?_eq_some_iff.mp hs).1, (parkFind?_eq_some_iff.mp hs).2.1⟩
  · rintro ⟨s, hps, hsS⟩
    let T := Finset.univ.filter fun u : Fin n ↦ p ≤ u ∧ u ∉ S
    have hT : T.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hps, hsS⟩⟩
    have hs₀ := Finset.mem_filter.mp (Finset.min'_mem T hT)
    have hmin : parkFind? S p = some (T.min' hT) := by
      rw [parkFind?_eq_some_iff]
      refine ⟨hs₀.2.1, hs₀.2.2, fun t hpt hts₀ ↦ ?_⟩
      by_contra htS
      exact not_le_of_gt hts₀
        (Finset.min'_le T t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt, htS⟩))
    simp [hmin]

/-- The finset of occupied slots after the first `k` cars park greedily under preference vector
`x`, returning `none` if `k > n` or any of the first `k` cars fails to find a slot. -/
def parkCars? {n : ℕ} (x : Fin n → Fin n) : ℕ → Option (Finset (Fin n))
  | 0 => some ∅
  | k + 1 =>
    if hk : k < n then
      (parkCars? x k).bind fun S ↦ (parkFind? S (x ⟨k, hk⟩)).map fun s ↦ insert s S
    else
      none

/-- `Combinatorics.parkCars? x 0` is `some ∅`. -/
@[simp, grind =]
theorem parkCars?_zero {n : ℕ} (x : Fin n → Fin n) : parkCars? x 0 = some ∅ := rfl

/-- Step equation for `Combinatorics.parkCars?` when `k < n`. -/
theorem parkCars?_succ_of_lt {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k < n) :
    parkCars? x (k + 1) =
      (parkCars? x k).bind fun S ↦ (parkFind? S (x ⟨k, hk⟩)).map fun s ↦ insert s S := by
  simp [parkCars?, hk]

/-- The slot occupied by car `c : Fin n` under greedy sequential parking for `x`, or `none` if
car `c` or an earlier car fails to find a free slot. -/
def parkCarPos? {n : ℕ} (x : Fin n → Fin n) (c : Fin n) : Option (Fin n) :=
  (parkCars? x c.val).bind fun S ↦ parkFind? S (x c)

/-- Definitional unfolding of `Combinatorics.parkCarPos?`. -/
theorem parkCarPos?_def {n : ℕ} (x : Fin n → Fin n) (c : Fin n) :
    parkCarPos? x c = (parkCars? x c.val).bind fun S ↦ parkFind? S (x c) := rfl

private theorem parkCars?_mono_some {n : ℕ} {x : Fin n → Fin n} {m k : ℕ}
    {S : Finset (Fin n)} (hmk : m ≤ k) (hk : parkCars? x k = some S) :
    ∃ Sₘ, parkCars? x m = some Sₘ ∧ Sₘ ⊆ S := by
  induction k generalizing S with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨S, hk, Finset.Subset.rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact ⟨S, hk, Finset.Subset.rfl⟩
    · rw [parkCars?] at hk
      split_ifs at hk with hkn
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
      obtain ⟨S', hS', s, _, rfl⟩ := hk
      obtain ⟨Sₘ, hSₘ, hsub⟩ := ih (Nat.lt_succ_iff.mp hlt) hS'
      exact ⟨Sₘ, hSₘ, hsub.trans (Finset.subset_insert s S')⟩

private theorem parkCarPos?_isSome_iff_parkCars?_succ {n : ℕ} (x : Fin n → Fin n) (c : Fin n) :
    (parkCarPos? x c).isSome ↔ (parkCars? x (c.val + 1)).isSome := by
  rw [parkCarPos?_def, parkCars?_succ_of_lt x c.isLt]
  cases parkCars? x c.val with
  | none => simp
  | some S =>
    simp only [Option.bind_some]
    cases parkFind? S (x c) <;> simp

/-- If `Combinatorics.parkCars? x n` succeeds, then every car `c : Fin n` obtains a parking slot
under `Combinatorics.parkCarPos? x c`. -/
theorem parkCarPos?_isSome_of_parkCars?_isSome {n : ℕ} {x : Fin n → Fin n}
    (h : (parkCars? x n).isSome) (c : Fin n) : (parkCarPos? x c).isSome := by
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨S', hS', _⟩ := parkCars?_mono_some c.isLt hS
  exact (parkCarPos?_isSome_iff_parkCars?_succ x c).mpr (by simp [hS'])

private theorem parkCars?_invariant {n : ℕ} {x : Fin n → Fin n} {k : ℕ}
    {S : Finset (Fin n)} (hk : parkCars? x k = some S) :
    k ≤ n ∧ S.card = k ∧
      (∀ s ∈ S, ∃ c : Fin n, c.val < k ∧ parkCarPos? x c = some s) ∧
      (∀ c : Fin n, c.val < k → ∃ s ∈ S, parkCarPos? x c = some s) := by
  induction k generalizing S with
  | zero =>
    simp only [parkCars?_zero, Option.some.injEq] at hk
    subst hk
    exact ⟨Nat.zero_le n, Finset.card_empty, by simp, fun c hc ↦ by omega⟩
  | succ k ih =>
    rw [parkCars?] at hk
    split_ifs at hk with hkn
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨S', hS', s, hs, rfl⟩ := hk
    obtain ⟨_, hcard, hmemS', hcarS'⟩ := ih hS'
    have hs_not : s ∉ S' := (parkFind?_eq_some_iff.mp hs).2.1
    have hpos_k : parkCarPos? x ⟨k, hkn⟩ = some s := by
      rw [parkCarPos?_def, hS', Option.bind_some, hs]
    refine ⟨hkn, by rw [Finset.card_insert_of_notMem hs_not, hcard], ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS'
      · exact ⟨⟨k, hkn⟩, Nat.lt_succ_self k, hpos_k⟩
      · obtain ⟨c, hc, hpos_c⟩ := hmemS' u huS'
        exact ⟨c, hc.trans (Nat.lt_succ_self k), hpos_c⟩
    · intro c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
      · obtain ⟨u, hu, hpos_u⟩ := hcarS' c hlt
        exact ⟨u, Finset.mem_insert_of_mem hu, hpos_u⟩
      · have hc_eq : c = ⟨k, hkn⟩ := Fin.ext heq
        subst hc_eq
        exact ⟨s, Finset.mem_insert_self s S', hpos_k⟩

/-- Distinct cars cannot park in the same slot under `Combinatorics.parkCarPos?`. -/
theorem parkCarPos?_inj {n : ℕ} {x : Fin n → Fin n} {c₁ c₂ : Fin n} {s : Fin n}
    (h₁ : parkCarPos? x c₁ = some s) (h₂ : parkCarPos? x c₂ = some s) : c₁ = c₂ := by
  suffices h : ∀ a b : Fin n, a < b → parkCarPos? x a = some s → parkCarPos? x b = some s → False by
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · exact False.elim (h c₁ c₂ hlt h₁ h₂)
    · rfl
    · exact False.elim (h c₂ c₁ hgt h₂ h₁)
  intro a b hab ha hb
  rw [parkCarPos?_def, Option.bind_eq_some_iff] at ha hb
  obtain ⟨S₁, hS₁, hfa⟩ := ha
  obtain ⟨S₂, hS₂, hfb⟩ := hb
  have ha1 : parkCars? x (a.val + 1) = some (insert s S₁) := by
    rw [parkCars?_succ_of_lt x a.isLt, hS₁, Option.bind_some, hfa]; rfl
  obtain ⟨S', hS', hsub⟩ := parkCars?_mono_some (Nat.succ_le_of_lt hab) hS₂
  rw [ha1, Option.some.injEq] at hS'
  exact (parkFind?_eq_some_iff.mp hfb).2.1 (hsub (hS' ▸ Finset.mem_insert_self s S₁))

private theorem card_filter_lt_fin_outcome {n : ℕ} (q : Fin n) :
    (Finset.univ.filter fun s : Fin n ↦ q < s).card = n - (q.val + 1) := by
  have hle_card : (Finset.univ.filter fun s : Fin n ↦ s ≤ q).card = q.val + 1 := by
    rw [← Finset.card_range (q.val + 1)]
    refine Finset.card_bij (fun s _ ↦ s.val)
      (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) q.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩,
        rfl⟩)
  have hcompl : (Finset.univ.filter fun s : Fin n ↦ q < s) =
      (Finset.univ.filter fun s : Fin n ↦ s ≤ q)ᶜ := by
    ext s; simp [not_le]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, hle_card]

/-- The greedy sequential parking process completes for all `n` cars if and only if the preference
vector `x` is a parking function. -/
theorem parkCars?_isSome_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    (parkCars? x n).isSome ↔ IsParkingFunction x := by
  classical
  constructor
  · intro h
    let pos : Fin n → Fin n := fun c ↦
      (parkCarPos? x c).get (parkCarPos?_isSome_of_parkCars?_isSome h c)
    have hpos_inj : Function.Injective pos := fun c₁ c₂ heq ↦ by
      have h1 : parkCarPos? x c₁ = some (pos c₁) := (Option.some_get _).symm
      have h2 : parkCarPos? x c₂ = some (pos c₂) := (Option.some_get _).symm
      exact parkCarPos?_inj h1 (heq ▸ h2)
    have hbij : Function.Bijective pos := Finite.injective_iff_bijective.mp hpos_inj
    let σ := (Equiv.ofBijective pos hbij).symm
    refine (isParkingFunction_iff_exists_perm_le x).mpr ⟨σ, fun i ↦ ?_⟩
    have hpos_eq : parkCarPos? x (σ i) = some i := by
      have hget : parkCarPos? x (σ i) = some (pos (σ i)) := (Option.some_get _).symm
      have hid : pos (σ i) = i := (Equiv.ofBijective pos hbij).apply_symm_apply i
      rwa [hid] at hget
    rw [parkCarPos?_def, Option.bind_eq_some_iff] at hpos_eq
    obtain ⟨_, _, hfind⟩ := hpos_eq
    exact (parkFind?_eq_some_iff.mp hfind).1
  · intro hx
    suffices hle : ∀ k : ℕ, k ≤ n → (parkCars? x k).isSome from hle n le_rfl
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (ih (Nat.le_of_succ_le hk))
      rw [parkCars?_succ_of_lt x hk, hS, Option.bind_some]
      by_contra hnone
      have hnot_some : ¬ (parkFind? S (x ⟨k, hk⟩)).isSome := by simpa using hnone
      rw [parkFind?_isSome_iff] at hnot_some
      push Not at hnot_some
      obtain ⟨_, hcard, hmemS, _⟩ := parkCars?_invariant hS
      let T : Finset (Fin n) := Finset.univ \ S
      have hT : T.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hcard]
        omega
      let q := T.max' hT
      have hq_notS : q ∉ S := (Finset.mem_sdiff.mp (Finset.max'_mem T hT)).2
      have hqp : q < x ⟨k, hk⟩ := lt_of_not_ge fun hpq ↦ hq_notS (hnot_some q hpq)
      have hgt_inS : ∀ s : Fin n, q < s → s ∈ S := fun s hqs ↦ by
        by_contra hsS
        exact not_le_of_gt hqs (Finset.le_max' T s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsS⟩))
      have hgt_pref : ∀ s : Fin n, q < s →
          ∃ c : Fin n, c.val < k ∧ parkCarPos? x c = some s ∧ q < x c := by
        intro s hqs
        obtain ⟨c, hck, hpos_c⟩ := hmemS s (hgt_inS s hqs)
        refine ⟨c, hck, hpos_c, ?_⟩
        rw [parkCarPos?_def, Option.bind_eq_some_iff] at hpos_c
        obtain ⟨S_c, hS_c, hfind_c⟩ := hpos_c
        obtain ⟨S_c', hS_c', hsub⟩ := parkCars?_mono_some (Nat.le_of_lt hck) hS
        rw [hS_c] at hS_c'
        cases hS_c'
        by_contra hxc
        push Not at hxc
        exact hq_notS (hsub ((parkFind?_eq_some_iff.mp hfind_c).2.2 q hxc hqs))
      let gtSlots := Finset.univ.filter fun s : Fin n ↦ q < s
      let gtCars := Finset.univ.filter fun c : Fin n ↦ q < x c
      let pick : Fin n → Fin n := fun s ↦
        if hs : q < s then Classical.choose (hgt_pref s hs) else ⟨k, hk⟩
      have hpick_mem : ∀ s ∈ gtSlots, pick s ∈ gtCars.erase ⟨k, hk⟩ := fun s hs ↦ by
        have hqs : q < s := (Finset.mem_filter.mp hs).2
        have hspec := Classical.choose_spec (hgt_pref s hqs)
        simp only [pick, hqs, ↓reduceDIte, Finset.mem_erase]
        exact ⟨fun heq ↦ by rw [heq] at hspec; exact Nat.lt_irrefl k hspec.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.2⟩⟩
      have hpick_inj : Set.InjOn pick gtSlots := fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hq₁ : q < s₁ := (Finset.mem_filter.mp hs₁).2
        have hq₂ : q < s₂ := (Finset.mem_filter.mp hs₂).2
        have hp₁ := (Classical.choose_spec (hgt_pref s₁ hq₁)).2.1
        have hp₂ := (Classical.choose_spec (hgt_pref s₂ hq₂)).2.1
        simp only [pick, hq₁, hq₂, ↓reduceDIte] at heq
        rw [heq] at hp₁
        exact Option.some.inj (hp₁.symm.trans hp₂)
      have hle_erase := Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
      have hk_gt : ⟨k, hk⟩ ∈ gtCars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩
      have hcard_gt : gtSlots.card + 1 ≤ gtCars.card := by
        rw [← Finset.card_erase_add_one hk_gt]
        exact Nat.add_le_add_right hle_erase 1
      have hcompl_c : (Finset.univ.filter fun c : Fin n ↦ x c ≤ q) = gtCarsᶜ := by
        ext c; simp [gtCars, not_lt]
      have hgt_c_eq : gtCars.card = n - (Finset.univ.filter fun c : Fin n ↦ x c ≤ q).card := by
        have hc' : (Finset.univ.filter fun c : Fin n ↦ x c ≤ q).card = n - gtCars.card := by
          rw [hcompl_c, Finset.card_compl, Fintype.card_fin]
        have hle_gt : gtCars.card ≤ n := (Finset.card_le_univ gtCars).trans_eq (Fintype.card_fin n)
        omega
      have hslots_card : gtSlots.card = n - (q.val + 1) := card_filter_lt_fin_outcome q
      have hpf_q := isParkingFunction_iff.mp hx q
      omega

/-- Every car `c : Fin n` succeeds in finding a parking slot if and only if `x` is a parking
function. -/
theorem parkCarPos?_isSome_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    (∀ c : Fin n, (parkCarPos? x c).isSome) ↔ IsParkingFunction x := by
  rw [← parkCars?_isSome_iff_isParkingFunction]
  constructor
  · intro h
    cases n with
    | zero => simp
    | succ m =>
      exact (parkCarPos?_isSome_iff_parkCars?_succ x ⟨m, Nat.lt_succ_self m⟩).mp
        (h ⟨m, Nat.lt_succ_self m⟩)
  · intro h c
    exact parkCarPos?_isSome_of_parkCars?_isSome h c

/-- Computable parking outcome permutation of a preference vector `x : Fin n → Fin n`:
returns `some π` where `π s` is the car that parked in slot `s` whenever `x` is a parking
function, and `none` otherwise. -/
def parkPerm? {n : ℕ} (x : Fin n → Fin n) : Option (Equiv.Perm (Fin n)) :=
  if h : (parkCars? x n).isSome then
    let pos : Fin n → Fin n := fun c ↦
      (parkCarPos? x c).get (parkCarPos?_isSome_of_parkCars?_isSome h c)
    have hpos_inj : Function.Injective pos := fun c₁ c₂ heq ↦ by
      have h1 : parkCarPos? x c₁ = some (pos c₁) := (Option.some_get _).symm
      have h2 : parkCarPos? x c₂ = some (pos c₂) := (Option.some_get _).symm
      exact parkCarPos?_inj h1 (heq ▸ h2)
    have hfilt : ∀ s : Fin n,
        0 < ((List.finRange n).filter fun c ↦ decide (pos c = s)).length := fun s ↦
      let ⟨c, hc⟩ := Finite.surjective_of_injective hpos_inj s
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hc⟩)
    some
      { toFun := fun s ↦ ((List.finRange n).filter fun c ↦ decide (pos c = s))[0]'(hfilt s)
        invFun := pos
        left_inv := fun s ↦
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt s))).2
        right_inv := fun c ↦ hpos_inj <|
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt (pos c)))).2 }
  else
    none

/-- `Combinatorics.parkPerm? x` succeeds if and only if `x` is a parking function. -/
@[simp, grind =]
theorem parkPerm?_isSome_iff {n : ℕ} (x : Fin n → Fin n) :
    (parkPerm? x).isSome ↔ IsParkingFunction x := by
  rw [← parkCars?_isSome_iff_isParkingFunction, parkPerm?]
  split_ifs with h <;> simp [h]

/-- When `Combinatorics.parkPerm? x = some π`, car `c` parks at slot `π.symm c`. -/
theorem parkCarPos?_eq_some_of_parkPerm?_eq_some {n : ℕ} {x : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} (h : parkPerm? x = some π) (c : Fin n) :
    parkCarPos? x c = some (π.symm c) := by
  dsimp only [parkPerm?] at h
  split_ifs at h with hs
  have hpi := Option.some.inj h
  have hinv : π.symm c =
      (parkCarPos? x c).get (parkCarPos?_isSome_of_parkCars?_isSome hs c) := by
    rw [← hpi]; rfl
  rw [hinv]
  exact (Option.some_get _).symm

/-- Exact characterization of the greedy parking outcome: `parkPerm? x = some π` if and only
if every slot `s` receives a car `π s` with `x (π s) ≤ s`, and every intermediate slot
`x (π s) ≤ t < s` receives an earlier car `π t < π s`. -/
theorem parkPerm?_eq_some_iff {n : ℕ} {x : Fin n → Fin n} {π : Equiv.Perm (Fin n)} :
    parkPerm? x = some π ↔
      ∀ s : Fin n, x (π s) ≤ s ∧ ∀ t : Fin n, x (π s) ≤ t → t < s → π t < π s := by
  constructor
  · intro h s
    have hpos := parkCarPos?_eq_some_of_parkPerm?_eq_some h (π s)
    simp only [Equiv.symm_apply_apply] at hpos
    rw [parkCarPos?_def, Option.bind_eq_some_iff] at hpos
    obtain ⟨S, hS, hfind⟩ := hpos
    obtain ⟨hxs, _, hbetween⟩ := parkFind?_eq_some_iff.mp hfind
    refine ⟨hxs, fun t hxt hts ↦ ?_⟩
    obtain ⟨c, hc_lt, hpos_c⟩ := (parkCars?_invariant hS).2.2.1 t (hbetween t hxt hts)
    rw [parkCarPos?_eq_some_of_parkPerm?_eq_some h c] at hpos_c
    have hct : c = π t := π.symm.injective (by simpa using Option.some.inj hpos_c)
    exact hct ▸ hc_lt
  · intro hcond
    have hcars : ∀ k : ℕ, k ≤ n →
        parkCars? x k = some (Finset.univ.filter fun t : Fin n ↦ (π t).val < k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [parkCars?_succ_of_lt x hk, ih (Nat.le_of_succ_le hk), Option.bind_some]
        let c : Fin n := ⟨k, hk⟩
        let s := π.symm c
        have hfind : parkFind? (Finset.univ.filter fun t : Fin n ↦ (π t).val < k) (x c) =
            some s := by
          rw [parkFind?_eq_some_iff]
          have hcs := hcond s
          rw [π.apply_symm_apply] at hcs
          refine ⟨hcs.1, by simp [s, c], fun t hxt hts ↦ ?_⟩
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
            Fin.lt_def.mp (hcs.2 t hxt hts)
        rw [hfind, Option.map_some]
        congr 1
        ext t
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ht)
          · simp [s, c]
          · omega
        · intro ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (π.injective (Fin.ext (by simpa [s, c] using heq)))
    have hs_n : (parkCars? x n).isSome := by simp [hcars n le_rfl]
    simp only [parkPerm?, hs_n, ↓reduceDIte]
    congr 1
    apply Equiv.symm_bijective.injective
    ext c
    have hS := hcars c.val (Nat.le_of_lt c.isLt)
    have hfind : parkFind? (Finset.univ.filter fun t : Fin n ↦ (π t).val < c.val) (x c) =
        some (π.symm c) := by
      rw [parkFind?_eq_some_iff]
      have hcs := hcond (π.symm c)
      rw [π.apply_symm_apply] at hcs
      refine ⟨hcs.1, by simp, fun t hxt hts ↦ ?_⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        Fin.lt_def.mp (hcs.2 t hxt hts)
    have hpos_eq : parkCarPos? x c = some (π.symm c) := by
      rw [parkCarPos?_def, hS, Option.bind_some, hfind]
    exact congrArg Fin.val (Option.some.inj ((Option.some_get _).trans hpos_eq))

/-- The parking outcome permutation associated to a parking function `x : Fin n → Fin n`. -/
def parkingPerm {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) : Equiv.Perm (Fin n) :=
  (parkPerm? x).get ((parkPerm?_isSome_iff x).mpr hx)

/-- Definitional unfolding of `Combinatorics.parkingPerm`. -/
theorem parkingPerm_def {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    parkingPerm x hx = (parkPerm? x).get ((parkPerm?_isSome_iff x).mpr hx) := rfl

/-- `Combinatorics.parkPerm? x` equals `some (Combinatorics.parkingPerm x hx)`. -/
theorem parkPerm?_eq_some_parkingPerm {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : parkPerm? x = some (parkingPerm x hx) :=
  (Option.some_get ((parkPerm?_isSome_iff x).mpr hx)).symm

/-- Characterization of `Combinatorics.parkingPerm x hx = π`. -/
theorem parkingPerm_eq_iff {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    {π : Equiv.Perm (Fin n)} :
    parkingPerm x hx = π ↔
      ∀ s : Fin n, x (π s) ≤ s ∧ ∀ t : Fin n, x (π s) ≤ t → t < s → π t < π s := by
  rw [← parkPerm?_eq_some_iff]
  constructor
  · rintro rfl; exact parkPerm?_eq_some_parkingPerm hx
  · intro h; apply Option.some.inj; rw [← parkPerm?_eq_some_parkingPerm hx, h]

/-- The permutation `Combinatorics.parkingPerm x hx` satisfies the greedy parking conditions at
every slot `s`. -/
theorem parkingPerm_spec {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (s : Fin n) :
    x (parkingPerm x hx s) ≤ s ∧
      ∀ t : Fin n, x (parkingPerm x hx s) ≤ t → t < s →
        parkingPerm x hx t < parkingPerm x hx s :=
  (parkingPerm_eq_iff hx).mp rfl s

/-- Bridge between `Combinatorics.parkPerm?` and `Combinatorics.parkingPerm`. -/
theorem parkPerm?_eq_some_iff_parkingPerm {n : ℕ} {x : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} :
    parkPerm? x = some π ↔ ∃ hx : IsParkingFunction x, parkingPerm x hx = π := by
  constructor
  · intro h
    have hx : IsParkingFunction x := (parkPerm?_isSome_iff x).mp (by simp [h])
    refine ⟨hx, Option.some.inj ?_⟩
    rw [← parkPerm?_eq_some_parkingPerm hx, h]
  · rintro ⟨hx, rfl⟩; exact parkPerm?_eq_some_parkingPerm hx

end GreedyParking

/-! ### Parking run-lengths and parking tables -/

section RunLengthAndTable

/-- The parking run-length of a sequence `w : Fin n → α` at index `i : Fin n`: the largest
`k ∈ {1, ..., i.val + 1}` such that `w j ≤ w i` for all indices `j` in `[i.val + 1 - k, i.val]`.
-/
def parkingRunLength {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i : Fin n) : ℕ :=
  ((Finset.Icc 1 (i.val + 1)).filter fun k ↦
    ∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i).max'
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
      fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩⟩

/-- Definitional unfolding of `Combinatorics.parkingRunLength`. -/
theorem parkingRunLength_def {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) :
    parkingRunLength w i =
      ((Finset.Icc 1 (i.val + 1)).filter fun k ↦
        ∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i).max'
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
          fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩⟩ := rfl

/-- Every parking run-length is at least `1`. -/
theorem one_le_parkingRunLength {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) : 1 ≤ parkingRunLength w i :=
  Finset.le_max' _ 1 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
    fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩)

/-- The parking run-length at index `i` is at most `i.val + 1`. -/
theorem parkingRunLength_le {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) : parkingRunLength w i ≤ i.val + 1 := by
  have hmem := Finset.max'_mem ((Finset.Icc 1 (i.val + 1)).filter fun k ↦
    ∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i)
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
      fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩⟩
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2

/-- Downward closure of `Combinatorics.parkingRunLength`: if `k ≤ parkingRunLength w i`, then
`w j ≤ w i` for every `j` with `i.val + 1 - k ≤ j.val` and `j ≤ i`. -/
theorem le_of_le_parkingRunLength {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} {i j : Fin n} {k : ℕ} (hk : k ≤ parkingRunLength w i)
    (hlo : i.val + 1 - k ≤ j.val) (hhi : j ≤ i) : w j ≤ w i := by
  have hmem := Finset.max'_mem ((Finset.Icc 1 (i.val + 1)).filter fun m ↦
    ∀ t : Fin n, i.val + 1 - m ≤ t.val → t.val ≤ i.val → w t ≤ w i)
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
      fun t hlo' hhi' ↦ (Fin.ext (by omega) : t = i) ▸ le_rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2 j (Nat.le_trans (Nat.sub_le_sub_left hk _) hlo) hhi

/-- Exact characterization of `Combinatorics.parkingRunLength w i = k`. -/
theorem parkingRunLength_eq_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) (k : ℕ) :
    parkingRunLength w i = k ↔
      1 ≤ k ∧ k ≤ i.val + 1 ∧
        (∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i) ∧
        (∀ hlt : k < i.val + 1, w i < w ⟨i.val - k, by omega⟩) := by
  constructor
  · rintro rfl
    refine ⟨one_le_parkingRunLength w i, parkingRunLength_le w i,
      fun j hlo hhi ↦ le_of_le_parkingRunLength le_rfl hlo hhi, fun hlt ↦ ?_⟩
    have hnot : parkingRunLength w i + 1 ∉ (Finset.Icc 1 (i.val + 1)).filter fun m ↦
        ∀ j : Fin n, i.val + 1 - m ≤ j.val → j.val ≤ i.val → w j ≤ w i := fun hmem ↦ by
      have hle := Finset.le_max' _ (parkingRunLength w i + 1) hmem
      change parkingRunLength w i + 1 ≤ parkingRunLength w i at hle
      omega
    rw [Finset.mem_filter, Finset.mem_Icc] at hnot
    push Not at hnot
    obtain ⟨j, hlo, hhi, hw⟩ := hnot ⟨by omega, by omega⟩
    have hlt_le : parkingRunLength w i ≤ i.val := Nat.lt_succ_iff.mp hlt
    have hj_lt : j.val < i.val + 1 - parkingRunLength w i := by
      by_contra hge
      exact not_lt_of_ge (le_of_le_parkingRunLength le_rfl (not_lt.mp hge) hhi) hw
    have hj_eq : j = ⟨i.val - parkingRunLength w i, by omega⟩ := by
      ext; dsimp only; omega
    rwa [← hj_eq]
  · rintro ⟨hk1, hki, hle, hlt⟩
    have hk_mem : k ∈ (Finset.Icc 1 (i.val + 1)).filter fun m ↦
        ∀ j : Fin n, i.val + 1 - m ≤ j.val → j.val ≤ i.val → w j ≤ w i :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hki⟩, hle⟩
    refine le_antisymm ?_ (Finset.le_max' _ k hk_mem)
    by_contra hgt
    have hk_lt : k < i.val + 1 := lt_of_lt_of_le (lt_of_not_ge hgt) (parkingRunLength_le w i)
    have hle' := le_of_le_parkingRunLength (j := ⟨i.val - k, by omega⟩)
      (Nat.succ_le_of_lt (lt_of_not_ge hgt)) (by dsimp; omega) (by change i.val - k ≤ i.val; omega)
    exact not_lt_of_ge hle' (hlt hk_lt)

/-- If `w j ≤ w i` for all `j ≤ i`, then `Combinatorics.parkingRunLength w i = i.val + 1`. -/
theorem parkingRunLength_eq_succ_of_forall_le {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} {i : Fin n} (h : ∀ j : Fin n, j ≤ i → w j ≤ w i) :
    parkingRunLength w i = i.val + 1 := by
  refine le_antisymm (parkingRunLength_le w i) (Finset.le_max' _ (i.val + 1) ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩, fun j _ hji ↦ h j hji⟩

/-- If `w i < w j` at the immediately preceding index `j` (`j.val + 1 = i.val`), then
`Combinatorics.parkingRunLength w i = 1`. -/
theorem parkingRunLength_eq_one_of_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} {i j : Fin n} (hj : j.val + 1 = i.val) (h : w i < w j) :
    parkingRunLength w i = 1 := by
  refine le_antisymm ?_ (one_le_parkingRunLength w i)
  by_contra hgt
  have h2 : 2 ≤ parkingRunLength w i := by omega
  exact not_lt_of_ge
    (le_of_le_parkingRunLength (j := j) h2 (by omega) (by change j.val ≤ i.val; omega)) h

/-- At index `i` with `i.val = 0`, the parking run-length is `1`. -/
@[grind =]
theorem parkingRunLength_eq_one_of_val_eq_zero {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) {i : Fin n} (hi : i.val = 0) : parkingRunLength w i = 1 :=
  le_antisymm (by simpa [hi] using parkingRunLength_le w i) (one_le_parkingRunLength w i)

/-- Order-isomorphic sequences have identical parking run-lengths at every index. -/
theorem parkingRunLength_of_isOrderIsomorphic {n : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {w₁ : Fin n → α} {w₂ : Fin n → β}
    (h : IsOrderIsomorphic w₁ w₂) (i : Fin n) :
    parkingRunLength w₁ i = parkingRunLength w₂ i := by
  have hle : ∀ a b : Fin n, w₁ a ≤ w₁ b ↔ w₂ a ≤ w₂ b := fun a b ↦ by
    rw [← not_lt, ← not_lt, (isOrderIsomorphic_def w₁ w₂).mp h b a]
  refine ((parkingRunLength_eq_iff w₂ i (parkingRunLength w₁ i)).mpr ?_).symm
  have h1 := (parkingRunLength_eq_iff w₁ i (parkingRunLength w₁ i)).mp rfl
  refine ⟨h1.1, h1.2.1, fun j hlo hhi ↦ (hle j i).mp (h1.2.2.1 j hlo hhi), fun hlt ↦ ?_⟩
  exact ((isOrderIsomorphic_def w₁ w₂).mp h _ _).mp (h1.2.2.2 hlt)

/-- The parking table of a permutation `π : Equiv.Perm (Fin n)`: at slot `i`, `parkingTable π i`
is `parkingRunLength π i`, counting valid preferences for car `π i`. -/
def parkingTable {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  parkingRunLength π i

/-- Definitional unfolding of `Combinatorics.parkingTable`. -/
theorem parkingTable_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    parkingTable π i = parkingRunLength π i := rfl

/-- Every entry of `Combinatorics.parkingTable` is at least `1`. -/
theorem one_le_parkingTable {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    1 ≤ parkingTable π i :=
  one_le_parkingRunLength π i

/-- Every entry of `Combinatorics.parkingTable π` at slot `i` is at most `i.val + 1`. -/
theorem parkingTable_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    parkingTable π i ≤ i.val + 1 :=
  parkingRunLength_le π i

/-- Characterization of `Combinatorics.parkingTable π i = k`. -/
theorem parkingTable_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    parkingTable π i = k ↔
      1 ≤ k ∧ k ≤ i.val + 1 ∧
        (∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → π j ≤ π i) ∧
        (∀ hlt : k < i.val + 1, π i < π ⟨i.val - k, by omega⟩) :=
  parkingRunLength_eq_iff π i k

/-- For any `j < i` within the parking run of `π` at slot `i`, `π j < π i`. -/
theorem apply_lt_of_le_parkingTable {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (hlo : i.val + 1 - parkingTable π i ≤ j.val) (hhi : j < i) : π j < π i :=
  lt_of_le_of_ne
    (le_of_le_parkingRunLength (w := π) le_rfl hlo hhi.le)
    (π.injective.ne (ne_of_lt hhi))

/-- If `π : Equiv.Perm (Fin n)` is order-isomorphic to a sequence `w : Fin n → α`, then the
parking table of `π` agrees with `Combinatorics.parkingRunLength w`. -/
theorem parkingTable_eq_of_isOrderIsomorphic {n : ℕ} {α : Type*} [LinearOrder α]
    (π : Equiv.Perm (Fin n)) (w : Fin n → α) (h : IsOrderIsomorphic π w) (i : Fin n) :
    parkingTable π i = parkingRunLength w i :=
  parkingRunLength_of_isOrderIsomorphic h i

end RunLengthAndTable

/-! ### Colmenarejo et al. outcome-fiber bijection and enumeration -/

section FiberEnumeration

private theorem mem_parkingTable_interval_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i a : Fin n) :
    (a ≤ i ∧ ∀ t : Fin n, a ≤ t → t < i → π t < π i) ↔
      i.val + 1 - parkingTable π i ≤ a.val ∧ a.val ≤ i.val := by
  constructor
  · rintro ⟨hai, hlt⟩
    refine ⟨?_, hai⟩
    by_contra hnot
    have hk_lt : parkingTable π i < i.val + 1 := by omega
    have hk1 : 1 ≤ parkingTable π i := one_le_parkingTable π i
    let t : Fin n := ⟨i.val - parkingTable π i, by omega⟩
    have hat : a ≤ t := by change a.val ≤ i.val - parkingTable π i; omega
    have hti : t < i := by change i.val - parkingTable π i < i.val; omega
    have hlt2 := ((parkingTable_eq_iff π i (parkingTable π i)).mp rfl).2.2.2 hk_lt
    exact lt_asymm (hlt t hat hti) hlt2
  · rintro ⟨hlo, hhi⟩
    exact ⟨hhi, fun t hat hti ↦ apply_lt_of_le_parkingTable (by omega) hti⟩

/-- Coordinate-interval characterization of the outcome fiber: `parkPerm? x = some π` if
and only if for every slot `i`, the preference `(x (π i)).val` satisfies
`i.val + 1 - parkingTable π i ≤ (x (π i)).val ≤ i.val`. -/
theorem parkPerm?_eq_some_iff_le_parkingTable {n : ℕ} {x : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} :
    parkPerm? x = some π ↔
      ∀ i : Fin n, i.val + 1 - parkingTable π i ≤ (x (π i)).val ∧ (x (π i)).val ≤ i.val := by
  rw [parkPerm?_eq_some_iff]
  exact forall_congr' fun i ↦ mem_parkingTable_interval_iff π i (x (π i))

private theorem dep_shift_eq {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : (i : Fin n) → Fin (parkingTable π i)) {j i : Fin n} (hji : j = i) :
    j.val + 1 - parkingTable π j + (f j).val = i.val + 1 - parkingTable π i + (f i).val := by
  subst hji; rfl

/-- **Colmenarejo et al. fiber bijection**: for any permutation `π : Equiv.Perm (Fin n)`, the
fiber `{x : Fin n → Fin n // parkPerm? x = some π}` is in canonical bijection with the
Cartesian box `(i : Fin n) → Fin (parkingTable π i)`. -/
def parkingPermFiberEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {x : Fin n → Fin n // parkPerm? x = some π} ≃
      ((i : Fin n) → Fin (parkingTable π i)) where
  toFun := fun ⟨x, hx⟩ i ↦
    ⟨(x (π i)).val - (i.val + 1 - parkingTable π i), by
      have hcond := (mem_parkingTable_interval_iff π i (x (π i))).mp
        ((parkPerm?_eq_some_iff.mp hx) i)
      have h1 := one_le_parkingTable π i
      have h2 := parkingTable_le π i
      omega⟩
  invFun f :=
    ⟨fun c ↦
      ⟨(π.symm c).val + 1 - parkingTable π (π.symm c) + (f (π.symm c)).val, by
        have hlt := (f (π.symm c)).isLt
        have hle := parkingTable_le π (π.symm c)
        have hci := (π.symm c).isLt
        omega⟩,
      parkPerm?_eq_some_iff.mpr fun i ↦ by
        rw [mem_parkingTable_interval_iff]
        have hsh := dep_shift_eq π f (π.symm_apply_apply i)
        have hlt := (f i).isLt
        have hle := parkingTable_le π i
        dsimp only at hsh ⊢
        omega⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    ext c
    have hcond := (mem_parkingTable_interval_iff π (π.symm c) (x c)).mp
      (by simpa using (parkPerm?_eq_some_iff.mp hx) (π.symm c))
    simp only [Equiv.apply_symm_apply]
    omega
  right_inv f := by
    ext i
    have hsh := dep_shift_eq π f (π.symm_apply_apply i)
    have h1 := one_le_parkingTable π i
    have h2 := parkingTable_le π i
    dsimp only at hsh ⊢
    omega

/-- Forward evaluation of `Combinatorics.parkingPermFiberEquiv`. -/
@[simp, grind =]
theorem parkingPermFiberEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : {x : Fin n → Fin n // parkPerm? x = some π}) (i : Fin n) :
    (parkingPermFiberEquiv π x i).val =
      (x.1 (π i)).val - (i.val + 1 - parkingTable π i) := rfl

/-- Inverse evaluation of `Combinatorics.parkingPermFiberEquiv`. -/
@[simp, grind =]
theorem parkingPermFiberEquiv_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : (i : Fin n) → Fin (parkingTable π i)) (c : Fin n) :
    (((parkingPermFiberEquiv π).symm f).1 c).val =
      (π.symm c).val + 1 - parkingTable π (π.symm c) + (f (π.symm c)).val := rfl

/-- **Outcome-fiber product formula**: for every `π : Equiv.Perm (Fin n)`, the number of
preference vectors with parking outcome `π` equals `∏ i : Fin n, parkingTable π i`. -/
theorem card_filter_parkPerm?_eq_some {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun x : Fin n → Fin n ↦ parkPerm? x = some π).card =
      ∏ i : Fin n, parkingTable π i := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (parkingPermFiberEquiv π), Fintype.card_pi]
  simp

/-- Variant of `Combinatorics.card_filter_parkPerm?_eq_some` over the subtype
`{x : Fin n → Fin n // IsParkingFunction x}` using `Combinatorics.parkingPerm`. -/
theorem card_filter_parkingPerm_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun x : {x : Fin n → Fin n // IsParkingFunction x} ↦
        parkingPerm x.1 x.2 = π).card =
      ∏ i : Fin n, parkingTable π i := by
  rw [← card_filter_parkPerm?_eq_some π]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact parkPerm?_eq_some_iff_parkingPerm.mpr ⟨x.2, hx⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hy_pf, hperm⟩ := parkPerm?_eq_some_iff_parkingPerm.mp hy
    exact ⟨⟨y, hy_pf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperm⟩, rfl⟩

/-- Summing the outcome-fiber product `∏ i : Fin n, parkingTable π i` over all permutations
`π : Equiv.Perm (Fin n)` recovers `(n + 1) ^ (n - 1)`. -/
theorem sum_prod_parkingTable (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), (∏ i : Fin n, parkingTable π i) = (n + 1) ^ (n - 1) := by
  classical
  simp_rw [← card_filter_parkPerm?_eq_some]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun π : Equiv.Perm (Fin n) ↦
        Finset.univ.filter fun x : Fin n → Fin n ↦ parkPerm? x = some π) =
        parkingFunctions n := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        mem_parkingFunctions, ← parkPerm?_isSome_iff, Option.isSome_iff_exists]
    rw [huniv, card_parkingFunctions]
  · intro π₁ _ π₂ _ hne
    exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
      hne (Option.some.inj ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))

end FiberEnumeration

/-! ### Nontrivial concrete witnesses -/

section Witnesses

/-- Positive greedy parking witness on `Fin 2`: `parkCars? ![0, 1] 2` succeeds. -/
theorem parkCars?_witness_fin2 :
    (parkCars? (![0, 1] : Fin 2 → Fin 2) 2).isSome := by decide

/-- Negative greedy parking witness on `Fin 2`: `parkCars? ![1, 1] 2 = none`. -/
theorem parkCars?_none_witness_fin2 :
    parkCars? (![1, 1] : Fin 2 → Fin 2) 2 = none := by decide

/-- Positive outcome witness on `Fin 2`: `![0, 1]` parks to the identity permutation `1`. -/
theorem parkPerm?_witness_fin2 :
    parkPerm? (![0, 1] : Fin 2 → Fin 2) = some 1 := by decide

/-- Positive swap outcome witness on `Fin 2`: `![1, 0]` parks to `Equiv.swap 0 1`. -/
theorem parkPerm?_swap_witness_fin2 :
    parkPerm? (![1, 0] : Fin 2 → Fin 2) = some (Equiv.swap 0 1) := by decide

/-- Negative outcome witness on `Fin 2`: `![1, 1]` fails to park (`none`). -/
theorem parkPerm?_none_witness_fin2 :
    parkPerm? (![1, 1] : Fin 2 → Fin 2) = none := by decide

/-- The permutation `23154` on `Fin 5` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 4, 4 ↦ 3`). -/
def perm23154 : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 0, 4, 3]
  invFun := ![2, 0, 1, 4, 3]
  left_inv := by decide
  right_inv := by decide

/-- Definitional unfolding of `Combinatorics.perm23154`. -/
theorem perm23154_def :
    perm23154 =
      ({ toFun := ![1, 2, 0, 4, 3]
         invFun := ![2, 0, 1, 4, 3]
         left_inv := by decide
         right_inv := by decide } : Equiv.Perm (Fin 5)) := rfl

/-- The parking table of `23154` on `Fin 5` is `[1, 2, 1, 4, 1]`. -/
theorem parkingTable_perm23154 :
    (List.finRange 5).map (parkingTable perm23154) = [1, 2, 1, 4, 1] := by decide

/-- The parking table fiber product of `23154` on `Fin 5` equals `8`. -/
theorem prod_parkingTable_perm23154 :
    (∏ i : Fin 5, parkingTable perm23154 i) = 8 := by
  rw [Fin.prod_univ_five]
  have h0 : parkingTable perm23154 0 = 1 := by decide
  have h1 : parkingTable perm23154 1 = 2 := by decide
  have h2 : parkingTable perm23154 2 = 1 := by decide
  have h3 : parkingTable perm23154 3 = 4 := by decide
  have h4 : parkingTable perm23154 4 = 1 := by decide
  rw [h0, h1, h2, h3, h4]
  rfl

/-- Exactly `8` preference vectors in `Fin 5 → Fin 5` park to `23154`. -/
theorem card_filter_parkPerm?_perm23154 :
    (Finset.univ.filter fun x : Fin 5 → Fin 5 ↦ parkPerm? x = some perm23154).card = 8 :=
  (card_filter_parkPerm?_eq_some perm23154).trans prod_parkingTable_perm23154

/-- Concrete parking function `![2, 0, 0, 4, 0]` on `Fin 5` whose outcome is `23154`. -/
theorem parkPerm?_fiber_witness_fin5 :
    parkPerm? (![2, 0, 0, 4, 0] : Fin 5 → Fin 5) = some perm23154 := by decide

end Witnesses

end Combinatorics
