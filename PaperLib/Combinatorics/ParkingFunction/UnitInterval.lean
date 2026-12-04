module

public import PaperLib.Combinatorics.ParkingFunction.Excess

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sequential Parking Simulation and Unit Interval Parking Functions

This module develops the sequential greedy parking simulation on `Fin n → Fin n` using zero-indexed
slots (`0` through `n - 1`), the induced outcome permutation `Combinatorics.parkingOutcome`, car
displacements and lucky cars, and the theory of unit interval parking functions.

In the sequential parking process, cars `0, 1, …, n - 1` arrive in order with preferences
`x 0, x 1, …, x (n - 1) : Fin n`. Under the classical greedy rule (`Combinatorics.parkSpot?`),
car `i` takes the least unoccupied slot `s ≥ x i`; all `n` cars succeed if and only if
`IsParkingFunction x`, yielding a permutation `parkingOutcome hx : Equiv.Perm (Fin n)` uniquely
characterized by `x i ≤ σ i` and `(x i ≤ s → s < σ i → σ.symm s < i)`. Under the unit-interval
rule (`Combinatorics.unitIntervalParkSpot?`), car `i` checks only `x i` and `x i + 1` (if `< n`).
We prove that `IsUnitIntervalParkingFunction x` holds if and only if `x` is a parking function
every car of which has displacement `carDisplacement hx i ≤ 1`, derive the monotone and injective
criteria together with Hadaway's multiplicity bound `prefCount x j ≤ 2` and prefix bound
`#{i | (x i : ℕ) ≤ t} ≤ t + 2`, and give nontrivial separating witnesses on `Fin 3`.

## Main declarations

* `Combinatorics.parkSpot?`, `Combinatorics.parkSpot?_def`,
  `Combinatorics.parkSpot?_isSome_iff`, `Combinatorics.parkSpot?_eq_none_iff`,
  `Combinatorics.parkSpot?_eq_some_iff`, `Combinatorics.parkSpot?_eq_some_iff_isLeast`:
  one-step greedy parking spot selection and its exact minimality specification.
* `Combinatorics.parkPrefix`, `Combinatorics.parkCar?`, `Combinatorics.parkPrefix_zero`,
  `Combinatorics.parkPrefix_succ`, `Combinatorics.parkCar?_def`,
  `Combinatorics.parkPrefix_isSome_mono`, `Combinatorics.parkPrefix_isSome_iff_forall`,
  `Combinatorics.mem_parkPrefix_iff`, `Combinatorics.card_parkPrefix_eq`,
  `Combinatorics.parkPrefix_isSome_iff_isParkingFunction`:
  prefix simulation state, per-car outcome option, and equivalence with `IsParkingFunction`.
* `Combinatorics.parkingOutcome`, `Combinatorics.parkCar?_eq_some_parkingOutcome`,
  `Combinatorics.le_parkingOutcome`, `Combinatorics.parkingOutcome_symm_lt_of_lt`,
  `Combinatorics.isLeast_parkingOutcome`, `Combinatorics.parkingOutcome_eq_iff`,
  `Combinatorics.parkingOutcome_eq_refl_of_le`, `Combinatorics.parkingOutcome_of_monotone`,
  `Combinatorics.parkingOutcome_apply_of_monotone`, `Combinatorics.parkingOutcome_zero`:
  induced parking outcome permutation, uniqueness characterization, and monotone/initial values.
* `Combinatorics.carDisplacement`, `Combinatorics.carDisplacement_def`,
  `Combinatorics.add_carDisplacement`, `Combinatorics.carDisplacement_eq_zero_iff`,
  `Combinatorics.carDisplacement_zero`, `Combinatorics.carDisplacement_of_monotone`,
  `Combinatorics.totalDisplacement`, `Combinatorics.totalDisplacement_def`,
  `Combinatorics.sum_coe_add_totalDisplacement_eq_choose_two`,
  `Combinatorics.totalDisplacement_eq_sum_sub`, `Combinatorics.totalDisplacement_le_choose_two`,
  `Combinatorics.IsLuckyCar`, `Combinatorics.isLuckyCar_def`,
  `Combinatorics.isLuckyCar_iff`, `Combinatorics.isLuckyCar_iff_parkingOutcome_eq`,
  `Combinatorics.isLuckyCar_zero`, `Combinatorics.instDecidableIsLuckyCar`:
  individual and total car displacements, conservation identity, and lucky cars.
* `Combinatorics.unitIntervalParkSpot?`, `Combinatorics.unitIntervalParkSpot?_def`,
  `Combinatorics.unitIntervalParkSpot?_eq_some_iff`,
  `Combinatorics.unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some`,
  `Combinatorics.unitIntervalParkSpot?_eq_parkSpot?_iff`:
  one-step unit-interval parking rule and comparison with greedy parking.
* `Combinatorics.unitIntervalParkPrefix`, `Combinatorics.unitIntervalParkPrefix_zero`,
  `Combinatorics.unitIntervalParkPrefix_succ`,
  `Combinatorics.IsUnitIntervalParkingFunction`,
  `Combinatorics.isUnitIntervalParkingFunction_def`,
  `Combinatorics.isUnitIntervalParkingFunction_iff`,
  `Combinatorics.instDecidablePredIsUnitIntervalParkingFunction`,
  `Combinatorics.isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one`,
  `Combinatorics.IsUnitIntervalParkingFunction.isParkingFunction`,
  `Combinatorics.isUnitIntervalParkingFunction_iff_carDisplacement_le_one`,
  `Combinatorics.isUnitIntervalParkingFunction_iff_of_monotone`,
  `Combinatorics.isUnitIntervalParkingFunction_of_injective`,
  `Combinatorics.prefCount_le_two_of_isUnitIntervalParkingFunction`,
  `Combinatorics.card_filter_le_le_add_two_of_isUnitIntervalParkingFunction`,
  `Combinatorics.unitIntervalParkingFunctions`,
  `Combinatorics.unitIntervalParkingFunctions_def`,
  `Combinatorics.mem_unitIntervalParkingFunctions`,
  `Combinatorics.unitIntervalParkingFunctions_subset_parkingFunctions`:
  unit-interval simulation, displacement-at-most-one characterization, monotone and injective
  criteria, multiplicity/prefix bounds, and the finset of unit-interval parking functions.
* `Combinatorics.isUnitIntervalParkingFunction_witness_fin3`,
  `Combinatorics.isParkingFunction_nonUnitInterval_witness_fin3`,
  `Combinatorics.not_isUnitIntervalParkingFunction_witness_fin3`,
  `Combinatorics.carDisplacement_nonUnitInterval_witness_fin3`,
  `Combinatorics.isParkingFunction_allZeros_fin3`,
  `Combinatorics.two_lt_prefCount_allZeros_fin3`,
  `Combinatorics.not_isUnitIntervalParkingFunction_allZeros_fin3`:
  nontrivial positive and negative separating witnesses on `Fin 3`.
-/

@[expose] public section

namespace Combinatorics

/-! ### Sequential greedy parking simulation -/

section SequentialSimulation

/-- Given a set `occ` of already-occupied parking slots in `Fin n` and a preferred slot `pref`,
`parkSpot? occ pref` returns the smallest unoccupied slot `s ≥ pref`, or `none` if all slots
`≥ pref` are already occupied. -/
def parkSpot? {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun s ↦ decide (pref ≤ s ∧ s ∉ occ)

/-- Definitional unfolding of `Combinatorics.parkSpot?`. -/
theorem parkSpot?_def {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    parkSpot? occ pref = (List.finRange n).find? fun s ↦ decide (pref ≤ s ∧ s ∉ occ) :=
  rfl

/-- `parkSpot? occ pref` succeeds if and only if some unoccupied slot `s ≥ pref` exists. -/
@[simp, grind =]
theorem parkSpot?_isSome_iff {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    (parkSpot? occ pref).isSome ↔ ∃ s : Fin n, pref ≤ s ∧ s ∉ occ := by
  rw [parkSpot?_def, List.find?_isSome]
  simp [List.mem_finRange]

/-- `parkSpot? occ pref` returns `none` if and only if every slot `s ≥ pref` is occupied. -/
@[simp, grind =]
theorem parkSpot?_eq_none_iff {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    parkSpot? occ pref = none ↔ ∀ s : Fin n, pref ≤ s → s ∈ occ := by
  rw [parkSpot?_def, List.find?_eq_none]
  simp [List.mem_finRange]

/-- `parkSpot? occ pref = some s` if and only if `s` is unoccupied, `pref ≤ s`, and every slot
strictly between `pref` and `s` (inclusive of `pref`) is occupied. -/
theorem parkSpot?_eq_some_iff {n : ℕ} (occ : Finset (Fin n)) (pref s : Fin n) :
    parkSpot? occ pref = some s ↔
      pref ≤ s ∧ s ∉ occ ∧ ∀ t : Fin n, pref ≤ t → t < s → t ∈ occ := by
  rw [parkSpot?_def, List.find?_eq_some_iff_getElem]
  simp only [decide_eq_true_eq, List.length_finRange, List.getElem_finRange]
  constructor
  · rintro ⟨⟨hpref, hnot⟩, i, hi, hcast, hprev⟩
    have his : (⟨i, hi⟩ : Fin n) = s := by simpa [Fin.ext_iff] using hcast
    subst his
    refine ⟨hpref, hnot, fun t hpt hts ↦ ?_⟩
    have hnot_true : t < pref ∨ t ∈ occ := by simpa using hprev t.1 hts
    exact hnot_true.elim (fun h ↦ absurd hpt (not_le_of_gt h)) id
  · rintro ⟨hpref, hnot, hprev⟩
    refine ⟨⟨hpref, hnot⟩, s.1, s.isLt, rfl, fun j hj ↦ ?_⟩
    simpa using (lt_or_ge ⟨j, lt_trans hj s.isLt⟩ pref).imp_right fun hpt ↦
      hprev ⟨j, lt_trans hj s.isLt⟩ hpt hj

/-- `parkSpot? occ pref = some s` if and only if `s` is the least unoccupied slot `≥ pref`. -/
theorem parkSpot?_eq_some_iff_isLeast {n : ℕ} (occ : Finset (Fin n)) (pref s : Fin n) :
    parkSpot? occ pref = some s ↔ IsLeast {t : Fin n | pref ≤ t ∧ t ∉ occ} s := by
  rw [parkSpot?_eq_some_iff]
  constructor
  · rintro ⟨hps, hnot, hprev⟩
    refine ⟨⟨hps, hnot⟩, fun t ⟨hpt, htnot⟩ ↦ ?_⟩
    exact not_lt.mp fun hts ↦ htnot (hprev t hpt hts)
  · rintro ⟨⟨hps, hnot⟩, hmin⟩
    refine ⟨hps, hnot, fun t _ hts ↦ ?_⟩
    by_contra htnot
    exact not_le_of_gt hts (hmin ⟨‹pref ≤ t›, htnot⟩)

/-- Sequential simulation of the first `k` cars (`0 ≤ k ≤ n`) under preference vector `x`:
returns `some occ` with the occupied slot set after `k` cars park, or `none` if any of the first
`k` cars fails to find a slot. -/
def parkPrefix {n : ℕ} (x : Fin n → Fin n) : (k : ℕ) → k ≤ n → Option (Finset (Fin n))
  | 0, _ => some ∅
  | k + 1, hk =>
    (parkPrefix x k (Nat.le_of_succ_le hk)).bind fun occ ↦
      (parkSpot? occ (x ⟨k, hk⟩)).map fun s ↦ insert s occ

/-- After cars `0, …, i - 1` have parked, `parkCar? x i` returns the slot assigned to car `i`, or
`none` if car `i` or an earlier car fails to park. -/
def parkCar? {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Option (Fin n) :=
  (parkPrefix x i.1 i.isLt.le).bind fun occ ↦ parkSpot? occ (x i)

/-- Prefix simulation of `0` cars always returns `some ∅`. -/
@[simp, grind =]
theorem parkPrefix_zero {n : ℕ} (x : Fin n → Fin n) (h0 : 0 ≤ n := Nat.zero_le n) :
    parkPrefix x 0 h0 = some ∅ :=
  rfl

/-- One-step recursion for `Combinatorics.parkPrefix`. -/
theorem parkPrefix_succ {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k + 1 ≤ n) :
    parkPrefix x (k + 1) hk =
      (parkPrefix x k (Nat.le_of_succ_le hk)).bind fun occ ↦
        (parkSpot? occ (x ⟨k, hk⟩)).map fun s ↦ insert s occ :=
  rfl

/-- Definitional unfolding of `Combinatorics.parkCar?`. -/
theorem parkCar?_def {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    parkCar? x i = (parkPrefix x i.1 i.isLt.le).bind fun occ ↦ parkSpot? occ (x i) :=
  rfl

/-- Success of `parkPrefix` is downward closed in the prefix length `k`. -/
theorem parkPrefix_isSome_mono {n : ℕ} {x : Fin n → Fin n} {j k : ℕ}
    {hj : j ≤ n} {hk : k ≤ n} (hjk : j ≤ k) :
    (parkPrefix x k hk).isSome → (parkPrefix x j hj).isSome := by
  induction k generalizing j with
  | zero =>
    intro _
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    simp
  | succ k ih =>
    intro hsucc
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hsucc
    · rw [parkPrefix_succ] at hsucc
      rcases Option.isSome_iff_exists.mp hsucc with ⟨occ', hocc'⟩
      rw [Option.bind_eq_some_iff] at hocc'
      rcases hocc' with ⟨occ, hocc, _⟩
      exact ih (Nat.lt_succ_iff.mp hlt) (Option.isSome_iff_exists.mpr ⟨occ, hocc⟩)

/-- `parkPrefix x k hk` succeeds if and only if every car `i` with `i < k` successfully parks. -/
theorem parkPrefix_isSome_iff_forall {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k ≤ n) :
    (parkPrefix x k hk).isSome ↔ ∀ i : Fin n, i.1 < k → (parkCar? x i).isSome := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro hsucc i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (ih (Nat.le_of_succ_le hk)).mp
          (parkPrefix_isSome_mono (Nat.le_succ k) hsucc) i hlt
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hieq
        rw [parkPrefix_succ] at hsucc
        rcases Option.isSome_iff_exists.mp hsucc with ⟨occ', hocc'⟩
        rw [Option.bind_eq_some_iff] at hocc'
        rcases hocc' with ⟨occ, hocc, hmap⟩
        rw [Option.map_eq_some_iff] at hmap
        rcases hmap with ⟨s, hs, _⟩
        rw [parkCar?_def, hocc]
        exact Option.isSome_iff_exists.mpr ⟨s, hs⟩
    · intro hfor
      have hprev : (parkPrefix x k (Nat.le_of_succ_le hk)).isSome :=
        (ih (Nat.le_of_succ_le hk)).mpr fun i hi ↦ hfor i (Nat.lt_succ_of_lt hi)
      rcases Option.isSome_iff_exists.mp hprev with ⟨occ, hocc⟩
      have hcar := hfor ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [parkCar?_def, hocc] at hcar
      rcases Option.isSome_iff_exists.mp hcar with ⟨s, hs⟩
      simp only [Option.bind_some] at hs
      rw [parkPrefix_succ]
      exact Option.isSome_iff_exists.mpr ⟨insert s occ, by simp [hocc, hs]⟩

/-- When `parkPrefix x k hk = some occ`, the elements of `occ` are precisely the slots assigned to
cars `i < k`. -/
theorem mem_parkPrefix_iff {n : ℕ} {x : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    {occ : Finset (Fin n)} (h : parkPrefix x k hk = some occ) (s : Fin n) :
    s ∈ occ ↔ ∃ i : Fin n, i.1 < k ∧ parkCar? x i = some s := by
  induction k generalizing occ with
  | zero =>
    rw [parkPrefix_zero] at h
    injection h with hocc
    subst hocc
    simp
  | succ k ih =>
    rw [parkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have hcar : parkCar? x ⟨k, hk⟩ = some s₀ := by
      rw [parkCar?_def, hocc₀]
      exact hs₀
    rw [Finset.mem_insert, ih hocc₀]
    constructor
    · rintro (rfl | ⟨i, hik, hci⟩)
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hcar⟩
      · exact ⟨i, Nat.lt_succ_of_lt hik, hci⟩
    · rintro ⟨i, hik, hci⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
      · exact Or.inr ⟨i, hlt, hci⟩
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hieq
        rw [hcar, Option.some.injEq] at hci
        exact Or.inl hci.symm

private theorem parkPrefix_subset_of_le {n : ℕ} {x : Fin n → Fin n} {j k : ℕ}
    {hj : j ≤ n} {hk : k ≤ n} {occ₁ occ₂ : Finset (Fin n)}
    (hjk : j ≤ k) (h₁ : parkPrefix x j hj = some occ₁)
    (h₂ : parkPrefix x k hk = some occ₂) :
    occ₁ ⊆ occ₂ := by
  intro s hs
  obtain ⟨i, hij, hci⟩ := (mem_parkPrefix_iff h₁ s).mp hs
  exact (mem_parkPrefix_iff h₂ s).mpr ⟨i, lt_of_lt_of_le hij hjk, hci⟩

/-- When `parkPrefix x k hk = some occ`, exactly `k` slots are occupied. -/
theorem card_parkPrefix_eq {n : ℕ} {x : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    {occ : Finset (Fin n)} (h : parkPrefix x k hk = some occ) :
    occ.card = k := by
  induction k generalizing occ with
  | zero =>
    rw [parkPrefix_zero] at h
    injection h with hocc
    subst hocc
    simp
  | succ k ih =>
    rw [parkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have hnot : s₀ ∉ occ₀ := ((parkSpot?_eq_some_iff occ₀ (x ⟨k, hk⟩) s₀).mp hs₀).2.1
    rw [Finset.card_insert_of_notMem hnot, ih hocc₀]

private theorem parkCar?_injOn {n : ℕ} {x : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    (h : (parkPrefix x k hk).isSome) {i₁ i₂ : Fin n} (hi₁ : i₁.1 < k) (hi₂ : i₂.1 < k)
    {s : Fin n} (hs₁ : parkCar? x i₁ = some s) (hs₂ : parkCar? x i₂ = some s) :
    i₁ = i₂ := by
  wlog hle : i₁.1 ≤ i₂.1 generalizing i₁ i₂
  · exact (this hi₂ hi₁ hs₂ hs₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact Fin.ext heq
  · have hpi₂ : (parkPrefix x i₂.1 i₂.isLt.le).isSome :=
      parkPrefix_isSome_mono (Nat.le_of_lt hi₂) h
    rcases Option.isSome_iff_exists.mp hpi₂ with ⟨occ₂, hocc₂⟩
    have hs_in : s ∈ occ₂ := (mem_parkPrefix_iff hocc₂ s).mpr ⟨i₁, hlt, hs₁⟩
    rw [parkCar?_def, hocc₂] at hs₂
    have hs_not : s ∉ occ₂ := ((parkSpot?_eq_some_iff occ₂ (x i₂) s).mp hs₂).2.1
    exact absurd hs_in hs_not

private theorem parkPrefix_isSome_of_isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    ∀ (k : ℕ) (hk : k ≤ n), (parkPrefix x k hk).isSome := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    rcases Option.isSome_iff_exists.mp hprev with ⟨occ, hocc⟩
    rw [parkPrefix_succ, hocc]
    dsimp only [Option.bind_some]
    by_contra hnone
    have hspot : parkSpot? occ (x ⟨k, hk⟩) = none := by
      cases hq : parkSpot? occ (x ⟨k, hk⟩) with
      | none => rfl
      | some s =>
        exfalso
        apply hnone
        simp [hq]
    let E : Finset (Fin n) := Finset.univ.filter fun s ↦ s ∉ occ
    have hE_ne : E.Nonempty := by
      have hcard : occ.card = k := card_parkPrefix_eq hocc
      have hcompl : E = Finset.univ \ occ := by
        ext s
        simp [E]
      have hpos : 0 < E.card := by
        rw [hcompl, Finset.card_sdiff]
        simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
        omega
      exact Finset.card_pos.mp hpos
    let s₀ : Fin n := E.max' hE_ne
    have hs₀_mem : s₀ ∈ E := Finset.max'_mem E hE_ne
    have hs₀_not : s₀ ∉ occ := (Finset.mem_filter.mp hs₀_mem).2
    have hgt_occ : ∀ s : Fin n, s₀ < s → s ∈ occ := by
      intro s hlt
      by_contra hs_not
      have hsE : s ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_not⟩
      exact not_le_of_gt hlt (Finset.le_max' E s hsE)
    have hlt_pref : s₀ < x ⟨k, hk⟩ := by
      by_contra hle
      have hx_occ : s₀ ∈ occ := (parkSpot?_eq_none_iff occ (x ⟨k, hk⟩)).mp hspot s₀
        (not_lt.mp hle)
      exact hs₀_not hx_occ
    let S : Finset (Fin n) := Finset.univ.filter fun s ↦ s₀ < s
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ s₀ < x i
    have hSI : ∀ s ∈ S, ∃ i : Fin n, i.1 < k ∧ parkCar? x i = some s ∧ s₀ < x i := by
      intro s hs
      have hsmem : s ∈ occ := hgt_occ s (Finset.mem_filter.mp hs).2
      obtain ⟨i, hik, hci⟩ := (mem_parkPrefix_iff hocc s).mp hsmem
      have hip : (parkPrefix x i.1 i.isLt.le).isSome :=
        parkPrefix_isSome_mono (Nat.le_of_lt hik) hprev
      rcases Option.isSome_iff_exists.mp hip with ⟨occ_i, hocc_i⟩
      have hsub : occ_i ⊆ occ := parkPrefix_subset_of_le (Nat.le_of_lt hik) hocc_i hocc
      have hs₀_not_i : s₀ ∉ occ_i := fun hm ↦ hs₀_not (hsub hm)
      rw [parkCar?_def, hocc_i] at hci
      have hspot_i := (parkSpot?_eq_some_iff occ_i (x i) s).mp hci
      have hlt_i : s₀ < x i := by
        by_contra hle_i
        exact hs₀_not_i (hspot_i.2.2 s₀ (not_lt.mp hle_i) (Finset.mem_filter.mp hs).2)
      exact ⟨i, hik, (by rw [parkCar?_def, hocc_i]; exact hci), hlt_i⟩
    have hcard_lt : S.card < I.card := by
      let I₀ := I.erase ⟨k, hk⟩
      have hk_in : ⟨k, hk⟩ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_pref⟩
      have hI_eq : I.card = I₀.card + 1 := (Finset.card_erase_add_one hk_in).symm
      have hS_le : S.card ≤ I₀.card := by
        refine Finset.card_le_card_of_injOn
          (fun s ↦ if hs : s ∈ S then (hSI s hs).choose else ⟨k, hk⟩)
          (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
        · dsimp only
          split_ifs with hs'
          · have hspec := (hSI s hs').choose_spec
            exact Finset.mem_erase.mpr
              ⟨fun hki ↦ Nat.ne_of_lt hspec.1 (congrArg Fin.val hki),
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.2⟩⟩
          · exact absurd hs hs'
        · dsimp only at heq
          split_ifs at heq with hs₁' hs₂'
          · have h1 := (hSI s₁ hs₁').choose_spec
            have h2 := (hSI s₂ hs₂').choose_spec
            rw [heq] at h1
            exact Option.some.inj (h1.2.1.symm.trans h2.2.1)
          · exact absurd hs₂ hs₂'
          · exact absurd hs₁ hs₁'
          · exact absurd hs₁ hs₁'
      omega
    have hScard : S.card = n - (s₀.1 + 1) := by
      rw [← Nat.card_Ico (s₀.1 + 1) n]
      refine Finset.card_bij (fun s _ ↦ s.1)
        (fun s hs ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2, s.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    have hpart : (Finset.univ.filter fun i : Fin n ↦ x i ≤ s₀).card + I.card = n := by
      have hcompl : I = Finset.univ.filter fun i : Fin n ↦ ¬ x i ≤ s₀ := by
        ext i
        simp [I, not_le]
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hx_le := (isParkingFunction_iff.mp hx) s₀
    omega

/-- Sequential greedy parking succeeds on all `n` cars if and only if `x` is a parking
function. -/
theorem parkPrefix_isSome_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    (parkPrefix x n le_rfl).isSome ↔ IsParkingFunction x := by
  constructor
  · intro hsucc
    rcases Option.isSome_iff_exists.mp hsucc with ⟨occ, hocc⟩
    have huniv : occ = Finset.univ :=
      Finset.eq_univ_of_card occ (by rw [card_parkPrefix_eq hocc, Fintype.card_fin])
    have hall : ∀ i : Fin n, (parkCar? x i).isSome :=
      fun i ↦ (parkPrefix_isSome_iff_forall x le_rfl).mp hsucc i i.isLt
    let f : Fin n → Fin n := fun i ↦ (parkCar? x i).get (hall i)
    have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
      have h1 : parkCar? x i₁ = some (f i₁) := (Option.some_get (hall i₁)).symm
      have h2 : parkCar? x i₂ = some (f i₁) := h ▸ (Option.some_get (hall i₂)).symm
      exact parkCar?_injOn hsucc i₁.isLt i₂.isLt h1 h2
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine (isParkingFunction_iff_exists_perm_le x).mpr ⟨σ.symm, fun j ↦ ?_⟩
    have hcar : parkCar? x (σ.symm j) = some j := by
      have hget : parkCar? x (σ.symm j) = some (f (σ.symm j)) :=
        (Option.some_get (hall (σ.symm j))).symm
      have hσ : f (σ.symm j) = σ (σ.symm j) := rfl
      rw [hget, hσ, σ.apply_symm_apply]
    have hpi : (parkPrefix x (σ.symm j).1 (σ.symm j).isLt.le).isSome :=
      parkPrefix_isSome_mono (Nat.le_of_lt (σ.symm j).isLt) hsucc
    rcases Option.isSome_iff_exists.mp hpi with ⟨occ_j, hocc_j⟩
    rw [parkCar?_def, hocc_j] at hcar
    exact ((parkSpot?_eq_some_iff occ_j (x (σ.symm j)) j).mp hcar).1
  · intro hx
    exact parkPrefix_isSome_of_isParkingFunction hx n le_rfl

/-- Every car of a parking function succeeds in finding a parking spot under sequential
simulation. -/
theorem parkCar?_isSome_of_isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    (parkCar? x i).isSome :=
  (parkPrefix_isSome_iff_forall x le_rfl).mp
    ((parkPrefix_isSome_iff_isParkingFunction x).mpr hx) i i.isLt

/-- The permutation `Equiv.Perm (Fin n)` induced by greedy sequential parking of a parking
function `x`: `parkingOutcome hx i` is the slot into which car `i` parks. -/
noncomputable def parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i ↦ (parkCar? x i).get (parkCar?_isSome_of_isParkingFunction hx i))
    (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ by
      have hsucc := (parkPrefix_isSome_iff_isParkingFunction x).mpr hx
      have h1 : parkCar? x i₁ =
          some ((parkCar? x i₁).get (parkCar?_isSome_of_isParkingFunction hx i₁)) :=
        (Option.some_get _).symm
      have h2 : parkCar? x i₂ =
          some ((parkCar? x i₁).get (parkCar?_isSome_of_isParkingFunction hx i₁)) :=
        h ▸ (Option.some_get _).symm
      have hle : i₁.1 ≤ i₂.1 ∨ i₂.1 ≤ i₁.1 := le_total i₁.1 i₂.1
      have hinjAux : ∀ a b : Fin n, a.1 ≤ b.1 →
          parkCar? x a = some ((parkCar? x i₁).get (parkCar?_isSome_of_isParkingFunction hx i₁)) →
          parkCar? x b = some ((parkCar? x i₁).get (parkCar?_isSome_of_isParkingFunction hx i₁)) →
          a = b := fun a b hab ha hb ↦ by
        rcases eq_or_lt_of_le hab with heq | hlt
        · exact Fin.ext heq
        · have hpb : (parkPrefix x b.1 b.isLt.le).isSome :=
            parkPrefix_isSome_mono (Nat.le_of_lt b.isLt) hsucc
          rcases Option.isSome_iff_exists.mp hpb with ⟨occ_b, hocc_b⟩
          have hs_in : (parkCar? x i₁).get (parkCar?_isSome_of_isParkingFunction hx i₁) ∈ occ_b :=
            (mem_parkPrefix_iff hocc_b _).mpr ⟨a, hlt, ha⟩
          rw [parkCar?_def, hocc_b] at hb
          have hs_not :
              (parkCar? x i₁).get (parkCar?_isSome_of_isParkingFunction hx i₁) ∉ occ_b :=
            ((parkSpot?_eq_some_iff occ_b (x b) _).mp hb).2.1
          exact absurd hs_in hs_not
      exact hle.elim (fun h12 ↦ hinjAux i₁ i₂ h12 h1 h2) (fun h21 ↦ (hinjAux i₂ i₁ h21 h2 h1).symm))

/-- For a parking function `x`, `parkCar? x i` equals `some (parkingOutcome hx i)`. -/
theorem parkCar?_eq_some_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    parkCar? x i = some (parkingOutcome hx i) :=
  (Option.some_get (parkCar?_isSome_of_isParkingFunction hx i)).symm

/-- Every car parks at or after its preferred slot: `x i ≤ parkingOutcome hx i`. -/
theorem le_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    x i ≤ parkingOutcome hx i := by
  have hcar := parkCar?_eq_some_parkingOutcome hx i
  have hpi : (parkPrefix x i.1 i.isLt.le).isSome :=
    parkPrefix_isSome_mono i.isLt.le ((parkPrefix_isSome_iff_isParkingFunction x).mpr hx)
  rcases Option.isSome_iff_exists.mp hpi with ⟨occ, hocc⟩
  rw [parkCar?_def, hocc] at hcar
  exact ((parkSpot?_eq_some_iff occ (x i) (parkingOutcome hx i)).mp hcar).1

/-- Every slot strictly between `x i` and `parkingOutcome hx i` (inclusive of `x i`) is taken by
an earlier car `(parkingOutcome hx).symm s < i`. -/
theorem parkingOutcome_symm_lt_of_lt {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) {i s : Fin n}
    (hxs : x i ≤ s) (hslt : s < parkingOutcome hx i) :
    (parkingOutcome hx).symm s < i := by
  have hcar := parkCar?_eq_some_parkingOutcome hx i
  have hpi : (parkPrefix x i.1 i.isLt.le).isSome :=
    parkPrefix_isSome_mono i.isLt.le ((parkPrefix_isSome_iff_isParkingFunction x).mpr hx)
  rcases Option.isSome_iff_exists.mp hpi with ⟨occ, hocc⟩
  rw [parkCar?_def, hocc] at hcar
  have hs_mem : s ∈ occ :=
    ((parkSpot?_eq_some_iff occ (x i) (parkingOutcome hx i)).mp hcar).2.2 s hxs hslt
  obtain ⟨j, hji, hcj⟩ := (mem_parkPrefix_iff hocc s).mp hs_mem
  rw [parkCar?_eq_some_parkingOutcome hx j, Option.some.injEq] at hcj
  have hsymm : (parkingOutcome hx).symm s = j := by
    rw [← hcj, Equiv.symm_apply_apply]
  rw [hsymm]
  exact hji

/-- `parkingOutcome hx i` is the least slot `s ≥ x i` not occupied by any earlier car `j < i`. -/
theorem isLeast_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLeast {s : Fin n | x i ≤ s ∧ ∀ j : Fin n, j < i → parkingOutcome hx j ≠ s}
      (parkingOutcome hx i) := by
  refine ⟨⟨le_parkingOutcome hx i, fun j hj hji ↦ ?_⟩, fun s ⟨hxs, hne⟩ ↦ ?_⟩
  · exact ne_of_lt hj ((parkingOutcome hx).injective hji)
  · by_contra hslt
    have hlt := not_le.mp hslt
    exact hne ((parkingOutcome hx).symm s) (parkingOutcome_symm_lt_of_lt hx hxs hlt)
      ((parkingOutcome hx).apply_symm_apply s)

/-- Uniqueness characterization of `Combinatorics.parkingOutcome`: a permutation `σ` equals
`parkingOutcome hx` if and only if `x i ≤ σ i` for all `i` and every slot `s` skipped by car `i`
(`x i ≤ s < σ i`) is occupied by an earlier car `σ.symm s < i`. -/
theorem parkingOutcome_eq_iff {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (σ : Equiv.Perm (Fin n)) :
    parkingOutcome hx = σ ↔
      (∀ i : Fin n, x i ≤ σ i) ∧
        (∀ i s : Fin n, x i ≤ s → s < σ i → σ.symm s < i) := by
  refine ⟨fun h ↦ h ▸ ⟨le_parkingOutcome hx, fun _ _ ↦ parkingOutcome_symm_lt_of_lt hx⟩,
    fun ⟨h₁, h₂⟩ ↦ Equiv.ext fun i ↦ ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (parkingOutcome hx i) (σ i) with hlt | heq | hgt
    · have hj := h₂ i (parkingOutcome hx i) (le_parkingOutcome hx i) hlt
      exact absurd ((ih _ hj).trans (σ.apply_symm_apply _))
        ((parkingOutcome hx).injective.ne hj.ne)
    · exact heq
    · have hj := parkingOutcome_symm_lt_of_lt hx (h₁ i) hgt
      exact absurd ((ih _ hj).symm.trans ((parkingOutcome hx).apply_symm_apply _))
        (σ.injective.ne hj.ne)

/-- If every car satisfies `x i ≤ i`, then the parking outcome is the identity permutation. -/
theorem parkingOutcome_eq_refl_of_le {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hle : ∀ i : Fin n, x i ≤ i) :
    parkingOutcome hx = Equiv.refl (Fin n) :=
  (parkingOutcome_eq_iff hx (Equiv.refl (Fin n))).mpr ⟨hle, fun _ _ _ h ↦ h⟩

/-- A monotone parking function parks every car in its own index:
`parkingOutcome hx = Equiv.refl (Fin n)`. -/
theorem parkingOutcome_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hmono : Monotone x) :
    parkingOutcome hx = Equiv.refl (Fin n) := by
  refine parkingOutcome_eq_refl_of_le hx fun i ↦ ?_
  by_contra hnot
  have hlt : i < x i := lt_of_not_ge hnot
  have hsub : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i) ⊆
      Finset.univ.filter fun k : Fin n ↦ k < i := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hkge
    exact not_lt_of_ge ((hmono (le_of_not_gt hkge)).trans hk) hlt
  have hcard : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i).card ≤
      (Finset.univ.filter fun k : Fin n ↦ k < i).card := Finset.card_le_card hsub
  have hlt_card : (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.1 := by
    rw [← Finset.card_range i.1]
    refine Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  have hxi := (isParkingFunction_iff.mp hx) i
  omega

/-- Pointwise evaluation of `Combinatorics.parkingOutcome` for monotone parking functions. -/
theorem parkingOutcome_apply_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hmono : Monotone x) (i : Fin n) :
    parkingOutcome hx i = i := by
  rw [parkingOutcome_of_monotone hx hmono, Equiv.refl_apply]

/-- Car `0` (when `0 < n`) always parks in its preferred slot `x ⟨0, hn⟩`. -/
theorem parkingOutcome_zero {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hn : 0 < n) :
    parkingOutcome hx ⟨0, hn⟩ = x ⟨0, hn⟩ := by
  have hcar := parkCar?_eq_some_parkingOutcome hx ⟨0, hn⟩
  rw [parkCar?_def, parkPrefix_zero, Option.bind_some] at hcar
  have hspot := (parkSpot?_eq_some_iff ∅ (x ⟨0, hn⟩) (parkingOutcome hx ⟨0, hn⟩)).mp hcar
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_) hspot.1
  exact Finset.notMem_empty (x ⟨0, hn⟩) (hspot.2.2 (x ⟨0, hn⟩) le_rfl hlt)

end SequentialSimulation

/-! ### Car displacement, total displacement, and lucky cars -/

section Displacement

/-- The displacement of car `i` under sequential greedy parking: the distance
`parkingOutcome hx i - x i` traveled past its preferred slot. -/
noncomputable def carDisplacement {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) : ℕ :=
  (parkingOutcome hx i : ℕ) - (x i : ℕ)

/-- Definitional unfolding of `Combinatorics.carDisplacement`. -/
theorem carDisplacement_def {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    carDisplacement hx i = (parkingOutcome hx i : ℕ) - (x i : ℕ) :=
  rfl

/-- Adding `x i` and `carDisplacement hx i` recovers the parked slot `parkingOutcome hx i`. -/
theorem add_carDisplacement {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    (x i : ℕ) + carDisplacement hx i = (parkingOutcome hx i : ℕ) :=
  Nat.add_sub_of_le (le_parkingOutcome hx i)

/-- A car has zero displacement if and only if it parks in its preferred slot. -/
theorem carDisplacement_eq_zero_iff {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    carDisplacement hx i = 0 ↔ parkingOutcome hx i = x i := by
  have hle : (x i : ℕ) ≤ (parkingOutcome hx i : ℕ) := le_parkingOutcome hx i
  rw [carDisplacement_def, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ Fin.ext (le_antisymm h hle), fun h ↦ by rw [h]⟩

/-- Car `0` (when `0 < n`) always has zero displacement. -/
theorem carDisplacement_zero {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hn : 0 < n) :
    carDisplacement hx ⟨0, hn⟩ = 0 :=
  (carDisplacement_eq_zero_iff hx ⟨0, hn⟩).mpr (parkingOutcome_zero hx hn)

/-- Explicit displacement formula for monotone parking functions. -/
theorem carDisplacement_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hmono : Monotone x) (i : Fin n) :
    carDisplacement hx i = (i : ℕ) - (x i : ℕ) := by
  rw [carDisplacement_def, parkingOutcome_apply_of_monotone hx hmono]

/-- The total displacement of a parking function `x`, defined as `∑ i, carDisplacement hx i`. -/
noncomputable def totalDisplacement {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : ℕ :=
  ∑ i : Fin n, carDisplacement hx i

/-- Definitional unfolding of `Combinatorics.totalDisplacement`. -/
theorem totalDisplacement_def {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    totalDisplacement hx = ∑ i : Fin n, carDisplacement hx i :=
  rfl

/-- Conservation of preference sum plus total displacement:
`∑ i, (x i : ℕ) + totalDisplacement hx = n.choose 2`. -/
theorem sum_coe_add_totalDisplacement_eq_choose_two {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    (∑ i : Fin n, (x i : ℕ)) + totalDisplacement hx = n.choose 2 := by
  rw [totalDisplacement_def, ← Finset.sum_add_distrib]
  have hadd : ∑ i : Fin n, ((x i : ℕ) + carDisplacement hx i) =
      ∑ i : Fin n, (parkingOutcome hx i : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ add_carDisplacement hx i
  rw [hadd, Equiv.sum_comp (parkingOutcome hx) (fun j : Fin n ↦ (j : ℕ)),
    Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id, Nat.choose_two_right]

/-- Exact subtraction formula `totalDisplacement hx = n.choose 2 - ∑ i, (x i : ℕ)`. -/
theorem totalDisplacement_eq_sum_sub {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    totalDisplacement hx = n.choose 2 - ∑ i : Fin n, (x i : ℕ) := by
  have h := sum_coe_add_totalDisplacement_eq_choose_two hx
  omega

/-- The total displacement of any parking function of length `n` is at most `n.choose 2`. -/
theorem totalDisplacement_le_choose_two {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    totalDisplacement hx ≤ n.choose 2 := by
  have h := sum_coe_add_totalDisplacement_eq_choose_two hx
  omega

/-- Car `i` is *lucky* for `x` if it parks in its preferred slot (`carDisplacement hx i = 0`). -/
def IsLuckyCar {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) : Prop :=
  carDisplacement hx i = 0

/-- Definitional unfolding of `Combinatorics.IsLuckyCar`. -/
theorem isLuckyCar_def {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLuckyCar hx i = (carDisplacement hx i = 0) :=
  rfl

/-- Characterization of `Combinatorics.IsLuckyCar` by zero displacement. -/
@[simp, grind =]
theorem isLuckyCar_iff {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLuckyCar hx i ↔ carDisplacement hx i = 0 :=
  Iff.rfl

/-- Decidability instance for `Combinatorics.IsLuckyCar`. -/
noncomputable instance instDecidableIsLuckyCar {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    Decidable (IsLuckyCar hx i) :=
  decidable_of_iff (carDisplacement hx i = 0) (isLuckyCar_iff hx i).symm

/-- Car `i` is lucky if and only if `parkingOutcome hx i = x i`. -/
theorem isLuckyCar_iff_parkingOutcome_eq {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLuckyCar hx i ↔ parkingOutcome hx i = x i :=
  (isLuckyCar_iff hx i).trans (carDisplacement_eq_zero_iff hx i)

/-- Car `0` (when `0 < n`) is always lucky. -/
theorem isLuckyCar_zero {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hn : 0 < n) :
    IsLuckyCar hx ⟨0, hn⟩ :=
  (isLuckyCar_iff hx ⟨0, hn⟩).mpr (carDisplacement_zero hx hn)

end Displacement

/-! ### Unit interval parking rule and unit interval parking functions -/

section UnitInterval

/-- One-step unit-interval parking rule: car preferring `pref` tries `pref`, then `(pref : ℕ) + 1`
if `(pref : ℕ) + 1 < n` and unoccupied, and otherwise returns `none`. -/
def unitIntervalParkSpot? {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) : Option (Fin n) :=
  if pref ∉ occ then some pref
  else if h : (pref : ℕ) + 1 < n then
    let next : Fin n := ⟨(pref : ℕ) + 1, h⟩
    if next ∉ occ then some next else none
  else none

/-- Definitional unfolding of `Combinatorics.unitIntervalParkSpot?`. -/
theorem unitIntervalParkSpot?_def {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    unitIntervalParkSpot? occ pref =
      if pref ∉ occ then some pref
      else if h : (pref : ℕ) + 1 < n then
        let next : Fin n := ⟨(pref : ℕ) + 1, h⟩
        if next ∉ occ then some next else none
      else none :=
  rfl

/-- Exact characterization of when `unitIntervalParkSpot? occ pref = some s`. -/
theorem unitIntervalParkSpot?_eq_some_iff {n : ℕ}
    (occ : Finset (Fin n)) (pref s : Fin n) :
    unitIntervalParkSpot? occ pref = some s ↔
      (s = pref ∧ pref ∉ occ) ∨
        (pref ∈ occ ∧ (s : ℕ) = (pref : ℕ) + 1 ∧ s ∉ occ) := by
  rw [unitIntervalParkSpot?_def]
  by_cases h1 : pref ∈ occ
  · by_cases h2 : (pref : ℕ) + 1 < n
    · by_cases h3 : (⟨(pref : ℕ) + 1, h2⟩ : Fin n) ∈ occ
      · constructor
        · intro h
          simp [h1, h2, h3] at h
        · rintro (⟨_, hnot⟩ | ⟨_, hval, hs⟩)
          · exact absurd h1 hnot
          · exact absurd ((Fin.ext hval.symm : (⟨(pref : ℕ) + 1, h2⟩ : Fin n) = s) ▸ h3) hs
      · constructor
        · intro h
          have hs : (⟨(pref : ℕ) + 1, h2⟩ : Fin n) = s := by simpa [h1, h2, h3] using h
          exact Or.inr ⟨h1, by rw [← hs], fun hm ↦ h3 (hs ▸ hm)⟩
        · rintro (⟨_, hnot⟩ | ⟨_, hval, _⟩)
          · exact absurd h1 hnot
          · simp [h1, h2, h3, Fin.ext_iff, hval]
    · constructor
      · intro h
        simp [h1, h2] at h
      · rintro (⟨_, hnot⟩ | ⟨_, hval, _⟩)
        · exact absurd h1 hnot
        · omega
  · simp [h1, eq_comm]

/-- `unitIntervalParkSpot? occ pref = some s` if and only if `parkSpot? occ pref = some s` and
`(s : ℕ) ≤ (pref : ℕ) + 1`. -/
theorem unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some {n : ℕ}
    (occ : Finset (Fin n)) (pref s : Fin n) :
    unitIntervalParkSpot? occ pref = some s ↔
      parkSpot? occ pref = some s ∧ (s : ℕ) ≤ (pref : ℕ) + 1 := by
  rw [unitIntervalParkSpot?_eq_some_iff, parkSpot?_eq_some_iff]
  constructor
  · rintro (⟨rfl, hnot⟩ | ⟨hmem, hval, hnot⟩)
    · refine ⟨⟨le_rfl, hnot, fun t hpt htp ↦ absurd hpt (not_le_of_gt htp)⟩, Nat.le_succ _⟩
    · have hle : pref ≤ s := Fin.le_def.mpr (by omega)
      refine ⟨⟨hle, hnot, fun t hpt hts ↦ ?_⟩, by omega⟩
      have htp : t = pref :=
        Fin.ext (by have := Fin.le_def.mp hpt; have := Fin.lt_def.mp hts; omega)
      exact htp.symm ▸ hmem
  · rintro ⟨⟨hps, hnot, hprev⟩, hle⟩
    have hps_nat : (pref : ℕ) ≤ (s : ℕ) := hps
    rcases Nat.eq_or_lt_of_le hps_nat with heq | hlt
    · have hsp : s = pref := Fin.ext heq.symm
      exact Or.inl ⟨hsp, hsp ▸ hnot⟩
    · have hval : (s : ℕ) = (pref : ℕ) + 1 := by omega
      exact Or.inr ⟨hprev pref le_rfl (Fin.lt_def.mpr hlt), hval, hnot⟩

/-- The unit-interval parking step agrees with the greedy parking step if and only if any greedy
assignment stays within distance `1` of `pref`. -/
theorem unitIntervalParkSpot?_eq_parkSpot?_iff {n : ℕ}
    (occ : Finset (Fin n)) (pref : Fin n) :
    unitIntervalParkSpot? occ pref = parkSpot? occ pref ↔
      ∀ s : Fin n, parkSpot? occ pref = some s → (s : ℕ) ≤ (pref : ℕ) + 1 := by
  constructor
  · intro heq s hs
    rw [← heq] at hs
    exact ((unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some occ pref s).mp hs).2
  · intro hle
    cases hpark : parkSpot? occ pref with
    | none =>
      have hall : ∀ s : Fin n, pref ≤ s → s ∈ occ := (parkSpot?_eq_none_iff occ pref).mp hpark
      rw [unitIntervalParkSpot?_def]
      have hnot : ¬ pref ∉ occ := not_not.mpr (hall pref le_rfl)
      simp only [hnot, ↓reduceIte]
      by_cases h1 : (pref : ℕ) + 1 < n
      · have hnot2 : ¬ (⟨(pref : ℕ) + 1, h1⟩ : Fin n) ∉ occ :=
          not_not.mpr (hall ⟨(pref : ℕ) + 1, h1⟩ (Fin.le_def.mpr (Nat.le_succ _)))
        simp [h1, hnot2]
      · simp [h1]
    | some s =>
      exact (unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some occ pref s).mpr
        ⟨hpark, hle s hpark⟩

/-- Sequential simulation of the first `k` cars (`0 ≤ k ≤ n`) under the unit-interval parking
rule: returns `some occ` if all `k` cars park within `{x i, x i + 1}`, or `none` otherwise. -/
def unitIntervalParkPrefix {n : ℕ} (x : Fin n → Fin n) :
    (k : ℕ) → k ≤ n → Option (Finset (Fin n))
  | 0, _ => some ∅
  | k + 1, hk =>
    (unitIntervalParkPrefix x k (Nat.le_of_succ_le hk)).bind fun occ ↦
      (unitIntervalParkSpot? occ (x ⟨k, hk⟩)).map fun s ↦ insert s occ

/-- Unit-interval prefix simulation of `0` cars always returns `some ∅`. -/
@[simp, grind =]
theorem unitIntervalParkPrefix_zero {n : ℕ} (x : Fin n → Fin n)
    (h0 : 0 ≤ n := Nat.zero_le n) :
    unitIntervalParkPrefix x 0 h0 = some ∅ :=
  rfl

/-- One-step recursion for `Combinatorics.unitIntervalParkPrefix`. -/
theorem unitIntervalParkPrefix_succ {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k + 1 ≤ n) :
    unitIntervalParkPrefix x (k + 1) hk =
      (unitIntervalParkPrefix x k (Nat.le_of_succ_le hk)).bind fun occ ↦
        (unitIntervalParkSpot? occ (x ⟨k, hk⟩)).map fun s ↦ insert s occ :=
  rfl

/-- A preference vector `x : Fin n → Fin n` is a *unit interval parking function* if all `n` cars
succeed under the unit-interval parking simulation `Combinatorics.unitIntervalParkPrefix`. -/
def IsUnitIntervalParkingFunction {n : ℕ} (x : Fin n → Fin n) : Prop :=
  (unitIntervalParkPrefix x n le_rfl).isSome

/-- Definitional unfolding of `Combinatorics.IsUnitIntervalParkingFunction`. -/
theorem isUnitIntervalParkingFunction_def {n : ℕ} (x : Fin n → Fin n) :
    IsUnitIntervalParkingFunction x = (unitIntervalParkPrefix x n le_rfl).isSome :=
  rfl

/-- Characterization of `Combinatorics.IsUnitIntervalParkingFunction`. -/
@[simp, grind =]
theorem isUnitIntervalParkingFunction_iff {n : ℕ} {x : Fin n → Fin n} :
    IsUnitIntervalParkingFunction x ↔ (unitIntervalParkPrefix x n le_rfl).isSome :=
  Iff.rfl

/-- Decidability instance for `Combinatorics.IsUnitIntervalParkingFunction`. -/
instance instDecidablePredIsUnitIntervalParkingFunction {n : ℕ} :
    DecidablePred (@IsUnitIntervalParkingFunction n) :=
  fun x ↦ decidable_of_iff ((unitIntervalParkPrefix x n le_rfl).isSome = true)
    isUnitIntervalParkingFunction_iff.symm

private theorem parkPrefix_eq_of_unitIntervalParkPrefix_eq_some {n : ℕ} {x : Fin n → Fin n} :
    ∀ {k : ℕ} (hk : k ≤ n) {occ : Finset (Fin n)},
      unitIntervalParkPrefix x k hk = some occ →
      parkPrefix x k hk = some occ ∧
        ∀ i : Fin n, i.1 < k → ∃ s : Fin n, parkCar? x i = some s ∧ (s : ℕ) ≤ (x i : ℕ) + 1
  | 0, hk, occ, h => by
    rw [unitIntervalParkPrefix_zero] at h
    injection h with hocc
    subst hocc
    exact ⟨parkPrefix_zero x hk, fun i hi ↦ absurd hi (Nat.not_lt_zero i.1)⟩
  | k + 1, hk, occ, h => by
    rw [unitIntervalParkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have ih := parkPrefix_eq_of_unitIntervalParkPrefix_eq_some (Nat.le_of_succ_le hk) hocc₀
    have hspot := (unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some occ₀ (x ⟨k, hk⟩) s₀).mp hs₀
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [parkPrefix_succ, ih.1, Option.bind_some, hspot.1, Option.map_some]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih.2 i hlt
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hieq
        refine ⟨s₀, ?_, hspot.2⟩
        rw [parkCar?_def, ih.1, Option.bind_some, hspot.1]

private theorem unitIntervalParkPrefix_eq_parkPrefix_of_disp_le_one {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hdisp : ∀ i : Fin n, carDisplacement hx i ≤ 1) :
    ∀ {k : ℕ} (hk : k ≤ n), unitIntervalParkPrefix x k hk = parkPrefix x k hk
  | 0, hk => by rw [unitIntervalParkPrefix_zero, parkPrefix_zero]
  | k + 1, hk => by
    have ih := unitIntervalParkPrefix_eq_parkPrefix_of_disp_le_one hx hdisp (Nat.le_of_succ_le hk)
    rw [unitIntervalParkPrefix_succ, parkPrefix_succ, ih]
    have hpk : (parkPrefix x k (Nat.le_of_succ_le hk)).isSome :=
      parkPrefix_isSome_mono (Nat.le_of_succ_le hk)
        ((parkPrefix_isSome_iff_isParkingFunction x).mpr hx)
    rcases Option.isSome_iff_exists.mp hpk with ⟨occ, hocc⟩
    rw [hocc, Option.bind_some, Option.bind_some]
    have hcar := parkCar?_eq_some_parkingOutcome hx ⟨k, hk⟩
    rw [parkCar?_def, hocc, Option.bind_some] at hcar
    have hle : (parkingOutcome hx ⟨k, hk⟩ : ℕ) ≤ (x ⟨k, hk⟩ : ℕ) + 1 := by
      have hd := hdisp ⟨k, hk⟩
      have hadd := add_carDisplacement hx ⟨k, hk⟩
      omega
    have heq_spot : unitIntervalParkSpot? occ (x ⟨k, hk⟩) = parkSpot? occ (x ⟨k, hk⟩) :=
      (unitIntervalParkSpot?_eq_parkSpot?_iff occ (x ⟨k, hk⟩)).mpr fun s hs ↦ by
        rw [hcar, Option.some.injEq] at hs
        exact hs ▸ hle
    rw [heq_spot]

/-- **Fundamental characterization of unit interval parking functions**: `x` succeeds under the
unit-interval parking rule if and only if `x` is a classical parking function in which every car has
displacement at most `1`. -/
theorem isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one
    {n : ℕ} {x : Fin n → Fin n} :
    IsUnitIntervalParkingFunction x ↔
      ∃ hx : IsParkingFunction x, ∀ i : Fin n, carDisplacement hx i ≤ 1 := by
  constructor
  · intro hx
    rw [isUnitIntervalParkingFunction_iff] at hx
    rcases Option.isSome_iff_exists.mp hx with ⟨occ, hocc⟩
    obtain ⟨hpark, hstep⟩ := parkPrefix_eq_of_unitIntervalParkPrefix_eq_some le_rfl hocc
    have hpf : IsParkingFunction x :=
      (parkPrefix_isSome_iff_isParkingFunction x).mp (Option.isSome_iff_exists.mpr ⟨occ, hpark⟩)
    refine ⟨hpf, fun i ↦ ?_⟩
    obtain ⟨s, hs, hle⟩ := hstep i i.isLt
    rw [parkCar?_eq_some_parkingOutcome hpf i, Option.some.injEq] at hs
    rw [carDisplacement_def, hs]
    omega
  · rintro ⟨hx, hdisp⟩
    rw [isUnitIntervalParkingFunction_iff,
      unitIntervalParkPrefix_eq_parkPrefix_of_disp_le_one hx hdisp le_rfl]
    exact (parkPrefix_isSome_iff_isParkingFunction x).mpr hx

/-- Every unit interval parking function is a classical parking function. -/
theorem IsUnitIntervalParkingFunction.isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsUnitIntervalParkingFunction x) : IsParkingFunction x :=
  (isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one.mp hx).1

/-- Given a parking function `x`, `x` is a unit interval parking function if and only if every car
has displacement at most `1`. -/
theorem isUnitIntervalParkingFunction_iff_carDisplacement_le_one {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    IsUnitIntervalParkingFunction x ↔ ∀ i : Fin n, carDisplacement hx i ≤ 1 :=
  isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one.trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- A monotone vector `x : Fin n → Fin n` is a unit interval parking function if and only if
`x i ≤ i` and `(i : ℕ) ≤ (x i : ℕ) + 1` for every `i : Fin n`
(equivalently `(x i : ℕ) ∈ {i - 1, i}`). -/
theorem isUnitIntervalParkingFunction_iff_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hmono : Monotone x) :
    IsUnitIntervalParkingFunction x ↔
      ∀ i : Fin n, x i ≤ i ∧ (i : ℕ) ≤ (x i : ℕ) + 1 := by
  constructor
  · intro hx i
    have hpf : IsParkingFunction x := hx.isParkingFunction
    have hle : x i ≤ i := by
      have hout := parkingOutcome_apply_of_monotone hpf hmono i
      have hlep := le_parkingOutcome hpf i
      rw [hout] at hlep
      exact hlep
    have hdisp := (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mp hx i
    rw [carDisplacement_of_monotone hpf hmono] at hdisp
    exact ⟨hle, by omega⟩
  · intro h
    have hpf : IsParkingFunction x :=
      (isParkingFunction_iff_exists_perm_le x).mpr ⟨Equiv.refl (Fin n), fun i ↦ (h i).1⟩
    refine (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mpr fun i ↦ ?_
    rw [carDisplacement_of_monotone hpf hmono]
    have h2 := (h i).2
    omega

/-- Every injective preference vector `x : Fin n → Fin n` (i.e., every permutation) is a unit
interval parking function. -/
theorem isUnitIntervalParkingFunction_of_injective {n : ℕ} {x : Fin n → Fin n}
    (hinj : Function.Injective x) :
    IsUnitIntervalParkingFunction x := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective x (Finite.injective_iff_bijective.mp hinj)
  have hpf : IsParkingFunction x :=
    (isParkingFunction_iff_exists_perm_le x).mpr ⟨σ.symm, fun i ↦ by
      change σ (σ.symm i) ≤ i
      simp⟩
  have hout : parkingOutcome hpf = σ := by
    refine (parkingOutcome_eq_iff hpf σ).mpr ⟨fun i ↦ by simp [σ], fun i s hxs hslt ↦ ?_⟩
    have hσi : σ i = x i := rfl
    exact absurd (lt_of_le_of_lt hxs hslt) (hσi ▸ lt_irrefl (x i))
  refine (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mpr fun i ↦ ?_
  rw [carDisplacement_def, hout]
  have hσi : σ i = x i := rfl
  simp [hσi]

/-- **Hadaway's multiplicity bound**: in any unit interval parking function, at most `2` cars can
prefer the same slot `j`. -/
theorem prefCount_le_two_of_isUnitIntervalParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsUnitIntervalParkingFunction x) (j : Fin n) :
    prefCount x j ≤ 2 := by
  have hpf := hx.isParkingFunction
  have hdisp := (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mp hx
  rw [prefCount_def]
  have hle : (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤
      ({(j : ℕ), (j : ℕ) + 1} : Finset ℕ).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (parkingOutcome hpf i : ℕ))
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (parkingOutcome hpf).injective (Fin.ext h))
    have hxi : x i = j := (Finset.mem_filter.mp hi).2
    have hle_out : (j : ℕ) ≤ (parkingOutcome hpf i : ℕ) := hxi ▸ le_parkingOutcome hpf i
    have hadd := add_carDisplacement hpf i
    have hd := hdisp i
    rw [hxi] at hadd
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact hle.trans (Finset.card_le_two)

/-- Prefix cardinality bound for unit interval parking functions: for every `t : ℕ`, at most
`t + 2` cars prefer a slot `≤ t`. -/
theorem card_filter_le_le_add_two_of_isUnitIntervalParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsUnitIntervalParkingFunction x) (t : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) ≤ t).card ≤ t + 2 := by
  have hpf := hx.isParkingFunction
  have hdisp := (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mp hx
  have hle : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) ≤ t).card ≤
      (Finset.range (t + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (parkingOutcome hpf i : ℕ))
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (parkingOutcome hpf).injective (Fin.ext h))
    have hxi : (x i : ℕ) ≤ t := (Finset.mem_filter.mp hi).2
    have hadd := add_carDisplacement hpf i
    have hd := hdisp i
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  simpa using hle

/-- The finset of all unit interval parking functions of length `n`. -/
def unitIntervalParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsUnitIntervalParkingFunction

/-- Definitional unfolding of `Combinatorics.unitIntervalParkingFunctions`. -/
theorem unitIntervalParkingFunctions_def (n : ℕ) :
    unitIntervalParkingFunctions n = Finset.univ.filter IsUnitIntervalParkingFunction :=
  rfl

/-- Membership characterization for `Combinatorics.unitIntervalParkingFunctions`. -/
@[simp, grind =]
theorem mem_unitIntervalParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ unitIntervalParkingFunctions n ↔ IsUnitIntervalParkingFunction x := by
  simp [unitIntervalParkingFunctions_def]

/-- Every unit interval parking function belongs to `Combinatorics.parkingFunctions n`. -/
theorem unitIntervalParkingFunctions_subset_parkingFunctions (n : ℕ) :
    unitIntervalParkingFunctions n ⊆ parkingFunctions n := by
  intro x hx
  rw [mem_parkingFunctions]
  exact (mem_unitIntervalParkingFunctions.mp hx).isParkingFunction

end UnitInterval

/-! ### Nontrivial witnesses on `Fin 3` -/

section Witnesses

/-- Positive witness on `Fin 3`: `![0, 0, 1]` is a non-injective unit interval parking function
(cars park at `0, 1, 2` with displacements `0, 1, 1`). -/
theorem isUnitIntervalParkingFunction_witness_fin3 :
    IsUnitIntervalParkingFunction (![0, 0, 1] : Fin 3 → Fin 3) := by
  decide

/-- `![1, 0, 0]` is a classical parking function on `Fin 3` (permutation of `![0, 0, 1]`). -/
theorem isParkingFunction_nonUnitInterval_witness_fin3 :
    IsParkingFunction (![1, 0, 0] : Fin 3 → Fin 3) := by
  decide

/-- Negative witness on `Fin 3`: `![1, 0, 0]` is not a unit interval parking function, showing
that unit interval parking functions form a proper, non-permutation-invariant subclass of classical
parking functions and that Hadaway's multiplicity bound `prefCount ≤ 2` is not sufficient. -/
theorem not_isUnitIntervalParkingFunction_witness_fin3 :
    ¬ IsUnitIntervalParkingFunction (![1, 0, 0] : Fin 3 → Fin 3) := by
  decide

/-- Explicit displacement obstruction on `Fin 3`: car `2` of `![1, 0, 0]` suffers displacement `2`,
exceeding the unit-interval bound `1`. -/
theorem carDisplacement_nonUnitInterval_witness_fin3 :
    carDisplacement isParkingFunction_nonUnitInterval_witness_fin3 2 = 2 := by
  have hcar : parkCar? (![1, 0, 0] : Fin 3 → Fin 3) 2 = some 2 := by decide
  rw [parkCar?_eq_some_parkingOutcome isParkingFunction_nonUnitInterval_witness_fin3 2,
    Option.some.injEq] at hcar
  rw [carDisplacement_def, ← hcar]
  decide

/-- The all-zeros vector `![0, 0, 0]` on `Fin 3` is a classical parking function. -/
theorem isParkingFunction_allZeros_fin3 :
    IsParkingFunction (![0, 0, 0] : Fin 3 → Fin 3) := by
  decide

/-- `![0, 0, 0]` violates Hadaway's multiplicity bound at slot `0` (`prefCount = 3 > 2`). -/
theorem two_lt_prefCount_allZeros_fin3 :
    2 < prefCount (![0, 0, 0] : Fin 3 → Fin 3) 0 := by
  decide

/-- Negative witness on `Fin 3`: `![0, 0, 0]` is not a unit interval parking function. -/
theorem not_isUnitIntervalParkingFunction_allZeros_fin3 :
    ¬ IsUnitIntervalParkingFunction (![0, 0, 0] : Fin 3 → Fin 3) := by
  decide

end Witnesses

end Combinatorics
