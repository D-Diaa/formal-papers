module

public import PaperLib.Combinatorics.SubtractionGame.Basic
public import PaperLib.Combinatorics.SubtractionGame.Periodicity

/-!
# Finite Subtraction Games: Recurrences and Ultimate Periodicity

This module develops the structural theory of one-heap normal-play subtraction games with a finite
subtraction set $S \subseteq \mathbb{N}$:

1. **Zero-filtering invariance and cardinality bounds**:
   removing $0$ from $S$ leaves `subtractionNextFinset`, `subtractionNext`, `subtractionSG`, and
   `subtractionOutcome` unchanged (`subtractionNextFinset_filter_pos`, `subtractionNext_filter_pos`,
   `subtractionSG_filter_pos`, `subtractionOutcome_filter_pos`), while a finite subtraction set
   uniformly bounds both the number of legal options and the Sprague–Grundy value at every heap
   size (`card_subtractionNextFinset_le_of_finset`, `card_subtractionNextFinset_le_ncard`,
   `subtractionSG_le_card`, `subtractionSG_le_ncard`).
2. **Threshold recurrences above $\max S$**:
   when $S$ is a nonempty finite set of positive integers and $u \ge \max S$, every element
   $s \in S$ defines a legal move $u - s < u$, yielding unguarded image formulas for options,
   Sprague–Grundy values, and normal-play outcomes (`subtractionNextFinset_eq_image_sub`,
   `subtractionNext_eq_image_sub`, `subtractionSG_eq_mexGap_image_of_max_le`,
   `subtractionOutcome_eq_P_iff_forall_of_max_le`, `subtractionOutcome_eq_N_iff_exists_of_max_le`).
3. **Ultimate periodicity and explicit window bounds**:
   pigeonhole collision on sliding windows of length $\max S$ proves quantitative preperiod and
   period upper bounds $(|S| + 1)^{\max S}$ for Sprague–Grundy sequences and $2^{\max S}$ for
   outcome sequences (`exists_isEventuallyPeriodicFrom_subtractionSG_le_pow`,
   `minimalEventualPeriod_subtractionSG_le_pow`, `minimalEventualPreperiod_subtractionSG_lt_pow`,
   `exists_isEventuallyPeriodicFrom_subtractionOutcome_le_two_pow`,
   `minimalEventualPeriod_subtractionOutcome_le_two_pow`,
   `minimalEventualPreperiod_subtractionOutcome_lt_two_pow`), and establishes that every finite
   subtraction set $S \subseteq \mathbb{N}$ yields eventually periodic Sprague–Grundy and outcome
   sequences (`isEventuallyPeriodicSeq_subtractionSG_of_finite`,
   `isEventuallyPeriodicSeq_subtractionOutcome_of_finite`).
4. **Concrete take-away witness ($S = \{1, 2, 3\}$) and sharpness examples**:
   closed-form evaluation `subtractionSG ({1, 2, 3} : Set ℕ) u = u % 4`, exact minimal eventual
   period `4` and minimal eventual preperiod `0` for both Sprague–Grundy and outcome sequences,
   alongside sharpness witnesses for the $u \ge \max S$ threshold and the finiteness hypothesis
   `S.Finite`.

## Main declarations

- `Combinatorics.subtractionNextFinset_filter_pos`, `Combinatorics.subtractionNext_filter_pos`,
  `Combinatorics.subtractionSG_filter_pos`, `Combinatorics.subtractionOutcome_eq_ite_subtractionSG`,
  `Combinatorics.subtractionOutcome_filter_pos`
- `Combinatorics.card_subtractionNextFinset_le_of_finset`,
  `Combinatorics.card_subtractionNextFinset_le_ncard`, `Combinatorics.subtractionSG_le_card`,
  `Combinatorics.subtractionSG_le_ncard`
- `Combinatorics.subtractionNextFinset_eq_image_sub`, `Combinatorics.subtractionNext_eq_image_sub`,
  `Combinatorics.subtractionSG_eq_mexGap_image_of_max_le`,
  `Combinatorics.subtractionOutcome_eq_P_iff_forall_of_max_le`,
  `Combinatorics.subtractionOutcome_eq_N_iff_exists_of_max_le`
- `Combinatorics.exists_isEventuallyPeriodicFrom_subtractionSG_le_pow`,
  `Combinatorics.minimalEventualPeriod_subtractionSG_le_pow`,
  `Combinatorics.minimalEventualPreperiod_subtractionSG_lt_pow`,
  `Combinatorics.exists_isEventuallyPeriodicFrom_subtractionOutcome_le_two_pow`,
  `Combinatorics.minimalEventualPeriod_subtractionOutcome_le_two_pow`,
  `Combinatorics.minimalEventualPreperiod_subtractionOutcome_lt_two_pow`,
  `Combinatorics.isEventuallyPeriodicSeq_subtractionSG_of_finite`,
  `Combinatorics.isEventuallyPeriodicSeq_subtractionOutcome_of_finite`
- `Combinatorics.subtractionSG_takeAwayThree`,
  `Combinatorics.subtractionOutcome_takeAwayThree_eq_P_iff`,
  `Combinatorics.minimalEventualPeriod_subtractionSG_takeAwayThree`,
  `Combinatorics.minimalEventualPreperiod_subtractionSG_takeAwayThree`,
  `Combinatorics.minimalEventualPeriod_subtractionOutcome_takeAwayThree`,
  `Combinatorics.minimalEventualPreperiod_subtractionOutcome_takeAwayThree`,
  `Combinatorics.subtractionSG_ne_mexGap_image_zero_takeAwayThree`,
  `Combinatorics.not_isEventuallyPeriodicSeq_subtractionSG_pos_univ`,
  `Combinatorics.isEventuallyPeriodicFrom_subtractionOutcome_pos_univ`
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. Positivity reduction and cardinality bounds -/

section BoundsAndFilterPos

private lemma mexGap_one_le_card (T : Finset ℕ) : Nat.mexGap 1 T ≤ T.card := by
  have hsub : Finset.range (Nat.mexGap 1 T) ⊆ T := fun _ hk ↦
    Nat.mem_of_lt_mexGap_one (Finset.mem_range.mp hk)
  simpa only [Finset.card_range] using Finset.card_le_card hsub

/-- Filtering a subtraction set `S` to its positive elements leaves `subtractionNextFinset`
unchanged at every heap size `u`, since every legal move `v < u` has positive difference
`0 < u - v`. -/
@[simp]
theorem subtractionNextFinset_filter_pos (S : Set ℕ) (u : ℕ) :
    subtractionNextFinset {s ∈ S | 0 < s} u = subtractionNextFinset S u := by
  ext v
  simp only [mem_subtractionNextFinset_iff, Set.mem_sep_iff]
  exact ⟨fun ⟨hvu, hs, _⟩ ↦ ⟨hvu, hs⟩, fun ⟨hvu, hs⟩ ↦ ⟨hvu, hs, Nat.sub_pos_of_lt hvu⟩⟩

/-- Filtering a subtraction set `S` to its positive elements leaves `subtractionNext` unchanged at
every heap size `u`. -/
@[simp]
theorem subtractionNext_filter_pos (S : Set ℕ) (u : ℕ) :
    subtractionNext {s ∈ S | 0 < s} u = subtractionNext S u := by
  rw [← coe_subtractionNextFinset, ← coe_subtractionNextFinset, subtractionNextFinset_filter_pos]

/-- Filtering a subtraction set `S` to its positive elements preserves the Sprague–Grundy function
`subtractionSG`. -/
@[simp]
theorem subtractionSG_filter_pos (S : Set ℕ) :
    subtractionSG {s ∈ S | 0 < s} = subtractionSG S := by
  ext u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [subtractionSG_def, subtractionSG_def, subtractionNextFinset_filter_pos]
    congr 1
    exact Finset.image_congr fun v hv ↦ ih v (mem_subtractionNextFinset_iff.mp hv).1

/-- Explicit reconstruction of `subtractionOutcome S u` from whether `subtractionSG S u = 0`. -/
theorem subtractionOutcome_eq_ite_subtractionSG (S : Set ℕ) (u : ℕ) :
    subtractionOutcome S u = if subtractionSG S u = 0 then .P else .N := by
  split_ifs with h
  · exact subtractionOutcome_eq_P_iff_subtractionSG_eq_zero.mpr h
  · exact subtractionOutcome_eq_N_iff_subtractionSG_ne_zero.mpr h

/-- Filtering a subtraction set `S` to its positive elements preserves the normal-play outcome
sequence `subtractionOutcome`. -/
@[simp]
theorem subtractionOutcome_filter_pos (S : Set ℕ) :
    subtractionOutcome {s ∈ S | 0 < s} = subtractionOutcome S := by
  ext u
  rw [subtractionOutcome_eq_ite_subtractionSG, subtractionOutcome_eq_ite_subtractionSG,
    subtractionSG_filter_pos]

/-- For a finite subtraction set `S : Finset ℕ`, at most `S.card` next positions are reachable in
one move from any heap size `u`. -/
theorem card_subtractionNextFinset_le_of_finset (S : Finset ℕ) (u : ℕ) :
    (subtractionNextFinset (S : Set ℕ) u).card ≤ S.card := by
  have hsub : subtractionNextFinset (S : Set ℕ) u ⊆ S.image (u - ·) := by
    intro v hv
    rw [mem_subtractionNextFinset_iff, Finset.mem_coe] at hv
    exact Finset.mem_image.mpr ⟨u - v, hv.2, Nat.sub_sub_self hv.1.le⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- For a finite subtraction set `S : Set ℕ`, at most `S.ncard` next positions are reachable in one
move from any heap size `u`. -/
theorem card_subtractionNextFinset_le_ncard {S : Set ℕ} (hS : S.Finite) (u : ℕ) :
    (subtractionNextFinset S u).card ≤ S.ncard := by
  rw [Set.ncard_eq_toFinset_card S hS]
  simpa only [hS.coe_toFinset] using card_subtractionNextFinset_le_of_finset hS.toFinset u

/-- For a finite subtraction set `S : Finset ℕ`, the Sprague–Grundy value at any heap size `u` is
bounded above by `S.card`. -/
theorem subtractionSG_le_card (S : Finset ℕ) (u : ℕ) :
    subtractionSG (S : Set ℕ) u ≤ S.card := by
  rw [subtractionSG_def]
  exact (mexGap_one_le_card _).trans
    (Finset.card_image_le.trans (card_subtractionNextFinset_le_of_finset S u))

/-- For a finite subtraction set `S : Set ℕ`, the Sprague–Grundy value at any heap size `u` is
bounded above by `S.ncard`. -/
theorem subtractionSG_le_ncard {S : Set ℕ} (hS : S.Finite) (u : ℕ) :
    subtractionSG S u ≤ S.ncard := by
  rw [Set.ncard_eq_toFinset_card S hS]
  simpa only [hS.coe_toFinset] using subtractionSG_le_card hS.toFinset u

end BoundsAndFilterPos

/-! ### 2. Threshold recurrences for finite positive nonempty subtraction sets -/

section FiniteRecurrences

/-- When `S` is a nonempty finite set of positive integers and `S.max' hne ≤ u`, the finite option
set `subtractionNextFinset (S : Set ℕ) u` equals `S.image (u - ·)`. -/
theorem subtractionNextFinset_eq_image_sub {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s)
    (hne : S.Nonempty) {u : ℕ} (hu : S.max' hne ≤ u) :
    subtractionNextFinset (S : Set ℕ) u = S.image (u - ·) := by
  ext v
  rw [mem_subtractionNextFinset_iff, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨hvu, hmem⟩
    exact ⟨u - v, hmem, Nat.sub_sub_self hvu.le⟩
  · rintro ⟨s, hs, rfl⟩
    have hsu : s ≤ u := (Finset.le_max' S s hs).trans hu
    have hspos : 0 < s := hpos s hs
    exact ⟨by omega, by simpa only [Nat.sub_sub_self hsu] using hs⟩

/-- When `S` is a nonempty finite set of positive integers and `S.max' hne ≤ u`, the option set
`subtractionNext (S : Set ℕ) u` equals `(fun s ↦ u - s) '' (S : Set ℕ)`. -/
theorem subtractionNext_eq_image_sub {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s)
    (hne : S.Nonempty) {u : ℕ} (hu : S.max' hne ≤ u) :
    subtractionNext (S : Set ℕ) u = (fun s ↦ u - s) '' (S : Set ℕ) := by
  rw [← coe_subtractionNextFinset, subtractionNextFinset_eq_image_sub hpos hne hu,
    Finset.coe_image]

/-- Fixed-order minimum-excludant recurrence above `S.max' hne`: for a nonempty finite set `S` of
positive integers and `S.max' hne ≤ u`, `subtractionSG (S : Set ℕ) u` depends only on the shifted
values `subtractionSG (S : Set ℕ) (u - s)` for `s ∈ S`. -/
theorem subtractionSG_eq_mexGap_image_of_max_le {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s)
    (hne : S.Nonempty) {u : ℕ} (hu : S.max' hne ≤ u) :
    subtractionSG (S : Set ℕ) u =
      Nat.mexGap 1 (S.image fun s ↦ subtractionSG (S : Set ℕ) (u - s)) := by
  rw [subtractionSG_def, subtractionNextFinset_eq_image_sub hpos hne hu, Finset.image_image]
  rfl

/-- Fixed-order `.P`-outcome recurrence above `S.max' hne`: for a nonempty finite set `S` of
positive integers and `S.max' hne ≤ u`, heap size `u` is a `.P`-position if and only if `u - s` is
an `.N`-position for every `s ∈ S`. -/
theorem subtractionOutcome_eq_P_iff_forall_of_max_le {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s)
    (hne : S.Nonempty) {u : ℕ} (hu : S.max' hne ≤ u) :
    subtractionOutcome (S : Set ℕ) u = .P ↔
      ∀ s ∈ S, subtractionOutcome (S : Set ℕ) (u - s) = .N := by
  rw [subtractionOutcome_eq_P_iff_forall, subtractionNext_eq_image_sub hpos hne hu]
  simp

/-- Fixed-order `.N`-outcome recurrence above `S.max' hne`: for a nonempty finite set `S` of
positive integers and `S.max' hne ≤ u`, heap size `u` is an `.N`-position if and only if `u - s` is
a `.P`-position for some `s ∈ S`. -/
theorem subtractionOutcome_eq_N_iff_exists_of_max_le {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s)
    (hne : S.Nonempty) {u : ℕ} (hu : S.max' hne ≤ u) :
    subtractionOutcome (S : Set ℕ) u = .N ↔
      ∃ s ∈ S, subtractionOutcome (S : Set ℕ) (u - s) = .P := by
  rw [subtractionOutcome_eq_N_iff_exists, subtractionNext_eq_image_sub hpos hne hu]
  simp

end FiniteRecurrences

/-! ### 3. Ultimate periodicity of finite subtraction games -/

section UltimatePeriodicity

private lemma exists_window_collision {α : Type*} [Fintype α] (f : ℕ → α) (M : ℕ) :
    ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card α ^ M ∧ ∀ i < M, f (a + i) = f (b + i) := by
  classical
  let N : ℕ := Fintype.card α ^ M
  let W : Fin (N + 1) → (Fin M → α) := fun u i ↦ f (u.1 + i.1)
  have hcard : Fintype.card (Fin M → α) < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨x, y, hxy, hW⟩ := Fintype.exists_ne_map_eq_of_card_lt W hcard
  have hval_ne : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨x.1, y.1, hlt, Nat.le_of_lt_succ y.2, fun i hi ↦ ?_⟩
    exact congrFun hW ⟨i, hi⟩
  · refine ⟨y.1, x.1, hgt, Nat.le_of_lt_succ x.2, fun i hi ↦ ?_⟩
    exact (congrFun hW ⟨i, hi⟩).symm

/-- Explicit sliding-window periodicity bound for Sprague–Grundy sequences: for a nonempty finite
set `S` of positive integers, `subtractionSG (S : Set ℕ)` is eventually periodic from some
preperiod `p < (S.card + 1) ^ S.max' hne` with some period `t ≤ (S.card + 1) ^ S.max' hne`. -/
theorem exists_isEventuallyPeriodicFrom_subtractionSG_le_pow {S : Finset ℕ}
    (hpos : ∀ s ∈ S, 0 < s) (hne : S.Nonempty) :
    ∃ p t : ℕ, p < (S.card + 1) ^ S.max' hne ∧ t ≤ (S.card + 1) ^ S.max' hne ∧
      Function.IsEventuallyPeriodicFrom (subtractionSG (S : Set ℕ)) p t := by
  let M : ℕ := S.max' hne
  let K : ℕ := S.card
  let f : ℕ → Fin (K + 1) := fun u ↦
    ⟨subtractionSG (S : Set ℕ) u, Nat.lt_succ_of_le (subtractionSG_le_card S u)⟩
  obtain ⟨a, b, hab, hble, hwin⟩ := exists_window_collision f M
  have hcard_fin : Fintype.card (Fin (K + 1)) = K + 1 := Fintype.card_fin (K + 1)
  rw [hcard_fin] at hble
  have htail : ∀ n : ℕ,
      subtractionSG (S : Set ℕ) (a + n) = subtractionSG (S : Set ℕ) (b + n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases lt_or_ge n M with hlt | hge
      · exact congrArg Fin.val (hwin n hlt)
      · rw [subtractionSG_eq_mexGap_image_of_max_le hpos hne (hge.trans (Nat.le_add_left n a)),
          subtractionSG_eq_mexGap_image_of_max_le hpos hne (hge.trans (Nat.le_add_left n b))]
        congr 1
        refine Finset.image_congr fun s hs ↦ ?_
        have hsn : s ≤ n := (Finset.le_max' S s hs).trans hge
        have hspos : 0 < s := hpos s hs
        rw [Nat.add_sub_assoc hsn a, Nat.add_sub_assoc hsn b]
        exact ih (n - s) (by omega)
  refine ⟨a, b - a, lt_of_lt_of_le hab hble, (Nat.sub_le b a).trans hble, ?_⟩
  rw [Function.isEventuallyPeriodicFrom_iff]
  refine ⟨Nat.sub_pos_of_lt hab, fun i hi ↦ ?_⟩
  have h1 : i + (b - a) = b + (i - a) := by omega
  have h2 : a + (i - a) = i := by omega
  rw [h1, ← htail (i - a), h2]

/-- Quantitative minimal eventual period upper bound `(S.card + 1) ^ S.max' hne` for the
Sprague–Grundy sequence of a nonempty finite set `S` of positive integers. -/
theorem minimalEventualPeriod_subtractionSG_le_pow {S : Finset ℕ}
    (hpos : ∀ s ∈ S, 0 < s) (hne : S.Nonempty) :
    Function.minimalEventualPeriod (subtractionSG (S : Set ℕ)) ≤
      (S.card + 1) ^ S.max' hne := by
  obtain ⟨_, t, _, htle, hper⟩ := exists_isEventuallyPeriodicFrom_subtractionSG_le_pow hpos hne
  exact (Function.minimalEventualPeriod_le hper).trans htle

/-- Quantitative minimal eventual preperiod strict upper bound `(S.card + 1) ^ S.max' hne` for the
Sprague–Grundy sequence of a nonempty finite set `S` of positive integers. -/
theorem minimalEventualPreperiod_subtractionSG_lt_pow {S : Finset ℕ}
    (hpos : ∀ s ∈ S, 0 < s) (hne : S.Nonempty) :
    Function.minimalEventualPreperiod (subtractionSG (S : Set ℕ)) <
      (S.card + 1) ^ S.max' hne := by
  obtain ⟨p, _, hplt, _, hper⟩ := exists_isEventuallyPeriodicFrom_subtractionSG_le_pow hpos hne
  exact lt_of_le_of_lt (Function.minimalEventualPreperiod_le hper) hplt

/-- Explicit sliding-window periodicity bound for normal-play outcome sequences: for a nonempty
finite set `S` of positive integers, `subtractionOutcome (S : Set ℕ)` is eventually periodic from
some preperiod `p < 2 ^ S.max' hne` with some period `t ≤ 2 ^ S.max' hne`. -/
theorem exists_isEventuallyPeriodicFrom_subtractionOutcome_le_two_pow {S : Finset ℕ}
    (hpos : ∀ s ∈ S, 0 < s) (hne : S.Nonempty) :
    ∃ p t : ℕ, p < 2 ^ S.max' hne ∧ t ≤ 2 ^ S.max' hne ∧
      Function.IsEventuallyPeriodicFrom (subtractionOutcome (S : Set ℕ)) p t := by
  let M : ℕ := S.max' hne
  obtain ⟨a, b, hab, hble, hwin⟩ := exists_window_collision (subtractionOutcome (S : Set ℕ)) M
  rw [card_impartialOutcome] at hble
  have htail : ∀ n : ℕ,
      subtractionOutcome (S : Set ℕ) (a + n) = subtractionOutcome (S : Set ℕ) (b + n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases lt_or_ge n M with hlt | hge
      · exact hwin n hlt
      · apply ImpartialOutcome.equivBool.injective
        rw [ImpartialOutcome.equivBool_apply, ImpartialOutcome.equivBool_apply]
        congr 1
        refine propext ?_
        rw [subtractionOutcome_eq_P_iff_forall_of_max_le hpos hne (hge.trans (Nat.le_add_left n a)),
          subtractionOutcome_eq_P_iff_forall_of_max_le hpos hne (hge.trans (Nat.le_add_left n b))]
        refine forall₂_congr fun s hs ↦ ?_
        have hsn : s ≤ n := (Finset.le_max' S s hs).trans hge
        have hspos : 0 < s := hpos s hs
        rw [Nat.add_sub_assoc hsn a, Nat.add_sub_assoc hsn b, ih (n - s) (by omega)]
  refine ⟨a, b - a, lt_of_lt_of_le hab hble, (Nat.sub_le b a).trans hble, ?_⟩
  rw [Function.isEventuallyPeriodicFrom_iff]
  refine ⟨Nat.sub_pos_of_lt hab, fun i hi ↦ ?_⟩
  have h1 : i + (b - a) = b + (i - a) := by omega
  have h2 : a + (i - a) = i := by omega
  rw [h1, ← htail (i - a), h2]

/-- Quantitative minimal eventual period upper bound `2 ^ S.max' hne` for the outcome sequence of a
nonempty finite set `S` of positive integers. -/
theorem minimalEventualPeriod_subtractionOutcome_le_two_pow {S : Finset ℕ}
    (hpos : ∀ s ∈ S, 0 < s) (hne : S.Nonempty) :
    Function.minimalEventualPeriod (subtractionOutcome (S : Set ℕ)) ≤ 2 ^ S.max' hne := by
  obtain ⟨_, t, _, htle, hper⟩ :=
    exists_isEventuallyPeriodicFrom_subtractionOutcome_le_two_pow hpos hne
  exact (Function.minimalEventualPeriod_le hper).trans htle

/-- Quantitative minimal eventual preperiod strict upper bound `2 ^ S.max' hne` for the outcome
sequence of a nonempty finite set `S` of positive integers. -/
theorem minimalEventualPreperiod_subtractionOutcome_lt_two_pow {S : Finset ℕ}
    (hpos : ∀ s ∈ S, 0 < s) (hne : S.Nonempty) :
    Function.minimalEventualPreperiod (subtractionOutcome (S : Set ℕ)) < 2 ^ S.max' hne := by
  obtain ⟨p, _, hplt, _, hper⟩ :=
    exists_isEventuallyPeriodicFrom_subtractionOutcome_le_two_pow hpos hne
  exact lt_of_le_of_lt (Function.minimalEventualPreperiod_le hper) hplt

/-- **Ultimate periodicity of finite subtraction games (Sprague–Grundy sequence)**: for every
finite subtraction set `S : Set ℕ` (possibly empty or containing `0`), the Sprague–Grundy sequence
`subtractionSG S` is eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionSG_of_finite {S : Set ℕ} (hS : S.Finite) :
    Function.IsEventuallyPeriodicSeq (subtractionSG S) := by
  let Spos : Finset ℕ := hS.toFinset.filter fun s ↦ 0 < s
  have hcoe : (Spos : Set ℕ) = {s ∈ S | 0 < s} := by
    ext s
    simp [Spos]
  rw [← subtractionSG_filter_pos S, ← hcoe]
  rcases Spos.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.coe_empty]
    have h0 : subtractionSG (∅ : Set ℕ) = fun _ ↦ 0 := funext subtractionSG_empty
    rw [h0]
    exact Function.IsEventuallyPeriodicFrom.isEventuallyPeriodicSeq
      (p := 0) (t := 1) (Function.isEventuallyPeriodicFrom_iff.mpr ⟨Nat.one_pos, fun _ _ ↦ rfl⟩)
  · have hpos : ∀ s ∈ Spos, 0 < s := fun _ hs ↦ (Finset.mem_filter.mp hs).2
    obtain ⟨_, _, _, _, hper⟩ := exists_isEventuallyPeriodicFrom_subtractionSG_le_pow hpos hne
    exact hper.isEventuallyPeriodicSeq

/-- **Ultimate periodicity of finite subtraction games (outcome sequence)**: for every finite
subtraction set `S : Set ℕ` (possibly empty or containing `0`), the normal-play outcome sequence
`subtractionOutcome S` is eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionOutcome_of_finite {S : Set ℕ} (hS : S.Finite) :
    Function.IsEventuallyPeriodicSeq (subtractionOutcome S) := by
  have heq : subtractionOutcome S =
      (fun g : ℕ ↦ if g = 0 then ImpartialOutcome.P else .N) ∘ subtractionSG S :=
    funext (subtractionOutcome_eq_ite_subtractionSG S)
  rw [heq]
  exact (isEventuallyPeriodicSeq_subtractionSG_of_finite hS).comp _

end UltimatePeriodicity

/-! ### 4. Concrete take-away witness (`S = {1, 2, 3}`) and sharpness examples -/

section TakeAwayAndSharpness

/-- In the classical take-away game with subtraction set `S = {1, 2, 3}`, the Sprague–Grundy value
at heap size `u` is `u % 4`. -/
@[simp, grind =]
theorem subtractionSG_takeAwayThree (u : ℕ) :
    subtractionSG ({1, 2, 3} : Set ℕ) u = u % 4 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [subtractionSG_eq_iff]
    constructor
    · intro v hv
      rw [mem_subtractionNext_iff] at hv
      rcases hv with ⟨hvu, hvmem⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvmem
      rw [ih v hvu]
      omega
    · intro g' hg'
      refine ⟨u - (u % 4 - g'), ?_, ?_⟩
      · rw [mem_subtractionNext_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · rw [ih (u - (u % 4 - g')) (by omega)]
        omega

/-- In the take-away game `S = {1, 2, 3}`, heap size `u` is a `.P`-position if and only if `u` is a
multiple of `4`. -/
theorem subtractionOutcome_takeAwayThree_eq_P_iff (u : ℕ) :
    subtractionOutcome ({1, 2, 3} : Set ℕ) u = .P ↔ u % 4 = 0 := by
  rw [subtractionOutcome_eq_P_iff_subtractionSG_eq_zero, subtractionSG_takeAwayThree]

private lemma isEventuallyPeriodicFrom_subtractionSG_takeAwayThree :
    Function.IsEventuallyPeriodicFrom (subtractionSG ({1, 2, 3} : Set ℕ)) 0 4 := by
  rw [Function.isEventuallyPeriodicFrom_iff]
  refine ⟨by decide, fun i _ ↦ ?_⟩
  simp [subtractionSG_takeAwayThree, Nat.add_mod_right]

/-- The Sprague–Grundy sequence of the take-away game `S = {1, 2, 3}` has minimal eventual period
`4`. -/
theorem minimalEventualPeriod_subtractionSG_takeAwayThree :
    Function.minimalEventualPeriod (subtractionSG ({1, 2, 3} : Set ℕ)) = 4 := by
  have h04 := isEventuallyPeriodicFrom_subtractionSG_takeAwayThree
  have hseq := h04.isEventuallyPeriodicSeq
  have hpos := Function.minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq hseq
  have hle := Function.minimalEventualPeriod_le h04
  obtain ⟨p, hp⟩ := Function.exists_isEventuallyPeriodicFrom_minimalEventualPeriod hseq
  rw [Function.isEventuallyPeriodicFrom_iff] at hp
  have heq := hp.2 (4 * (p + 1)) (by omega)
  rw [subtractionSG_takeAwayThree, subtractionSG_takeAwayThree] at heq
  omega

/-- The Sprague–Grundy sequence of the take-away game `S = {1, 2, 3}` is purely periodic (minimal
eventual preperiod `0`). -/
theorem minimalEventualPreperiod_subtractionSG_takeAwayThree :
    Function.minimalEventualPreperiod (subtractionSG ({1, 2, 3} : Set ℕ)) = 0 :=
  Nat.eq_zero_of_le_zero
    (Function.minimalEventualPreperiod_le isEventuallyPeriodicFrom_subtractionSG_takeAwayThree)

private lemma isEventuallyPeriodicFrom_subtractionOutcome_takeAwayThree :
    Function.IsEventuallyPeriodicFrom (subtractionOutcome ({1, 2, 3} : Set ℕ)) 0 4 := by
  have heq : subtractionOutcome ({1, 2, 3} : Set ℕ) =
      (fun g : ℕ ↦ if g = 0 then ImpartialOutcome.P else .N) ∘
        subtractionSG ({1, 2, 3} : Set ℕ) :=
    funext (subtractionOutcome_eq_ite_subtractionSG _)
  rw [heq]
  exact isEventuallyPeriodicFrom_subtractionSG_takeAwayThree.comp _

/-- The normal-play outcome sequence of the take-away game `S = {1, 2, 3}` has minimal eventual
period `4`. -/
theorem minimalEventualPeriod_subtractionOutcome_takeAwayThree :
    Function.minimalEventualPeriod (subtractionOutcome ({1, 2, 3} : Set ℕ)) = 4 := by
  have h04 := isEventuallyPeriodicFrom_subtractionOutcome_takeAwayThree
  have hseq := h04.isEventuallyPeriodicSeq
  have hpos := Function.minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq hseq
  have hle := Function.minimalEventualPeriod_le h04
  obtain ⟨p, hp⟩ := Function.exists_isEventuallyPeriodicFrom_minimalEventualPeriod hseq
  rw [Function.isEventuallyPeriodicFrom_iff] at hp
  have hiP : subtractionOutcome ({1, 2, 3} : Set ℕ) (4 * (p + 1)) = .P := by
    rw [subtractionOutcome_takeAwayThree_eq_P_iff]
    omega
  have hitP : subtractionOutcome ({1, 2, 3} : Set ℕ)
      (4 * (p + 1) + Function.minimalEventualPeriod (subtractionOutcome ({1, 2, 3} : Set ℕ))) =
      .P := (hp.2 (4 * (p + 1)) (by omega)).trans hiP
  rw [subtractionOutcome_takeAwayThree_eq_P_iff] at hitP
  omega

/-- The normal-play outcome sequence of the take-away game `S = {1, 2, 3}` is purely periodic
(minimal eventual preperiod `0`). -/
theorem minimalEventualPreperiod_subtractionOutcome_takeAwayThree :
    Function.minimalEventualPreperiod (subtractionOutcome ({1, 2, 3} : Set ℕ)) = 0 :=
  Nat.eq_zero_of_le_zero
    (Function.minimalEventualPreperiod_le
      isEventuallyPeriodicFrom_subtractionOutcome_takeAwayThree)

/-- Sharpness witness for the threshold hypothesis `S.max' hne ≤ u` in
`subtractionSG_eq_mexGap_image_of_max_le`: at `u = 0 < 3` for `S = {1, 2, 3}`, truncated `ℕ`
subtraction collapses `0 - s = 0` for all `s ∈ S`, yielding `Nat.mexGap 1 {0} = 1 ≠ 0`. -/
theorem subtractionSG_ne_mexGap_image_zero_takeAwayThree :
    subtractionSG ({1, 2, 3} : Set ℕ) 0 ≠
      Nat.mexGap 1
        (({1, 2, 3} : Finset ℕ).image fun s ↦ subtractionSG ({1, 2, 3} : Set ℕ) (0 - s)) := by
  have himg :
      (({1, 2, 3} : Finset ℕ).image fun s ↦ subtractionSG ({1, 2, 3} : Set ℕ) (0 - s)) = {0} := by
    ext g
    simp
  have hmex : Nat.mexGap 1 ({0} : Finset ℕ) = 1 := by
    rw [Nat.mexGap_one_eq_iff]
    refine ⟨by simp, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    simp [hk0]
  rw [subtractionSG_zero, himg, hmex]
  decide

/-- Sharpness witness for the finiteness hypothesis `S.Finite` in
`isEventuallyPeriodicSeq_subtractionSG_of_finite`: for the infinite positive subtraction set
`{s : ℕ | 0 < s}` (unrestricted Nim), `subtractionSG {s : ℕ | 0 < s}` is the identity `u ↦ u`,
which is not eventually periodic. -/
theorem not_isEventuallyPeriodicSeq_subtractionSG_pos_univ :
    ¬ Function.IsEventuallyPeriodicSeq (subtractionSG {s : ℕ | 0 < s}) := by
  have heq : subtractionSG {s : ℕ | 0 < s} = fun u ↦ u := funext subtractionSG_pos_univ
  rw [heq]
  exact Function.not_isEventuallyPeriodicSeq_id

/-- Contrast with `not_isEventuallyPeriodicSeq_subtractionSG_pos_univ`: for `{s : ℕ | 0 < s}`, the
normal-play outcome sequence `subtractionOutcome {s : ℕ | 0 < s}` is eventually periodic from
preperiod `1` with period `1` (since every heap size `u ≥ 1` has outcome `.N`), demonstrating that
eventual periodicity of `subtractionOutcome S` does not imply eventual periodicity of
`subtractionSG S`. -/
theorem isEventuallyPeriodicFrom_subtractionOutcome_pos_univ :
    Function.IsEventuallyPeriodicFrom (subtractionOutcome {s : ℕ | 0 < s}) 1 1 := by
  rw [Function.isEventuallyPeriodicFrom_iff]
  refine ⟨Nat.one_pos, fun i hi ↦ ?_⟩
  have hN : ∀ u : ℕ, 1 ≤ u → subtractionOutcome {s : ℕ | 0 < s} u = .N := by
    intro u hu
    rw [subtractionOutcome_eq_N_iff_subtractionSG_pos, subtractionSG_pos_univ]
    omega
  rw [hN (i + 1) (by omega), hN i hi]

end TakeAwayAndSharpness

end Combinatorics
