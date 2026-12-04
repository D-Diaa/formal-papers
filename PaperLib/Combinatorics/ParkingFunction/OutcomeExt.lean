module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Data.Fintype.Perm

/-!
# The Sequential Parking Process, Outcome Permutations, and Monotone Parking Functions

This module develops the sequential parking process and outcome permutation of a classical parking
function on `Fin n → Fin n` (zero-indexed: cars `0, …, n - 1` arrive in order, and car `i` prefers
spot `x i` and parks in the smallest unoccupied spot `≥ x i`), together with monotone and antitone
parking functions and their Catalan enumeration.

## Main declarations

* `Combinatorics.parkingSpot`, `Combinatorics.parkingSpot_ge`,
  `Combinatorics.parkingSpot_injective`, `Combinatorics.parkingSpot_min`:
  the spot assigned to each car `i : Fin n` by the sequential parking process, its lower bound
  `x i ≤ parkingSpot x hx i`, injectivity, and minimality (every spot in `[x i, parkingSpot x hx i)`
  is already occupied by an earlier car).
* `Combinatorics.parkingSpotEquiv`, `Combinatorics.parkingSpotEquiv_apply`,
  `Combinatorics.parkingSpotEquiv_eq_of_spec`:
  the parking spot assignment bundled as a permutation `Equiv.Perm (Fin n)` and its uniqueness
  characterization.
* `Combinatorics.parkingOrder`, `Combinatorics.parkingOrder_def`,
  `Combinatorics.parkingOrder_symm_eq_parkingSpotEquiv`,
  `Combinatorics.parkingOrder_parkingSpot`, `Combinatorics.parkingSpot_parkingOrder`,
  `Combinatorics.le_of_parkingOrder`, `Combinatorics.le_symm_parkingOrder`,
  `Combinatorics.parkingOrder_lt_of_between`,
  `Combinatorics.parkingOrder_lt_of_between_symm`,
  `Combinatorics.parkingOrder_eq_iff`, `Combinatorics.parkingOrder_eq_iff_symm`,
  `Combinatorics.isParkingFunction_perm_symm`, `Combinatorics.parkingOrder_perm_symm`:
  the parking outcome (order) permutation `π = (parkingSpotEquiv x hx).symm` (where `π s` is the
  car parked at spot `s`), its complete order-theoretic characterization, and surjectivity onto
  `Equiv.Perm (Fin n)`.
* `Combinatorics.parkingOrder_witness_fin3_a`, `Combinatorics.parkingOrder_witness_fin3_b`,
  `Combinatorics.parkingOrder_witness_fin6`:
  explicit verified outcomes on `![1, 1, 0]`, `![2, 0, 0]`, and `![4, 1, 3, 1, 0, 0]`.
* `Combinatorics.monotoneParkingFunctions`, `Combinatorics.monotoneParkingFunctions_def`,
  `Combinatorics.mem_monotoneParkingFunctions`,
  `Combinatorics.antitoneParkingFunctions`, `Combinatorics.antitoneParkingFunctions_def`,
  `Combinatorics.mem_antitoneParkingFunctions`,
  `Combinatorics.isParkingFunction_iff_le_id_of_monotone`,
  `Combinatorics.isParkingFunction_iff_le_rev_of_antitone`,
  `Combinatorics.monotoneParkingFunctionsEquivAntitone`,
  `Combinatorics.monotoneParkingFunctionsEquivAntitone_apply`,
  `Combinatorics.monotoneParkingFunctionsEquivAntitone_symm_apply`,
  `Combinatorics.card_monotoneParkingFunctions`, `Combinatorics.card_antitoneParkingFunctions`:
  monotone and antitone parking functions, their pointwise characterizations, the reversal
  bijection, and exact Catalan enumeration `|(monotoneParkingFunctions n)| = catalan n` and
  `|(antitoneParkingFunctions n)| = catalan n`.
-/

public section

namespace Combinatorics

/-! ### Sequential parking process and spot assignment -/

private structure ParkingPrefix {n : ℕ} (x : Fin n → Fin n) (k : ℕ) where
  spot : ∀ i : Fin n, i.1 < k → Fin n
  ge : ∀ (i : Fin n) (hi : i.1 < k), x i ≤ spot i hi
  inj : ∀ (i₁ i₂ : Fin n) (h₁ : i₁.1 < k) (h₂ : i₂.1 < k), spot i₁ h₁ = spot i₂ h₂ → i₁ = i₂
  min : ∀ (i : Fin n) (hi : i.1 < k) (s : Fin n),
    x i ≤ s → s < spot i hi → ∃ (i' : Fin n) (hi' : i'.1 < k), i' < i ∧ spot i' hi' = s

private def parkingPrefixOccupied {n : ℕ} {x : Fin n → Fin n} {k : ℕ}
    (P : ParkingPrefix x k) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ i.1 < k).attach.image fun ⟨i, hi⟩ ↦
    P.spot i (Finset.mem_filter.mp hi).2

private theorem mem_parkingPrefixOccupied {n : ℕ} {x : Fin n → Fin n} {k : ℕ}
    (P : ParkingPrefix x k) {s : Fin n} :
    s ∈ parkingPrefixOccupied P ↔ ∃ (i : Fin n) (hi : i.1 < k), P.spot i hi = s := by
  simp only [parkingPrefixOccupied, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]

private theorem card_parkingPrefixOccupied {n : ℕ} {x : Fin n → Fin n} {k : ℕ}
    (hk : k ≤ n) (P : ParkingPrefix x k) : (parkingPrefixOccupied P).card = k := by
  have h1 : (parkingPrefixOccupied P).card =
      ((Finset.univ.filter fun i : Fin n ↦ i.1 < k).attach).card := by
    refine Finset.card_image_of_injective _ ?_
    rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq
    exact Subtype.ext (P.inj i₁ i₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 heq)
  rw [h1, Finset.card_attach]
  trans (Finset.range k).card
  · refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  · exact Finset.card_range k

private theorem exists_unoccupied_ge {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    {k : ℕ} (hk : k < n) (P : ParkingPrefix x k) :
    (Finset.univ.filter fun s : Fin n ↦ x ⟨k, hk⟩ ≤ s ∧ s ∉ parkingPrefixOccupied P).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hall_ge : ∀ s : Fin n, x ⟨k, hk⟩ ≤ s → s ∈ parkingPrefixOccupied P := by
    intro s hs
    by_contra hnot
    have hmem : s ∈ Finset.univ.filter
        (fun s : Fin n ↦ x ⟨k, hk⟩ ≤ s ∧ s ∉ parkingPrefixOccupied P) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, hnot⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty s hmem
  let unocc := Finset.univ.filter fun s : Fin n ↦ s ∉ parkingPrefixOccupied P
  have hunocc_ne : unocc.Nonempty := by
    by_contra hu
    rw [Finset.not_nonempty_iff_eq_empty] at hu
    have hfull : parkingPrefixOccupied P = Finset.univ := by
      ext s
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hmem : s ∈ unocc := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hnot⟩
      rw [hu] at hmem
      exact Finset.notMem_empty s hmem
    have hcard := card_parkingPrefixOccupied (Nat.le_of_lt hk) P
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let b : Fin n := unocc.max' hunocc_ne
  have hb_mem : b ∈ unocc := Finset.max'_mem unocc hunocc_ne
  have hb_unocc : b ∉ parkingPrefixOccupied P := (Finset.mem_filter.mp hb_mem).2
  have hb_lt : b < x ⟨k, hk⟩ := by
    by_contra hge
    exact hb_unocc (hall_ge b (le_of_not_gt hge))
  have hgt_occ : ∀ s : Fin n, b < s → s ∈ parkingPrefixOccupied P := by
    intro s hs
    by_contra hnot
    have hle : s ≤ b := Finset.le_max' unocc s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hnot⟩)
    exact not_lt_of_ge hle hs
  have hcar_gt : ∀ (i : Fin n) (hi : i.1 < k), b < P.spot i hi → b < x i := by
    intro i hi hspot
    by_contra hle
    obtain ⟨i', hi', _, hEq⟩ := P.min i hi b (le_of_not_gt hle) hspot
    exact hb_unocc ((mem_parkingPrefixOccupied P).mpr ⟨i', hi', hEq⟩)
  let A := Finset.univ.filter fun i : Fin n ↦ x i ≤ b
  let B := Finset.univ.filter fun i : Fin n ↦ b < x i
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦
    not_lt_of_ge (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2
  have hAB_le : A.card + B.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (A ∪ B)
  have hA : b.1 + 1 ≤ A.card := isParkingFunction_iff.mp hx b
  let S := Finset.univ.filter fun s : Fin n ↦ b < s
  have hS_card : S.card = n - (b.1 + 1) := by
    trans (Finset.Ico (b.1 + 1) n).card
    · refine Finset.card_bij (fun s _ ↦ s.1)
        (fun s hs ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2, s.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    · rw [Nat.card_Ico]
  let prev : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hprev_lt : ∀ p : {i : Fin n // i ∈ prev}, p.1.1 < k := fun p ↦
    (Finset.mem_filter.mp p.2).2
  let Bprev : Finset (Fin n) :=
    (prev.attach.filter fun p ↦ b < P.spot p.1 (hprev_lt p)).image Subtype.val
  let B' : Finset (Fin n) := insert (⟨k, hk⟩ : Fin n) Bprev
  have hB'_sub : B' ⊆ B := by
    intro i hi
    simp only [B', Bprev, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and, Subtype.exists] at hi
    rcases hi with rfl | ⟨j, hj, hj_gt, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcar_gt j (hprev_lt ⟨j, hj⟩) hj_gt⟩
  have hk_notMem : (⟨k, hk⟩ : Fin n) ∉ Bprev := by
    simp only [Bprev, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists]
    rintro ⟨j, hj, _, hEq⟩
    have hjlt : j.1 < k := hprev_lt ⟨j, hj⟩
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    omega
  have hB'_card : B'.card = 1 + S.card := by
    rw [Finset.card_insert_of_notMem hk_notMem, add_comm]
    congr 1
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij
      (fun p _ ↦ P.spot p.1 (hprev_lt p))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ heq ↦ Subtype.ext (P.inj p₁.1 p₂.1 (hprev_lt p₁) (hprev_lt p₂) heq))
      (fun s hs ↦ ?_)
    have hs_gt : b < s := (Finset.mem_filter.mp hs).2
    obtain ⟨i, hi, hspot⟩ := (mem_parkingPrefixOccupied P).mp (hgt_occ s hs_gt)
    refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_, hspot⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, hspot, hs_gt]
  have hB : 1 + (n - (b.1 + 1)) ≤ B.card := by
    rw [← hS_card, ← hB'_card]
    exact Finset.card_le_card hB'_sub
  have hb_le : b.1 + 1 ≤ n := b.2
  omega

private def parkingPrefixEmpty {n : ℕ} (x : Fin n → Fin n) : ParkingPrefix x 0 where
  spot _ hi := absurd hi (Nat.not_lt_zero _)
  ge _ hi := absurd hi (Nat.not_lt_zero _)
  inj _ _ h₁ := absurd h₁ (Nat.not_lt_zero _)
  min _ hi := absurd hi (Nat.not_lt_zero _)

private def parkingPrefixStep {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    {k : ℕ} (hk : k < n) (P : ParkingPrefix x k) : ParkingPrefix x (k + 1) :=
  let cand := Finset.univ.filter fun s : Fin n ↦ x ⟨k, hk⟩ ≤ s ∧ s ∉ parkingPrefixOccupied P
  let hcand : cand.Nonempty := exists_unoccupied_ge hx hk P
  let sk : Fin n := cand.min' hcand
  have hsk_mem : sk ∈ cand := Finset.min'_mem cand hcand
  have hsk_ge : x ⟨k, hk⟩ ≤ sk := (Finset.mem_filter.mp hsk_mem).2.1
  have hsk_unocc : sk ∉ parkingPrefixOccupied P := (Finset.mem_filter.mp hsk_mem).2.2
  have hsk_min : ∀ s : Fin n, x ⟨k, hk⟩ ≤ s → s < sk → s ∈ parkingPrefixOccupied P := by
    intro s hxs hslt
    by_contra hnot
    have hle : sk ≤ s :=
      Finset.min'_le cand s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs, hnot⟩)
    exact not_lt_of_ge hle hslt
  { spot := fun i hi ↦ if h : i.1 < k then P.spot i h else sk
    ge := fun i hi ↦ by
      by_cases h : i.1 < k
      · simp only [h, dite_true]; exact P.ge i h
      · simp only [h, dite_false]
        have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        exact hsk_ge
    inj := fun i₁ i₂ h₁ h₂ heq ↦ by
      by_cases hlt₁ : i₁.1 < k <;> by_cases hlt₂ : i₂.1 < k
      · simp only [hlt₁, hlt₂, dite_true] at heq
        exact P.inj i₁ i₂ hlt₁ hlt₂ heq
      · simp only [hlt₁, hlt₂, dite_true, dite_false] at heq
        exact absurd ((mem_parkingPrefixOccupied P).mpr ⟨i₁, hlt₁, heq⟩) hsk_unocc
      · simp only [hlt₁, hlt₂, dite_true, dite_false] at heq
        exact absurd ((mem_parkingPrefixOccupied P).mpr ⟨i₂, hlt₂, heq.symm⟩) hsk_unocc
      · exact Fin.ext (by omega)
    min := fun i hi s hxs hslt ↦ by
      by_cases h : i.1 < k
      · simp only [h, dite_true] at hslt
        obtain ⟨i', hi', hlt, hEq⟩ := P.min i h s hxs hslt
        refine ⟨i', Nat.lt_succ_of_lt hi', hlt, ?_⟩
        simp only [hi', dite_true]
        exact hEq
      · simp only [h, dite_false] at hslt
        have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        obtain ⟨i', hi', hEq⟩ := (mem_parkingPrefixOccupied P).mp (hsk_min s hxs hslt)
        refine ⟨i', Nat.lt_succ_of_lt hi', hi', ?_⟩
        simp only [hi', dite_true]
        exact hEq }

private def parkingPrefixBuild {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    ∀ k : ℕ, k ≤ n → ParkingPrefix x k
  | 0, _ => parkingPrefixEmpty x
  | k + 1, hk => parkingPrefixStep hx (Nat.lt_of_succ_le hk)
      (parkingPrefixBuild x hx k (Nat.le_of_succ_le hk))

/-- The parking spot assigned to car `i : Fin n` under the sequential parking process for a
parking function `x : Fin n → Fin n`: cars `0, …, n - 1` arrive in order, and car `i` parks in the
smallest unoccupied spot `≥ x i`. -/
def parkingSpot {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (i : Fin n) : Fin n :=
  (parkingPrefixBuild x hx n le_rfl).spot i i.2

/-- Every car parks at or after its preferred spot: `x i ≤ parkingSpot x hx i`. -/
theorem parkingSpot_ge {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (i : Fin n) :
    x i ≤ parkingSpot x hx i :=
  (parkingPrefixBuild x hx n le_rfl).ge i i.2

/-- Distinct cars park in distinct spots: `parkingSpot x hx` is injective. -/
theorem parkingSpot_injective {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Function.Injective (parkingSpot x hx) :=
  fun i₁ i₂ h ↦ (parkingPrefixBuild x hx n le_rfl).inj i₁ i₂ i₁.2 i₂.2 h

/-- Minimality of the assigned parking spot: every spot strictly between car `i`'s preferred spot
`x i` and its final spot `parkingSpot x hx i` is already occupied by some earlier car `i' < i`. -/
theorem parkingSpot_min {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    {i s : Fin n} (hxs : x i ≤ s) (hslt : s < parkingSpot x hx i) :
    ∃ i' < i, parkingSpot x hx i' = s := by
  obtain ⟨i', _, hlt, hEq⟩ := (parkingPrefixBuild x hx n le_rfl).min i i.2 s hxs hslt
  exact ⟨i', hlt, hEq⟩

/-- The sequential parking spot assignment bundled as a permutation `Equiv.Perm (Fin n)`, sending
each car `i` to the spot `parkingSpot x hx i` where it parks. -/
noncomputable def parkingSpotEquiv {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (parkingSpot x hx)
    ((Finite.injective_iff_bijective (f := parkingSpot x hx)).mp (parkingSpot_injective x hx))

/-- Definitional evaluation of `Combinatorics.parkingSpotEquiv`. -/
@[simp, grind =]
theorem parkingSpotEquiv_apply {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (i : Fin n) :
    parkingSpotEquiv x hx i = parkingSpot x hx i := by
  rfl

/-- Uniqueness of the sequential parking spot permutation: any permutation `σ` of `Fin n` such that
every car `i` satisfies `x i ≤ σ i` and every spot in `[x i, σ i)` is occupied by an earlier car
must equal `parkingSpotEquiv x hx`. -/
theorem parkingSpotEquiv_eq_of_spec {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (σ : Equiv.Perm (Fin n)) (hge : ∀ i : Fin n, x i ≤ σ i)
    (hmin : ∀ i s : Fin n, x i ≤ s → s < σ i → ∃ i' < i, σ i' = s) :
    σ = parkingSpotEquiv x hx := by
  have hall : ∀ k (hk : k < n), σ ⟨k, hk⟩ = parkingSpot x hx ⟨k, hk⟩ := fun k ↦ by
    refine Nat.strong_induction_on k fun k ih hk ↦ ?_
    have hprev : ∀ j : Fin n, j < ⟨k, hk⟩ → σ j = parkingSpot x hx j := fun j hj ↦ by
      simpa [Fin.eta] using ih j.1 hj j.2
    apply le_antisymm
    · by_contra hgt
      obtain ⟨i', hi', hEq⟩ := hmin ⟨k, hk⟩ (parkingSpot x hx ⟨k, hk⟩)
        (parkingSpot_ge x hx ⟨k, hk⟩) (lt_of_not_ge hgt)
      rw [hprev i' hi'] at hEq
      exact ne_of_lt hi' (parkingSpot_injective x hx hEq)
    · by_contra hgt
      obtain ⟨i', hi', hEq⟩ := parkingSpot_min x hx (hge ⟨k, hk⟩) (lt_of_not_ge hgt)
      rw [← hprev i' hi'] at hEq
      exact ne_of_lt hi' (σ.injective hEq)
  ext i
  rw [parkingSpotEquiv_apply]
  exact congrArg Fin.val (hall i.1 i.2)

/-! ### Parking outcome (order) permutation -/

/-- The *parking outcome (order) permutation* of a parking function `x : Fin n → Fin n`:
`parkingOrder x hx s` is the car parked in spot `s`, i.e., `(parkingSpotEquiv x hx).symm`. -/
noncomputable def parkingOrder {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Equiv.Perm (Fin n) :=
  (parkingSpotEquiv x hx).symm

/-- Definitional unfolding of `Combinatorics.parkingOrder`. -/
theorem parkingOrder_def {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    parkingOrder x hx = (parkingSpotEquiv x hx).symm := by
  rfl

/-- The inverse of `Combinatorics.parkingOrder x hx` is `Combinatorics.parkingSpotEquiv x hx`. -/
@[simp, grind =]
theorem parkingOrder_symm_eq_parkingSpotEquiv {n : ℕ} (x : Fin n → Fin n)
    (hx : IsParkingFunction x) :
    (parkingOrder x hx).symm = parkingSpotEquiv x hx :=
  Equiv.symm_symm _

/-- Applying `Combinatorics.parkingOrder` to a car's assigned spot recovers the car. -/
@[simp, grind =]
theorem parkingOrder_parkingSpot {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (i : Fin n) :
    parkingOrder x hx (parkingSpot x hx i) = i :=
  (parkingSpotEquiv x hx).symm_apply_apply i

/-- Applying `Combinatorics.parkingSpot` to the car occupying spot `s` recovers spot `s`. -/
@[simp, grind =]
theorem parkingSpot_parkingOrder {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (s : Fin n) :
    parkingSpot x hx (parkingOrder x hx s) = s :=
  (parkingSpotEquiv x hx).apply_symm_apply s

/-- The car occupying spot `s` prefers a spot `≤ s`. -/
theorem le_of_parkingOrder {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (s : Fin n) :
    x (parkingOrder x hx s) ≤ s := by
  simpa only [parkingSpot_parkingOrder] using parkingSpot_ge x hx (parkingOrder x hx s)

/-- Every car `k` parks in spot `(parkingOrder x hx).symm k ≥ x k`. -/
theorem le_symm_parkingOrder {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (k : Fin n) :
    x k ≤ (parkingOrder x hx).symm k :=
  parkingSpot_ge x hx k

/-- Any spot `t` strictly between `x (parkingOrder x hx s)` and `s` is occupied by an earlier car
than `parkingOrder x hx s`. -/
theorem parkingOrder_lt_of_between {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    {s t : Fin n} (hxt : x (parkingOrder x hx s) ≤ t) (hts : t < s) :
    parkingOrder x hx t < parkingOrder x hx s := by
  have hlt : t < parkingSpot x hx (parkingOrder x hx s) := by
    rwa [parkingSpot_parkingOrder]
  obtain ⟨i', hi', hEq⟩ := parkingSpot_min x hx hxt hlt
  have hi'_eq : i' = parkingOrder x hx t := by
    rw [← hEq, parkingOrder_parkingSpot]
  rwa [← hi'_eq]

/-- Symmetric form of `Combinatorics.parkingOrder_lt_of_between`: any spot `t` with
`x k ≤ t < (parkingOrder x hx).symm k` is occupied by a car `< k`. -/
theorem parkingOrder_lt_of_between_symm {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    {k t : Fin n} (hxt : x k ≤ t) (hts : t < (parkingOrder x hx).symm k) :
    parkingOrder x hx t < k := by
  have h := parkingOrder_lt_of_between x hx (s := (parkingOrder x hx).symm k) (t := t)
  simpa only [Equiv.apply_symm_apply] using h (by simpa only [Equiv.apply_symm_apply] using hxt) hts

/-- **Characterization of the parking outcome (order) permutation**: a permutation
`π : Equiv.Perm (Fin n)` equals `parkingOrder x hx` if and only if `x (π s) ≤ s` for all spots `s`
and every spot `t` with `x (π s) ≤ t < s` satisfies `π t < π s`. -/
theorem parkingOrder_eq_iff {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (π : Equiv.Perm (Fin n)) :
    parkingOrder x hx = π ↔
      (∀ s : Fin n, x (π s) ≤ s) ∧
        ∀ s t : Fin n, x (π s) ≤ t → t < s → π t < π s := by
  constructor
  · rintro rfl
    exact ⟨le_of_parkingOrder x hx, fun _ _ hxt hts ↦ parkingOrder_lt_of_between x hx hxt hts⟩
  · rintro ⟨hge, hlt⟩
    have hσ : π.symm = parkingSpotEquiv x hx := by
      refine parkingSpotEquiv_eq_of_spec x hx π.symm (fun i ↦ ?_) (fun i s hxs hslt ↦ ?_)
      · simpa only [Equiv.apply_symm_apply] using hge (π.symm i)
      · refine ⟨π s, ?_, π.symm_apply_apply s⟩
        simpa only [Equiv.apply_symm_apply] using
          hlt (π.symm i) s (by simpa only [Equiv.apply_symm_apply] using hxs) hslt
    rw [parkingOrder_def, ← hσ, Equiv.symm_symm]

/-- Equivalent car-indexed characterization of `Combinatorics.parkingOrder`:
`parkingOrder x hx = π` if and only if `x k ≤ π.symm k` for every car `k` and every spot `t` with
`x k ≤ t < π.symm k` satisfies `π t < k`. -/
theorem parkingOrder_eq_iff_symm {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (π : Equiv.Perm (Fin n)) :
    parkingOrder x hx = π ↔
      (∀ k : Fin n, x k ≤ π.symm k) ∧
        ∀ k t : Fin n, x k ≤ t → t < π.symm k → π t < k := by
  rw [parkingOrder_eq_iff]
  constructor
  · rintro ⟨hge, hlt⟩
    refine ⟨fun k ↦ by simpa only [Equiv.apply_symm_apply] using hge (π.symm k),
      fun k t hxt hts ↦ ?_⟩
    simpa only [Equiv.apply_symm_apply] using
      hlt (π.symm k) t (by simpa only [Equiv.apply_symm_apply] using hxt) hts
  · rintro ⟨hge, hlt⟩
    refine ⟨fun s ↦ by simpa only [Equiv.symm_apply_apply] using hge (π s),
      fun s t hxt hts ↦ hlt (π s) t hxt (by simpa only [Equiv.symm_apply_apply] using hts)⟩

/-- Every permutation inverse `fun k ↦ π.symm k` is a parking function. -/
theorem isParkingFunction_perm_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsParkingFunction (fun k : Fin n ↦ π.symm k) :=
  (isParkingFunction_iff_exists_perm_le _).mpr ⟨π, fun i ↦ by simp⟩

/-- **Surjectivity of the parking outcome (order) map**: for every permutation
`π : Equiv.Perm (Fin n)`, the preference vector `fun k ↦ π.symm k` has parking order `π`. -/
@[simp, grind =]
theorem parkingOrder_perm_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    parkingOrder (fun k : Fin n ↦ π.symm k) (isParkingFunction_perm_symm π) = π := by
  rw [parkingOrder_eq_iff]
  refine ⟨fun s ↦ by simp, fun s t hxt hts ↦ ?_⟩
  simp only [Equiv.symm_apply_apply] at hxt
  exact absurd hts (not_lt_of_ge hxt)

/-! ### Concrete outcome witnesses -/

/-- Concrete witness on `Fin 3`: `![1, 1, 0]` is a parking function whose outcome sends
`0 ↦ 2, 1 ↦ 0, 2 ↦ 1` (1-indexed `312`). -/
theorem parkingOrder_witness_fin3_a :
    ∃ hx : IsParkingFunction (![1, 1, 0] : Fin 3 → Fin 3),
      ∀ s : Fin 3,
        parkingOrder (![1, 1, 0] : Fin 3 → Fin 3) hx s =
          (![2, 0, 1] : Fin 3 → Fin 3) s := by
  have hx : IsParkingFunction (![1, 1, 0] : Fin 3 → Fin 3) := by decide
  let π : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨hx, fun s ↦ ?_⟩
  have hEq : parkingOrder (![1, 1, 0] : Fin 3 → Fin 3) hx = π := by
    rw [parkingOrder_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [hEq]
  rfl

/-- Concrete witness on `Fin 3`: `![2, 0, 0]` is a parking function whose outcome sends
`0 ↦ 1, 1 ↦ 2, 2 ↦ 0` (1-indexed `231`). -/
theorem parkingOrder_witness_fin3_b :
    ∃ hx : IsParkingFunction (![2, 0, 0] : Fin 3 → Fin 3),
      ∀ s : Fin 3,
        parkingOrder (![2, 0, 0] : Fin 3 → Fin 3) hx s =
          (![1, 2, 0] : Fin 3 → Fin 3) s := by
  have hx : IsParkingFunction (![2, 0, 0] : Fin 3 → Fin 3) := by decide
  let π : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨hx, fun s ↦ ?_⟩
  have hEq : parkingOrder (![2, 0, 0] : Fin 3 → Fin 3) hx = π := by
    rw [parkingOrder_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [hEq]
  rfl

/-- Concrete witness on `Fin 6`: `![4, 1, 3, 1, 0, 0]` is a parking function whose outcome sends
`0 ↦ 4, 1 ↦ 1, 2 ↦ 3, 3 ↦ 2, 4 ↦ 0, 5 ↦ 5` (1-indexed `524316`). -/
theorem parkingOrder_witness_fin6 :
    ∃ hx : IsParkingFunction (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6),
      ∀ s : Fin 6,
        parkingOrder (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6) hx s =
          (![4, 1, 3, 2, 0, 5] : Fin 6 → Fin 6) s := by
  have hx : IsParkingFunction (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6) := by decide
  let π : Equiv.Perm (Fin 6) :=
    { toFun := ![4, 1, 3, 2, 0, 5]
      invFun := ![4, 1, 3, 2, 0, 5]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨hx, fun s ↦ ?_⟩
  have hEq : parkingOrder (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6) hx = π := by
    rw [parkingOrder_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [hEq]
  rfl

/-! ### Monotone and antitone parking functions and Catalan enumeration -/

/-- The finset of weakly increasing (monotone) parking functions of length `n`. -/
def monotoneParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter Monotone

/-- Definitional unfolding of `Combinatorics.monotoneParkingFunctions`. -/
theorem monotoneParkingFunctions_def (n : ℕ) :
    monotoneParkingFunctions n = (parkingFunctions n).filter Monotone := by
  rfl

/-- Membership characterization for `Combinatorics.monotoneParkingFunctions`. -/
@[simp, grind =]
theorem mem_monotoneParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ monotoneParkingFunctions n ↔ IsParkingFunction x ∧ Monotone x := by
  simp [monotoneParkingFunctions_def]

/-- The finset of weakly decreasing (antitone) parking functions of length `n`. -/
def antitoneParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter Antitone

/-- Definitional unfolding of `Combinatorics.antitoneParkingFunctions`. -/
theorem antitoneParkingFunctions_def (n : ℕ) :
    antitoneParkingFunctions n = (parkingFunctions n).filter Antitone := by
  rfl

/-- Membership characterization for `Combinatorics.antitoneParkingFunctions`. -/
@[simp, grind =]
theorem mem_antitoneParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ antitoneParkingFunctions n ↔ IsParkingFunction x ∧ Antitone x := by
  simp [antitoneParkingFunctions_def]

/-- A weakly increasing vector `x : Fin n → Fin n` is a parking function if and only if `x i ≤ i`
for every `i : Fin n`. -/
theorem isParkingFunction_iff_le_id_of_monotone {n : ℕ} {x : Fin n → Fin n} (hm : Monotone x) :
    IsParkingFunction x ↔ ∀ i : Fin n, x i ≤ i := by
  constructor
  · intro hx i
    by_contra hgt
    have hlt : i < x i := lt_of_not_ge hgt
    have hsub : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      exact not_lt_of_ge ((hm (le_of_not_gt hge)).trans hk) hlt
    have hcard := (isParkingFunction_iff.mp hx i).trans (Finset.card_le_card hsub)
    have hlt_card : (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.1 := by
      rw [← Finset.card_range i.1]
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hlt_card] at hcard
    omega
  · intro h
    exact (isParkingFunction_iff_exists_perm_le x).mpr ⟨Equiv.refl _, h⟩

/-- A weakly decreasing vector `x : Fin n → Fin n` is a parking function if and only if
`x i ≤ i.rev` for every `i : Fin n`. -/
theorem isParkingFunction_iff_le_rev_of_antitone {n : ℕ} {x : Fin n → Fin n} (ha : Antitone x) :
    IsParkingFunction x ↔ ∀ i : Fin n, x i ≤ i.rev := by
  have hmono : Monotone (x ∘ Fin.revPerm) := fun i j hij ↦
    ha (Fin.rev_le_rev.mpr hij)
  rw [← isParkingFunction_comp_equiv x Fin.revPerm,
    isParkingFunction_iff_le_id_of_monotone hmono]
  constructor
  · intro h i
    simpa [Function.comp_apply, Fin.revPerm] using h i.rev
  · intro h i
    simpa [Function.comp_apply, Fin.revPerm] using h i.rev

/-- Reversal bijection `x ↦ x ∘ Fin.revPerm` between monotone and antitone parking functions of
length `n`. -/
def monotoneParkingFunctionsEquivAntitone (n : ℕ) :
    {x // x ∈ monotoneParkingFunctions n} ≃ {x // x ∈ antitoneParkingFunctions n} where
  toFun x := ⟨x.1 ∘ Fin.revPerm, by
    have hx := mem_monotoneParkingFunctions.mp x.2
    refine mem_antitoneParkingFunctions.mpr
      ⟨(isParkingFunction_comp_equiv x.1 Fin.revPerm).mpr hx.1,
        fun i j hij ↦ hx.2 (Fin.rev_le_rev.mpr hij)⟩⟩
  invFun y := ⟨y.1 ∘ Fin.revPerm, by
    have hy := mem_antitoneParkingFunctions.mp y.2
    refine mem_monotoneParkingFunctions.mpr
      ⟨(isParkingFunction_comp_equiv y.1 Fin.revPerm).mpr hy.1,
        fun i j hij ↦ hy.2 (Fin.rev_le_rev.mpr hij)⟩⟩
  left_inv x := by
    ext i
    simp [Function.comp_apply, Fin.revPerm]
  right_inv y := by
    ext i
    simp [Function.comp_apply, Fin.revPerm]

/-- Forward evaluation of `Combinatorics.monotoneParkingFunctionsEquivAntitone`. -/
@[simp, grind =]
theorem monotoneParkingFunctionsEquivAntitone_apply (n : ℕ)
    (x : {x // x ∈ monotoneParkingFunctions n}) :
    (monotoneParkingFunctionsEquivAntitone n x).1 = x.1 ∘ Fin.revPerm := by
  rfl

/-- Inverse evaluation of `Combinatorics.monotoneParkingFunctionsEquivAntitone`. -/
@[simp, grind =]
theorem monotoneParkingFunctionsEquivAntitone_symm_apply (n : ℕ)
    (y : {x // x ∈ antitoneParkingFunctions n}) :
    ((monotoneParkingFunctionsEquivAntitone n).symm y).1 = y.1 ∘ Fin.revPerm := by
  rfl

private def monoPFMaxFixed {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    Fin (n + 1) :=
  (Finset.univ.filter fun i : Fin (n + 1) ↦ x.1 i = i).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
      le_antisymm
        ((isParkingFunction_iff_le_id_of_monotone (mem_monotoneParkingFunctions.mp x.2).2).mp
          (mem_monotoneParkingFunctions.mp x.2).1 0)
        (Fin.zero_le _)⟩⟩

private theorem monoPFMaxFixed_spec {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    x.1 (monoPFMaxFixed x) = monoPFMaxFixed x ∧
      ∀ j : Fin (n + 1), monoPFMaxFixed x < j → x.1 j < j := by
  have hx := mem_monotoneParkingFunctions.mp x.2
  have hle := (isParkingFunction_iff_le_id_of_monotone hx.2).mp hx.1
  let fixed := Finset.univ.filter fun i : Fin (n + 1) ↦ x.1 i = i
  have hne : fixed.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ 0, le_antisymm (hle 0) (Fin.zero_le _)⟩⟩
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem fixed hne)).2, fun j hj ↦ ?_⟩
  exact lt_of_le_of_ne (hle j) fun heq ↦
    not_lt_of_ge (Finset.le_max' fixed j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)) hj

private theorem monoPFMaxFixed_eq {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)})
    (k : Fin (n + 1)) (hk : x.1 k = k) (hgt : ∀ j : Fin (n + 1), k < j → x.1 j ≠ j) :
    monoPFMaxFixed x = k := by
  let fixed := Finset.univ.filter fun i : Fin (n + 1) ↦ x.1 i = i
  have hne : fixed.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  apply le_antisymm
  · refine Finset.max'_le fixed hne k fun j hj ↦ ?_
    by_contra hlt
    exact hgt j (lt_of_not_ge hlt) (Finset.mem_filter.mp hj).2
  · exact Finset.le_max' fixed k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

private def monoPFGlue {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.1 → Fin k.1) (v : Fin (n - k.1) → Fin (n - k.1)) :
    Fin (n + 1) → Fin (n + 1) := fun i ↦
  if hlt : i.1 < k.1 then
    ⟨(u ⟨i.1, hlt⟩).1, (u ⟨i.1, hlt⟩).2.trans k.2⟩
  else if heq : i.1 = k.1 then
    k
  else
    ⟨k.1 + (v ⟨i.1 - (k.1 + 1), by omega⟩).1, by
      have := (v ⟨i.1 - (k.1 + 1), by omega⟩).2
      omega⟩

private theorem monoPFGlue_of_lt {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.1 → Fin k.1) (v : Fin (n - k.1) → Fin (n - k.1))
    {i : Fin (n + 1)} (hi : i.1 < k.1) :
    (monoPFGlue k u v i).1 = (u ⟨i.1, hi⟩).1 := by
  simp only [monoPFGlue, hi, dite_true]

private theorem monoPFGlue_self {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.1 → Fin k.1) (v : Fin (n - k.1) → Fin (n - k.1)) :
    monoPFGlue k u v k = k := by
  simp only [monoPFGlue, lt_irrefl, dite_false, dite_true]

private theorem monoPFGlue_of_gt {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.1 → Fin k.1) (v : Fin (n - k.1) → Fin (n - k.1))
    {i : Fin (n + 1)} (hi : k.1 < i.1) :
    (monoPFGlue k u v i).1 = k.1 + (v ⟨i.1 - (k.1 + 1), by omega⟩).1 := by
  have h1 : ¬ i.1 < k.1 := not_lt_of_gt hi
  have h2 : i.1 ≠ k.1 := ne_of_gt hi
  simp only [monoPFGlue, h1, h2, dite_false]

private theorem monoPFGlue_mem {n : ℕ} (k : Fin (n + 1))
    {u : Fin k.1 → Fin k.1} (hu_mem : u ∈ monotoneParkingFunctions k.1)
    {v : Fin (n - k.1) → Fin (n - k.1)} (hv_mem : v ∈ monotoneParkingFunctions (n - k.1)) :
    monoPFGlue k u v ∈ monotoneParkingFunctions (n + 1) := by
  have hu : IsParkingFunction u ∧ Monotone u := mem_monotoneParkingFunctions.mp hu_mem
  have hv : IsParkingFunction v ∧ Monotone v := mem_monotoneParkingFunctions.mp hv_mem
  have hu_le : ∀ i : Fin k.1, u i ≤ i := (isParkingFunction_iff_le_id_of_monotone hu.2).mp hu.1
  have hv_le : ∀ r : Fin (n - k.1), v r ≤ r :=
    (isParkingFunction_iff_le_id_of_monotone hv.2).mp hv.1
  have hx_mono : Monotone (monoPFGlue k u v) := fun i j hij ↦ by
    rcases lt_trichotomy i.1 k.1 with hi_lt | hi_eq | hi_gt <;>
      rcases lt_trichotomy j.1 k.1 with hj_lt | hj_eq | hj_gt
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt, monoPFGlue_of_lt k u v hj_lt]
      exact hu.2 (show (⟨i.1, hi_lt⟩ : Fin k.1) ≤ ⟨j.1, hj_lt⟩ from hij)
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt, show j = k from Fin.ext hj_eq,
        monoPFGlue_self]
      exact Nat.le_of_lt (u ⟨i.1, hi_lt⟩).2
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt, monoPFGlue_of_gt k u v hj_gt]
      exact le_trans (Nat.le_of_lt (u ⟨i.1, hi_lt⟩).2) (Nat.le_add_right _ _)
    · have hij' : i.1 ≤ j.1 := hij
      omega
    · rw [show i = k from Fin.ext hi_eq, show j = k from Fin.ext hj_eq]
    · rw [show i = k from Fin.ext hi_eq, monoPFGlue_self, Fin.le_def,
        monoPFGlue_of_gt k u v hj_gt]
      exact Nat.le_add_right _ _
    · have hij' : i.1 ≤ j.1 := hij
      omega
    · have hij' : i.1 ≤ j.1 := hij
      omega
    · rw [Fin.le_def, monoPFGlue_of_gt k u v hi_gt, monoPFGlue_of_gt k u v hj_gt]
      have hsub : (⟨i.1 - (k.1 + 1), by omega⟩ : Fin (n - k.1)) ≤
          ⟨j.1 - (k.1 + 1), by omega⟩ := by
        have hij' : i.1 ≤ j.1 := hij
        simp only [Fin.le_def]; omega
      exact Nat.add_le_add_left (hv.2 hsub) k.1
  have hx_le : ∀ i : Fin (n + 1), monoPFGlue k u v i ≤ i := fun i ↦ by
    rcases lt_trichotomy i.1 k.1 with hi_lt | hi_eq | hi_gt
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt]
      exact hu_le ⟨i.1, hi_lt⟩
    · rw [show i = k from Fin.ext hi_eq, monoPFGlue_self]
    · rw [Fin.le_def, monoPFGlue_of_gt k u v hi_gt]
      have hvr : (v ⟨i.1 - (k.1 + 1), by omega⟩).1 ≤ i.1 - (k.1 + 1) :=
        hv_le ⟨i.1 - (k.1 + 1), by omega⟩
      omega
  exact mem_monotoneParkingFunctions.mpr
    ⟨(isParkingFunction_iff_le_id_of_monotone hx_mono).mpr hx_le, hx_mono⟩

private def monoPFLeft {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    {u // u ∈ monotoneParkingFunctions (monoPFMaxFixed x).1} :=
  let hx := mem_monotoneParkingFunctions.mp x.2
  let hle := (isParkingFunction_iff_le_id_of_monotone hx.2).mp hx.1
  let k := monoPFMaxFixed x
  let u : Fin k.1 → Fin k.1 := fun i ↦
    ⟨(x.1 ⟨i.1, i.2.trans k.2⟩).1, lt_of_le_of_lt (hle ⟨i.1, i.2.trans k.2⟩) i.2⟩
  have hu_mono : Monotone u := fun i₁ i₂ h ↦ by
    rw [Fin.le_def]
    exact hx.2 (Fin.le_def.mpr h)
  ⟨u, mem_monotoneParkingFunctions.mpr
    ⟨(isParkingFunction_iff_le_id_of_monotone hu_mono).mpr
      fun i ↦ hle ⟨i.1, i.2.trans k.2⟩, hu_mono⟩⟩

private def monoPFRight {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    {v // v ∈ monotoneParkingFunctions (n - (monoPFMaxFixed x).1)} :=
  let hx := mem_monotoneParkingFunctions.mp x.2
  let k := monoPFMaxFixed x
  let hk_max := (monoPFMaxFixed_spec x).2
  let v : Fin (n - k.1) → Fin (n - k.1) := fun r ↦
    ⟨(x.1 ⟨k.1 + 1 + r.1, by omega⟩).1 - k.1, by
      have hlt := hk_max ⟨k.1 + 1 + r.1, by omega⟩ (show k < ⟨k.1 + 1 + r.1, by omega⟩ by
        simp only [Fin.lt_def]; omega)
      have hval : (x.1 ⟨k.1 + 1 + r.1, by omega⟩).1 < k.1 + 1 + r.1 := hlt
      omega⟩
  have hv_mono : Monotone v := fun r₁ r₂ h ↦ by
    have h1 : (⟨k.1 + 1 + r₁.1, by omega⟩ : Fin (n + 1)) ≤ ⟨k.1 + 1 + r₂.1, by omega⟩ := by
      simp only [Fin.le_def]; omega
    exact Nat.sub_le_sub_right (hx.2 h1) k.1
  ⟨v, mem_monotoneParkingFunctions.mpr
    ⟨(isParkingFunction_iff_le_id_of_monotone hv_mono).mpr fun r ↦ by
      have hlt := hk_max ⟨k.1 + 1 + r.1, by omega⟩ (show k < ⟨k.1 + 1 + r.1, by omega⟩ by
        simp only [Fin.lt_def]; omega)
      have hval : (x.1 ⟨k.1 + 1 + r.1, by omega⟩).1 < k.1 + 1 + r.1 := hlt
      change (x.1 ⟨k.1 + 1 + r.1, by omega⟩).1 - k.1 ≤ r.1
      omega, hv_mono⟩⟩

private theorem monoPFRight_val {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)})
    (r : Fin (n - (monoPFMaxFixed x).1)) :
    ((monoPFRight x).1 r).1 =
      (x.1 ⟨(monoPFMaxFixed x).1 + 1 + r.1, by omega⟩).1 - (monoPFMaxFixed x).1 :=
  rfl

private def monoPFDecomp (n : ℕ) :
    {x // x ∈ monotoneParkingFunctions (n + 1)} ≃
      Σ k : Fin (n + 1),
        {u // u ∈ monotoneParkingFunctions k.1} ×
          {v // v ∈ monotoneParkingFunctions (n - k.1)} where
  toFun x := ⟨monoPFMaxFixed x, monoPFLeft x, monoPFRight x⟩
  invFun p := ⟨monoPFGlue p.1 p.2.1.1 p.2.2.1, monoPFGlue_mem p.1 p.2.1.2 p.2.2.2⟩
  left_inv x := by
    have hx : IsParkingFunction x.1 ∧ Monotone x.1 := mem_monotoneParkingFunctions.mp x.2
    have hk_eq : x.1 (monoPFMaxFixed x) = monoPFMaxFixed x := (monoPFMaxFixed_spec x).1
    apply Subtype.ext
    funext i
    rcases lt_trichotomy i.1 (monoPFMaxFixed x).1 with hi_lt | hi_eq | hi_gt
    · ext
      exact monoPFGlue_of_lt (monoPFMaxFixed x) _ _ hi_lt
    · have hi : i = monoPFMaxFixed x := Fin.ext hi_eq
      subst hi
      exact (monoPFGlue_self _ _ _).trans hk_eq.symm
    · ext
      rw [monoPFGlue_of_gt (monoPFMaxFixed x) _ _ hi_gt, monoPFRight_val]
      have hk_le_i : monoPFMaxFixed x ≤ i := by simp only [Fin.le_def]; omega
      have hk_le_xi : (monoPFMaxFixed x).1 ≤ (x.1 i).1 := by
        have h := hx.2 hk_le_i
        rwa [hk_eq, Fin.le_def] at h
      have hidx : (⟨(monoPFMaxFixed x).1 + 1 + (i.1 - ((monoPFMaxFixed x).1 + 1)), by omega⟩ :
          Fin (n + 1)) = i := by
        ext; dsimp only; omega
      rw [hidx]
      omega
  right_inv p := by
    rcases p with ⟨k, ⟨u, hu_mem⟩, ⟨v, hv_mem⟩⟩
    have hv : IsParkingFunction v ∧ Monotone v := mem_monotoneParkingFunctions.mp hv_mem
    have hv_le : ∀ r : Fin (n - k.1), v r ≤ r :=
      (isParkingFunction_iff_le_id_of_monotone hv.2).mp hv.1
    let g : {x // x ∈ monotoneParkingFunctions (n + 1)} :=
      ⟨monoPFGlue k u v, monoPFGlue_mem k hu_mem hv_mem⟩
    have hx_gt : ∀ j : Fin (n + 1), k < j → g.1 j ≠ j := fun j hj ↦ by
      intro heq
      have hval := congrArg Fin.val heq
      rw [monoPFGlue_of_gt k u v hj] at hval
      have hvr : (v ⟨j.1 - (k.1 + 1), by omega⟩).1 ≤ j.1 - (k.1 + 1) :=
        hv_le ⟨j.1 - (k.1 + 1), by omega⟩
      omega
    have hk_eq_max : monoPFMaxFixed g = k :=
      monoPFMaxFixed_eq g k (monoPFGlue_self k u v) hx_gt
    refine Sigma.ext hk_eq_max ?_
    have hpair :
        ∀ (k' : Fin (n + 1)) (hk' : k' = k)
          (u' : {u // u ∈ monotoneParkingFunctions k'.1})
          (v' : {v // v ∈ monotoneParkingFunctions (n - k'.1)})
          (hu' : ∀ j : Fin k'.1, (u'.1 j).1 = (g.1 ⟨j.1, j.2.trans k'.2⟩).1)
          (hv' : ∀ s : Fin (n - k'.1),
            (v'.1 s).1 = (g.1 ⟨k'.1 + 1 + s.1, by omega⟩).1 - k'.1),
          HEq ((u', v') :
              {u // u ∈ monotoneParkingFunctions k'.1} ×
                {v // v ∈ monotoneParkingFunctions (n - k'.1)})
            ((⟨u, hu_mem⟩, ⟨v, hv_mem⟩) :
              {u // u ∈ monotoneParkingFunctions k.1} ×
                {v // v ∈ monotoneParkingFunctions (n - k.1)}) := by
      rintro k' rfl u' v' hu' hv'
      refine heq_of_eq (Prod.ext ?_ ?_)
      · apply Subtype.ext
        funext i
        ext
        rw [hu' i, monoPFGlue_of_lt k' u v i.2]
      · apply Subtype.ext
        funext r
        ext
        have hgt : k'.1 < (⟨k'.1 + 1 + r.1, by omega⟩ : Fin (n + 1)).1 := by
          dsimp only; omega
        rw [hv' r, monoPFGlue_of_gt k' u v hgt]
        have hsub : (⟨(⟨k'.1 + 1 + r.1, by omega⟩ : Fin (n + 1)).1 - (k'.1 + 1), by omega⟩ :
            Fin (n - k'.1)) = r := by
          ext; dsimp only; omega
        rw [hsub, Nat.add_sub_cancel_left]
    exact hpair (monoPFMaxFixed g) hk_eq_max (monoPFLeft g) (monoPFRight g)
      (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **Catalan enumeration of monotone parking functions**: the number of weakly increasing parking
functions of length `n` equals `catalan n`. -/
theorem card_monotoneParkingFunctions (n : ℕ) :
    (monotoneParkingFunctions n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [catalan_zero]
      have huniv : monotoneParkingFunctions 0 = Finset.univ := by
        ext x
        simp only [mem_monotoneParkingFunctions, Finset.mem_univ, iff_true]
        exact ⟨isParkingFunction_iff.mpr fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    | succ m =>
      rw [catalan_succ]
      have hcard := Fintype.card_congr (monoPFDecomp m)
      simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod] at hcard
      rw [hcard]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ih k.1 k.2, ih (m - k.1) (Nat.lt_succ_of_le (Nat.sub_le m k.1))]

/-- **Catalan enumeration of antitone parking functions**: the number of weakly decreasing parking
functions of length `n` equals `catalan n`. -/
theorem card_antitoneParkingFunctions (n : ℕ) :
    (antitoneParkingFunctions n).card = catalan n := by
  have hcard := Fintype.card_congr (monotoneParkingFunctionsEquivAntitone n)
  simp only [Fintype.card_coe] at hcard
  rw [← hcard, card_monotoneParkingFunctions]

end Combinatorics
