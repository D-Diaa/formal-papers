module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Full-Cycle Permutations and Difference-Orthogonal Permutations on `ZMod`

This module develops two reusable finite-permutation interfaces used in group sequencing and
complete-mapping constructions:

1. **Full-cycle permutations (`Equiv.Perm.IsFullCycle`)**: permutations `P` of a finite type `α`
   whose forward orbit map `k ↦ (P ^ (k : ℕ)) x` on `Fin (Fintype.card α)` is bijective for every
   basepoint `x : α`. This captures single-cycle permutations without fixing a basepoint or
   excluding subsingleton carriers, bridges cleanly to `Equiv.Perm.SameCycle`, is invariant under
   conjugation, equivalence transport, and product commutation (`(L * M).IsFullCycle ↔
   (M * L).IsFullCycle`), and characterizes right translations `Equiv.addRight c` on `ZMod m` by
   the unit condition `IsUnit c`.
2. **Difference-orthogonal permutations on `ZMod k` (`ZMod.PermOrthogonal`)**: pairs of
   permutations `R, S : Equiv.Perm (ZMod k)` whose combined forward-difference equations
   `R a - a = v` and `S b - b = v` admit at least two solutions for every target `v : ZMod k`.
   A pigeonhole counting argument shows that this is equivalent to having *exactly* two combined
   solutions for every `v` (for `[NeZero k]`), specializes cleanly to the self-inverse criterion
   `PermOrthogonal X X⁻¹` (including a half-range sufficiency test over `v.val ≤ k / 2`), and
   holds for reflections `Equiv.subLeft c` against `Equiv.neg` on `ZMod (2 ^ n)` whenever `c` is a
   unit.

## Main declarations

* `Equiv.Perm.IsFullCycle`, `Equiv.Perm.isFullCycle_iff`: full-cycle predicate on a finite type.
* `Equiv.Perm.IsFullCycle.injective_pow_apply`, `Equiv.Perm.IsFullCycle.surjective_pow_apply`,
  `Equiv.Perm.isFullCycle_iff_injective`, `Equiv.Perm.isFullCycle_iff_surjective`,
  `Equiv.Perm.IsFullCycle.pow_card_apply`, `Equiv.Perm.IsFullCycle.pow_card_eq_one`,
  `Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq`,
  `Equiv.Perm.isFullCycle_iff_forall_sameCycle`, `Equiv.Perm.IsFullCycle.ne_of_one_lt_card`,
  `Equiv.Perm.IsFullCycle.permCongr`, `Equiv.Perm.IsFullCycle.conj`,
  `Equiv.Perm.isFullCycle_mul_comm`: structural API and `SameCycle` bridge for full cycles.
* `Equiv.Perm.addRight_pow_apply`, `Equiv.Perm.isFullCycle_addRight_zmod_iff`,
  `Equiv.Perm.isFullCycle_addRight_one_zmod`,
  `Equiv.Perm.isFullCycle_addRight_one_sub_two_pow`: full-cycle right translations on `ZMod`.
* `Equiv.Perm.exists_isFullCycle_zmod_four`, `Equiv.Perm.exists_not_isFullCycle_zmod_four`:
  positive and negative witnesses on `ZMod 4`.
* `ZMod.PermOrthogonal`, `ZMod.permOrthogonal_iff`, `ZMod.PermOrthogonal.symm`,
  `ZMod.permOrthogonal_comm`: difference-orthogonal permutations on `ZMod k`.
* `ZMod.permOrthogonal_iff_two_le_card_add_card`, `ZMod.permOrthogonal_iff_card_add_card_eq_two`,
  `ZMod.permOrthogonal_iff_card_eq_two`: two-fold difference-count characterizations.
* `ZMod.card_filter_inv_apply_sub_eq`, `ZMod.permOrthogonal_self_inv_iff`,
  `ZMod.permOrthogonal_self_inv_iff_card_add_card_eq_two`,
  `ZMod.permOrthogonal_self_inv_iff_exists`,
  `ZMod.permOrthogonal_self_inv_of_forall_val_le_half`: self-inverse difference orthogonality.
* `ZMod.permOrthogonal_subLeft_neg_of_isUnit`, `ZMod.permOrthogonal_subLeft_one_neg`,
  `ZMod.permOrthogonal_subLeft_two_pow_sub_one_neg`: reflection orthogonality on `ZMod (2 ^ n)`.
* `ZMod.exists_permOrthogonal_zmod_four`, `ZMod.exists_not_permOrthogonal_zmod_four`: positive and
  negative witnesses on `ZMod 4`.
-/

@[expose] public section

namespace Equiv.Perm

section IsFullCycle

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A permutation `P` of a finite type `α` is a *full cycle* if for every basepoint `x : α`,
the forward orbit map `k ↦ (P ^ (k : ℕ)) x` from `Fin (Fintype.card α)` to `α` is bijective. -/
def IsFullCycle (P : Equiv.Perm α) : Prop :=
  ∀ x : α, Function.Bijective (fun k : Fin (Fintype.card α) ↦ (P ^ (k : ℕ)) x)

@[simp, grind =]
theorem isFullCycle_iff {P : Equiv.Perm α} :
    P.IsFullCycle ↔
      ∀ x : α, Function.Bijective (fun k : Fin (Fintype.card α) ↦ (P ^ (k : ℕ)) x) :=
  Iff.rfl

/-- For a full-cycle permutation `P`, the forward orbit map `k ↦ (P ^ (k : ℕ)) x` on
`Fin (Fintype.card α)` is injective for every basepoint `x : α`. -/
theorem IsFullCycle.injective_pow_apply {P : Equiv.Perm α} (hP : P.IsFullCycle) (x : α) :
    Function.Injective (fun k : Fin (Fintype.card α) ↦ (P ^ (k : ℕ)) x) :=
  (hP x).1

/-- For a full-cycle permutation `P`, the forward orbit map `k ↦ (P ^ (k : ℕ)) x` on
`Fin (Fintype.card α)` is surjective for every basepoint `x : α`. -/
theorem IsFullCycle.surjective_pow_apply {P : Equiv.Perm α} (hP : P.IsFullCycle) (x : α) :
    Function.Surjective (fun k : Fin (Fintype.card α) ↦ (P ^ (k : ℕ)) x) :=
  (hP x).2

/-- A permutation of a finite type is a full cycle if and only if every forward orbit map on
`Fin (Fintype.card α)` is injective. -/
theorem isFullCycle_iff_injective {P : Equiv.Perm α} :
    P.IsFullCycle ↔
      ∀ x : α, Function.Injective (fun k : Fin (Fintype.card α) ↦ (P ^ (k : ℕ)) x) := by
  refine forall_congr' fun x ↦ ?_
  exact (Fintype.bijective_iff_injective_and_card _).trans
    (and_iff_left (Fintype.card_fin (Fintype.card α)))

/-- A permutation of a finite type is a full cycle if and only if every forward orbit map on
`Fin (Fintype.card α)` is surjective. -/
theorem isFullCycle_iff_surjective {P : Equiv.Perm α} :
    P.IsFullCycle ↔
      ∀ x : α, Function.Surjective (fun k : Fin (Fintype.card α) ↦ (P ^ (k : ℕ)) x) := by
  refine forall_congr' fun x ↦ ?_
  exact (Fintype.bijective_iff_surjective_and_card _).trans
    (and_iff_left (Fintype.card_fin (Fintype.card α)))

/-- For a full-cycle permutation `P` on a finite type `α`, applying `P ^ Fintype.card α` fixes
every point `x : α`. -/
theorem IsFullCycle.pow_card_apply {P : Equiv.Perm α} (hP : P.IsFullCycle) (x : α) :
    (P ^ Fintype.card α) x = x := by
  obtain ⟨k, hk⟩ := hP.surjective_pow_apply x ((P ^ Fintype.card α) x)
  by_cases hk0 : (k : ℕ) = 0
  · simpa [hk0] using hk.symm
  · have hsub : Fintype.card α - (k : ℕ) < Fintype.card α :=
      Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨x⟩) (Nat.pos_of_ne_zero hk0)
    have heq : (P ^ (Fintype.card α - (k : ℕ))) x = (P ^ (0 : ℕ)) x := by
      apply (P ^ (k : ℕ)).injective
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add,
        Nat.add_sub_of_le k.isLt.le, add_zero]
      exact hk.symm
    have hfin : (⟨Fintype.card α - (k : ℕ), hsub⟩ : Fin (Fintype.card α)) =
        ⟨0, Fintype.card_pos_iff.mpr ⟨x⟩⟩ :=
      hP.injective_pow_apply x heq
    have h0 : Fintype.card α - (k : ℕ) = 0 := congrArg Fin.val hfin
    omega

/-- Every full-cycle permutation `P` on a finite type `α` satisfies `P ^ Fintype.card α = 1`. -/
theorem IsFullCycle.pow_card_eq_one {P : Equiv.Perm α} (hP : P.IsFullCycle) :
    P ^ Fintype.card α = 1 :=
  Equiv.ext fun x ↦ by simpa using hP.pow_card_apply x

/-- A permutation `P` on a finite type `α` is a full cycle if and only if for all `x, y : α`
there exists `k : ℕ` with `(P ^ k) x = y`. -/
theorem isFullCycle_iff_forall_exists_pow_apply_eq {P : Equiv.Perm α} :
    P.IsFullCycle ↔ ∀ x y : α, ∃ k : ℕ, (P ^ k) x = y := by
  refine ⟨fun hP x y ↦ ?_, fun h ↦ isFullCycle_iff_surjective.mpr fun x y ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hP.surjective_pow_apply x y
    exact ⟨k, hk⟩
  · have hne : ∃ k : ℕ, (P ^ k) x = y := h x y
    classical
    let k := Nat.find hne
    have hk : (P ^ k) x = y := Nat.find_spec hne
    have hk_lt : k < Fintype.card α := by
      by_contra hge
      have hcard_le : Fintype.card α ≤ k := Nat.le_of_not_lt hge
      have hnotinj :
          ¬ Function.Injective (fun j : Fin (Fintype.card α + 1) ↦ (P ^ (j : ℕ)) x) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fin] at this
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨a, b, hab, hne_ab⟩ := hnotinj
      wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
      · exact this b a hab.symm hne_ab.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (Fin.val_ne_of_ne hne_ab.symm))
      have hb_le : (b : ℕ) ≤ k := Nat.le_trans (Nat.le_of_lt_succ b.isLt) hcard_le
      have hsmaller : k - ((b : ℕ) - (a : ℕ)) < k := by omega
      have happly : (P ^ (k - ((b : ℕ) - (a : ℕ)))) x = y := by
        have hdecomp : k = (k - (b : ℕ)) + (b : ℕ) := (Nat.sub_add_cancel hb_le).symm
        have hdecomp' : k - ((b : ℕ) - (a : ℕ)) = (k - (b : ℕ)) + (a : ℕ) := by omega
        rw [hdecomp', pow_add, Equiv.Perm.mul_apply, hab, ← Equiv.Perm.mul_apply, ← pow_add,
          ← hdecomp, hk]
      exact Nat.find_min hne hsmaller happly
    exact ⟨⟨k, hk_lt⟩, hk⟩

/-- A permutation `P` on a finite type `α` is a full cycle if and only if every two elements of
`α` lie in the same cycle of `P`. -/
theorem isFullCycle_iff_forall_sameCycle {P : Equiv.Perm α} :
    P.IsFullCycle ↔ ∀ x y : α, P.SameCycle x y := by
  rw [isFullCycle_iff_forall_exists_pow_apply_eq]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ (h x y).exists_nat_pow_eq⟩
  obtain ⟨k, hk⟩ := h x y
  exact ⟨(k : ℤ), by simpa using hk⟩

/-- On a finite type with more than one element, a full-cycle permutation has no fixed points. -/
theorem IsFullCycle.ne_of_one_lt_card {P : Equiv.Perm α} (hP : P.IsFullCycle)
    (hcard : 1 < Fintype.card α) (x : α) : P x ≠ x := by
  intro hfix
  have hinj := hP.injective_pow_apply x
  have h10 : (⟨1, hcard⟩ : Fin (Fintype.card α)) = ⟨0, Nat.zero_lt_of_lt hcard⟩ :=
    hinj (by simpa using hfix)
  exact Nat.one_ne_zero (congrArg Fin.val h10)

/-- Transporting a full-cycle permutation along an equivalence `e : α ≃ β` preserves `IsFullCycle`.
-/
theorem IsFullCycle.permCongr {P : Equiv.Perm α} (hP : P.IsFullCycle) (e : α ≃ β) :
    (e.permCongr P).IsFullCycle := by
  rw [isFullCycle_iff_forall_exists_pow_apply_eq] at hP ⊢
  intro x y
  obtain ⟨k, hk⟩ := hP (e.symm x) (e.symm y)
  refine ⟨k, ?_⟩
  have hpow : e.permCongr P ^ k = e.permCongr (P ^ k) := by
    simpa [Equiv.permCongrHom_coe] using (map_pow (Equiv.permCongrHom e) P k).symm
  rw [hpow, Equiv.permCongr_apply, hk, e.apply_symm_apply]

/-- Conjugating a full-cycle permutation preserves `IsFullCycle`. -/
theorem IsFullCycle.conj {P g : Equiv.Perm α} (hP : P.IsFullCycle) :
    (g * P * g⁻¹).IsFullCycle := by
  have h : g.permCongr P = g * P * g⁻¹ := by
    ext x
    simp
  rw [← h]
  exact hP.permCongr g

/-- A product `L * M` of permutations on a finite type is a full cycle if and only if `M * L` is a
full cycle. -/
theorem isFullCycle_mul_comm {L M : Equiv.Perm α} :
    (L * M).IsFullCycle ↔ (M * L).IsFullCycle := by
  constructor
  · intro h
    have hconj : M * L = M * (L * M) * M⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    rw [hconj]
    exact h.conj
  · intro h
    have hconj : L * M = L * (M * L) * L⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    rw [hconj]
    exact h.conj

end IsFullCycle

section ZModAddRight

/-- Iterating the right-translation permutation `Equiv.addRight c` on an additive group adds
`k • c`. -/
theorem addRight_pow_apply {G : Type*} [AddGroup G] (c : G) (k : ℕ) (x : G) :
    ((Equiv.addRight c) ^ k) x = x + k • c := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, succ_nsmul]
    simp [add_assoc]

/-- On `ZMod m` (`[NeZero m]`), the right-translation permutation `Equiv.addRight c` is a full
cycle if and only if `c` is a unit in `ZMod m`. -/
theorem isFullCycle_addRight_zmod_iff {m : ℕ} [NeZero m] {c : ZMod m} :
    (Equiv.addRight c).IsFullCycle ↔ IsUnit c := by
  rw [isFullCycle_iff_forall_exists_pow_apply_eq]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 0 1
    rw [addRight_pow_apply, zero_add, nsmul_eq_mul] at hk
    exact ⟨⟨c, (k : ZMod m), mul_comm (k : ZMod m) c ▸ hk, hk⟩, rfl⟩
  · rintro ⟨u, rfl⟩ x y
    refine ⟨((y - x) * (u⁻¹ : (ZMod m)ˣ)).val, ?_⟩
    rw [addRight_pow_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul,
      mul_one, add_sub_cancel]

/-- Right translation by `1` on `ZMod m` (`[NeZero m]`) is a full cycle. -/
theorem isFullCycle_addRight_one_zmod (m : ℕ) [NeZero m] :
    (Equiv.addRight (1 : ZMod m)).IsFullCycle :=
  isFullCycle_addRight_zmod_iff.mpr isUnit_one

/-- For `3 ≤ n`, right translation by `1 - 2 ^ (n - 2)` on `ZMod (2 ^ n)` is a full cycle. -/
theorem isFullCycle_addRight_one_sub_two_pow {n : ℕ} (hn : 3 ≤ n) :
    (Equiv.addRight (1 - (2 : ZMod (2 ^ n)) ^ (n - 2))).IsFullCycle := by
  rw [isFullCycle_addRight_zmod_iff]
  apply IsNilpotent.isUnit_one_sub
  refine ⟨n, ?_⟩
  rw [← pow_mul]
  have hle : n ≤ (n - 2) * n := by
    have h1 : 1 ≤ n - 2 := by omega
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ (n - 2) * n := Nat.mul_le_mul_right n h1
  have hpow : ((2 : ZMod (2 ^ n)) ^ n) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ n)
  rw [← Nat.add_sub_of_le hle, pow_add, hpow, zero_mul]

/-- Positive non-vacuity witness: `Equiv.addRight 1` is a full cycle on the nontrivial type
`ZMod 4`. -/
theorem exists_isFullCycle_zmod_four : ∃ P : Equiv.Perm (ZMod 4), P.IsFullCycle :=
  ⟨Equiv.addRight 1, isFullCycle_addRight_one_zmod 4⟩

/-- Negative non-tautology witness: the identity permutation on `ZMod 4` is not a full cycle. -/
theorem exists_not_isFullCycle_zmod_four : ∃ P : Equiv.Perm (ZMod 4), ¬ P.IsFullCycle := by
  refine ⟨1, fun h ↦ ?_⟩
  have hne := h.ne_of_one_lt_card (by decide : 1 < Fintype.card (ZMod 4)) 0
  exact hne rfl

end ZModAddRight

end Equiv.Perm

namespace ZMod

section PermOrthogonal

/-- Two permutations `R, S` of `ZMod k` are *difference-orthogonal* if for every target difference
`v : ZMod k`, the combined equations `R a - a = v` and `S b - b = v` admit at least two solutions
(two distinct solutions for `R`, two distinct solutions for `S`, or one for each). -/
def PermOrthogonal {k : ℕ} (R S : Equiv.Perm (ZMod k)) : Prop :=
  ∀ v : ZMod k, ∃ a b : ZMod k,
    (a ≠ b ∧ R a - a = v ∧ R b - b = v) ∨
    (a ≠ b ∧ S a - a = v ∧ S b - b = v) ∨
    (R a - a = v ∧ S b - b = v)

@[simp, grind =]
theorem permOrthogonal_iff {k : ℕ} {R S : Equiv.Perm (ZMod k)} :
    PermOrthogonal R S ↔ ∀ v : ZMod k, ∃ a b : ZMod k,
      (a ≠ b ∧ R a - a = v ∧ R b - b = v) ∨
      (a ≠ b ∧ S a - a = v ∧ S b - b = v) ∨
      (R a - a = v ∧ S b - b = v) :=
  Iff.rfl

/-- Difference orthogonality of permutations on `ZMod k` is symmetric. -/
theorem PermOrthogonal.symm {k : ℕ} {R S : Equiv.Perm (ZMod k)} (h : PermOrthogonal R S) :
    PermOrthogonal S R := by
  intro v
  obtain ⟨a, b, hR | hS | ⟨hRa, hSb⟩⟩ := h v
  · exact ⟨a, b, Or.inr (Or.inl hR)⟩
  · exact ⟨a, b, Or.inl hS⟩
  · exact ⟨b, a, Or.inr (Or.inr ⟨hSb, hRa⟩)⟩

/-- Difference orthogonality of permutations on `ZMod k` is symmetric as an equivalence. -/
theorem permOrthogonal_comm {k : ℕ} {R S : Equiv.Perm (ZMod k)} :
    PermOrthogonal R S ↔ PermOrthogonal S R :=
  ⟨PermOrthogonal.symm, PermOrthogonal.symm⟩

section NeZeroK

variable {k : ℕ} [NeZero k]

private lemma two_le_card_add_card_iff {α : Type*} (s t : Finset α) :
    2 ≤ s.card + t.card ↔
      ∃ a b : α, (a ≠ b ∧ a ∈ s ∧ b ∈ s) ∨ (a ≠ b ∧ a ∈ t ∧ b ∈ t) ∨ (a ∈ s ∧ b ∈ t) := by
  constructor
  · intro h
    by_cases hs : 2 ≤ s.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hs)
      exact ⟨a, b, Or.inl ⟨hab, ha, hb⟩⟩
    · by_cases ht : 2 ≤ t.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le ht)
        exact ⟨a, b, Or.inr (Or.inl ⟨hab, ha, hb⟩)⟩
      · have hs1 : 0 < s.card := by omega
        have ht1 : 0 < t.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hs1
        obtain ⟨b, hb⟩ := Finset.card_pos.mp ht1
        exact ⟨a, b, Or.inr (Or.inr ⟨ha, hb⟩)⟩
  · rintro ⟨a, b, ⟨hab, ha, hb⟩ | ⟨hab, ha, hb⟩ | ⟨ha, hb⟩⟩
    · have : 1 < s.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
      omega
    · have : 1 < t.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
      omega
    · have hs : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
      have ht : 0 < t.card := Finset.card_pos.mpr ⟨b, hb⟩
      omega

private lemma sum_card_filter_apply_sub (P : Equiv.Perm (ZMod k)) :
    ∑ v : ZMod k, (Finset.univ.filter fun a : ZMod k ↦ P a - a = v).card = k := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (ZMod k)))
    (t := (Finset.univ : Finset (ZMod k))) (g := fun a : ZMod k ↦ P a - a)
  simpa [ZMod.card] using h

/-- Difference orthogonality on `ZMod k` (`[NeZero k]`) is equivalent to having at least two
combined solutions to `R a - a = v` and `S b - b = v` for every `v : ZMod k`. -/
theorem permOrthogonal_iff_two_le_card_add_card {R S : Equiv.Perm (ZMod k)} :
    PermOrthogonal R S ↔ ∀ v : ZMod k,
      2 ≤ (Finset.univ.filter fun a : ZMod k ↦ R a - a = v).card +
          (Finset.univ.filter fun b : ZMod k ↦ S b - b = v).card := by
  refine forall_congr' fun v ↦ ?_
  rw [two_le_card_add_card_iff]
  simp

/-- Difference orthogonality on `ZMod k` (`[NeZero k]`) is equivalent to having *exactly* two
combined solutions to `R a - a = v` and `S b - b = v` for every `v : ZMod k`. -/
theorem permOrthogonal_iff_card_add_card_eq_two {R S : Equiv.Perm (ZMod k)} :
    PermOrthogonal R S ↔ ∀ v : ZMod k,
      (Finset.univ.filter fun a : ZMod k ↦ R a - a = v).card +
      (Finset.univ.filter fun b : ZMod k ↦ S b - b = v).card = 2 := by
  rw [permOrthogonal_iff_two_le_card_add_card]
  refine ⟨fun h ↦ ?_, fun h v ↦ (h v).ge⟩
  have hsum : ∑ v : ZMod k,
      ((Finset.univ.filter fun a : ZMod k ↦ R a - a = v).card +
       (Finset.univ.filter fun b : ZMod k ↦ S b - b = v).card) =
      ∑ _v : ZMod k, 2 := by
    rw [Finset.sum_add_distrib, sum_card_filter_apply_sub R, sum_card_filter_apply_sub S,
      Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    omega
  intro v
  have heq := (Finset.sum_eq_sum_iff_of_le fun w _ ↦ h w).mp hsum.symm
  exact (heq v (Finset.mem_univ v)).symm

/-- Difference orthogonality on `ZMod k` (`[NeZero k]`) is equivalent to every fiber of the tagged
difference map `ZMod k ⊕ ZMod k → ZMod k` having cardinality `2`. -/
theorem permOrthogonal_iff_card_eq_two {R S : Equiv.Perm (ZMod k)} :
    PermOrthogonal R S ↔ ∀ v : ZMod k,
      (Finset.univ.filter fun x : ZMod k ⊕ ZMod k ↦
        Sum.elim (fun a ↦ R a - a) (fun b ↦ S b - b) x = v).card = 2 := by
  rw [permOrthogonal_iff_card_add_card_eq_two]
  refine forall_congr' fun v ↦ ?_
  have hcard :
      (Finset.univ.filter fun x : ZMod k ⊕ ZMod k ↦
        Sum.elim (fun a ↦ R a - a) (fun b ↦ S b - b) x = v).card =
      (Finset.univ.filter fun a : ZMod k ↦ R a - a = v).card +
      (Finset.univ.filter fun b : ZMod k ↦ S b - b = v).card := by
    rw [← Finset.card_disjSum]
    refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_
    · rintro (a | b) hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl] at hx
        exact Finset.inl_mem_disjSum.mpr (by simpa using hx)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr] at hx
        exact Finset.inr_mem_disjSum.mpr (by simpa using hx)
    · intro x₁ _ x₂ _ h; exact h
    · rintro (a | b) hx
      · rw [Finset.inl_mem_disjSum] at hx
        exact ⟨Sum.inl a, by simpa using hx, rfl⟩
      · rw [Finset.inr_mem_disjSum] at hx
        exact ⟨Sum.inr b, by simpa using hx, rfl⟩
  rw [hcard]

/-- Counting solutions to `X⁻¹ b - b = v` is the same as counting solutions to `j - X j = v`. -/
theorem card_filter_inv_apply_sub_eq (X : Equiv.Perm (ZMod k)) (v : ZMod k) :
    (Finset.univ.filter fun b : ZMod k ↦ X⁻¹ b - b = v).card =
      (Finset.univ.filter fun j : ZMod k ↦ j - X j = v).card := by
  refine Finset.card_bij (fun b _ ↦ X⁻¹ b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    simpa [Equiv.apply_symm_apply] using hb
  · intro b₁ _ b₂ _ h
    exact X⁻¹.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨X j, ?_, Equiv.symm_apply_apply X j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
    exact hj

/-- A permutation `X` of `ZMod k` (`[NeZero k]`) is difference-orthogonal to `X⁻¹` if and only if
for every `v : ZMod k`, the equations `X i - i = v` and `j - X j = v` together have at least two
solutions. -/
theorem permOrthogonal_self_inv_iff {X : Equiv.Perm (ZMod k)} :
    PermOrthogonal X X⁻¹ ↔ ∀ v : ZMod k,
      2 ≤ (Finset.univ.filter fun i : ZMod k ↦ X i - i = v).card +
          (Finset.univ.filter fun j : ZMod k ↦ j - X j = v).card := by
  rw [permOrthogonal_iff_two_le_card_add_card]
  refine forall_congr' fun v ↦ ?_
  rw [card_filter_inv_apply_sub_eq]

/-- A permutation `X` of `ZMod k` (`[NeZero k]`) is difference-orthogonal to `X⁻¹` if and only if
for every `v : ZMod k`, the equations `X i - i = v` and `j - X j = v` together have exactly two
solutions. -/
theorem permOrthogonal_self_inv_iff_card_add_card_eq_two {X : Equiv.Perm (ZMod k)} :
    PermOrthogonal X X⁻¹ ↔ ∀ v : ZMod k,
      (Finset.univ.filter fun i : ZMod k ↦ X i - i = v).card +
      (Finset.univ.filter fun j : ZMod k ↦ j - X j = v).card = 2 := by
  rw [permOrthogonal_iff_card_add_card_eq_two]
  refine forall_congr' fun v ↦ ?_
  rw [card_filter_inv_apply_sub_eq]

/-- Existential form of the self-inverse difference-orthogonality criterion `PermOrthogonal X X⁻¹`
expressed directly in terms of `X i - i = v` and `j - X j = v`. -/
theorem permOrthogonal_self_inv_iff_exists {X : Equiv.Perm (ZMod k)} :
    PermOrthogonal X X⁻¹ ↔ ∀ v : ZMod k, ∃ a b : ZMod k,
      (a ≠ b ∧ X a - a = v ∧ X b - b = v) ∨
      (a ≠ b ∧ a - X a = v ∧ b - X b = v) ∨
      (X a - a = v ∧ b - X b = v) := by
  rw [permOrthogonal_self_inv_iff]
  refine forall_congr' fun v ↦ ?_
  rw [two_le_card_add_card_iff]
  simp

/-- **Half-range self-inverse criterion**: to prove `PermOrthogonal X X⁻¹` on `ZMod k`
(`[NeZero k]`), it suffices to exhibit at least two combined solutions to `X i - i = v` and
`j - X j = v` for every `v : ZMod k` with `v.val ≤ k / 2`. -/
theorem permOrthogonal_self_inv_of_forall_val_le_half {X : Equiv.Perm (ZMod k)}
    (h : ∀ v : ZMod k, v.val ≤ k / 2 → ∃ a b : ZMod k,
      (a ≠ b ∧ X a - a = v ∧ X b - b = v) ∨
      (a ≠ b ∧ a - X a = v ∧ b - X b = v) ∨
      (X a - a = v ∧ b - X b = v)) :
    PermOrthogonal X X⁻¹ := by
  rw [permOrthogonal_self_inv_iff_exists]
  intro v
  by_cases hv : v.val ≤ k / 2
  · exact h v hv
  · have hv0 : v ≠ 0 := by
      intro h0
      subst h0
      exact hv (by simp)
    have hneg_val : (-v).val ≤ k / 2 := by
      rw [ZMod.neg_val, ite_eq_right hv0]
      have hlt : v.val < k := ZMod.val_lt v
      omega
    obtain ⟨a, b, ⟨hab, ha, hb⟩ | ⟨hab, ha, hb⟩ | ⟨ha, hb⟩⟩ := h (-v) hneg_val
    · refine ⟨a, b, Or.inr (Or.inl ⟨hab, ?_, ?_⟩)⟩
      · rw [← neg_sub, ha, neg_neg]
      · rw [← neg_sub, hb, neg_neg]
    · refine ⟨a, b, Or.inl ⟨hab, ?_, ?_⟩⟩
      · rw [← neg_sub, ha, neg_neg]
      · rw [← neg_sub, hb, neg_neg]
    · refine ⟨b, a, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · rw [← neg_sub, hb, neg_neg]
      · rw [← neg_sub, ha, neg_neg]

end NeZeroK

section ReflectionOrthogonality

private lemma isNilpotent_two_pow_sub_two {n : ℕ} (hn : 3 ≤ n) :
    IsNilpotent ((2 : ZMod (2 ^ n)) ^ (n - 2)) := by
  refine ⟨n, ?_⟩
  rw [← pow_mul]
  have hle : n ≤ (n - 2) * n := by
    calc n = 1 * n := (one_mul n).symm
      _ ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
  have hpow : ((2 : ZMod (2 ^ n)) ^ n) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ n)
  rw [← Nat.add_sub_of_le hle, pow_add, hpow, zero_mul]

private lemma even_val_sub_of_odd {n : ℕ} (hn : 1 ≤ n) {c v : ZMod (2 ^ n)}
    (hc : Odd c.val) (hv : Odd v.val) : Even (c - v).val := by
  have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hsub : ((c - v).val : ZMod (2 ^ n)) = (c.val : ZMod (2 ^ n)) - (v.val : ZMod (2 ^ n)) := by
    simp
  have hcast : ((c - v).val : ZMod 2) = (c.val : ZMod 2) - (v.val : ZMod 2) := by
    simpa only [map_sub, map_natCast] using congrArg (ZMod.castHom h2dvd (ZMod 2)) hsub
  have hodd_cast : ∀ {a : ℕ}, Odd a → (a : ZMod 2) = 1 := by
    rintro a ⟨m, rfl⟩
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    change (0 : ZMod 2) * _ + 1 = 1
    rw [zero_mul, zero_add]
  rw [hodd_cast hc, hodd_cast hv, sub_self, ZMod.natCast_eq_zero_iff] at hcast
  exact even_iff_two_dvd.mpr hcast

/-- On `ZMod (2 ^ n)` with `1 ≤ n`, if `c` is a unit then the reflection `Equiv.subLeft c`
(`x ↦ c - x`) and negation `Equiv.neg (ZMod (2 ^ n))` (`x ↦ -x`) are difference-orthogonal. -/
theorem permOrthogonal_subLeft_neg_of_isUnit {n : ℕ} (hn : 1 ≤ n) {c : ZMod (2 ^ n)}
    (hc : IsUnit c) :
    PermOrthogonal (Equiv.subLeft c) (Equiv.neg (ZMod (2 ^ n))) := by
  have hpow_ne : (2 ^ (n - 1) : ℕ) % (2 ^ n) ≠ 0 := by
    have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt hlt]
    exact pow_ne_zero (n - 1) (by norm_num)
  have hh_ne : ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpow_ne (Nat.mod_eq_zero_of_dvd h0)
  have h2h : (2 : ZMod (2 ^ n)) * ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) = 0 := by
    have hmul : (2 : ℕ) * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hcast : ((2 * 2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) = 0 := by
      rw [hmul]
      exact ZMod.natCast_self (2 ^ n)
    simpa [Nat.cast_mul] using hcast
  have hc_odd : Odd c.val := by
    have hcop : Nat.Coprime c.val (2 ^ n) := (ZMod.isUnit_iff_coprime c.val (2 ^ n)).mp (by
      simpa [ZMod.natCast_zmod_val] using hc)
    have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have hnot : ¬ (2 ∣ c.val) := fun h2 ↦
      Nat.not_coprime_of_dvd_of_dvd (by norm_num) h2 h2dvd hcop
    exact Nat.odd_iff.mpr (by omega)
  have hstep : ∀ (a c₀ v : ZMod (2 ^ n)), c₀ - a - a = v →
      let b := a + ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
      a ≠ b ∧ c₀ - a - a = v ∧ c₀ - b - b = v := by
    intro a c₀ v h2a
    refine ⟨fun h ↦ hh_ne (add_left_cancel (h.symm.trans (add_zero a).symm)), h2a, ?_⟩
    have hdiff : (c₀ - (a + ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))) -
        (a + ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)))) - (c₀ - a - a) =
        -((2 : ZMod (2 ^ n)) * ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))) := by ring
    rw [h2h, neg_zero, sub_eq_zero] at hdiff
    exact hdiff.trans h2a
  intro v
  by_cases hv : Even v.val
  · obtain ⟨t, ht⟩ := hv
    have h2a : (0 : ZMod (2 ^ n)) - (-((t : ℕ) : ZMod (2 ^ n))) - (-((t : ℕ) : ZMod (2 ^ n))) =
        v := by
      have htv : ((2 * t : ℕ) : ZMod (2 ^ n)) = v := by
        have h2t : 2 * t = v.val := by omega
        rw [h2t, ZMod.natCast_zmod_val]
      rw [← htv, Nat.cast_mul, Nat.cast_ofNat]
      ring
    obtain ⟨hab, ha, hb⟩ := hstep (-((t : ℕ) : ZMod (2 ^ n))) 0 v h2a
    exact ⟨_, _, Or.inr (Or.inl ⟨hab, by simpa using ha, by simpa using hb⟩)⟩
  · have hv_odd : Odd v.val := Nat.not_even_iff_odd.mp hv
    obtain ⟨t, ht⟩ := even_val_sub_of_odd hn hc_odd hv_odd
    have h2a : c - ((t : ℕ) : ZMod (2 ^ n)) - ((t : ℕ) : ZMod (2 ^ n)) = v := by
      have htv : (2 : ZMod (2 ^ n)) * ((t : ℕ) : ZMod (2 ^ n)) = c - v := by
        have h2t : 2 * t = (c - v).val := by omega
        simpa [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod (2 ^ n))) h2t
      calc
        c - (t : ZMod (2 ^ n)) - (t : ZMod (2 ^ n)) = c - 2 * (t : ZMod (2 ^ n)) := by ring
        _ = c - (c - v) := by rw [htv]
        _ = v := by ring
    obtain ⟨hab, ha, hb⟩ := hstep ((t : ℕ) : ZMod (2 ^ n)) c v h2a
    exact ⟨_, _, Or.inl ⟨hab, by simpa using ha, by simpa using hb⟩⟩

/-- On `ZMod (2 ^ n)` with `1 ≤ n`, the reflection `x ↦ 1 - x` and negation `x ↦ -x` are
difference-orthogonal. -/
theorem permOrthogonal_subLeft_one_neg {n : ℕ} (hn : 1 ≤ n) :
    PermOrthogonal (Equiv.subLeft (1 : ZMod (2 ^ n))) (Equiv.neg (ZMod (2 ^ n))) :=
  permOrthogonal_subLeft_neg_of_isUnit hn isUnit_one

/-- On `ZMod (2 ^ n)` with `3 ≤ n`, the reflection `x ↦ (2 ^ (n - 2) - 1) - x` and negation
`x ↦ -x` are difference-orthogonal. -/
theorem permOrthogonal_subLeft_two_pow_sub_one_neg {n : ℕ} (hn : 3 ≤ n) :
    PermOrthogonal (Equiv.subLeft ((2 : ZMod (2 ^ n)) ^ (n - 2) - 1)) (Equiv.neg (ZMod (2 ^ n))) :=
  permOrthogonal_subLeft_neg_of_isUnit (by omega)
    (isNilpotent_two_pow_sub_two hn).isUnit_sub_one

/-- Positive non-vacuity witness: `Equiv.subLeft 1` and `Equiv.neg` are difference-orthogonal on
the nontrivial type `ZMod 4`. -/
theorem exists_permOrthogonal_zmod_four :
    ∃ R S : Equiv.Perm (ZMod 4), PermOrthogonal R S :=
  ⟨Equiv.subLeft (1 : ZMod 4), Equiv.neg (ZMod 4),
    permOrthogonal_subLeft_one_neg (n := 2) (by omega)⟩

/-- Negative non-tautology witness: two identity permutations on `ZMod 4` are not
difference-orthogonal. -/
theorem exists_not_permOrthogonal_zmod_four :
    ∃ R S : Equiv.Perm (ZMod 4), ¬ PermOrthogonal R S := by
  refine ⟨1, 1, fun h ↦ ?_⟩
  obtain ⟨a, b, ⟨_, ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _⟩⟩ := h (1 : ZMod 4) <;>
  · rw [Equiv.Perm.one_apply, sub_self] at ha
    exact (by decide : (0 : ZMod 4) ≠ 1) ha

end ReflectionOrthogonality

end PermOrthogonal

end ZMod
