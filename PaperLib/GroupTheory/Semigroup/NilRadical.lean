module

public import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card

/-!
# Nil Semigroups, the Levitzki–Shevrin Theorem, and Periodic Finiteness Reductions

This module develops nil semigroups (`Semigroup.IsNilSemigroup`), proves the Levitzki–Shevrin
theorem that every infinite nil semigroup contains an infinite subsemigroup with finite square
(`Semigroup.IsNilSemigroup.exists_infinite_mul_finite`), establishes Shevrin's reduction for
infinite periodic semigroups with finitely many idempotents and finite maximal subgroups
(`Semigroup.IsPeriodic.exists_infinite_mul_finite_of_finite_idempotents`), and provides concrete
positive and sharpness witnesses.

## Main declarations

- `Semigroup.IsNilSemigroup`, `Semigroup.isNilSemigroup_def`, `Semigroup.isNilSemigroup_iff`:
  nil semigroups and basic structural properties (`isPeriodic`, `isAperiodic`,
  `of_isNilpotentSemigroup`, `subsemigroup`, `of_surjective`).
- `Semigroup.IsNilSemigroup.exists_infinite_mul_finite`: the Levitzki–Shevrin theorem for infinite
  nil semigroups.
- `Semigroup.IsPeriodic.exists_infinite_mul_finite_of_finite_idempotents`: Shevrin's reduction to
  nil subsemigroups for periodic semigroups with finitely many idempotents and finite
  $\mathcal{H}$-classes.
- `Semigroup.not_exists_infinite_mul_finite_of_group`,
  `Semigroup.not_exists_infinite_mul_finite_leftZeroSemigroup`,
  `Semigroup.exists_infinite_nilSemigroup_witness`: concrete positive and sharpness witnesses.

## Source correspondence

- Standard semigroup structure theory (Levitzki 1945; Shevrin 1961, Lemma 1 & Lemma 2).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Nil Semigroups and Basic Structural Properties -/

section NilSemigroupDefs

/-- A semigroup $S$ is a *nil semigroup* if it possesses a two-sided absorbing zero element $z$
such that every element $x \in S$ has $x^n = z$ for some $n \in \mathbb{N}_+$. -/
def IsNilSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∃ z : S, IsZeroElem z ∧ ∀ x : S, ∃ n : ℕ+, ppow x n = z

/-- Definitional unfolding of `Semigroup.IsNilSemigroup`. -/
lemma isNilSemigroup_def (S : Type*) [Semigroup S] :
    IsNilSemigroup S = (∃ z : S, IsZeroElem z ∧ ∀ x : S, ∃ n : ℕ+, ppow x n = z) := rfl

/-- Characterization of `Semigroup.IsNilSemigroup`. -/
@[simp, grind =] theorem isNilSemigroup_iff {S : Type*} [Semigroup S] :
    IsNilSemigroup S ↔ ∃ z : S, IsZeroElem z ∧ ∀ x : S, ∃ n : ℕ+, ppow x n = z := Iff.rfl

end NilSemigroupDefs

section NilSemigroupTheory

variable {S : Type*} [Semigroup S]

/-- Every nil semigroup has a unique two-sided absorbing zero element. -/
theorem IsNilSemigroup.existsUnique_isZeroElem (hS : IsNilSemigroup S) : ∃! z : S, IsZeroElem z :=
  let ⟨z, hz, _⟩ := hS
  ⟨z, hz, fun _ hw ↦ hw.unique hz⟩

/-- In a nil semigroup with zero $z$, the unique idempotent element is $z$. -/
theorem IsNilSemigroup.isIdempotentElem_iff_eq_of_isZeroElem (hS : IsNilSemigroup S) {z : S}
    (hz : IsZeroElem z) {x : S} : IsIdempotentElem x ↔ x = z := by
  refine ⟨fun hx ↦ ?_, fun hxz ↦ hxz ▸ (hz z).1⟩
  obtain ⟨w, hw, hpow⟩ := hS
  obtain ⟨n, hn⟩ := hpow x
  exact ((IsIdempotentElem.ppow_eq hx n).symm.trans hn).trans (hw.unique hz)

/-- If $x^n = z$ in a semigroup with zero $z$, then $x^m = z$ for every $m \ge n$. -/
theorem ppow_eq_zero_of_le {z : S} (hz : IsZeroElem z) {x : S} {n m : ℕ+}
    (hn : ppow x n = z) (hnm : n ≤ m) : ppow x m = z := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact hn
  · have hlt_nat : (n : ℕ) < (m : ℕ) := hlt
    let d : ℕ+ := ⟨(m : ℕ) - (n : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hnd : n + d = m := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    rw [← hnd, ppow_add, hn, (hz _).1]

/-- Every nil semigroup is periodic. -/
theorem IsNilSemigroup.isPeriodic (hS : IsNilSemigroup S) : IsPeriodic S := by
  obtain ⟨z, hz, hpow⟩ := hS
  refine (isPeriodic_tfae.out 1 2).mpr fun x ↦ ?_
  obtain ⟨n, hn⟩ := hpow x
  exact ⟨n, 1, hn.trans ((hz x).1.symm.trans (hn ▸ (ppow_succ x n).symm))⟩

/-- Every nil semigroup is aperiodic. -/
theorem IsNilSemigroup.isAperiodic (hS : IsNilSemigroup S) : IsAperiodic S := by
  obtain ⟨z, hz, hpow⟩ := hS
  refine isAperiodic_of_forall_exists_ppow_succ_eq fun x ↦ ?_
  obtain ⟨n, hn⟩ := hpow x
  exact ⟨n, by rw [ppow_succ, hn, (hz x).1]⟩

/-- Every nilpotent semigroup is a nil semigroup. -/
theorem IsNilSemigroup.of_isNilpotentSemigroup (hS : IsNilpotentSemigroup S) :
    IsNilSemigroup S := by
  obtain ⟨k, hk⟩ := hS
  obtain ⟨z, hz, _⟩ := hk.existsUnique_isZeroElem
  exact ⟨z, hz, fun x ↦ ⟨k, hk.ppow_eq_of_le hz le_rfl x⟩⟩

/-- Every nonempty subsemigroup of a nil semigroup is a nil semigroup. -/
theorem IsNilSemigroup.subsemigroup (hS : IsNilSemigroup S) (U : Subsemigroup S) [Nonempty U] :
    IsNilSemigroup ↥U := by
  obtain ⟨z, hz, hpow⟩ := hS
  let u₀ : U := Classical.arbitrary U
  obtain ⟨n₀, hn₀⟩ := hpow u₀.1
  have hzU : z ∈ U := hn₀ ▸ coe_ppow U u₀ n₀ ▸ (ppow u₀ n₀).2
  refine ⟨⟨z, hzU⟩, fun y ↦ ⟨Subtype.ext (hz y.1).1, Subtype.ext (hz y.1).2⟩, fun y ↦ ?_⟩
  obtain ⟨n, hn⟩ := hpow y.1
  exact ⟨n, Subtype.ext ((coe_ppow U y n).trans hn)⟩

/-- Surjective multiplicative homomorphisms preserve the property of being a nil semigroup. -/
theorem IsNilSemigroup.of_surjective {T : Type*} [Semigroup T] (hS : IsNilSemigroup S)
    (f : S →ₙ* T) (hf : Function.Surjective f) : IsNilSemigroup T := by
  obtain ⟨z, hz, hpow⟩ := hS
  refine ⟨f z, fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨(map_mul f z x).symm.trans (congrArg f (hz x).1),
      (map_mul f x z).symm.trans (congrArg f (hz x).2)⟩
  · obtain ⟨x, rfl⟩ := hf y
    obtain ⟨n, hn⟩ := hpow x
    exact ⟨n, (map_ppow f x n).symm.trans (congrArg f hn)⟩

end NilSemigroupTheory

/-! ### 2. The Levitzki–Shevrin Nil Semigroup Theorem -/

section LevitzkiShevrin

private lemma infinite_subtype_val_fiber {α β : Type*} {A : Set α} (f : ↥A → β) (b : β)
    (hfib : Infinite ↑(f ⁻¹' {b})) : (Subtype.val '' (f ⁻¹' {b}) : Set α).Infinite :=
  (Set.infinite_coe_iff.mp hfib).image Subtype.val_injective.injOn

/-- If every element of $S$ has a finite set of positive powers and $Y \subseteq S$ is an infinite
subset whose product set $Y^2 = \{x y \mid x, y \in Y\}$ is finite, then $S$ contains an infinite
subsemigroup $T$ with finite square $T^2 = \{x y \mid x, y \in T\}$. -/
theorem exists_infinite_subsemigroup_mul_finite_of_finite_sq_set {S : Type*} [Semigroup S]
    (hFinPows : ∀ x : S, (Set.range (fun n : ℕ+ ↦ ppow x n)).Finite)
    {Y : Set S} (hY : Y.Infinite)
    (hY2 : {w : S | ∃ x ∈ Y, ∃ y ∈ Y, x * y = w}.Finite) :
    ∃ T : Subsemigroup S, Infinite T ∧ {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
  classical
  let P2 : Set S := {w : S | ∃ x ∈ Y, ∃ y ∈ Y, x * y = w}
  have : Finite P2 := hY2.to_subtype
  have : Nonempty P2 := let ⟨x, hx⟩ := hY.nonempty; ⟨⟨x * x, x, hx, x, hx, rfl⟩⟩
  let f0 : ℕ ↪ Y := @Infinite.natEmbedding Y (Set.infinite_coe_iff.mpr hY)
  let e : ℕ → S := fun n ↦ (f0 n).1
  have he_mem : ∀ n : ℕ, e n ∈ Y := fun n ↦ (f0 n).2
  have he_inj : Function.Injective e := fun _ _ h ↦ f0.injective (Subtype.ext h)
  let colPair : {s : Finset ℕ // s.card = 2} → P2 × P2 := fun s ↦
    let i := s.1.min' (Finset.card_pos.mp (by omega))
    let j := s.1.max' (Finset.card_pos.mp (by omega))
    (⟨e i * e j, e i, he_mem i, e j, he_mem j, rfl⟩,
     ⟨e j * e i, e j, he_mem j, e i, he_mem i, rfl⟩)
  obtain ⟨M1, ⟨d1, d2⟩, _, hM1_inf, hmono1⟩ :=
    Finset.exists_infinite_isUniformMono 2 Set.infinite_univ colPair
  let colSq : {s : Finset ℕ // s.card = 1} → P2 := fun s ↦
    let i := s.1.min' (Finset.card_pos.mp (by omega))
    ⟨e i * e i, e i, he_mem i, e i, he_mem i, rfl⟩
  obtain ⟨M2, d0, hM2_sub, hM2_inf, hmono2⟩ :=
    Finset.exists_infinite_isUniformMono 1 hM1_inf colSq
  let g : ℕ → ℕ := Nat.nth (· ∈ M2)
  have hg_mem : ∀ n : ℕ, g n ∈ M2 := fun n ↦ Nat.nth_mem_of_infinite hM2_inf n
  have hg_strict : StrictMono g := Nat.nth_strictMono hM2_inf
  let y : ℕ → S := fun n ↦ e (g n)
  have hy_inj : Function.Injective y := he_inj.comp hg_strict.injective
  have hy_sq : ∀ n : ℕ, y n * y n = d0.1 := fun n ↦ by
    have hsub1 : (({g n} : Finset ℕ) : Set ℕ) ⊆ M2 := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_singleton] at hx; subst hx; exact hg_mem n
    exact congrArg Subtype.val (Finset.isUniformMono_iff.mp (hmono2 {g n} hsub1)
      {g n} (Finset.card_singleton _) Finset.Subset.rfl)
  have hy_pair : ∀ {i j : ℕ}, i < j → y i * y j = d1.1 ∧ y j * y i = d2.1 := fun {i j} hij ↦ by
    have hlt : g i < g j := hg_strict hij
    let s : Finset ℕ := {g i, g j}
    have hsub : (s : Set ℕ) ⊆ M1 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hM2_sub (hg_mem i)
      · rw [Finset.mem_singleton.mp hx']; exact hM2_sub (hg_mem j)
    have hmin : s.min' (Finset.insert_nonempty _ _) = g i :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' _ _ _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hx']; exact Nat.le_of_lt hlt)
    have hmax : s.max' (Finset.insert_nonempty _ _) = g j :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Nat.le_of_lt hlt
          · rw [Finset.mem_singleton.mp hx'])
        (Finset.le_max' _ _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))
    have hc := Finset.isUniformMono_iff.mp (hmono1 s hsub) s (Finset.card_pair (Nat.ne_of_lt hlt))
      Finset.Subset.rfl
    have hc1 := congrArg (fun p : P2 × P2 ↦ p.1.1) hc
    have hc2 := congrArg (fun p : P2 × P2 ↦ p.2.1) hc
    dsimp [colPair] at hc1 hc2; rw [hmin, hmax] at hc1 hc2; exact ⟨hc1, hc2⟩
  let gen : Set S := Set.range (fun n : ℕ ↦ y (n + 3))
  let U : Subsemigroup S := Subsemigroup.closure gen
  have hgen_inf : gen.Infinite :=
    Set.infinite_range_of_injective fun _ _ h ↦ by have := hy_inj h; omega
  let D1Pows : Set S := Set.range (fun n : ℕ+ ↦ ppow d1.1 n)
  let B : Set S :=
    {d0.1, d1.1, d2.1, y 0 * d1.1} ∪ D1Pows ∪ ((fun p : S ↦ p * y 2) '' D1Pows)
  have hy_mul_B : ∀ a b : ℕ, y (a + 3) * y (b + 3) ∈ B := fun a b ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [(hy_pair (by omega)).1]; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · rw [hy_sq]; exact Or.inl (Or.inl (Or.inl rfl))
    · rw [(hy_pair (by omega)).2]; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hd0_eq : d0.1 = y 0 * y 0 := (hy_sq 0).symm
  have hd1_02 : d1.1 = y 0 * y 2 := ((hy_pair (by omega : 0 < 2)).1).symm
  have hd1_12 : d1.1 = y 1 * y 2 := ((hy_pair (by omega : 1 < 2)).1).symm
  have hd1_01 : d1.1 = y 0 * y 1 := ((hy_pair (by omega : 0 < 1)).1).symm
  have hd2_10 : d2.1 = y 1 * y 0 := ((hy_pair (by omega : 0 < 1)).2).symm
  have hy1_d1 : y 1 * d1.1 = y 0 * d1.1 := by
    rw [← (hy_pair (by omega : 2 < 3)).1, ← mul_assoc, ← hd1_12, hd1_02, mul_assoc,
      (hy_pair (by omega : 2 < 3)).1]
  have hy0_d1_y2 : y 0 * d1.1 = d1.1 * y 2 := by
    calc y 0 * d1.1 = y 0 * (y 1 * y 2) := congrArg (y 0 * ·) hd1_12
      _ = (y 0 * y 1) * y 2 := (mul_assoc _ _ _).symm
      _ = d1.1 * y 2 := congrArg (· * y 2) hd1_01.symm
  have hB_right : ∀ (w : S) (b : ℕ), w ∈ B → w * y (b + 3) ∈ B := fun w b hw ↦ by
    have hd1_step : d1.1 * y (b + 3) = y 0 * d1.1 := by
      calc d1.1 * y (b + 3) = (y 0 * y 2) * y (b + 3) := congrArg (· * y (b + 3)) hd1_02
        _ = y 0 * (y 2 * y (b + 3)) := mul_assoc _ _ _
        _ = y 0 * d1.1 := congrArg (y 0 * ·) (hy_pair (by omega : 2 < b + 3)).1
    rcases hw with (hw | ⟨n, rfl⟩) | ⟨_, ⟨n, rfl⟩, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [hd0_eq, mul_assoc, (hy_pair (by omega : 0 < b + 3)).1]
        exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · rw [hd1_step]; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · rw [hd2_10, mul_assoc, (hy_pair (by omega : 0 < b + 3)).1, hy1_d1]
        exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · rw [hy0_d1_y2, mul_assoc, (hy_pair (by omega : 2 < b + 3)).1]
        exact Or.inl (Or.inr ⟨1 + 1, by dsimp only; rw [ppow_succ, ppow_one]⟩)
    · induction n using PNat.recOn with
      | one =>
        dsimp only; rw [ppow_one, hd1_step]; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      | succ k _ =>
        dsimp only; rw [ppow_succ, mul_assoc, hd1_step, hy0_d1_y2, ← mul_assoc, ← ppow_succ]
        exact Or.inr ⟨ppow d1.1 (k + 1), ⟨k + 1, rfl⟩, rfl⟩
    · dsimp only; rw [mul_assoc, (hy_pair (by omega : 2 < b + 3)).1, ← ppow_succ]
      exact Or.inl (Or.inr ⟨n + 1, rfl⟩)
  have hpow_B : ∀ (n : ℕ+), (2 ≤ (n : ℕ)) → setMulPow gen n ⊆ B := fun n ↦ by
    induction n using PNat.recOn with
    | one => intro h; exfalso; change 2 ≤ 1 at h; omega
    | succ k ih =>
      intro hk _ hx
      rcases mem_setMulPow_succ_iff.mp hx with ⟨u, hu, _, ⟨b, rfl⟩, rfl⟩
      by_cases hk1 : (k : ℕ) = 1
      · rw [(PNat.eq hk1 : k = 1), setMulPow_one] at hu; rcases hu with ⟨a, rfl⟩; exact hy_mul_B a b
      · exact hB_right u b (ih (by have := k.pos; omega) hu)
  have hB_fin : B.Finite :=
    (((Set.finite_singleton _).insert _).insert _).insert _ |>.union (hFinPows d1.1) |>.union
      ((hFinPows d1.1).image _)
  refine ⟨U, (hgen_inf.mono Subsemigroup.subset_closure).to_subtype, hB_fin.subset ?_⟩
  rintro _ ⟨x, hx, z, hz, rfl⟩
  obtain ⟨m, hm⟩ := mem_closure_iff_exists_setMulPow.mp hx
  obtain ⟨n, hn⟩ := mem_closure_iff_exists_setMulPow.mp hz
  refine hpow_B (m + n) (by rw [PNat.add_coe]; have := m.pos; have := n.pos; omega) ?_
  rw [setMulPow_add]; exact ⟨x, hm, z, hn, rfl⟩

private lemma exists_square_zero_of_nil {S : Type*} [Semigroup S] {z x : S}
    (hz : IsZeroElem z) (hx : x ≠ z) (hnil : ∃ n : ℕ+, ppow x n = z) :
    ∃ (k : ℕ+), ppow x k ≠ z ∧ ppow x k * ppow x k = z := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : 0 < n, ppow x ⟨n, hn⟩ = z :=
    let ⟨n, hn⟩ := hnil; ⟨(n : ℕ), n.pos, hn⟩
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  let mPN : ℕ+ := ⟨m, hm_pos⟩
  have hm_ne_one : m ≠ 1 := fun h1 ↦ by
    have hpn : mPN = 1 := PNat.eq h1
    change ppow x mPN = z at hm_eq; rw [hpn, ppow_one] at hm_eq; exact hx hm_eq
  let k : ℕ+ := ⟨m - 1, by omega⟩
  have hk_ne : ppow x k ≠ z := fun hkz ↦
    Nat.find_min hex (by change m - 1 < m; omega) ⟨k.pos, hkz⟩
  have h2k_ge : m ≤ ((k + k : ℕ+) : ℕ) := by rw [PNat.add_coe]; change m ≤ (m - 1) + (m - 1); omega
  have h2k_eq : ppow x (k + k) = z := by
    rcases eq_or_lt_of_le h2k_ge with heq | hlt
    · exact (congrArg (ppow x) (PNat.eq heq.symm)).trans hm_eq
    · let d : ℕ+ := ⟨((k + k : ℕ+) : ℕ) - m, Nat.sub_pos_of_lt hlt⟩
      have hsum : mPN + d = k + k :=
        PNat.eq (by rw [PNat.add_coe]; change m + (((k + k : ℕ+) : ℕ) - m) = _; omega)
      change ppow x mPN = z at hm_eq; rw [← hsum, ppow_add, hm_eq, (hz _).1]
  exact ⟨k, hk_ne, (ppow_add x k k).symm.trans h2k_eq⟩

private lemma exists_infinite_annihilator_step {Q : Type*} [Semigroup Q] {z : Q}
    (hz : IsZeroElem z) (hnil : ∀ x : Q, ∃ n : ℕ+, ppow x n = z)
    (T : Subsemigroup Q) (hT : (T : Set Q).Infinite)
    (b : Q) (hbT : b ∈ T) (hbz : b ≠ z) (hb2 : b * b = z) :
    ∃ c ∈ T, c ≠ z ∧ c * c = z ∧ {y ∈ (T : Set Q) | c * y = z ∧ y * c = z}.Infinite := by
  classical
  have hno_fix_r : ∀ u : Q, u ≠ z → ∀ t : Q, u * t ≠ u := fun u huz t hut ↦ by
    have hpow : ∀ n : ℕ+, u * ppow t n = u := fun n ↦
      PNat.recOn n hut fun _ ih ↦ by rw [ppow_succ, ← mul_assoc, ih, hut]
    obtain ⟨n, hn⟩ := hnil t; have h0 := hpow n; rw [hn, (hz u).2] at h0; exact huz h0.symm
  have hno_fix_l : ∀ u : Q, u ≠ z → ∀ t : Q, t * u ≠ u := fun u huz t htu ↦ by
    have hpow : ∀ n : ℕ+, ppow t n * u = u := fun n ↦
      PNat.recOn n htu fun _ ih ↦ by rw [ppow_succ, mul_assoc, htu, ih]
    obtain ⟨n, hn⟩ := hnil t; have h0 := hpow n; rw [hn, (hz u).1] at h0; exact huz h0.symm
  have h_case_inf_mul : ∀ {R : Type _} [Semigroup R] {zR : R}
      (hzR : IsZeroElem zR) (hnilR : ∀ x : R, ∃ n : ℕ+, ppow x n = zR)
      (U : Subsemigroup R) (a : R) (haU : a ∈ U) (haz : a ≠ zR) (ha2 : a * a = zR),
      ((fun s : R ↦ a * s) '' (U : Set R)).Infinite →
      ∃ c ∈ U, c ≠ zR ∧ c * c = zR ∧ {y ∈ (U : Set R) | c * y = zR ∧ y * c = zR}.Infinite := by
    intro R _ zR hzR hnilR U a haU haz ha2 haU_inf
    by_cases haUa_inf : ((fun s : R ↦ a * s * a) '' (U : Set R)).Infinite
    · refine ⟨a, haU, haz, ha2, haUa_inf.mono ?_⟩
      rintro _ ⟨s, hsU, rfl⟩
      exact ⟨U.mul_mem (U.mul_mem haU hsU) haU,
        by rw [← mul_assoc, ← mul_assoc, ha2, (hzR _).1, (hzR _).1],
        by rw [mul_assoc, ha2, (hzR _).2]⟩
    · have hfin : ((fun s : R ↦ a * s * a) '' (U : Set R)).Finite := Set.not_infinite.mp haUa_inf
      let g : ((fun s : R ↦ a * s) '' (U : Set R)) →
          ((fun s : R ↦ a * s * a) '' (U : Set R)) := fun x ↦
        ⟨x.1 * a, by rcases x.2 with ⟨s, hsU, h⟩; exact ⟨s, hsU, by dsimp only at h ⊢; rw [h]⟩⟩
      obtain ⟨⟨_, s₀, hs₀U, rfl⟩, hfib⟩ :=
        @Finite.exists_infinite_fiber _ _ haU_inf.to_subtype hfin.to_subtype g
      have hF_inf : {y ∈ (fun s : R ↦ a * s) '' (U : Set R) | y * a = a * s₀ * a}.Infinite :=
        (infinite_subtype_val_fiber g _ hfib).mono
          (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w.2, congrArg Subtype.val hw⟩)
      by_cases hc0 : a * s₀ * a = zR
      · refine ⟨a, haU, haz, ha2, hF_inf.mono ?_⟩
        rintro _ ⟨⟨s, hsU, rfl⟩, hya⟩
        exact ⟨U.mul_mem haU hsU, by rw [← mul_assoc, ha2, (hzR _).1], hc0 ▸ hya⟩
      · let c : ℕ+ → R := fun j ↦ a * ppow (s₀ * a) j
        have hc_props : ∀ j : ℕ+, c j ∈ U ∧ c j * a = zR ∧ c j * c j = zR := fun j ↦ by
          have hpowU : ppow (s₀ * a) j ∈ U := PNat.recOn j (U.mul_mem hs₀U haU)
            fun _ ih ↦ by rw [ppow_succ]; exact U.mul_mem ih (U.mul_mem hs₀U haU)
          have hcja : c j * a = zR := by
            change a * ppow (s₀ * a) j * a = zR
            induction j using PNat.recOn with
            | one => rw [ppow_one, mul_assoc, mul_assoc, ha2, (hzR _).2, (hzR _).2]
            | succ k _ => rw [ppow_succ, mul_assoc, mul_assoc, mul_assoc, ha2,
                (hzR _).2, (hzR _).2, (hzR _).2]
          refine ⟨U.mul_mem haU hpowU, hcja, ?_⟩
          calc c j * c j = (c j * a) * ppow (s₀ * a) j := by simp [c, mul_assoc]
            _ = zR := by rw [hcja, (hzR _).1]
        have hyc : ∀ y ∈ (fun s : R ↦ a * s) '' (U : Set R), y * a = a * s₀ * a →
            ∀ j : ℕ+, y * c j = c (j + 1) := by
          rintro _ ⟨s, _, rfl⟩ hya j
          induction j using PNat.recOn with
          | one =>
            calc (a * s) * c 1 = (a * s * a) * (s₀ * a) := by simp [c, mul_assoc]
              _ = (a * s₀ * a) * (s₀ * a) := by rw [hya]
              _ = c (1 + 1) := by simp [c, ppow_succ, mul_assoc]
          | succ k ih =>
            calc (a * s) * c (k + 1) = ((a * s) * c k) * (s₀ * a) := by
                  simp [c, ppow_succ, mul_assoc]
              _ = c (k + 1) * (s₀ * a) := by rw [ih]
              _ = c (k + 1 + 1) := by simp [c, ppow_succ, mul_assoc]
        obtain ⟨M, hM⟩ := hnilR (s₀ * a)
        have hex_j : ∃ j : ℕ, ∃ hj : 0 < j, c ⟨j, hj⟩ = zR :=
          ⟨(M : ℕ), M.pos, by dsimp only [c]; exact (congrArg (a * ·) hM).trans (hzR a).2⟩
        let m := Nat.find hex_j
        obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex_j
        have hm_ne_one : m ≠ 1 := fun h1 ↦ by
          have hpn : (⟨m, hm_pos⟩ : ℕ+) = (1 : ℕ+) := PNat.eq h1
          dsimp only [c] at hm_eq; rw [hpn, ppow_one, ← mul_assoc] at hm_eq; exact hc0 hm_eq
        let j : ℕ+ := ⟨m - 1, by omega⟩
        have hj_ne : c j ≠ zR := fun hjz ↦
          Nat.find_min hex_j (by change m - 1 < m; omega) ⟨j.pos, hjz⟩
        have hj1_eq : c (j + 1) = zR := by
          have hpn : j + 1 = ⟨m, hm_pos⟩ := PNat.eq (by change (m - 1) + 1 = m; omega)
          rw [hpn, hm_eq]
        obtain ⟨hcjU, hcja, hcj2⟩ := hc_props j
        refine ⟨c j, hcjU, hj_ne, hcj2, hF_inf.mono ?_⟩
        rintro _ ⟨⟨s, hsU, rfl⟩, hya⟩
        refine ⟨U.mul_mem haU hsU, ?_, (hyc (a * s) ⟨s, hsU, rfl⟩ hya j).trans hj1_eq⟩
        calc c j * (a * s) = (c j * a) * s := (mul_assoc _ _ _).symm
          _ = zR := by rw [hcja, (hzR _).1]
  by_cases hbT_inf : ((fun s : Q ↦ b * s) '' (T : Set Q)).Infinite
  · exact h_case_inf_mul hz hnil T b hbT hbz hb2 hbT_inf
  by_cases hTb_inf : ((fun s : Q ↦ s * b) '' (T : Set Q)).Infinite
  · let zOp : MulOpposite Q := MulOpposite.op z
    have hzOp : IsZeroElem zOp := fun x ↦
      ⟨congrArg MulOpposite.op (hz x.unop).2, congrArg MulOpposite.op (hz x.unop).1⟩
    have hppowOp :
        ∀ (y : Q) (n : ℕ+), ppow (MulOpposite.op y) n = MulOpposite.op (ppow y n) := fun y n ↦
      PNat.recOn n (by simp [ppow_one]) fun k ih ↦ by
        rw [add_comm k 1, ppow_add, ppow_one, ih, add_comm 1 k, ppow_succ]; rfl
    have hnilOp : ∀ x : MulOpposite Q, ∃ n : ℕ+, ppow x n = zOp := fun x ↦
      let ⟨n, hn⟩ := hnil x.unop; ⟨n, by rw [← MulOpposite.op_unop x, hppowOp, hn]⟩
    let TOp : Subsemigroup (MulOpposite Q) :=
      { carrier := MulOpposite.op '' (T : Set Q)
        mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨y * x, T.mul_mem hy hx, rfl⟩ }
    have hOp_inf : ((fun s : MulOpposite Q ↦ MulOpposite.op b * s) ''
        (TOp : Set (MulOpposite Q))).Infinite :=
      (hTb_inf.image MulOpposite.op_injective.injOn).mono (by
        rintro _ ⟨_, ⟨s, hsT, rfl⟩, rfl⟩; exact ⟨MulOpposite.op s, ⟨s, hsT, rfl⟩, rfl⟩)
    obtain ⟨_, ⟨c, hcT, rfl⟩, hcOpz, hcOp2, hAnnOp⟩ :=
      h_case_inf_mul hzOp hnilOp TOp (MulOpposite.op b) ⟨b, hbT, rfl⟩
        (fun h ↦ hbz (MulOpposite.op_injective h)) (congrArg MulOpposite.op hb2) hOp_inf
    refine ⟨c, hcT, fun h ↦ hcOpz (congrArg MulOpposite.op h), MulOpposite.op_injective hcOp2,
      (hAnnOp.image MulOpposite.unop_injective.injOn).mono ?_⟩
    rintro _ ⟨_, ⟨⟨y, hyT, rfl⟩, h1, h2⟩, rfl⟩
    exact ⟨hyT, MulOpposite.op_injective h2, MulOpposite.op_injective h1⟩
  · have hbT_fin : ((fun s : Q ↦ b * s) '' (T : Set Q)).Finite := Set.not_infinite.mp hbT_inf
    have hTb_fin : ((fun s : Q ↦ s * b) '' (T : Set Q)).Finite := Set.not_infinite.mp hTb_inf
    have h_find_left : ∃ a₁ ∈ T, a₁ ≠ z ∧ a₁ * a₁ = z ∧
        {y ∈ (T : Set Q) | a₁ * y = z}.Infinite ∧
        ((fun s : Q ↦ s * a₁) '' (T : Set Q)).Finite := by
      let P : Set Q := ((fun s : Q ↦ b * s) '' (T : Set Q)) \ {z}
      by_cases hP_empty : P = ∅
      · refine ⟨b, hbT, hbz, hb2, hT.mono fun y hyT ↦ ⟨hyT, ?_⟩, hTb_fin⟩
        by_contra hne; have hmem : b * y ∈ P := ⟨⟨y, hyT, rfl⟩, hne⟩
        rw [hP_empty] at hmem; exact hmem
      · have hex1 : ∃ n : ℕ, ∃ x ∈ P, Nat.card ((fun s : Q ↦ x * s) '' (T : Set Q)) = n :=
          let ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hP_empty; ⟨_, x, hx, rfl⟩
        obtain ⟨_, ⟨⟨s₁, hs₁T, rfl⟩, ha'z⟩, ha'_card⟩ := Nat.find_spec hex1
        dsimp only at ha'_card ha'z
        obtain ⟨k₁, ha₁z, ha₁2⟩ := exists_square_zero_of_nil hz ha'z (hnil (b * s₁))
        let a₁ := ppow (b * s₁) k₁
        have hpow_bs1_T : ∀ n : ℕ+, ppow (b * s₁) n ∈ T := fun n ↦
          PNat.recOn n (T.mul_mem hbT hs₁T)
            fun _ ih ↦ by rw [ppow_succ]; exact T.mul_mem ih (T.mul_mem hbT hs₁T)
        have hpow_bs1_sub : ∀ n : ℕ+,
            ((fun s : Q ↦ ppow (b * s₁) n * s) '' (T : Set Q)) ⊆
              ((fun s : Q ↦ (b * s₁) * s) '' (T : Set Q)) := by
          intro n _ ⟨s, hsT, h_eq⟩; subst h_eq; revert s
          induction n using PNat.recOn with
          | one => intro s hsT; exact ⟨s, hsT, by simp⟩
          | succ r _ =>
            intro s hsT
            have hadd : ppow (b * s₁) (r + 1) = (b * s₁) * ppow (b * s₁) r := by
              rw [add_comm r 1, ppow_add, ppow_one]
            exact ⟨ppow (b * s₁) r * s, T.mul_mem (hpow_bs1_T r) hsT, by simp [hadd, mul_assoc]⟩
        have ha₁_sub : ((fun s : Q ↦ a₁ * s) '' (T : Set Q)) ⊆
            ((fun s : Q ↦ (b * s₁) * s) '' (T : Set Q)) := hpow_bs1_sub k₁
        have himg_bs1_fin : ((fun s : Q ↦ (b * s₁) * s) '' (T : Set Q)).Finite :=
          hbT_fin.subset (by
            rintro _ ⟨s, hsT, h_eq⟩; dsimp only at h_eq
            exact ⟨s₁ * s, T.mul_mem hs₁T hsT, by rw [← h_eq, mul_assoc]⟩)
        have hmin : ∀ d ∈ P, ¬ Nat.card ((fun s : Q ↦ d * s) '' (T : Set Q)) <
            Nat.card ((fun s : Q ↦ a₁ * s) '' (T : Set Q)) := fun d hd hlt ↦
          Nat.find_min hex1
            (ha'_card ▸ lt_of_lt_of_le hlt (Set.ncard_le_ncard ha₁_sub himg_bs1_fin))
            ⟨d, hd, rfl⟩
        have himg_fin : ((fun s : Q ↦ a₁ * s) '' (T : Set Q)).Finite :=
          himg_bs1_fin.subset ha₁_sub
        have hpow_bs1_rsub : ∀ n : ℕ+,
            ((fun s : Q ↦ s * ppow (b * s₁) n) '' (T : Set Q)) ⊆
              ((fun s : Q ↦ s * (b * s₁)) '' (T : Set Q)) := by
          intro n _ ⟨s, hsT, h_eq⟩; subst h_eq; revert s
          induction n using PNat.recOn with
          | one => intro s hsT; exact ⟨s, hsT, by simp⟩
          | succ r _ => intro s hsT; exact ⟨s * ppow (b * s₁) r,
              T.mul_mem hsT (hpow_bs1_T r), by dsimp; rw [ppow_succ, mul_assoc]⟩
        have hTa₁_fin : ((fun s : Q ↦ s * a₁) '' (T : Set Q)).Finite :=
          ((hTb_fin.image (fun u : Q ↦ u * s₁)).subset (by
            rintro _ ⟨s, hsT, h_eq⟩; dsimp only at h_eq
            exact ⟨s * b, ⟨s, hsT, rfl⟩, by dsimp only; rw [← h_eq, mul_assoc]⟩)).subset
            (hpow_bs1_rsub k₁)
        refine ⟨a₁, hpow_bs1_T k₁, ha₁z, ha₁2, ?_, hTa₁_fin⟩
        by_contra hL_not_inf
        let D₁ : Set Q := (T : Set Q) \ {y ∈ (T : Set Q) | a₁ * y = z}
        have hdiff_inf : D₁.Infinite := hT.sdiff (Set.not_infinite.mp hL_not_inf)
        let g : D₁ → ((fun s : Q ↦ a₁ * s) '' (T : Set Q)) := fun y ↦ ⟨a₁ * y.1, y.1, y.2.1, rfl⟩
        obtain ⟨⟨_, s₂, hs₂T, rfl⟩, hfib⟩ :=
          @Finite.exists_infinite_fiber _ _ hdiff_inf.to_subtype himg_fin.to_subtype g
        obtain ⟨y₀, hy₀⟩ := hfib.nonempty
        have hdz : a₁ * s₂ ≠ z := fun h0 ↦ y₀.2.2 ⟨y₀.2.1,
          (congrArg Subtype.val hy₀ : a₁ * y₀.1 = a₁ * s₂).trans h0⟩
        have ha₁_mul_mem : ∀ s ∈ T, a₁ * s ∈ (fun u : Q ↦ b * u) '' (T : Set Q) := fun s hsT ↦
          ha₁_sub ⟨s, hsT, rfl⟩ |> fun ⟨u, huT, hu⟩ ↦ ⟨s₁ * u, T.mul_mem hs₁T huT, by
            dsimp only at hu ⊢; rw [← hu, mul_assoc]⟩
        have hsub : ((fun s : Q ↦ (a₁ * s₂) * s) '' (T : Set Q)) ⊆
            ((fun s : Q ↦ a₁ * s) '' (T : Set Q)) := by
          rintro _ ⟨s, hsT, h_eq⟩; dsimp only at h_eq
          exact ⟨s₂ * s, T.mul_mem hs₂T hsT, by dsimp only; rw [← h_eq, mul_assoc]⟩
        refine hmin _ ⟨ha₁_mul_mem s₂ hs₂T, hdz⟩
          (Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩) himg_fin)
        rcases (heq ▸ ⟨s₂, hs₂T, rfl⟩ : a₁ * s₂ ∈ (fun s : Q ↦ (a₁ * s₂) * s) '' (T : Set Q)) with
          ⟨s, _, hs⟩
        exact hno_fix_r _ hdz s hs
    obtain ⟨a₁, ha₁T, ha₁z, ha₁2, hL₁_inf, hTa₁_fin⟩ := h_find_left
    let L₁ : Subsemigroup Q :=
      { carrier := {y ∈ (T : Set Q) | a₁ * y = z}
        mul_mem' := fun hu hv ↦ ⟨T.mul_mem hu.1 hv.1, by rw [← mul_assoc, hu.2, (hz _).1]⟩ }
    have hL₁a₁_fin : ((fun s : Q ↦ s * a₁) '' (L₁ : Set Q)).Finite :=
      hTa₁_fin.subset (by rintro _ ⟨s, hsL, rfl⟩; exact ⟨s, hsL.1, rfl⟩)
    let P₂ : Set Q := ((fun s : Q ↦ s * a₁) '' (L₁ : Set Q)) \ {z}
    by_cases hP₂_empty : P₂ = ∅
    · refine ⟨a₁, ha₁T, ha₁z, ha₁2, hL₁_inf.mono fun y hyL ↦ ?_⟩
      have hyL' : y ∈ T ∧ a₁ * y = z := hyL
      refine ⟨hyL'.1, hyL'.2, ?_⟩
      by_contra hne; have hmem : y * a₁ ∈ P₂ := ⟨⟨y, hyL, rfl⟩, hne⟩
      rw [hP₂_empty] at hmem; exact hmem
    · have hex2 : ∃ n : ℕ, ∃ x ∈ P₂, Nat.card ((fun s : Q ↦ s * x) '' (L₁ : Set Q)) = n :=
        let ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hP₂_empty; ⟨_, x, hx, rfl⟩
      obtain ⟨_, ⟨⟨t₁, ht₁L, rfl⟩, hcz⟩, hc_card⟩ := Nat.find_spec hex2
      dsimp only at hc_card hcz
      obtain ⟨k₂, hckz, hck2⟩ := exists_square_zero_of_nil hz hcz (hnil (t₁ * a₁))
      let ck := ppow (t₁ * a₁) k₂
      have htaL : t₁ * a₁ ∈ L₁ := ⟨T.mul_mem ht₁L.1 ha₁T, by rw [← mul_assoc, ht₁L.2, (hz _).1]⟩
      have hpow_ta_L : ∀ n : ℕ+, ppow (t₁ * a₁) n ∈ L₁ := fun n ↦
        PNat.recOn n htaL fun _ ih ↦ by rw [ppow_succ]; exact L₁.mul_mem ih htaL
      have hpow_ta_sub : ∀ n : ℕ+,
          ((fun s : Q ↦ s * ppow (t₁ * a₁) n) '' (L₁ : Set Q)) ⊆
            ((fun s : Q ↦ s * (t₁ * a₁)) '' (L₁ : Set Q)) := by
        intro n _ ⟨s, hsL, h_eq⟩; subst h_eq; revert s
        induction n using PNat.recOn with
        | one => intro s hsL; exact ⟨s, hsL, by simp⟩
        | succ r _ => intro s hsL; exact ⟨s * ppow (t₁ * a₁) r,
            L₁.mul_mem hsL (hpow_ta_L r), by dsimp; rw [ppow_succ, mul_assoc]⟩
      have hck_sub : ((fun s : Q ↦ s * ck) '' (L₁ : Set Q)) ⊆
          ((fun s : Q ↦ s * (t₁ * a₁)) '' (L₁ : Set Q)) := hpow_ta_sub k₂
      have himg_ta_fin : ((fun s : Q ↦ s * (t₁ * a₁)) '' (L₁ : Set Q)).Finite :=
        hL₁a₁_fin.subset (by
          rintro _ ⟨s, hsL, h_eq⟩; dsimp only at h_eq
          exact ⟨s * t₁, L₁.mul_mem hsL ht₁L, by dsimp only; rw [← h_eq, mul_assoc]⟩)
      have hmin₂ : ∀ d ∈ P₂, ¬ Nat.card ((fun s : Q ↦ s * d) '' (L₁ : Set Q)) <
          Nat.card ((fun s : Q ↦ s * ck) '' (L₁ : Set Q)) := fun d hd hlt ↦
        Nat.find_min hex2 (hc_card ▸ lt_of_lt_of_le hlt (Set.ncard_le_ncard hck_sub himg_ta_fin))
          ⟨d, hd, rfl⟩
      have himg₂_fin : ((fun s : Q ↦ s * ck) '' (L₁ : Set Q)).Finite :=
        himg_ta_fin.subset hck_sub
      refine ⟨ck, (hpow_ta_L k₂).1, hckz, hck2, ?_⟩
      by_contra hR_not_inf
      have hck_mul_L : ∀ y ∈ L₁, ck * y = z := fun y hyL ↦ by
        have hyL' : y ∈ T ∧ a₁ * y = z := hyL
        dsimp only [ck]
        induction k₂ using PNat.recOn with
        | one => rw [ppow_one, mul_assoc, hyL'.2, (hz _).2]
        | succ _ _ => rw [ppow_succ, mul_assoc, mul_assoc, hyL'.2, (hz _).2, (hz _).2]
      have hR_sub_not_inf : ¬ {y ∈ (L₁ : Set Q) | y * ck = z}.Infinite := fun hinf ↦
        hR_not_inf (hinf.mono fun y hy ↦ by
          have hy' : y ∈ L₁ ∧ y * ck = z := hy
          have hyL' : y ∈ T ∧ a₁ * y = z := hy'.1
          exact ⟨hyL'.1, hck_mul_L y hy'.1, hy'.2⟩)
      let D₂ : Set Q := (L₁ : Set Q) \ {y ∈ (L₁ : Set Q) | y * ck = z}
      have hdiff₂_inf : D₂.Infinite := hL₁_inf.sdiff (Set.not_infinite.mp hR_sub_not_inf)
      let g₂ : D₂ → ((fun s : Q ↦ s * ck) '' (L₁ : Set Q)) := fun y ↦ ⟨y.1 * ck, y.1, y.2.1, rfl⟩
      obtain ⟨⟨_, t₂, ht₂L, rfl⟩, hfib₂⟩ :=
        @Finite.exists_infinite_fiber _ _ hdiff₂_inf.to_subtype himg₂_fin.to_subtype g₂
      obtain ⟨y₀, hy₀⟩ := hfib₂.nonempty
      have hdz : t₂ * ck ≠ z := fun h0 ↦ y₀.2.2 ⟨y₀.2.1,
        (congrArg Subtype.val hy₀ : y₀.1 * ck = t₂ * ck).trans h0⟩
      have hck_mul_mem : ∀ s ∈ L₁, s * ck ∈ (fun u : Q ↦ u * a₁) '' (L₁ : Set Q) := fun s hsL ↦
        hck_sub ⟨s, hsL, rfl⟩ |> fun ⟨u, huL, hu⟩ ↦ ⟨u * t₁, L₁.mul_mem huL ht₁L, by
          dsimp only at hu ⊢; rw [← hu, mul_assoc]⟩
      have hsub₂ : ((fun s : Q ↦ s * (t₂ * ck)) '' (L₁ : Set Q)) ⊆
          ((fun s : Q ↦ s * ck) '' (L₁ : Set Q)) := by
        rintro _ ⟨s, hsL, h_eq⟩; dsimp only at h_eq
        exact ⟨s * t₂, L₁.mul_mem hsL ht₂L, by dsimp only; rw [← h_eq, mul_assoc]⟩
      refine hmin₂ _ ⟨hck_mul_mem t₂ ht₂L, hdz⟩
        (Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub₂, fun heq ↦ ?_⟩) himg₂_fin)
      rcases (heq ▸ ⟨t₂, ht₂L, rfl⟩ : t₂ * ck ∈ (fun s : Q ↦ s * (t₂ * ck)) '' (L₁ : Set Q)) with
        ⟨s, _, hs⟩
      exact hno_fix_l _ hdz s hs

/-- **Levitzki–Shevrin nil semigroup theorem**: every infinite nil semigroup contains an
infinite subsemigroup $T$ whose product set $T^2 = \{x y \mid x, y \in T\}$ is finite. -/
theorem IsNilSemigroup.exists_infinite_mul_finite {Q : Type*} [Semigroup Q] [Infinite Q]
    (hQ : IsNilSemigroup Q) :
    ∃ T : Subsemigroup Q, Infinite T ∧ {w : Q | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
  classical
  obtain ⟨z, hz, hnil⟩ := hQ
  have hFinPows : ∀ x : Q, (Set.range (fun n : ℕ+ ↦ ppow x n)).Finite := fun x ↦ by
    obtain ⟨n, hn⟩ := hnil x
    refine ((Set.finite_univ.image (fun i : Fin (n : ℕ) ↦
      ppow x ⟨i.1 + 1, Nat.succ_pos i.1⟩)).insert z).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hlt : (k : ℕ) ≤ (n : ℕ)
    · refine Or.inr ⟨⟨(k : ℕ) - 1, by have := k.pos; omega⟩, Set.mem_univ _, ?_⟩
      dsimp only
      have hpn : (⟨((k : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = k :=
        PNat.eq (by have := k.pos; dsimp; omega)
      rw [hpn]
    · refine Or.inl ?_; dsimp only
      let d : ℕ+ := ⟨(k : ℕ) - (n : ℕ), by omega⟩
      have hsum : n + d = k := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
      rw [← hsum, ppow_add, hn, (hz _).1]
  by_contra hNo
  have hSqInf : ∀ Y : Set Q, Y.Infinite → {w : Q | ∃ x ∈ Y, ∃ y ∈ Y, x * y = w}.Infinite :=
    fun Y hY hFin ↦ hNo (exists_infinite_subsemigroup_mul_finite_of_finite_sq_set hFinPows hY hFin)
  let State := {F : Finset Q //
    (∀ a ∈ F, a ≠ z) ∧
    (∀ a ∈ F, ∀ b ∈ F, a * b ∈ insert z (F : Set Q)) ∧
    {y : Q | ∀ a ∈ F, a * y = z ∧ y * a = z}.Infinite}
  have hStep : ∀ st : State, ∃ c : Q, ∃ st' : State,
      c ∉ st.1 ∧ (∀ a ∈ st.1, a * c = z ∧ c * a = z) ∧ st'.1 = insert c st.1 := by
    intro st
    let T : Subsemigroup Q := ⟨{y : Q | ∀ a ∈ st.1, a * y = z ∧ y * a = z}, fun hu hv a ha ↦
      ⟨by rw [← mul_assoc, (hu a ha).1, (hz _).1], by rw [mul_assoc, (hv a ha).2, (hz _).2]⟩⟩
    have hT_inf : (T : Set Q).Infinite := st.2.2.2
    let I : Set T := {y : T | (y : Q) ∈ insert z (st.1 : Set Q)}
    have hI_ideal : IsTwoSidedIdeal I :=
      ⟨fun s y hy ↦ Or.inl (hy.elim (fun hyz ↦ by change (s : Q) * (y : Q) = z; rw [hyz, (hz _).2])
        fun hya ↦ (s.2 (y : Q) hya).2),
       fun y s hy ↦ Or.inl (hy.elim (fun hyz ↦ by change (y : Q) * (s : Q) = z; rw [hyz, (hz _).1])
        fun hya ↦ (s.2 (y : Q) hya).1)⟩
    have hI_fin : I.Finite :=
      ((st.1.finite_toSet.insert z).preimage Subtype.val_injective.injOn).subset fun _ h ↦ h
    have hI_ne : I.Nonempty := ⟨⟨z, fun _ _ ↦ ⟨(hz _).2, (hz _).1⟩⟩, Or.inl rfl⟩
    let Q' := ReesQuotient hI_ideal
    let z' : Q' := reesZero hI_ideal hI_ne
    have hz' : IsZeroElem z' := isZeroElem_reesZero hI_ideal hI_ne
    have hnil' : ∀ q : Q', ∃ n : ℕ+, ppow q n = z' := fun q ↦ by
      induction q using ReesQuotient.inductionOn with
      | h y =>
        obtain ⟨n, hn⟩ := hnil (y : Q)
        refine ⟨n, ?_⟩
        rw [← map_ppow, reesMk_eq_reesZero_iff]; exact Or.inl (by rw [coe_ppow, hn])
    have : Infinite T := hT_inf.to_subtype
    have hIc_inf : (Iᶜ : Set T).Infinite :=
      (Set.infinite_univ.sdiff hI_fin).mono fun _ h ↦ ((Set.mem_sdiff _).mp h).2
    have hQ'_inf : (Set.univ : Set Q').Infinite :=
      (hIc_inf.image (reesMk_injOn_compl hI_ideal)).mono (Set.subset_univ _)
    obtain ⟨b', hb'⟩ := (hQ'_inf.sdiff (Set.finite_singleton z')).nonempty
    obtain ⟨k, hkz', hk2'⟩ := exists_square_zero_of_nil hz' hb'.2 (hnil' b')
    obtain ⟨c', _, hc'z', hc'2, hAnn'_inf⟩ :=
      exists_infinite_annihilator_step hz' hnil' ⊤ hQ'_inf (ppow b' k) trivial hkz' hk2'
    obtain ⟨y_c, hy_c⟩ := reesMk_surjective hI_ideal c'
    rw [← hy_c] at hc'z' hc'2 hAnn'_inf
    have hyc_not_I : y_c ∉ I := fun hI ↦ hc'z' ((reesMk_eq_reesZero_iff hI_ne).mpr hI)
    let c : Q := y_c.1
    have hc2_I : y_c * y_c ∈ I :=
      (reesMk_eq_reesZero_iff hI_ne).mp ((map_mul (reesMk hI_ideal) y_c y_c).trans hc'2)
    let S' : Set T := (reesMk hI_ideal) ⁻¹'
      {q : Q' | reesMk hI_ideal y_c * q = z' ∧ q * reesMk hI_ideal y_c = z'}
    have hS'_inf : S'.Infinite := fun hfin ↦ by
      have himg : ((reesMk hI_ideal) '' S').Finite := hfin.image _
      rw [Set.image_preimage_eq _ (reesMk_surjective hI_ideal)] at himg
      exact hAnn'_inf (himg.subset fun _ h ↦ h.2)
    let I0 : Set Q := insert z (st.1 : Set Q)
    have : Finite I0 := (st.1.finite_toSet.insert z).to_subtype
    let g : S' → I0 × I0 := fun y ↦
      ⟨⟨c * (y.1 : Q), (reesMk_eq_reesZero_iff hI_ne).mp ((map_mul _ y_c y.1).trans y.2.1)⟩,
       ⟨(y.1 : Q) * c, (reesMk_eq_reesZero_iff hI_ne).mp ((map_mul _ y.1 y_c).trans y.2.2)⟩⟩
    obtain ⟨⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩, hfib⟩ :=
      @Finite.exists_infinite_fiber _ _ hS'_inf.to_subtype inferInstance g
    let S0 : Set Q := {y : Q | ∃ hy : y ∈ T, c * y = u₁ ∧ y * c = u₂}
    have hS0_inf : S0.Infinite :=
      ((infinite_subtype_val_fiber g _ hfib).image Subtype.val_injective.injOn).mono
        (by rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w.1.2,
          congrArg (fun p : I0 × I0 ↦ p.1.1) hw, congrArg (fun p : I0 × I0 ↦ p.2.1) hw⟩)
    have hS0_sq_sub : {w : Q | ∃ x ∈ S0, ∃ y ∈ S0, x * y = w} ⊆
        {y : Q | ∀ a ∈ insert c st.1, a * y = z ∧ y * a = z} := by
      rintro _ ⟨x, ⟨hxT, hcx, _⟩, y, ⟨hyT, _, hyc⟩, rfl⟩ a ha
      rcases Finset.mem_insert.mp ha with rfl | haF
      · exact ⟨by rw [← mul_assoc, hcx]; exact hu₁.elim (fun h ↦ h ▸ (hz y).1) (hyT u₁ · |>.1),
               by rw [mul_assoc, hyc]; exact hu₂.elim (fun h ↦ h ▸ (hz x).2) (hxT u₂ · |>.2)⟩
      · exact ⟨by rw [← mul_assoc, (hxT a haF).1, (hz y).1],
               by rw [mul_assoc, (hyT a haF).2, (hz x).2]⟩
    refine ⟨c, ⟨insert c st.1, fun a ha ↦ (Finset.mem_insert.mp ha).elim
        (fun h hcz ↦ hyc_not_I (Or.inl (h.symm.trans hcz))) (st.2.1 a),
      ?_, (hSqInf S0 hS0_inf).mono hS0_sq_sub⟩, fun hcF ↦ hyc_not_I (Or.inr hcF), y_c.2, rfl⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haF <;>
        rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact Or.imp_right (fun h ↦ Finset.mem_insert_of_mem h) hc2_I
      · exact Or.inl (y_c.2 b hbF).2
      · exact Or.inl (y_c.2 a haF).1
      · exact Or.imp_right (fun h ↦ Finset.mem_insert_of_mem h) (st.2.2.1 a haF b hbF)
  let st₀ : State := ⟨∅, by simp, by simp, by simpa using Set.infinite_univ⟩
  let seq : ℕ → State := Nat.rec st₀ (fun _ st ↦ (hStep st).choose_spec.choose)
  let c : ℕ → Q := fun n ↦ (hStep (seq n)).choose
  have hseq_eq : ∀ n : ℕ, (seq (n + 1)).1 = insert (c n) (seq n).1 :=
    fun n ↦ (hStep (seq n)).choose_spec.choose_spec.2.2
  have hc_not_mem : ∀ n : ℕ, c n ∉ (seq n).1 :=
    fun n ↦ (hStep (seq n)).choose_spec.choose_spec.1
  have hc_in_T : ∀ n : ℕ, ∀ a ∈ (seq n).1, a * c n = z ∧ c n * a = z :=
    fun n ↦ (hStep (seq n)).choose_spec.choose_spec.2.1
  have hseq_sub : ∀ {m n : ℕ}, m ≤ n → (seq m).1 ⊆ (seq n).1 := by
    intro m n hmn; induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => rw [hseq_eq]; exact ih.trans (Finset.subset_insert _ _)
  have hc_mem_succ : ∀ n : ℕ, c n ∈ (seq (n + 1)).1 := fun n ↦ by
    rw [hseq_eq]; exact Finset.mem_insert_self _ _
  have hc_inj : Function.Injective c := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd (hmn ▸ hseq_sub (Nat.succ_le_of_lt hlt) (hc_mem_succ m)) (hc_not_mem n)
    · rfl
    · exact absurd (hmn.symm ▸ hseq_sub (Nat.succ_le_of_lt hgt) (hc_mem_succ n)) (hc_not_mem m)
  have hc_ne_z : ∀ n : ℕ, c n ≠ z := fun n ↦ (seq (n + 1)).2.1 (c n) (hc_mem_succ n)
  have hc_ann : ∀ {m n : ℕ}, m < n → c m * c n = z ∧ c n * c m = z := fun hmn ↦
    hc_in_T _ (c _) (hseq_sub (Nat.succ_le_of_lt hmn) (hc_mem_succ _))
  have hc_sq_in : ∀ n : ℕ, c n * c n = z ∨ ∃ k < n, c n * c n = c k := fun n ↦ by
    rcases (seq (n + 1)).2.2.1 (c n) (hc_mem_succ n) (c n) (hc_mem_succ n) with hz_eq | hF
    · exact Or.inl hz_eq
    · rw [hseq_eq, Finset.coe_insert, Set.mem_insert_iff] at hF
      rcases hF with heq | hF'
      · exfalso; obtain ⟨M, hM⟩ := hnil (c n)
        have hfix : ∀ m : ℕ+, ppow (c n) m = c n := fun m ↦ PNat.recOn m (ppow_one _)
          fun _ ih ↦ by rw [ppow_succ, ih, heq]
        exact hc_ne_z n ((hfix M).symm.trans hM)
      · have hex_k : ∀ m : ℕ, c n * c n ∈ ((seq m).1 : Set Q) → ∃ k < m, c k = c n * c n := by
          intro m hm; induction m with
          | zero => simp [seq, st₀] at hm
          | succ r ih =>
            rw [hseq_eq, Finset.coe_insert, Set.mem_insert_iff] at hm
            rcases hm with h_eq | h_prev
            · exact ⟨r, Nat.lt_succ_self r, h_eq.symm⟩
            · obtain ⟨k, hk, hck⟩ := ih h_prev; exact ⟨k, Nat.lt_succ_of_lt hk, hck⟩
        obtain ⟨k, hk, hck⟩ := hex_k n hF'; exact Or.inr ⟨k, hk, hck.symm⟩
  let Sz : Set ℕ := {n : ℕ | c n * c n = z}
  by_cases hSz_inf : Sz.Infinite
  · let C := insert z (c '' Sz)
    have hC_sq : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ ({z} : Set Q) := by
      rintro x (hx | ⟨m, hm, rfl⟩) y (hy | ⟨n, _, rfl⟩)
      · rw [hx, hy]; exact (hz z).1
      · rw [hx]; exact (hz _).1
      · rw [hy]; exact (hz _).2
      · by_cases hmn : m = n
        · subst hmn; exact hm
        · rcases lt_or_gt_of_ne hmn with hlt | hgt
          · exact (hc_ann hlt).1
          · exact (hc_ann hgt).2
    exact hNo ⟨⟨C, fun hx hy ↦ Set.mem_singleton_iff.mp (hC_sq _ hx _ hy) ▸ Or.inl rfl⟩,
      ((hSz_inf.image hc_inj.injOn).mono (Set.subset_insert z _)).to_subtype,
      (Set.finite_singleton z).subset (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hC_sq x hx y hy)⟩
  · have hSz_fin : Sz.Finite := Set.not_infinite.mp hSz_inf
    have hSc_inf : (Szᶜ : Set ℕ).Infinite :=
      (Set.infinite_univ.sdiff hSz_fin).mono fun _ h ↦ ((Set.mem_sdiff _).mp h).2
    have h_sq_in_Sz : ∀ n ∈ (Szᶜ : Set ℕ), ∃ k : Sz, c n * c n = c k.1 := fun n hn ↦ by
      rcases hc_sq_in n with h0 | ⟨k, hkn, hck⟩
      · exact absurd h0 hn
      · refine ⟨⟨k, ?_⟩, hck⟩
        change c k * c k = z
        calc c k * c k = (c n * c n) * c k := by rw [hck]
          _ = z := by rw [mul_assoc, (hc_ann hkn).2, (hz _).2]
    let f : (Szᶜ : Set ℕ) → Sz := fun n ↦ (h_sq_in_Sz n.1 n.2).choose
    obtain ⟨k₀, hfib⟩ := @Finite.exists_infinite_fiber _ _ hSc_inf.to_subtype hSz_fin.to_subtype f
    let M : Set ℕ := {n : ℕ | ∃ hn : n ∈ (Szᶜ : Set ℕ), f ⟨n, hn⟩ = k₀}
    have hM_inf : M.Infinite :=
      (infinite_subtype_val_fiber f k₀ hfib).mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩)
    have hM_sq : ∀ n ∈ M, c n * c n = c k₀.1 := by
      rintro n ⟨hn, rfl⟩; exact (h_sq_in_Sz n hn).choose_spec
    have hk₀_not_M : k₀.1 ∉ M := fun hkM ↦ hc_ne_z k₀.1 ((hM_sq k₀.1 hkM).symm.trans k₀.2)
    let C := insert z (insert (c k₀.1) (c '' M))
    have hC_sq : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ ({z, c k₀.1} : Set Q) := by
      have hne_ann : ∀ {a b : ℕ}, a ≠ b → c a * c b = z := fun hab ↦
        (lt_or_gt_of_ne hab).elim (fun h ↦ (hc_ann h).1) (fun h ↦ (hc_ann h).2)
      rintro x (hx | hx | ⟨m, hm, rfl⟩) y (hy | hy | ⟨n, hn, rfl⟩)
      · rw [hx, hy]; exact Or.inl (hz z).1
      · rw [hx, hy]; exact Or.inl (hz _).1
      · rw [hx]; exact Or.inl (hz _).1
      · rw [hx, hy]; exact Or.inl (hz _).2
      · rw [hx, hy]; exact Or.inl k₀.2
      · rw [hx]; exact Or.inl (hne_ann fun h ↦ hk₀_not_M (h ▸ hn))
      · rw [hy]; exact Or.inl (hz _).2
      · rw [hy]; exact Or.inl (hne_ann fun h ↦ hk₀_not_M (h.symm ▸ hm))
      · by_cases hmn : m = n
        · subst hmn; exact Or.inr (hM_sq m hm)
        · exact Or.inl (hne_ann hmn)
    exact hNo ⟨⟨C, fun hx hy ↦ (hC_sq _ hx _ hy).elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩,
      ((hM_inf.image hc_inj.injOn).mono
        ((Set.subset_insert _ _).trans (Set.subset_insert _ _))).to_subtype,
      ({z, c k₀.1} : Set Q).toFinite.subset
        (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hC_sq x hx y hy)⟩

end LevitzkiShevrin

/-! ### 3. Shevrin's Reduction for Periodic Semigroups with Finitely Many Idempotents -/

section PeriodicReduction

private lemma ppow_mul_eq_of_comm_of_isIdempotentElem {S : Type*} [Semigroup S] {e x : S}
    (he : IsIdempotentElem e) (hcomm : e * x = x * e) (k : ℕ+) :
    ppow (e * x) k = e * ppow x k ∧ ppow (x * e) k = ppow x k * e :=
  PNat.recOn k ⟨rfl, rfl⟩ fun r ih ↦ by
    have hrc : e * ppow x r = ppow x r * e := by rw [← ih.1, ← ih.2, hcomm]
    exact ⟨by rw [ppow_succ, ih.1, ← mul_assoc, mul_assoc e (ppow x r) e, ← hrc,
        ← mul_assoc e e, he.eq, mul_assoc, ← ppow_succ],
      by rw [ppow_succ, ih.2, ← mul_assoc, mul_assoc (ppow x r) e x, hcomm,
        ← mul_assoc (ppow x r), ← ppow_succ, mul_assoc, he.eq]⟩

private lemma mul_mem_greenHClass_of_ppow_eq {S : Type*} [Semigroup S] {e x : S}
    (he : IsIdempotentElem e) {n : ℕ+} (hn : ppow x n = e) :
    e * x = x * e ∧ e * x ∈ greenHClass e := by
  have hcomm : e * x = x * e := by rw [← hn, ← ppow_succ, add_comm n 1, ppow_add, ppow_one]
  have hpow : ppow (e * x) n = e := by
    rw [(ppow_mul_eq_of_comm_of_isIdempotentElem he hcomm n).1, hn, he.eq]
  have hppow_le : ∀ (y : S) (k : ℕ+), GreenLLE (ppow y k) y ∧ GreenRLE (ppow y k) y := fun y k ↦
    PNat.recOn k ⟨GreenLLE.refl y, GreenRLE.refl y⟩ fun r _ ↦
      ⟨by rw [ppow_succ]; exact greenLLE_mul_left (ppow y r) y,
       by rw [add_comm r 1, ppow_add, ppow_one]; exact greenRLE_mul_right y (ppow y r)⟩
  exact ⟨hcomm,
    ⟨hcomm.symm ▸ greenLLE_mul_left x e, by have h := (hppow_le (e * x) n).1; rwa [hpow] at h⟩,
    ⟨greenRLE_mul_right e x, by have h := (hppow_le (e * x) n).2; rwa [hpow] at h⟩⟩

private lemma ppow_card_greenHClass_eq {S : Type*} [Semigroup S] {e u : S}
    (he : IsIdempotentElem e) (hHe : (greenHClass e).Finite) (hu : u ∈ greenHClass e) :
    ppow u ⟨Nat.card (greenHClass e),
      @Nat.card_pos _ ⟨⟨e, mem_greenHClass_self e⟩⟩ hHe.to_subtype⟩ = e := by
  let H := greenHClass e
  have hFinH : Finite H := hHe.to_subtype
  have hNeH : Nonempty H := ⟨⟨e, mem_greenHClass_self e⟩⟩
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Group H := greenHClassGroup he
  let g : H := ⟨u, hu⟩
  have hpow_coe : ∀ k : ℕ+, (g ^ (k : ℕ)).1 = ppow u k := fun k ↦
    PNat.recOn k (by rw [PNat.one_coe, pow_one, ppow_one]) fun m ih ↦ by
      rw [PNat.add_coe, PNat.one_coe, pow_succ, ppow_succ]; exact congrArg (· * u) ih
  have hcard : (⟨Nat.card H, @Nat.card_pos _ hNeH hFinH⟩ : ℕ+) =
      ⟨Fintype.card H, Fintype.card_pos⟩ := PNat.eq Nat.card_eq_fintype_card
  rw [hcard]
  exact (hpow_coe ⟨Fintype.card H, Fintype.card_pos⟩).symm.trans
    (congrArg Subtype.val (pow_card_eq_one (x := g)))

private noncomputable def periodicMeasure (S : Type*) [Semigroup S]
    (hE : {e : S | IsIdempotentElem e}.Finite)
    (hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite) : ℕ :=
  let _ := hH
  hE.toFinset.card + ∑ e ∈ hE.toFinset, Nat.card (greenHClass e)

private lemma greenH_of_subsemigroup {S : Type*} [Semigroup S] (U : Subsemigroup S) {a b : ↥U}
    (h : GreenH a b) : GreenH a.1 b.1 := by
  have hL : ∀ {x y : ↥U}, GreenLLE x y → GreenLLE x.1 y.1 := fun ⟨u, hu⟩ ↦ by
    cases u with
    | one =>
      rw [one_mul] at hu; exact (congrArg Subtype.val (WithOne.coe_inj.mp hu)) ▸ GreenLLE.refl _
    | coe s =>
      rw [← WithOne.coe_mul] at hu
      exact ⟨WithOne.coe s.1, congrArg (WithOne.coe ∘ Subtype.val) (WithOne.coe_inj.mp hu)⟩
  have hR : ∀ {x y : ↥U}, GreenRLE x y → GreenRLE x.1 y.1 := fun ⟨u, hu⟩ ↦ by
    cases u with
    | one =>
      rw [mul_one] at hu; exact (congrArg Subtype.val (WithOne.coe_inj.mp hu)) ▸ GreenRLE.refl _
    | coe s =>
      rw [← WithOne.coe_mul] at hu
      exact ⟨WithOne.coe s.1, congrArg (WithOne.coe ∘ Subtype.val) (WithOne.coe_inj.mp hu)⟩
  exact ⟨⟨hL h.greenL.1, hL h.greenL.2⟩, ⟨hR h.greenR.1, hR h.greenR.2⟩⟩

private lemma finite_isIdempotentElem_subsemigroup {S : Type*} [Semigroup S]
    (hE : {e : S | IsIdempotentElem e}.Finite) (U : Subsemigroup S) :
    {e : ↥U | IsIdempotentElem e}.Finite :=
  (hE.preimage Subtype.val_injective.injOn).subset fun _ hf ↦ Subtype.ext_iff.mp hf

private lemma finite_greenHClass_subsemigroup {S : Type*} [Semigroup S]
    (hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite) (U : Subsemigroup S)
    (e : ↥U) (he : IsIdempotentElem e) : (greenHClass e).Finite :=
  ((hH e.1 (Subtype.ext_iff.mp he)).preimage Subtype.val_injective.injOn).subset
    fun _ hx ↦ greenH_of_subsemigroup U hx

private lemma card_greenHClass_subsemigroup_le {S : Type*} [Semigroup S]
    (hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite) (U : Subsemigroup S)
    (e : ↥U) (he : IsIdempotentElem e) :
    Nat.card (greenHClass e) ≤ Nat.card (greenHClass e.1) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard (by rintro _ ⟨x, hx, rfl⟩; exact greenH_of_subsemigroup U hx)
    (hH e.1 (Subtype.ext_iff.mp he))

private lemma sum_card_greenHClass_subsemigroup_le {S : Type*} [Semigroup S]
    {hE : {e : S | IsIdempotentElem e}.Finite}
    {hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite} (U : Subsemigroup S)
    (hEU : {e : ↥U | IsIdempotentElem e}.Finite) :
    ∑ e ∈ hEU.toFinset, Nat.card (greenHClass e) ≤
      ∑ e ∈ hE.toFinset, Nat.card (greenHClass e) := by
  classical
  refine (Finset.sum_le_sum fun e he ↦
    card_greenHClass_subsemigroup_le hH U e (hEU.mem_toFinset.mp he)).trans ?_
  rw [← Finset.sum_image (f := fun e : S ↦ Nat.card (greenHClass e)) Subtype.val_injective.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun e he ↦
    hE.mem_toFinset.mpr (Subtype.ext_iff.mp (hEU.mem_toFinset.mp he)))

private lemma periodicMeasure_subsemigroup_le {S : Type*} [Semigroup S]
    {hE : {e : S | IsIdempotentElem e}.Finite}
    {hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite} (U : Subsemigroup S)
    (hEU : {e : ↥U | IsIdempotentElem e}.Finite)
    (hHU : ∀ e : ↥U, IsIdempotentElem e → (greenHClass e).Finite) :
    periodicMeasure ↥U hEU hHU ≤ periodicMeasure S hE hH := by
  classical
  exact Nat.add_le_add (Finset.card_le_card_of_injOn (f := Subtype.val)
      (fun e he ↦ hE.mem_toFinset.mpr (Subtype.ext_iff.mp (hEU.mem_toFinset.mp he)))
      Subtype.val_injective.injOn)
    (sum_card_greenHClass_subsemigroup_le (hE := hE) (hH := hH) U hEU)

private lemma periodicMeasure_subsemigroup_lt_of_not_mem {S : Type*} [Semigroup S]
    {hE : {e : S | IsIdempotentElem e}.Finite}
    {hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite} (U : Subsemigroup S)
    {f : S} (hf : IsIdempotentElem f) (hfU : f ∉ U)
    (hEU : {e : ↥U | IsIdempotentElem e}.Finite)
    (hHU : ∀ e : ↥U, IsIdempotentElem e → (greenHClass e).Finite) :
    periodicMeasure ↥U hEU hHU < periodicMeasure S hE hH := by
  classical
  exact Nat.add_lt_add_of_lt_of_le
    (lt_of_le_of_lt (Finset.card_le_card_of_injOn (f := Subtype.val)
      (fun e he ↦ Finset.mem_erase.mpr ⟨fun (hfe : e.1 = f) ↦ hfU (hfe ▸ e.2),
        hE.mem_toFinset.mpr (Subtype.ext_iff.mp (hEU.mem_toFinset.mp he))⟩)
      Subtype.val_injective.injOn)
      (Finset.card_erase_lt_of_mem (hE.mem_toFinset.mpr hf)))
    (sum_card_greenHClass_subsemigroup_le (hE := hE) (hH := hH) U hEU)

private lemma lift_subsemigroup_mul_finite {S : Type*} [Semigroup S] (U : Subsemigroup S)
    (T' : Subsemigroup ↥U) (hT'_inf : Infinite T')
    (hT'_fin : {w : ↥U | ∃ x ∈ T', ∃ y ∈ T', x * y = w}.Finite) :
    ∃ T : Subsemigroup S, Infinite T ∧ {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
  let emb : ↥U →ₙ* S := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  refine ⟨T'.map emb,
    (Subsemigroup.equivMapOfInjective T' emb Subtype.val_injective).toEquiv.infinite_iff.mp
      hT'_inf, (hT'_fin.image Subtype.val).subset ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

private lemma finite_range_ppow_of_isPeriodic {S : Type*} [Semigroup S]
    (hPer : IsPeriodic S) (x : S) : (Set.range (fun n : ℕ+ ↦ ppow x n)).Finite := by
  have : Finite ↥(Subsemigroup.closure ({x} : Set S)) := hPer x
  refine (Set.toFinite (Subsemigroup.closure ({x} : Set S) : Set S)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact PNat.recOn n (Subsemigroup.subset_closure rfl) fun _ ih ↦ by
    dsimp only; rw [ppow_succ]; exact Subsemigroup.mul_mem _ ih (Subsemigroup.subset_closure rfl)

private lemma exists_infinite_mul_finite_of_right_const_mul {S : Type*} [Semigroup S]
    (hPer : IsPeriodic S) {z e c : S} (hz : IsZeroElem z)
    (hec : e * c = c) {R : Set S} (hR_inf : R.Infinite)
    (hR : ∀ r ∈ R, e * r = r ∧ r * e = c) :
    (∃ T : Subsemigroup S, Infinite T ∧ {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite) ∨
      ∃ S' : Subsemigroup S, Infinite S' ∧ z ∉ S' := by
  classical
  let R_seq : ℕ → Set S := Nat.rec R (fun _ prev ↦ (fun x ↦ c * x) '' prev)
  have hR_seq_e : ∀ j : ℕ, ∀ x ∈ R_seq j, e * x = x := fun j ↦ by
    induction j with
    | zero => intro x hx; exact (hR x hx).1
    | succ d _ => rintro _ ⟨y, _, rfl⟩; rw [← mul_assoc]; exact congrArg (· * y) hec
  have hR_seq_mul : ∀ j : ℕ, ∀ r ∈ R, ∀ x ∈ R_seq j, r * x = c * x := fun j r hr x hx ↦ by
    conv_lhs => rw [← hR_seq_e j x hx]; rw [← mul_assoc, (hR r hr).2]
  have hR_seq_pow : ∀ k : ℕ+, R_seq (k : ℕ) = (fun r ↦ ppow c k * r) '' R := fun k ↦ by
    induction k using PNat.recOn with
    | one => change (fun x ↦ c * x) '' R = _; simp only [ppow_one]
    | succ m ih =>
      rw [show R_seq ((m + 1 : ℕ+) : ℕ) = (fun x ↦ c * x) '' R_seq (m : ℕ) by
        rw [PNat.add_coe, PNat.one_coe], ih]
      ext x; constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        exact ⟨r, hr, by dsimp only; rw [add_comm m 1, ppow_add, ppow_one, mul_assoc]⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨ppow c m * r, ⟨r, hr, rfl⟩, by
          dsimp only; rw [add_comm m 1, ppow_add, ppow_one, mul_assoc]⟩
  have hR_seq_pair : ∀ j : ℕ, ∃ a : WithOne S,
      ∀ x₁ ∈ R_seq j, ∀ x₂ ∈ R_seq j, WithOne.coe (x₁ * x₂) = a * WithOne.coe (c * x₂) := fun j ↦ by
    cases j with
    | zero => exact ⟨1, fun x₁ hx₁ x₂ hx₂ ↦ by rw [one_mul, hR_seq_mul 0 x₁ hx₁ x₂ hx₂]⟩
    | succ d =>
      let k : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
      refine ⟨WithOne.coe (ppow c k), fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      rcases (hR_seq_pow k ▸ hx₁ : x₁ ∈ (fun r ↦ ppow c k * r) '' R) with ⟨r₁, hr₁, rfl⟩
      rw [← WithOne.coe_mul, mul_assoc (ppow c k) r₁ x₂, hR_seq_mul (k : ℕ) r₁ hr₁ x₂ hx₂]
  by_cases hex_fin : ∃ j : ℕ, (R_seq j).Finite
  · let j₀ := Nat.find hex_fin
    have hj₀_fin : (R_seq j₀).Finite := Nat.find_spec hex_fin
    have hj₀_ne : j₀ ≠ 0 := by intro h0; rw [h0] at hj₀_fin; exact hR_inf hj₀_fin
    let d := j₀ - 1
    have hd_inf : (R_seq d).Infinite := fun hfin ↦
      Nat.find_min hex_fin (Nat.sub_lt (Nat.pos_of_ne_zero hj₀_ne) Nat.one_pos) hfin
    have hd1_fin : (R_seq (d + 1)).Finite :=
      (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj₀_ne))) ▸ hj₀_fin
    let φ : ↥(R_seq d) → ↥(R_seq (d + 1)) := fun x ↦ ⟨c * x.1, ⟨x.1, x.2, rfl⟩⟩
    obtain ⟨u₀, hfib⟩ :=
      @Finite.exists_infinite_fiber _ _ hd_inf.to_subtype hd1_fin.to_subtype φ
    obtain ⟨a, ha⟩ := hR_seq_pair d
    have hZ_sq : {w : S | ∃ x ∈ Subtype.val '' (φ ⁻¹' {u₀}),
        ∃ y ∈ Subtype.val '' (φ ⁻¹' {u₀}), x * y = w}.Finite := by
      refine ((Set.finite_singleton (a * WithOne.coe u₀.1)).preimage
        WithOne.coe_injective.injOn).subset ?_
      rintro w ⟨_, ⟨x, _, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have hcy : c * y.1 = u₀.1 := congrArg Subtype.val hy
      change WithOne.coe (x.1 * y.1) = a * WithOne.coe u₀.1
      rw [ha x.1 x.2 y.1 y.2, hcy]
    exact Or.inl (exists_infinite_subsemigroup_mul_finite_of_finite_sq_set
      (finite_range_ppow_of_isPeriodic hPer) (infinite_subtype_val_fiber φ u₀ hfib) hZ_sq)
  · have hc_ne_z : ∀ k : ℕ+, ppow c k ≠ z := fun k hck ↦
      hex_fin ⟨(k : ℕ), (Set.finite_singleton z).subset (by
        rw [hR_seq_pow k, hck]; rintro _ ⟨r, _, rfl⟩; exact Set.mem_singleton_iff.mpr (hz r).1)⟩
    have he_pow_c : ∀ k : ℕ+, e * ppow c k = ppow c k := fun k ↦
      PNat.recOn k hec fun _ ih ↦ by rw [ppow_succ, ← mul_assoc, ih]
    let S' : Subsemigroup S := Subsemigroup.closure R
    have hS'_prop : ∀ x ∈ S', e * x = x ∧ ∃ k : ℕ+, x * e = ppow c k := fun x hx ↦ by
      refine Subsemigroup.closure_induction (fun r hr ↦ ?_) (fun u v _ _ ihu ihv ↦ ?_) hx
      · exact ⟨(hR r hr).1, ⟨1, (ppow_one c).symm ▸ (hR r hr).2⟩⟩
      · obtain ⟨a, ha⟩ := ihu.2; obtain ⟨b, hb⟩ := ihv.2
        exact ⟨by rw [← mul_assoc, ihu.1], ⟨a + b, by
          rw [mul_assoc, hb, ← he_pow_c b, ← mul_assoc, ha, ppow_add]⟩⟩
    exact Or.inr ⟨S', (hR_inf.mono Subsemigroup.subset_closure).to_subtype, fun hz_mem ↦
      let ⟨k, hk⟩ := (hS'_prop z hz_mem).2; hc_ne_z k (hk.symm.trans (hz e).1)⟩

private lemma exists_infinite_mul_finite_of_left_const_mul {S : Type*} [Semigroup S]
    (hPer : IsPeriodic S) {z e c : S} (hz : IsZeroElem z)
    (hce : c * e = c) {L : Set S} (hL_inf : L.Infinite)
    (hL : ∀ l ∈ L, l * e = l ∧ e * l = c) :
    (∃ T : Subsemigroup S, Infinite T ∧ {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite) ∨
      ∃ S' : Subsemigroup S, Infinite S' ∧ z ∉ S' := by
  have hPerOp : IsPeriodic (MulOpposite S) := fun x ↦
    Set.finite_coe_iff.mpr (((Set.finite_coe_iff.mp (hPer x.unop)).image MulOpposite.op).subset
      fun y hy ↦ Subsemigroup.closure_induction (fun z hz ↦ ⟨z.unop,
        Subsemigroup.subset_closure (congrArg MulOpposite.unop hz), MulOpposite.op_unop z⟩)
        (fun u v _ _ ⟨u₀, hu₀, (hu : MulOpposite.op u₀ = u)⟩
          ⟨v₀, hv₀, (hv : MulOpposite.op v₀ = v)⟩ ↦
          ⟨v₀ * u₀, Subsemigroup.mul_mem _ hv₀ hu₀, by rw [← hu, ← hv]; rfl⟩) hy)
  let unopSub : Subsemigroup (MulOpposite S) → Subsemigroup S := fun UOp ↦
    { carrier := MulOpposite.op ⁻¹' (UOp : Set (MulOpposite S))
      mul_mem' := fun ha hb ↦ UOp.mul_mem hb ha }
  have hunop_inf :
      ∀ UOp : Subsemigroup (MulOpposite S), Infinite ↥UOp → Infinite ↥(unopSub UOp) :=
    fun UOp hUOp ↦
      (Equiv.ofBijective (fun x : unopSub UOp ↦ (⟨MulOpposite.op x.1, x.2⟩ : UOp))
        ⟨fun _ _ h ↦ Subtype.ext (MulOpposite.op_injective (congrArg Subtype.val h)),
         fun y ↦ ⟨⟨y.1.unop, y.2⟩, Subtype.ext (MulOpposite.op_unop _)⟩⟩).infinite_iff.mpr hUOp
  rcases exists_infinite_mul_finite_of_right_const_mul hPerOp
      (fun x ↦ ⟨congrArg MulOpposite.op (hz x.unop).2, congrArg MulOpposite.op (hz x.unop).1⟩)
      (congrArg MulOpposite.op hce) (hL_inf.image MulOpposite.op_injective.injOn)
      (by rintro _ ⟨l, hl, rfl⟩; exact ⟨congrArg MulOpposite.op (hL l hl).1,
        congrArg MulOpposite.op (hL l hl).2⟩) with
    ⟨TOp, hTOp_inf, hTOp_fin⟩ | ⟨SOp, hSOp_inf, hzSOp⟩
  · refine Or.inl ⟨unopSub TOp, hunop_inf TOp hTOp_inf, (hTOp_fin.image MulOpposite.unop).subset ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨MulOpposite.op (x * y), ⟨MulOpposite.op y, hy, MulOpposite.op x, hx, rfl⟩, rfl⟩
  · exact Or.inr ⟨unopSub SOp, hunop_inf SOp hSOp_inf, hzSOp⟩

private lemma exists_minimal_in_finset {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (r : α → α → Prop)
    (hr_trans : ∀ {a b c}, r a b → r b c → r a c)
    (hr_antisymm : ∀ {a b}, r a b → r b a → a = b) :
    ∃ f ∈ s, ∀ g ∈ s, r g f → g = f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' _ ih =>
    by_cases hs' : s' = ∅
    · subst hs'; exact ⟨a, Finset.mem_singleton_self a, fun g hg _ ↦ Finset.mem_singleton.mp hg⟩
    · obtain ⟨f₀, hf₀, hf₀_min⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hs')
      by_cases hraf : r a f₀
      · refine ⟨a, Finset.mem_insert_self a s', fun g hg hrga ↦ ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgs'
        · rfl
        · exact hr_antisymm hrga ((hf₀_min g hgs' (hr_trans hrga hraf)) ▸ hraf)
      · refine ⟨f₀, Finset.mem_insert_of_mem hf₀, fun g hg hrgf ↦ ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgs'
        · exact absurd hrgf hraf
        · exact hf₀_min g hgs' hrgf

private lemma eq_of_reesMk_eq_of_not_mem {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) (hIne : I.Nonempty) {x y : S} (hy : y ∉ I)
    (h : reesMk hI x = reesMk hI y) : x = y :=
  reesMk_injOn_compl hI (fun hxI ↦ hy ((reesMk_eq_reesZero_iff hIne).mp
    (h.symm.trans ((reesMk_eq_reesZero_iff hIne).mpr hxI)))) hy h

private lemma greenLLE_of_reesMk_not_mem {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) (hIne : I.Nonempty) {a b : S} (ha : a ∉ I) (hb : b ∉ I)
    (hle : GreenLLE (reesMk hI a) (reesMk hI b)) : GreenLLE a b := by
  obtain ⟨uQ, huQ⟩ := hle; cases uQ with
  | one =>
    rw [one_mul] at huQ
    exact (reesMk_injOn_compl hI hb ha (WithOne.coe_inj.mp huQ)).symm ▸ GreenLLE.refl b
  | coe u' =>
    obtain ⟨u, rfl⟩ := reesMk_surjective hI u'; rw [← WithOne.coe_mul, ← map_mul] at huQ
    exact (eq_of_reesMk_eq_of_not_mem hI hIne ha (WithOne.coe_inj.mp huQ)) ▸
      greenLLE_mul_left u b

private lemma greenRLE_of_reesMk_not_mem {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) (hIne : I.Nonempty) {a b : S} (ha : a ∉ I) (hb : b ∉ I)
    (hle : GreenRLE (reesMk hI a) (reesMk hI b)) : GreenRLE a b := by
  obtain ⟨uQ, huQ⟩ := hle; cases uQ with
  | one =>
    rw [mul_one] at huQ
    exact (reesMk_injOn_compl hI hb ha (WithOne.coe_inj.mp huQ)).symm ▸ GreenRLE.refl b
  | coe u' =>
    obtain ⟨u, rfl⟩ := reesMk_surjective hI u'; rw [← WithOne.coe_mul, ← map_mul] at huQ
    exact (eq_of_reesMk_eq_of_not_mem hI hIne ha (WithOne.coe_inj.mp huQ)) ▸
      greenRLE_mul_right b u

private lemma exists_infinite_mul_finite_of_finite_ideal.{u} {S : Type u} [Semigroup S]
    (hPer : IsPeriodic S) (hE : {e : S | IsIdempotentElem e}.Finite)
    (hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite)
    {I : Set S} (hI : IsTwoSidedIdeal I) (hIne : I.Nonempty) (hIfin : I.Finite)
    (hIc_inf : (Iᶜ : Set S).Infinite) {e₀ : S} (he₀ : IsIdempotentElem e₀) (he₀I : e₀ ∈ I)
    (h_strict : (∃ z : S, IsZeroElem z ∧ z ∈ I ∧ z ≠ e₀) ∨ 2 ≤ Nat.card (greenHClass e₀))
    {m : ℕ} (hm_le : periodicMeasure S hE hH ≤ m)
    (ih : ∀ m' < m, ∀ {Q : Type u} [Semigroup Q], IsPeriodic Q → Infinite Q →
      ∀ (hEQ : {q : Q | IsIdempotentElem q}.Finite)
        (hHQ : ∀ q : Q, IsIdempotentElem q → (greenHClass q).Finite),
        periodicMeasure Q hEQ hHQ ≤ m' →
        ∃ T : Subsemigroup Q, Infinite T ∧ {w : Q | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite) :
    ∃ T : Subsemigroup S, Infinite T ∧ {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
  classical
  let Q := ReesQuotient hI; let zQ : Q := reesZero hI hIne
  have hzQ : IsZeroElem zQ := isZeroElem_reesZero hI hIne
  have hex_lift : ∀ q : Q, q ≠ zQ → ∃ w : S, reesMk hI w = q ∧ w ∉ I := fun q hqz ↦ by
    obtain ⟨w, rfl⟩ := reesMk_surjective hI q
    exact ⟨w, rfl, fun hwI ↦ hqz ((reesMk_eq_reesZero_iff hIne).mpr hwI)⟩
  let ψ : Q → S := fun q ↦ if hqz : q = zQ then e₀ else (hex_lift q hqz).choose
  have hψ_idem : ∀ q : Q, IsIdempotentElem q → IsIdempotentElem (ψ q) := fun q hq ↦ by
    dsimp only [ψ]; split_ifs with hqz
    · exact he₀
    · obtain ⟨hw_eq, hw_not_I⟩ := (hex_lift q hqz).choose_spec
      exact eq_of_reesMk_eq_of_not_mem hI hIne hw_not_I (by rw [map_mul, hw_eq, hq.eq])
  have hψ_inj : Function.Injective ψ := fun q₁ q₂ h12 ↦ by
    dsimp only [ψ] at h12; split_ifs at h12 with hq₁ hq₂ hq₂
    · exact hq₁.trans hq₂.symm
    · exact False.elim ((hex_lift q₂ hq₂).choose_spec.2 (h12 ▸ he₀I))
    · exact False.elim ((hex_lift q₁ hq₁).choose_spec.2 (h12.symm ▸ he₀I))
    · exact (hex_lift q₁ hq₁).choose_spec.1.symm.trans
        ((congrArg (reesMk hI) h12).trans (hex_lift q₂ hq₂).choose_spec.1)
  have hEQ : {q : Q | IsIdempotentElem q}.Finite :=
    (hE.preimage hψ_inj.injOn).subset fun q hq ↦ hψ_idem q hq
  have hH_sub : ∀ q : Q, IsIdempotentElem q → q ≠ zQ →
      greenHClass q ⊆ (reesMk hI) '' greenHClass (ψ q) := fun q _ hqz p hp ↦ by
    have hpz : p ≠ zQ := by
      rintro rfl; obtain ⟨v, hv⟩ := hp.greenR.2; cases v with
      | one => rw [mul_one] at hv; exact hqz (WithOne.coe_inj.mp hv.symm)
      | coe u => rw [← WithOne.coe_mul, (hzQ u).1] at hv; exact hqz (WithOne.coe_inj.mp hv.symm)
    obtain ⟨y, hy_eq, hy_not_I⟩ := hex_lift p hpz
    have hψq : ψ q = (hex_lift q hqz).choose := dite_eq_right fun h ↦ absurd h hqz
    obtain ⟨hw_eq, hw_not_I⟩ := (hex_lift q hqz).choose_spec
    have hp' : GreenH (reesMk hI y) (reesMk hI (hex_lift q hqz).choose) := by
      rw [hy_eq, hw_eq]; exact hp
    refine ⟨y, hψq ▸ ⟨⟨greenLLE_of_reesMk_not_mem hI hIne hy_not_I hw_not_I hp'.1.1,
        greenLLE_of_reesMk_not_mem hI hIne hw_not_I hy_not_I hp'.1.2⟩,
      ⟨greenRLE_of_reesMk_not_mem hI hIne hy_not_I hw_not_I hp'.2.1,
        greenRLE_of_reesMk_not_mem hI hIne hw_not_I hy_not_I hp'.2.2⟩⟩, hy_eq⟩
  have hzQ_H : greenHClass zQ = {zQ} := by
    ext p; simp only [mem_greenHClass_iff, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ GreenH.refl zQ⟩
    obtain ⟨u, hu⟩ := hp.greenR.1; cases u with
    | one => rw [mul_one] at hu; exact (WithOne.coe_inj.mp hu).symm
    | coe q' => rw [← WithOne.coe_mul, (hzQ q').1] at hu; exact (WithOne.coe_inj.mp hu).symm
  have hHQ : ∀ q : Q, IsIdempotentElem q → (greenHClass q).Finite := fun q hq ↦ by
    by_cases hqz : q = zQ
    · rw [hqz, hzQ_H]; exact Set.finite_singleton zQ
    · exact ((hH (ψ q) (hψ_idem q hq)).image _).subset (hH_sub q hq hqz)
  have hψ_zQ : ψ zQ = e₀ := dite_eq_left rfl
  have hmQ_lt : periodicMeasure Q hEQ hHQ < m := by
    refine lt_of_lt_of_le ?_ hm_le; dsimp only [periodicMeasure]
    have hmap_sub : ∀ q ∈ hEQ.toFinset, ψ q ∈ hE.toFinset := fun q hq ↦
      (hE.mem_toFinset (a := ψ q)).mpr (hψ_idem q ((hEQ.mem_toFinset (a := q)).mp hq))
    have hterm_le : ∀ q ∈ hEQ.toFinset,
        Nat.card (greenHClass q) ≤ Nat.card (greenHClass (ψ q)) := fun q hq ↦ by
      by_cases hqz : q = zQ
      · rw [hqz, hzQ_H, Nat.card_unique (α := ({zQ} : Set Q)), hψ_zQ]
        have : Finite (greenHClass e₀) := (hH e₀ he₀).to_subtype
        have : Nonempty (greenHClass e₀) := ⟨⟨e₀, mem_greenHClass_self e₀⟩⟩
        exact Nat.card_pos
      · have hq_idem : IsIdempotentElem q := (hEQ.mem_toFinset (a := q)).mp hq
        exact (Set.ncard_le_ncard (hH_sub q hq_idem hqz)
          ((hH (ψ q) (hψ_idem q hq_idem)).image _)).trans
          (Set.ncard_image_le (hH (ψ q) (hψ_idem q hq_idem)))
    have hsum2 : ∑ q ∈ hEQ.toFinset, Nat.card (greenHClass (ψ q)) ≤
        ∑ f ∈ hE.toFinset, Nat.card (greenHClass f) := by
      rw [← Finset.sum_image (f := fun f : S ↦ Nat.card (greenHClass f)) hψ_inj.injOn]
      exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmap_sub)
    have hsum1 := Finset.sum_le_sum hterm_le
    rcases h_strict with ⟨z, hz, hzI, hze₀⟩ | hr_ge_two
    · have hc1 := Finset.card_le_card_of_injOn (f := ψ)
        (fun q hq ↦ Finset.mem_erase.mpr ⟨by
          dsimp only [ψ]; split_ifs with hqz
          · exact hze₀.symm
          · exact fun hqz' ↦ (hex_lift q hqz).choose_spec.2 (hqz' ▸ hzI), hmap_sub q hq⟩)
        hψ_inj.injOn
      have hc2 := Finset.card_erase_lt_of_mem ((hE.mem_toFinset (a := z)).mpr (hz z).1)
      omega
    · have hcard_le := Finset.card_le_card_of_injOn (f := ψ) hmap_sub hψ_inj.injOn
      have hterm_lt : Nat.card (greenHClass zQ) < Nat.card (greenHClass (ψ zQ)) := by
        rw [hzQ_H, Nat.card_unique (α := ({zQ} : Set Q)), hψ_zQ]; exact hr_ge_two
      have hsum1' := Finset.sum_lt_sum hterm_le
        ⟨zQ, (hEQ.mem_toFinset (a := zQ)).mpr (hzQ zQ).1, hterm_lt⟩
      omega
  obtain ⟨U', hU'_inf, hU'_fin⟩ := ih (periodicMeasure Q hEQ hHQ) hmQ_lt
    (hPer.of_surjective (reesMk hI) (reesMk_surjective hI))
    (Set.infinite_univ_iff.mp ((hIc_inf.image (reesMk_injOn_compl hI)).mono (Set.subset_univ _)))
    hEQ hHQ le_rfl
  let U₁ : Subsemigroup S :=
    { carrier := (reesMk hI) ⁻¹' (U' : Set Q)
      mul_mem' := fun ha hb ↦ by
        change reesMk hI (_ * _) ∈ U'; rw [map_mul]; exact U'.mul_mem ha hb }
  have hU₁_inf : Infinite ↥U₁ := Set.infinite_coe_iff.mpr fun hfin ↦
    Set.infinite_coe_iff.mp hU'_inf
      ((Set.image_preimage_eq (U' : Set Q) (reesMk_surjective hI)) ▸ hfin.image (reesMk hI))
  let F' : Set Q := {q : Q | ∃ x ∈ U', ∃ y ∈ U', x * y = q}
  have hpre_fin : ((reesMk hI) ⁻¹' F').Finite := by
    rw [show (reesMk hI) ⁻¹' F' = ⋃ q ∈ F', (reesMk hI) ⁻¹' {q} from by ext x; simp]
    refine hU'_fin.biUnion fun q _ ↦ ?_
    by_cases hqz : q = zQ
    · rw [hqz, reesMk_preimage_singleton_reesZero]; exact hIfin
    · obtain ⟨w, rfl, hw_not_I⟩ := hex_lift q hqz
      exact (Set.finite_singleton w).subset fun y hy ↦
        eq_of_reesMk_eq_of_not_mem hI hIne hw_not_I hy
  refine ⟨U₁, hU₁_inf, hpre_fin.subset ?_⟩
  rintro w ⟨x, hx, y, hy, rfl⟩; change reesMk hI (x * y) ∈ F'; rw [map_mul]
  exact ⟨reesMk hI x, hx, reesMk hI y, hy, rfl⟩

private lemma exists_infinite_mul_finite_of_periodic_aux.{u} :
    ∀ (m : ℕ) {S : Type u} [Semigroup S],
      IsPeriodic S → Infinite S →
      ∀ (hE : {e : S | IsIdempotentElem e}.Finite)
        (hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite),
        periodicMeasure S hE hH ≤ m →
        ∃ T : Subsemigroup S, Infinite T ∧ {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S _ hPer hInfS hE hH hm_le; classical
    let E := {e : S | IsIdempotentElem e}
    let idemOf : S → E := fun x ↦
      ⟨ppow x (hPer.exists_isIdempotentElem_ppow x).choose,
       (hPer.exists_isIdempotentElem_ppow x).choose_spec⟩
    obtain ⟨eSub, hfib_e⟩ := @Finite.exists_infinite_fiber S E hInfS hE.to_subtype idemOf
    let e : S := eSub.1; have he : IsIdempotentElem e := eSub.2
    let T₀ : Set S := {x : S | ∃ n : ℕ+, ppow x n = e}
    have hT₀_inf : T₀.Infinite := (Set.infinite_coe_iff.mp hfib_e).mono fun x hx ↦
      ⟨_, congrArg Subtype.val (hx : idemOf x = eSub)⟩
    let Z_e : Subsemigroup S := ⟨{y : S | e * y = e ∧ y * e = e}, fun hy₁ hy₂ ↦
      ⟨by rw [← mul_assoc, hy₁.1, hy₂.1], by rw [mul_assoc, hy₂.2, hy₁.2]⟩⟩
    by_cases hZ_inf : Infinite ↥Z_e
    · let z : ↥Z_e := ⟨e, he.eq, he.eq⟩
      have hz : IsZeroElem z := fun y ↦ ⟨Subtype.ext y.2.1, Subtype.ext y.2.2⟩
      have hPerZ : IsPeriodic ↥Z_e := hPer.subsemigroup Z_e
      have hEZ := finite_isIdempotentElem_subsemigroup hE Z_e
      have hHZ := finite_greenHClass_subsemigroup hH Z_e
      have hmZ_le : periodicMeasure ↥Z_e hEZ hHZ ≤ m :=
        (periodicMeasure_subsemigroup_le (hE := hE) (hH := hH) Z_e hEZ hHZ).trans hm_le
      let E_star : Finset ↥Z_e := hEZ.toFinset.erase z
      by_cases hE_star : E_star = ∅
      · obtain ⟨T', hT'_inf, hT'_fin⟩ := @IsNilSemigroup.exists_infinite_mul_finite ↥Z_e _ hZ_inf
          ⟨z, hz, fun y ↦ by
            obtain ⟨n, hn⟩ := hPerZ.exists_isIdempotentElem_ppow y; refine ⟨n, ?_⟩; by_contra hne
            have hmem : ppow y n ∈ E_star := Finset.mem_erase.mpr ⟨hne, hEZ.mem_toFinset.mpr hn⟩
            rw [hE_star] at hmem; exact Finset.notMem_empty _ hmem⟩
        exact lift_subsemigroup_mul_finite Z_e T' hT'_inf hT'_fin
      · obtain ⟨f, hf_mem, hf_min⟩ := exists_minimal_in_finset E_star
          (Finset.nonempty_iff_ne_empty.mpr hE_star) (fun a b : ↥Z_e ↦ b * a = a ∧ a * b = a)
          (fun hab hbc ↦ ⟨by rw [← hab.1, ← mul_assoc, hbc.1], by rw [← hab.2, mul_assoc, hbc.2]⟩)
          (fun hab hba ↦ hab.1.symm.trans hba.2)
        have hfz : f ≠ z := (Finset.mem_erase.mp hf_mem).1
        have hf : IsIdempotentElem f := hEZ.mem_toFinset.mp (Finset.mem_erase.mp hf_mem).2
        have hf_atom : ∀ g : ↥Z_e, IsIdempotentElem g → f * g = g → g * f = g → g = f ∨ g = z :=
          fun g hg hfg hgf ↦ if hgz : g = z then Or.inr hgz else
            Or.inl (hf_min g (Finset.mem_erase.mpr ⟨hgz, hEZ.mem_toFinset.mpr hg⟩) ⟨hfg, hgf⟩)
        let P' : Subsemigroup ↥Z_e := ⟨{y : ↥Z_e | f * y = y ∧ y * f = y}, fun hy₁ hy₂ ↦
          ⟨by rw [← mul_assoc, hy₁.1], by rw [mul_assoc, hy₂.2]⟩⟩
        by_cases hP'_inf : Infinite ↥P'
        · let eP : ↥P' := ⟨f, hf.eq, hf.eq⟩; let zP : ↥P' := ⟨z, (hz f).2, (hz f).1⟩
          have heP_id : ∀ x : ↥P', eP * x = x ∧ x * eP = x := fun x ↦
            ⟨Subtype.ext x.2.1, Subtype.ext x.2.2⟩
          have hzP : IsZeroElem zP := fun x ↦ ⟨Subtype.ext (hz x.1).1, Subtype.ext (hz x.1).2⟩
          let U' : Set ↥P' := greenHClass eP; let J' : Set ↥P' := U'ᶜ
          have hU'_fin : U'.Finite := finite_greenHClass_subsemigroup hHZ P' eP (Subtype.ext hf.eq)
          have hPerP' : IsPeriodic ↥P' := hPerZ.subsemigroup P'
          have hStP' : IsStable ↥P' := isStable_of_isPeriodic hPerP'
          have hJ_imp_U : ∀ w : ↥P', GreenJ eP w → w ∈ U' := fun w hJ_w ↦ by
            have hLw : GreenL (w * eP) eP := hStP'.2 ((heP_id w).2.symm ▸ hJ_w.symm)
            have hRw : GreenR (eP * w) eP := hStP'.1 ((heP_id w).1.symm ▸ hJ_w.symm)
            rw [(heP_id w).2] at hLw; rw [(heP_id w).1] at hRw; exact ⟨hLw, hRw⟩
          have hJ'_ideal : IsTwoSidedIdeal J' :=
            ⟨fun s w hw hswU ↦ hw (hJ_imp_U w ⟨(hswU : GreenH (s * w) eP).1.2.greenJLE.trans
              (greenJLE_mul_left s w), ⟨WithOne.coe w, 1, by
                rw [mul_one, ← WithOne.coe_mul, (heP_id w).2]⟩⟩),
             fun w s hw hwsU ↦ hw (hJ_imp_U w ⟨(hwsU : GreenH (w * s) eP).1.2.greenJLE.trans
              (greenJLE_mul_right w s), ⟨WithOne.coe w, 1, by
                rw [mul_one, ← WithOne.coe_mul, (heP_id w).2]⟩⟩)⟩
          let J'_sub : Subsemigroup ↥P' := ⟨J', fun ha _ ↦ hJ'_ideal.2 _ _ ha⟩
          have hzP_J' : zP ∈ J' := fun hzU ↦ by
            obtain ⟨v, hv⟩ := hzU.greenR.2; cases v with
            | one =>
              rw [mul_one] at hv; exact hfz (congrArg Subtype.val (WithOne.coe_inj.mp hv).symm)
            | coe u =>
              rw [← WithOne.coe_mul, (hzP u).1] at hv
              exact hfz (congrArg Subtype.val (WithOne.coe_inj.mp hv).symm)
          have hJ'_inf : Infinite ↥J'_sub :=
            ((Set.infinite_univ.sdiff hU'_fin).mono fun _ h ↦ ((Set.mem_sdiff _).mp h).2).to_subtype
          obtain ⟨T₁, hT₁_inf, hT₁_fin⟩ :=
            @IsNilSemigroup.exists_infinite_mul_finite ↥J'_sub _ hJ'_inf
              ⟨⟨zP, hzP_J'⟩, fun y ↦ ⟨Subtype.ext (hzP y.1).1, Subtype.ext (hzP y.1).2⟩, fun y ↦ by
                obtain ⟨n, hn⟩ := (hPerP'.subsemigroup J'_sub).exists_isIdempotentElem_ppow y
                let g := ppow y n
                rcases hf_atom g.1.1 (Subtype.ext_iff.mp (Subtype.ext_iff.mp hn))
                  g.1.2.1 g.1.2.2 with h1 | h2
                · exact absurd h1 fun hgf ↦
                    g.2 (show g.1 ∈ U' from (Subtype.ext hgf : g.1 = eP) ▸ mem_greenHClass_self eP)
                · exact ⟨n, Subtype.ext (Subtype.ext h2)⟩⟩
          obtain ⟨T₂, hT₂_inf, hT₂_fin⟩ := lift_subsemigroup_mul_finite J'_sub T₁ hT₁_inf hT₁_fin
          obtain ⟨T₃, hT₃_inf, hT₃_fin⟩ := lift_subsemigroup_mul_finite P' T₂ hT₂_inf hT₂_fin
          exact lift_subsemigroup_mul_finite Z_e T₃ hT₃_inf hT₃_fin
        · have hP'_fin : (P' : Set ↥Z_e).Finite :=
            Set.not_infinite.mp fun hinf ↦ hP'_inf hinf.to_subtype
          let I : Set ↥Z_e :=
            {w : ↥Z_e | ∃ u v : WithOne ↥Z_e, WithOne.coe w = u * WithOne.coe f * v}
          have hI_ideal : IsTwoSidedIdeal I :=
            ⟨fun s _ ⟨u, v, hw⟩ ↦ ⟨WithOne.coe s * u, v, by
              rw [WithOne.coe_mul, hw, ← mul_assoc, ← mul_assoc]⟩,
             fun _ s ⟨u, v, hw⟩ ↦ ⟨u, v * WithOne.coe s, by rw [WithOne.coe_mul, hw, mul_assoc]⟩⟩
          have hfI : f ∈ I := ⟨1, 1, by rw [one_mul, mul_one]⟩
          have hzI : z ∈ I := ⟨WithOne.coe z, 1, by rw [mul_one, ← WithOne.coe_mul, (hz f).1]⟩
          by_cases hI_fin : I.Finite
          · obtain ⟨T', hT'_inf, hT'_fin⟩ := exists_infinite_mul_finite_of_finite_ideal
              hPerZ hEZ hHZ hI_ideal ⟨f, hfI⟩ hI_fin
              ((Set.infinite_univ.sdiff hI_fin).mono fun _ h ↦ ((Set.mem_sdiff _).mp h).2)
              hf hfI (Or.inl ⟨z, hz, hzI, hfz.symm⟩) hmZ_le ih
            exact lift_subsemigroup_mul_finite Z_e T' hT'_inf hT'_fin
          · let L_set : Set ↥Z_e := Set.range fun u : WithOne ↥Z_e ↦ mulWithOneLeft u f
            let R_set : Set ↥Z_e := Set.range fun v : WithOne ↥Z_e ↦ mulWithOneRight f v
            have hLR_inf : L_set.Infinite ∨ R_set.Infinite := by
              by_contra hboth; push Not at hboth
              refine hI_fin ((Set.Finite.image2 (· * ·) hboth.1 hboth.2).subset ?_)
              rintro w ⟨u, v, hw⟩
              refine ⟨mulWithOneLeft u f, ⟨u, rfl⟩, mulWithOneRight f v, ⟨v, rfl⟩,
                WithOne.coe_inj.mp ?_⟩
              rw [WithOne.coe_mul, coe_mulWithOneLeft, coe_mulWithOneRight, hw,
                ← mul_assoc (u * WithOne.coe f) (WithOne.coe f) v,
                mul_assoc u (WithOne.coe f) (WithOne.coe f), ← WithOne.coe_mul, hf.eq]
            have hl_fix : ∀ l ∈ L_set, l * f = l := by
              rintro _ ⟨u, rfl⟩; apply WithOne.coe_inj.mp
              rw [WithOne.coe_mul, coe_mulWithOneLeft, mul_assoc, ← WithOne.coe_mul, hf.eq]
            have hr_fix : ∀ r ∈ R_set, f * r = r := by
              rintro _ ⟨v, rfl⟩; apply WithOne.coe_inj.mp
              rw [WithOne.coe_mul, coe_mulWithOneRight, ← mul_assoc, ← WithOne.coe_mul, hf.eq]
            have h_elim_z : ∀ S' : Subsemigroup ↥Z_e, Infinite ↥S' → z ∉ S' →
                ∃ T : Subsemigroup S, Infinite T ∧
                  {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
              intro S' hS'_inf hzS'
              have hES' := finite_isIdempotentElem_subsemigroup hEZ S'
              have hHS' := finite_greenHClass_subsemigroup hHZ S'
              obtain ⟨T', hT'_inf, hT'_fin⟩ := ih (periodicMeasure ↥S' hES' hHS')
                (lt_of_lt_of_le (periodicMeasure_subsemigroup_lt_of_not_mem (hE := hEZ)
                  (hH := hHZ) S' (hz z).1 hzS' hES' hHS') hmZ_le)
                (hPerZ.subsemigroup S') hS'_inf hES' hHS' le_rfl
              obtain ⟨T₂, hT₂_inf, hT₂_fin⟩ := lift_subsemigroup_mul_finite S' T' hT'_inf hT'_fin
              exact lift_subsemigroup_mul_finite Z_e T₂ hT₂_inf hT₂_fin
            rcases hLR_inf with hL_inf | hR_inf
            · let φL : ↥L_set → ↥P' := fun l ↦
                ⟨f * l.1, by rw [← mul_assoc, hf.eq], by rw [mul_assoc, hl_fix l.1 l.2]⟩
              obtain ⟨cP, hfibL⟩ :=
                @Finite.exists_infinite_fiber _ _ hL_inf.to_subtype hP'_fin.to_subtype φL
              exact (exists_infinite_mul_finite_of_left_const_mul hPerZ hz cP.2.2
                (infinite_subtype_val_fiber φL cP hfibL)
                (by rintro _ ⟨l, hl, rfl⟩; exact ⟨hl_fix l.1 l.2, congrArg Subtype.val hl⟩)).elim
                (fun ⟨T', hi, hf⟩ ↦ lift_subsemigroup_mul_finite Z_e T' hi hf)
                (fun ⟨S', hi, hzS'⟩ ↦ h_elim_z S' hi hzS')
            · let φR : ↥R_set → ↥P' := fun r ↦
                ⟨r.1 * f, by rw [← mul_assoc, hr_fix r.1 r.2], by rw [mul_assoc, hf.eq]⟩
              obtain ⟨cP, hfibR⟩ :=
                @Finite.exists_infinite_fiber _ _ hR_inf.to_subtype hP'_fin.to_subtype φR
              exact (exists_infinite_mul_finite_of_right_const_mul hPerZ hz cP.2.1
                (infinite_subtype_val_fiber φR cP hfibR)
                (by rintro _ ⟨r, hr, rfl⟩; exact ⟨hr_fix r.1 r.2, congrArg Subtype.val hr⟩)).elim
                (fun ⟨T', hi, hf⟩ ↦ lift_subsemigroup_mul_finite Z_e T' hi hf)
                (fun ⟨S', hi, hzS'⟩ ↦ h_elim_z S' hi hzS')
    · have hZ_fin : (Z_e : Set S).Finite := Set.not_infinite.mp fun hinf ↦ hZ_inf hinf.to_subtype
      let H := greenHClass e; have hHe : H.Finite := hH e he
      have : Finite H := hHe.to_subtype; have : Nonempty H := ⟨⟨e, mem_greenHClass_self e⟩⟩
      let r : ℕ := Nat.card H; let rPN : ℕ+ := ⟨r, Nat.card_pos⟩
      have hx_in_Z : ∀ x ∈ T₀, ppow x rPN ∈ Z_e := by
        rintro x ⟨n, hn⟩; obtain ⟨hcomm, hxH⟩ := mul_mem_greenHClass_of_ppow_eq he hn
        have hpow_ex : ppow (e * x) rPN = e := ppow_card_greenHClass_eq he hHe hxH
        exact ⟨by rw [← (ppow_mul_eq_of_comm_of_isIdempotentElem he hcomm rPN).1, hpow_ex],
          by rw [← (ppow_mul_eq_of_comm_of_isIdempotentElem he hcomm rPN).2, ← hcomm, hpow_ex]⟩
      have : Finite ↥Z_e := hZ_fin.to_subtype
      let φ : ↥T₀ → ↥Z_e × H := fun x ↦
        ⟨⟨ppow x.1 rPN, hx_in_Z x.1 x.2⟩,
         ⟨e * x.1, (mul_mem_greenHClass_of_ppow_eq he x.2.choose_spec).2⟩⟩
      obtain ⟨⟨z₀, g₀⟩, hfib_φ⟩ :=
        @Finite.exists_infinite_fiber _ _ hT₀_inf.to_subtype inferInstance φ
      let Y₁ : Set S := Subtype.val '' (φ ⁻¹' {(z₀, g₀)})
      have hY₁_inf : Y₁.Infinite := infinite_subtype_val_fiber φ (z₀, g₀) hfib_φ
      have hY₁_mul : ∀ x ∈ Y₁, e * x = g₀.1 ∧ x * e = g₀.1 := by
        rintro _ ⟨x, hx, rfl⟩
        have hgx : e * x.1 = g₀.1 := congrArg (fun p : ↥Z_e × H ↦ p.2.1) hx
        exact ⟨hgx, (mul_mem_greenHClass_of_ppow_eq he x.2.choose_spec).1.symm.trans hgx⟩
      let S₁ : Subsemigroup S := Subsemigroup.closure Y₁
      have : Infinite ↥S₁ := (hY₁_inf.mono Subsemigroup.subset_closure).to_subtype
      have heS₁ : e ∈ S₁ := by
        obtain ⟨x₀, hx₀⟩ := hY₁_inf.nonempty
        obtain ⟨n₀, hn₀⟩ : x₀ ∈ T₀ := by rcases hx₀ with ⟨x, _, rfl⟩; exact x.2
        rw [← hn₀]
        exact PNat.recOn n₀ (Subsemigroup.subset_closure hx₀) fun _ ih ↦ by
          rw [ppow_succ]; exact S₁.mul_mem ih (Subsemigroup.subset_closure hx₀)
      have hmulH_closed : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H :=
        let ⟨_, _, _, _, hm, _⟩ := isSubgroupSet_greenHClass_of_isIdempotentElem he; hm
      have hS₁_H : ∀ w ∈ S₁, e * w = w * e ∧ e * w ∈ H := fun w hw ↦ by
        refine Subsemigroup.closure_induction (fun x hx ↦ ?_) (fun u v _ _ ihu ihv ↦ ?_) hw
        · exact ⟨(hY₁_mul x hx).1.trans (hY₁_mul x hx).2.symm, (hY₁_mul x hx).1 ▸ g₀.2⟩
        · refine ⟨by rw [← mul_assoc, ihu.1, mul_assoc, ihv.1, ← mul_assoc], ?_⟩
          have heq : (e * u) * (e * v) = e * (u * v) := by
            rw [ihu.1, mul_assoc u e (e * v), ← mul_assoc e e v, he.eq,
              ← mul_assoc u e v, ← ihu.1, mul_assoc]
          exact heq ▸ hmulH_closed _ ihu.2 _ ihv.2
      let I : Set ↥S₁ := {w : ↥S₁ | (w : S) ∈ H}
      have hI_ideal : IsTwoSidedIdeal I :=
        ⟨fun s w hw ↦ by
          change s.1 * w.1 ∈ H; rw [show s.1 * w.1 = (e * s.1) * w.1 by
            rw [(hS₁_H s.1 s.2).1, mul_assoc, he.mul_eq_right_of_greenRLE hw.greenR.1]]
          exact hmulH_closed _ (hS₁_H s.1 s.2).2 _ hw,
         fun w s hw ↦ by
          change w.1 * s.1 ∈ H; rw [show w.1 * s.1 = w.1 * (e * s.1) by
            rw [← mul_assoc, he.mul_eq_left_of_greenLLE hw.greenL.1]]
          exact hmulH_closed _ hw _ (hS₁_H s.1 s.2).2⟩
      have hI_fin : I.Finite := (hHe.preimage Subtype.val_injective.injOn).subset fun _ h ↦ h
      let e₁ : ↥S₁ := ⟨e, heS₁⟩; have he₁ : IsIdempotentElem e₁ := Subtype.ext he.eq
      obtain ⟨x₀, hx₀⟩ := hY₁_inf.nonempty
      have hg₀_S₁ : g₀.1 ∈ S₁ :=
        (hY₁_mul x₀ hx₀).1 ▸ S₁.mul_mem heS₁ (Subsemigroup.subset_closure hx₀)
      have hg₀_ne_e : g₀.1 ≠ e := fun hge ↦ hY₁_inf (hZ_fin.subset fun x hx ↦
        ⟨(hY₁_mul x hx).1.trans hge, (hY₁_mul x hx).2.trans hge⟩)
      let g₁ : ↥S₁ := ⟨g₀.1, hg₀_S₁⟩
      have hg₁_H : g₁ ∈ greenHClass e₁ := by
        have hpow_g : ppow g₁ rPN = e₁ :=
          Subtype.ext ((coe_ppow S₁ g₁ rPN).trans (ppow_card_greenHClass_eq he hHe g₀.2))
        have hg_mul : g₁ * e₁ = g₁ := Subtype.ext ((hS₁_H g₀.1 hg₀_S₁).1.symm.trans
          (he.mul_eq_right_of_greenRLE g₀.2.greenR.1))
        have he₁_g₁ : e₁ * g₁ = g₁ := (Subtype.ext (hS₁_H g₀.1 hg₀_S₁).1).trans hg_mul
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt rPN.pos) with hr1 | hr2
        · exfalso; have hrPN1 : rPN = 1 := PNat.eq hr1.symm
          rw [hrPN1, ppow_one] at hpow_g; exact hg₀_ne_e (congrArg Subtype.val hpow_g)
        · let d : ℕ+ := ⟨(rPN : ℕ) - 1, by omega⟩
          have hd1 : d + 1 = rPN := PNat.eq (by
            rw [PNat.add_coe, PNat.one_coe]; change ((rPN : ℕ) - 1) + 1 = (rPN : ℕ); omega)
          have hpow_d1 : ppow g₁ (d + 1) = e₁ := hd1 ▸ hpow_g
          exact ⟨⟨hg_mul ▸ greenLLE_mul_left g₁ e₁,
              ((ppow_succ g₁ d).symm.trans hpow_d1) ▸ greenLLE_mul_left (ppow g₁ d) g₁⟩,
            ⟨he₁_g₁ ▸ greenRLE_mul_right e₁ g₁,
              (by rwa [add_comm d 1, ppow_add, ppow_one] at hpow_d1) ▸
                greenRLE_mul_right g₁ (ppow g₁ d)⟩⟩
      have hH_e₁ : 2 ≤ Nat.card (greenHClass e₁) := by
        have : Finite (greenHClass e₁) := (finite_greenHClass_subsemigroup hH S₁ e₁ he₁).to_subtype
        have h1_lt : 1 < Nat.card (greenHClass e₁) := Finite.one_lt_card_iff_nontrivial.mpr
          ⟨⟨⟨g₁, hg₁_H⟩, ⟨e₁, mem_greenHClass_self e₁⟩, fun h ↦
            hg₀_ne_e (congrArg Subtype.val (Subtype.ext_iff.mp h))⟩⟩
        omega
      have hES₁ := finite_isIdempotentElem_subsemigroup hE S₁
      have hHS₁ := finite_greenHClass_subsemigroup hH S₁
      obtain ⟨T', hT'_inf, hT'_fin⟩ := exists_infinite_mul_finite_of_finite_ideal
        (hPer.subsemigroup S₁) hES₁ hHS₁ hI_ideal ⟨e₁, mem_greenHClass_self e⟩ hI_fin
        ((Set.infinite_univ.sdiff hI_fin).mono fun _ h ↦ ((Set.mem_sdiff _).mp h).2) he₁
        (mem_greenHClass_self e) (Or.inr hH_e₁)
        ((periodicMeasure_subsemigroup_le (hE := hE) (hH := hH) S₁ hES₁ hHS₁).trans hm_le) ih
      exact lift_subsemigroup_mul_finite S₁ T' hT'_inf hT'_fin

/-- Shevrin's reduction for periodic semigroups: every infinite periodic semigroup with finitely
many idempotent elements and finite $\mathcal{H}$-classes (equivalently, finite maximal subgroups)
contains an infinite subsemigroup $T$ whose product set $T^2 = \{x y \mid x, y \in T\}$ is finite.
-/
theorem IsPeriodic.exists_infinite_mul_finite_of_finite_idempotents {S : Type*} [Semigroup S]
    (hPer : IsPeriodic S) [Infinite S]
    (hE : {e : S | IsIdempotentElem e}.Finite)
    (hH : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite) :
    ∃ T : Subsemigroup S, Infinite T ∧ {w : S | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite :=
  exists_infinite_mul_finite_of_periodic_aux
    (periodicMeasure S hE hH) hPer inferInstance hE hH le_rfl

end PeriodicReduction

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section SharpnessAndWitnesses

/-- Sharpness witness: no infinite group contains an infinite subsemigroup with finite square. -/
theorem not_exists_infinite_mul_finite_of_group {G : Type*} [Group G] :
    ¬ ∃ T : Subsemigroup G, Infinite T ∧ {w : G | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
  rintro ⟨T, hT, hFin⟩
  let t₀ : T := Classical.arbitrary T
  let f : T → {w : G | ∃ x ∈ T, ∃ y ∈ T, x * y = w} :=
    fun x ↦ ⟨t₀.1 * x.1, t₀.1, t₀.2, x.1, x.2, rfl⟩
  have := hFin.to_subtype
  exact @not_finite T hT (Finite.of_injective f fun _ _ h ↦
    Subtype.ext (mul_left_cancel (congrArg (fun u ↦ u.1) h)))

/-- Sharpness witness: no left-zero semigroup contains an infinite subsemigroup with finite
square, showing the finite-idempotent hypothesis in
`Semigroup.IsPeriodic.exists_infinite_mul_finite_of_finite_idempotents` cannot be omitted. -/
theorem not_exists_infinite_mul_finite_leftZeroSemigroup {α : Type*} :
    ¬ ∃ T : Subsemigroup (LeftZeroSemigroup α),
      Infinite T ∧ {w : LeftZeroSemigroup α | ∃ x ∈ T, ∃ y ∈ T, x * y = w}.Finite := by
  rintro ⟨T, hT, hFin⟩
  let f : T → {w : LeftZeroSemigroup α | ∃ x ∈ T, ∃ y ∈ T, x * y = w} :=
    fun x ↦ ⟨x.1, x.1, x.2, x.1, x.2, LeftZeroSemigroup.mul_eq x.1 x.1⟩
  have := hFin.to_subtype
  exact @not_finite T hT (Finite.of_injective f fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.1) h))

/-- Positive witness: there exists an infinite nil semigroup (namely $\mathbb{N}$ equipped with
constant zero multiplication $x \cdot y = 0$). -/
theorem exists_infinite_nilSemigroup_witness :
    ∃ (S : Type) (_ : Semigroup S), Infinite S ∧ IsNilSemigroup S :=
  ⟨ℕ, { mul := fun _ _ ↦ 0, mul_assoc := fun _ _ _ ↦ rfl }, inferInstance,
   0, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨⟨2, Nat.two_pos⟩, rfl⟩⟩

end SharpnessAndWitnesses
end Semigroup
