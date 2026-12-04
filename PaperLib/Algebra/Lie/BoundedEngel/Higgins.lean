/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.BoundedEngel.AbelianSocle
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Basic

import PaperLib.Algebra.Lie.BoundedEngel.CommutatorReduction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Higgins's Solvable-Engel Theorem and Sharpness Counterexamples

This module establishes Higgins's theorem proving nilpotency of solvable bounded-Engel Lie
algebras when `n!` is invertible in the base ring, together with sharpness counterexamples
demonstrating the necessity of the factorial invertibility hypothesis and of the solvability
hypothesis under standard Lean axioms:

1. **Higgins's nilpotency bound** (`PaperLib.LieAlgebra.higginsBound`):
   `C(n, r) = ∑ i ∈ Finset.range r, n ^ i`, satisfying `higginsBound_zero`, `higginsBound_succ`,
   and `higginsBound_one_left`.
2. **Higgins's theorem** (`PaperLib.LieAlgebra.lowerCentralSeries_higginsBound_eq_bot`,
   `PaperLib.LieAlgebra.isNilpotent_of_isSolvable_of_isBoundedEngel`,
   `PaperLib.LieAlgebra.abelianSocleSeries_higginsBound_eq_top_of_derivedSeries_eq_bot`): over any
   commutative ring `R` with `IsUnit ((n.factorial : ℕ) : R)`, every `n`-Engel `R`-Lie algebra `L`
   with `derivedSeries R L r = ⊥` satisfies `lowerCentralSeries R L L (higginsBound n r) = ⊥` and
   `abelianSocleSeries R L (higginsBound n r) = ⊤`; hence every solvable `n`-Engel `R`-Lie
   algebra is nilpotent. In particular, this holds over any field of characteristic `0` or prime
   characteristic `p > n`.
3. **Sharpness counterexamples** (`PaperLib.LieAlgebra.HigginsCharTwoCounterexample`,
   `PaperLib.LieAlgebra.isBoundedEngel_three_higginsCharTwoCounterexample`,
   `PaperLib.LieAlgebra.derivedSeries_two_higginsCharTwoCounterexample`,
   `PaperLib.LieAlgebra.not_isNilpotent_higginsCharTwoCounterexample`,
   `PaperLib.LieAlgebra.abelianSocle_sl_fin_two_rat_eq_bot`,
   `PaperLib.LieAlgebra.abelianSocleSeries_sl_fin_two_rat_eq_bot`):
   - An infinite-dimensional metabelian (`derivedSeries ... 2 = ⊥`), `3`-Engel Lie algebra over
     `ZMod 2` that is not nilpotent (showing `IsUnit ((n.factorial : ℕ) : R)` cannot be dropped).
   - `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` has trivial abelian socle `⊥` and hence trivial
     ascending abelian-socle series (showing solvability cannot be dropped).

## Main definitions

* `PaperLib.LieAlgebra.higginsBound`: Higgins's nilpotency bound `C(n, r) = ∑ i ∈ Finset.range r,
  n ^ i`.
* `PaperLib.LieAlgebra.HigginsCharTwoCounterexample`: the metabelian `3`-Engel non-nilpotent Lie
  algebra over `ZMod 2`, with elementary derivations `deriv` and action `act`.

## Main results

* `PaperLib.LieAlgebra.higginsBound_zero`, `PaperLib.LieAlgebra.higginsBound_succ`,
  `PaperLib.LieAlgebra.higginsBound_one_left`.
* `PaperLib.LieAlgebra.lowerCentralSeries_higginsBound_eq_bot`,
  `PaperLib.LieAlgebra.isNilpotent_of_isSolvable_of_isBoundedEngel`,
  `PaperLib.LieAlgebra.abelianSocleSeries_higginsBound_eq_top_of_derivedSeries_eq_bot`.
* `PaperLib.LieAlgebra.isBoundedEngel_three_higginsCharTwoCounterexample`,
  `PaperLib.LieAlgebra.derivedSeries_two_higginsCharTwoCounterexample`,
  `PaperLib.LieAlgebra.not_isNilpotent_higginsCharTwoCounterexample`.
* `PaperLib.LieAlgebra.abelianSocle_sl_fin_two_rat_eq_bot`,
  `PaperLib.LieAlgebra.abelianSocleSeries_sl_fin_two_rat_eq_bot`.

## References

* P. J. Higgins, *"Lie rings satisfying the Engel condition"*, *Proc. Cambridge Philos. Soc.*
  **50** (1954), 8–15.
* A. I. Kostrikin, *Around Burnside*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3),
  Vol. 20, Springer-Verlag, Berlin, 1990, ISBN 3-540-50602-0.

## Tags

Lie algebra, Engel condition, solvable Lie algebra, nilpotent Lie algebra, Higgins theorem
-/

public section

namespace PaperLib

open _root_.LieAlgebra

namespace LieAlgebra

section HigginsBound

/-- **Higgins's nilpotency bound** `C(n, r) = ∑_{i < r} n ^ i` for an `n`-Engel Lie algebra of
derived length at most `r`. -/
@[expose]
def higginsBound (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, n ^ i

@[simp]
theorem higginsBound_zero (n : ℕ) : higginsBound n 0 = 0 := by
  simp [higginsBound]

theorem higginsBound_succ (n r : ℕ) : higginsBound n (r + 1) = n * higginsBound n r + 1 := by
  unfold higginsBound
  rw [Finset.sum_range_succ', pow_zero]
  simp_rw [pow_succ']
  rw [← Finset.mul_sum]

@[simp]
theorem higginsBound_one_left (r : ℕ) : higginsBound 1 r = r := by
  simp [higginsBound]

end HigginsBound

section HigginsTheorem

private theorem lowerCentralSeries_antitone {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    Antitone (LieModule.lowerCentralSeries R L L) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_le_right _ _

private theorem lowerCentralSeries_add_eq_span {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (c k : ℕ) :
    (LieModule.lowerCentralSeries R L L (c + k)).toSubmodule =
      Submodule.span R {z : L | ∃ (b : L) (a : Fin k → L),
        b ∈ LieModule.lowerCentralSeries R L L c ∧
        z = LieRing.leftNormedBracket (b :: List.ofFn a)} := by
  induction k with
  | zero =>
    rw [add_zero]
    apply le_antisymm
    · intro x hx
      refine Submodule.subset_span ⟨x, Fin.elim0, hx, ?_⟩
      simp
    · rw [Submodule.span_le]
      rintro _ ⟨b, a, hb, rfl⟩
      simpa using hb
  | succ k ih =>
    rw [← add_assoc, LieModule.lowerCentralSeries_succ]
    apply le_antisymm
    · intro u hu
      change u ∈ ⁅(⊤ : LieIdeal R L), LieModule.lowerCentralSeries R L L (c + k)⁆ at hu
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      refine Submodule.span_le.mpr ?_ hu
      rintro _ ⟨x, _, y, hy, rfl⟩
      rw [← LieSubmodule.mem_toSubmodule, ih] at hy
      have hmem : y ∈ (Submodule.span R {z : L | ∃ (b : L) (a : Fin (k + 1) → L),
          b ∈ LieModule.lowerCentralSeries R L L c ∧
          z = LieRing.leftNormedBracket (b :: List.ofFn a)}).comap
            (_root_.LieAlgebra.ad R L x) := by
        refine Submodule.span_le.mpr ?_ hy
        rintro _ ⟨b, a, hb, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, _root_.LieAlgebra.ad_apply]
        rw [← lie_skew]
        refine Submodule.neg_mem _ (Submodule.subset_span ⟨b, Fin.snoc a x, hb, ?_⟩)
        rw [List.ofFn_succ', List.concat_eq_append, LieRing.leftNormedBracket_cons_concat]
        simp
      exact hmem
    · rw [Submodule.span_le]
      rintro _ ⟨b, a, hb, rfl⟩
      rw [List.ofFn_succ', List.concat_eq_append, LieRing.leftNormedBracket_cons_concat,
        ← lie_skew]
      refine neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ?_)
      rw [← LieSubmodule.mem_toSubmodule, ih]
      exact Submodule.subset_span ⟨b, fun i ↦ a i.castSucc, hb, rfl⟩

private theorem leftNormedBracket_eq_zero_of_mem_abelian_ideal {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {A : LieIdeal R L} (hA : IsLieAbelian A)
    {b : L} (hb : b ∈ A) {xs : List L} (hxs : ∃ x ∈ xs, x ∈ A) :
    LieRing.leftNormedBracket (b :: xs) = 0 := by
  induction xs generalizing b with
  | nil =>
    rcases hxs with ⟨_, hmem, _⟩
    cases hmem
  | cons y ys ih =>
    rw [LieRing.leftNormedBracket_cons_cons]
    have hby : ⁅b, y⁆ ∈ A := by
      rw [← lie_skew]
      exact neg_mem (A.lie_mem hb)
    rcases hxs with ⟨x, hmem, hxA⟩
    rcases List.mem_cons.mp hmem with rfl | hys
    · have h0 : ⁅b, x⁆ = 0 :=
        Subtype.ext_iff.mp (hA.trivial ⟨b, hb⟩ ⟨x, hxA⟩)
      rw [h0]
      exact LieRing.leftNormedBracket_zero_cons ys
    · exact ih hby ⟨x, hys, hxA⟩

private theorem lowerCentralSeries_one_eq_bot_of_isLieAbelian {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [IsLieAbelian L] :
    LieModule.lowerCentralSeries R L L 1 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    ← LieSubmodule.toSubmodule_inj, LieSubmodule.lieIdeal_oper_eq_linear_span',
    LieSubmodule.bot_toSubmodule, Submodule.span_eq_bot]
  rintro _ ⟨x, _, y, _, rfl⟩
  exact trivial_lie_zero L L x y

/-- **Higgins's theorem (lower central series bound)**: if `n! ∈ Rˣ` and `L` is an `n`-Engel
`R`-Lie algebra with `derivedSeries R L r = ⊥`, then
`lowerCentralSeries R L L (higginsBound n r) = ⊥`. -/
theorem lowerCentralSeries_higginsBound_eq_bot {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {n r : ℕ} (hfact : IsUnit ((n.factorial : ℕ) : R))
    [LieRing.IsBoundedEngel n L] (hsolv : derivedSeries R L r = ⊥) :
    LieModule.lowerCentralSeries R L L (higginsBound n r) = ⊥ := by
  -- Step 1: Handle the degenerate Engel degrees `n = 0` (trivial) and `n = 1` (abelian).
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have _ : Subsingleton L := LieRing.isBoundedEngel_zero_iff_subsingleton.mp inferInstance
    refine eq_bot_iff.mpr fun x _ ↦ ?_
    rw [LieSubmodule.mem_bot]
    exact Subsingleton.elim x 0
  rcases Nat.eq_or_lt_of_le hn_pos with rfl | hn2
  · have _ : IsLieAbelian L := LieRing.isBoundedEngel_one_iff_isLieAbelian.mp inferInstance
    rw [higginsBound_one_left]
    cases r with
    | zero =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_zero] at hsolv
      rw [LieModule.lowerCentralSeries_zero, hsolv]
    | succ m =>
      exact eq_bot_iff.mpr ((lowerCentralSeries_antitone (by omega : 1 ≤ m + 1)).trans
        (le_of_eq lowerCentralSeries_one_eq_bot_of_isLieAbelian))
  -- Step 2: For `n ≥ 2`, induct on the derived length bound `r`.
  · induction r generalizing L with
    | zero =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_zero] at hsolv
      rw [higginsBound_zero, LieModule.lowerCentralSeries_zero, hsolv]
    | succ r ih =>
      let A : LieIdeal R L := derivedSeries R L r
      have hAA : ⁅A, A⁆ = ⊥ := by
        rw [← derivedSeriesOfIdeal_succ, ← derivedSeries_def]
        exact hsolv
      have hA_ab : IsLieAbelian A := by
        refine ⟨fun x y ↦ Subtype.ext ?_⟩
        have hmem : ⁅(x : L), (y : L)⁆ ∈ ⁅A, A⁆ := LieSubmodule.lie_mem_lie x.2 y.2
        rwa [hAA, LieSubmodule.mem_bot] at hmem
      have hq_solv : derivedSeries R (L ⧸ A) r = ⊥ := by
        rw [← LieIdeal.derivedSeries_map_eq r A.surjective_mkQ, LieIdeal.map_eq_bot_iff,
          LieIdeal.mkQ_ker A]
      have hlcs_le : LieModule.lowerCentralSeries R L L (higginsBound n r) ≤ A := by
        rw [← LieIdeal.mkQ_ker A, ← LieIdeal.map_eq_bot_iff,
          LieIdeal.lowerCentralSeries_map_eq (higginsBound n r) A.surjective_mkQ]
        exact ih hq_solv
      -- Step 3: Reduce length-`((n - 1) * c + 1)` brackets via Kostrikin commutator reduction
      -- and the pigeonhole principle to land inside the abelian ideal `A`.
      set c := higginsBound n r with hc_def
      rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
      · have htop_le : (⊤ : LieIdeal R L) ≤ A := by
          rw [← LieModule.lowerCentralSeries_zero (R := R) (L := L) (M := L), ← hc0]
          exact hlcs_le
        have _ : IsLieAbelian L := ⟨fun x y ↦ Subtype.ext_iff.mp
          (hA_ab.trivial ⟨x, htop_le (LieSubmodule.mem_top x)⟩
            ⟨y, htop_le (LieSubmodule.mem_top y)⟩)⟩
        rw [higginsBound_succ, ← hc_def, hc0, mul_zero, zero_add]
        exact lowerCentralSeries_one_eq_bot_of_isLieAbelian
      · let k := (n - 1) * c + 1
        have hsub : n = (n - 1) + 1 := by omega
        have hidx : higginsBound n (r + 1) = c + k := by
          rw [higginsBound_succ, ← hc_def]
          dsimp only [k]
          calc
            n * c + 1 = ((n - 1) + 1) * c + 1 := by nth_rw 1 [hsub]
            _ = c + ((n - 1) * c + 1) := by ring
        rw [hidx, ← LieSubmodule.toSubmodule_inj, lowerCentralSeries_add_eq_span,
          LieSubmodule.bot_toSubmodule, Submodule.span_eq_bot]
        rintro _ ⟨b, a, hb, rfl⟩
        have hk_ge : n ≤ k := by
          dsimp only [k]
          have hmul : n - 1 ≤ (n - 1) * c := Nat.le_mul_of_pos_right _ hc_pos
          omega
        have hred := leftNormedBracket_mem_span_commutatorTrees (by omega : 1 ≤ n) hfact hk_ge b a
        have hspan_bot : Submodule.span R {z : L | ∃ (ts : Fin (n - 1) → FreeMagma (Fin k)),
            (∑ j, (ts j).weight) = k ∧
              z = LieRing.leftNormedBracket (b :: List.ofFn (fun j ↦ (ts j).evalLie a))} = ⊥ := by
          rw [Submodule.span_eq_bot]
          rintro _ ⟨ts, hwt, rfl⟩
          have hex_heavy : ∃ j₀ : Fin (n - 1), c + 1 ≤ (ts j₀).weight := by
            by_contra hall
            push Not at hall
            have hsum_le : (∑ j : Fin (n - 1), (ts j).weight) ≤ ∑ _j : Fin (n - 1), c :=
              Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (hall j)
            rw [hwt, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
            dsimp only [k] at hsum_le
            omega
          obtain ⟨j₀, hj₀⟩ := hex_heavy
          have heval_mem : (ts j₀).evalLie a ∈ A := by
            apply hlcs_le
            exact (lowerCentralSeries_antitone (by omega : c ≤ (ts j₀).weight - 1))
              (FreeMagma.evalLie_mem_lowerCentralSeries a (ts j₀))
          refine leftNormedBracket_eq_zero_of_mem_abelian_ideal hA_ab (hlcs_le hb) ?_
          refine ⟨(ts j₀).evalLie a, ?_, heval_mem⟩
          rw [List.mem_ofFn]
          exact ⟨j₀, rfl⟩
        rw [hspan_bot, Submodule.mem_bot] at hred
        exact hred

/-- **Higgins's theorem (solvable-Engel nilpotency)**: over a commutative ring `R` in which `n!`
is a unit, every solvable `n`-Engel `R`-Lie algebra is nilpotent. -/
theorem isNilpotent_of_isSolvable_of_isBoundedEngel {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {n : ℕ} (hfact : IsUnit ((n.factorial : ℕ) : R))
    [LieRing.IsBoundedEngel n L] [IsSolvable L] :
    LieRing.IsNilpotent L := by
  obtain ⟨r, hr⟩ := IsSolvable.solvable (R := R) (L := L)
  exact LieModule.isNilpotent_iff (R := R) (L := L) (M := L) |>.mpr
    ⟨higginsBound n r, lowerCentralSeries_higginsBound_eq_bot hfact hr⟩

/-- **Higgins's theorem (abelian-socle exhaustion)**: over a commutative ring `R` in which `n!`
is a unit, any `n`-Engel `R`-Lie algebra with `derivedSeries R L r = ⊥` satisfies
`abelianSocleSeries R L (higginsBound n r) = ⊤`. -/
theorem abelianSocleSeries_higginsBound_eq_top_of_derivedSeries_eq_bot {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {n r : ℕ} (hfact : IsUnit ((n.factorial : ℕ) : R))
    [LieRing.IsBoundedEngel n L] (hsolv : derivedSeries R L r = ⊥) :
    abelianSocleSeries R L (higginsBound n r) = ⊤ :=
  abelianSocleSeries_eq_top_of_lowerCentralSeries_eq_bot
    (lowerCentralSeries_higginsBound_eq_bot hfact hsolv)

private structure HeisenbergRat where
  x : ℚ
  y : ℚ
  z : ℚ

private theorem heisenbergRat_ext {a b : HeisenbergRat}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp only at hx hy hz; subst hx; subst hy; subst hz; rfl

private instance instZeroHeisenbergRat : Zero HeisenbergRat := ⟨⟨0, 0, 0⟩⟩

private instance instAddHeisenbergRat : Add HeisenbergRat :=
  ⟨fun a b ↦ ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩

private instance instNegHeisenbergRat : Neg HeisenbergRat :=
  ⟨fun a ↦ ⟨-a.x, -a.y, -a.z⟩⟩

private instance instSubHeisenbergRat : Sub HeisenbergRat :=
  ⟨fun a b ↦ ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩

private instance instSMulNatHeisenbergRat : SMul ℕ HeisenbergRat :=
  ⟨fun n a ↦ ⟨n • a.x, n • a.y, n • a.z⟩⟩

private instance instSMulIntHeisenbergRat : SMul ℤ HeisenbergRat :=
  ⟨fun n a ↦ ⟨n • a.x, n • a.y, n • a.z⟩⟩

private instance instSMulRatHeisenbergRat : SMul ℚ HeisenbergRat :=
  ⟨fun c a ↦ ⟨c * a.x, c * a.y, c * a.z⟩⟩

private instance instAddCommGroupHeisenbergRat : AddCommGroup HeisenbergRat where
  add_assoc _ _ _ := heisenbergRat_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := heisenbergRat_ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := heisenbergRat_ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := heisenbergRat_ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := heisenbergRat_ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  neg_add_cancel _ := heisenbergRat_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := heisenbergRat_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ :=
    heisenbergRat_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := heisenbergRat_ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := heisenbergRat_ext
    (SubNegMonoid.zsmul_succ' n a.x)
    (SubNegMonoid.zsmul_succ' n a.y)
    (SubNegMonoid.zsmul_succ' n a.z)
  zsmul_neg' n a := heisenbergRat_ext
    (SubNegMonoid.zsmul_neg' n a.x)
    (SubNegMonoid.zsmul_neg' n a.y)
    (SubNegMonoid.zsmul_neg' n a.z)

private instance instModuleHeisenbergRat : Module ℚ HeisenbergRat where
  one_smul _ := heisenbergRat_ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := heisenbergRat_ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := heisenbergRat_ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := heisenbergRat_ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := heisenbergRat_ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := heisenbergRat_ext (zero_mul _) (zero_mul _) (zero_mul _)

private instance instBracketHeisenbergRat : Bracket HeisenbergRat HeisenbergRat where
  bracket a b := ⟨0, 0, a.x * b.y - a.y * b.x⟩

private instance instLieRingHeisenbergRat : LieRing HeisenbergRat where
  add_lie a b c := by
    refine heisenbergRat_ext ?_ ?_ ?_
    · change (0 : ℚ) = 0 + 0; norm_num
    · change (0 : ℚ) = 0 + 0; norm_num
    · change (a.x + b.x) * c.y - (a.y + b.y) * c.x =
        (a.x * c.y - a.y * c.x) + (b.x * c.y - b.y * c.x)
      ring
  lie_add a b c := by
    refine heisenbergRat_ext ?_ ?_ ?_
    · change (0 : ℚ) = 0 + 0; norm_num
    · change (0 : ℚ) = 0 + 0; norm_num
    · change a.x * (b.y + c.y) - a.y * (b.x + c.x) =
        (a.x * b.y - a.y * b.x) + (a.x * c.y - a.y * c.x)
      ring
  lie_self a := by
    refine heisenbergRat_ext rfl rfl ?_
    change a.x * a.y - a.y * a.x = 0
    ring
  leibniz_lie a b c := by
    refine heisenbergRat_ext ?_ ?_ ?_
    · change (0 : ℚ) = 0 + 0; norm_num
    · change (0 : ℚ) = 0 + 0; norm_num
    · change a.x * 0 - a.y * 0 = (0 * c.y - 0 * c.x) + (b.x * 0 - b.y * 0)
      ring

private instance instLieAlgebraHeisenbergRat : LieAlgebra ℚ HeisenbergRat where
  lie_smul c a b := by
    refine heisenbergRat_ext ?_ ?_ ?_
    · change (0 : ℚ) = c * 0; norm_num
    · change (0 : ℚ) = c * 0; norm_num
    · change a.x * (c * b.y) - a.y * (c * b.x) = c * (a.x * b.y - a.y * b.x)
      ring

private example :
    (⁅(⟨1, 0, 0⟩ : HeisenbergRat), (⟨0, 1, 0⟩ : HeisenbergRat)⁆ ≠ 0) ∧
      LieModule.lowerCentralSeries ℚ HeisenbergRat HeisenbergRat (higginsBound 2 2) = ⊥ := by
  have hne : ⁅(⟨1, 0, 0⟩ : HeisenbergRat), (⟨0, 1, 0⟩ : HeisenbergRat)⁆ ≠ 0 := by
    intro h
    have hz := congrArg HeisenbergRat.z h
    change (1 : ℚ) * 1 - 0 * 0 = 0 at hz
    norm_num at hz
  have h2 : LieRing.IsBoundedEngel 2 HeisenbergRat := ⟨fun x y ↦ by
    simp only [LieRing.engelBracket_succ, LieRing.engelBracket_zero]
    refine heisenbergRat_ext rfl rfl ?_
    change 0 * x.y - 0 * x.x = 0
    ring⟩
  have hsolv : derivedSeries ℚ HeisenbergRat 2 = ⊥ := by
    have hxy : ∀ z ∈ derivedSeries ℚ HeisenbergRat 1, z.x = 0 ∧ z.y = 0 := by
      intro z hz
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, _, b, _, rfl⟩
        exact ⟨rfl, rfl⟩
      | zero => exact ⟨rfl, rfl⟩
      | add u v _ _ hu hv =>
        exact ⟨by change u.x + v.x = 0; rw [hu.1, hv.1, add_zero],
          by change u.y + v.y = 0; rw [hu.2, hv.2, add_zero]⟩
      | smul c u _ hu =>
        exact ⟨by change c * u.x = 0; rw [hu.1, mul_zero],
          by change c * u.y = 0; rw [hu.2, mul_zero]⟩
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def, eq_bot_iff,
      LieSubmodule.lie_le_iff]
    intro u hu v _hv
    rw [LieSubmodule.mem_bot]
    refine heisenbergRat_ext rfl rfl ?_
    change u.x * v.y - u.y * v.x = 0
    rw [(hxy u hu).1, (hxy u hu).2]
    ring
  exact ⟨hne, lowerCentralSeries_higginsBound_eq_bot (n := 2) (r := 2) (by norm_num) hsolv⟩

end HigginsTheorem

section Sharpness

/-- **Higgins's characteristic-2 counterexample**: `U ⊕ V` over `ZMod 2` where
`U = ℕ →₀ ZMod 2` acts on `V = Finset ℕ →₀ ZMod 2` via derivations `D_i(e_S) = e_{S ∪ {i}}`
(`i ∉ S`) and `0` (`i ∈ S`), with bracket `[(u₁, v₁), (u₂, v₂)] = (0, ρ(u₁)(v₂) + ρ(u₂)(v₁))`. -/
@[expose]
def HigginsCharTwoCounterexample : Type :=
  (ℕ →₀ ZMod 2) × (Finset ℕ →₀ ZMod 2)

namespace HigginsCharTwoCounterexample

noncomputable instance instAddCommGroup : AddCommGroup HigginsCharTwoCounterexample :=
  inferInstanceAs (AddCommGroup ((ℕ →₀ ZMod 2) × (Finset ℕ →₀ ZMod 2)))

noncomputable instance instModule : Module (ZMod 2) HigginsCharTwoCounterexample :=
  inferInstanceAs (Module (ZMod 2) ((ℕ →₀ ZMod 2) × (Finset ℕ →₀ ZMod 2)))

noncomputable instance instInhabited : Inhabited HigginsCharTwoCounterexample :=
  ⟨0⟩

/-- First projection `U = ℕ →₀ ZMod 2` of an element of `HigginsCharTwoCounterexample`. -/
@[expose]
def fst (x : HigginsCharTwoCounterexample) : ℕ →₀ ZMod 2 := x.1

/-- Second projection `V = Finset ℕ →₀ ZMod 2` of an element of `HigginsCharTwoCounterexample`. -/
@[expose]
def snd (x : HigginsCharTwoCounterexample) : Finset ℕ →₀ ZMod 2 := x.2

@[ext]
theorem ext {x y : HigginsCharTwoCounterexample} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) :
    x = y :=
  Prod.ext h₁ h₂

@[simp]
theorem fst_mk (u : ℕ →₀ ZMod 2) (v : Finset ℕ →₀ ZMod 2) :
    fst (u, v) = u := rfl

@[simp]
theorem snd_mk (u : ℕ →₀ ZMod 2) (v : Finset ℕ →₀ ZMod 2) :
    snd (u, v) = v := rfl

@[simp]
theorem fst_zero : (0 : HigginsCharTwoCounterexample).fst = 0 := rfl

@[simp]
theorem snd_zero : (0 : HigginsCharTwoCounterexample).snd = 0 := rfl

@[simp]
theorem fst_add (x y : HigginsCharTwoCounterexample) : (x + y).fst = x.fst + y.fst := rfl

@[simp]
theorem snd_add (x y : HigginsCharTwoCounterexample) : (x + y).snd = x.snd + y.snd := rfl

@[simp]
theorem fst_neg (x : HigginsCharTwoCounterexample) : (-x).fst = -x.fst := rfl

@[simp]
theorem snd_neg (x : HigginsCharTwoCounterexample) : (-x).snd = -x.snd := rfl

@[simp]
theorem fst_sub (x y : HigginsCharTwoCounterexample) : (x - y).fst = x.fst - y.fst := rfl

@[simp]
theorem snd_sub (x y : HigginsCharTwoCounterexample) : (x - y).snd = x.snd - y.snd := rfl

@[simp]
theorem fst_smul (c : ZMod 2) (x : HigginsCharTwoCounterexample) : (c • x).fst = c • x.fst := rfl

@[simp]
theorem snd_smul (c : ZMod 2) (x : HigginsCharTwoCounterexample) : (c • x).snd = c • x.snd := rfl

instance instNontrivial : Nontrivial HigginsCharTwoCounterexample :=
  ⟨⟨(Finsupp.single 0 1, 0), 0, fun h ↦ by
    have h0 := congrArg (fun z : HigginsCharTwoCounterexample ↦ z.fst 0) h
    change (Finsupp.single 0 (1 : ZMod 2)) 0 = (0 : ZMod 2) at h0
    simp only [Finsupp.single_eq_same] at h0
    exact one_ne_zero h0⟩⟩

/-- Elementary derivation `D_i` on `Finset ℕ →₀ ZMod 2` mapping `e_S` to `e_{S ∪ {i}}` when `i ∉ S`
and `0` when `i ∈ S`. -/
noncomputable def deriv (i : ℕ) :
    (Finset ℕ →₀ ZMod 2) →ₗ[ZMod 2] (Finset ℕ →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun S : Finset ℕ ↦
    if i ∈ S then 0 else Finsupp.single (insert i S) 1

/-- Linear action `ρ : (ℕ →₀ ZMod 2) → End_{ZMod 2}(Finset ℕ →₀ ZMod 2)` extending `i ↦ deriv i`. -/
noncomputable def act :
    (ℕ →₀ ZMod 2) →ₗ[ZMod 2] ((Finset ℕ →₀ ZMod 2) →ₗ[ZMod 2] (Finset ℕ →₀ ZMod 2)) :=
  Finsupp.linearCombination (ZMod 2) deriv

@[simp]
theorem deriv_single_one (i : ℕ) (S : Finset ℕ) :
    deriv i (Finsupp.single S 1) = if i ∈ S then 0 else Finsupp.single (insert i S) 1 := by
  simp [deriv]

@[simp]
theorem act_single_one (i : ℕ) (v : Finset ℕ →₀ ZMod 2) :
    act (Finsupp.single i 1) v = deriv i v := by
  simp [act]

private theorem finsupp_induction_basis {α : Type*} (P : (α →₀ ZMod 2) → Prop)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hsmul : ∀ (c : ZMod 2) u, P u → P (c • u))
    (hsingle : ∀ a : α, P (Finsupp.single a 1)) (u : α →₀ ZMod 2) : P u := by
  induction u using Finsupp.induction with
  | zero => exact h0
  | single_add a c v _ _ ih =>
    have hsc : Finsupp.single a c = c • Finsupp.single a 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc]
    exact hadd _ _ (hsmul c _ (hsingle a)) ih

/-- Each elementary derivation `deriv i` satisfies `D_i ∘ D_i = 0`. -/
@[simp]
theorem deriv_self_apply (i : ℕ) (v : Finset ℕ →₀ ZMod 2) :
    deriv i (deriv i v) = 0 := by
  refine finsupp_induction_basis (fun w ↦ deriv i (deriv i w) = 0)
    (by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ h ↦ by simp [h]) ?_ v
  intro S
  rw [deriv_single_one]
  split_ifs with hiS
  · simp
  · simp [Finset.mem_insert_self i S]

/-- Elementary derivations pairwise commute: `D_i ∘ D_j = D_j ∘ D_i`. -/
theorem deriv_comm_apply (i j : ℕ) (v : Finset ℕ →₀ ZMod 2) :
    deriv i (deriv j v) = deriv j (deriv i v) := by
  refine finsupp_induction_basis (fun w ↦ deriv i (deriv j w) = deriv j (deriv i w))
    (by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ h ↦ by simp [h]) ?_ v
  intro S
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [deriv_single_one, deriv_single_one]
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
    · simp [hiS, hjS]
    · simp [hiS, hjS]
    · simp [hiS, hjS]
    · have hi_ins : i ∉ insert j S := by simp [hij, hiS]
      have hj_ins : j ∉ insert i S := by simp [hij.symm, hjS]
      simp [hiS, hjS, hi_ins, hj_ins, Finset.insert_comm]

/-- Elementary derivations commute with the action `act u`. -/
theorem deriv_act_comm (i : ℕ) (u : ℕ →₀ ZMod 2) (v : Finset ℕ →₀ ZMod 2) :
    deriv i (act u v) = act u (deriv i v) := by
  refine finsupp_induction_basis (fun w ↦ deriv i (act w v) = act w (deriv i v))
    (by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ h ↦ by simp [h]) ?_ u
  intro j
  simp [deriv_comm_apply]

/-- The operators `act u₁` and `act u₂` commute on `Finset ℕ →₀ ZMod 2`. -/
theorem act_comm (u₁ u₂ : ℕ →₀ ZMod 2) (v : Finset ℕ →₀ ZMod 2) :
    act u₁ (act u₂ v) = act u₂ (act u₁ v) := by
  refine finsupp_induction_basis (fun w ↦ act w (act u₂ v) = act u₂ (act w v))
    (by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ h ↦ by simp [h]) ?_ u₁
  intro i
  simp [deriv_act_comm]

private theorem add_self_eq_zero_zmod_two {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x : M) : x + x = 0 := by
  have h2 : (1 + 1 : ZMod 2) = 0 := rfl
  rw [← one_smul (ZMod 2) x, ← add_smul, h2, zero_smul]

/-- In characteristic `2`, every operator `act u` squares to zero (`act u (act u v) = 0`). -/
@[simp]
theorem act_self_apply (u : ℕ →₀ ZMod 2) (v : Finset ℕ →₀ ZMod 2) :
    act u (act u v) = 0 := by
  refine finsupp_induction_basis (fun w ↦ act w (act w v) = 0)
    (by simp) ?_ (fun _ _ h ↦ by simp [h]) ?_ u
  · intro u₁ u₂ h₁ h₂
    simp only [map_add, LinearMap.add_apply, h₁, h₂, zero_add, add_zero, act_comm u₁ u₂ v]
    exact add_self_eq_zero_zmod_two _
  · intro i
    simp

noncomputable instance instBracket :
    Bracket HigginsCharTwoCounterexample HigginsCharTwoCounterexample where
  bracket x y := (0, act x.fst y.snd + act y.fst x.snd)

@[simp]
theorem fst_bracket (x y : HigginsCharTwoCounterexample) :
    ⁅x, y⁆.fst = 0 := rfl

@[simp]
theorem snd_bracket (x y : HigginsCharTwoCounterexample) :
    ⁅x, y⁆.snd = act x.fst y.snd + act y.fst x.snd := rfl

noncomputable instance instLieRing : LieRing HigginsCharTwoCounterexample where
  add_lie x y z := by
    refine HigginsCharTwoCounterexample.ext ?_ ?_
    · simp
    · simp only [snd_bracket, fst_add, snd_add, map_add, LinearMap.add_apply]
      abel
  lie_add x y z := by
    refine HigginsCharTwoCounterexample.ext ?_ ?_
    · simp
    · simp only [snd_bracket, fst_add, snd_add, map_add, LinearMap.add_apply]
      abel
  lie_self x := by
    refine HigginsCharTwoCounterexample.ext ?_ ?_
    · rfl
    · simp only [snd_bracket, snd_zero]
      exact add_self_eq_zero_zmod_two _
  leibniz_lie x y z := by
    refine HigginsCharTwoCounterexample.ext ?_ ?_
    · simp
    · simp only [snd_bracket, fst_bracket, snd_add, map_zero, LinearMap.zero_apply, zero_add,
        add_zero, map_add]
      rw [act_comm x.fst y.fst z.snd, act_comm x.fst z.fst y.snd, act_comm z.fst y.fst x.snd]
      set u := act y.fst (act x.fst z.snd)
      set v := act z.fst (act x.fst y.snd)
      set w := act y.fst (act z.fst x.snd)
      calc
        u + v = u + v + (w + w) := by rw [add_self_eq_zero_zmod_two w, add_zero]
        _ = v + w + (u + w) := by abel

noncomputable instance instLieAlgebra : LieAlgebra (ZMod 2) HigginsCharTwoCounterexample where
  lie_smul c x y := by
    refine HigginsCharTwoCounterexample.ext ?_ ?_
    · simp
    · simp only [snd_bracket, fst_smul, snd_smul, map_smul, LinearMap.smul_apply, smul_add]

end HigginsCharTwoCounterexample

/-- `HigginsCharTwoCounterexample` is `3`-Engel (`[y, _3 x] = 0`). -/
theorem isBoundedEngel_three_higginsCharTwoCounterexample :
    LieRing.IsBoundedEngel 3 HigginsCharTwoCounterexample where
  engel_eq_zero x y := by
    change ⁅⁅⁅y, x⁆, x⁆, x⁆ = 0
    refine HigginsCharTwoCounterexample.ext ?_ ?_
    · rfl
    · simp only [HigginsCharTwoCounterexample.snd_bracket,
        HigginsCharTwoCounterexample.fst_bracket, HigginsCharTwoCounterexample.snd_zero,
        map_zero, LinearMap.zero_apply, zero_add, map_add,
        HigginsCharTwoCounterexample.act_self_apply, add_zero]

/-- `HigginsCharTwoCounterexample` is metabelian (`derivedSeries (ZMod 2) ... 2 = ⊥`). -/
theorem derivedSeries_two_higginsCharTwoCounterexample :
    derivedSeries (ZMod 2) HigginsCharTwoCounterexample 2 = ⊥ := by
  have hfst : ∀ z ∈ derivedSeries (ZMod 2) HigginsCharTwoCounterexample 1, z.fst = 0 := by
    intro z hz
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨x, _, y, _, rfl⟩
      rfl
    | zero => rfl
    | add u v _ _ hu hv =>
      rw [HigginsCharTwoCounterexample.fst_add, hu, hv, add_zero]
    | smul c u _ hu =>
      rw [HigginsCharTwoCounterexample.fst_smul, hu, smul_zero]
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def, eq_bot_iff,
    LieSubmodule.lie_le_iff]
  intro x hx y hy
  rw [LieSubmodule.mem_bot]
  refine HigginsCharTwoCounterexample.ext ?_ ?_
  · rfl
  · simp [hfst x hx, hfst y hy]

/-- `HigginsCharTwoCounterexample` is not nilpotent. -/
theorem not_isNilpotent_higginsCharTwoCounterexample :
    ¬ LieRing.IsNilpotent HigginsCharTwoCounterexample := by
  intro hnil
  obtain ⟨m, hm⟩ := LieModule.isNilpotent_iff (R := ZMod 2)
    (L := HigginsCharTwoCounterexample) (M := HigginsCharTwoCounterexample) |>.mp hnil
  let gen : ℕ → HigginsCharTwoCounterexample := fun i ↦ (Finsupp.single i 1, 0)
  let elem : Finset ℕ → HigginsCharTwoCounterexample := fun T ↦ (0, Finsupp.single T 1)
  let w : ℕ → HigginsCharTwoCounterexample := fun k ↦
    LieRing.leftNormedBracket (elem ∅ :: List.ofFn (fun i : Fin k ↦ gen i))
  have hw_succ : ∀ k : ℕ, w (k + 1) = ⁅w k, gen k⁆ := by
    intro k
    dsimp only [w]
    rw [List.ofFn_succ', List.concat_eq_append, LieRing.leftNormedBracket_cons_concat]
    rfl
  have hw_eq : ∀ k : ℕ, w k = elem (Finset.range k) := by
    intro k
    induction k with
    | zero =>
      dsimp only [w, elem, List.ofFn_zero]
      rfl
    | succ k ih =>
      rw [hw_succ, ih]
      refine HigginsCharTwoCounterexample.ext ?_ ?_
      · rfl
      · rw [Finset.range_add_one, HigginsCharTwoCounterexample.snd_bracket]
        change HigginsCharTwoCounterexample.act (0 : ℕ →₀ ZMod 2) (0 : Finset ℕ →₀ ZMod 2) +
            HigginsCharTwoCounterexample.act (Finsupp.single k 1)
              (Finsupp.single (Finset.range k) 1) =
          Finsupp.single (insert k (Finset.range k)) 1
        simp only [map_zero, zero_add, HigginsCharTwoCounterexample.act_single_one,
          HigginsCharTwoCounterexample.deriv_single_one, Finset.mem_range, lt_self_iff_false,
          ↓reduceIte]
  have hw_mem : ∀ k : ℕ,
      w k ∈ LieModule.lowerCentralSeries (ZMod 2) HigginsCharTwoCounterexample
        HigginsCharTwoCounterexample k := by
    intro k
    induction k with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.mem_top _
    | succ k ih =>
      rw [hw_succ, LieModule.lowerCentralSeries_succ, ← lie_skew]
      exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih)
  have hw0 : w m = 0 := by
    have hmem := hw_mem m
    rwa [hm, LieSubmodule.mem_bot] at hmem
  rw [hw_eq m] at hw0
  have h2 := congrArg (fun z : HigginsCharTwoCounterexample ↦ z.snd (Finset.range m)) hw0
  change (Finsupp.single (Finset.range m) (1 : ZMod 2)) (Finset.range m) = (0 : ZMod 2) at h2
  simp only [Finsupp.single_eq_same] at h2
  exact one_ne_zero h2

private theorem sl2_ideal_mem_right {I : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)}
    {U : SpecialLinear.sl (Fin 2) ℚ} (V : SpecialLinear.sl (Fin 2) ℚ) (hU : U ∈ I) :
    ⁅U, V⁆ ∈ I := by
  rw [← lie_skew]
  exact neg_mem (I.lie_mem hU)

private theorem sl2_abelian_bracket_eq_zero {I : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)}
    (hI : IsLieAbelian I) {U V : SpecialLinear.sl (Fin 2) ℚ} (hU : U ∈ I) (hV : V ∈ I) :
    ⁅U, V⁆ = 0 :=
  Subtype.ext_iff.mp (hI.trivial ⟨U, hU⟩ ⟨V, hV⟩)

/-- Over `ℚ`, the special linear Lie algebra `sl (Fin 2) ℚ` has trivial abelian socle `⊥`. -/
theorem abelianSocle_sl_fin_two_rat_eq_bot :
    abelianSocle ℚ (SpecialLinear.sl (Fin 2) ℚ) = ⊥ := by
  rw [abelianSocle_def, sSup_eq_bot]
  intro I hI
  rw [eq_bot_iff]
  intro X hX
  rw [LieSubmodule.mem_bot]
  let E : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.single 0 1 (by decide) 1
  let F : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.single 1 0 (by decide) 1
  have htr : X.val 0 0 + X.val 1 1 = 0 := by
    have hmem : Matrix.trace X.val = 0 := LinearMap.mem_ker.mp X.2
    simpa [Matrix.trace, Fin.sum_univ_two] using hmem
  have hd : X.val 1 1 = -X.val 0 0 := eq_neg_of_add_eq_zero_right htr
  -- Step 1: Annihilate `X 1 0` via `[[[X, E], E], [[X, E], E], F] = 0`.
  have hc : X.val 1 0 = 0 := by
    let Y₁ := ⁅⁅X, E⁆, E⁆
    have hY₁ : Y₁ ∈ I := sl2_ideal_mem_right E (sl2_ideal_mem_right E hX)
    have hY12 := sl2_abelian_bracket_eq_zero hI hY₁ (sl2_ideal_mem_right F hY₁)
    have h01 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 0 1) hY12
    simp only [Y₁, E, F, SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, SpecialLinear.val_single, Matrix.single_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at h01
    norm_num at h01
    ring_nf at h01
    exact sq_eq_zero_iff.mp (by linarith)
  -- Step 2: Annihilate `X 0 1` symmetrically via `[[[X, F], F], [[X, F], F], E] = 0`.
  have hb : X.val 0 1 = 0 := by
    let Z₁ := ⁅⁅X, F⁆, F⁆
    have hZ₁ : Z₁ ∈ I := sl2_ideal_mem_right F (sl2_ideal_mem_right F hX)
    have hZ12 := sl2_abelian_bracket_eq_zero hI hZ₁ (sl2_ideal_mem_right E hZ₁)
    have h10 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 1 0) hZ12
    simp only [Z₁, E, F, SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, SpecialLinear.val_single, Matrix.single_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at h10
    norm_num at h10
    ring_nf at h10
    exact sq_eq_zero_iff.mp (by linarith)
  -- Step 3: Annihilate the diagonal entry `X 0 0` via `[[X, E], [[X, E], F]] = 0`.
  have ha : X.val 0 0 = 0 := by
    let W₁ := ⁅X, E⁆
    have hW₁ : W₁ ∈ I := sl2_ideal_mem_right E hX
    have hW12 := sl2_abelian_bracket_eq_zero hI hW₁ (sl2_ideal_mem_right F hW₁)
    have h01 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 0 1) hW12
    simp only [W₁, E, F, SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, SpecialLinear.val_single, Matrix.single_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at h01
    norm_num at h01
    rw [hd] at h01
    ring_nf at h01
    exact sq_eq_zero_iff.mp (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-- Over `ℚ`, every term of the ascending abelian-socle series of `sl (Fin 2) ℚ` is `⊥`. -/
theorem abelianSocleSeries_sl_fin_two_rat_eq_bot (k : ℕ) :
    abelianSocleSeries ℚ (SpecialLinear.sl (Fin 2) ℚ) k = ⊥ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [abelianSocleSeries_succ, ih]
    let e : SpecialLinear.sl (Fin 2) ℚ ≃ₗ⁅ℚ⁆ SpecialLinear.sl (Fin 2) ℚ ⧸
        (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)) :=
      LieEquiv.ofBijective (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)).mkQ
        ⟨(LieHom.ker_eq_bot _).mp (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)).mkQ_ker,
          (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)).surjective_mkQ⟩
    have hcomap := abelianSocle_comap_of_equiv e
    rw [abelianSocle_sl_fin_two_rat_eq_bot] at hcomap
    have hbot : (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)).mkQ.ker = ⊥ :=
      (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)).mkQ_ker
    have hle : abelianSocle ℚ (SpecialLinear.sl (Fin 2) ℚ ⧸
        (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ))) ≤ ⊥ := by
      intro y hy
      obtain ⟨x, rfl⟩ := (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)).surjective_mkQ y
      have hx : x ∈ (abelianSocle ℚ (SpecialLinear.sl (Fin 2) ℚ ⧸
          (⊥ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)))).comap e.toLieHom := hy
      rw [hcomap, LieSubmodule.mem_bot] at hx
      simp [hx]
    rw [eq_bot_iff.mpr hle]
    exact hbot

end Sharpness

end LieAlgebra

end PaperLib
