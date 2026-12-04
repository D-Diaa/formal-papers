/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.BraidFlats
public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import PaperLib.Order.MobiusInversion.RLabelingNumerator
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coarse Flag Poincaré Polynomials of Hyperplane Arrangements and Braid Expansion

This module proves that the intersection lattice `Flat A` of any finite central hyperplane
arrangement `A` over an arbitrary field `K` is ranked by `Flat.rank`, defines the interval and
global Poincaré polynomials `intervalPoincarePoly` and `poincarePoly` together with their relation
to the central characteristic polynomial `charPolyCentral`, defines the coarse flag Poincaré
numerator `coarseFlagNumerator` and formal power series `coarseFlagSeries` with the rational
generating identity `(1 - X) ^ rank A * coarseFlagSeries A = coarseFlagNumerator A`, establishes
the signed $R$-labeling expansion via Björner's labeling on the braid arrangement
`braidCentral K ℓ`, and verifies concrete witnesses including `braidCentral K 3`.

## Main declarations

- **Rankedness of `Flat A`**: `HyperplaneArrangement.Flat.rank_covBy`,
  `HyperplaneArrangement.Flat.isRankedBy`.
- **Poincaré polynomials and `charPolyCentral` bridge**:
  `HyperplaneArrangement.intervalPoincarePoly`, `HyperplaneArrangement.poincarePoly`,
  `HyperplaneArrangement.coeff_poincarePoly_eq_charPolyCentral`,
  `HyperplaneArrangement.charPolyCentral_eval₂_eq_poincarePoly`.
- **Coarse flag numerator and generating series**:
  `HyperplaneArrangement.coarseFlagNumerator`,
  `HyperplaneArrangement.coarseFlagNumerator_eval_zero`,
  `HyperplaneArrangement.coarseFlagSeries`,
  `HyperplaneArrangement.one_sub_X_pow_mul_coarseFlagSeries`.
- **Signed $R$-labeling and braid arrangement expansion**:
  `HyperplaneArrangement.coarseFlagNumerator_eq_sum_maximalChains`,
  `HyperplaneArrangement.braidFlatLabel`, `HyperplaneArrangement.braidFlatLabel_isRLabeling`,
  `HyperplaneArrangement.braidFlatLabel_isChainInjective`,
  `HyperplaneArrangement.rank_braidCentral_eq`,
  `HyperplaneArrangement.coarseFlagNumerator_braidCentral`,
  `HyperplaneArrangement.coarseFlagNumerator_braidCentral_fin`.
- **Witnesses**: `HyperplaneArrangement.coarseFlagNumerator_empty`,
  `HyperplaneArrangement.coarseFlagNumerator_singleton`,
  `HyperplaneArrangement.poincarePoly_braidCentral_three`,
  `HyperplaneArrangement.coarseFlagNumerator_braidCentral_three`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane)

/-! ### 1. Rankedness of `Flat A` -/

section RankedFlats

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every covering relation `X ⋖ Y` in the intersection lattice `Flat A` increases `Flat.rank`
by `1`. -/
theorem Flat.rank_covBy {A : Finset (ℙ K (Dual K V))} {X Y : Flat A} (hXY : X ⋖ Y) :
    Y.rank = X.rank + 1 := by
  have hsub_lt : Y.subspace < X.subspace := Flat.lt_iff.mp hXY.lt
  have hex : ∃ H ∈ localize A Y.subspace, ¬ X.subspace ≤ hyperplane H := by
    by_contra h
    push Not at h
    have hle : X.subspace ≤ center (localize A Y.subspace) := le_center_iff.mpr h
    rw [center_localize_flat Y] at hle
    exact hsub_lt.not_ge hle
  obtain ⟨H, hHloc, hnotX⟩ := hex
  obtain ⟨hHA, hYH⟩ := mem_localize_iff.mp hHloc
  let Z : Flat A := Flat.ofHyperplane A hHA
  have hZY : Z ≤ Y := Flat.le_iff.mpr (by rw [Flat.subspace_ofHyperplane]; exact hYH)
  have hnotZX : ¬ Z ≤ X := fun hZX ↦
    hnotX (by simpa [Z, Flat.subspace_ofHyperplane] using Flat.le_iff.mp hZX)
  have hX_lt : X < X ⊔ Z := lt_of_le_of_ne le_sup_left fun h ↦
    hnotZX (le_sup_right.trans_eq h.symm)
  have hsupY : X ⊔ Z ≤ Y := sup_le hXY.le hZY
  have hsup_eq : X ⊔ Z = Y :=
    (hXY.eq_or_eq hX_lt.le hsupY).elim (fun h ↦ absurd h.symm hX_lt.ne) id
  have hsemi := Flat.rank_sup_add_rank_inf_le X Z
  rw [hsup_eq, Flat.rank_ofHyperplane A hHA] at hsemi
  have hlt := Flat.rank_lt_of_lt hXY.lt
  omega

/-- The intersection lattice `Flat A` of any finite central hyperplane arrangement `A` is ranked
by `Flat.rank`. -/
theorem Flat.isRankedBy (A : Finset (ℙ K (Dual K V))) :
    PosetChain.IsRankedBy (Flat A) Flat.rank :=
  PosetChain.isRankedBy_iff.mpr fun _ _ hXY ↦ Flat.rank_covBy hXY

end RankedFlats

/-! ### 2. Interval and global Poincaré polynomials -/

section Poincare

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma intervalRankPoincare_congr_decEq {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] (d₁ d₂ : DecidableEq α) (rk : α → ℕ) (a b : α) :
    @PosetChain.intervalRankPoincare α _ _ d₁ rk a b =
      @PosetChain.intervalRankPoincare α _ _ d₂ rk a b := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma strictChainsIoc_congr_dec {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    (d₁ d₂ : DecidableEq α) (l₁ l₂ : DecidableLT α) (a b : α) :
    @PosetChain.strictChainsIoc α _ _ d₁ l₁ a b =
      @PosetChain.strictChainsIoc α _ _ d₂ l₂ a b := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim l₁ l₂
  rfl

private lemma chainIntervalPoincare_congr_decEq {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] (d₁ d₂ : DecidableEq α) (rk : α → ℕ) (a b : α) (C : Finset α) :
    @PosetChain.chainIntervalPoincare α _ _ d₁ rk a b C =
      @PosetChain.chainIntervalPoincare α _ _ d₂ rk a b C := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma posetCoarseFlagNumerator_congr_dec {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] (d₁ d₂ : DecidableEq α) (l₁ l₂ : DecidableLT α)
    (rk : α → ℕ) (a b : α) :
    @PosetChain.posetCoarseFlagNumerator α _ _ d₁ l₁ rk a b =
      @PosetChain.posetCoarseFlagNumerator α _ _ d₂ l₂ rk a b := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim l₁ l₂
  rfl

private lemma maximalChainFinsetsIcc_congr_dec {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] (d₁ d₂ : DecidableEq α) (l₁ l₂ : DecidableLT α) (a b : α) :
    @PosetChain.maximalChainFinsetsIcc α _ _ d₁ l₁ a b =
      @PosetChain.maximalChainFinsetsIcc α _ _ d₂ l₂ a b := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim l₁ l₂
  rfl

/-- The interval Poincaré polynomial `Poin_{[X, Y]}(y)` of an interval `[X, Y]` in `Flat A`. -/
noncomputable def intervalPoincarePoly (A : Finset (ℙ K (Dual K V))) (X Y : Flat A) :
    Polynomial ℤ := by
  classical exact PosetChain.intervalRankPoincare Flat.rank X Y

/-- Definitional characterization of `intervalPoincarePoly` via
`PosetChain.intervalRankPoincare`. -/
theorem intervalPoincarePoly_def (A : Finset (ℙ K (Dual K V))) [DecidableEq (Flat A)]
    (X Y : Flat A) :
    intervalPoincarePoly A X Y = PosetChain.intervalRankPoincare Flat.rank X Y :=
  intervalRankPoincare_congr_decEq _ _ Flat.rank X Y

/-- On a singleton interval `[X, X]`, `intervalPoincarePoly` equals `1`. -/
@[simp]
theorem intervalPoincarePoly_self (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    intervalPoincarePoly A X X = 1 := by
  classical rw [intervalPoincarePoly_def, PosetChain.intervalRankPoincare_self]

/-- Expansion of `intervalPoincarePoly` in terms of `mobius`. -/
theorem intervalPoincarePoly_eq_sum_mobius (A : Finset (ℙ K (Dual K V))) (X Y : Flat A) :
    intervalPoincarePoly A X Y =
      ∑ Z ∈ Finset.Icc X Y,
        Polynomial.C ((-1 : ℤ) ^ (Z.rank - X.rank) * mobius A X Z) *
          Polynomial.X ^ (Z.rank - X.rank) := by
  classical
  rw [intervalPoincarePoly_def, PosetChain.intervalRankPoincare_def]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [← mobius_def A X Z]

/-- When `¬ X ≤ Y`, `intervalPoincarePoly A X Y = 0`. -/
theorem intervalPoincarePoly_of_not_le {A : Finset (ℙ K (Dual K V))} {X Y : Flat A}
    (h : ¬ X ≤ Y) : intervalPoincarePoly A X Y = 0 := by
  rw [intervalPoincarePoly_eq_sum_mobius, Finset.Icc_eq_empty h, Finset.sum_empty]

/-- On a covering interval `X ⋖ Y` in `Flat A`, `intervalPoincarePoly A X Y = 1 + Polynomial.X`. -/
theorem intervalPoincarePoly_of_covBy {A : Finset (ℙ K (Dual K V))} {X Y : Flat A}
    (hXY : X ⋖ Y) : intervalPoincarePoly A X Y = 1 + Polynomial.X := by
  classical
  have hIcc : Finset.Icc X Y = {X, Y} := by
    ext Z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hXZ, hZY⟩ ↦ hXY.eq_or_eq hXZ hZY, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨le_rfl, hXY.le⟩
    · exact ⟨hXY.le, le_rfl⟩
  have hIco : Finset.Ico X Y = {X} := by
    ext Z
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    refine ⟨fun ⟨hXZ, hZY⟩ ↦ (hXY.eq_or_eq hXZ hZY.le).resolve_right hZY.ne, ?_⟩
    rintro rfl
    exact ⟨le_rfl, hXY.lt⟩
  have hmu : mobius A X Y = -1 := by
    rw [mobius_eq_neg_sum_Ico hXY.lt, hIco, Finset.sum_singleton, mobius_self]
  rw [intervalPoincarePoly_eq_sum_mobius, hIcc, Finset.sum_pair hXY.ne, Nat.sub_self,
    pow_zero, pow_zero, mobius_self, Flat.rank_covBy hXY, Nat.add_sub_cancel_left, pow_one,
    pow_one, hmu]
  simp

/-- The global Poincaré polynomial `P(A, y) = intervalPoincarePoly A ⊥ ⊤` of a central
arrangement `A`. -/
noncomputable def poincarePoly (A : Finset (ℙ K (Dual K V))) : Polynomial ℤ :=
  intervalPoincarePoly A ⊥ ⊤

/-- Definitional formula for `poincarePoly`. -/
theorem poincarePoly_def (A : Finset (ℙ K (Dual K V))) :
    poincarePoly A = intervalPoincarePoly A ⊥ ⊤ := by rfl

/-- Expansion of `poincarePoly A` as a sum over all flats `Z : Flat A`. -/
theorem poincarePoly_eq_sum_mobius (A : Finset (ℙ K (Dual K V))) :
    poincarePoly A =
      ∑ Z : Flat A,
        Polynomial.C ((-1 : ℤ) ^ Z.rank * mobius A ⊥ Z) * Polynomial.X ^ Z.rank := by
  rw [poincarePoly_def, intervalPoincarePoly_eq_sum_mobius]
  have huniv : Finset.Icc (⊥ : Flat A) ⊤ = Finset.univ := by ext Z; simp
  rw [huniv]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [Flat.rank_bot, Nat.sub_zero]

/-- The Poincaré polynomial of the empty central arrangement is `1`. -/
@[simp]
theorem poincarePoly_empty :
    poincarePoly (∅ : Finset (ℙ K (Dual K V))) = 1 := by
  have hbot : (⊥ : Flat (∅ : Finset (ℙ K (Dual K V)))) = ⊤ :=
    Flat.ext (by rw [Flat.subspace_bot, Flat.subspace_top, center_empty])
  rw [poincarePoly_def, ← hbot, intervalPoincarePoly_self]

/-- The Poincaré polynomial of a single-hyperplane arrangement `{H}` is `1 + Polynomial.X`. -/
@[simp]
theorem poincarePoly_singleton (H : ℙ K (Dual K V)) :
    poincarePoly ({H} : Finset (ℙ K (Dual K V))) = 1 + Polynomial.X := by
  have hbot_lt : (⊥ : Flat ({H} : Finset (ℙ K (Dual K V)))) < ⊤ := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hr := congrArg Flat.rank h
    rw [Flat.rank_bot, Flat.rank_top, rank_singleton] at hr
    omega
  have hcov : (⊥ : Flat ({H} : Finset (ℙ K (Dual K V)))) ⋖ ⊤ := by
    refine ⟨hbot_lt, fun Z hbotZ hZtop ↦ ?_⟩
    have h1 := Flat.rank_lt_of_lt hbotZ
    have h2 := Flat.rank_lt_of_lt hZtop
    rw [Flat.rank_bot] at h1
    rw [Flat.rank_top, rank_singleton] at h2
    omega
  exact intervalPoincarePoly_of_covBy hcov

section FiniteSpace

variable [Module.Finite K V]

private lemma flat_rank_add_finrank_subspace (A : Finset (ℙ K (Dual K V))) (Z : Flat A) :
    Z.rank + finrank K Z.subspace = finrank K V := by
  rw [Flat.rank_def]
  exact Submodule.finrank_quotient_add_finrank Z.subspace

/-- Coefficient relation between `poincarePoly A` and `charPolyCentral A` for `k ≤ finrank K V`. -/
theorem coeff_poincarePoly_eq_charPolyCentral (A : Finset (ℙ K (Dual K V))) {k : ℕ}
    (hk : k ≤ finrank K V) :
    (poincarePoly A).coeff k =
      (-1 : ℤ) ^ k * (charPolyCentral A).coeff (finrank K V - k) := by
  rw [poincarePoly_eq_sum_mobius, charPolyCentral_def, ← Polynomial.lcoeff_apply, map_sum,
    ← Polynomial.lcoeff_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  have hdim := flat_rank_add_finrank_subspace A Z
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2
  · rw [h1]
  · omega
  · omega
  · rw [mul_zero]

/-- All coefficients of `poincarePoly A` in degree strictly above `finrank K V` vanish. -/
theorem coeff_poincarePoly_of_gt (A : Finset (ℙ K (Dual K V))) {k : ℕ}
    (hk : finrank K V < k) : (poincarePoly A).coeff k = 0 := by
  rw [poincarePoly_eq_sum_mobius, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun Z _ ↦ ?_
  have hdim := flat_rank_add_finrank_subspace A Z
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Recovering coefficients of `charPolyCentral A` from `poincarePoly A`. -/
theorem coeff_charPolyCentral_eq_poincarePoly (A : Finset (ℙ K (Dual K V))) {k : ℕ}
    (hk : k ≤ finrank K V) :
    (charPolyCentral A).coeff k =
      (-1 : ℤ) ^ (finrank K V - k) * (poincarePoly A).coeff (finrank K V - k) := by
  rw [coeff_poincarePoly_eq_charPolyCentral A (Nat.sub_le (finrank K V) k),
    Nat.sub_sub_self hk, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Evaluation bridge between `charPolyCentral A` and `poincarePoly A` at reciprocal ring
elements `t * u = 1`. -/
theorem charPolyCentral_eval₂_eq_poincarePoly {R : Type*} [CommRing R]
    (A : Finset (ℙ K (Dual K V))) {t u : R} (htu : t * u = 1) :
    (charPolyCentral A).eval₂ (Int.castRingHom R) t =
      t ^ finrank K V * (poincarePoly A).eval₂ (Int.castRingHom R) (-u) := by
  let ev (x : R) : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) x
  have hev : ∀ (p : Polynomial ℤ) (x : R), p.eval₂ (Int.castRingHom R) x = ev x p := fun _ _ ↦ rfl
  rw [charPolyCentral_def, poincarePoly_eq_sum_mobius, hev, hev, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  have hdim := flat_rank_add_finrank_subspace A Z
  simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, Int.coe_castRingHom]
  calc
    (mobius A ⊥ Z : R) * t ^ finrank K Z.subspace
      = (mobius A ⊥ Z : R) * t ^ finrank K Z.subspace * (t * u) ^ Z.rank := by
        rw [htu, one_pow, mul_one]
    _ = t ^ finrank K V *
          (((((-1 : ℤ) ^ Z.rank * mobius A ⊥ Z : ℤ) : R)) * (-u) ^ Z.rank) := by
        have hneg : (-1 : R) ^ Z.rank * (-u) ^ Z.rank = u ^ Z.rank := by
          rw [← mul_pow]; simp
        rw [← hdim, pow_add, mul_pow, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        calc
          (mobius A ⊥ Z : R) * t ^ finrank K Z.subspace * (t ^ Z.rank * u ^ Z.rank)
            = (t ^ Z.rank * t ^ finrank K Z.subspace) *
                ((mobius A ⊥ Z : R) * u ^ Z.rank) := by ring
          _ = t ^ Z.rank * t ^ finrank K Z.subspace *
                ((-1 : R) ^ Z.rank * (mobius A ⊥ Z : R) * (-u) ^ Z.rank) := by
              rw [mul_assoc ((-1 : R) ^ Z.rank) (mobius A ⊥ Z : R),
                mul_comm ((-1 : R) ^ Z.rank) ((mobius A ⊥ Z : R) * (-u) ^ Z.rank),
                mul_assoc (mobius A ⊥ Z : R) ((-u) ^ Z.rank) ((-1 : R) ^ Z.rank),
                mul_comm ((-u) ^ Z.rank) ((-1 : R) ^ Z.rank), hneg]

/-- Evaluation bridge `χ(A, t) = t^{dim V} P(A, -t⁻¹)` over any field `F` for `t ≠ 0`. -/
theorem charPolyCentral_eval₂_eq_poincarePoly_of_ne_zero {F : Type*} [Field F]
    (A : Finset (ℙ K (Dual K V))) {t : F} (ht : t ≠ 0) :
    (charPolyCentral A).eval₂ (Int.castRingHom F) t =
      t ^ finrank K V * (poincarePoly A).eval₂ (Int.castRingHom F) (-t⁻¹) :=
  charPolyCentral_eval₂_eq_poincarePoly A (mul_inv_cancel₀ ht)

end FiniteSpace

end Poincare

/-! ### 3. Coarse flag numerator and rational generating series -/

section CoarseFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma chainIntervalPoincare_of_insert_eq_pair {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] (rk : α → ℕ) {a b : α} (hab : a < b)
    (C : Finset α) (hE_eq : insert a (insert b C) = {a, b}) :
    PosetChain.chainIntervalPoincare rk a b C = PosetChain.intervalRankPoincare rk a b := by
  classical
  let E : Finset α := insert a (insert b C)
  have hE' : E = {a, b} := hE_eq
  have hch : IsChain (· < ·) (E : Set α) := by
    intro x hx y hy hne
    change x ∈ (E : Set α) at hx
    change y ∈ (E : Set α) at hy
    rw [Finset.mem_coe, hE', Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl hab
    · exact Or.inr hab
    · exact absurd rfl hne
  have hE : E ∈ PosetChain.strictChainFinsetsIcc a b := by
    rw [PosetChain.mem_strictChainFinsetsIcc]
    exact ⟨by
        rw [hE']
        exact Finset.insert_subset_iff.mpr ⟨Finset.left_mem_Icc.mpr hab.le,
          Finset.singleton_subset_iff.mpr (Finset.right_mem_Icc.mpr hab.le)⟩,
      hch, by rw [hE']; exact Finset.mem_insert_self _ _,
      by rw [hE']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hc : E.card = 2 := by rw [hE', Finset.card_pair hab.ne]
  have h0_lt : 0 < E.card := by rw [hc]; decide
  have h1_lt : 1 < E.card := by rw [hc]; decide
  have h0 : PosetChain.chainSeq E ⟨0, h0_lt⟩ = a :=
    PosetChain.chainSeq_zero_of_mem_strictChainFinsetsIcc hE h0_lt
  have h1 : PosetChain.chainSeq E ⟨1, h1_lt⟩ = b := by
    have heq : (⟨1, h1_lt⟩ : Fin E.card) =
        ⟨E.card - 1, Nat.sub_lt h0_lt Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    exact PosetChain.chainSeq_last_of_mem_strictChainFinsetsIcc hE h0_lt
  rw [PosetChain.chainIntervalPoincare_def]
  change ∏ i : Fin (E.card - 1), PosetChain.intervalRankPoincare rk
    (PosetChain.chainSeq E ⟨i.1, by omega⟩) (PosetChain.chainSeq E ⟨i.1 + 1, by omega⟩) = _
  rw [Fintype.prod_equiv (finCongr (show E.card - 1 = 1 by rw [hc])) _
      (fun _ ↦ PosetChain.intervalRankPoincare rk a b) (fun i ↦ by
        have hi0 : i.1 = 0 := by omega
        rw [(Fin.ext (by dsimp; omega) : (⟨i.1, by omega⟩ : Fin E.card) = ⟨0, h0_lt⟩),
          (Fin.ext (by dsimp; omega) : (⟨i.1 + 1, by omega⟩ : Fin E.card) = ⟨1, h1_lt⟩),
          h0, h1]),
    Fin.prod_univ_one]

private lemma chainIntervalPoincare_empty' {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] (rk : α → ℕ) {a b : α} (hab : a < b) :
    PosetChain.chainIntervalPoincare rk a b ∅ = PosetChain.intervalRankPoincare rk a b :=
  chainIntervalPoincare_of_insert_eq_pair rk hab ∅ (by simp)

private lemma card_le_rank_of_mem_strictChainsIoc {A : Finset (ℙ K (Dual K V))}
    [DecidableEq (Flat A)] [DecidableLT (Flat A)] {C : Finset (Flat A)}
    (hC : C ∈ PosetChain.strictChainsIoc (⊥ : Flat A) ⊤) : C.card ≤ rank A := by
  rw [PosetChain.mem_strictChainsIoc] at hC
  rcases hC with ⟨hsub, hch⟩
  have hinj : Set.InjOn Flat.rank (C : Set (Flat A)) := fun X hX Y hY hXY ↦ by
    by_contra hne
    rcases hch hX hY hne with hlt | hgt
    · exact (Flat.rank_lt_of_lt hlt).ne hXY
    · exact (Flat.rank_lt_of_lt hgt).ne' hXY
  have himg : C.image Flat.rank ⊆ Finset.Icc 1 (rank A) := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨X, hX, rfl⟩
    have hIoc := Finset.mem_Ioc.mp (hsub hX)
    have hlo : 1 ≤ X.rank := by
      have := Flat.rank_lt_of_lt hIoc.1
      rw [Flat.rank_bot] at this
      omega
    have hhi : X.rank ≤ rank A := by
      have := Flat.rank_mono hIoc.2
      rwa [Flat.rank_top] at this
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  calc
    C.card = (C.image Flat.rank).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (rank A)).card := Finset.card_le_card himg
    _ = rank A := by simp

/-- The coarse flag Poincaré numerator polynomial `Num_{[⊥, ⊤]}(y, t) ∈ ℤ[y][t]` of a central
hyperplane arrangement `A`. -/
noncomputable def coarseFlagNumerator (A : Finset (ℙ K (Dual K V))) :
    Polynomial (Polynomial ℤ) := by
  classical exact PosetChain.posetCoarseFlagNumerator Flat.rank (⊥ : Flat A) ⊤

/-- Characterization of `coarseFlagNumerator A` via `PosetChain.posetCoarseFlagNumerator`. -/
theorem coarseFlagNumerator_eq (A : Finset (ℙ K (Dual K V)))
    [DecidableEq (Flat A)] [DecidableLT (Flat A)] :
    coarseFlagNumerator A = PosetChain.posetCoarseFlagNumerator Flat.rank (⊥ : Flat A) ⊤ :=
  posetCoarseFlagNumerator_congr_dec _ _ _ _ Flat.rank (⊥ : Flat A) ⊤

/-- Explicit flag sum formula for `coarseFlagNumerator A`. -/
theorem coarseFlagNumerator_def (A : Finset (ℙ K (Dual K V)))
    [DecidableEq (Flat A)] [DecidableLT (Flat A)] :
    coarseFlagNumerator A =
      ∑ C ∈ PosetChain.strictChainsIoc (⊥ : Flat A) ⊤,
        Polynomial.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
          Polynomial.X ^ C.card * (1 - Polynomial.X) ^ (rank A - C.card) := by
  rw [coarseFlagNumerator_eq, PosetChain.posetCoarseFlagNumerator_def, Flat.rank_top,
    Flat.rank_bot, Nat.sub_zero]

/-- Evaluating `coarseFlagNumerator A` at `t = 0` recovers `poincarePoly A`. -/
@[simp]
theorem coarseFlagNumerator_eval_zero (A : Finset (ℙ K (Dual K V))) :
    (coarseFlagNumerator A).eval 0 = poincarePoly A := by
  classical
  rw [coarseFlagNumerator_def]
  change (Polynomial.evalRingHom (0 : Polynomial ℤ)) _ = poincarePoly A
  rw [map_sum, Finset.sum_eq_single (∅ : Finset (Flat A))]
  · simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Finset.card_empty, pow_zero, sub_zero, one_pow,
      mul_one]
    by_cases hbot : (⊥ : Flat A) = ⊤
    · rw [poincarePoly_def, ← hbot, intervalPoincarePoly_self,
        PosetChain.chainIntervalPoincare_self]
    · have hlt : (⊥ : Flat A) < ⊤ := lt_of_le_of_ne bot_le hbot
      rw [chainIntervalPoincare_empty' Flat.rank hlt, poincarePoly_def, intervalPoincarePoly_def]
  · intro C _ hCne
    have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hCne)
    simp [Nat.ne_of_gt hpos]
  · intro hnot
    exact absurd (PosetChain.mem_strictChainsIoc.mpr ⟨Finset.empty_subset _, by simp⟩) hnot

/-- The formal power series `1 - X` over `ℤ[y]` is a unit in `(ℤ[y])⟦t⟧`. -/
theorem isUnit_one_sub_X_powerSeries :
    IsUnit (1 - (PowerSeries.X : PowerSeries (Polynomial ℤ))) := by
  let geo : PowerSeries (Polynomial ℤ) := PowerSeries.mk fun _ ↦ 1
  have hmul : (1 - (PowerSeries.X : PowerSeries (Polynomial ℤ))) * geo = 1 := by
    rw [sub_mul, one_mul]
    ext n
    cases n with
    | zero => simp [geo]
    | succ m => simp [geo, PowerSeries.coeff_succ_X_mul]
  exact ⟨⟨1 - PowerSeries.X, geo, hmul, (mul_comm _ _).trans hmul⟩, rfl⟩

/-- Cancellation identity `(1 - X) * Ring.inverse (1 - X) = 1` in `(ℤ[y])⟦t⟧`. -/
theorem ringInverse_one_sub_X_powerSeries :
    (1 - (PowerSeries.X : PowerSeries (Polynomial ℤ))) *
      Ring.inverse (1 - (PowerSeries.X : PowerSeries (Polynomial ℤ))) = 1 :=
  Ring.mul_inverse_cancel _ isUnit_one_sub_X_powerSeries

/-- The coarse flag Poincaré series `CF(A; y, t)` in `(ℤ[y])⟦t⟧`. -/
noncomputable def coarseFlagSeries (A : Finset (ℙ K (Dual K V))) :
    PowerSeries (Polynomial ℤ) := by
  classical
  exact ∑ C ∈ PosetChain.strictChainsIoc (⊥ : Flat A) ⊤,
    PowerSeries.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
      (PowerSeries.X * Ring.inverse (1 - PowerSeries.X)) ^ C.card

/-- Explicit chain sum expansion for `coarseFlagSeries A`. -/
theorem coarseFlagSeries_def (A : Finset (ℙ K (Dual K V)))
    [DecidableEq (Flat A)] [DecidableLT (Flat A)] :
    coarseFlagSeries A =
      ∑ C ∈ PosetChain.strictChainsIoc (⊥ : Flat A) ⊤,
        PowerSeries.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
          (PowerSeries.X * Ring.inverse (1 - PowerSeries.X)) ^ C.card := by
  classical
  dsimp only [coarseFlagSeries]
  rw [strictChainsIoc_congr_dec (Classical.decEq (Flat A)) _ (Classical.decRel _) _]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [chainIntervalPoincare_congr_decEq (Classical.decEq (Flat A)) _]

/-- Rational generating identity `(1 - X) ^ rank A * coarseFlagSeries A = coarseFlagNumerator A`
in `(ℤ[y])⟦t⟧`. -/
theorem one_sub_X_pow_mul_coarseFlagSeries (A : Finset (ℙ K (Dual K V))) :
    (1 - (PowerSeries.X : PowerSeries (Polynomial ℤ))) ^ rank A * coarseFlagSeries A =
      Polynomial.coeToPowerSeries.ringHom (coarseFlagNumerator A) := by
  classical
  rw [coarseFlagSeries_def, coarseFlagNumerator_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hc : C.card ≤ rank A := card_le_rank_of_mem_strictChainsIoc hC
  let u : PowerSeries (Polynomial ℤ) := 1 - PowerSeries.X
  let v : PowerSeries (Polynomial ℤ) := Ring.inverse u
  have huv : u * v = 1 := ringInverse_one_sub_X_powerSeries
  have hsplit : u ^ rank A = u ^ (rank A - C.card) * u ^ C.card := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X]
  change u ^ rank A *
      (PowerSeries.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
        (PowerSeries.X * v) ^ C.card) =
    PowerSeries.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
      PowerSeries.X ^ C.card * u ^ (rank A - C.card)
  rw [hsplit, mul_pow]
  calc
    u ^ (rank A - C.card) * u ^ C.card *
        (PowerSeries.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
          (PowerSeries.X ^ C.card * v ^ C.card))
      = PowerSeries.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
          PowerSeries.X ^ C.card * u ^ (rank A - C.card) * (u * v) ^ C.card := by
          rw [mul_pow]; ring
    _ = PowerSeries.C (PosetChain.chainIntervalPoincare Flat.rank (⊥ : Flat A) ⊤ C) *
          PowerSeries.X ^ C.card * u ^ (rank A - C.card) := by
          rw [huv, one_pow, mul_one]

end CoarseFlag

/-! ### 4. Signed R-labeling expansion and braid arrangement formula -/

section BraidExpansion

/-- Signed $R$-labeling expansion of `coarseFlagNumerator A` for any positive chain-injective
$R$-labeling on `Flat A`. -/
theorem coarseFlagNumerator_eq_sum_maximalChains {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (A : Finset (ℙ K (Dual K V))) [DecidableEq (Flat A)] [DecidableLT (Flat A)]
    {lam : Flat A → Flat A → ℤ} (hlam : PosetChain.IsRLabeling lam)
    (hpos : ∀ ⦃X Y : Flat A⦄, X ⋖ Y → 0 < lam X Y)
    (hinj : PosetChain.IsChainInjective lam (⊥ : Flat A) ⊤) :
    coarseFlagNumerator A =
      ∑ M ∈ PosetChain.maximalChainFinsetsIcc (⊥ : Flat A) ⊤,
        ∑ Y : Finset (Fin ((⊤ : Flat A).rank - (⊥ : Flat A).rank)),
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
            Polynomial.X ^ PosetChain.signedAscentCount Flat.rank lam (⊥ : Flat A) ⊤ M Y := by
  rw [coarseFlagNumerator_eq]
  exact PosetChain.posetCoarseFlagNumerator_eq_sum_maximalChains bot_le (Flat.isRankedBy A)
    hlam hpos hinj

/-- Björner's integer edge labeling transported along `braidFlatOrderIsoFinpartition K ℓ` to
`Flat (braidCentral K ℓ)`. -/
noncomputable def braidFlatLabel (K : Type*) [Field K] (ℓ : ℕ)
    (X Y : Flat (braidCentral K ℓ)) : ℤ :=
  Finpartition.bjornerLabelNat
    (braidFlatOrderIsoFinpartition K ℓ X) (braidFlatOrderIsoFinpartition K ℓ Y)

/-- Definitional formula for `braidFlatLabel`. -/
theorem braidFlatLabel_def (K : Type*) [Field K] (ℓ : ℕ) (X Y : Flat (braidCentral K ℓ)) :
    braidFlatLabel K ℓ X Y =
      Finpartition.bjornerLabelNat
        (braidFlatOrderIsoFinpartition K ℓ X) (braidFlatOrderIsoFinpartition K ℓ Y) := by rfl

/-- On every cover `X ⋖ Y` in `Flat (braidCentral K ℓ)`, `braidFlatLabel K ℓ X Y ≥ 2`. -/
theorem two_le_braidFlatLabel_of_covBy {K : Type*} [Field K] {ℓ : ℕ}
    {X Y : Flat (braidCentral K ℓ)} (hXY : X ⋖ Y) : 2 ≤ braidFlatLabel K ℓ X Y :=
  Finpartition.two_le_bjornerLabelNat_of_covBy
    ((apply_covBy_apply_iff (braidFlatOrderIsoFinpartition K ℓ)).mpr hXY)

/-- On every cover `X ⋖ Y` in `Flat (braidCentral K ℓ)`, `braidFlatLabel K ℓ X Y` is strictly
positive. -/
theorem braidFlatLabel_pos_of_covBy {K : Type*} [Field K] {ℓ : ℕ}
    {X Y : Flat (braidCentral K ℓ)} (hXY : X ⋖ Y) : 0 < braidFlatLabel K ℓ X Y := by
  have := two_le_braidFlatLabel_of_covBy hXY
  omega

private lemma mem_maximalChainFinsetsIcc_of_fin_covBy {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α} {n : ℕ}
    (g : Fin (n + 1) → α) (hg0 : g 0 = a) (hg1 : g ⟨n, Nat.lt_succ_self n⟩ = b)
    (hgcov : ∀ i : Fin n, g i.castSucc ⋖ g i.succ) :
    Finset.univ.image g ∈ PosetChain.maximalChainFinsetsIcc a b := by
  have hgmono : StrictMono g :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hgcov i).lt
  have hstr : Finset.univ.image g ∈ PosetChain.strictChainFinsetsIcc a b := by
    rw [PosetChain.mem_strictChainFinsetsIcc]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_,
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hg0⟩,
      Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, hg1⟩⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨hg0 ▸ hgmono.monotone (Fin.zero_le i),
        hg1 ▸ hgmono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ i.2))⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact Or.inl (hgmono hij)
      · exact absurd rfl hne
      · exact Or.inr (hgmono hij)
  refine PosetChain.mem_maximalChainFinsetsIcc.mpr ⟨hstr, fun w hw hwnot hwch ↦ ?_⟩
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ g i < w
  have hS0 : (0 : Fin (n + 1)) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact lt_of_le_of_ne (hg0 ▸ (Finset.mem_Icc.mp hw).1) fun h ↦
      hwnot (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h⟩)
  let k : Fin (n + 1) := S.max' ⟨0, hS0⟩
  have hgk_lt : g k < w := (Finset.mem_filter.mp (S.max'_mem ⟨0, hS0⟩)).2
  have hk_lt_n : k.1 < n := by
    by_contra hge
    have hk_isLt := k.2
    have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
    rw [hkn, hg1] at hgk_lt
    exact hgk_lt.not_ge (Finset.mem_Icc.mp hw).2
  let k' : Fin n := ⟨k.1, hk_lt_n⟩
  have hk'succ_not : k'.succ ∉ S := fun hm ↦ by
    have hle := S.le_max' k'.succ hm
    change k.1 + 1 ≤ k.1 at hle
    omega
  have hnot_lt : ¬ g k'.succ < w := fun hlt ↦
    hk'succ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hw_ne : w ≠ g k'.succ := fun h ↦
    hwnot (Finset.mem_image.mpr ⟨k'.succ, Finset.mem_univ _, h.symm⟩)
  have hw_lt : w < g k'.succ := by
    rcases hwch (Finset.mem_coe.mpr (Finset.mem_insert_self w _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k'.succ, Finset.mem_univ _, rfl⟩))) hw_ne with h | h
    · exact h
    · exact absurd h hnot_lt
  exact (hgcov k').2 hgk_lt hw_lt

private lemma isMaximalChainIcc_ofFn {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} {n : ℕ} (g : Fin (n + 1) → Finpartition s)
    (hg0 : g 0 = P) (hg1 : g ⟨n, Nat.lt_succ_self n⟩ = Q)
    (hgcov : ∀ i : Fin n, g i.castSucc ⋖ g i.succ) :
    Finpartition.IsMaximalChainIcc P Q (List.ofFn g) := by
  rw [Finpartition.isMaximalChainIcc_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact Nat.zero_lt_succ n),
      List.getElem_ofFn]
    exact congrArg some hg0
  · rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact Nat.lt_succ_self n),
      List.getElem_ofFn]
    exact congrArg some hg1
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact hgcov ⟨i, by omega⟩

private lemma length_chainLabelsNat_ofFn {ℓ : ℕ} {u : Finset (Fin ℓ)} :
    ∀ {n : ℕ} (g : Fin (n + 1) → Finpartition u),
      (Finpartition.chainLabelsNat (List.ofFn g)).length = n
  | 0, _ => by simp
  | m + 1, g => by
    have hof₁ : List.ofFn g = g 0 :: List.ofFn (fun i : Fin (m + 1) ↦ g i.succ) :=
      List.ofFn_succ
    have hof₂ : List.ofFn (fun i : Fin (m + 1) ↦ g i.succ) =
        g 1 :: List.ofFn (fun i : Fin m ↦ g i.succ.succ) := List.ofFn_succ
    rw [hof₁, hof₂, Finpartition.chainLabelsNat_cons_cons, List.length_cons, ← hof₂,
      length_chainLabelsNat_ofFn (fun i ↦ g i.succ)]

private lemma getElem_chainLabelsNat_ofFn {ℓ : ℕ} {u : Finset (Fin ℓ)} {n : ℕ}
    (g : Fin (n + 1) → Finpartition u) (k : Fin n) :
    (Finpartition.chainLabelsNat (List.ofFn g))[k.1]'(by
      rw [length_chainLabelsNat_ofFn]
      exact k.2) = Finpartition.bjornerLabelNat (g k.castSucc) (g k.succ) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    have hof₁ : List.ofFn g = g 0 :: List.ofFn (fun i : Fin (m + 1) ↦ g i.succ) :=
      List.ofFn_succ
    have hof₂ : List.ofFn (fun i : Fin (m + 1) ↦ g i.succ) =
        g 1 :: List.ofFn (fun i : Fin m ↦ g i.succ.succ) := List.ofFn_succ
    have hcl : Finpartition.chainLabelsNat (List.ofFn g) =
        Finpartition.bjornerLabelNat (g 0) (g 1) ::
          Finpartition.chainLabelsNat (List.ofFn fun i : Fin (m + 1) ↦ g i.succ) := by
      rw [hof₁, hof₂, Finpartition.chainLabelsNat_cons_cons, ← hof₂]
    induction k using Fin.cases with
    | zero =>
      simp only [hcl, Fin.val_zero, List.getElem_cons_zero]
      rfl
    | succ j =>
      simp only [hcl, Fin.val_succ, List.getElem_cons_succ]
      exact ih (fun i ↦ g i.succ) j

private lemma rank_sub_eq_parts_sub {K : Type*} [Field K] {ℓ : ℕ}
    {A B : Flat (braidCentral K ℓ)} (hAB : A ≤ B) :
    B.rank - A.rank =
      #(braidFlatOrderIsoFinpartition K ℓ A).parts -
        #(braidFlatOrderIsoFinpartition K ℓ B).parts := by
  have hA := rank_braidFlat_add_card_parts A
  have hB := rank_braidFlat_add_card_parts B
  have hr := Flat.rank_mono hAB
  omega

/-- Transported Björner's labeling `braidFlatLabel K ℓ` is an $R$-labeling on
`Flat (braidCentral K ℓ)`. -/
theorem braidFlatLabel_isRLabeling (K : Type*) [Field K] (ℓ : ℕ) :
    PosetChain.IsRLabeling (braidFlatLabel K ℓ) := by
  classical
  rw [PosetChain.isRLabeling_iff]
  intro A B hAB
  let e := braidFlatOrderIsoFinpartition K ℓ
  set n := #(e A).parts - #(e B).parts
  obtain ⟨f, ⟨hf0, hf1, hfcov, hfmono⟩, hfuniq⟩ :=
    Finpartition.existsUnique_rising_finChain_Icc_nat (e.map_rel_iff.mpr hAB)
  let g : Fin (n + 1) → Flat (braidCentral K ℓ) := fun i ↦ e.symm (f i)
  have hg0 : g 0 = A := by simp [g, hf0]
  have hg1 : g ⟨n, Nat.lt_succ_self n⟩ = B := by simpa [g] using congrArg e.symm hf1
  have hgcov : ∀ i : Fin n, g i.castSucc ⋖ g i.succ := fun i ↦
    (apply_covBy_apply_iff e.symm).mpr (hfcov i)
  have hgmono : StrictMono g := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hgcov i).lt
  let C : Finset (Flat (braidCentral K ℓ)) := Finset.univ.image g
  have hCm : C ∈ PosetChain.maximalChainFinsetsIcc A B :=
    mem_maximalChainFinsetsIcc_of_fin_covBy g hg0 hg1 hgcov
  obtain ⟨hcardC, hseqC⟩ := PosetChain.chainSeq_eq_of_strictMono hgmono (C := C) fun x ↦ by
    simp [C]
  have hCinc : PosetChain.IsWeaklyIncreasingChain (braidFlatLabel K ℓ) C := by
    have hchC : IsChain (· < ·) (C : Set (Flat (braidCentral K ℓ))) :=
      (PosetChain.mem_strictChainFinsetsIcc.mp
        (PosetChain.mem_maximalChainFinsetsIcc.mp hCm).1).2.1
    rw [PosetChain.isWeaklyIncreasingChain_iff_chainSeq hchC]
    intro i hi
    rw [hseqC ⟨i, by omega⟩, hseqC ⟨i + 1, by omega⟩, hseqC ⟨i + 2, hi⟩]
    change braidFlatLabel K ℓ (g ⟨i, by omega⟩) (g ⟨i + 1, by omega⟩) ≤
      braidFlatLabel K ℓ (g ⟨i + 1, by omega⟩) (g ⟨i + 2, by omega⟩)
    simp only [braidFlatLabel_def, g]
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    have hi_le : (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, by omega⟩ := Fin.le_def.mpr (Nat.le_succ i)
    exact hfmono hi_le
  refine ⟨C, ⟨hCm, hCinc⟩, fun C' ⟨hC'm, hC'inc⟩ ↦ ?_⟩
  have hcardC' : C'.card = n + 1 := by
    rw [PosetChain.card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc
      (Flat.isRankedBy (braidCentral K ℓ)) hC'm, rank_sub_eq_parts_sub hAB]
  let g' : Fin (n + 1) → Finpartition (Finset.univ : Finset (Fin ℓ)) :=
    fun i ↦ e (PosetChain.chainSeq C' ⟨i.1, by omega⟩)
  have hg'0 : g' 0 = e A := by
    have hstr' := (PosetChain.mem_maximalChainFinsetsIcc.mp hC'm).1
    simp only [g', Fin.val_zero]
    rw [PosetChain.chainSeq_zero_of_mem_strictChainFinsetsIcc hstr' (by omega)]
  have hg'1 : g' ⟨n, Nat.lt_succ_self n⟩ = e B := by
    have hstr' := (PosetChain.mem_maximalChainFinsetsIcc.mp hC'm).1
    have hlast := PosetChain.chainSeq_last_of_mem_strictChainFinsetsIcc hstr' (by omega)
    have heq : (⟨n, by omega⟩ : Fin C'.card) = ⟨C'.card - 1, Nat.sub_lt (by omega)
        Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    simp only [g']
    rw [heq, hlast]
  have hg'cov : ∀ i : Fin n, g' i.castSucc ⋖ g' i.succ := fun i ↦
    (apply_covBy_apply_iff e).mpr
      (PosetChain.chainSeq_covBy_succ_of_mem_maximalChainFinsetsIcc hC'm i.1 (by omega))
  have hg'mono : Monotone
      (fun i : Fin n ↦ Finpartition.bjornerLabelNat (g' i.castSucc) (g' i.succ)) := by
    have hrk := Flat.isRankedBy (braidCentral K ℓ)
    have hmon := (PosetChain.isWeaklyIncreasingChain_iff_monotone_chainEdgeLabels hrk hC'm).mp
      hC'inc
    intro i j hij
    have hr : B.rank - A.rank = n := rank_sub_eq_parts_sub hAB
    have hij' : (⟨i.1, by omega⟩ : Fin (B.rank - A.rank)) ≤ ⟨j.1, by omega⟩ :=
      Fin.le_def.mpr hij
    have hstep := hmon hij'
    rw [PosetChain.chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk _ hC'm,
      PosetChain.chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk _ hC'm] at hstep
    exact hstep
  have hgf : g' = f := hfuniq g' ⟨hg'0, hg'1, hg'cov, hg'mono⟩
  have hchC' : IsChain (· < ·) (C' : Set (Flat (braidCentral K ℓ))) :=
    (PosetChain.mem_strictChainFinsetsIcc.mp
      (PosetChain.mem_maximalChainFinsetsIcc.mp hC'm).1).2.1
  ext x
  rw [← PosetChain.image_chainSeq_univ hchC', Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hxi := congrArg (fun fn ↦ e.symm (fn ⟨i.1, by omega⟩)) hgf
    simpa [g, g'] using hxi.symm
  · rintro ⟨i, _, rfl⟩
    refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hxi := congrArg (fun fn ↦ e.symm (fn i)) hgf
    simpa [g, g'] using hxi

/-- Transported Björner's labeling `braidFlatLabel K ℓ` is chain-injective on `[⊥, ⊤]`. -/
theorem braidFlatLabel_isChainInjective (K : Type*) [Field K] (ℓ : ℕ) :
    PosetChain.IsChainInjective (braidFlatLabel K ℓ) (⊥ : Flat (braidCentral K ℓ)) ⊤ := by
  classical
  have hrk := Flat.isRankedBy (braidCentral K ℓ)
  rw [PosetChain.isChainInjective_iff_injective_chainEdgeLabels hrk]
  intro M hM i j heq
  let e := braidFlatOrderIsoFinpartition K ℓ
  let r := (⊤ : Flat (braidCentral K ℓ)).rank - (⊥ : Flat (braidCentral K ℓ)).rank
  have hcardM : M.card = r + 1 :=
    PosetChain.card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hM
  let g : Fin (r + 1) → Finpartition (Finset.univ : Finset (Fin ℓ)) :=
    fun k ↦ e (PosetChain.chainSeq M ⟨k.1, by omega⟩)
  have hg0 : g 0 = ⊥ := by
    have hstr := (PosetChain.mem_maximalChainFinsetsIcc.mp hM).1
    simp only [g, Fin.val_zero]
    rw [PosetChain.chainSeq_zero_of_mem_strictChainFinsetsIcc hstr (by omega), OrderIso.map_bot]
  have hg1 : g ⟨r, Nat.lt_succ_self r⟩ = ⊤ := by
    have hstr := (PosetChain.mem_maximalChainFinsetsIcc.mp hM).1
    have hlast := PosetChain.chainSeq_last_of_mem_strictChainFinsetsIcc hstr (by omega)
    have hidx : (⟨r, by omega⟩ : Fin M.card) =
        ⟨M.card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    simp only [g]
    rw [hidx, hlast, OrderIso.map_top]
  have hgcov : ∀ k : Fin r, g k.castSucc ⋖ g k.succ := fun k ↦
    (apply_covBy_apply_iff e).mpr
      (PosetChain.chainSeq_covBy_succ_of_mem_maximalChainFinsetsIcc hM k.1 (by omega))
  have hc : Finpartition.IsMaximalChainIcc ⊥ ⊤ (List.ofFn g) :=
    isMaximalChainIcc_ofFn g hg0 hg1 hgcov
  have hnodup := Finpartition.chainLabelsNat_nodup_of_isMaximalChainIcc hc
  have hlbl :
      ∀ k : Fin ((⊤ : Flat (braidCentral K ℓ)).rank - (⊥ : Flat (braidCentral K ℓ)).rank),
        PosetChain.chainEdgeLabels Flat.rank (braidFlatLabel K ℓ) ⊥ ⊤ M k =
          Finpartition.bjornerLabelNat
            (g (⟨k.1, k.2⟩ : Fin r).castSucc) (g (⟨k.1, k.2⟩ : Fin r).succ) :=
    fun k ↦ by
      rw [PosetChain.chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk _ hM k]
      rfl
  rw [hlbl i, hlbl j, ← getElem_chainLabelsNat_ofFn g ⟨i.1, i.2⟩,
    ← getElem_chainLabelsNat_ofFn g ⟨j.1, j.2⟩] at heq
  exact Fin.ext (hnodup.getElem_inj_iff.mp heq)

/-- The rank of the central braid arrangement `braidCentral K ℓ` equals `ℓ - 1`. -/
theorem rank_braidCentral_eq (K : Type*) [Field K] (ℓ : ℕ) :
    rank (braidCentral K ℓ) = ℓ - 1 := by
  have hr := rank_braidFlat_add_card_parts (⊤ : Flat (braidCentral K ℓ))
  rw [Flat.rank_top, OrderIso.map_top] at hr
  cases ℓ with
  | zero => omega
  | succ m =>
    have hne : (Finset.univ : Finset (Fin (m + 1))) ≠ ∅ :=
      Finset.Nonempty.ne_empty ⟨0, Finset.mem_univ _⟩
    rw [Finpartition.parts_top hne, Finset.card_singleton] at hr
    omega

/-- Rank difference between `⊤` and `⊥` in `Flat (braidCentral K (n + 1))` equals `n`. -/
theorem rank_top_sub_bot_braidCentral (K : Type*) [Field K] (n : ℕ) :
    (⊤ : Flat (braidCentral K (n + 1))).rank - (⊥ : Flat (braidCentral K (n + 1))).rank = n := by
  rw [Flat.rank_top, Flat.rank_bot, rank_braidCentral_eq, Nat.add_sub_cancel, Nat.sub_zero]

/-- Coarse flag numerator expansion for the central braid arrangement `braidCentral K (n + 1)` over
any field `K`. -/
theorem coarseFlagNumerator_braidCentral (K : Type*) [Field K] (n : ℕ)
    [DecidableEq (Flat (braidCentral K (n + 1)))]
    [DecidableLT (Flat (braidCentral K (n + 1)))] :
    coarseFlagNumerator (braidCentral K (n + 1)) =
      ∑ M ∈ PosetChain.maximalChainFinsetsIcc (⊥ : Flat (braidCentral K (n + 1))) ⊤,
        ∑ Y : Finset (Fin ((⊤ : Flat (braidCentral K (n + 1))).rank -
            (⊥ : Flat (braidCentral K (n + 1))).rank)),
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
            Polynomial.X ^ PosetChain.signedAscentCount Flat.rank (braidFlatLabel K (n + 1))
              (⊥ : Flat (braidCentral K (n + 1))) ⊤ M Y :=
  coarseFlagNumerator_eq_sum_maximalChains (braidCentral K (n + 1))
    (braidFlatLabel_isRLabeling K (n + 1))
    (fun _ _ h ↦ braidFlatLabel_pos_of_covBy h)
    (braidFlatLabel_isChainInjective K (n + 1))

/-- Reindexed coarse flag numerator expansion for `braidCentral K (n + 1)` summed over
`Y : Finset (Fin n)`. -/
theorem coarseFlagNumerator_braidCentral_fin (K : Type*) [Field K] (n : ℕ)
    [DecidableEq (Flat (braidCentral K (n + 1)))]
    [DecidableLT (Flat (braidCentral K (n + 1)))] :
    coarseFlagNumerator (braidCentral K (n + 1)) =
      ∑ M ∈ PosetChain.maximalChainFinsetsIcc (⊥ : Flat (braidCentral K (n + 1))) ⊤,
        ∑ Y : Finset (Fin n),
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
            Polynomial.X ^ PosetChain.signedAscentCount Flat.rank (braidFlatLabel K (n + 1))
              (⊥ : Flat (braidCentral K (n + 1))) ⊤ M
              (Equiv.finsetCongr (finCongr (rank_top_sub_bot_braidCentral K n).symm) Y) := by
  rw [coarseFlagNumerator_braidCentral]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  symm
  refine Fintype.sum_equiv (Equiv.finsetCongr (finCongr (rank_top_sub_bot_braidCentral K n).symm))
    _ _ fun Y ↦ ?_
  simp [Equiv.finsetCongr_apply]

end BraidExpansion

/-! ### 5. Concrete witnesses -/

section Witnesses

/-- On the empty arrangement, `coarseFlagNumerator ∅ = 1`. -/
@[simp]
theorem coarseFlagNumerator_empty {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    coarseFlagNumerator (∅ : Finset (ℙ K (Dual K V))) = 1 := by
  classical
  have hbot : (⊥ : Flat (∅ : Finset (ℙ K (Dual K V)))) = ⊤ :=
    Flat.ext (by rw [Flat.subspace_bot, Flat.subspace_top, center_empty])
  rw [coarseFlagNumerator_def, ← hbot, PosetChain.strictChainsIoc_self, Finset.sum_singleton,
    PosetChain.chainIntervalPoincare_self, rank_empty]
  simp

/-- On a singleton arrangement `{H}`, `coarseFlagNumerator {H} = C (1 + X)`. -/
@[simp]
theorem coarseFlagNumerator_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H : ℙ K (Dual K V)) :
    coarseFlagNumerator ({H} : Finset (ℙ K (Dual K V))) = Polynomial.C (1 + Polynomial.X) := by
  classical
  have hlt : (⊥ : Flat ({H} : Finset (ℙ K (Dual K V)))) < ⊤ := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hr := congrArg Flat.rank h
    rw [Flat.rank_bot, Flat.rank_top, rank_singleton] at hr
    omega
  have hcov : (⊥ : Flat ({H} : Finset (ℙ K (Dual K V)))) ⋖ ⊤ := by
    refine ⟨hlt, fun Z hbotZ hZtop ↦ ?_⟩
    have h1 := Flat.rank_lt_of_lt hbotZ
    have h2 := Flat.rank_lt_of_lt hZtop
    rw [Flat.rank_bot] at h1
    rw [Flat.rank_top, rank_singleton] at h2
    omega
  have hchains : PosetChain.strictChainsIoc (⊥ : Flat ({H} : Finset (ℙ K (Dual K V)))) ⊤ =
      {∅, {⊤}} := by
    ext C
    simp only [PosetChain.mem_strictChainsIoc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _⟩
      have hCsub : C ⊆ {⊤} := fun Z hZ ↦ by
        obtain ⟨hbotZ, hZtop⟩ := Finset.mem_Ioc.mp (hsub hZ)
        rw [Finset.mem_singleton]
        exact (hcov.eq_or_eq hbotZ.le hZtop).resolve_left hbotZ.ne'
      exact Finset.subset_singleton_iff.mp hCsub
    · rintro (rfl | rfl)
      · exact ⟨Finset.empty_subset _, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩), by simp⟩
  have hc1 : PosetChain.chainIntervalPoincare Flat.rank
      (⊥ : Flat ({H} : Finset (ℙ K (Dual K V)))) ⊤ {⊤} = 1 + Polynomial.X := by
    rw [chainIntervalPoincare_of_insert_eq_pair Flat.rank hlt {⊤} (by ext Z; simp),
      ← intervalPoincarePoly_def, ← poincarePoly_def, poincarePoly_singleton]
  have hc0 : PosetChain.chainIntervalPoincare Flat.rank
      (⊥ : Flat ({H} : Finset (ℙ K (Dual K V)))) ⊤ ∅ = 1 + Polynomial.X := by
    rw [chainIntervalPoincare_empty' Flat.rank hlt, ← intervalPoincarePoly_def,
      ← poincarePoly_def, poincarePoly_singleton]
  have hne : (∅ : Finset (Flat ({H} : Finset (ℙ K (Dual K V))))) ≠ {⊤} := by simp
  rw [coarseFlagNumerator_def, hchains, Finset.sum_pair hne, rank_singleton, hc0, hc1]
  simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one, pow_one,
    Finset.card_singleton, Nat.sub_self]
  ring

/-- The Poincaré polynomial of the central braid arrangement `braidCentral K 3` over any field
`K` is `1 + 3 * X + 2 * X ^ 2`. -/
theorem poincarePoly_braidCentral_three (K : Type*) [Field K] :
    poincarePoly (braidCentral K 3) = 1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  have hp : Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) =
      (2 : Polynomial ℤ) * Polynomial.X - 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by ring
  ext n
  by_cases hn : n ≤ 3
  · have hcf := coeff_poincarePoly_eq_charPolyCentral (braidCentral K 3)
      (by simpa [Module.finrank_fin_fun] using hn)
    rw [Module.finrank_fin_fun, charPolyCentral_braidCentral_three, hp] at hcf
    rw [hcf]
    rcases n with _ | _ | _ | _ | k
    · norm_num [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · norm_num [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · norm_num [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · norm_num [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · omega
  · have hgt : finrank K (Fin 3 → K) < n := by
      rw [Module.finrank_fin_fun]
      omega
    rw [coeff_poincarePoly_of_gt (braidCentral K 3) hgt]
    rcases n with _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma fin3_mem_part_pairPartition {a b x y : Fin 3} :
    y ∈ (Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) a b
      (Finset.subset_univ _)).part x ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hxa : x = a
  · subst hxa
    rw [Finpartition.part_pairPartition, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · by_cases hxb : x = b
    · subst hxb
      rw [Finpartition.part_eq_of_mem _ (Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)),
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rw [Finpartition.part_eq_of_mem _ (Finpartition.mem_parts_pairPartition.mpr
          (Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxa, hxb]⟩, rfl⟩))
        (Finset.mem_singleton_self x), Finset.mem_singleton]
      tauto

private lemma fin3_partition_ext {P Q : Finpartition (Finset.univ : Finset (Fin 3))}
    (h01 : (1 : Fin 3) ∈ P.part 0 ↔ (1 : Fin 3) ∈ Q.part 0)
    (h02 : (2 : Fin 3) ∈ P.part 0 ↔ (2 : Fin 3) ∈ Q.part 0)
    (h12 : (2 : Fin 3) ∈ P.part 1 ↔ (2 : Fin 3) ∈ Q.part 1) : P = Q := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  have h10 := Finpartition.mem_part_comm.trans (h01.trans Finpartition.mem_part_comm)
  have h20 := Finpartition.mem_part_comm.trans (h02.trans Finpartition.mem_part_comm)
  have h21 := Finpartition.mem_part_comm.trans (h12.trans Finpartition.mem_part_comm)
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  all_goals
    obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
    all_goals simp only [P.mem_part (Finset.mem_univ _), Q.mem_part (Finset.mem_univ _),
      h01, h02, h12, h10, h20, h21]

private lemma fin3_partition_cases (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    P = ⊥ ∨
      P = Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 1 (Finset.subset_univ _) ∨
      P = Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 2 (Finset.subset_univ _) ∨
      P = Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 1 2 (Finset.subset_univ _) ∨
      P = ⊤ := by
  have htr (x y z : Fin 3) (hxy : x ∈ P.part y) (hyz : y ∈ P.part z) : x ∈ P.part z :=
    P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ z)) hyz ▸ hxy
  by_cases h01 : (1 : Fin 3) ∈ P.part 0 <;> by_cases h02 : (2 : Fin 3) ∈ P.part 0 <;>
    by_cases h12 : (2 : Fin 3) ∈ P.part 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (fin3_partition_ext
      (by simp [Finpartition.part_top, h01]) (by simp [Finpartition.part_top, h02])
      (by simp [Finpartition.part_top, h12])))))
  · exact absurd (htr 2 0 1 h02 (Finpartition.mem_part_comm.mp h01)) h12
  · exact absurd (htr 2 1 0 h12 h01) h02
  · exact Or.inr (Or.inl (fin3_partition_ext (by simp [h01]) (by simp [h02])
      (by simp [fin3_mem_part_pairPartition, h12])))
  · exact absurd (htr 1 2 0 (Finpartition.mem_part_comm.mp h12) h02) h01
  · exact Or.inr (Or.inr (Or.inl (fin3_partition_ext (by simp [h01]) (by simp [h02])
      (by simp [fin3_mem_part_pairPartition, h12]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (fin3_partition_ext
      (by simp [fin3_mem_part_pairPartition, h01])
      (by simp [fin3_mem_part_pairPartition, h02]) (by simp [h12])))))
  · exact Or.inl (fin3_partition_ext (by simp [Finpartition.part_bot, h01])
      (by simp [Finpartition.part_bot, h02]) (by simp [Finpartition.part_bot, h12]))

private lemma fin3_cov_and_labels {a b c : Fin 3} (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) :
    let P := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) a b (Finset.subset_univ _)
    (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) ⋖ P ∧
      P ⋖ (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) ∧
      Finpartition.bjornerLabelNat ⊥ P = (b.1 : ℤ) + 1 ∧
      Finpartition.bjornerLabelNat P ⊤ = ((max a c).1 : ℤ) + 1 := by
  intro P
  have hba : ({a} : Finset (Fin 3)) ∈
      (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hbb : ({b} : Finset (Fin 3)) ∈
      (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨b, Finset.mem_univ b, rfl⟩
  have hne1 : ({a} : Finset (Fin 3)) ≠ {b} := fun h ↦ hab.ne (Finset.singleton_injective h)
  have hm0 : (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).mergeParts hba hbb = P := by
    refine Finpartition.ext (Finset.ext fun B ↦ ?_)
    rw [Finpartition.parts_mergeParts, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase,
      Finpartition.mem_bot_iff, Finpartition.mem_parts_pairPartition]
    constructor
    · rintro (rfl | ⟨hBb, hBa, x, -, rfl⟩)
      · exact Or.inl (by ext y; simp)
      · refine Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hBa (by subst h; rfl), fun h ↦ hBb (by subst h; rfl)⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl (by ext y; simp)
      · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hx
        refine Or.inr ⟨fun h ↦ hx.2 ?_, fun h ↦ hx.1 ?_, x, Finset.mem_univ _, rfl⟩ <;>
          [have := congrArg (b ∈ ·) h; have := congrArg (a ∈ ·) h] <;> simp_all
  have hPab : ({a, b} : Finset (Fin 3)) ∈ P.parts :=
    Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl)
  have hPc : ({c} : Finset (Fin 3)) ∈ P.parts :=
    Finpartition.mem_parts_pairPartition.mpr (Or.inr ⟨c, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, by simp [hac.symm, hbc.symm]⟩, rfl⟩)
  have hne2 : ({a, b} : Finset (Fin 3)) ≠ {c} := fun h ↦ by
    have : c ∈ ({a, b} : Finset (Fin 3)) := h ▸ Finset.mem_singleton_self c
    simp [hac.symm, hbc.symm] at this
  have hmtop : P.mergeParts hPab hPc = ⊤ := by
    apply Finpartition.eq_top_of_mem_parts
    rw [Finpartition.parts_mergeParts]
    convert Finset.mem_insert_self _ _
    ext x
    have hx : x = a ∨ x = b ∨ x = c :=
      (by decide : ∀ x a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c)
        x a b c hab.ne hac hbc
    rcases hx with rfl | rfl | rfl <;> simp
  have hcov1 : (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) ⋖ P := by
    rw [← hm0]
    refine ⟨(⊥ : Finpartition (Finset.univ : Finset (Fin 3))).lt_mergeParts hba hbb hne1,
      fun R h1 h2 ↦ ?_⟩
    have hc1 := Finpartition.card_parts_lt_of_lt h1
    have hc2 := Finpartition.card_parts_lt_of_lt h2
    have hc3 := (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).card_parts_mergeParts_add_one
      hba hbb hne1
    omega
  have hcov2 : P ⋖ (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) := by
    rw [← hmtop]
    refine ⟨P.lt_mergeParts hPab hPc hne2, fun R h1 h2 ↦ ?_⟩
    have hc1 := Finpartition.card_parts_lt_of_lt h1
    have hc2 := Finpartition.card_parts_lt_of_lt h2
    have hc3 := P.card_parts_mergeParts_add_one hPab hPc hne2
    omega
  have hlab1 : Finpartition.bjornerLabelNat ⊥ P = (b.1 : ℤ) + 1 := by
    rw [← hm0, Finpartition.bjornerLabelNat_mergeParts _ hba hbb hne1]
    simp [Finpartition.blockMin_def, max_eq_right hab.le]
  have hlab2 : Finpartition.bjornerLabelNat P ⊤ = ((max a c).1 : ℤ) + 1 := by
    rw [← hmtop, Finpartition.bjornerLabelNat_mergeParts _ hPab hPc hne2]
    have hmab : P.blockMin ⟨{a, b}, hPab⟩ = a := by
      refine le_antisymm (Finpartition.blockMin_le _ _ (Finset.mem_insert_self _ _)) ?_
      have hmem := Finpartition.blockMin_mem P ⟨{a, b}, hPab⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h]
      · rw [Finset.mem_singleton.mp h]; exact hab.le
    have hmc : P.blockMin ⟨{c}, hPc⟩ = c := by simp [Finpartition.blockMin_def]
    rw [hmab, hmc]
  exact ⟨hcov1, hcov2, hlab1, hlab2⟩

private lemma fin2_eval_chain {α : Type*} [PartialOrder α] {rk : α → ℕ} {lam : α → α → ℤ}
    {bot top : α} {M : Finset α} (hn : rk top - rk bot = 2) (v0 v1 : ℤ)
    (h0 : PosetChain.chainEdgeLabels rk lam bot top M ⟨0, by omega⟩ = v0)
    (h1 : PosetChain.chainEdgeLabels rk lam bot top M ⟨1, by omega⟩ = v1) :
    ∑ Y : Finset (Fin (rk top - rk bot)),
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
          Polynomial.X ^ PosetChain.signedAscentCount rk lam bot top M Y =
      (1 : Polynomial (Polynomial ℤ)) *
          Polynomial.X ^ (if -v0 < -v1 then 1 else 0) +
        Polynomial.C Polynomial.X * Polynomial.X ^ (if v0 < -v1 then 1 else 0) +
        Polynomial.C Polynomial.X * Polynomial.X ^ (if -v0 < v1 then 1 else 0) +
        Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ (if v0 < v1 then 1 else 0) := by
  classical
  have hcnt (Y : Finset (Fin (rk top - rk bot))) :
      PosetChain.signedAscentCount rk lam bot top M Y =
        if (if ⟨0, by omega⟩ ∈ Y then v0 else -v0) <
            (if ⟨1, by omega⟩ ∈ Y then v1 else -v1) then 1 else 0 := by
    rw [PosetChain.signedAscentCount_def, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fintype.sum_equiv (finCongr hn) _
        (fun i : Fin 2 ↦ if i = 0 then if (if ⟨0, by omega⟩ ∈ Y then v0 else -v0) <
          (if ⟨1, by omega⟩ ∈ Y then v1 else -v1) then 1 else 0 else 0)
        fun ⟨k, _⟩ ↦ by
          rcases k with _ | _ | _ <;> simp [PosetChain.signedEdgeVal_apply, h0, h1, hn]]
    simp
  simp_rw [hcnt]
  rw [Fintype.sum_equiv (Equiv.finsetCongr (finCongr hn)) _ (fun Y : Finset (Fin 2) ↦
      Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
        Polynomial.X ^ (if (if (0 : Fin 2) ∈ Y then v0 else -v0) <
          (if (1 : Fin 2) ∈ Y then v1 else -v1) then 1 else 0))
      (fun _ ↦ by simp [Equiv.finsetCongr_apply, Fin.cast]),
    show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp
  ring

private lemma chainEdgeLabels_three_eq {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {rk : α → ℕ} (hrk : PosetChain.IsRankedBy α rk)
    (lam : α → α → ℤ) {bot top : α} {M : Finset α}
    (hM : M ∈ PosetChain.maximalChainFinsetsIcc bot top) (_hc : rk top - rk bot = 2)
    (a b c : α) (hab : a < b) (hbc : b < c) (hM_eq : M = {a, b, c})
    (v0 v1 : ℤ) (hv0 : lam a b = v0) (hv1 : lam b c = v1) (i : Fin (rk top - rk bot)) :
    PosetChain.chainEdgeLabels rk lam bot top M i = if i.1 = 0 then v0 else v1 := by
  let f : Fin 3 → α := ![a, b, c]
  have hf : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> assumption
  have himg : ∀ x, x ∈ M ↔ ∃ k : Fin 3, f k = x := fun x ↦ by
    rw [hM_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [f]
  obtain ⟨_, hseq⟩ := PosetChain.chainSeq_eq_of_strictMono hf himg
  rw [PosetChain.chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk lam hM i, hseq, hseq]
  rcases i with ⟨_ | _ | _, hi⟩
  · simpa [f] using hv0
  · simpa [f] using hv1
  · omega

/-- Over any field `K`, the coarse flag numerator of `braidCentral K 3` equals
`C (1 + 3 * X + 2 * X ^ 2) + C (2 + 3 * X + X ^ 2) * X`. -/
theorem coarseFlagNumerator_braidCentral_three (K : Type*) [Field K] :
    coarseFlagNumerator (braidCentral K 3) =
      Polynomial.C (1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2) +
        Polynomial.C (2 + 3 * Polynomial.X + Polynomial.X ^ 2) * Polynomial.X := by
  classical
  let e := braidFlatOrderIsoFinpartition K 3
  let P₀₁ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 1 (Finset.subset_univ _)
  let P₀₂ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 2 (Finset.subset_univ _)
  let P₁₂ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 1 2 (Finset.subset_univ _)
  let A₁ : Flat (braidCentral K 3) := e.symm P₀₁
  let A₂ : Flat (braidCentral K 3) := e.symm P₀₂
  let A₃ : Flat (braidCentral K 3) := e.symm P₁₂
  obtain ⟨hc01_1, hc01_2, hl01_1, hl01_2⟩ :=
    fin3_cov_and_labels (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  obtain ⟨hc02_1, hc02_2, hl02_1, hl02_2⟩ :=
    fin3_cov_and_labels (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)
  obtain ⟨hc12_1, hc12_2, hl12_1, hl12_2⟩ :=
    fin3_cov_and_labels (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)
  have hcov_flat : ∀ P : Finpartition (Finset.univ : Finset (Fin 3)),
      ⊥ ⋖ P → P ⋖ ⊤ →
      ({⊥, e.symm P, ⊤} : Finset (Flat (braidCentral K 3))) ∈
        PosetChain.maximalChainFinsetsIcc (⊥ : Flat (braidCentral K 3)) ⊤ := by
    intro P h1 h2
    let g : Fin 3 → Flat (braidCentral K 3) := ![⊥, e.symm P, ⊤]
    have hgcov : ∀ i : Fin 2, g i.castSucc ⋖ g i.succ := fun i ↦ by
      fin_cases i
      · change ⊥ ⋖ e.symm P
        rw [← OrderIso.map_bot e.symm]
        exact (apply_covBy_apply_iff e.symm).mpr h1
      · change e.symm P ⋖ ⊤
        rw [← OrderIso.map_top e.symm]
        exact (apply_covBy_apply_iff e.symm).mpr h2
    have hm := mem_maximalChainFinsetsIcc_of_fin_covBy g rfl rfl hgcov
    have himg : Finset.univ.image g = ({⊥, e.symm P, ⊤} : Finset (Flat (braidCentral K 3))) := by
      ext X
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [g]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rwa [himg] at hm
  have hM₁ : ({⊥, A₁, ⊤} : Finset (Flat (braidCentral K 3))) ∈
      PosetChain.maximalChainFinsetsIcc ⊥ ⊤ := hcov_flat P₀₁ hc01_1 hc01_2
  have hM₂ : ({⊥, A₂, ⊤} : Finset (Flat (braidCentral K 3))) ∈
      PosetChain.maximalChainFinsetsIcc ⊥ ⊤ := hcov_flat P₀₂ hc02_1 hc02_2
  have hM₃ : ({⊥, A₃, ⊤} : Finset (Flat (braidCentral K 3))) ∈
      PosetChain.maximalChainFinsetsIcc ⊥ ⊤ := hcov_flat P₁₂ hc12_1 hc12_2
  have hP12 : P₀₁ ≠ P₀₂ := fun h ↦ by
    have := congrArg (fun P ↦ (1 : Fin 3) ∈ P.part 0) h
    simp [P₀₁, P₀₂] at this
  have hP13 : P₀₁ ≠ P₁₂ := fun h ↦ by
    have := congrArg (fun P ↦ (1 : Fin 3) ∈ P.part 0) h
    simp [P₀₁, P₁₂, fin3_mem_part_pairPartition] at this
  have hP23 : P₀₂ ≠ P₁₂ := fun h ↦ by
    have := congrArg (fun P ↦ (2 : Fin 3) ∈ P.part 0) h
    simp [P₀₂, P₁₂, fin3_mem_part_pairPartition] at this
  have hA_ne : ∀ P Q : Finpartition (Finset.univ : Finset (Fin 3)),
      ⊥ ⋖ P → P ⋖ ⊤ → P ≠ Q →
      ({⊥, e.symm P, ⊤} : Finset (Flat (braidCentral K 3))) ≠ {⊥, e.symm Q, ⊤} := by
    intro P Q hP1 hP2 hPQ heq
    have hin : e.symm P ∈ ({⊥, e.symm Q, ⊤} : Finset (Flat (braidCentral K 3))) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    rcases hin with hbot | hQ | htop
    · rw [← OrderIso.map_bot e.symm] at hbot
      exact hP1.ne' (e.symm.injective hbot)
    · exact hPQ (e.symm.injective hQ)
    · rw [← OrderIso.map_top e.symm] at htop
      exact hP2.ne (e.symm.injective htop)
  have hM12 : ({⊥, A₁, ⊤} : Finset (Flat (braidCentral K 3))) ≠ {⊥, A₂, ⊤} :=
    hA_ne P₀₁ P₀₂ hc01_1 hc01_2 hP12
  have hM13 : ({⊥, A₁, ⊤} : Finset (Flat (braidCentral K 3))) ≠ {⊥, A₃, ⊤} :=
    hA_ne P₀₁ P₁₂ hc01_1 hc01_2 hP13
  have hM23 : ({⊥, A₂, ⊤} : Finset (Flat (braidCentral K 3))) ≠ {⊥, A₃, ⊤} :=
    hA_ne P₀₂ P₁₂ hc02_1 hc02_2 hP23
  have hchains : PosetChain.maximalChainFinsetsIcc (⊥ : Flat (braidCentral K 3)) ⊤ =
      {{⊥, A₁, ⊤}, {⊥, A₂, ⊤}, {⊥, A₃, ⊤}} := by
    ext M
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hM
      have hrk := Flat.isRankedBy (braidCentral K 3)
      have hcard : M.card = 3 := by
        rw [PosetChain.card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hM,
          rank_top_sub_bot_braidCentral K 2]
      have hstr := (PosetChain.mem_maximalChainFinsetsIcc.mp hM).1
      obtain ⟨_, hch, _, _⟩ := PosetChain.mem_strictChainFinsetsIcc.mp hstr
      let X : Flat (braidCentral K 3) := PosetChain.chainSeq M ⟨1, by omega⟩
      have h0X : (⊥ : Flat (braidCentral K 3)) < X := by
        have h0 := PosetChain.chainSeq_zero_of_mem_strictChainFinsetsIcc hstr (by omega)
        rw [← h0]
        exact PosetChain.chainSeq_strictMono hch (Fin.lt_def.mpr (by decide : 0 < 1))
      have hXtop : X < (⊤ : Flat (braidCentral K 3)) := by
        have hlast := PosetChain.chainSeq_last_of_mem_strictChainFinsetsIcc hstr (by omega)
        have h2 : (⟨2, by omega⟩ : Fin M.card) =
            ⟨M.card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        rw [← hlast, ← h2]
        exact PosetChain.chainSeq_strictMono hch (Fin.lt_def.mpr (by decide : 1 < 2))
      have heX_bot : e X ≠ ⊥ := fun h ↦
        h0X.ne' (by rw [← e.symm_apply_apply X, h, OrderIso.map_bot])
      have heX_top : e X ≠ ⊤ := fun h ↦
        hXtop.ne (by rw [← e.symm_apply_apply X, h, OrderIso.map_top])
      have hX_cases : X = A₁ ∨ X = A₂ ∨ X = A₃ := by
        rcases fin3_partition_cases (e X) with h | h | h | h | h
        · exact absurd h heX_bot
        · exact Or.inl (by rw [← e.symm_apply_apply X, h])
        · exact Or.inr (Or.inl (by rw [← e.symm_apply_apply X, h]))
        · exact Or.inr (Or.inr (by rw [← e.symm_apply_apply X, h]))
        · exact absurd h heX_top
      have hM_eq : M = {⊥, X, ⊤} := by
        ext Z
        rw [← PosetChain.image_chainSeq_univ hch]
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, hi⟩, rfl⟩
          rcases i with _ | _ | _ | k
          · left
            exact PosetChain.chainSeq_zero_of_mem_strictChainFinsetsIcc hstr (by omega)
          · right; left; rfl
          · right; right
            have h2 : (⟨2, hi⟩ : Fin M.card) =
                ⟨M.card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
            rw [h2]
            exact PosetChain.chainSeq_last_of_mem_strictChainFinsetsIcc hstr (by omega)
          · omega
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨0, by omega⟩,
              PosetChain.chainSeq_zero_of_mem_strictChainFinsetsIcc hstr (by omega)⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
          · refine ⟨⟨2, by omega⟩, ?_⟩
            have h2 : (⟨2, by omega⟩ : Fin M.card) =
                ⟨M.card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
            rw [h2]
            exact PosetChain.chainSeq_last_of_mem_strictChainFinsetsIcc hstr (by omega)
      rcases hX_cases with hX | hX | hX
      · exact Or.inl (by rw [hM_eq, hX])
      · exact Or.inr (Or.inl (by rw [hM_eq, hX]))
      · exact Or.inr (Or.inr (by rw [hM_eq, hX]))
    · rintro (rfl | rfl | rfl)
      · exact hM₁
      · exact hM₂
      · exact hM₃
  have hsum_P : ∀ (P : Finpartition (Finset.univ : Finset (Fin 3)))
      (h1 : ⊥ ⋖ P) (h2 : P ⋖ ⊤) (v0 v1 : ℤ),
      Finpartition.bjornerLabelNat ⊥ P = v0 →
      Finpartition.bjornerLabelNat P ⊤ = v1 →
      (∑ Y : Finset (Fin ((⊤ : Flat (braidCentral K 3)).rank -
          (⊥ : Flat (braidCentral K 3)).rank)),
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
          Polynomial.X ^ PosetChain.signedAscentCount Flat.rank (braidFlatLabel K 3)
            (⊥ : Flat (braidCentral K 3)) ⊤ {⊥, e.symm P, ⊤} Y) =
      (1 : Polynomial (Polynomial ℤ)) * Polynomial.X ^ (if -v0 < -v1 then 1 else 0) +
        Polynomial.C Polynomial.X * Polynomial.X ^ (if v0 < -v1 then 1 else 0) +
        Polynomial.C Polynomial.X * Polynomial.X ^ (if -v0 < v1 then 1 else 0) +
        Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ (if v0 < v1 then 1 else 0) := by
    intro P h1 h2 v0 v1 hv0 hv1
    have hlt1 : (⊥ : Flat (braidCentral K 3)) < e.symm P := by
      rw [← OrderIso.map_bot e.symm]
      exact e.symm.strictMono h1.lt
    have hlt2 : e.symm P < (⊤ : Flat (braidCentral K 3)) := by
      rw [← OrderIso.map_top e.symm]
      exact e.symm.strictMono h2.lt
    have hl0 : braidFlatLabel K 3 ⊥ (e.symm P) = v0 := by
      rw [braidFlatLabel_def,
        show (braidFlatOrderIsoFinpartition K 3) ⊥ = ⊥ from OrderIso.map_bot e,
        show (braidFlatOrderIsoFinpartition K 3) (e.symm P) = P from e.apply_symm_apply P, hv0]
    have hl1 : braidFlatLabel K 3 (e.symm P) ⊤ = v1 := by
      rw [braidFlatLabel_def,
        show (braidFlatOrderIsoFinpartition K 3) (e.symm P) = P from e.apply_symm_apply P,
        show (braidFlatOrderIsoFinpartition K 3) ⊤ = ⊤ from OrderIso.map_top e, hv1]
    have hM := hcov_flat P h1 h2
    have hr := rank_top_sub_bot_braidCentral K 2
    have hch := chainEdgeLabels_three_eq (Flat.isRankedBy (braidCentral K 3))
      (braidFlatLabel K 3) hM hr ⊥ (e.symm P) ⊤ hlt1 hlt2 rfl v0 v1 hl0 hl1
    exact fin2_eval_chain hr v0 v1 (by simpa using hch ⟨0, by omega⟩)
      (by simpa using hch ⟨1, by omega⟩)
  have hs1 := hsum_P P₀₁ hc01_1 hc01_2 2 3 (by simpa using hl01_1) (by simpa using hl01_2)
  have hs2 := hsum_P P₀₂ hc02_1 hc02_2 3 2 (by simpa using hl02_1) (by simpa using hl02_2)
  have hs3 := hsum_P P₁₂ hc12_1 hc12_2 3 2 (by simpa using hl12_1) (by simpa using hl12_2)
  rw [coarseFlagNumerator_braidCentral K 2, hchains,
    Finset.sum_insert (by simp [hM12, hM13]),
    Finset.sum_insert (by simp [hM23]), Finset.sum_singleton]
  simp only [Nat.reduceAdd]
  change (∑ Y : Finset (Fin ((⊤ : Flat (braidCentral K 3)).rank -
      (⊥ : Flat (braidCentral K 3)).rank)),
    Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
      Polynomial.X ^ PosetChain.signedAscentCount Flat.rank (braidFlatLabel K 3)
        (⊥ : Flat (braidCentral K 3)) ⊤ {⊥, e.symm P₀₁, ⊤} Y) +
    ((∑ Y : Finset (Fin ((⊤ : Flat (braidCentral K 3)).rank -
        (⊥ : Flat (braidCentral K 3)).rank)),
      Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
        Polynomial.X ^ PosetChain.signedAscentCount Flat.rank (braidFlatLabel K 3)
          (⊥ : Flat (braidCentral K 3)) ⊤ {⊥, e.symm P₀₂, ⊤} Y) +
    (∑ Y : Finset (Fin ((⊤ : Flat (braidCentral K 3)).rank -
        (⊥ : Flat (braidCentral K 3)).rank)),
      Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ Y.card) *
        Polynomial.X ^ PosetChain.signedAscentCount Flat.rank (braidFlatLabel K 3)
          (⊥ : Flat (braidCentral K 3)) ⊤ {⊥, e.symm P₁₂, ⊤} Y)) = _
  rw [hs1, hs2, hs3]
  simp only [show ¬ (-2 : ℤ) < -3 by decide, show ¬ (2 : ℤ) < -3 by decide,
    show (-2 : ℤ) < 3 by decide, show (2 : ℤ) < 3 by decide,
    show (-3 : ℤ) < -2 by decide, show ¬ (3 : ℤ) < -2 by decide,
    show (-3 : ℤ) < 2 by decide, show ¬ (3 : ℤ) < 2 by decide,
    ite_true, ite_false, pow_zero, pow_one, mul_one, map_add, map_mul, map_ofNat, map_pow,
    map_one]
  ring

end Witnesses

end HyperplaneArrangement
