/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Polynomial.SeparableDegree
public import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldDeriv
import Mathlib.Data.Int.Interval

/-!
# Function-Field Pair `S`-Unit Finiteness and General Domain Reduction

Building on `FunctionFieldDeriv.lean`, this module establishes finiteness of pair `S`-unit
equations on finite separable function fields `L / F(X)` (`finite_pair_sunit_of_L`) and deduces
pair unit divisor finiteness for arbitrary finitely generated integral domains containing a
transcendental element (`finite_pair_sub_one_dvd_of_transcendental`).
-/

public section
noncomputable section

open Polynomial RatFunc IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Polynomial RatFunc

namespace FunctionField

section PairSUnitL

variable {F L : Type*} [Field F] [IsAlgClosed F] [Field L] [Algebra F L] [Algebra F[X] L]
  [Algebra F⟮X⟯ L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L]

/-- Height bound for nonconstant pair `S`-units `t` when `u = X^{q^e}`. -/
private lemma ffHeight_le_of_pair_sunit {S : Finset (HeightOneSpectrum (ringOfIntegers F L))}
    {q : ℕ} [hExp : ExpChar F q] (e : ℕ) (C : ℕ)
    (hMS : ∀ (S' : Finset (HeightOneSpectrum (ringOfIntegers F L))) (z : L),
      ffDeriv (F := F) (L := L) z ≠ 0 →
      IsSUnit (F := F) S' z → IsSUnit (F := F) S' (1 - z) →
      ffHeight (F := F) z ≤ S'.card + (infPlaces (F := F) (L := L)).card + C)
    (hX_S : IsSUnit (F := F) S (algebraMap F⟮X⟯ L RatFunc.X))
    {t : L} (ht_nc : t ∉ Set.range (algebraMap F L))
    (ht : IsSUnit (F := F) S t) (h1t : IsSUnit (F := F) S (1 - t))
    (h1tu : IsSUnit (F := F) S (1 - t * (algebraMap F⟮X⟯ L RatFunc.X) ^ (q ^ e))) :
    ffHeight (F := F) t ≤
      q ^ e * (S.card + (infPlaces (F := F) (L := L)).card + C +
        ffHeight (F := F) (algebraMap F⟮X⟯ L RatFunc.X)) := by
  set B : ℕ := S.card + (infPlaces (F := F) (L := L)).card + C
  cases hExp with
  | zero =>
    have hDt : ffDeriv (F := F) (L := L) t ≠ 0 := by
      intro h0
      exact ht_nc ((ffDeriv_eq_zero_iff_charZero).mp h0)
    have hb := hMS S t hDt ht h1t
    simp only [one_pow, one_mul]
    omega
  | prime hp =>
    have _ : Fact q.Prime := ⟨hp⟩
    have _ : CharP L q := charP_of_injective_algebraMap (algebraMap F L).injective q
    have _ : ExpChar L q := ExpChar.prime hp
    -- Extract maximal m and y with t = y ^ (q ^ m) and ffDeriv y ≠ 0
    have hex : ∃ (m : ℕ) (y : L), t = y ^ (q ^ m) ∧ ffDeriv (F := F) (L := L) y ≠ 0 := by
      have hind : ∀ n : ℕ, ∀ x : L, ffHeight (F := F) x ≤ n →
          x ∉ Set.range (algebraMap F L) →
          ∃ (m : ℕ) (y : L), x = y ^ (q ^ m) ∧ ffDeriv (F := F) (L := L) y ≠ 0 := by
        intro n
        induction n with
        | zero =>
          intro x hx hnc
          exact absurd ((ffHeight_eq_zero_iff).mp (Nat.eq_zero_of_le_zero hx)) hnc
        | succ n ih =>
          intro x hx hnc
          by_cases hDx : ffDeriv (F := F) (L := L) x = 0
          · obtain ⟨y, rfl⟩ := (ffDeriv_eq_zero_iff_charP q).mp hDx
            have hy_nc : y ∉ Set.range (algebraMap F L) := by
              rintro ⟨c, rfl⟩
              exact hnc ⟨c ^ q, map_pow _ _ _⟩
            have hy_pos : 0 < ffHeight (F := F) y :=
              Nat.pos_of_ne_zero fun h0 => hy_nc ((ffHeight_eq_zero_iff).mp h0)
            have hq_ge : 2 ≤ q := hp.two_le
            have hy_le : ffHeight (F := F) y ≤ n := by
              rw [ffHeight_pow] at hx
              nlinarith
            obtain ⟨m, z, rfl, hDz⟩ := ih y hy_le hy_nc
            exact ⟨m + 1, z, by dsimp only; rw [← pow_mul, pow_succ], hDz⟩
          · exact ⟨0, x, by simp, hDx⟩
      exact hind (ffHeight (F := F) t) t le_rfl ht_nc
    obtain ⟨m, y, rfl, hDy⟩ := hex
    have hy_S : IsSUnit (F := F) S y := isSUnit_of_pow (pow_ne_zero m hp.ne_zero) ht
    have h1y_S : IsSUnit (F := F) S (1 - y) := by
      have hpow : (1 - y) ^ (q ^ m) = 1 - y ^ (q ^ m) := by
        rw [sub_pow_char_pow, one_pow]
      exact isSUnit_of_pow (pow_ne_zero m hp.ne_zero) (hpow ▸ h1t)
    by_cases hme : m ≤ e
    · have hb : ffHeight (F := F) y ≤ B := hMS S y hDy hy_S h1y_S
      rw [ffHeight_pow]
      have hpow_le : q ^ m ≤ q ^ e := Nat.pow_le_pow_right hp.pos hme
      calc q ^ m * ffHeight (F := F) y
          ≤ q ^ e * B := Nat.mul_le_mul hpow_le hb
        _ ≤ q ^ e * (B + ffHeight (F := F) (algebraMap F⟮X⟯ L RatFunc.X)) :=
            Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · have hlt : e < m := not_le.mp hme
      set k : ℕ := m - e
      have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
      have hke : k + e = m := Nat.sub_add_cancel hlt.le
      set X_L : L := algebraMap F⟮X⟯ L RatFunc.X
      set w : L := y ^ (q ^ k) * X_L
      have hw_pow : w ^ (q ^ e) = y ^ (q ^ m) * X_L ^ (q ^ e) := by
        simp only [w, mul_pow, ← pow_mul, ← pow_add, hke]
      have hw_S : IsSUnit (F := F) S w := by
        have hXpow : IsSUnit (F := F) S (X_L ^ (q ^ e)) := by
          have : ∀ r : ℕ, IsSUnit (F := F) S (X_L ^ r) := fun r => by
            induction r with
            | zero => simp
            | succ r ih => rw [pow_succ]; exact isSUnit_mul ih hX_S
          exact this (q ^ e)
        exact isSUnit_of_pow (pow_ne_zero e hp.ne_zero) (hw_pow ▸ isSUnit_mul ht hXpow)
      have h1w_S : IsSUnit (F := F) S (1 - w) := by
        have hpow : (1 - w) ^ (q ^ e) = 1 - y ^ (q ^ m) * X_L ^ (q ^ e) := by
          rw [sub_pow_char_pow, one_pow, hw_pow]
        exact isSUnit_of_pow (pow_ne_zero e hp.ne_zero) (hpow ▸ h1tu)
      have hDw : ffDeriv (F := F) (L := L) w ≠ 0 := by
        have hDy_pow : ffDeriv (F := F) (L := L) (y ^ (q ^ k)) = 0 := by
          have h1 : y ^ (q ^ k) = (y ^ (q ^ (k - 1))) ^ q := by
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_pos]
          rw [h1]
          exact (ffDeriv_eq_zero_iff_charP q).mpr ⟨_, rfl⟩
        have hcalc : ffDeriv (F := F) (L := L) w = y ^ (q ^ k) := by
          change ffDeriv (F := F) (L := L) (y ^ (q ^ k) * X_L) = _
          rw [Derivation.leibniz, hDy_pow, ffDeriv_X, smul_eq_mul, smul_eq_mul, mul_one,
            mul_zero, add_zero]
        rw [hcalc]
        exact pow_ne_zero _ hy_S.1
      have hbw : ffHeight (F := F) w ≤ B := hMS S w hDw hw_S h1w_S
      have ht_eq : y ^ (q ^ m) = (w * X_L⁻¹) ^ (q ^ e) := by
        simp only [w, mul_assoc, mul_inv_cancel₀ hX_S.1, mul_one, ← pow_mul, ← pow_add, hke]
      rw [ht_eq, ffHeight_pow]
      have hmul := ffHeight_mul_le (F := F) w X_L⁻¹
      rw [ffHeight_inv] at hmul
      exact Nat.mul_le_mul_left _ (le_trans hmul (Nat.add_le_add_right hbw _))

private lemma exists_pos_of_sum_pos {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hs : (0 : ℤ) < ∑ i ∈ s, f i) : ∃ i ∈ s, (0 : ℤ) < f i := by
  by_contra h
  exact not_le_of_gt hs (Finset.sum_nonpos fun i hi => not_lt.mp fun hp => h ⟨i, hi, hp⟩)

/-- **Pair `S`-unit finiteness on a finite separable function field `L / F(X)`** with `F`
algebraically closed and `u = X^{q^e}`. -/
theorem finite_pair_sunit_of_L (S : Finset (HeightOneSpectrum (ringOfIntegers F L)))
    {q : ℕ} [ExpChar F q] (e : ℕ)
    (hX_S : IsSUnit (F := F) S (algebraMap F⟮X⟯ L RatFunc.X)) :
    {t : L | IsSUnit (F := F) S t ∧ IsSUnit (F := F) S (1 - t) ∧
      IsSUnit (F := F) S (1 - t * (algebraMap F⟮X⟯ L RatFunc.X) ^ (q ^ e))}.Finite := by
  classical
  set X_L : L := algebraMap F⟮X⟯ L RatFunc.X
  set u : L := X_L ^ (q ^ e)
  set Sol : Set L := {t : L | IsSUnit (F := F) S t ∧ IsSUnit (F := F) S (1 - t) ∧
      IsSUnit (F := F) S (1 - t * u)}
  have hsplit : Sol ⊆ (Sol ∩ Set.range (algebraMap F L)) ∪ (Sol \ Set.range (algebraMap F L)) :=
    fun t ht => by
      by_cases h : t ∈ Set.range (algebraMap F L)
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, h⟩
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsplit
  · -- Constant solutions: each distinct c ∈ Fˣ gives a distinct zero of 1 - c * u in S ⊕ infPlaces
    have hX_nc : X_L ∉ Set.range (algebraMap F L) := by
      rintro ⟨c, hc⟩
      have h0 := congrArg (ffDeriv (F := F) (L := L)) hc
      rw [ffDeriv_algebraMap_F, ffDeriv_X] at h0
      exact zero_ne_one h0
    have hX_ht : 0 < ffHeight (F := F) X_L :=
      Nat.pos_of_ne_zero fun h0 => hX_nc ((ffHeight_eq_zero_iff).mp h0)
    have hu_ht : 0 < ffHeight (F := F) u := by
      rw [show u = X_L ^ (q ^ e) from rfl, ffHeight_pow]
      exact Nat.mul_pos (expChar_pow_pos F q e) hX_ht
    let Place := {v : HeightOneSpectrum (ringOfIntegers F L) // v ∈ S} ⊕
      {w : HeightOneSpectrum (ringOfIntegers F (InvField F L)) //
        w ∈ infPlaces (F := F) (L := L)}
    have hzero : ∀ t ∈ Sol ∩ Set.range (algebraMap F L),
        ∃ p : Place, match p with
          | Sum.inl v => 0 < ordFin (F := F) v.1 (1 - t * u)
          | Sum.inr w => 0 < ordInf (F := F) (L := L) w.1 (1 - t * u) := by
      rintro t ⟨⟨htS, _, h1tu⟩, ⟨c, rfl⟩⟩
      have hc0 : c ≠ 0 := fun h0 => htS.1 (by rw [h0, map_zero])
      have hht_pos : 0 < ffHeight (F := F) (1 - algebraMap F L c * u) := by
        rw [ffHeight_one_sub]
        have hce : ffHeight (F := F) (algebraMap F L c * u) = ffHeight (F := F) u := by
          apply le_antisymm
          · have := ffHeight_mul_le (F := F) (algebraMap F L c) u
            rw [ffHeight_algebraMap, zero_add] at this; exact this
          · have h1 : u = algebraMap F L c⁻¹ * (algebraMap F L c * u) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
            conv_lhs => rw [h1]
            have := ffHeight_mul_le (F := F) (algebraMap F L c⁻¹) (algebraMap F L c * u)
            rw [ffHeight_algebraMap, zero_add] at this; exact this
        rw [hce]; exact hu_ht
      have hsum_pos : (0 : ℤ) <
          (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
            max (0 : ℤ) (ordFin (F := F) v (1 - algebraMap F L c * u))) +
          ∑ w ∈ infPlaces (F := F) (L := L),
            max (0 : ℤ) (ordInf (F := F) (L := L) w (1 - algebraMap F L c * u)) := by
        rw [← ffHeight_eq_sum_pos]; exact_mod_cast hht_pos
      have hfin_eq : (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
            max (0 : ℤ) (ordFin (F := F) v (1 - algebraMap F L c * u))) =
          ∑ v ∈ S, max (0 : ℤ) (ordFin (F := F) v (1 - algebraMap F L c * u)) :=
        finsum_eq_sum_of_support_subset _ fun v hv => by
          by_contra hvS
          exact hv (by simp [h1tu.2 v hvS])
      rw [hfin_eq] at hsum_pos
      by_cases h1 : (0 : ℤ) < ∑ v ∈ S, max (0 : ℤ) (ordFin (F := F) v (1 - algebraMap F L c * u))
      · obtain ⟨v, hvS, hvpos⟩ := exists_pos_of_sum_pos S _ h1
        exact ⟨Sum.inl ⟨v, hvS⟩, by dsimp only; omega⟩
      · have h2 : (0 : ℤ) < ∑ w ∈ infPlaces (F := F) (L := L),
            max (0 : ℤ) (ordInf (F := F) (L := L) w (1 - algebraMap F L c * u)) := by omega
        obtain ⟨w, hw, hwpos⟩ := exists_pos_of_sum_pos _ _ h2
        exact ⟨Sum.inr ⟨w, hw⟩, by dsimp only; omega⟩
    let pick : ↥(Sol ∩ Set.range (algebraMap F L)) → Place := fun x => (hzero x.1 x.2).choose
    have hpick_inj : Function.Injective pick := by
      intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
      apply Subtype.ext
      by_contra hne
      obtain ⟨c₁, rfl⟩ := ht₁.2
      obtain ⟨c₂, rfl⟩ := ht₂.2
      have hcne : c₂ - c₁ ≠ 0 :=
        sub_ne_zero.mpr fun h => hne (congrArg (algebraMap F L) h.symm)
      have hc10 : c₁ ≠ 0 := fun h => ht₁.1.1.1 (by rw [h, map_zero])
      have hu0 : u ≠ 0 := pow_ne_zero _ hX_S.1
      have hdiff : (1 - algebraMap F L c₁ * u) + -(1 - algebraMap F L c₂ * u) =
          algebraMap F L (c₂ - c₁) * u := by rw [map_sub]; ring
      have hp1 : match pick ⟨algebraMap F L c₁, ht₁⟩ with
          | Sum.inl v => 0 < ordFin (F := F) v.1 (1 - algebraMap F L c₁ * u)
          | Sum.inr w => 0 < ordInf (F := F) (L := L) w.1 (1 - algebraMap F L c₁ * u) :=
        (hzero _ ht₁).choose_spec
      have hp2 : match pick ⟨algebraMap F L c₂, ht₂⟩ with
          | Sum.inl v => 0 < ordFin (F := F) v.1 (1 - algebraMap F L c₂ * u)
          | Sum.inr w => 0 < ordInf (F := F) (L := L) w.1 (1 - algebraMap F L c₂ * u) :=
        (hzero _ ht₂).choose_spec
      rw [← heq] at hp2
      have hdiff_ne : (1 - algebraMap F L c₁ * u) + -(1 - algebraMap F L c₂ * u) ≠ 0 := by
        rw [hdiff]
        exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hcne) hu0
      cases hpk : pick ⟨algebraMap F L c₁, ht₁⟩ with
      | inl v =>
        rw [hpk] at hp1 hp2
        have hmin := ordFin_add_ge_min v.1 ht₁.1.2.2.1 (neg_ne_zero.mpr ht₂.1.2.2.1) hdiff_ne
        rw [ordFin_neg, hdiff, ordFin_mul v.1
          ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hcne) hu0,
          ordFin_algebraMap_F, zero_add] at hmin
        have hu_pos : 0 < ordFin (F := F) v.1 u := by omega
        have hlt : ordFin (F := F) v.1 (1 : L) <
            ordFin (F := F) v.1 (-(algebraMap F L c₁ * u)) := by
          rw [ordFin_one, ordFin_neg, ordFin_mul v.1
            ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hc10) hu0,
            ordFin_algebraMap_F, zero_add]
          exact hu_pos
        have h0 := ordFin_add_eq_left_of_lt v.1 one_ne_zero
          (neg_ne_zero.mpr (mul_ne_zero
            ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hc10) hu0)) hlt
        rw [← sub_eq_add_neg, ordFin_one] at h0
        omega
      | inr w =>
        rw [hpk] at hp1 hp2
        have hmin := ordInf_add_ge_min w.1 ht₁.1.2.2.1 (neg_ne_zero.mpr ht₂.1.2.2.1) hdiff_ne
        rw [ordInf_neg, hdiff, ordInf_mul w.1
          ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hcne) hu0,
          ordInf_algebraMap_F, zero_add] at hmin
        have hu_pos : 0 < ordInf (F := F) (L := L) w.1 u := by omega
        have hlt : ordInf (F := F) (L := L) w.1 (1 : L) <
            ordInf (F := F) (L := L) w.1 (-(algebraMap F L c₁ * u)) := by
          rw [ordInf_one, ordInf_neg, ordInf_mul w.1
            ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hc10) hu0,
            ordInf_algebraMap_F, zero_add]
          exact hu_pos
        have h0 := ordInf_add_eq_left_of_lt w.1 one_ne_zero
          (neg_ne_zero.mpr (mul_ne_zero
            ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hc10) hu0)) hlt
        rw [← sub_eq_add_neg, ordInf_one] at h0
        omega
    have _ : Finite ↥(Sol ∩ Set.range (algebraMap F L)) := Finite.of_injective pick hpick_inj
    exact Set.toFinite _
  · -- Nonconstant solutions: bounded height → finitely many divisor pairs (div t, div (1 - t))
    obtain ⟨C, hMS⟩ := exists_mason_stothers_bound (F := F) (L := L)
    set H : ℕ := q ^ e * (S.card + (infPlaces (F := F) (L := L)).card + C + ffHeight (F := F) X_L)
    have hbd : ∀ t ∈ Sol \ Set.range (algebraMap F L), ffHeight (F := F) t ≤ H :=
      fun t ⟨⟨ht, h1t, h1tu⟩, hnc⟩ => ffHeight_le_of_pair_sunit e C hMS hX_S hnc ht h1t h1tu
    have hord_bd : ∀ f : L, ffHeight (F := F) f ≤ H →
        (∀ v : HeightOneSpectrum (ringOfIntegers F L), -(H : ℤ) ≤ ordFin (F := F) v f ∧
          ordFin (F := F) v f ≤ (H : ℤ)) ∧
        (∀ w ∈ infPlaces (F := F) (L := L), -(H : ℤ) ≤ ordInf (F := F) (L := L) w f ∧
          ordInf (F := F) (L := L) w f ≤ (H : ℤ)) := by
      intro f hfH
      have hcoe := ffHeight_coe (F := F) f
      have hpos := ffHeight_eq_sum_pos (F := F) f
      have hH : (ffHeight (F := F) f : ℤ) ≤ (H : ℤ) := Nat.cast_le.mpr hfH
      constructor
      · intro v
        have hneg_le : max (0 : ℤ) (-ordFin (F := F) v f) ≤
            ∑ᶠ x : HeightOneSpectrum (ringOfIntegers F L), max (0 : ℤ) (-ordFin (F := F) x f) := by
          have hsupp := finite_support_ordFin (F := F) f
          set s := insert v hsupp.toFinset
          rw [finsum_eq_sum_of_support_subset _ (s := s) fun x hx =>
            Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr fun h0 => hx (by simp [h0]))]
          exact Finset.single_le_sum (s := s)
            (f := fun x => max (0 : ℤ) (-ordFin (F := F) x f))
            (fun _ _ => le_max_left _ _) (Finset.mem_insert_self v _)
        have hpos_le : max (0 : ℤ) (ordFin (F := F) v f) ≤
            ∑ᶠ x : HeightOneSpectrum (ringOfIntegers F L), max (0 : ℤ) (ordFin (F := F) x f) := by
          have hsupp := finite_support_ordFin (F := F) f
          set s := insert v hsupp.toFinset
          rw [finsum_eq_sum_of_support_subset _ (s := s) fun x hx =>
            Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr fun h0 => hx (by simp [h0]))]
          exact Finset.single_le_sum (s := s)
            (f := fun x => max (0 : ℤ) (ordFin (F := F) x f))
            (fun _ _ => le_max_left _ _) (Finset.mem_insert_self v _)
        have hinf1 : 0 ≤ ∑ w ∈ infPlaces (F := F) (L := L),
            max (0 : ℤ) (-ordInf (F := F) (L := L) w f) :=
          Finset.sum_nonneg fun _ _ => le_max_left _ _
        have hinf2 : 0 ≤ ∑ w ∈ infPlaces (F := F) (L := L),
            max (0 : ℤ) (ordInf (F := F) (L := L) w f) :=
          Finset.sum_nonneg fun _ _ => le_max_left _ _
        omega
      · intro w hw
        have hneg_le := Finset.single_le_sum
          (f := fun x => max (0 : ℤ) (-ordInf (F := F) (L := L) x f))
          (fun _ _ => le_max_left _ _) hw
        have hpos_le := Finset.single_le_sum
          (f := fun x => max (0 : ℤ) (ordInf (F := F) (L := L) x f))
          (fun _ _ => le_max_left _ _) hw
        have hfin1 : 0 ≤ ∑ᶠ x : HeightOneSpectrum (ringOfIntegers F L),
            max (0 : ℤ) (-ordFin (F := F) x f) := finsum_nonneg fun _ => le_max_left _ _
        have hfin2 : 0 ≤ ∑ᶠ x : HeightOneSpectrum (ringOfIntegers F L),
            max (0 : ℤ) (ordFin (F := F) x f) := finsum_nonneg fun _ => le_max_left _ _
        omega
    let Place := {v : HeightOneSpectrum (ringOfIntegers F L) // v ∈ S} ⊕
      {w : HeightOneSpectrum (ringOfIntegers F (InvField F L)) //
        w ∈ infPlaces (F := F) (L := L)}
    let Box := Set.Icc (-(H : ℤ)) (H : ℤ)
    let divPair : ↥(Sol \ Set.range (algebraMap F L)) → Place → Box × Box := fun ⟨t, ht⟩ p =>
      have h1 : ffHeight (F := F) t ≤ H := hbd t ht
      have h2 : ffHeight (F := F) (1 - t) ≤ H := by rw [ffHeight_one_sub]; exact h1
      match p with
      | Sum.inl v =>
        (⟨ordFin (F := F) v.1 t, (hord_bd t h1).1 v.1⟩,
         ⟨ordFin (F := F) v.1 (1 - t), (hord_bd (1 - t) h2).1 v.1⟩)
      | Sum.inr w =>
        (⟨ordInf (F := F) (L := L) w.1 t, (hord_bd t h1).2 w.1 w.2⟩,
         ⟨ordInf (F := F) (L := L) w.1 (1 - t), (hord_bd (1 - t) h2).2 w.1 w.2⟩)
    have hdiv_inj : Function.Injective divPair := by
      intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
      apply Subtype.ext
      have hrat_const : ∀ f g : L, IsSUnit (F := F) S f → IsSUnit (F := F) S g →
          (∀ v ∈ S, ordFin (F := F) v f = ordFin (F := F) v g) →
          (∀ w ∈ infPlaces (F := F) (L := L),
            ordInf (F := F) (L := L) w f = ordInf (F := F) (L := L) w g) →
          ∃ c : F, g = algebraMap F L c * f := by
        intro f g hf hg hv hw
        have hfin : ∀ v : HeightOneSpectrum (ringOfIntegers F L),
            0 ≤ ordFin (F := F) v (g / f) := by
          intro v
          rw [ordFin_div v hg.1 hf.1]
          by_cases hvS : v ∈ S
          · rw [hv v hvS, sub_self]
          · rw [hf.2 v hvS, hg.2 v hvS, sub_self]
        have hinf : ∀ w ∈ infPlaces (F := F) (L := L),
            0 ≤ ordInf (F := F) (L := L) w (g / f) := by
          intro w hw'
          rw [ordInf_div w hg.1 hf.1, hw w hw', sub_self]
        obtain ⟨c, hc⟩ := mem_range_algebraMap_of_ord_nonneg hfin hinf
        exact ⟨c, by rw [← div_mul_cancel₀ g hf.1, hc]⟩
      have hord1_fin : ∀ v ∈ S, ordFin (F := F) v t₁ = ordFin (F := F) v t₂ := fun v hv =>
        congrArg (fun fn => (fn (Sum.inl ⟨v, hv⟩)).1.1) heq
      have hord1_inf : ∀ w ∈ infPlaces (F := F) (L := L),
          ordInf (F := F) (L := L) w t₁ = ordInf (F := F) (L := L) w t₂ := fun w hw =>
        congrArg (fun fn => (fn (Sum.inr ⟨w, hw⟩)).1.1) heq
      have hord2_fin : ∀ v ∈ S, ordFin (F := F) v (1 - t₁) = ordFin (F := F) v (1 - t₂) :=
        fun v hv => congrArg (fun fn => (fn (Sum.inl ⟨v, hv⟩)).2.1) heq
      have hord2_inf : ∀ w ∈ infPlaces (F := F) (L := L),
          ordInf (F := F) (L := L) w (1 - t₁) = ordInf (F := F) (L := L) w (1 - t₂) :=
        fun w hw => congrArg (fun fn => (fn (Sum.inr ⟨w, hw⟩)).2.1) heq
      obtain ⟨c, hc⟩ := hrat_const t₁ t₂ ht₁.1.1 ht₂.1.1 hord1_fin hord1_inf
      obtain ⟨d, hd⟩ := hrat_const (1 - t₁) (1 - t₂) ht₁.1.2.1 ht₂.1.2.1 hord2_fin hord2_inf
      have hlin : algebraMap F L (d - c) * t₁ = algebraMap F L (d - 1) := by
        rw [map_sub, map_sub, map_one]; linear_combination hc + hd
      have hdc : d = c := by
        by_contra hne
        have hsub0 : d - c ≠ 0 := sub_ne_zero.mpr hne
        have hsubL : algebraMap F L (d - c) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F L).injective).mpr hsub0
        refine ht₁.2 ⟨(d - 1) / (d - c), ?_⟩
        rw [map_div₀, div_eq_iff hsubL, mul_comm, hlin]
      subst hdc
      have hd1 : d = 1 := by
        rw [sub_self, map_zero, zero_mul] at hlin
        exact sub_eq_zero.mp ((algebraMap F L).injective (by rw [map_zero, ← hlin]))
      subst hd1
      rw [map_one, one_mul] at hc
      exact hc.symm
    have _ : Finite Box := (Set.finite_Icc (-(H : ℤ)) (H : ℤ)).to_subtype
    have _ : Finite (Place → Box × Box) := inferInstance
    have _ : Finite ↥(Sol \ Set.range (algebraMap F L)) :=
      Finite.of_injective divPair hdiv_inj
    exact Set.toFinite _

end PairSUnitL

section GeneralDomain

private lemma transcendental_intermediateField_adjoin_sdiff
    {k₀ K : Type*} [Field k₀] [Field K] [Algebra k₀ K]
    {B : Set K} (hB_tb : IsTranscendenceBasis k₀ (Subtype.val : B → K))
    {x : K} (hxB : x ∈ B) :
    Transcendental (IntermediateField.adjoin k₀ (B \ {x})) x := by
  classical
  set B' : Set K := B \ {x}
  have hset : B' = Subtype.val '' {y : B | (y : K) ≠ x} := by
    ext z
    simp only [B', Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨hzB, hzne⟩ => ⟨z, hzB, hzne, rfl⟩,
      fun ⟨y, hyB, hyne, hyz⟩ => hyz ▸ ⟨hyB, hyne⟩⟩
  have htrans_sub : Transcendental (Algebra.adjoin k₀ B') x := by
    rw [hset]
    exact hB_tb.1.transcendental_adjoin (s := {y : B | (y : K) ≠ x})
      (i := ⟨x, hxB⟩) (fun h => h rfl)
  intro halg
  obtain ⟨p, hp0, hp⟩ := halg
  have hE0_sub : ∀ e : IntermediateField.adjoin k₀ B',
      ∃ a b : Algebra.adjoin k₀ B', b ≠ 0 ∧ (e : K) * b = a := by
    intro ⟨e, he⟩
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp he
    by_cases hs0 : s = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hs0]⟩
    · exact ⟨⟨r, hr⟩, ⟨s, hs⟩, fun h => hs0 (congrArg Subtype.val h), div_mul_cancel₀ r hs0⟩
  choose numE denE hden0 hden_eq using hE0_sub
  set D0 : Algebra.adjoin k₀ B' := ∏ i ∈ p.support, denE (p.coeff i)
  let q : ℕ → Algebra.adjoin k₀ B' := fun i =>
    if _ : i ∈ p.support then
      numE (p.coeff i) * ∏ j ∈ p.support.erase i, denE (p.coeff j)
    else 0
  set P : (Algebra.adjoin k₀ B')[X] := ∑ i ∈ p.support, Polynomial.monomial i (q i)
  have hP0 : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hp0
    intro hP
    have hc0 : P.coeff i₀ = 0 := by rw [hP, Polynomial.coeff_zero]
    have hcq : P.coeff i₀ = q i₀ := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hi₀ h
    rw [hcq] at hc0
    simp only [q, hi₀, ↓reduceDIte] at hc0
    have hprod0 : (∏ j ∈ p.support.erase i₀, denE (p.coeff j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hden0 _
    have hnum0 : numE (p.coeff i₀) = 0 := (mul_eq_zero.mp hc0).resolve_right hprod0
    have hEq := hden_eq (p.coeff i₀)
    rw [hnum0, ZeroMemClass.coe_zero] at hEq
    have hp_ne : (p.coeff i₀ : K) ≠ 0 := fun h =>
      (Polynomial.mem_support_iff.mp hi₀) (Subtype.ext h)
    exact mul_ne_zero hp_ne (fun h => hden0 _ (Subtype.ext h)) hEq
  have hPu : Polynomial.aeval x P = 0 := by
    have h1 : Polynomial.aeval x P = (D0 : K) * Polynomial.aeval x p := by
      simp only [P, map_sum, Polynomial.aeval_monomial]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [q, hi, ↓reduceDIte]
      have hsplit : D0 = denE (p.coeff i) * ∏ j ∈ p.support.erase i, denE (p.coeff j) :=
        (Finset.mul_prod_erase p.support (fun j => denE (p.coeff j)) hi).symm
      have hval : ((numE (p.coeff i) * ∏ j ∈ p.support.erase i, denE (p.coeff j) :
          Algebra.adjoin k₀ B') : K) = (D0 : K) * (p.coeff i : K) := by
        rw [hsplit, MulMemClass.coe_mul, MulMemClass.coe_mul, ← hden_eq (p.coeff i)]
        ring
      change ((numE (p.coeff i) * ∏ j ∈ p.support.erase i, denE (p.coeff j) :
          Algebra.adjoin k₀ B') : K) * x ^ i = (D0 : K) * ((p.coeff i : K) * x ^ i)
      rw [hval, mul_assoc]
    rw [h1, hp, mul_zero]
  exact htrans_sub ⟨P, hP0, hPu⟩

private lemma isAlgebraic_of_transcendenceBasis
    {k₀ K : Type*} [Field k₀] [Field K] [Algebra k₀ K]
    {B : Set K} (hB_tb : IsTranscendenceBasis k₀ (Subtype.val : B → K))
    (x y : K) :
    IsAlgebraic
      (IntermediateField.adjoin (IntermediateField.adjoin k₀ (B \ {x})) ({x} : Set K)) y := by
  classical
  set E₀ : IntermediateField k₀ K := IntermediateField.adjoin k₀ (B \ {x})
  have hBy : IsAlgebraic (Algebra.adjoin k₀ B) y := by
    have hrange : Set.range (Subtype.val : B → K) = B := Subtype.range_coe
    rw [← hrange]
    exact hB_tb.isAlgebraic.isAlgebraic y
  obtain ⟨P, hP0, hPy⟩ := hBy
  have hsub : Algebra.adjoin k₀ B ≤
      (IntermediateField.adjoin E₀ ({x} : Set K)).toSubalgebra.restrictScalars k₀ := by
    rw [Algebra.adjoin_le_iff]
    intro z hzB
    by_cases hzx : z = x
    · subst hzx; exact IntermediateField.subset_adjoin E₀ _ (Set.mem_singleton _)
    · have hzE0 : z ∈ E₀ := IntermediateField.subset_adjoin k₀ (B \ {x}) ⟨hzB, hzx⟩
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin E₀ ({x} : Set K)) ⟨z, hzE0⟩
  let incl : Algebra.adjoin k₀ B →+* IntermediateField.adjoin E₀ ({x} : Set K) :=
    { toFun := fun z => ⟨z.1, hsub z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hincl_inj : Function.Injective incl := fun a b h =>
    Subtype.ext (congrArg (fun w : IntermediateField.adjoin E₀ ({x} : Set K) => (w : K)) h)
  refine ⟨P.map incl, ?_, ?_⟩
  · intro h0
    exact hP0 (Polynomial.map_injective incl hincl_inj (by rw [h0, Polynomial.map_zero]))
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hPy

private lemma finite_pair_sub_one_dvd_of_algEquiv
    {D F FX L : Type*} [CommRing D] [IsDomain D]
    [Field F] [IsAlgClosed F] [Field FX] [Algebra F FX] [Field L] [Algebra FX L]
    (eFX : F⟮X⟯ ≃ₐ[F] FX)
    [FiniteDimensional FX L] [Algebra.IsSeparable FX L]
    {q : ℕ} [ExpChar F q] (e : ℕ)
    (s₀ : Finset D) (hs₀ : Subring.closure (s₀ : Set D) = ⊤)
    (φL : D →+* L) (hφL_inj : Function.Injective φL)
    {u M : D} (hM : M ≠ 0)
    (hφL_u : φL u = (algebraMap FX L (eFX RatFunc.X)) ^ (q ^ e)) :
    {t : Dˣ | (t : D) - 1 ∣ M ∧ (t : D) * u - 1 ∣ M}.Finite := by
  classical
  let _ : Algebra F L := ((algebraMap FX L).comp (algebraMap F FX)).toAlgebra
  let _ : Algebra F⟮X⟯ L := ((algebraMap FX L).comp eFX.toRingHom).toAlgebra
  let _ : Algebra F[X] L := ((algebraMap F⟮X⟯ L).comp (algebraMap F[X] F⟮X⟯)).toAlgebra
  have _ : IsScalarTower F F⟮X⟯ L := IsScalarTower.of_algebraMap_eq' (by
    ext c
    change algebraMap FX L (algebraMap F FX c) = algebraMap FX L (eFX (algebraMap F F⟮X⟯ c))
    rw [AlgEquiv.commutes])
  have _ : IsScalarTower F[X] F⟮X⟯ L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower F F[X] L := IsScalarTower.of_algebraMap_eq' (by
    ext c
    change algebraMap FX L (algebraMap F FX c) =
      algebraMap FX L (eFX (algebraMap F[X] F⟮X⟯ (algebraMap F F[X] c)))
    rw [← IsScalarTower.algebraMap_apply F F[X] F⟮X⟯, AlgEquiv.commutes])
  have _ : FunctionField F L := by
    let b := Module.finBasis FX L
    let f : (Fin (Module.finrank FX L) → F⟮X⟯) →ₗ[F⟮X⟯] L :=
      { toFun := fun v => ∑ i, v i • b i
        map_add' := fun a b' => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] }
    exact Module.Finite.of_surjective f fun y => by
      refine ⟨fun i => eFX.symm (b.repr y i), ?_⟩
      change ∑ i, (eFX.symm (b.repr y i)) • b i = y
      have hterm : ∀ i, (eFX.symm (b.repr y i)) • b i = (b.repr y i) • b i := fun i => by
        rw [Algebra.smul_def, Algebra.smul_def]
        change algebraMap FX L (eFX (eFX.symm (b.repr y i))) * b i = _
        rw [AlgEquiv.apply_symm_apply]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      exact b.sum_repr y
  have _ : Algebra.IsSeparable F⟮X⟯ L :=
    Algebra.IsSeparable.of_equiv_equiv eFX.symm.toRingEquiv (RingEquiv.refl L) (by
      apply RingHom.ext; intro h
      change algebraMap FX L (eFX (eFX.symm h)) = algebraMap FX L h
      rw [AlgEquiv.apply_symm_apply])
  have hφL_u' : φL u = (algebraMap F⟮X⟯ L RatFunc.X) ^ (q ^ e) := hφL_u
  set S : Finset (HeightOneSpectrum (ringOfIntegers F L)) :=
    (s₀.biUnion fun d => (finite_support_ordFin (F := F) (φL d)).toFinset) ∪
    (finite_support_ordFin (F := F) (φL M)).toFinset ∪
    (finite_support_ordFin (F := F) (algebraMap F⟮X⟯ L RatFunc.X)).toFinset
  have hX_S : IsSUnit (F := F) S (algebraMap F⟮X⟯ L RatFunc.X) := by
    refine ⟨(map_ne_zero_iff _ (algebraMap F⟮X⟯ L).injective).mpr RatFunc.X_ne_zero, fun v hv => ?_⟩
    by_contra hne
    exact hv (Finset.mem_union_right _
      ((finite_support_ordFin (F := F) (algebraMap F⟮X⟯ L RatFunc.X)).mem_toFinset.mpr hne))
  have hM_ord : ∀ v : HeightOneSpectrum (ringOfIntegers F L), v ∉ S →
      ordFin (F := F) v (φL M) = 0 := fun v hv => by
    by_contra hne
    exact hv (Finset.mem_union_left _ (Finset.mem_union_right _
      ((finite_support_ordFin (F := F) (φL M)).mem_toFinset.mpr hne)))
  have hD_nonneg : ∀ d : D, ∀ v : HeightOneSpectrum (ringOfIntegers F L), v ∉ S →
      0 ≤ ordFin (F := F) v (φL d) := by
    intro d v hv
    have hsub : Subring.closure (s₀ : Set D) ≤
        { carrier := {x : D | 0 ≤ ordFin (F := F) v (φL x)}
          one_mem' := by simp
          zero_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            change 0 ≤ ordFin (F := F) v (φL a) at ha
            change 0 ≤ ordFin (F := F) v (φL b) at hb
            change 0 ≤ ordFin (F := F) v (φL (a * b))
            by_cases ha0 : φL a = 0
            · simp [ha0]
            · by_cases hb0 : φL b = 0
              · simp [hb0]
              · rw [map_mul, ordFin_mul v ha0 hb0]; omega
          add_mem' := fun {a b} ha hb => by
            change 0 ≤ ordFin (F := F) v (φL a) at ha
            change 0 ≤ ordFin (F := F) v (φL b) at hb
            change 0 ≤ ordFin (F := F) v (φL (a + b))
            by_cases ha0 : φL a = 0
            · simpa [ha0] using hb
            · by_cases hb0 : φL b = 0
              · simpa [hb0] using ha
              · by_cases hab0 : φL a + φL b = 0
                · rw [map_add, hab0, ordFin_zero]
                · rw [map_add]
                  exact le_trans (le_min ha hb) (ordFin_add_ge_min v ha0 hb0 hab0)
          neg_mem' := fun {a} ha => by
            change 0 ≤ ordFin (F := F) v (φL a) at ha
            change 0 ≤ ordFin (F := F) v (φL (-a))
            rw [map_neg, ordFin_neg]; exact ha } := by
      rw [Subring.closure_le]
      intro x hx
      have hx0 : ordFin (F := F) v (φL x) = 0 := by
        by_contra hne
        exact hv (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨x, Finset.mem_coe.mp hx,
            (finite_support_ordFin (F := F) (φL x)).mem_toFinset.mpr hne⟩)))
      exact le_of_eq hx0.symm
    exact hsub (hs₀ ▸ trivial)
  have hfinL := finite_pair_sunit_of_L (F := F) (L := L) (q := q) S e hX_S
  let embed : Dˣ → L := fun t => φL (t : D)
  have hembed_inj : Function.Injective embed := fun t₁ t₂ h => Units.ext (hφL_inj h)
  refine (hfinL.preimage hembed_inj.injOn).subset ?_
  intro t ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hM0 : φL M ≠ 0 := (map_ne_zero_iff φL hφL_inj).mpr hM
  have hunit_ord : ∀ x y : D, x * y = M → IsSUnit (F := F) S (φL x) := fun x y hxy => by
    have hx0 : φL x ≠ 0 := fun h0 => hM0 (by rw [← hxy, map_mul, h0, zero_mul])
    have hy0 : φL y ≠ 0 := fun h0 => hM0 (by rw [← hxy, map_mul, h0, mul_zero])
    refine ⟨hx0, fun v hv => ?_⟩
    have hx_ge := hD_nonneg x v hv
    have hy_ge := hD_nonneg y v hv
    have hsum := hM_ord v hv
    rw [← hxy, map_mul, ordFin_mul v hx0 hy0] at hsum
    omega
  have ht_S : IsSUnit (F := F) S (φL (t : D)) := by
    have ht0 : φL (t : D) ≠ 0 := (map_ne_zero_iff φL hφL_inj).mpr (Units.ne_zero t)
    have hti0 : φL ((t⁻¹ : Dˣ) : D) ≠ 0 := (map_ne_zero_iff φL hφL_inj).mpr (Units.ne_zero t⁻¹)
    refine ⟨ht0, fun v hv => ?_⟩
    have h1 := hD_nonneg (t : D) v hv
    have h2 := hD_nonneg ((t⁻¹ : Dˣ) : D) v hv
    have hprod : ordFin (F := F) v (φL (t : D)) + ordFin (F := F) v (φL ((t⁻¹ : Dˣ) : D)) = 0 := by
      rw [← ordFin_mul v ht0 hti0, ← map_mul, Units.mul_inv, map_one, ordFin_one]
    omega
  have h1t_S : IsSUnit (F := F) S (1 - φL (t : D)) := by
    have h := hunit_ord ((t : D) - 1) a ha.symm
    have hneg : 1 - φL (t : D) = -φL ((t : D) - 1) := by rw [map_sub, map_one]; ring
    rw [hneg]
    exact ⟨neg_ne_zero.mpr h.1, fun v hv => by rw [ordFin_neg, h.2 v hv]⟩
  have h1tu_S : IsSUnit (F := F) S (1 - φL (t : D) * (algebraMap F⟮X⟯ L RatFunc.X) ^ (q ^ e)) := by
    have h := hunit_ord ((t : D) * u - 1) b hb.symm
    have hneg : 1 - φL (t : D) * (algebraMap F⟮X⟯ L RatFunc.X) ^ (q ^ e) =
        -φL ((t : D) * u - 1) := by
      rw [← hφL_u', map_sub, map_mul, map_one]; ring
    rw [hneg]
    exact ⟨neg_ne_zero.mpr h.1, fun v hv => by rw [ordFin_neg, h.2 v hv]⟩
  exact ⟨ht_S, h1t_S, h1tu_S⟩

/-- **Finiteness of pair unit divisor equations in finitely generated domains with a transcendental
element**: if `D` is a finitely generated integral domain whose fraction field `K` is an algebra
over a field `k₀`, `u ∈ D` is transcendental over `k₀`, and `M ∈ D` is nonzero, then only finitely
many units `t ∈ Dˣ` satisfy both `(t - 1) ∣ M` and `(t * u - 1) ∣ M` in `D`. -/
theorem finite_pair_sub_one_dvd_of_transcendental
    {k₀ D : Type*} [Field k₀] [CommRing D] [IsDomain D]
    [Algebra k₀ (FractionRing D)]
    (s₀ : Finset D) (hs₀ : Subring.closure (s₀ : Set D) = ⊤)
    {u : D} (hu_trans : Transcendental k₀ (algebraMap D (FractionRing D) u))
    {M : D} (hM : M ≠ 0) :
    {t : Dˣ | (t : D) - 1 ∣ M ∧ (t : D) * u - 1 ∣ M}.Finite := by
  classical
  set K := FractionRing D
  set ι : D →+* K := algebraMap D K
  have hι_inj : Function.Injective ι := IsFractionRing.injective D K
  -- Step 1: Extend {ι u} to a transcendence basis B of K over k₀
  have hind_u : AlgebraicIndepOn k₀ id ({ι u} : Set K) :=
    (algebraicIndependent_singleton_iff (R := k₀)
      (x := fun y : ({ι u} : Set K) => (y : K)) ⟨ι u, rfl⟩).mpr hu_trans
  obtain ⟨B, huB, hB_tb⟩ := exists_isTranscendenceBasis_superset hind_u
  have hu_mem : ι u ∈ B := huB (Set.mem_singleton _)
  set E₀ : IntermediateField k₀ K := IntermediateField.adjoin k₀ (B \ {ι u})
  have hu_trans_E0 : Transcendental E₀ (ι u) :=
    transcendental_intermediateField_adjoin_sdiff hB_tb hu_mem
  have hK_alg : ∀ x : K, IsAlgebraic (IntermediateField.adjoin E₀ ({ι u} : Set K)) x :=
    fun x => isAlgebraic_of_transcendenceBasis hB_tb (ι u) x
  -- Step 2: Embed K into Ω := AlgebraicClosure K, take F := algebraicClosure E₀ Ω
  set Ω := AlgebraicClosure K
  set F : IntermediateField E₀ Ω := _root_.algebraicClosure E₀ Ω
  have hF_algClosed : IsAlgClosed F := IsAlgClosure.isAlgClosed E₀
  set uΩ : Ω := algebraMap K Ω (ι u)
  have hu_trans_E0_Ω : Transcendental E₀ uΩ := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := halg
    refine hu_trans_E0 ⟨p, hp0, ?_⟩
    apply (algebraMap K Ω).injective
    rw [map_zero, ← hp]
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hu_trans_F : Transcendental F uΩ := hu_trans_E0_Ω.algebraicClosure
  -- Step 3: Build F⟮X⟯ ≃ₐ[F] FX ≤ Ω sending X ↦ uΩ
  let ψPoly : F[X] →ₐ[F] Ω := Polynomial.aeval uΩ
  have hψPoly_inj : Function.Injective ψPoly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hu_trans_F ⟨p, hp0, hp⟩
  have hψ_le : nonZeroDivisors F[X] ≤ (nonZeroDivisors Ω).comap ψPoly :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hψPoly_inj
  let ψ : F⟮X⟯ →ₐ[F] Ω := RatFunc.liftAlgHom ψPoly hψ_le
  have hψ_X : ψ RatFunc.X = uΩ := by
    have := RatFunc.liftAlgHom_apply_div' ψPoly hψ_le Polynomial.X 1
    simpa only [ψ, ψPoly, RatFunc.algebraMap_X, map_one, div_one, Polynomial.aeval_X] using this
  set FX : IntermediateField F Ω := ψ.fieldRange
  let eFX : F⟮X⟯ ≃ₐ[F] FX := AlgEquiv.ofInjectiveField ψ
  have heFX_X : (eFX RatFunc.X : Ω) = uΩ := hψ_X
  -- Every image of K in Ω is algebraic over FX
  have hΩ_alg_FX : ∀ x : K, IsAlgebraic FX (algebraMap K Ω x) := by
    intro x
    obtain ⟨P, hP0, hPx⟩ := hK_alg x
    have hE0u_FX : ∀ y : IntermediateField.adjoin E₀ ({ι u} : Set K),
        algebraMap K Ω y.1 ∈ FX := by
      intro ⟨y, hy⟩
      refine IntermediateField.adjoin_induction (F := E₀)
        (motive := fun w _ => algebraMap K Ω w ∈ FX)
        (fun w hw => by
          rw [Set.mem_singleton_iff.mp hw]
          exact ⟨RatFunc.X, hψ_X⟩)
        (fun c => ⟨algebraMap F F⟮X⟯ (algebraMap E₀ F c), by
          change ψ (algebraMap F F⟮X⟯ (algebraMap E₀ F c)) = _
          rw [AlgHom.commutes]; rfl⟩)
        (fun a b _ _ ha hb => by rw [map_add]; exact FX.add_mem ha hb)
        (fun a _ ha => by rw [map_inv₀]; exact FX.inv_mem ha)
        (fun a b _ _ ha hb => by rw [map_mul]; exact FX.mul_mem ha hb)
        hy
    let incl : IntermediateField.adjoin E₀ ({ι u} : Set K) →+* FX :=
      { toFun := fun y => ⟨algebraMap K Ω y.1, hE0u_FX y⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have hincl_inj : Function.Injective incl := fun a b h =>
      Subtype.ext ((algebraMap K Ω).injective (congrArg Subtype.val h))
    refine ⟨P.map incl, fun h0 => hP0 (Polynomial.map_injective incl hincl_inj
      (by rw [h0, Polynomial.map_zero])), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h1 := congrArg (algebraMap K Ω) hPx
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    exact h1
  -- Step 4: Contract inseparability on the finite generator set T₀ := insert u (insert M s₀)
  obtain ⟨q, hExpΩ⟩ := ExpChar.exists Ω
  have hExpFX : ExpChar FX q := (algebraMap FX Ω).expChar (algebraMap FX Ω).injective q
  have hExpF : ExpChar F q := (algebraMap F Ω).expChar (algebraMap F Ω).injective q
  set T₀ : Finset D := insert u (insert M s₀)
  have hsep_ex : ∀ d : D, ∃ n : ℕ, IsSeparable FX ((algebraMap K Ω (ι d)) ^ (q ^ n)) := by
    intro d
    have hint : IsIntegral FX (algebraMap K Ω (ι d)) := (hΩ_alg_FX (ι d)).isIntegral
    obtain ⟨g, hg_sep, n, hg_exp⟩ := (minpoly.irreducible hint).hasSeparableContraction q
    refine ⟨n, ?_⟩
    have haev : Polynomial.aeval ((algebraMap K Ω (ι d)) ^ (q ^ n)) g = 0 := by
      have h1 : Polynomial.aeval (algebraMap K Ω (ι d)) (Polynomial.expand FX (q ^ n) g) = 0 := by
        rw [hg_exp, minpoly.aeval]
      simpa only [Polynomial.expand_aeval] using h1
    exact hg_sep.of_dvd (minpoly.dvd FX _ haev)
  choose nd hnd_sep using hsep_ex
  set e : ℕ := T₀.sup nd
  let frobΩ : Ω →+* Ω := iterateFrobenius Ω q e
  have hfrobΩ_inj : Function.Injective frobΩ := by
    intro a b h
    have hsub : (a - b) ^ (q ^ e) = 0 := by
      change a ^ (q ^ e) = b ^ (q ^ e) at h
      rw [sub_pow_expChar_pow, h, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  let φ : D →+* Ω := frobΩ.comp ((algebraMap K Ω).comp ι)
  have hφ_inj : Function.Injective φ :=
    hfrobΩ_inj.comp ((algebraMap K Ω).injective.comp hι_inj)
  have hφ_sep : ∀ d ∈ T₀, IsSeparable FX (φ d) := by
    intro d hd
    have hle : nd d ≤ e := Finset.le_sup hd
    have hsep_base : IsSeparable FX ((algebraMap K Ω (ι d)) ^ (q ^ nd d)) := hnd_sep d
    have hpow : φ d = ((algebraMap K Ω (ι d)) ^ (q ^ nd d)) ^ (q ^ (e - nd d)) := by
      change (algebraMap K Ω (ι d)) ^ (q ^ e) = _
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
    let K' := IntermediateField.adjoin FX ({(algebraMap K Ω (ι d)) ^ (q ^ nd d)} : Set Ω)
    have hfield_sep : Algebra.IsSeparable FX K' :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable FX _).mpr hsep_base
    have hmem : φ d ∈ K' := by
      rw [hpow]
      exact pow_mem (IntermediateField.subset_adjoin FX _ (Set.mem_singleton _)) _
    have hsep_sub : IsSeparable FX (⟨φ d, hmem⟩ : K') :=
      Algebra.IsSeparable.isSeparable FX _
    rw [IsSeparable, IntermediateField.minpoly_eq] at hsep_sub
    exact hsep_sub
  -- Step 5: Construct finite separable L / FX and lift φ : D →+* L
  set L : IntermediateField FX Ω := IntermediateField.adjoin FX (φ '' (T₀ : Set D))
  have _ : FiniteDimensional FX L :=
    IntermediateField.finiteDimensional_adjoin fun x ⟨d, hd, hdx⟩ =>
      hdx ▸ (hφ_sep d hd).isIntegral
  have _ : Algebra.IsSeparable FX L :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable FX Ω).mpr fun x ⟨d, hd, hdx⟩ =>
      hdx ▸ hφ_sep d hd
  have hφ_mem_L : ∀ d : D, φ d ∈ L := by
    have hsub : Subring.closure (s₀ : Set D) ≤ L.toSubring.comap φ := by
      rw [Subring.closure_le]
      intro d hd
      exact IntermediateField.subset_adjoin FX _
        ⟨d, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)), rfl⟩
    intro d
    exact hsub (hs₀ ▸ trivial)
  let φL : D →+* L :=
    { toFun := fun d => ⟨φ d, hφ_mem_L d⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b) }
  have hφL_inj : Function.Injective φL := fun a b h => hφ_inj (congrArg Subtype.val h)
  have hφL_u : φL u = (algebraMap FX L (eFX RatFunc.X)) ^ (q ^ e) := by
    apply Subtype.ext
    change (algebraMap K Ω (ι u)) ^ (q ^ e) = ((algebraMap FX L (eFX RatFunc.X) : L) : Ω) ^ (q ^ e)
    congr 1
    exact heFX_X.symm
  exact finite_pair_sub_one_dvd_of_algEquiv (F := F) (FX := FX) (L := L) eFX e s₀ hs₀
    φL hφL_inj hM hφL_u

end GeneralDomain

end FunctionField
