/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.Ideal
public import PaperLib.RingTheory.Ideal.StrongFiniteType.Basic

import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse
import PaperLib.RingTheory.Ideal.StrongFiniteType.Extension
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Krull Dimension of Formal Power Series over Strong Finite Type Rings

Building on the foundational theory of strong finite type (SFT) ideals and rings
(`PaperLib.RingTheory.Ideal.StrongFiniteType.Basic`) and Arnold's power series radical inclusion
(`PaperLib.RingTheory.Ideal.StrongFiniteType.Extension`), this module establishes the Krull
dimension dichotomy for formal power series rings over SFT and zero-dimensional commutative rings,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Prime extension over SFT ideals**: if `I : Ideal R` (`[CommRing R]`) is SFT and
  `P : Ideal R⟦X⟧` is prime with `I ≤ P.comap PowerSeries.C`, then `I.powerSeriesCoeff ≤ P`.
* **Zero-dimensional SFT power series theorem (Condo--Coykendall--Dobbs)**: if `R` is a
  zero-dimensional SFT ring (`Ring.KrullDimLE 0 R`, `PaperLib.Ring.IsSFT R`), then
  `ringKrullDim R⟦X⟧ ≤ 1`, with equality `ringKrullDim R⟦X⟧ = 1` when `R` is nontrivial.
* **Arnold's SFT necessity theorem**: if `¬ PaperLib.Ring.IsSFT R`, then `ringKrullDim R⟦X⟧ = ⊤`;
  equivalently, `ringKrullDim R⟦X⟧ < ⊤` implies `PaperLib.Ring.IsSFT R`, and for nontrivial
  zero-dimensional `R`, `ringKrullDim R⟦X⟧ < ⊤` forces `ringKrullDim R⟦X⟧ = 1`.
* **Concrete separating examples**:
  * finite nonempty products of fields satisfy `ringKrullDim (∀ i, K i)⟦X⟧ = 1`;
  * `MvPolynomial ℕ K ⧸ Ideal.span (Set.range fun n ↦ X n ^ (n + 1))` over a field `K` is
    non-SFT and has `ringKrullDim R⟦X⟧ = ⊤`;
  * `MvPolynomial ℕ (ZMod 2) ⧸ Ideal.span (Set.range fun n ↦ X n ^ 2)` is a zero-dimensional
    SFT ring with `ringKrullDim R⟦X⟧ = 1`.

## Main results

* `PaperLib.Ideal.IsSFT.powerSeriesCoeff_le_of_isPrime`: prime ideals lying over an SFT ideal
  contain its coefficientwise power series extension.
* `PaperLib.Ring.IsSFT.ringKrullDim_powerSeries_le_one_of_krullDimLE_zero`,
  `PaperLib.Ring.IsSFT.ringKrullDim_powerSeries_eq_one_of_krullDimLE_zero`:
  Condo--Coykendall--Dobbs upper bound and exact dimension `1` for power series over
  zero-dimensional SFT rings.
* `PaperLib.Ring.ringKrullDim_powerSeries_eq_top_of_not_isSFT`,
  `PaperLib.Ring.IsSFT.of_ringKrullDim_powerSeries_lt_top`,
  `PaperLib.Ring.ringKrullDim_powerSeries_eq_one_of_krullDimLE_zero_of_lt_top`: Arnold's theorem
  that non-SFT rings yield infinite-dimensional formal power series rings and its contrapositives.
* `PaperLib.Ring.ringKrullDim_powerSeries_pi_field_eq_one`,
  `PaperLib.Ring.not_isSFT_mvPolynomial_quotient`,
  `PaperLib.Ring.ringKrullDim_powerSeries_mvPolynomial_quotient_eq_top`,
  `PaperLib.Ring.isSFT_mvPolynomial_sq_quotient`,
  `PaperLib.Ring.ringKrullDim_powerSeries_mvPolynomial_sq_quotient_eq_one`: finite field products
  and infinite-variable polynomial quotient examples separating SFT and non-SFT behavior.

## References

* J. T. Arnold, *Krull Dimension in Power Series Rings*, Trans. Amer. Math. Soc. **177** (1973),
  299–304, `doi:10.1090/s0002-9947-1973-0316451-8`.
* J. T. Condo, J. Coykendall, and D. E. Dobbs, *Formal power series rings over zero-dimensional
  SFT-rings*, Comm. Algebra **24** (1996), no. 8, 2687–2698,
  `doi:10.1080/00927879608542649`.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1987, `doi:10.1017/cbo9781139171762`, ISBN 978-0-521-36764-6.
* N. Bourbaki, *Commutative Algebra: Chapters 1–7*, Elements of Mathematics, Springer-Verlag,
  Berlin, 1989, ISBN 3-540-19371-5.

## Tags

strong finite type, SFT ring, formal power series, Krull dimension, Arnold theorem,
Condo--Coykendall--Dobbs theorem
-/

public section

open scoped PowerSeries

namespace PaperLib

/-! ### 1. Prime Extension over SFT Ideals and Zero-Dimensional SFT Power Series Rings -/

namespace Ideal

/-- If `I : Ideal R` is of strong finite type and `P : Ideal R⟦X⟧` is a prime ideal with
`I ≤ P.comap PowerSeries.C`, then `I.powerSeriesCoeff ≤ P`. -/
theorem IsSFT.powerSeriesCoeff_le_of_isPrime {R : Type*} [CommRing R] {I : _root_.Ideal R}
    (hI : IsSFT I) {P : _root_.Ideal R⟦X⟧} (hP : P.IsPrime)
    (hIP : I ≤ P.comap PowerSeries.C) :
    I.powerSeriesCoeff ≤ P :=
  hI.powerSeriesCoeff_le_radical_map_C.trans
    (hP.isRadical.radical_le_iff.mpr (_root_.Ideal.map_le_iff_le_comap.mpr hIP))

end Ideal

namespace Ring

/-- **Condo--Coykendall--Dobbs Theorem (Upper Bound).** If `R` is a zero-dimensional commutative
SFT ring (`Ring.KrullDimLE 0 R`), then `ringKrullDim R⟦X⟧ ≤ 1`. -/
theorem IsSFT.ringKrullDim_powerSeries_le_one_of_krullDimLE_zero {R : Type*} [CommRing R]
    [_root_.Ring.KrullDimLE 0 R] [IsSFT R] :
    ringKrullDim R⟦X⟧ ≤ 1 := by
  rw [← Nat.cast_one, ← _root_.Ring.krullDimLE_iff, _root_.Ring.krullDimLE_one_iff]
  intro P hP
  -- Step 1: Pass to the quotient `Q = R⟦X⟧ ⧸ p.powerSeriesCoeff ≃+* (R ⧸ p)⟦X⟧`, a DVR.
  let p : _root_.Ideal R := P.comap PowerSeries.C
  have hp : p.IsPrime := hP.comap PowerSeries.C
  have hp_le : p.powerSeriesCoeff ≤ P :=
    PaperLib.Ideal.IsSFT.powerSeriesCoeff_le_of_isPrime
      (PaperLib.Ideal.IsSFT.of_isSFT p) hP le_rfl
  let Q := R⟦X⟧ ⧸ p.powerSeriesCoeff
  let π : R⟦X⟧ →+* Q := _root_.Ideal.Quotient.mk p.powerSeriesCoeff
  let _ : Field (R ⧸ p) := _root_.Ideal.Quotient.field p
  let e : Q ≃+* (R ⧸ p)⟦X⟧ := PowerSeries.quotientCoeffIdealRingEquiv p
  let _ : IsDomain Q := e.toMulEquiv.isDomain ((R ⧸ p)⟦X⟧)
  have hdimQ : ringKrullDim Q ≤ 1 := by
    rw [ringKrullDim_eq_of_ringEquiv e, IsDiscreteValuationRing.ringKrullDim_eq_one]
  let _ : _root_.Ring.KrullDimLE 1 Q := _root_.Ring.krullDimLE_iff.mpr (by simpa using hdimQ)
  -- Step 2: Classify `P' = P.map π` in the 1-dimensional DVR `Q` as either `⊥` or maximal.
  let P' : _root_.Ideal Q := P.map π
  have hker_le : RingHom.ker π ≤ P := by
    rw [_root_.Ideal.mk_ker]
    exact hp_le
  have hP' : P'.IsPrime :=
    _root_.Ideal.map_isPrime_of_surjective _root_.Ideal.Quotient.mk_surjective hker_le
  have hP_eq : P'.comap π = P :=
    (_root_.Ideal.comap_map_of_surjective π _root_.Ideal.Quotient.mk_surjective P).trans
      (sup_eq_left.mpr hker_le)
  by_cases hbot : P' = ⊥
  · left
    have hPcoeff : P = p.powerSeriesCoeff := le_antisymm
      (fun x hx ↦ _root_.Ideal.Quotient.eq_zero_iff_mem.mp (by
        change π x = 0
        rw [← _root_.Ideal.mem_bot, ← hbot]
        exact _root_.Ideal.mem_map_of_mem π hx))
      hp_le
    rw [hPcoeff]
    refine ⟨⟨_root_.Ideal.isPrime_powerSeriesCoeff_iff.mpr hp, bot_le⟩, fun R' hR' hR'P ↦ ?_⟩
    have hcomap_le : R'.comap PowerSeries.C ≤ p := by
      simpa using _root_.Ideal.comap_mono (f := PowerSeries.C) hR'P
    have hcomap_prime : (R'.comap PowerSeries.C).IsPrime := hR'.1.comap PowerSeries.C
    have hcomap_eq : R'.comap PowerSeries.C = p :=
      hcomap_prime.isMaximal'.eq_of_le hp.ne_top hcomap_le
    exact hcomap_eq ▸ PaperLib.Ideal.IsSFT.powerSeriesCoeff_le_of_isPrime
      (PaperLib.Ideal.IsSFT.of_isSFT (R'.comap PowerSeries.C)) hR'.1 le_rfl
  · right
    have hP'max : P'.IsMaximal := hP'.isMaximal_of_ne_bot hbot
    rw [← hP_eq]
    exact _root_.Ideal.comap_isMaximal_of_surjective π _root_.Ideal.Quotient.mk_surjective

/-- **Condo--Coykendall--Dobbs Theorem (Exact Dimension).** If `R` is a nontrivial
zero-dimensional commutative SFT ring, then `ringKrullDim R⟦X⟧ = 1`. -/
theorem IsSFT.ringKrullDim_powerSeries_eq_one_of_krullDimLE_zero {R : Type*} [CommRing R]
    [Nontrivial R] [_root_.Ring.KrullDimLE 0 R] [IsSFT R] :
    ringKrullDim R⟦X⟧ = 1 := by
  refine le_antisymm IsSFT.ringKrullDim_powerSeries_le_one_of_krullDimLE_zero ?_
  calc
    (1 : WithBot ℕ∞) = 0 + 1 := (zero_add 1).symm
    _ ≤ ringKrullDim R + 1 :=
      add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := R)) (1 : WithBot ℕ∞)
    _ ≤ ringKrullDim R⟦X⟧ := ringKrullDim_succ_le_ringKrullDim_powerseries

end Ring

/-! ### 2. Arnold's SFT Necessity Theorem -/

namespace Ring

private lemma arnoldSeq_exists {R : Type*} [CommRing R] [DecidableEq R]
    {I : _root_.Ideal R} (hI : ¬ PaperLib.Ideal.IsSFT I) (n : ℕ)
    (f : ∀ m < n, { x : R // x ∈ I }) :
    ∃ x ∈ I, x ^ (n + 1) ∉ _root_.Ideal.span
      ((Finset.univ.image (fun m : Fin n ↦ (f m.1 m.2).1) : Finset R) : Set R) := by
  let s : Finset R := Finset.univ.image fun m : Fin n ↦ (f m.1 m.2).1
  let J : _root_.Ideal R := _root_.Ideal.span (s : Set R)
  have hJI : J ≤ I := _root_.Ideal.span_le.mpr fun _ hx ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    exact (f m.1 m.2).2
  by_contra hforall
  push Not at hforall
  exact hI (PaperLib.Ideal.isSFT_iff.mpr
    ⟨J, Submodule.fg_span s.finite_toSet, hJI, n + 1, Nat.succ_pos n, hforall⟩)

private noncomputable def arnoldSeqAux {R : Type*} [CommRing R] [DecidableEq R]
    {I : _root_.Ideal R} (hI : ¬ PaperLib.Ideal.IsSFT I) :
    ∀ n : ℕ, (∀ m < n, { x : R // x ∈ I }) → { x : R // x ∈ I } :=
  fun n f ↦ ⟨(arnoldSeq_exists hI n f).choose, (arnoldSeq_exists hI n f).choose_spec.1⟩

private noncomputable def arnoldSeq {R : Type*} [CommRing R] [DecidableEq R]
    {I : _root_.Ideal R} (hI : ¬ PaperLib.Ideal.IsSFT I) : ℕ → R :=
  fun n ↦ (Nat.lt_wfRel.wf.fix (arnoldSeqAux hI) n).1

private lemma arnoldSeq_pow_notMem {R : Type*} [CommRing R] [DecidableEq R]
    {I : _root_.Ideal R} (hI : ¬ PaperLib.Ideal.IsSFT I) (n : ℕ) :
    arnoldSeq hI n ^ (n + 1) ∉
      _root_.Ideal.span (((Finset.range n).image (arnoldSeq hI) : Finset R) : Set R) := by
  let f : ∀ m < n, { x : R // x ∈ I } := fun m _ ↦ Nat.lt_wfRel.wf.fix (arnoldSeqAux hI) m
  have hspec := (arnoldSeq_exists hI n f).choose_spec.2
  have hseq_eq : arnoldSeq hI n = (arnoldSeq_exists hI n f).choose :=
    congr_arg Subtype.val (WellFounded.fix_eq Nat.lt_wfRel.wf (arnoldSeqAux hI) n)
  have hs_eq : (Finset.univ.image fun m : Fin n ↦ (f m.1 m.2).1) =
      (Finset.range n).image (arnoldSeq hI) := by
    ext x
    simp only [f, arnoldSeq, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_iff,
      Finset.mem_range]
    constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, rfl⟩
  rw [hseq_eq, ← hs_eq]
  exact hspec

private def arnoldExp (r k n : ℕ) : ℕ :=
  2 ^ (r * (n + 1) ^ 2 + (k + 1) * (n + 1))

private lemma arnoldExp_pos (r k n : ℕ) : 0 < arnoldExp r k n :=
  Nat.two_pow_pos _

private lemma arnoldExp_strictMono (r k : ℕ) : StrictMono (arnoldExp r k) := by
  intro n₁ n₂ hlt
  refine Nat.pow_lt_pow_right (by decide) ?_
  have h1 : (n₁ + 1) ^ 2 < (n₂ + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h2 : r * (n₁ + 1) ^ 2 ≤ r * (n₂ + 1) ^ 2 := Nat.mul_le_mul_left r h1.le
  have h3 : (k + 1) * (n₁ + 1) < (k + 1) * (n₂ + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos k)
  omega

private lemma mul_lt_arnoldExp_of_lt {r j k m n : ℕ} (hjk : j < k) (hm : m < 2 ^ (n + 1)) :
    m * arnoldExp r j n < arnoldExp r k n := by
  calc
    m * arnoldExp r j n < 2 ^ (n + 1) * arnoldExp r j n :=
      Nat.mul_lt_mul_of_pos_right hm (arnoldExp_pos r j n)
    _ = 2 ^ (r * (n + 1) ^ 2 + (j + 1) * (n + 1) + (n + 1)) := by
      simp only [arnoldExp, ← pow_add, add_comm (n + 1)]
    _ ≤ arnoldExp r k n := by
      refine Nat.pow_le_pow_right (by decide) ?_
      have hjk' : (j + 1) * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
        calc
          (j + 1) * (n + 1) + (n + 1) = (j + 2) * (n + 1) := by ring
          _ ≤ (k + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
      omega

private lemma arnoldExp_mono_index {r i j n : ℕ} (hij : i ≤ j) :
    arnoldExp r i n ≤ arnoldExp r j n := by
  refine Nat.pow_le_pow_right (by decide) ?_
  gcongr

private lemma add_sum_mul_arnoldExp_le (r s k₀ n : ℕ) (m : ℕ → ℕ) :
    k₀ + ∑ i ∈ Finset.range s, m i * arnoldExp r i n ≤
      (k₀ + ∑ i ∈ Finset.range s, m i) * arnoldExp r (s - 1) n := by
  have hsum_le : ∑ i ∈ Finset.range s, m i * arnoldExp r i n ≤
      (∑ i ∈ Finset.range s, m i) * arnoldExp r (s - 1) n := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left (m i)
      (arnoldExp_mono_index (Nat.le_pred_of_lt (Finset.mem_range.mp hi)))
  have hk₀_le : k₀ ≤ k₀ * arnoldExp r (s - 1) n :=
    Nat.le_mul_of_pos_right k₀ (arnoldExp_pos r (s - 1) n)
  calc
    k₀ + ∑ i ∈ Finset.range s, m i * arnoldExp r i n
        ≤ k₀ * arnoldExp r (s - 1) n +
            (∑ i ∈ Finset.range s, m i) * arnoldExp r (s - 1) n :=
      Nat.add_le_add hk₀_le hsum_le
    _ = (k₀ + ∑ i ∈ Finset.range s, m i) * arnoldExp r (s - 1) n := by ring

private lemma arnoldExp_top_lt_zero_succ {r i K n : ℕ} (hi : i < r) (hK : K < 2 ^ (n + 1)) :
    K * arnoldExp r (r - 1) n < arnoldExp r i (n + 1) := by
  have h1 : K * arnoldExp r (r - 1) n < 2 ^ (n + 1) * arnoldExp r (r - 1) n :=
    Nat.mul_lt_mul_of_pos_right hK (arnoldExp_pos r (r - 1) n)
  have h2 : 2 ^ (n + 1) * arnoldExp r (r - 1) n ≤ arnoldExp r 0 (n + 1) := by
    simp only [arnoldExp, ← pow_add]
    refine Nat.pow_le_pow_right (by decide) ?_
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    rw [hr1]
    nlinarith
  have h3 : arnoldExp r 0 (n + 1) ≤ arnoldExp r i (n + 1) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    gcongr
    omega
  exact h1.trans_le (h2.trans h3)

private noncomputable def arnoldSeries {R : Type*} [CommRing R] (r : ℕ) (a : ℕ → R) (k : ℕ) :
    R⟦X⟧ := by
  classical
  exact PowerSeries.mk fun m ↦ if h : ∃ n, arnoldExp r k n = m then a h.choose else 0

private lemma coeff_arnoldSeries_exp {R : Type*} [CommRing R] (r : ℕ) (a : ℕ → R) (k n : ℕ) :
    PowerSeries.coeff (arnoldExp r k n) (arnoldSeries r a k) = a n := by
  classical
  dsimp only [arnoldSeries]
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · congr 1
    exact (arnoldExp_strictMono r k).injective h.choose_spec
  · exact (h ⟨n, rfl⟩).elim

private lemma coeff_arnoldSeries_eq_zero {R : Type*} [CommRing R] (r : ℕ) (a : ℕ → R) (k m : ℕ)
    (hm : ∀ n, arnoldExp r k n ≠ m) :
    PowerSeries.coeff m (arnoldSeries r a k) = 0 := by
  classical
  dsimp only [arnoldSeries]
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · exact (not_exists.mpr hm h).elim
  · rfl

private lemma arnoldSeries_eq_gLt_add_X_pow_mul {R : Type*} [CommRing R]
    (r : ℕ) (a : ℕ → R) (i n : ℕ) :
    ∃ f : R⟦X⟧, arnoldSeries r a i =
      (∑ s ∈ Finset.range n, PowerSeries.C (a s) * PowerSeries.X ^ arnoldExp r i s) +
        PowerSeries.X ^ arnoldExp r i n * f := by
  set gLt : R⟦X⟧ := ∑ s ∈ Finset.range n, PowerSeries.C (a s) * PowerSeries.X ^ arnoldExp r i s
  have hdvd : PowerSeries.X ^ arnoldExp r i n ∣ arnoldSeries r a i - gLt := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ ?_
    rw [map_sub, map_sum]
    simp_rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases hex : ∃ s, arnoldExp r i s = m
    · obtain ⟨s, rfl⟩ := hex
      rw [coeff_arnoldSeries_exp]
      have hsn : s < n := (arnoldExp_strictMono r i).lt_iff_lt.mp hm
      rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by
        split_ifs with h
        · exact (hs' ((arnoldExp_strictMono r i).injective h.symm)).elim
        · rfl)
        (fun hnot ↦ (hnot (Finset.mem_range.mpr hsn)).elim)]
      split_ifs with h
      · exact sub_self _
      · exact (h rfl).elim
    · rw [coeff_arnoldSeries_eq_zero r a i m (not_exists.mp hex)]
      have hsum0 : ∑ s ∈ Finset.range n, (if m = arnoldExp r i s then a s else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with h
        · exact (hex ⟨s, h.symm⟩).elim
        · rfl
      rw [hsum0, sub_zero]
  obtain ⟨f, hf⟩ := hdvd
  exact ⟨f, by rw [← hf, add_sub_cancel]⟩

private lemma arnoldSeries_eq_trunc_add_X_pow_mul {R : Type*} [CommRing R]
    (r : ℕ) (a : ℕ → R) (i n : ℕ) :
    ∃ f : R⟦X⟧, arnoldSeries r a i =
      (∑ s ∈ Finset.range n, PowerSeries.C (a s) * PowerSeries.X ^ arnoldExp r i s) +
        PowerSeries.C (a n) * PowerSeries.X ^ arnoldExp r i n +
        PowerSeries.X ^ arnoldExp r i (n + 1) * f := by
  obtain ⟨f, hf⟩ := arnoldSeries_eq_gLt_add_X_pow_mul r a i (n + 1)
  refine ⟨f, ?_⟩
  rw [hf, Finset.sum_range_succ]

private def arnoldSubmonoid {R : Type*} [CommRing R] (g : ℕ → R⟦X⟧) (Q : _root_.Ideal R)
    (hQ : Q.IsPrime) : ℕ → Submonoid R⟦X⟧
  | 0 =>
    { carrier := { x | x ∉ Q.powerSeriesCoeff }
      one_mem' := (_root_.Ideal.isPrime_powerSeriesCoeff_iff.mpr hQ).one_notMem
      mul_mem' := fun hx hy ↦ (_root_.Ideal.isPrime_powerSeriesCoeff_iff.mpr hQ).mul_notMem hx hy }
  | j + 1 =>
    { carrier :=
        { x | ∃ t ∈ arnoldSubmonoid g Q hQ j, ∃ q : R⟦X⟧, ∃ m : ℕ, x = (t - q * g j) * g j ^ m }
      one_mem' := ⟨1, (arnoldSubmonoid g Q hQ j).one_mem, 0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨t₁, ht₁, q₁, m₁, rfl⟩ ⟨t₂, ht₂, q₂, m₂, rfl⟩
        refine ⟨t₁ * t₂, (arnoldSubmonoid g Q hQ j).mul_mem ht₁ ht₂,
          t₁ * q₂ + t₂ * q₁ - q₁ * q₂ * g j, m₁ + m₂, ?_⟩
        ring }

private lemma g_mem_arnoldSubmonoid_succ {R : Type*} [CommRing R] (g : ℕ → R⟦X⟧)
    (Q : _root_.Ideal R) (hQ : Q.IsPrime) (j : ℕ) :
    g j ∈ arnoldSubmonoid g Q hQ (j + 1) :=
  ⟨1, (arnoldSubmonoid g Q hQ j).one_mem, 0, 1, by simp⟩

private lemma sub_mul_mem_arnoldSubmonoid_succ {R : Type*} [CommRing R] (g : ℕ → R⟦X⟧)
    (Q : _root_.Ideal R) (hQ : Q.IsPrime) (j : ℕ) {t : R⟦X⟧}
    (ht : t ∈ arnoldSubmonoid g Q hQ j) (q : R⟦X⟧) :
    t - q * g j ∈ arnoldSubmonoid g Q hQ (j + 1) :=
  ⟨t, ht, q, 0, by simp⟩

private lemma exists_expansion_of_mem_arnoldSubmonoid {R : Type*} [CommRing R]
    (g : ℕ → R⟦X⟧) (Q : _root_.Ideal R) (hQ : Q.IsPrime) :
    ∀ (j : ℕ) {x : R⟦X⟧}, x ∈ arnoldSubmonoid g Q hQ j →
      ∃ u ∉ Q.powerSeriesCoeff, ∃ m : ℕ → ℕ, ∃ q : ℕ → R⟦X⟧,
        x = u * (∏ i ∈ Finset.range j, g i ^ m i) -
          ∑ i ∈ Finset.range j,
            q i * g i ^ (m i + 1) * (∏ l ∈ Finset.Ico (i + 1) j, g l ^ m l)
  | 0, x, hx => ⟨x, hx, fun _ ↦ 0, fun _ ↦ 0, by simp⟩
  | j + 1, _, ⟨t, ht, qj, mj, rfl⟩ => by
    obtain ⟨u, hu, m, q, rfl⟩ := exists_expansion_of_mem_arnoldSubmonoid g Q hQ j ht
    refine ⟨u, hu, Function.update m j mj, Function.update q j qj, ?_⟩
    have hprod_top : (∏ i ∈ Finset.range (j + 1), g i ^ Function.update m j mj i) =
        (∏ i ∈ Finset.range j, g i ^ m i) * g j ^ mj := by
      rw [Finset.prod_range_succ, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
    have hsum_top : (∑ i ∈ Finset.range (j + 1),
        Function.update q j qj i * g i ^ (Function.update m j mj i + 1) *
          (∏ l ∈ Finset.Ico (i + 1) (j + 1), g l ^ Function.update m j mj l)) =
        (∑ i ∈ Finset.range j,
          q i * g i ^ (m i + 1) * (∏ l ∈ Finset.Ico (i + 1) j, g l ^ m l)) * g j ^ mj +
          qj * g j ^ (mj + 1) := by
      rw [Finset.sum_range_succ, Function.update_self, Function.update_self, Finset.Ico_self,
        Finset.prod_empty, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      rw [Function.update_of_ne hij.ne, Function.update_of_ne hij.ne,
        Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hij), Function.update_self]
      have hico : (∏ l ∈ Finset.Ico (i + 1) j, g l ^ Function.update m j mj l) =
          ∏ l ∈ Finset.Ico (i + 1) j, g l ^ m l := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        rw [Function.update_of_ne (Finset.mem_Ico.mp hl).2.ne]
      rw [hico]
      ring
    rw [hprod_top, hsum_top]
    ring

private lemma coeff_sub_mem_of_quotient_eq {R : Type*} [CommRing R] {J : _root_.Ideal R}
    {x y : R⟦X⟧} (h : _root_.Ideal.Quotient.mk J.powerSeriesCoeff x =
      _root_.Ideal.Quotient.mk J.powerSeriesCoeff y) (E : ℕ) :
    PowerSeries.coeff E x - PowerSeries.coeff E y ∈ J := by
  rw [← map_sub]
  exact _root_.Ideal.Quotient.eq.mp h E

private lemma coeff_mem_of_quotient_eq_X_pow_mul {R : Type*} [CommRing R] {J : _root_.Ideal R}
    {x h : R⟦X⟧} {F E : ℕ} (hEF : E < F)
    (heq : _root_.Ideal.Quotient.mk J.powerSeriesCoeff x =
      _root_.Ideal.Quotient.mk J.powerSeriesCoeff (PowerSeries.X ^ F * h)) :
    PowerSeries.coeff E x ∈ J := by
  have hsub := coeff_sub_mem_of_quotient_eq heq E
  rw [PowerSeries.coeff_X_pow_mul' h F E] at hsub
  split_ifs at hsub with hle
  · omega
  · simpa using hsub

private lemma quotient_pow_add_X_pow_mul {R : Type*} [CommRing R] {I : _root_.Ideal R⟦X⟧}
    (b f : R⟦X⟧) (D m : ℕ) :
    ∃ h : R⟦X⟧, _root_.Ideal.Quotient.mk I ((b + PowerSeries.X ^ D * f) ^ m) =
      _root_.Ideal.Quotient.mk I (b ^ m + PowerSeries.X ^ D * h) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨b ^ m * f + h * b + PowerSeries.X ^ D * h * f, ?_⟩
    rw [pow_succ, map_mul, hh, ← map_mul]
    congr 1
    ring

private lemma quotient_finset_prod_add_X_pow_mul {R : Type*} [CommRing R] {I : _root_.Ideal R⟦X⟧}
    (s : Finset ℕ) (b h : ℕ → R⟦X⟧) (D : ℕ) :
    ∃ H : R⟦X⟧, _root_.Ideal.Quotient.mk I (∏ i ∈ s, (b i + PowerSeries.X ^ D * h i)) =
      _root_.Ideal.Quotient.mk I ((∏ i ∈ s, b i) + PowerSeries.X ^ D * H) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨H, hH⟩ := ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, hH, ← map_mul]
    refine ⟨b a * H + h a * (∏ i ∈ s, b i) + PowerSeries.X ^ D * h a * H, ?_⟩
    congr 1
    ring

private def arnoldTailIdeal {R : Type*} [CommRing R] [DecidableEq R] (a : ℕ → R) :
    _root_.Ideal R where
  carrier :=
    { u | ∃ k N : ℕ, ∀ n ≥ N,
      u * a n ^ k ∈ _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R) }
  zero_mem' := ⟨0, 0, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨k₁, N₁, h₁⟩ ⟨k₂, N₂, h₂⟩
    refine ⟨k₁ + k₂, max N₁ N₂, fun n hn ↦ ?_⟩
    have heq : (u + v) * a n ^ (k₁ + k₂) =
        (u * a n ^ k₁) * a n ^ k₂ + (v * a n ^ k₂) * a n ^ k₁ := by ring
    rw [heq]
    exact _root_.Ideal.add_mem _
      (_root_.Ideal.mul_mem_right _ _ (h₁ n (le_of_max_le_left hn)))
      (_root_.Ideal.mul_mem_right _ _ (h₂ n (le_of_max_le_right hn)))
  smul_mem' := by
    rintro r u ⟨k, N, hN⟩
    refine ⟨k, N, fun n hn ↦ ?_⟩
    rw [smul_eq_mul, mul_assoc]
    exact _root_.Ideal.mul_mem_left _ r (hN n hn)

private lemma arnoldTailIdeal_ne_top {R : Type*} [CommRing R] [DecidableEq R]
    {I : _root_.Ideal R} (hI : ¬ PaperLib.Ideal.IsSFT I) :
    arnoldTailIdeal (arnoldSeq hI) ≠ ⊤ := by
  rw [_root_.Ideal.ne_top_iff_one]
  rintro ⟨k, N, hN⟩
  let m := max N k
  have h1 : arnoldSeq hI m ^ k ∈
      _root_.Ideal.span (((Finset.range m).image (arnoldSeq hI) : Finset R) : Set R) := by
    simpa using hN m (le_max_left N k)
  have hle : k ≤ m + 1 := (le_max_right N k).trans (Nat.le_succ _)
  have hpow : arnoldSeq hI m ^ (m + 1) ∈
      _root_.Ideal.span (((Finset.range m).image (arnoldSeq hI) : Finset R) : Set R) := by
    rw [← Nat.add_sub_cancel' hle, pow_add]
    exact _root_.Ideal.mul_mem_right _ _ h1
  exact arnoldSeq_pow_notMem hI m hpow

private lemma mem_span_range_nat_lt {A : Type*} [CommSemiring A] (f : ℕ → A) {x : A}
    (hx : x ∈ _root_.Ideal.span (Set.range f)) :
    ∃ N : ℕ, x ∈ _root_.Ideal.span (f '' { n | n < N }) := by
  classical
  have hx' : x ∈ _root_.Ideal.span (f '' Set.univ) := by simpa using hx
  obtain ⟨F, hFsub, hFmem⟩ := Submodule.mem_span_finite_of_mem_span hx'
  have hidx : ∀ y ∈ F, ∃ n : ℕ, f n = y := fun y hy ↦ by simpa using hFsub hy
  choose idx hidx using hidx
  refine ⟨F.attach.sup (fun y ↦ idx y.1 y.2) + 1, _root_.Ideal.span_mono (fun y hy ↦ ?_) hFmem⟩
  rw [← hidx y hy]
  exact ⟨idx y hy, Nat.lt_succ_of_le (Finset.le_sup (f := fun z : F ↦ idx z.1 z.2)
    (Finset.mem_attach F ⟨y, hy⟩)), rfl⟩

private lemma coeff_mem_arnoldSpan_eventually {R : Type*} [CommRing R] [DecidableEq R]
    (a : ℕ → R) {x : R⟦X⟧} (hx : x ∈ _root_.Ideal.span (Set.range fun n ↦ PowerSeries.C (a n))) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ E, PowerSeries.coeff E x ∈
      _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R) := by
  obtain ⟨N₁, hxN₁⟩ := mem_span_range_nat_lt (fun n ↦ PowerSeries.C (a n)) hx
  refine ⟨N₁, fun n hn E ↦ ?_⟩
  have hle : _root_.Ideal.span ((fun m ↦ PowerSeries.C (a m)) '' { m | m < N₁ }) ≤
      (_root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R)).powerSeriesCoeff := by
    refine _root_.Ideal.span_le.mpr ?_
    rintro _ ⟨m, hm, rfl⟩
    exact _root_.Ideal.map_powerSeries_C_le_powerSeriesCoeff _ (_root_.Ideal.mem_map_of_mem _
      (_root_.Ideal.subset_span
        (Finset.mem_image_of_mem a (Finset.mem_range.mpr (lt_of_lt_of_le hm hn)))))
  exact hle hxN₁ E

private lemma arnoldSeries_prefix_mem_ker {R : Type*} [CommRing R] [DecidableEq R]
    (r : ℕ) (a : ℕ → R) (n i : ℕ) :
    let J : _root_.Ideal R := _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R)
    _root_.Ideal.Quotient.mk J.powerSeriesCoeff
      (∑ s ∈ Finset.range n, PowerSeries.C (a s) * PowerSeries.X ^ arnoldExp r i s) = 0 := by
  intro J
  rw [_root_.Ideal.Quotient.eq_zero_iff_mem]
  refine J.powerSeriesCoeff.sum_mem fun s hs ↦ J.powerSeriesCoeff.mul_mem_right _ ?_
  exact _root_.Ideal.map_powerSeries_C_le_powerSeriesCoeff J
    (_root_.Ideal.mem_map_of_mem _ (_root_.Ideal.subset_span (Finset.mem_image_of_mem a hs)))

private lemma arnold_lead_coeff_sub_mem {R : Type*} [CommRing R] [DecidableEq R]
    (r k₀ n : ℕ) (a : ℕ → R) (u : R⟦X⟧) (m : ℕ → ℕ)
    (hnK2 : k₀ + ∑ i ∈ Finset.range r, m i + 1 < 2 ^ (n + 1)) :
    let E := k₀ + ∑ i ∈ Finset.range r, m i * arnoldExp r i n
    PowerSeries.coeff E (u * ∏ i ∈ Finset.range r, arnoldSeries r a i ^ m i) -
        PowerSeries.coeff k₀ u * a n ^ (∑ i ∈ Finset.range r, m i) ∈
      _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R) := by
  classical
  let J := _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R)
  let π := _root_.Ideal.Quotient.mk J.powerSeriesCoeff
  let g := arnoldSeries r a
  let E := k₀ + ∑ i ∈ Finset.range r, m i * arnoldExp r i n
  have hE_le : E ≤ (k₀ + ∑ i ∈ Finset.range r, m i) * arnoldExp r (r - 1) n :=
    add_sum_mul_arnoldExp_le r r k₀ n m
  choose f₂ hf₂ using fun i ↦ arnoldSeries_eq_trunc_add_X_pow_mul r a i n
  have hfactor : ∀ i, ∃ H : R⟦X⟧, i ∈ Finset.range r →
      π (g i ^ m i) = π ((PowerSeries.C (a n) * PowerSeries.X ^ arnoldExp r i n) ^ m i +
        PowerSeries.X ^ (E + 1) * H) := by
    intro i
    by_cases hi : i ∈ Finset.range r
    · have hE_lt : E + 1 ≤ arnoldExp r i (n + 1) :=
        hE_le.trans_lt (arnoldExp_top_lt_zero_succ (Finset.mem_range.mp hi)
          (Nat.lt_of_succ_lt hnK2))
      have hpow_split : (PowerSeries.X : R⟦X⟧) ^ arnoldExp r i (n + 1) =
          PowerSeries.X ^ (E + 1) * PowerSeries.X ^ (arnoldExp r i (n + 1) - (E + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hE_lt]
      have hgi_eq : π (g i) = π (PowerSeries.C (a n) * PowerSeries.X ^ arnoldExp r i n +
          PowerSeries.X ^ (E + 1) *
            (PowerSeries.X ^ (arnoldExp r i (n + 1) - (E + 1)) * f₂ i)) := by
        dsimp only [g]
        rw [hf₂ i, π.map_add, π.map_add, arnoldSeries_prefix_mem_ker r a n i, zero_add,
          hpow_split, mul_assoc, ← π.map_add]
      obtain ⟨H, hH⟩ := quotient_pow_add_X_pow_mul (I := J.powerSeriesCoeff)
        (PowerSeries.C (a n) * PowerSeries.X ^ arnoldExp r i n)
        (PowerSeries.X ^ (arnoldExp r i (n + 1) - (E + 1)) * f₂ i) (E + 1) (m i)
      exact ⟨H, fun _ ↦ by rw [map_pow, hgi_eq, ← map_pow, hH]⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose H hH using hfactor
  have hprod_eq : π (∏ i ∈ Finset.range r, g i ^ m i) =
      π (∏ i ∈ Finset.range r,
        ((PowerSeries.C (a n) * PowerSeries.X ^ arnoldExp r i n) ^ m i +
          PowerSeries.X ^ (E + 1) * H i)) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i hi ↦ hH i hi
  obtain ⟨Htot, hHtot⟩ := quotient_finset_prod_add_X_pow_mul (I := J.powerSeriesCoeff)
    (Finset.range r)
    (fun i ↦ (PowerSeries.C (a n) * PowerSeries.X ^ arnoldExp r i n) ^ m i) H (E + 1)
  have htail_prod : (∏ i ∈ Finset.range r,
      ((PowerSeries.C (a n) * PowerSeries.X ^ arnoldExp r i n) : R⟦X⟧) ^ m i) =
      PowerSeries.C (a n ^ ∑ i ∈ Finset.range r, m i) *
        PowerSeries.X ^ ∑ i ∈ Finset.range r, m i * arnoldExp r i n := by
    simp_rw [mul_pow, ← map_pow, ← pow_mul, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_pow_eq_pow_sum, mul_comm (arnoldExp r _ n) (m _)]
  have hquot_full : π (u * ∏ i ∈ Finset.range r, g i ^ m i) =
      π (u * (PowerSeries.C (a n ^ ∑ i ∈ Finset.range r, m i) *
        PowerSeries.X ^ ∑ i ∈ Finset.range r, m i * arnoldExp r i n) +
        PowerSeries.X ^ (E + 1) * (u * Htot)) := by
    rw [map_mul, hprod_eq, hHtot, htail_prod, ← map_mul]
    congr 1
    ring
  have hsub_mem := coeff_sub_mem_of_quotient_eq hquot_full E
  have hcoeff_rhs : PowerSeries.coeff E
      (u * (PowerSeries.C (a n ^ ∑ i ∈ Finset.range r, m i) *
        PowerSeries.X ^ ∑ i ∈ Finset.range r, m i * arnoldExp r i n) +
        PowerSeries.X ^ (E + 1) * (u * Htot)) =
      PowerSeries.coeff k₀ u * a n ^ ∑ i ∈ Finset.range r, m i := by
    rw [map_add, PowerSeries.coeff_X_pow_mul' (u * Htot) (E + 1) E]
    split_ifs with hle
    · omega
    · rw [add_zero, ← mul_assoc,
        show E = k₀ + ∑ i ∈ Finset.range r, m i * arnoldExp r i n from rfl,
        PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mul_C]
  rwa [hcoeff_rhs] at hsub_mem

private lemma arnold_tail_coeff_mem {R : Type*} [CommRing R] [DecidableEq R]
    {r : ℕ} (hr : 0 < r) (k₀ n : ℕ) (a : ℕ → R) (m : ℕ → ℕ) (q : ℕ → R⟦X⟧)
    (hnK2 : k₀ + ∑ i ∈ Finset.range r, m i + 1 < 2 ^ (n + 1)) {j : ℕ} (hjr : j < r) :
    let E := k₀ + ∑ i ∈ Finset.range r, m i * arnoldExp r i n
    PowerSeries.coeff E
        (q j * arnoldSeries r a j ^ (m j + 1) *
          (∏ l ∈ Finset.Ico (j + 1) r, arnoldSeries r a l ^ m l)) ∈
      _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R) := by
  let J := _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R)
  let π := _root_.Ideal.Quotient.mk J.powerSeriesCoeff
  let g := arnoldSeries r a
  let E := k₀ + ∑ i ∈ Finset.range r, m i * arnoldExp r i n
  choose f₁ hf₁ using fun i ↦ arnoldSeries_eq_gLt_add_X_pow_mul r a i n
  have hgi_quot : ∀ i, π (g i) = π (PowerSeries.X ^ arnoldExp r i n * f₁ i) := by
    intro i
    dsimp only [g]
    rw [hf₁ i, map_add, arnoldSeries_prefix_mem_ker r a n i, zero_add]
  let F := (m j + 1) * arnoldExp r j n + ∑ l ∈ Finset.Ico (j + 1) r, m l * arnoldExp r l n
  have hEF : E < F := by
    have hsplit : (∑ i ∈ Finset.range r, m i * arnoldExp r i n) =
        (∑ i ∈ Finset.range j, m i * arnoldExp r i n) + m j * arnoldExp r j n +
          ∑ l ∈ Finset.Ico (j + 1) r, m l * arnoldExp r l n := by
      rw [← Finset.sum_range_add_sum_Ico _ hjr, Finset.sum_range_succ]
    have hlt_j : k₀ + ∑ i ∈ Finset.range j, m i * arnoldExp r i n < arnoldExp r j n := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have hk₀_lt : k₀ < 2 ^ (n + 1) := by omega
        calc
          k₀ < 2 ^ (n + 1) := hk₀_lt
          _ ≤ arnoldExp r 0 n := by
            refine Nat.pow_le_pow_right (by decide) ?_
            have hr1 : 1 ≤ r * (n + 1) ^ 2 := mul_pos hr (by positivity)
            omega
      · have hK_lt : k₀ + ∑ i ∈ Finset.range j, m i < 2 ^ (n + 1) := by
          have hsub : Finset.range j ⊆ Finset.range r := Finset.range_mono hjr.le
          have hsum_le := Finset.sum_le_sum_of_subset (f := m) hsub
          omega
        exact (add_sum_mul_arnoldExp_le r j k₀ n m).trans_lt
          (mul_lt_arnoldExp_of_lt (by omega : j - 1 < j) hK_lt)
    calc
      E = k₀ + ((∑ i ∈ Finset.range j, m i * arnoldExp r i n) + m j * arnoldExp r j n +
          ∑ l ∈ Finset.Ico (j + 1) r, m l * arnoldExp r l n) := by
        dsimp only [E]
        rw [hsplit]
      _ < arnoldExp r j n + m j * arnoldExp r j n +
          ∑ l ∈ Finset.Ico (j + 1) r, m l * arnoldExp r l n := by omega
      _ = F := by
        dsimp only [F]
        ring
  have hquot_X_pow : ∃ H : R⟦X⟧,
      π (q j * g j ^ (m j + 1) * (∏ l ∈ Finset.Ico (j + 1) r, g l ^ m l)) =
        π (PowerSeries.X ^ F * H) := by
    refine ⟨q j * f₁ j ^ (m j + 1) * ∏ l ∈ Finset.Ico (j + 1) r, f₁ l ^ m l, ?_⟩
    rw [map_mul, map_mul, map_pow, hgi_quot j, ← map_pow, map_prod]
    have hprod_f : (∏ l ∈ Finset.Ico (j + 1) r, π (g l ^ m l)) =
        π ((PowerSeries.X ^ ∑ l ∈ Finset.Ico (j + 1) r, m l * arnoldExp r l n) *
          ∏ l ∈ Finset.Ico (j + 1) r, f₁ l ^ m l) := by
      have h1 : (∏ l ∈ Finset.Ico (j + 1) r, π (g l ^ m l)) =
          ∏ l ∈ Finset.Ico (j + 1) r,
            π (PowerSeries.X ^ (m l * arnoldExp r l n) * f₁ l ^ m l) := by
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [map_pow, hgi_quot l, ← map_pow, mul_pow, ← pow_mul, mul_comm (arnoldExp r l n) (m l)]
      rw [h1, ← map_prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_f, ← map_mul, ← map_mul]
    congr 1
    rw [mul_pow, ← pow_mul, mul_comm (arnoldExp r j n) (m j + 1)]
    dsimp only [F]
    rw [pow_add]
    ring
  obtain ⟨H, hH⟩ := hquot_X_pow
  exact coeff_mem_of_quotient_eq_X_pow_mul hEF hH

private lemma disjoint_arnoldSpan_arnoldSubmonoid {R : Type*} [CommRing R] [DecidableEq R]
    {a : ℕ → R} {Q : _root_.Ideal R} (hQ : Q.IsPrime) (hCQ : arnoldTailIdeal a ≤ Q)
    {r : ℕ} (hr : 0 < r) :
    Disjoint
      (_root_.Ideal.span (Set.range fun n ↦ PowerSeries.C (a n)) : Set R⟦X⟧)
      (arnoldSubmonoid (arnoldSeries r a) Q hQ r) := by
  rw [Set.disjoint_left]
  intro x hxA hxM
  let g := arnoldSeries r a
  obtain ⟨u, huQ, m, q, hxeq⟩ := exists_expansion_of_mem_arnoldSubmonoid g Q hQ r hxM
  obtain ⟨k₀, hk₀⟩ := not_forall.mp huQ
  obtain ⟨N₁, hx_mem_J⟩ := coeff_mem_arnoldSpan_eventually a hxA
  let K := k₀ + ∑ i ∈ Finset.range r, m i
  have hk₀_in_Q : PowerSeries.coeff k₀ u ∈ Q := by
    refine hCQ ⟨∑ i ∈ Finset.range r, m i, max N₁ (K + 1), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_of_max_le_left hn
    have hnK : K + 1 ≤ n := le_of_max_le_right hn
    have hnK2 : K + 1 < 2 ^ (n + 1) :=
      lt_of_le_of_lt hnK ((Nat.lt_succ_self n).trans Nat.lt_two_pow_self)
    let J := _root_.Ideal.span (((Finset.range n).image a : Finset R) : Set R)
    let E := k₀ + ∑ i ∈ Finset.range r, m i * arnoldExp r i n
    have hlead_mem := arnold_lead_coeff_sub_mem r k₀ n a u m hnK2
    have htail_mem : ∀ j ∈ Finset.range r,
        PowerSeries.coeff E
          (q j * g j ^ (m j + 1) * (∏ l ∈ Finset.Ico (j + 1) r, g l ^ m l)) ∈ J :=
      fun j hj ↦ arnold_tail_coeff_mem hr k₀ n a m q hnK2 (Finset.mem_range.mp hj)
    have hx_eq := congr_arg (PowerSeries.coeff E) hxeq
    rw [map_sub, map_sum] at hx_eq
    have hlead_only : PowerSeries.coeff E (u * ∏ i ∈ Finset.range r, g i ^ m i) ∈ J := by
      have hadd := J.add_mem (hx_eq ▸ hx_mem_J n hn1 E) (J.sum_mem htail_mem)
      rwa [sub_add_cancel] at hadd
    have hfinal := J.sub_mem hlead_only hlead_mem
    rwa [sub_sub_cancel] at hfinal
  exact hk₀ hk₀_in_Q

/-- **Arnold's SFT Necessity Theorem.** If `R` is a commutative ring that is not an SFT ring, then
`ringKrullDim R⟦X⟧ = ⊤`. -/
theorem ringKrullDim_powerSeries_eq_top_of_not_isSFT {R : Type*} [CommRing R]
    (h : ¬ IsSFT R) :
    ringKrullDim R⟦X⟧ = ⊤ := by
  classical
  -- Step 1: Choose an elementwise-unbounded sequence `a` in a non-SFT ideal and a maximal
  -- ideal `Q` containing `arnoldTailIdeal a`.
  obtain ⟨I, hI⟩ := not_forall.mp (mt (fun hI ↦ ⟨hI⟩) h)
  let a : ℕ → R := arnoldSeq hI
  obtain ⟨Q, hQmax, hCQ⟩ := _root_.Ideal.exists_le_maximal (arnoldTailIdeal a)
    (arnoldTailIdeal_ne_top hI)
  rw [ENat.WithBot.eq_top_iff_forall_ge]
  intro r
  -- Step 2: Handle `r = 0` from nontriviality of `R` (`a 0 ≠ 0`).
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Nontrivial R := ⟨⟨a 0, 0, fun h0 ↦
      arnoldSeq_pow_notMem hI 0 (by simp [a, h0])⟩⟩
    exact ringKrullDim_nonneg_of_nontrivial
  -- Step 3: For `r ≥ 1`, verify `A ∩ M r = ∅` and build a prime chain of length `r` by
  -- descending inductively from `M r` to `M 0`.
  let g : ℕ → R⟦X⟧ := arnoldSeries r a
  let A : _root_.Ideal R⟦X⟧ := _root_.Ideal.span (Set.range fun n ↦ PowerSeries.C (a n))
  let M := arnoldSubmonoid g Q hQmax.isPrime
  have hdisj_r : Disjoint (A : Set R⟦X⟧) (M r) :=
    disjoint_arnoldSpan_arnoldSubmonoid hQmax.isPrime hCQ hr
  have hchain_rec : ∀ k ≤ r, ∃ P : _root_.Ideal R⟦X⟧, ∃ hP : P.IsPrime,
      Disjoint (P : Set R⟦X⟧) (M (r - k)) ∧
      ∃ c : LTSeries (PrimeSpectrum R⟦X⟧), c.length = k ∧ c.last = ⟨P, hP⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨P, hP, _, hPdisj⟩ := _root_.Ideal.exists_le_prime_disjoint (I := A) (M r) hdisj_r
      exact ⟨P, hP, by simpa using hPdisj, RelSeries.singleton _ ⟨P, hP⟩, rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hP, hPdisj, c, hclen, hclast⟩ := ih (Nat.le_of_succ_le hk)
      have hrk : r - (k + 1) + 1 = r - k := by omega
      have hPdisj' : Disjoint (P : Set R⟦X⟧) (M (r - (k + 1) + 1)) := hrk ▸ hPdisj
      have hdisj_step :
          Disjoint ((P ⊔ _root_.Ideal.span {g (r - (k + 1))} : _root_.Ideal R⟦X⟧) : Set R⟦X⟧)
            (M (r - (k + 1))) := by
        rw [Set.disjoint_left]
        rintro x hx ht
        obtain ⟨p, hp, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨q, rfl⟩ := _root_.Ideal.mem_span_singleton.mp hy
        have hmem : p ∈ M (r - (k + 1) + 1) := by
          have heq : p = (p + g (r - (k + 1)) * q) - q * g (r - (k + 1)) := by ring
          rw [heq]
          exact sub_mul_mem_arnoldSubmonoid_succ g Q hQmax.isPrime (r - (k + 1)) ht q
        exact (Set.disjoint_left.mp hPdisj') hp hmem
      obtain ⟨P', hP', hle', hP'disj⟩ :=
        _root_.Ideal.exists_le_prime_disjoint (I := P ⊔ _root_.Ideal.span {g (r - (k + 1))})
          (M (r - (k + 1))) hdisj_step
      have hPP' : P ≤ P' := le_sup_left.trans hle'
      have hgP' : g (r - (k + 1)) ∈ P' :=
        (le_sup_right.trans hle') (_root_.Ideal.subset_span (Set.mem_singleton _))
      have hgP : g (r - (k + 1)) ∉ P := fun hgmem ↦
        (Set.disjoint_left.mp hPdisj') hgmem (g_mem_arnoldSubmonoid_succ g Q hQmax.isPrime _)
      have hPltP' : P < P' := lt_of_le_of_ne hPP' fun heq ↦ hgP (heq ▸ hgP')
      let p' : PrimeSpectrum R⟦X⟧ := ⟨P', hP'⟩
      have hp'gt : c.last < p' := by
        rw [hclast]
        exact hPltP'
      refine ⟨P', hP', hP'disj, c.snoc p' hp'gt, ?_, by simp; rfl⟩
      simp [hclen]
  obtain ⟨_, _, _, c, hclen, _⟩ := hchain_rec r le_rfl
  rw [ringKrullDim, Order.krullDim]
  exact le_iSup_of_le c (by simp [hclen])

/-- If `ringKrullDim R⟦X⟧ < ⊤`, then `R` is an SFT ring. -/
theorem IsSFT.of_ringKrullDim_powerSeries_lt_top {R : Type*} [CommRing R]
    (h : ringKrullDim R⟦X⟧ < ⊤) :
    IsSFT R := by
  by_contra hnot
  exact h.ne (ringKrullDim_powerSeries_eq_top_of_not_isSFT hnot)

/-- If `R` is a nontrivial zero-dimensional commutative ring with `ringKrullDim R⟦X⟧ < ⊤`, then
`ringKrullDim R⟦X⟧ = 1`. -/
theorem ringKrullDim_powerSeries_eq_one_of_krullDimLE_zero_of_lt_top {R : Type*} [CommRing R]
    [Nontrivial R] [_root_.Ring.KrullDimLE 0 R] (h : ringKrullDim R⟦X⟧ < ⊤) :
    ringKrullDim R⟦X⟧ = 1 :=
  let _ : IsSFT R := IsSFT.of_ringKrullDim_powerSeries_lt_top h
  IsSFT.ringKrullDim_powerSeries_eq_one_of_krullDimLE_zero

end Ring

/-! ### 3. Concrete Separating Examples -/

namespace Ring

private lemma isMaximal_of_isPrime_pi_field {ι : Type*} (K : ι → Type*) [∀ i, Field (K i)]
    {P : _root_.Ideal (∀ i, K i)} (hP : P.IsPrime) : P.IsMaximal := by
  classical
  rw [_root_.Ideal.isMaximal_iff]
  refine ⟨hP.one_notMem, fun I f _ hfP hfI ↦ ?_⟩
  let e : ∀ i, K i := fun i ↦ if f i = 0 then 1 else 0
  have hfe : f * e = 0 := by ext i; by_cases hi : f i = 0 <;> simp [e, hi]
  have heP : e ∈ P := (hP.mem_or_mem (hfe ▸ P.zero_mem)).resolve_left hfP
  have h1 : (1 : ∀ i, K i) = (fun i ↦ if f i = 0 then 1 else (f i)⁻¹) * (f + e) := by
    ext i; dsimp [e]; by_cases hi : f i = 0 <;> simp [hi]
  rw [h1]
  exact I.mul_mem_left _ (I.add_mem hfI (‹P ≤ I› heP))

/-- The power series ring over a nonempty finite direct product of fields has Krull dimension
`1`. -/
theorem ringKrullDim_powerSeries_pi_field_eq_one {ι : Type*} [Finite ι] [Nonempty ι]
    (K : ι → Type*) [∀ i, Field (K i)] :
    ringKrullDim (∀ i, K i)⟦X⟧ = 1 := by
  have _ : Nontrivial (∀ i, K i) := Pi.nontrivial_at (Classical.arbitrary ι)
  have _ : _root_.Ring.KrullDimLE 0 (∀ i, K i) :=
    _root_.Ring.krullDimLE_zero_iff.mpr fun _ ↦ isMaximal_of_isPrime_pi_field K
  exact IsSFT.ringKrullDim_powerSeries_eq_one_of_krullDimLE_zero

/-- The quotient `MvPolynomial ℕ K ⧸ Ideal.span (Set.range fun n : ℕ ↦ X n ^ (n + 1))` over a
field `K` is not an SFT ring. -/
theorem not_isSFT_mvPolynomial_quotient (K : Type*) [Field K] :
    ¬ IsSFT (MvPolynomial ℕ K ⧸
      _root_.Ideal.span (Set.range fun n : ℕ ↦
        (MvPolynomial.X n : MvPolynomial ℕ K) ^ (n + 1))) := by
  classical
  let I₀ : _root_.Ideal (MvPolynomial ℕ K) :=
    _root_.Ideal.span (Set.range fun n : ℕ ↦ (MvPolynomial.X n : MvPolynomial ℕ K) ^ (n + 1))
  let R := MvPolynomial ℕ K ⧸ I₀
  let π : MvPolynomial ℕ K →+* R := _root_.Ideal.Quotient.mk I₀
  intro hSFT
  -- Step 1: Assume `I = (x₀, x₁, …)` has SFT witness `(J, e)` with finite generators `F`.
  let I : _root_.Ideal R := _root_.Ideal.span (Set.range fun n : ℕ ↦ π (MvPolynomial.X n))
  obtain ⟨J, ⟨F, hFJ⟩, hJI, e, _, hpow⟩ := PaperLib.Ideal.isSFT_iff.mp (hSFT.isSFT_ideal I)
  have hbound : ∀ g ∈ F, ∃ N : ℕ, g ∈ _root_.Ideal.span
      ((fun n ↦ π (MvPolynomial.X n)) '' { n | n < N }) := fun g hg ↦
    mem_span_range_nat_lt (fun n ↦ π (MvPolynomial.X n)) (hJI (hFJ ▸ _root_.Ideal.subset_span hg))
  choose bound hbound using hbound
  -- Step 2: Map `X m ↦ X` (for `m` above `F`'s variable support and `e`) and `X n ↦ 0` (`n ≠ m`)
  -- into `K[X] / (X ^ (m + 1))`, killing `J` while keeping `X ^ e ≠ 0`.
  let m := max (F.attach.sup fun g ↦ bound g.1 g.2) e
  let Q := Polynomial K ⧸ _root_.Ideal.span ({Polynomial.X ^ (m + 1)} : Set (Polynomial K))
  let qmk : Polynomial K →+* Q := _root_.Ideal.Quotient.mk _
  let φ : MvPolynomial ℕ K →+* Q :=
    MvPolynomial.eval₂Hom (qmk.comp Polynomial.C) (fun n ↦ if n = m then qmk Polynomial.X else 0)
  have hker : I₀ ≤ RingHom.ker φ := by
    refine _root_.Ideal.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, MvPolynomial.eval₂Hom_X']
    split_ifs with hnm
    · subst hnm
      rw [← map_pow, _root_.Ideal.Quotient.eq_zero_iff_mem]
      exact _root_.Ideal.subset_span (Set.mem_singleton _)
    · rw [zero_pow (Nat.succ_ne_zero n)]
  let ψ : R →+* Q := _root_.Ideal.Quotient.lift I₀ φ hker
  have hJ_ker : J ≤ RingHom.ker ψ := by
    rw [← hFJ, _root_.Ideal.span_le]
    intro g hg
    have hsub : _root_.Ideal.span ((fun n ↦ π (MvPolynomial.X n)) '' { n | n < bound g hg }) ≤
        RingHom.ker ψ := by
      refine _root_.Ideal.span_le.mpr ?_
      rintro _ ⟨n, hn, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change φ (MvPolynomial.X n) = 0
      rw [MvPolynomial.eval₂Hom_X']
      have hlt_m : n < m := lt_of_lt_of_le hn ((Finset.le_sup (f := fun z : F ↦ bound z.1 z.2)
        (Finset.mem_attach F ⟨g, hg⟩)).trans (le_max_left _ _))
      split_ifs with heq
      · exact (hlt_m.ne heq).elim
      · rfl
    exact hsub (hbound g hg)
  have hψ0 : ψ (π (MvPolynomial.X m) ^ e) = 0 := hJ_ker (hpow _ (_root_.Ideal.subset_span ⟨m, rfl⟩))
  have hψX : ψ (π (MvPolynomial.X m)) = qmk Polynomial.X := by
    change φ (MvPolynomial.X m) = qmk Polynomial.X
    rw [MvPolynomial.eval₂Hom_X']
    split_ifs with hne
    · rfl
    · exact (hne rfl).elim
  rw [map_pow, hψX, ← map_pow, _root_.Ideal.Quotient.eq_zero_iff_mem,
    _root_.Ideal.mem_span_singleton] at hψ0
  have hle_deg := Polynomial.natDegree_le_of_dvd hψ0 (pow_ne_zero e Polynomial.X_ne_zero)
  simp only [Polynomial.natDegree_X_pow] at hle_deg
  omega

/-- The formal power series ring over
`MvPolynomial ℕ K ⧸ Ideal.span (Set.range fun n : ℕ ↦ MvPolynomial.X n ^ (n + 1))` over a field
`K` has Krull dimension `⊤`. -/
theorem ringKrullDim_powerSeries_mvPolynomial_quotient_eq_top (K : Type*) [Field K] :
    ringKrullDim (MvPolynomial ℕ K ⧸
      _root_.Ideal.span (Set.range fun n : ℕ ↦
        (MvPolynomial.X n : MvPolynomial ℕ K) ^ (n + 1)))⟦X⟧ = ⊤ :=
  ringKrullDim_powerSeries_eq_top_of_not_isSFT (not_isSFT_mvPolynomial_quotient K)

private lemma sq_eq_zero_or_one_mvPolynomial_sq
    (y : MvPolynomial ℕ (ZMod 2) ⧸
      _root_.Ideal.span (Set.range fun n : ℕ ↦ (MvPolynomial.X n : MvPolynomial ℕ (ZMod 2)) ^ 2)) :
    y ^ 2 = 0 ∨ y ^ 2 = 1 := by
  classical
  let I₀ : _root_.Ideal (MvPolynomial ℕ (ZMod 2)) :=
    _root_.Ideal.span (Set.range fun n : ℕ ↦ (MvPolynomial.X n : MvPolynomial ℕ (ZMod 2)) ^ 2)
  have h2 : (2 : MvPolynomial ℕ (ZMod 2) ⧸ I₀) = 0 := by
    change _root_.Ideal.Quotient.mk I₀ 2 = 0
    rw [_root_.Ideal.Quotient.eq_zero_iff_mem]
    have hz : (2 : MvPolynomial ℕ (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial ℕ (ZMod 2)),
        show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [hz]
    exact I₀.zero_mem
  have h11 : (1 : MvPolynomial ℕ (ZMod 2) ⧸ I₀) + 1 = 0 := by
    simpa [one_add_one_eq_two] using h2
  have hadd : ∀ a b : MvPolynomial ℕ (ZMod 2) ⧸ I₀, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
  obtain ⟨f, rfl⟩ := _root_.Ideal.Quotient.mk_surjective y
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hadd]
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp, hq, h11]
  | monomial s c =>
    by_cases hs : s = 0
    · subst hs
      rw [MvPolynomial.monomial_zero']
      fin_cases c
      · left; change _root_.Ideal.Quotient.mk I₀ (MvPolynomial.C 0) ^ 2 = 0; simp
      · right; change _root_.Ideal.Quotient.mk I₀ (MvPolynomial.C 1) ^ 2 = 1; simp
    · obtain ⟨n, hn⟩ := Finsupp.ne_iff.mp hs
      simp only [Finsupp.coe_zero, Pi.zero_apply, ne_eq] at hn
      left
      rw [← map_pow, _root_.Ideal.Quotient.eq_zero_iff_mem]
      have hmul : (MvPolynomial.monomial s c : MvPolynomial ℕ (ZMod 2)) ^ 2 =
          MvPolynomial.monomial (2 • s - Finsupp.single n 2) (c ^ 2) * MvPolynomial.X n ^ 2 := by
        rw [MvPolynomial.X_pow_eq_monomial, sq, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, ← two_smul ℕ s, ← sq,
          tsub_add_cancel_of_le (fun m ↦ by
            by_cases hm : m = n
            · subst hm
              simp only [Finsupp.single_eq_same, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
              omega
            · simp [hm])]
      rw [hmul]
      exact I₀.mul_mem_left _ (_root_.Ideal.subset_span ⟨n, rfl⟩)

/-- The quotient `MvPolynomial ℕ (ZMod 2) ⧸ Ideal.span (Set.range fun n : ℕ ↦ X n ^ 2)` is a
zero-dimensional SFT ring. -/
theorem isSFT_mvPolynomial_sq_quotient :
    IsSFT (MvPolynomial ℕ (ZMod 2) ⧸
      _root_.Ideal.span (Set.range fun n : ℕ ↦
        (MvPolynomial.X n : MvPolynomial ℕ (ZMod 2)) ^ 2)) := by
  refine isSFT_iff.mpr fun I ↦ ?_
  by_cases h0 : ∀ y ∈ I, y ^ 2 = 0
  · exact PaperLib.Ideal.isSFT_iff.mpr ⟨⊥, Submodule.fg_bot, bot_le, 2, by omega, fun y hy ↦ by
      rw [h0 y hy]; exact Submodule.zero_mem ⊥⟩
  · push Not at h0
    obtain ⟨y, hyI, hy0⟩ := h0
    have hy1 : y ^ 2 = 1 := (sq_eq_zero_or_one_mvPolynomial_sq y).resolve_left hy0
    have htop : I = ⊤ := (_root_.Ideal.eq_top_iff_one I).mpr (hy1 ▸ (sq y ▸ I.mul_mem_left y hyI))
    subst htop
    exact PaperLib.Ideal.isSFT_top

/-- The power series ring over
`MvPolynomial ℕ (ZMod 2) ⧸ Ideal.span (Set.range fun n : ℕ ↦ X n ^ 2)` has Krull dimension
`1`. -/
theorem ringKrullDim_powerSeries_mvPolynomial_sq_quotient_eq_one :
    ringKrullDim (MvPolynomial ℕ (ZMod 2) ⧸
      _root_.Ideal.span (Set.range fun n : ℕ ↦
        (MvPolynomial.X n : MvPolynomial ℕ (ZMod 2)) ^ 2))⟦X⟧ = 1 := by
  let I₀ : _root_.Ideal (MvPolynomial ℕ (ZMod 2)) :=
    _root_.Ideal.span (Set.range fun n : ℕ ↦ (MvPolynomial.X n : MvPolynomial ℕ (ZMod 2)) ^ 2)
  let R := MvPolynomial ℕ (ZMod 2) ⧸ I₀
  let φ : MvPolynomial ℕ (ZMod 2) →+* ZMod 2 := MvPolynomial.eval₂Hom (RingHom.id _) (fun _ ↦ 0)
  have hker : I₀ ≤ RingHom.ker φ :=
    _root_.Ideal.span_le.mpr fun _ ⟨n, hn⟩ ↦ by subst hn; simp [φ]
  let ψ : R →+* ZMod 2 := _root_.Ideal.Quotient.lift I₀ φ hker
  have _ : Nontrivial R :=
    ⟨⟨1, 0, fun h ↦ (one_ne_zero (α := ZMod 2)) (by simpa using congr_arg ψ h)⟩⟩
  have hmax : ∀ P : _root_.Ideal R, P.IsPrime → P.IsMaximal := fun P hP ↦ by
    rw [_root_.Ideal.isMaximal_iff]
    refine ⟨hP.one_notMem, fun I y _ hyP hyI ↦ ?_⟩
    have hy0 : y ^ 2 ≠ 0 := fun h0 ↦
      (hP.mem_or_mem (by rw [← sq, h0]; exact P.zero_mem)).elim hyP hyP
    rw [← (sq_eq_zero_or_one_mvPolynomial_sq y).resolve_left hy0, sq]
    exact I.mul_mem_left y hyI
  have _ : _root_.Ring.KrullDimLE 0 R := _root_.Ring.krullDimLE_zero_iff.mpr hmax
  have _ : IsSFT R := isSFT_mvPolynomial_sq_quotient
  exact IsSFT.ringKrullDim_powerSeries_eq_one_of_krullDimLE_zero

end Ring

end PaperLib
