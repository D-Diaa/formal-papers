module

public import PaperLib.Combinatorics.Enumerative.LogConcaveInterop.UltraLogConcave
public import PaperLib.Combinatorics.Enumerative.LogConcaveInterop.ConvolutionStirlingBallot
public import PaperLib.Analysis.Interlacing.EulerianStep
public import PaperLib.Analysis.Interlacing.StrictULC
public import PaperLib.Analysis.Interlacing.PochhammerTransform
public import PaperLib.Combinatorics.Enumerative.EulerianNumber
public import PaperLib.Combinatorics.Enumerative.WeightedLahUnimodal
public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Algebra.LinearRecurrence.BinomialConvolution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Cross-Stack Interoperability Bridges for Log-Concave and Ultra-Log-Concave Sequences

This module connects `Combinatorics.LogConcaveInterop` directly to canonical `PaperLib` and
`TauCeti` carriers across enumerative combinatorics and real-rooted polynomial interlacing:

1. **Eulerian Polynomials and Frobenius's Real-Rootedness Theorem**: bridges `Nat.eulerian`
   (`PaperLib.Combinatorics.Enumerative.EulerianNumber`) with `Nat.eulerianNumber`
   (`PaperLib.Combinatorics.Derangements.Excedance`) and `Polynomial.hirzebruchEulerianPoly`
   (`PaperLib.Combinatorics.Derangements.EulerianSeries`), deducing splitting and
   ultra-log-concavity directly from `Polynomial.hasSimpleNegRoots_hirzebruchEulerianPoly`
   (`PaperLib.Analysis.Interlacing.EulerianStep`) and
   `Polynomial.HasSimpleNegRoots.hasStrictUltraLogConcaveCoeffsAt`
   (`PaperLib.Analysis.Interlacing.StrictULC`).
2. **Canonical Convolution and Stirling/Pochhammer Bridges**: connects `TauCeti.cauchyConv`
   (`PaperLib.Computability.AutomaticSequence.Decimation`), `LinearRecurrence.binomialConv`
   (`PaperLib.Algebra.LinearRecurrence.BinomialConvolution`), `ascPochhammer`
   (`PaperLib.Combinatorics.Enumerative.Stirling`), and `Polynomial.stirlingSecondPoly`
   (`PaperLib.Analysis.Interlacing.PochhammerTransform`) to `IsLogConcaveSeq`,
   `IsUltraLogConcaveSeq`, and `IsUltraLogConcaveInfSeq`.
3. **Symmetric Unimodality Bridges**: connects `Polynomial.IsSymmUnimodal`
   (`PaperLib.Combinatorics.Enumerative.WeightedLahUnimodal`) to `IsUnimodalSeq` with explicit
   mode `d / 2`, instantiating unimodality for `Nat.weightPoly` and `Nat.weightedLah`.
4. **Discriminant and Central Binomial Bridges**: bridges `IsLogConcaveSeq` with
   `logConcaveDiscr` / `natLogConcaveDiscr` (`PaperLib.Combinatorics.Enumerative.LogConcaveSeq`)
   and contrasts Eulerian/Lah log-concavity and unimodality with strict log-convexity of central
   binomial numbers (`PaperLib.Combinatorics.Enumerative.CentralBinomial`).

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

open scoped BigOperators Polynomial

public section

namespace Combinatorics.LogConcaveInterop

/-! ### 1. Eulerian Polynomials and Frobenius's Real-Rootedness Theorem -/

/-- Exact agreement between `Nat.eulerian` (`PaperLib.Combinatorics.Enumerative.EulerianNumber`)
and `Nat.eulerianNumber` (`PaperLib.Combinatorics.Derangements.Excedance`). -/
theorem natEulerian_eq_eulerianNumber (n k : ℕ) :
    Nat.eulerian n k = Nat.eulerianNumber n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · rfl
    · simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.eulerian_succ_succ, Nat.eulerianNumber_succ_succ, ih (k + 1), ih k]

/-- For `1 ≤ n`, the coefficients of `Polynomial.hirzebruchEulerianPoly R n` match
`Nat.eulerian n k` over any semiring `R`. -/
theorem hirzebruchEulerianPoly_coeff_natEulerian {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    (Polynomial.hirzebruchEulerianPoly R n).coeff k = (Nat.eulerian n k : R) := by
  rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos R hn k, natEulerian_eq_eulerianNumber]

/-- **Frobenius's theorem**: for every `n : ℕ`, `Polynomial.hirzebruchEulerianPoly ℝ n` splits
over `ℝ`, and for `1 ≤ n` it has simple strictly negative real roots (deduced directly from
`Polynomial.hasSimpleNegRoots_hirzebruchEulerianPoly`). -/
theorem hirzebruchEulerianPoly_splits (n : ℕ) :
    (Polynomial.hirzebruchEulerianPoly ℝ n).Splits ∧
      (1 ≤ n → (Polynomial.hirzebruchEulerianPoly ℝ n).HasSimpleNegRoots) := by
  refine ⟨?_, fun hn ↦ Polynomial.hasSimpleNegRoots_hirzebruchEulerianPoly hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Polynomial.hirzebruchEulerianPoly_zero]
    exact Polynomial.Splits.zero
  · exact (Polynomial.hasSimpleNegRoots_hirzebruchEulerianPoly hn).splits

/-- Any polynomial `p : ℝ[X]` with simple strictly negative real roots (`p.HasSimpleNegRoots`) and
`p.natDegree ≤ d` has order-`d` ultra-log-concave coefficients `IsUltraLogConcaveSeq d p.coeff`. -/
theorem isUltraLogConcaveSeq_of_hasSimpleNegRoots {p : ℝ[X]} (hp : p.HasSimpleNegRoots)
    {d : ℕ} (hd : p.natDegree ≤ d) :
    IsUltraLogConcaveSeq d p.coeff := by
  have hulc := Polynomial.hasUltraLogConcaveCoeffsAt_iff.mp
    (hp.isNonposRealRooted.hasUltraLogConcaveCoeffsAt hd)
  refine isUltraLogConcaveSeq_iff_fin.mpr
    ⟨fun k ↦ by
      by_cases hk : k ≤ p.natDegree
      · exact le_of_lt (hp.coeff_pos hk)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)],
      fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      hulc.2.2.1, hulc.2.2.2⟩

/-- The `n`-th Eulerian row `k ↦ (Nat.eulerianNumber n k : R)` is ultra-log-concave of order `n`
over any strictly ordered commutative semiring `R`. -/
theorem isUltraLogConcaveSeq_eulerianNumber {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    IsUltraLogConcaveSeq n (fun k ↦ (Nat.eulerianNumber n k : R)) := by
  have hreal : IsUltraLogConcaveSeq n (fun k ↦ (Nat.eulerianNumber n k : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine isUltraLogConcaveSeq_iff.mpr
        ⟨fun _ ↦ Nat.cast_nonneg _, fun k hk ↦ by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simp,
          hasNoInternalZerosSeq_iff.mpr fun i j k hij hjk hi hk ↦ by
            rcases k with _ | k
            · rwa [show j = 0 by omega]
            · simp at hk,
          fun k hk ↦ by omega⟩
    · have hp := Polynomial.hasSimpleNegRoots_hirzebruchEulerianPoly hn
      have hdeg : (Polynomial.hirzebruchEulerianPoly ℝ n).natDegree ≤ n :=
        le_trans (Polynomial.natDegree_hirzebruchEulerianPoly_le ℝ n) (Nat.sub_le n 1)
      have hulc := isUltraLogConcaveSeq_of_hasSimpleNegRoots hp hdeg
      rwa [show (Polynomial.hirzebruchEulerianPoly ℝ n).coeff =
          fun k ↦ (Nat.eulerianNumber n k : ℝ) from
        funext (Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ hn)] at hulc
  exact (isUltraLogConcaveSeq_natCast_iff (R := R) n (Nat.eulerianNumber n)).mpr
    ((isUltraLogConcaveSeq_natCast_iff (R := ℝ) n (Nat.eulerianNumber n)).mp hreal)

/-- The `n`-th Eulerian row `k ↦ (Nat.eulerian n k : R)` is ultra-log-concave of order `n` over
any strictly ordered commutative semiring `R`. -/
theorem isUltraLogConcaveSeq_eulerian {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    IsUltraLogConcaveSeq n (fun k ↦ (Nat.eulerian n k : R)) := by
  simpa only [natEulerian_eq_eulerianNumber] using isUltraLogConcaveSeq_eulerianNumber (R := R) n

/-- Every Eulerian row `k ↦ (Nat.eulerian n k : R)` is log-concave, has no internal zeros, is
unimodal on `ℕ`, and has at most two global maximizers which must be equal or adjacent. -/
theorem isLogConcaveSeq_eulerian_unimodal {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    IsLogConcaveSeq (fun k ↦ (Nat.eulerian n k : R)) ∧
      HasNoInternalZerosSeq (fun k ↦ (Nat.eulerian n k : R)) ∧
      IsUnimodalSeq (fun k ↦ (Nat.eulerian n k : R)) ∧
      ∀ {m₁ m₂ : ℕ}, (∀ k, (Nat.eulerian n k : R) ≤ Nat.eulerian n m₁) →
        (∀ k, (Nat.eulerian n k : R) ≤ Nat.eulerian n m₂) →
        m₁ = m₂ ∨ m₁ + 1 = m₂ ∨ m₂ + 1 = m₁ := by
  have hulc := isUltraLogConcaveSeq_eulerian (R := R) n
  have ⟨hlc, hnoz⟩ := ultraLogConcave_implies_logConcave_noInternalZeros hulc
  have hpos : ∃ k : ℕ, (0 : R) < Nat.eulerian n k :=
    ⟨0, Nat.cast_pos.mpr (by rcases n with _ | n <;> simp)⟩
  have ⟨huni, hadj⟩ := hulc.isUnimodalSeq_and_modes_adjacent hpos
  exact ⟨hlc, hnoz, huni, hadj⟩

/-! ### 2. Canonical Upstream Convolution and Stirling/Pochhammer Bridges -/

/-- Exact definitional bridge between canonical `TauCeti.cauchyConv`
(`PaperLib.Computability.AutomaticSequence.Decimation`) and `cauchyConvolution`. -/
theorem tauCeti_cauchyConv_eq_cauchyConvolution {R : Type*} [AddCommMonoid R] [Mul R]
    (a b : ℕ → R) :
    TauCeti.cauchyConv a b = cauchyConvolution a b := by
  funext n
  rw [TauCeti.cauchyConv_def, cauchyConvolution_apply]

/-- **Hoggar–Cauchy–Binet convolution theorem** stated directly on canonical `TauCeti.cauchyConv`
over any strictly ordered commutative ring. -/
theorem tauCeti_cauchyConv_preserves_logConcaveSeq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : ℕ → R} (ha : IsLogConcaveSeq a)
    (ha_noz : HasNoInternalZerosSeq a) (hb : IsLogConcaveSeq b)
    (hb_noz : HasNoInternalZerosSeq b) :
    IsLogConcaveSeq (TauCeti.cauchyConv a b) ∧ HasNoInternalZerosSeq (TauCeti.cauchyConv a b) := by
  rw [tauCeti_cauchyConv_eq_cauchyConvolution]
  exact cauchyConvolution_preserves_logConcaveSeq ha ha_noz hb hb_noz

/-- `ℕ`-valued Hoggar–Cauchy–Binet closure directly on canonical `TauCeti.cauchyConv`. -/
theorem tauCeti_cauchyConv_preserves_logConcaveSeq_nat {a b : ℕ → ℕ} (ha : IsLogConcaveSeq a)
    (ha_noz : HasNoInternalZerosSeq a) (hb : IsLogConcaveSeq b)
    (hb_noz : HasNoInternalZerosSeq b) :
    IsLogConcaveSeq (TauCeti.cauchyConv a b) ∧ HasNoInternalZerosSeq (TauCeti.cauchyConv a b) := by
  rw [tauCeti_cauchyConv_eq_cauchyConvolution]
  exact cauchyConvolution_preserves_logConcaveSeq_nat ha ha_noz hb hb_noz

/-- Closure of `ULC(∞)` sequences directly under canonical `TauCeti.cauchyConv`. -/
theorem tauCeti_cauchyConv_preserves_ultraLogConcaveInf {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : ℕ → R} (ha : IsUltraLogConcaveInfSeq a)
    (hb : IsUltraLogConcaveInfSeq b) :
    IsUltraLogConcaveInfSeq (TauCeti.cauchyConv a b) := by
  rw [tauCeti_cauchyConv_eq_cauchyConvolution]
  exact cauchyConvolution_preserves_ultraLogConcaveInf ha hb

/-- Linear-factor Cauchy convolution closure directly on canonical `TauCeti.cauchyConv`. -/
theorem tauCeti_cauchyConv_ultraLogConcave_linear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq m a) {u v : R}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsUltraLogConcaveSeq (m + 1)
      (TauCeti.cauchyConv a (fun k ↦ if k = 0 then v else if k = 1 then u else 0)) := by
  rw [tauCeti_cauchyConv_eq_cauchyConvolution]
  exact cauchyConvolution_ultraLogConcave_linear ha hu hv

/-- Binomial-row Cauchy convolution closure directly on canonical `TauCeti.cauchyConv`. -/
theorem tauCeti_cauchyConv_ultraLogConcave_choose {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} (n : ℕ) {a : ℕ → R} (ha : IsUltraLogConcaveSeq m a) :
    IsUltraLogConcaveSeq (m + n) (TauCeti.cauchyConv a (fun k ↦ (n.choose k : R))) := by
  rw [tauCeti_cauchyConv_eq_cauchyConvolution]
  exact cauchyConvolution_ultraLogConcave_choose n ha

/-- Exact bridge equating canonical `LinearRecurrence.binomialConv`
(`PaperLib.Algebra.LinearRecurrence.BinomialConvolution`) and `binomialConvolution`. -/
theorem linearRecurrence_binomialConv_eq_binomialConvolution {R : Type*} [CommSemiring R]
    (a b : ℕ → R) :
    LinearRecurrence.binomialConv a b = binomialConvolution a b := by
  funext n
  rw [LinearRecurrence.binomialConv_apply, binomialConvolution_apply]

/-- **Walkup's binomial convolution theorem** stated directly on canonical
`LinearRecurrence.binomialConv`. -/
theorem linearRecurrence_binomialConv_preserves_logConcaveSeq {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {a b : ℕ → R} (ha : IsLogConcaveSeq a)
    (ha_noz : HasNoInternalZerosSeq a) (hb : IsLogConcaveSeq b)
    (hb_noz : HasNoInternalZerosSeq b) :
    IsLogConcaveSeq (LinearRecurrence.binomialConv a b) ∧
      HasNoInternalZerosSeq (LinearRecurrence.binomialConv a b) := by
  rw [linearRecurrence_binomialConv_eq_binomialConvolution]
  exact binomialConvolution_preserves_logConcaveSeq ha ha_noz hb hb_noz

/-- Binomial convolution of finite-order ultra-log-concave sequences directly on canonical
`LinearRecurrence.binomialConv`. -/
theorem linearRecurrence_binomialConv_ultraLogConcave_unimodal {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {m n : ℕ} {a b : ℕ → R}
    (ha : IsUltraLogConcaveSeq m a) (hb : IsUltraLogConcaveSeq n b) :
    IsLogConcaveSeq (LinearRecurrence.binomialConv a b) ∧
      HasNoInternalZerosSeq (LinearRecurrence.binomialConv a b) ∧
      IsUnimodalSeq (LinearRecurrence.binomialConv a b) := by
  rw [linearRecurrence_binomialConv_eq_binomialConvolution]
  exact binomialConvolution_ultraLogConcave_logConcave_unimodal ha hb

/-- Exact polynomial bridge equating `stirlingFirstPoly n` with `ascPochhammer ℝ n` (via
`PaperLib.Combinatorics.Enumerative.Stirling.coeff_ascPochhammer`). -/
theorem stirlingFirstPoly_eq_ascPochhammer (n : ℕ) :
    stirlingFirstPoly n = ascPochhammer ℝ n := by
  ext k
  rw [coeff_stirlingFirstPoly, coeff_ascPochhammer]

/-- Splitting of `ascPochhammer ℝ n` over `ℝ`. -/
theorem ascPochhammer_splits_real (n : ℕ) : (ascPochhammer ℝ n).Splits := by
  rw [← stirlingFirstPoly_eq_ascPochhammer]
  exact stirlingFirstPoly_splits n

/-- Exact polynomial bridge equating `stirlingSecondPoly n` with canonical
`Polynomial.stirlingSecondPoly ℝ n` (`PaperLib.Analysis.Interlacing.PochhammerTransform`). -/
theorem stirlingSecondPoly_eq_canonical (n : ℕ) :
    stirlingSecondPoly n = Polynomial.stirlingSecondPoly ℝ n := by
  ext k
  rw [coeff_stirlingSecondPoly, Polynomial.coeff_stirlingSecondPoly]

/-- Splitting of `Polynomial.stirlingSecondPoly ℝ n` over `ℝ` deduced directly from Brenti's
falling-factorial theorem `Polynomial.splitsNonpos_descToMonomial`
(`PaperLib.Analysis.Interlacing.PochhammerTransform`). -/
theorem canonical_stirlingSecondPoly_splits (n : ℕ) :
    (Polynomial.stirlingSecondPoly ℝ n).Splits := by
  have hsn : (Polynomial.descToMonomial (Polynomial.X ^ n)).SplitsNonpos :=
    Polynomial.splitsNonpos_descToMonomial (Polynomial.splitsNonpos_X_pow n)
  rw [Polynomial.descToMonomial_def, Polynomial.basisTransform_X_pow] at hsn
  exact (Polynomial.splitsNonpos_iff _).mp hsn |>.1

/-! ### 3. Symmetric Unimodality and Weighted Lah Bridges -/

/-- Any symmetrically unimodal polynomial `p : ℕ[X]` (`p.IsSymmUnimodal d`) induces a unimodal
sequence `k ↦ (p.coeff k : R)` on `ℕ` with explicit mode `d / 2` over any strictly ordered
semiring `R`. -/
theorem isUnimodalSeq_of_isSymmUnimodal {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {p : ℕ[X]} (hp : p.IsSymmUnimodal d) :
    IsModeSeq (fun k : ℕ ↦ (p.coeff k : R)) (d / 2) ∧
      IsUnimodalSeq (fun k : ℕ ↦ (p.coeff k : R)) := by
  have hmode : IsModeSeq (fun k : ℕ ↦ (p.coeff k : R)) (d / 2) := by
    rw [isModeSeq_iff_adjacent]
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · exact Nat.cast_le.mpr (hp.coeff_le_of_le (Nat.le_succ i) hi)
    · by_cases hjd : j + 1 ≤ d
      · by_cases hodd : 2 * j < d
        · have hsub : d - j = j + 1 := by omega
          have hsym := hp.coeff_sub (by omega : j ≤ d)
          rw [hsub] at hsym
          rw [hsym]
        · have hsym1 := hp.coeff_sub (by omega : j ≤ d)
          have hsym2 := hp.coeff_sub hjd
          have hle := hp.coeff_le_of_le (by omega : d - (j + 1) ≤ d - j)
            (by omega : d - j ≤ d / 2)
          exact Nat.cast_le.mpr (by rw [hsym1, hsym2]; exact hle)
      · rw [hp.coeff_eq_zero (by omega : d < j + 1), Nat.cast_zero]
        exact Nat.cast_nonneg _
  exact ⟨hmode, isUnimodalSeq_iff.mpr ⟨d / 2, hmode⟩⟩

/-- For any finite linear order `α` and `m ≤ Fintype.card α`, the coefficient sequence of
`Nat.weightPoly α m` is unimodal on `ℕ` with mode `(Fintype.card α - m) / 2`. -/
theorem isUnimodalSeq_weightPoly {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] (α : Type*) [Fintype α] [LinearOrder α] {m : ℕ}
    (hm : m ≤ Fintype.card α) :
    IsModeSeq (fun k : ℕ ↦ ((Nat.weightPoly α m).coeff k : R)) ((Fintype.card α - m) / 2) ∧
      IsUnimodalSeq (fun k : ℕ ↦ ((Nat.weightPoly α m).coeff k : R)) :=
  isUnimodalSeq_of_isSymmUnimodal (Nat.isSymmUnimodal_weightPoly α hm)

/-- For `m ≤ n`, the weighted Lah row `l ↦ (Nat.weightedLah l n m : R)` is unimodal on `ℕ` with
mode `(n - m) / 2` over any strictly ordered semiring `R`. -/
theorem isUnimodalSeq_weightedLah {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {n m : ℕ} (hmn : m ≤ n) :
    IsModeSeq (fun l : ℕ ↦ (Nat.weightedLah l n m : R)) ((n - m) / 2) ∧
      IsUnimodalSeq (fun l : ℕ ↦ (Nat.weightedLah l n m : R)) := by
  have hwp := (isUnimodalSeq_weightPoly (R := R) (Fin n) (by simpa using hmn)).1
  simp only [Fintype.card_fin] at hwp
  have heq : (fun l : ℕ ↦ ((Nat.weightPoly (Fin n) m).coeff l : R)) =
      (fun l : ℕ ↦ (Nat.weightedLah l n m : R)) := by
    funext l
    rw [Nat.coeff_weightPoly, ← Nat.weightedLah_def]
  rw [heq] at hwp
  exact ⟨hwp, isUnimodalSeq_iff.mpr ⟨(n - m) / 2, hwp⟩⟩

/-! ### 4. Discriminant and Central Binomial Bridges -/

/-- Discriminant equivalence for `IsLogConcaveSeq` over a linearly ordered commutative ring `R`:
`IsLogConcaveSeq a` iff `a` is nonnegative and `_root_.logConcaveDiscr a n ≥ 0` for all `n`. -/
theorem isLogConcaveSeq_iff_logConcaveDiscr_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (a : ℕ → R) :
    IsLogConcaveSeq a ↔ (∀ k : ℕ, 0 ≤ a k) ∧ ∀ n : ℕ, 0 ≤ _root_.logConcaveDiscr a n := by
  rw [isLogConcaveSeq_iff_nonneg_and_root, _root_.isLogConcaveSeq_iff_logConcaveDiscr_nonneg]

/-- Natural-number discriminant equivalence for `IsLogConcaveSeq`:
for `a : ℕ → ℕ`, `IsLogConcaveSeq a ↔ ∀ n : ℕ, 0 ≤ _root_.natLogConcaveDiscr a n`. -/
theorem isLogConcaveSeq_iff_natLogConcaveDiscr_nonneg (a : ℕ → ℕ) :
    IsLogConcaveSeq a ↔ ∀ n : ℕ, 0 ≤ _root_.natLogConcaveDiscr a n := by
  rw [isLogConcaveSeq_iff_nonneg_and_root, _root_.isLogConcaveSeq_iff_natLogConcaveDiscr_nonneg]
  simp

/-- Strict positivity of `natLogConcaveDiscr` at positive interior entries of an order-`d`
ultra-log-concave sequence in `ℕ`. -/
theorem IsUltraLogConcaveSeq.natLogConcaveDiscr_pos {d : ℕ} {a : ℕ → ℕ}
    (ha : IsUltraLogConcaveSeq d a) {k : ℕ} (hpos : 0 < a (k + 1)) :
    0 < _root_.natLogConcaveDiscr a (k + 1) := by
  rw [_root_.natLogConcaveDiscr_pos_iff, _root_.isStrictLogConcaveAt_succ_iff]
  exact ha.strictLogConcave_of_pos hpos

/-- Central binomial numbers `n ↦ n.centralBinom` are strictly log-convex at every `n ≥ 1`
and fail log-concavity over every strictly ordered commutative semiring `R`. -/
theorem isLogConvexAt_centralBinom {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] :
    (∀ {n : ℕ}, 1 ≤ n → _root_.IsStrictLogConvexAt Nat.centralBinom n) ∧
      ¬ IsLogConcaveSeq (fun n : ℕ ↦ (n.centralBinom : R)) := by
  have hconv : ∀ {n : ℕ}, 1 ≤ n → _root_.IsStrictLogConvexAt Nat.centralBinom n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [_root_.isStrictLogConvexAt_succ_iff, Nat.centralBinom_eq_two_mul_choose,
      Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    have hsucc : ∀ k : ℕ, (k + 1) * (2 * (k + 1)).choose (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := fun k ↦ by
      have h1 := (Nat.add_one_mul_choose_eq (2 * k + 1) k).symm
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        ← Nat.choose_symm (by omega : k ≤ 2 * k + 1),
        show 2 * k + 1 - k = k + 1 by omega] at h1
      have h2 := (Nat.add_one_mul_choose_eq (2 * k) k).symm
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      nlinarith
    have h1 := hsucc m
    have h2 := hsucc (m + 1)
    set c0 := (2 * m).choose m
    set c1 := (2 * (m + 1)).choose (m + 1)
    set c2 := (2 * (m + 2)).choose (m + 2)
    have hc1_pos : 0 < c1 := Nat.choose_pos (by omega)
    have hlt_main : (2 * m + 1) * (m + 2) * c1 ^ 2 < (m + 1) * (2 * m + 3) * c1 ^ 2 :=
      Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos hc1_pos 2)
    have hprod_eq : 2 * ((2 * m + 1) * (m + 2) * (c0 * c2)) =
        2 * ((m + 1) * (2 * m + 3) * c1 ^ 2) := by
      calc
        2 * ((2 * m + 1) * (m + 2) * (c0 * c2))
            = (2 * (2 * m + 1) * c0) * ((m + 2) * c2) := by ring
        _ = ((m + 1) * c1) * (2 * (2 * (m + 1) + 1) * c1) := by
            rw [← h1, show m + 2 = (m + 1) + 1 by omega, h2]
        _ = 2 * ((m + 1) * (2 * m + 3) * c1 ^ 2) := by ring
    have hle_prod : (m + 1) * (2 * m + 3) * c1 ^ 2 ≤ (2 * m + 1) * (m + 2) * (c0 * c2) := by
      omega
    have hmul : ((2 * m + 1) * (m + 2)) * c1 ^ 2 < ((2 * m + 1) * (m + 2)) * (c0 * c2) :=
      lt_of_lt_of_le hlt_main hle_prod
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨hconv, fun hlc ↦ ?_⟩
  have hnat : IsLogConcaveSeq Nat.centralBinom :=
    (isLogConcaveSeq_natCast_iff (R := R) Nat.centralBinom).mp hlc
  have h0 := hnat.sq_ge 0
  have h1 := (_root_.isStrictLogConvexAt_succ_iff.mp (hconv (n := 1) le_rfl))
  omega

/-- Unified bridge combining Eulerian ultra-log-concavity and adjacent modes, weighted Lah
unimodality, and central binomial log-convexity contrast. -/
theorem eulerian_lah_centralBinom_bridges {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n m : ℕ) (hmn : m ≤ n) :
    (IsUltraLogConcaveSeq n (fun k ↦ (Nat.eulerian n k : R)) ∧
      IsLogConcaveSeq (fun k ↦ (Nat.eulerian n k : R)) ∧
      IsUnimodalSeq (fun k ↦ (Nat.eulerian n k : R))) ∧
    IsUnimodalSeq (fun l : ℕ ↦ (Nat.weightedLah l n m : R)) ∧
    ¬ IsLogConcaveSeq (fun k : ℕ ↦ (k.centralBinom : R)) :=
  let he := isLogConcaveSeq_eulerian_unimodal (R := R) n
  ⟨⟨isUltraLogConcaveSeq_eulerian n, he.1, he.2.2.1⟩,
    (isUnimodalSeq_weightedLah (R := R) hmn).2,
    (isLogConvexAt_centralBinom (R := R)).2⟩

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity and sharpness witnesses for canonical `TauCeti.cauchyConv`,
`LinearRecurrence.binomialConv`, Eulerian rows (`n = 4` has adjacent modes `1` and `2` with value
`11`), weighted Lah unimodality (`n = 4, m = 1` has mode `1`), and central binomial strict
log-convexity at `n = 1` (`2^2 < 1 * 6`). -/
theorem exists_nontrivial_logConcaveBridges_witnesses :
    (IsUltraLogConcaveSeq 4 (fun k ↦ (Nat.eulerian 4 k : ℤ)) ∧
      IsModeSeq (fun k ↦ (Nat.eulerian 4 k : ℤ)) 1 ∧
      IsModeSeq (fun k ↦ (Nat.eulerian 4 k : ℤ)) 2) ∧
    IsModeSeq (fun l : ℕ ↦ (Nat.weightedLah l 4 1 : ℤ)) 1 ∧
    (_root_.IsStrictLogConvexAt Nat.centralBinom 1 ∧
      ¬ IsLogConcaveSeq (fun k : ℕ ↦ (k.centralBinom : ℤ))) ∧
    (IsLogConcaveSeq (TauCeti.cauchyConv
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0)
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0)) ∧
      IsLogConcaveSeq (LinearRecurrence.binomialConv
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0)
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0))) := by
  have he4 : ∀ k : ℕ, Nat.eulerian 4 k =
      if k = 0 then 1 else if k = 1 then 11 else if k = 2 then 11 else if k = 3 then 1 else 0 := by
    intro k
    have he1 : ∀ j : ℕ, Nat.eulerian 1 j = if j = 0 then 1 else 0 := fun j ↦ by
      rcases j with _ | j
      · simp
      · rw [Nat.eulerian_eq_zero_of_ge (by omega : 0 < 1) (by omega : 1 ≤ j + 1)]
        simp
    have he2 : ∀ j : ℕ, Nat.eulerian 2 j = if j = 0 then 1 else if j = 1 then 1 else 0 := fun j ↦ by
      rcases j with _ | _ | j
      · simp
      · simp [Nat.eulerian_succ_succ]
      · rw [Nat.eulerian_eq_zero_of_ge (by omega : 0 < 2) (by omega : 2 ≤ j + 2)]
        simp
    have he3 : ∀ j : ℕ, Nat.eulerian 3 j =
        if j = 0 then 1 else if j = 1 then 4 else if j = 2 then 1 else 0 := fun j ↦ by
      rcases j with _ | _ | _ | j
      · simp
      · simp [Nat.eulerian_succ_succ, he2]
      · simp [Nat.eulerian_succ_succ]
      · rw [Nat.eulerian_eq_zero_of_ge (by omega : 0 < 3) (by omega : 3 ≤ j + 3)]
        simp
    rcases k with _ | _ | _ | _ | k
    · simp
    · simp [Nat.eulerian_succ_succ, he3]
    · simp [Nat.eulerian_succ_succ]
    · simp [Nat.eulerian_succ_succ]
    · rw [Nat.eulerian_eq_zero_of_ge (by omega : 0 < 4) (by omega : 4 ≤ k + 4)]
      simp
  have h11 : IsLogConcaveSeq (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0) ∧
      HasNoInternalZerosSeq (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0) :=
    ⟨isLogConcaveSeq_iff.mpr ⟨fun k ↦ by split_ifs <;> norm_num, fun k ↦ by
        rcases k with _ | k <;> simp⟩,
      hasNoInternalZerosSeq_iff.mpr fun _ _ _ _ _ hi hk ↦ by
        split_ifs at hi hk ⊢ <;> omega⟩
  refine ⟨⟨isUltraLogConcaveSeq_eulerian 4, isModeSeq_iff_adjacent.mpr ⟨?_, ?_⟩,
      isModeSeq_iff_adjacent.mpr ⟨?_, ?_⟩⟩,
    (isUnimodalSeq_weightedLah (R := ℤ) (by omega : 1 ≤ 4)).1,
    ⟨(isLogConvexAt_centralBinom (R := ℤ)).1 le_rfl, (isLogConvexAt_centralBinom (R := ℤ)).2⟩,
    (tauCeti_cauchyConv_preserves_logConcaveSeq h11.1 h11.2 h11.1 h11.2).1,
    (linearRecurrence_binomialConv_preserves_logConcaveSeq h11.1 h11.2 h11.1 h11.2).1⟩
  · intro i hi
    rcases i with _ | i
    · rw [he4 0, he4 1]
      norm_num
    · omega
  · intro j hj
    rcases j with _ | _ | _ | _ | j
    · omega
    · rw [he4 2, he4 1]
      norm_num
    · rw [he4 3, he4 2]
      norm_num
    · rw [he4 4, he4 3]
      norm_num
    · rw [he4 (j + 5), he4 (j + 4)]
      simp
  · intro i hi
    rcases i with _ | _ | i
    · rw [he4 0, he4 1]
      norm_num
    · rw [he4 1, he4 2]
      norm_num
    · omega
  · intro j hj
    rcases j with _ | _ | _ | _ | j
    · omega
    · omega
    · rw [he4 3, he4 2]
      norm_num
    · rw [he4 4, he4 3]
      norm_num
    · rw [he4 (j + 5), he4 (j + 4)]
      simp

end Combinatorics.LogConcaveInterop
