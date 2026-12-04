module
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.NumberTheory.NumberField.SiegelsLemma
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.Valuation.Polynomial
/-!
# Ultrametric Power-Series Factorization, Deep-Disc Exp/Log, and `p`-Adic Six Exponentials
Establishes ultrametric Schwarz zero factorization (`norm_tsum_mul_pow_le_of_finset_eq_zero`),
small-ball nonvanishing (`exists_norm_le_tsum_mul_pow_ne_zero`), deep-disc `p`-adic `exp`/`log`
identities, the `p`-adic Liouville inequality, and `padic_six_exponentials`.
-/
public section
open Filter IsDedekindDomain
open scoped IntermediateField NNReal NumberField Topology
namespace PaperLib.GaloisRepresentation.ModularNewform.PadicSixExponentials
private theorem summable_mul_pow_of_tendsto {F : Type*} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] {c : ℕ → F} {r : ℝ} (htend : Tendsto (fun n ↦ ‖c n‖ * r ^ n) atTop (𝓝 0)) {z :
    F} (hz : ‖z‖ ≤ r) : Summable (fun n : ℕ ↦ c n * z ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_nonneg (c n))
private noncomputable def divSubSeries {F : Type*} [NormedField F] (c : ℕ → F) (w : F) (k : ℕ) : F
    := ∑' m : ℕ, c (k + 1 + m) * w ^ m
private theorem summable_divSubSeries_term {F : Type*} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] {c : ℕ → F} {r : ℝ} (hr : 0 < r) (htend : Tendsto (fun n ↦ ‖c n‖ * r ^ n)
    atTop (𝓝 0)) {w : F} (hw : ‖w‖ ≤ r) (k : ℕ) : Summable (fun m : ℕ ↦ c (k + 1 + m) * w ^ m) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  have hshift : Tendsto (fun m ↦ ‖c (k + 1 + m)‖ * r ^ (k + 1 + m)) atTop (𝓝 0) :=
    (htend.comp (tendsto_add_atTop_nat (k + 1))).congr fun _ ↦ by simp [add_comm]
  have hmul : Tendsto (fun m ↦ (‖c (k + 1 + m)‖ * r ^ (k + 1 + m)) * (r ^ (k + 1))⁻¹)
      atTop (𝓝 0) := by simpa only [zero_mul] using hshift.mul_const (r ^ (k + 1))⁻¹
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmul
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw m) (norm_nonneg _)).trans
    (le_of_eq ?_)
  rw [pow_add]
  field_simp [hr.ne']
private theorem norm_divSubSeries_mul_pow_le {F : Type*} [NormedField F] [IsUltrametricDist F] {c :
    ℕ → F} {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M) (hM : ∀ n, ‖c n‖ * r ^ n ≤ M) {w : F} (hw : ‖w‖ ≤ r)
    (k : ℕ) : ‖divSubSeries c w k‖ * r ^ k ≤ M / r := by
  have hbound : ‖divSubSeries c w k‖ ≤ M / r ^ (k + 1) := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m ↦ ?_
    rw [norm_mul, norm_pow, le_div_iff₀ (pow_pos hr (k + 1))]
    calc ‖c (k + 1 + m)‖ * ‖w‖ ^ m * r ^ (k + 1)
      _ ≤ ‖c (k + 1 + m)‖ * r ^ m * r ^ (k + 1) := by gcongr
      _ = ‖c (k + 1 + m)‖ * r ^ (k + 1 + m) := by rw [mul_assoc, ← pow_add, add_comm]
      _ ≤ M := hM (k + 1 + m)
  refine (mul_le_mul_of_nonneg_right hbound (pow_nonneg hr.le k)).trans_eq ?_
  rw [pow_succ', div_mul_eq_mul_div, mul_div_mul_right M r (pow_ne_zero k hr.ne')]
private theorem tendsto_norm_divSubSeries_mul_pow {F : Type*} [NormedField F] [IsUltrametricDist F]
    {c : ℕ → F} {r : ℝ} (hr : 0 < r) (htend : Tendsto (fun n ↦ ‖c n‖ * r ^ n) atTop (𝓝 0)) {w : F}
    (hw : ‖w‖ ≤ r) : Tendsto (fun k ↦ ‖divSubSeries c w k‖ * r ^ k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend ((ε / 2) * r) (mul_pos (half_pos hε) hr)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le k))]
  have hbound : ‖divSubSeries c w k‖ ≤ (ε / 2) / r ^ k := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m ↦ ?_
    rw [norm_mul, norm_pow, le_div_iff₀ (pow_pos hr k)]
    have hcm := hN (k + 1 + m) (by omega)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))] at hcm
    refine le_of_mul_le_mul_right ?_ hr
    calc ‖c (k + 1 + m)‖ * ‖w‖ ^ m * r ^ k * r ≤ ‖c (k + 1 + m)‖ * r ^ m * r ^ k * r := by gcongr
      _ = ‖c (k + 1 + m)‖ * r ^ (k + 1 + m) := by
        rw [mul_assoc (‖c (k + 1 + m)‖), ← pow_add, mul_assoc (‖c (k + 1 + m)‖), ← pow_succ, show m
          + k + 1 = k + 1 + m by omega]
      _ ≤ (ε / 2) * r := hcm.le
  have hkr : ‖divSubSeries c w k‖ * r ^ k ≤ ε / 2 := (mul_le_mul_of_nonneg_right hbound (pow_nonneg
    hr.le k)).trans_eq (div_mul_cancel₀ (ε / 2) (pow_ne_zero k hr.ne'))
  linarith
private theorem divSubSeries_step {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace
    F] {c : ℕ → F} {r : ℝ} (hr : 0 < r) (htend : Tendsto (fun n ↦ ‖c n‖ * r ^ n) atTop (𝓝 0)) {w :
    F} (hw : ‖w‖ ≤ r) (k : ℕ) : divSubSeries c w k - w * divSubSeries c w (k + 1) = c (k + 1) := by
  rw [divSubSeries, (summable_divSubSeries_term hr htend hw k).tsum_eq_zero_add]
  simp only [add_zero, pow_zero, mul_one]
  have htail : (∑' m : ℕ, c (k + 1 + (m + 1)) * w ^ (m + 1)) = w * divSubSeries c w (k + 1) := by
    rw [divSubSeries, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [pow_succ', show k + 1 + (m + 1) = k + 1 + 1 + m by omega]
    ring
  rw [htail]
  ring
private theorem mul_divSubSeries_eq_tsum {F : Type*} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] {c : ℕ → F} {r : ℝ} (hr : 0 < r) (htend : Tendsto (fun n ↦ ‖c n‖ * r ^ n)
    atTop (𝓝 0)) {w : F} (hw : ‖w‖ ≤ r) (hzero : ∑' n : ℕ, c n * w ^ n = 0) {z : F} (hz : ‖z‖ ≤ r) :
    (z - w) * (∑' k : ℕ, divSubSeries c w k * z ^ k) = ∑' n : ℕ, c n * z ^ n := by
  have hq_sum := summable_mul_pow_of_tendsto (tendsto_norm_divSubSeries_mul_pow hr htend hw) hz
  have hc_sum := summable_mul_pow_of_tendsto htend hz
  have hw_sum := summable_mul_pow_of_tendsto htend hw
  have hc0 : c 0 = -w * divSubSeries c w 0 := by
    have hw_split := hw_sum.tsum_eq_zero_add
    rw [hzero, pow_zero, mul_one] at hw_split
    have htail : (∑' m : ℕ, c (m + 1) * w ^ (m + 1)) = w * divSubSeries c w 0 := by
      rw [divSubSeries, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_succ', show m + 1 = 0 + 1 + m by omega]
      ring
    rw [htail] at hw_split
    linear_combination -hw_split
  have h1 : z * (∑' k : ℕ, divSubSeries c w k * z ^ k) = ∑' k : ℕ, divSubSeries c w k * z ^ (k + 1)
    := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ']
    ring
  have h2 : w * (∑' k : ℕ, divSubSeries c w k * z ^ k) = w * divSubSeries c w 0 + ∑' k : ℕ, w *
    divSubSeries c w (k + 1) * z ^ (k + 1) := by
    rw [hq_sum.tsum_eq_zero_add, mul_add, pow_zero, mul_one, ← tsum_mul_left]
    exact congrArg _ (tsum_congr fun _ ↦ by ring)
  have hs1 : Summable (fun k : ℕ ↦ divSubSeries c w k * z ^ (k + 1)) := (hq_sum.mul_left z).congr
    fun k ↦ by
      rw [pow_succ']
      ring
  have hs2 : Summable (fun k : ℕ ↦ w * divSubSeries c w (k + 1) * z ^ (k + 1)) :=
    (((summable_nat_add_iff 1).mpr hq_sum).mul_left w).congr fun _ ↦ (mul_assoc _ _ _).symm
  rw [sub_mul, h1, h2, hc_sum.tsum_eq_zero_add, pow_zero, mul_one, hc0]
  have hdiff : (∑' k : ℕ, divSubSeries c w k * z ^ (k + 1)) - (∑' k : ℕ, w * divSubSeries c w (k +
    1) * z ^ (k + 1)) = ∑' k : ℕ, c (k + 1) * z ^ (k + 1) := by
    rw [← hs1.tsum_sub hs2]
    exact tsum_congr fun k ↦ by rw [← sub_mul, divSubSeries_step hr htend hw k]
  linear_combination hdiff
/-- **Ultrametric power-series zero factorization**: if `g(z) = ∑' n, c n * z ^ n` converges on `‖z‖
≤ r` with `‖c n‖ * r ^ n ≤ M` and vanishes at every point of a finite set `Z` contained in `‖w‖ ≤
r₀` (`0 ≤ r₀ < r`), then `‖g(z₀)‖ ≤ (r₀ / r) ^ Z.card * M` whenever `‖z₀‖ ≤ r₀`. -/
theorem norm_tsum_mul_pow_le_of_finset_eq_zero {F : Type*} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] {c : ℕ → F} {r r₀ M : ℝ} (hr₀ : 0 ≤ r₀) (hrr₀ : r₀ < r)
    (hM0 : 0 ≤ M) (htend : Tendsto (fun n ↦ ‖c n‖ * r ^ n) atTop (𝓝 0)) (hM : ∀ n, ‖c n‖ * r ^ n ≤
    M) (Z : Finset F) (hZ_norm : ∀ w ∈ Z, ‖w‖ ≤ r₀) (hZ_zero : ∀ w ∈ Z, ∑' n : ℕ, c n * w ^ n = 0)
    {z₀ : F} (hz₀ : ‖z₀‖ ≤ r₀) : ‖∑' n : ℕ, c n * z₀ ^ n‖ ≤ (r₀ / r) ^ Z.card * M := by
  classical
  have hr : 0 < r := lt_of_le_of_lt hr₀ hrr₀
  induction Z using Finset.induction generalizing c M with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hM0 fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z₀) (hz₀.trans hrr₀.le) n)
      (norm_nonneg (c n))).trans (hM n)
  | insert a s ha ih =>
    have ha_norm : ‖a‖ ≤ r₀ := hZ_norm a (Finset.mem_insert_self a s)
    have ha_zero : ∑' n : ℕ, c n * a ^ n = 0 := hZ_zero a (Finset.mem_insert_self a s)
    let q : ℕ → F := divSubSeries c a
    have hq_tend := tendsto_norm_divSubSeries_mul_pow hr htend (ha_norm.trans hrr₀.le)
    have hq_M : ∀ n, ‖q n‖ * r ^ n ≤ M / r := fun n ↦ norm_divSubSeries_mul_pow_le hr hM0 hM
      (ha_norm.trans hrr₀.le) n
    have hq_zero : ∀ w ∈ s, ∑' n : ℕ, q n * w ^ n = 0 := fun w hw ↦ by
      have hfac := mul_divSubSeries_eq_tsum hr htend (ha_norm.trans hrr₀.le) ha_zero ((hZ_norm w
        (Finset.mem_insert_of_mem hw)).trans hrr₀.le)
      rw [hZ_zero w (Finset.mem_insert_of_mem hw)] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr fun hweq ↦ ha (hweq ▸ hw))
    rw [← mul_divSubSeries_eq_tsum hr htend (ha_norm.trans hrr₀.le) ha_zero (hz₀.trans hrr₀.le),
      norm_mul, Finset.card_insert_of_notMem ha]
    have hsub_norm : ‖z₀ - a‖ ≤ r₀ := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max z₀ (-a)).trans (norm_neg a ▸ max_le hz₀ ha_norm)
    refine (mul_le_mul hsub_norm (ih (div_nonneg hM0 hr.le) hq_tend hq_M (fun w hw ↦ hZ_norm w
      (Finset.mem_insert_of_mem hw)) hq_zero) (norm_nonneg _) hr₀).trans_eq ?_
    rw [pow_succ']
    ring
/-- **Small-ball nonvanishing of a nontrivial ultrametric power series**: if `g(z) = ∑' n, c n * z ^
n` converges on `‖z‖ ≤ r` (`r > 0`) with `‖c n‖ * r ^ n ≤ M` and some `c k ≠ 0`, then for every `0 <
δ ≤ r` there exists `z₀` with `‖z₀‖ ≤ δ` and `g(z₀) ≠ 0`. -/
theorem exists_norm_le_tsum_mul_pow_ne_zero {F : Type*} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] {c : ℕ → F} {r δ M : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr :
    δ ≤ r) (hM0 : 0 ≤ M) (htend : Tendsto (fun n ↦ ‖c n‖ * r ^ n) atTop (𝓝 0)) (hM : ∀ n, ‖c n‖ * r
    ^ n ≤ M) (hc : ∃ k, c k ≠ 0) : ∃ z₀ : F, ‖z₀‖ ≤ δ ∧ ∑' n : ℕ, c n * z₀ ^ n ≠ 0 := by
  classical
  let k₀ : ℕ := Nat.find hc
  have hck₀ : c k₀ ≠ 0 := Nat.find_spec hc
  have hlt_zero : ∀ n < k₀, c n = 0 := fun n hn ↦ by
    by_contra hne
    exact Nat.find_min hc hn hne
  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm F
  let ρ : F := u⁻¹
  have hρ_pos : 0 < ‖ρ‖ := norm_inv u ▸ inv_pos.mpr (lt_trans zero_lt_one hu)
  have hρ_lt : ‖ρ‖ < 1 := norm_inv u ▸ inv_lt_one_of_one_lt₀ hu
  let η : ℝ := min δ (r * (‖c k₀‖ * r ^ k₀ / (2 * (M + 1))))
  have hη_pos : 0 < η := lt_min hδ (mul_pos hr (div_pos (mul_pos (norm_pos_iff.mpr hck₀) (pow_pos hr
    k₀)) (by positivity)))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hη_pos hρ_lt
  let z₀ : F := ρ ^ m
  have hz₀_pos : 0 < ‖z₀‖ := norm_pow ρ m ▸ pow_pos hρ_pos m
  have hz₀_η : ‖z₀‖ ≤ η := norm_pow ρ m ▸ hm.le
  have hz₀_δ : ‖z₀‖ ≤ δ := hz₀_η.trans (min_le_left _ _)
  have hz₀_r : ‖z₀‖ ≤ r := hz₀_δ.trans hδr
  refine ⟨z₀, hz₀_δ, fun hsum_zero ↦ ?_⟩
  have hupd := (summable_mul_pow_of_tendsto htend hz₀_r).hasSum.update k₀ 0
  rw [hsum_zero] at hupd
  have hmain_pos : 0 < ‖c k₀ * z₀ ^ k₀‖ := by
    rw [norm_mul, norm_pow]
    exact mul_pos (norm_pos_iff.mpr hck₀) (pow_pos hz₀_pos k₀)
  have htail_bound : ‖∑' n : ℕ, Function.update (fun n ↦ c n * z₀ ^ n) k₀ 0 n‖ ≤ (1 / 2) * ‖c k₀ *
    z₀ ^ k₀‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦ ?_
    rcases lt_trichotomy n k₀ with hlt | rfl | hgt
    · rw [Function.update_of_ne hlt.ne, hlt_zero n hlt, zero_mul, norm_zero]
      positivity
    · rw [Function.update_self, norm_zero]
      positivity
    · rw [Function.update_of_ne hgt.ne']
      have hzr_le1 : ‖z₀‖ / r ≤ 1 := div_le_one_of_le₀ hz₀_r hr.le
      have hzr_nonneg : 0 ≤ ‖z₀‖ / r := div_nonneg hz₀_pos.le hr.le
      have hzr_bound : ‖z₀‖ / r ≤ ‖c k₀‖ * r ^ k₀ / (2 * (M + 1)) := by
        rw [div_le_iff₀ hr, mul_comm _ r]
        exact hz₀_η.trans (min_le_right _ _)
      calc ‖c n * z₀ ^ n‖ = (‖c n‖ * r ^ n) * (‖z₀‖ / r) ^ n := by
            rw [norm_mul, norm_pow, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hr.ne')]
        _ ≤ M * (‖z₀‖ / r) ^ (k₀ + 1) := mul_le_mul (hM n) (pow_le_pow_of_le_one hzr_nonneg hzr_le1
          hgt) (pow_nonneg hzr_nonneg n) hM0
        _ = M * (‖z₀‖ / r) * (‖z₀‖ ^ k₀ / r ^ k₀) := by
            rw [pow_succ', div_pow]
            ring
        _ ≤ M * (‖c k₀‖ * r ^ k₀ / (2 * (M + 1))) * (‖z₀‖ ^ k₀ / r ^ k₀) := by gcongr
        _ = (M / (M + 1)) * ((1 / 2) * ‖c k₀ * z₀ ^ k₀‖) := by
            rw [norm_mul, norm_pow z₀ k₀]
            field_simp [hr.ne', (by linarith : M + 1 ≠ 0)]
        _ ≤ 1 * ((1 / 2) * ‖c k₀ * z₀ ^ k₀‖) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by
          linarith) (by linarith)) (by positivity)
        _ = (1 / 2) * ‖c k₀ * z₀ ^ k₀‖ := one_mul _
  have heq_norm : ‖∑' n : ℕ, Function.update (fun n ↦ c n * z₀ ^ n) k₀ 0 n‖ = ‖c k₀ * z₀ ^ k₀‖ := by
    rw [hupd.tsum_eq, zero_sub, add_zero, norm_neg]
  linarith
private theorem charZero_of_padic_algebra (p : ℕ) [Fact p.Prime] {F : Type*} [NormedField F]
    [Algebra ℚ_[p] F] : CharZero F := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℚ_[p]) ((algebraMap
    ℚ_[p] F).injective (by simpa using h))⟩
private theorem ofDigits_eq_zero_of_sum_eq_zero (p : ℕ) : ∀ l : List ℕ, l.sum = 0 → Nat.ofDigits p l
    = 0
  | [], _ => rfl
  | _ :: tl, h => by
    rw [List.sum_cons, Nat.add_eq_zero_iff] at h
    rw [Nat.ofDigits_cons, h.1, ofDigits_eq_zero_of_sum_eq_zero p tl h.2, mul_zero, add_zero]
private theorem padicValNat_factorial_le_pred {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    padicValNat p n.factorial ≤ n - 1 := by
  have hleg : (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
    rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp.out]
  have hsum_pos : 1 ≤ (Nat.digits p n).sum := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hof := ofDigits_eq_zero_of_sum_eq_zero p (Nat.digits p n) h0
    rw [Nat.ofDigits_digits] at hof
    omega
  have hp2 := hp.out.two_le
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < p - 1)).trans (hleg ▸ Nat.sub_le_sub_left hsum_pos
    n)
private theorem padicValNat_le_pred {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) : padicValNat p
    n ≤ n - 1 := by
  have hdvd : p ^ padicValNat p n ∣ n := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p n
  have hle : p ^ padicValNat p n ≤ n := Nat.le_of_dvd hn hdvd
  have h2 : 2 ^ padicValNat p n ≤ p ^ padicValNat p n := Nat.pow_le_pow_left hp.out.two_le _
  have hlt : padicValNat p n < 2 ^ padicValNat p n := Nat.lt_two_pow_self
  omega
private theorem norm_natCast_eq_padic_norm {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] F q‖ = ‖q‖) (n : ℕ) : ‖(n : F)‖ = ‖(n
    : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] F) n, hnorm]
private theorem pow_mul_zpow_le_mul_pinv_pow {p : ℕ} [hp : Fact p.Prime] {r : ℝ} (hr0 : 0 ≤ r) (hr :
    r ≤ (p : ℝ) ^ (-2 : ℤ)) {n v : ℕ} (hn : 1 ≤ n) (hv : v ≤ n - 1) : r ^ n * (p : ℝ) ^ (v : ℤ) ≤ r
    * ((p : ℝ)⁻¹) ^ (n - 1) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hr_pow : r ^ n = r * r ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  rw [hr_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr0
  refine (mul_le_mul (pow_le_pow_left₀ hr0 hr (n - 1)) (zpow_le_zpow_right₀ hp_ge1 (Nat.cast_le.mpr
    hv)) (by positivity) (by positivity)).trans_eq ?_
  rw [← zpow_natCast ((p : ℝ) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_add₀ hp_pos.ne', ← zpow_neg_one, ←
    zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul]
  congr 1
  ring
private theorem norm_exp_term_le {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [Algebra ℚ_[p]
    F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] F q‖ = ‖q‖) {x : F} (hx : ‖x‖ ≤ (p : ℝ) ^ (-2 : ℤ))
    {m : ℕ} (hm : 1 ≤ m) : ‖x ^ m / (m.factorial : F)‖ ≤ ‖x‖ * ((p : ℝ)⁻¹) ^ (m - 1) := by
  rw [norm_div, norm_pow, norm_natCast_eq_padic_norm hnorm, Padic.norm_natCast_eq_zpow
    m.factorial_ne_zero, zpow_neg, div_inv_eq_mul]
  exact pow_mul_zpow_le_mul_pinv_pow (norm_nonneg x) hx hm (padicValNat_factorial_le_pred hm)
private theorem norm_log_term_le {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [Algebra ℚ_[p]
    F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] F q‖ = ‖q‖) {y : F} (hy : ‖y‖ ≤ (p : ℝ) ^ (-2 : ℤ))
    {n : ℕ} (hn : 1 ≤ n) : ‖(-1 : F) ^ (n + 1) / (n : F) * y ^ n‖ ≤ ‖y‖ * ((p : ℝ)⁻¹) ^ (n - 1) :=
    by
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, norm_pow,
    norm_natCast_eq_padic_norm hnorm, Padic.norm_natCast_eq_zpow (by omega : n ≠ 0), zpow_neg,
    inv_inv, mul_comm]
  exact pow_mul_zpow_le_mul_pinv_pow (norm_nonneg y) hy hn (padicValNat_le_pred hn)
private theorem summable_of_norm_le_mul_pinv_pow {p : ℕ} [hp : Fact p.Prime] {F : Type*}
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {f : ℕ → F} {C : ℝ} (hf : ∀ n, 1 ≤ n →
    ‖f n‖ ≤ C * ((p : ℝ)⁻¹) ^ (n - 1)) : Summable f := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hgeom : Tendsto (fun m : ℕ ↦ C * ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      hpinv_lt).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_add_atTop_iff_nat
    (f := fun n ↦ C * ((p : ℝ)⁻¹) ^ (n - 1)) 1).mp hgeom) (Eventually.of_forall fun _ ↦ norm_nonneg
    _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hf n hn
private theorem norm_hasSum_eq_linear_of_pinv_bound {p : ℕ} [hp : Fact p.Prime] {F : Type*}
    [NormedField F] [IsUltrametricDist F] {f : ℕ → F} {s a : F} (hsum : HasSum f s) (hf0 : f 0 = 0)
    (hf1 : f 1 = a) (hbound : ∀ n, 1 ≤ n → ‖f n‖ ≤ ‖a‖ * ((p : ℝ)⁻¹) ^ (n - 1)) : ‖s‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [norm_zero, ← hsum.tsum_eq]
    have hzero : ∀ n, f n = 0 := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | _
      · exact hf0
      · have h := hbound n (by omega)
        rw [norm_zero, zero_mul] at h
        exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    simp [hzero]
  have hrem : HasSum (Function.update f 1 0) (s - a) := by
    simpa only [hf1, zero_sub, neg_add_eq_sub] using hsum.update 1 0
  have hpinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_eq_one_div (p : ℝ) ▸ one_div_le_one_div_of_le zero_lt_two
    (by exact_mod_cast hp.out.two_le)
  have hrem_norm : ‖s - a‖ ≤ (1 / 2) * ‖a‖ := by
    rw [← hrem.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦ ?_
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [Function.update_self, norm_zero]
      positivity
    · rw [Function.update_of_ne hn1]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [hf0, norm_zero]
        positivity
      · have hpow : ((p : ℝ)⁻¹) ^ (n - 1) ≤ (p : ℝ)⁻¹ := by
          simpa using pow_le_pow_of_le_one (by positivity) (by linarith : (p : ℝ)⁻¹ ≤ 1) (by omega :
            1 ≤ n - 1)
        exact (hbound n (by omega)).trans ((mul_le_mul_of_nonneg_left (hpow.trans hpinv_le)
          (norm_nonneg a)).trans_eq (mul_comm _ _))
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hlt : ‖s - a‖ < ‖a‖ := by linarith
  rw [show s = (s - a) + a by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne,
    max_eq_right hlt.le]
/-- On the deep disc `‖x‖ ≤ p ^ (-2)`, the exponential power series converges to `NormedSpace.exp
x`. -/
theorem hasSum_exp_of_norm_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {x : F} (hx : ‖x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : HasSum (fun n : ℕ ↦ x ^ n /
    (n.factorial : F)) (NormedSpace.exp x) := by
  have : CharZero F := charZero_of_padic_algebra p
  rw [NormedSpace.exp_eq_expSeries_sum F, NormedSpace.expSeries_sum_eq_div]
  exact (summable_of_norm_le_mul_pinv_pow fun n hn ↦ norm_exp_term_le hnorm hx hn).hasSum
/-- On the deep disc `‖x‖ ≤ p ^ (-2)`, `‖NormedSpace.exp x - 1‖ = ‖x‖`. -/
theorem norm_exp_sub_one_of_norm_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {x : F} (hx : ‖x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : ‖NormedSpace.exp x - 1‖ = ‖x‖ := by
  have hsub : HasSum (fun m : ℕ ↦ if m = 0 then (0 : F) else x ^ m / (m.factorial : F))
    (NormedSpace.exp x - 1) := by
    convert (hasSum_exp_of_norm_le_sq_inv hnorm hx).sub (hasSum_ite_eq 0 (1 : F)) using 1
    funext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hm]
  refine norm_hasSum_eq_linear_of_pinv_bound (p := p) hsub (by simp) (by simp) fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  exact norm_exp_term_le hnorm hx hn
/-- **Functional equation of `NormedSpace.exp` on the deep disc**: for `‖x‖ ≤ p ^ (-2)` and `‖y‖ ≤ p
^ (-2)`, `NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y`. -/
theorem exp_add_of_norm_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {x y : F} (hx : ‖x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (hy : ‖y‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  have : CharZero F := charZero_of_padic_algebra p
  have hxy_norm : ‖x + y‖ ≤ (p : ℝ) ^ (-2 : ℤ) := (IsUltrametricDist.norm_add_le_max x y).trans
    (max_le hx hy)
  have hx_sum := hasSum_exp_of_norm_le_sq_inv hnorm hx
  have hy_sum := hasSum_exp_of_norm_le_sq_inv hnorm hy
  have hxy_sum := hasSum_exp_of_norm_le_sq_inv hnorm hxy_norm
  rw [← hx_sum.tsum_eq, ← hy_sum.tsum_eq, hx_sum.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
    hy_sum.summable (hx_sum.mul_of_nonarchimedean hy_sum).summable, ← hxy_sum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.exp_mul_exp_eq_exp_add x y)
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div,
    map_inv₀, map_natCast] at h
  simpa only [div_eq_mul_inv, mul_mul_mul_comm, eq_comm] using h
/-- Natural-multiple law `exp (e * x) = (exp x) ^ e` on the deep disc `‖x‖ ≤ p ^ (-2)`. -/
theorem exp_natCast_mul_of_norm_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {x : F} (hx : ‖x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (e : ℕ) : NormedSpace.exp ((e : F) *
    x) = (NormedSpace.exp x) ^ e := by
  induction e with
  | zero => simp [NormedSpace.exp_zero]
  | succ e ih =>
    have he_norm : ‖(e : F) * x‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg x) (IsUltrametricDist.norm_natCast_le_one F
        e)).trans hx
    rw [Nat.cast_succ, add_mul, one_mul, exp_add_of_norm_le_sq_inv hnorm he_norm hx, ih, pow_succ]
/-- Isometry of `NormedSpace.exp` on the deep disc `‖x‖, ‖y‖ ≤ p ^ (-2)`. -/
theorem norm_exp_sub_exp_of_norm_le_sq_inv {p : ℕ} [hp : Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {x y : F} (hx : ‖x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (hy : ‖y‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    ‖NormedSpace.exp x - NormedSpace.exp y‖ = ‖x - y‖ := by
  have hsub_norm : ‖x - y‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (norm_neg y ▸ max_le hx hy)
  have hexp_mul : NormedSpace.exp y * NormedSpace.exp (x - y) = NormedSpace.exp x := by
    rw [← exp_add_of_norm_le_sq_inv hnorm hy hsub_norm, add_sub_cancel]
  have hfac : NormedSpace.exp x - NormedSpace.exp y =
      NormedSpace.exp y * (NormedSpace.exp (x - y) - 1) := by linear_combination -hexp_mul
  have hy_lt1 : ‖NormedSpace.exp y - 1‖ < ‖(1 : F)‖ := by
    rw [norm_one, norm_exp_sub_one_of_norm_le_sq_inv hnorm hy]
    exact hy.trans_lt (zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by omega))
  have hnorm_ey : ‖NormedSpace.exp y‖ = 1 := by
    rw [show NormedSpace.exp y = (NormedSpace.exp y - 1) + 1 by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy_lt1.ne, max_eq_right hy_lt1.le, norm_one]
  rw [hfac, norm_mul, hnorm_ey, one_mul, norm_exp_sub_one_of_norm_le_sq_inv hnorm hsub_norm]
/-- On `‖u - 1‖ ≤ p ^ (-2)`, the logarithm power series converges to `NormedSpace.log u`. -/
theorem hasSum_log_of_norm_sub_one_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {u : F} (hu : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : HasSum (fun n : ℕ ↦ (-1 : F) ^
    (n + 1) / (n : F) * (u - 1) ^ n) (NormedSpace.log u) := by
  have : CharZero F := charZero_of_padic_algebra p
  rw [NormedSpace.log_eq_tsum F]
  simp only [smul_eq_mul]
  exact (summable_of_norm_le_mul_pinv_pow fun n hn ↦ norm_log_term_le hnorm hu hn).hasSum
/-- On `‖u - 1‖ ≤ p ^ (-2)`, `‖NormedSpace.log u‖ = ‖u - 1‖`. -/
theorem norm_log_of_norm_sub_one_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {u : F} (hu : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : ‖NormedSpace.log u‖ = ‖u - 1‖ :=
  norm_hasSum_eq_linear_of_pinv_bound (p := p) (hasSum_log_of_norm_sub_one_le_sq_inv hnorm hu) (by
    simp) (by simp) fun n hn ↦ norm_log_term_le hnorm hu hn
private theorem eval_comp_series_eq_of_subst_eq_X {p : ℕ} [hp : Fact p.Prime] {F : Type*}
    [NormedField F] [IsUltrametricDist F] (P Q : PowerSeries F)
    (hQ0 : PowerSeries.constantCoeff Q = 0) (hsubst : P.subst Q = PowerSeries.X) {y w z : F}
    (hQ_sum : HasSum (fun m : ℕ ↦ Q.coeff m * y ^ m) w)
    (hP_sum : HasSum (fun n : ℕ ↦ P.coeff n * w ^ n) z)
    (hQ_wt : ∀ k, 1 ≤ k → ‖Q.coeff k * y ^ k‖ ≤ ‖y‖ * ((p : ℝ)⁻¹) ^ (k - 1))
    (hP_wt : ∀ n, 1 ≤ n → ‖P.coeff n‖ * ‖y‖ ^ n ≤ ‖y‖ * ((p : ℝ)⁻¹) ^ (n - 1)) : z = y := by
  let v : Valuation F ℝ≥0 := NormedField.valuation (K := F)
  have hv : ∀ t : F, (v t : ℝ) = ‖t‖ := fun _ ↦ rfl
  let S : ℝ≥0 := (p : ℝ≥0)⁻¹
  let A : ℝ≥0 := ‖y‖₊
  have hS_eq : (S : ℝ) = (p : ℝ)⁻¹ := by simp [S]
  have hA_eq : (A : ℝ) = ‖y‖ := rfl
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hS_pos : (0 : ℝ) < (S : ℝ) := hS_eq ▸ inv_pos.mpr hp_pos
  have hS_lt1 : (S : ℝ) < 1 := hS_eq ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hS_le1 : S ≤ 1 := by exact_mod_cast hS_lt1.le
  have htrunc : ∀ M N : ℕ, ‖(PowerSeries.trunc M P).eval ((PowerSeries.trunc N Q).eval y) - y‖ * (S
    : ℝ) ≤ ‖y‖ * (S : ℝ) ^ min M N := fun M N ↦ by
    let P_M := PowerSeries.trunc M P
    let Q_N := PowerSeries.trunc N Q
    have hQ : ∀ k, v (Q_N.coeff k * y ^ k) * S ≤ A * S ^ k := fun k ↦ by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [hv, PowerSeries.coeff_trunc]
      split_ifs
      · rcases eq_or_ne k 0 with rfl | hk0
        · rw [PowerSeries.coeff_zero_eq_constantCoeff, hQ0, zero_mul, norm_zero, zero_mul]
          positivity
        · refine (mul_le_mul_of_nonneg_right (hQ_wt k (by omega)) hS_pos.le).trans_eq ?_
          rw [hS_eq, hA_eq, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      · rw [zero_mul, norm_zero, zero_mul]
        positivity
    have hF : ∀ n, v (P_M.coeff n) * A ^ n * S ≤ A * S ^ n := fun n ↦ by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [hv, PowerSeries.coeff_trunc]
      split_ifs
      · rcases eq_or_ne n 0 with rfl | hn0
        · have hP0 : P.coeff 0 = 0 := by
            have hc := congrArg (PowerSeries.coeff 0) hsubst
            rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm one_ne_zero),
              PowerSeries.coeff_subst_eq_sum_range P hQ0 0] at hc
            simpa using hc
          rw [hP0, norm_zero, zero_mul, zero_mul]
          positivity
        · rw [hA_eq]
          refine (mul_le_mul_of_nonneg_right (hP_wt n (by omega)) hS_pos.le).trans_eq ?_
          rw [hS_eq, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      · rw [norm_zero, zero_mul, zero_mul]
        positivity
    have hX : ∀ k, v ((Polynomial.X : Polynomial F).coeff k * y ^ k) * S ≤ A * S ^ k := fun k ↦ by
      rw [Polynomial.coeff_X]
      split_ifs with hk
      · simp [← hk, v, A]
      · simp
    have hval := Valuation.map_eval_mul_le (v := v) (x := y) (A := A) (S := S) (G := P_M.comp Q_N -
      Polynomial.X) (M := min M N) hS_le1
      (fun k hk ↦ by
        rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc_comp_trunc P hQ0 (lt_min_iff.mp hk).1
          (lt_min_iff.mp hk).2, hsubst, Polynomial.coeff_X, PowerSeries.coeff_X]
        rcases eq_or_ne k 1 with rfl | hk1
        · simp
        · simp [hk1, hk1.symm])
      (fun k ↦ by
        have hcomp := Valuation.map_coeff_comp_mul_pow_le hF hQ k
        have hXk := hX k
        have hS0 : S ≠ 0 := by exact_mod_cast hS_pos.ne'
        rw [Polynomial.coeff_sub, sub_mul]
        rw [← le_div_iff₀ (zero_lt_iff.mpr hS0)] at hcomp hXk ⊢
        exact Valuation.map_sub_le v hcomp hXk)
    have heval : (P_M.comp Q_N - Polynomial.X).eval y = P_M.eval (Q_N.eval y) - y := by
      simp [Polynomial.eval_comp]
    exact_mod_cast heval ▸ hval
  have hQ_tend : Tendsto (fun N ↦ (PowerSeries.trunc N Q).eval y) atTop (𝓝 w) :=
    hQ_sum.tendsto_sum_nat.congr fun _ ↦ by
      simp [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range]
  have hM_bound : ∀ M : ℕ, ‖(PowerSeries.trunc M P).eval w - y‖ * (S : ℝ) ≤ ‖y‖ * (S : ℝ) ^ M :=
    fun M ↦ le_of_tendsto (((((PowerSeries.trunc M P).continuous.tendsto _).comp hQ_tend).sub_const
      y).norm.mul_const (S : ℝ)) (by
      filter_upwards [eventually_ge_atTop M] with N hMN
      simpa [min_eq_left hMN] using htrunc M N)
  have hP_tend : Tendsto (fun M ↦ (PowerSeries.trunc M P).eval w) atTop (𝓝 z) :=
    hP_sum.tendsto_sum_nat.congr fun _ ↦ by
      simp [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range]
  have hlim_zero : Tendsto (fun M : ℕ ↦ ‖y‖ * (S : ℝ) ^ M) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hS_pos.le hS_lt1).const_mul ‖y‖
  have hle_zero : ‖z - y‖ * (S : ℝ) ≤ 0 := le_of_tendsto_of_tendsto (((hP_tend.sub_const
    y).norm).mul_const (S : ℝ)) hlim_zero (Eventually.of_forall hM_bound)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left hle_zero hS_pos)
    (norm_nonneg _)))
private theorem hasSum_coeff_exp_sub_one {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] [CharZero F] (hnorm : ∀ q : ℚ_[p],
    ‖algebraMap ℚ_[p] F q‖ = ‖q‖) {x : F} (hx : ‖x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : HasSum (fun m : ℕ ↦
    (PowerSeries.exp F - 1).coeff m * x ^ m) (NormedSpace.exp x - 1) := by
  convert (hasSum_exp_of_norm_le_sq_inv hnorm hx).sub (hasSum_ite_eq 0 (1 : F)) using 1
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [PowerSeries.coeff_exp, PowerSeries.coeff_one, hm, div_eq_inv_mul]
private theorem hasSum_coeff_log {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] [CharZero F] (hnorm : ∀ q : ℚ_[p],
    ‖algebraMap ℚ_[p] F q‖ = ‖q‖) {u : F} (hu : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : HasSum (fun n : ℕ ↦
    (PowerSeries.log F).coeff n * (u - 1) ^ n) (NormedSpace.log u) := by
  convert hasSum_log_of_norm_sub_one_le_sq_inv hnorm hu using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [PowerSeries.coeff_log, hn, div_eq_mul_inv]
/-- **Right inverse `exp (log u) = u` on the deep disc `‖u - 1‖ ≤ p ^ (-2)`**. -/
theorem exp_log_of_norm_sub_one_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {u : F} (hu : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : NormedSpace.exp (NormedSpace.log
    u) = u := by
  have : CharZero F := charZero_of_padic_algebra p
  have hlog_norm : ‖NormedSpace.log u‖ ≤ (p : ℝ) ^ (-2 : ℤ) := (norm_log_of_norm_sub_one_le_sq_inv
    hnorm hu).trans_le hu
  have hsubst : (PowerSeries.exp F - 1).subst (PowerSeries.log F) = PowerSeries.X := by
    rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_one,
      PowerSeries.subst_exp_log]
    ring
  have heq := eval_comp_series_eq_of_subst_eq_X (p := p) (PowerSeries.exp F - 1) (PowerSeries.log F)
    (by simp) hsubst (hasSum_coeff_log hnorm hu) (hasSum_coeff_exp_sub_one hnorm hlog_norm)
    (fun k hk ↦ by
      have heq_k : (PowerSeries.log F).coeff k * (u - 1) ^ k = (-1 : F) ^ (k + 1) / (k : F) * (u -
        1) ^ k := by
        simp [PowerSeries.coeff_log, Nat.one_le_iff_ne_zero.mp hk, div_eq_mul_inv]
      exact heq_k ▸ norm_log_term_le hnorm hu hk)
    (fun n hn ↦ by
      have heq_n : ‖(PowerSeries.exp F - 1).coeff n‖ * ‖u - 1‖ ^ n = ‖(u - 1) ^ n / (n.factorial :
        F)‖ := by
        rw [norm_div, norm_pow]
        simp [PowerSeries.coeff_exp, PowerSeries.coeff_one, Nat.one_le_iff_ne_zero.mp hn,
          div_eq_inv_mul]
      exact heq_n ▸ norm_exp_term_le hnorm hu hn)
  linear_combination heq
private theorem isUltrametricDist_intermediateField {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (PadicAlgCl p)) : IsUltrametricDist F :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦
    PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
private theorem norm_algebraMap_intermediateField {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : ℚ_[p]) :
    ‖algebraMap ℚ_[p] F q‖ = ‖q‖ := PadicAlgCl.norm_extends p q
private theorem continuous_algebraMap_intermediateField {p : ℕ} [Fact p.Prime] (F :
    IntermediateField ℚ_[p] (PadicAlgCl p)) : Continuous (algebraMap ℚ_[p] F) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] F) 1 fun z ↦ by
    rw [norm_algebraMap_intermediateField F z, one_mul]
/-- Compatibility of `NormedSpace.exp` with `algebraMap ℚ_[p] F` on `‖q‖ ≤ p ^ (-2)`. -/
theorem algebraMap_padic_exp {p : ℕ} [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] {q : ℚ_[p]} (hq : ‖q‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : algebraMap ℚ_[p] F
    (NormedSpace.exp q) = NormedSpace.exp (algebraMap ℚ_[p] F q) := by
  let _ : IsUltrametricDist F := isUltrametricDist_intermediateField F
  have : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hnorm := norm_algebraMap_intermediateField F
  refine ((hasSum_exp_of_norm_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) hq).map (algebraMap ℚ_[p] F)
    (continuous_algebraMap_intermediateField F)).unique ?_
  convert hasSum_exp_of_norm_le_sq_inv hnorm ((hnorm q).trans_le hq) using 1
  funext _
  simp [Function.comp_apply]
/-- Compatibility of `NormedSpace.log` with `algebraMap ℚ_[p] F` on `‖q - 1‖ ≤ p ^ (-2)`. -/
theorem algebraMap_padic_log {p : ℕ} [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] {q : ℚ_[p]} (hq : ‖q - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) : algebraMap ℚ_[p] F
    (NormedSpace.log q) = NormedSpace.log (algebraMap ℚ_[p] F q) := by
  let _ : IsUltrametricDist F := isUltrametricDist_intermediateField F
  have : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hnorm := norm_algebraMap_intermediateField F
  have hqF : ‖algebraMap ℚ_[p] F q - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [← map_one (algebraMap ℚ_[p] F), ← map_sub, hnorm]
    exact hq
  refine ((hasSum_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) hq).map (algebraMap ℚ_[p] F)
    (continuous_algebraMap_intermediateField F)).unique ?_
  convert hasSum_log_of_norm_sub_one_le_sq_inv hnorm hqF using 1
  funext _
  simp [Function.comp_apply]
/-- Integer-exponent law `exp (r * log z) = z ^ r` on `‖z - 1‖ ≤ p ^ (-2)` (`r ∈ ℤ`). -/
theorem exp_intCast_mul_log_eq_zpow {p : ℕ} [hp : Fact p.Prime] (F : IntermediateField ℚ_[p]
    (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] {z : F} (hz : ‖z - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (r : ℤ)
    : NormedSpace.exp ((r : F) * NormedSpace.log z) = z ^ r := by
  let _ : IsUltrametricDist F := isUltrametricDist_intermediateField F
  have : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hnormF := norm_algebraMap_intermediateField F
  have hlog : ‖NormedSpace.log z‖ ≤ (p : ℝ) ^ (-2 : ℤ) := (norm_log_of_norm_sub_one_le_sq_inv hnormF
    hz).trans_le hz
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rw [Int.cast_natCast, zpow_natCast, exp_natCast_mul_of_norm_le_sq_inv hnormF hlog,
      exp_log_of_norm_sub_one_le_sq_inv hnormF hz]
  · set n : ℕ := (-r).toNat
    have hr_eq : r = -(n : ℤ) := by omega
    have h1 : ‖(r : F) * NormedSpace.log z‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((IsUltrametricDist.norm_intCast_le_norm_one
        r).trans_eq norm_one)).trans hlog
    have h2 : ‖(n : F) * NormedSpace.log z‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F
        n)).trans hlog
    have hmul := exp_add_of_norm_le_sq_inv hnormF h1 h2
    have hsum0 : (r : F) * NormedSpace.log z + (n : F) * NormedSpace.log z = 0 := by
      rw [hr_eq, Int.cast_neg, Int.cast_natCast]
      ring
    rw [hsum0, NormedSpace.exp_zero, exp_natCast_mul_of_norm_le_sq_inv hnormF hlog,
      exp_log_of_norm_sub_one_le_sq_inv hnormF hz] at hmul
    rw [hr_eq] at hmul ⊢
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left hmul.symm
private theorem norm_padicAlgCl_le_one_of_isIntegral_int {p : ℕ} [Fact p.Prime] {y : PadicAlgCl p}
    (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  let _ : IsUltrametricDist (PadicAlgCl p) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (PadicAlgCl.isNonarchimedean p)
  rcases hy with ⟨P, hPm, hP⟩
  by_contra! hy1
  have hn0 : P.natDegree ≠ 0 := fun h0 ↦ by
    have hP1 : P = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ← h0, hPm.coeff_natDegree, Polynomial.C_1]
    exact one_ne_zero (by rwa [hP1, Polynomial.eval₂_one] at hP)
  have hsum : ∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicAlgCl p) * y ^ i + y ^ P.natDegree =
    0 := by
    have h1 := hP
    rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _), Polynomial.eval₂_finsetSum,
      Finset.sum_range_succ] at h1
    simpa [hPm.coeff_natDegree] using h1
  have hbound : ‖∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicAlgCl p) * y ^ i‖ ≤ ‖y‖ ^
    (P.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg y) _) fun i
      hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hcoeff : ‖(P.coeff i : PadicAlgCl p)‖ ≤ 1 := by
      rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)) (P.coeff i), PadicAlgCl.norm_extends]
      exact Padic.norm_int_le_one (P.coeff i)
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg y) i)).trans (by
      simpa using pow_le_pow_right₀ hy1.le (by omega : i ≤ P.natDegree - 1))
  have hlt : ‖y‖ ^ (P.natDegree - 1) < ‖y ^ P.natDegree‖ :=
    norm_pow y P.natDegree ▸ pow_lt_pow_right₀ hy1 (by omega)
  have heq_y : ∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicAlgCl p) * y ^ i =
      -(y ^ P.natDegree) := eq_neg_of_add_eq_zero_left hsum
  rw [heq_y, norm_neg] at hbound
  exact not_lt_of_ge hbound hlt
/-- **`p`-Adic Liouville inequality**: for every nonzero `ℤ`-integral element `x` of a number field
`E` and every ring homomorphism `ι : E →+* PadicAlgCl p`, `1 ≤ ‖ι x‖ * (max 1 (NumberField.house x))
^ Module.finrank ℚ E`. -/
theorem one_le_norm_padicAlgCl_mul_max_one_house_pow {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field
    E] [NumberField E] (ι : E →+* PadicAlgCl p) {x : E} (hx0 : x ≠ 0) (hx : IsIntegral ℤ x) : 1 ≤ ‖ι
    x‖ * (max 1 (NumberField.house x)) ^ Module.finrank ℚ E := by
  classical
  let x_int : 𝓞 E := ⟨x, hx⟩
  let N_Z : ℤ := Algebra.norm ℤ x_int
  have hN_rat : (N_Z : ℚ) = Algebra.norm ℚ x := Algebra.coe_norm_int x_int
  have hN_Z_ne : N_Z ≠ 0 := Int.cast_ne_zero.mp (hN_rat ▸ Algebra.norm_ne_zero_iff.mpr hx0)
  let N : ℕ := N_Z.natAbs
  have hN_ne : N ≠ 0 := Int.natAbs_ne_zero.mpr hN_Z_ne
  have hprod_one : 1 ≤ ‖(N_Z : ℚ_[p])‖ * |(N_Z : ℝ)| := by
    have hnorm_eq : ‖(N_Z : ℚ_[p])‖ = ‖(N : ℚ_[p])‖ := by
      rcases Int.natAbs_eq N_Z with h | h
      · rw [h, Int.cast_natCast]
      · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    have habs_eq : |(N_Z : ℝ)| = (N : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnorm_eq, habs_eq, Padic.norm_natCast_eq_zpow hN_ne, zpow_neg, zpow_natCast, inv_mul_eq_div,
      one_le_div (pow_pos (by exact_mod_cast hp.out.pos) _)]
    have hdvd : p ^ padicValNat p N ∣ N := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p N
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN_ne) hdvd
  have habs_le : |(N_Z : ℝ)| ≤ (max 1 (NumberField.house x)) ^ Module.finrank ℚ E := by
    have hC := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [← hN_rat, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_intCast] at hC
    rw [← Complex.norm_intCast, hC, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦
      (NumberField.norm_embedding_le_house x σ.toRingHom).trans (le_max_right (1 : ℝ) _)).trans_eq
      ?_
    rw [Finset.prod_const, Finset.card_univ, AlgHom.card ℚ E ℂ]
  have hpadic_le : ‖(N_Z : ℚ_[p])‖ ≤ ‖ι x‖ := by
    have hP := Algebra.norm_eq_prod_embeddings ℚ (PadicAlgCl p) x
    have hcast : algebraMap ℚ (PadicAlgCl p) (Algebra.norm ℚ x) = algebraMap ℚ_[p] (PadicAlgCl p)
      (N_Z : ℚ_[p]) := by
      rw [← hN_rat]
      simp
    rw [hcast] at hP
    rw [← PadicAlgCl.norm_extends p, hP, norm_prod, ← Finset.mul_prod_erase Finset.univ (fun φ : E
      →ₐ[ℚ] PadicAlgCl p ↦ ‖φ x‖) (Finset.mem_univ ι.toRatAlgHom)]
    exact mul_le_of_le_one_right (norm_nonneg (ι x)) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun φ _ ↦ norm_padicAlgCl_le_one_of_isIntegral_int (map_isIntegral_int φ.toRingHom hx))
  exact hprod_one.trans (mul_le_mul hpadic_le habs_le (abs_nonneg _) (norm_nonneg _))
private theorem injective_sum_natCast_mul_charZero {n : ℕ} {F : Type*} [DivisionRing F] [CharZero F]
    {v : Fin n → F} (hv : LinearIndependent ℚ v) : Function.Injective (fun u : Fin n → ℕ ↦ ∑ k : Fin
    n, (u k : F) * v k) := fun u₁ u₂ h ↦ by
  have hsum : ∑ k : Fin n, (((u₁ k : ℚ) - (u₂ k : ℚ)) • v k) = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  ext k
  exact_mod_cast sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hsum k)
private theorem house_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*} (s : Finset ι) (f :
    ι → K) : NumberField.house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← Int.cast_one, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih
      (NumberField.house_nonneg _))
private def sixExpMonomial {R : Type*} [CommSemiring R] (α : Fin 2 → Fin 3 → R) (q : Fin 2 → ℕ) (u :
    Fin 3 → ℕ) : R := ∏ j : Fin 2, ∏ k : Fin 3, α j k ^ (q j * u k)
private theorem isIntegral_and_house_mul_sixExpMonomial {K : Type*} [Field K] [NumberField K] {α :
    Fin 2 → Fin 3 → K} {m : ℤ} {H : ℝ} (hint : ∀ j k, IsIntegral ℤ ((m : K) * α j k)) (hmH : |(m :
    ℝ)| ≤ H) (hαH : ∀ j k, NumberField.house ((m : K) * α j k) ≤ H) {q : Fin 2 → ℕ} {u : Fin 3 → ℕ}
    {L B : ℕ} (hq : ∀ j, q j ≤ L) (hu : ∀ k, u k ≤ B) : IsIntegral ℤ ((m : K) ^ (6 * L * B) *
    sixExpMonomial α q u) ∧ NumberField.house ((m : K) ^ (6 * L * B) * sixExpMonomial α q u) ≤ H ^
    (6 * L * B) := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hmH
  have hfac : (m : K) ^ (6 * L * B) * sixExpMonomial α q u = ∏ j : Fin 2, ∏ k : Fin 3, ((m : K) ^ (L
    * B - q j * u k) * ((m : K) * α j k) ^ (q j * u k)) := by
    have hpow : (m : K) ^ (6 * L * B) = ∏ _j : Fin 2, ∏ _k : Fin 3, (m : K) ^ (L * B) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      ring_nf
    rw [hpow, sixExpMonomial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul (hq j) (hu k))
    rw [hr, Nat.add_sub_cancel_left, pow_add, mul_pow]
    ring
  rw [hfac]
  refine ⟨IsIntegral.prod _ fun j _ ↦ IsIntegral.prod _ fun k _ ↦ ((isIntegral_intCast m).pow _).mul
    ((hint j k).pow _), ?_⟩
  have hterm (j : Fin 2) (k : Fin 3) : NumberField.house ((m : K) ^ (L * B - q j * u k) * ((m : K) *
    α j k) ^ (q j * u k)) ≤ H ^ (L * B) := by
    refine (NumberField.house_mul_le _ _).trans ?_
    rw [NumberField.house_pow, NumberField.house_intCast, Int.cast_abs, NumberField.house_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hmH _) (pow_le_pow_left₀
      (NumberField.house_nonneg _) (hαH j k) _) (pow_nonneg (NumberField.house_nonneg _) _)
      (pow_nonneg hH0 _)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul (hq j) (hu
      k))])
  refine (house_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun
    j _ ↦ (house_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun
    k _ ↦ hterm j k)).trans_eq ?_)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  ring_nf
private theorem exists_sixExp_auxiliary {K : Type*} [Field K] [NumberField K] (α : Fin 2 → Fin 3 →
    K) {m : ℤ} (hm : m ≠ 0) {H : ℝ} (hH : 1 ≤ H) (hint : ∀ j k, IsIntegral ℤ ((m : K) * α j k)) (hmH
    : |(m : ℝ)| ≤ H) (hαH : ∀ j k, NumberField.house ((m : K) * α j k) ≤ H) {L M : ℕ} (hL : 1 ≤ L)
    (hM : 1 ≤ M) (hcard : 2 * Module.finrank ℚ K * M ^ 3 ≤ L ^ 2) : ∃ a : (Fin 2 → Fin L) → ℤ, a ≠ 0
    ∧ (∀ q, |(a q : ℝ)| ≤ 3 * (L : ℝ) ^ 2 * H ^ (6 * L * M)) ∧ ∀ u : Fin 3 → ℕ, (∀ k, u k < M) → ∑ q
    : Fin 2 → Fin L, (a q : K) * sixExpMonomial α (fun j ↦ (q j : ℕ)) u = 0 := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hent (u : Fin 3 → Fin M) (q : Fin 2 → Fin L) := isIntegral_and_house_mul_sixExpMonomial hint
    hmH hαH (L := L) (B := M) (fun j ↦ (q j).isLt.le) (fun k ↦ (u k).isLt.le)
  let aMat : Matrix (Fin 3 → Fin M) (Fin 2 → Fin L) (𝓞 K) := fun u q ↦ ⟨(m : K) ^ (6 * L * M) *
    sixExpMonomial α (fun j ↦ (q j : ℕ)) (fun k ↦ (u k : ℕ)), (hent u q).1⟩
  have hcard_lt : Module.finrank ℚ K * Fintype.card (Fin 3 → Fin M) < Fintype.card (Fin 2 → Fin L)
    := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    nlinarith [one_le_pow₀ hM (n := 3)]
  obtain ⟨a, ha0, hax, hale⟩ := NumberField.exists_ne_zero_int_vec_abs_le_of_house_le aMat
    (one_le_pow₀ hH) hcard_lt (fun u q ↦ (hent u q).2)
  refine ⟨a, ha0, fun q ↦ (hale q).trans ?_, fun u hu ↦ ?_⟩
  · simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbase : 1 ≤ 3 * ((L ^ 2 : ℕ) : ℝ) * H ^ (6 * L * M) := by
      have hL2 : (1 : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hL
      nlinarith [one_le_pow₀ hH (n := 6 * L * M)]
    have hexp_le : (Module.finrank ℚ K * (M ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - Module.finrank ℚ K * (M ^
      3 : ℕ)) ≤ 1 := by
      have h2 : (2 * (Module.finrank ℚ K * M ^ 3) : ℝ) ≤ (L ^ 2 : ℝ) := by
        exact_mod_cast (by nlinarith : 2 * (Module.finrank ℚ K * M ^ 3) ≤ L ^ 2)
      have hpos : (0 : ℝ) < (Module.finrank ℚ K * M ^ 3 : ℕ) := by
        exact_mod_cast Nat.mul_pos hd (pow_pos (by omega) 3)
      push_cast at h2 hpos ⊢
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    refine ((Real.rpow_le_rpow_of_exponent_le hbase hexp_le).trans_eq (Real.rpow_one _)).trans_eq ?_
    push_cast
    ring
  · have hrow := NumberField.sum_mul_intCast_eq_zero_of_mulVec_eq_zero hax fun k ↦ ⟨u k, hu k⟩
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero (6 * L * M) (Int.cast_ne_zero.mpr hm))
    rw [← hrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (m : K) ^ (6 * L * M) * ((a q : K) * sixExpMonomial α (fun j ↦ (q j : ℕ)) u) = ((m : K) ^
      (6 * L * M) * sixExpMonomial α (fun j ↦ (q j : ℕ)) u) * (a q : K)
    ring
private theorem exp_sum_fin_of_norm_le_sq_inv {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] F q‖ = ‖q‖) {ι : Type*} (s : Finset ι) (g : ι → F) (hg : ∀ i ∈ s, ‖g i‖ ≤ (p : ℝ) ^ (-2 :
    ℤ)) : NormedSpace.exp (∑ i ∈ s, g i) = ∏ i ∈ s, NormedSpace.exp (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [NormedSpace.exp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, exp_add_of_norm_le_sq_inv hnorm (hg a
      (Finset.mem_insert_self a s)) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by
      positivity) fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), ih (fun i hi ↦ hg i
      (Finset.mem_insert_of_mem hi))]
private theorem map_sixExpMonomial_padic {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra ℚ_[p] F]
    (hnorm : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] F q‖ = ‖q‖) {R : Type*} [CommRing R] (ιF : R →+* F)
    {x : Fin 2 → F} (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ (-2 : ℤ)) {y : Fin 3 → F} (hy : ∀ k, ‖y k‖ ≤ 1)
    {α : Fin 2 → Fin 3 → R} (hα : ∀ j k, ιF (α j k) = NormedSpace.exp (x j * y k))
    (q : Fin 2 → ℕ) (u : Fin 3 → ℕ) : ιF (sixExpMonomial α q u) =
      NormedSpace.exp ((∑ j : Fin 2, (q j : F) * x j) * (∑ k : Fin 3, (u k : F) * y k)) := by
  have hxy_norm : ∀ j k, ‖x j * y k‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun j k ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy k)).trans (hx j)
  have hterm_norm : ∀ j k, ‖((q j * u k : ℕ) : F) * (x j * y k)‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun j k ↦
    by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F
        _)).trans (hxy_norm j k)
  have hrow_norm : ∀ j, ‖∑ k : Fin 3, ((q j * u k : ℕ) : F) * (x j * y k)‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
    fun j ↦ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦
    hterm_norm j k
  have hbilin : (∑ j : Fin 2, (q j : F) * x j) * (∑ k : Fin 3, (u k : F) * y k) = ∑ j : Fin 2, ∑ k :
    Fin 3, ((q j * u k : ℕ) : F) * (x j * y k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hbilin, exp_sum_fin_of_norm_le_sq_inv hnorm Finset.univ _ (fun j _ ↦ hrow_norm j)]
  simp only [sixExpMonomial, map_prod, map_pow, hα]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [exp_sum_fin_of_norm_le_sq_inv hnorm Finset.univ _ (fun k _ ↦ hterm_norm j k)]
  exact Finset.prod_congr rfl fun k _ ↦ (exp_natCast_mul_of_norm_le_sq_inv hnorm (hxy_norm j k) (q j
    * u k)).symm
/-- **Ultrametric Six Exponentials Theorem**: let `F` be a finite-dimensional intermediate field of
`PadicAlgCl p / ℚ_[p]`, let `E` be a number field with a ring homomorphism `ι : E →+* PadicAlgCl p`
landing in `F`, let `x : Fin 2 → F` be `ℚ`-linearly independent with `‖x j‖ ≤ p ^ (-3)`, and let `y
: Fin 3 → F` be `ℚ`-linearly independent with `‖y k‖ ≤ 1`. Then there cannot exist a `2 × 3` matrix
`α : Fin 2 → Fin 3 → E` satisfying `ι (α j k) = NormedSpace.exp (x j * y k)` in `F` for all `j` and
`k`. -/
theorem padic_six_exponentials {p : ℕ} [hp : Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl
    p)) [FiniteDimensional ℚ_[p] F] {E : Type*} [Field E] [NumberField E] (ι : E →+* PadicAlgCl p)
    (hιF : ∀ e : E, ι e ∈ F) {x : Fin 2 → F} (hx_lin : LinearIndependent ℚ x) (hx_norm : ∀ j, ‖x j‖
    ≤ (p : ℝ) ^ (-3 : ℤ)) {y : Fin 3 → F} (hy_lin : LinearIndependent ℚ y) (hy_norm : ∀ k, ‖y k‖ ≤
    1) {α : Fin 2 → Fin 3 → E} (hα : ∀ j k, (⟨ι (α j k), hιF (α j k)⟩ : F) = NormedSpace.exp (x j *
    y k)) : False := by
  classical
  let _ : IsUltrametricDist F := isUltrametricDist_intermediateField F
  have : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hnorm : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] F q‖ = ‖q‖ := norm_algebraMap_intermediateField F
  have : CharZero F := charZero_of_padic_algebra p
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let _ : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with non_trivial := ⟨algebraMap ℚ_[p] F (p : ℚ_[p])⁻¹, by
        rwa [map_inv₀, norm_inv, hnorm, Padic.norm_p, inv_inv]⟩ }
  let ιF : E →+* F := ι.codRestrict F.toSubring hιF
  have hp_pos : (0 : ℝ) < p := by linarith
  have hx_sq : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun j ↦ (hx_norm j).trans (zpow_le_zpow_right₀
    hp_gt1.le (by omega))
  let d : ℕ := Module.finrank ℚ E
  have hd : 1 ≤ d := Module.finrank_pos
  obtain ⟨m, hm, hmS⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun q : Fin 2 × Fin 3 ↦ α
    q.1 q.2)
  have hm_int : ∀ j k, IsIntegral ℤ ((m : E) * α j k) := fun j k ↦ by
    simpa only [zsmul_eq_mul] using hmS (α j k) (Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _,
      rfl⟩)
  let H : ℝ := 1 + |(m : ℝ)| + ∑ j : Fin 2, ∑ k : Fin 3, NumberField.house ((m : E) * α j k)
  have hsum_nn : 0 ≤ ∑ j : Fin 2, ∑ k : Fin 3, NumberField.house ((m : E) * α j k) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
  have hH_ge1 : 1 ≤ H := by linarith [hsum_nn, abs_nonneg (m : ℝ)]
  have hmH : |(m : ℝ)| ≤ H := by linarith
  have hαH : ∀ j k, NumberField.house ((m : E) * α j k) ≤ H := fun j k ↦ by
    have h1 := Finset.single_le_sum (f := fun k' : Fin 3 ↦ NumberField.house ((m : E) * α j k'))
      (fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun j' : Fin 2 ↦ ∑ k' : Fin 3, NumberField.house ((m : E)
      * α j' k')) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _)
      (Finset.mem_univ j)
    linarith [abs_nonneg (m : ℝ)]
  let c_Y : ℝ := 6 + 12 * Real.log H
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  let K_tot : ℝ := 2 * (d : ℝ) ^ 2 * c_Y / Real.log p
  let t : ℕ := ⌈K_tot⌉₊ + 1
  let M : ℕ := t ^ 2
  let L : ℕ := 2 * d * t ^ 3
  have ht_pos : 1 ≤ t := by omega
  have hM_pos : 1 ≤ M := one_le_pow₀ ht_pos
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hd) (pow_pos ht_pos 3)
  have hcard : 2 * d * M ^ 3 ≤ L ^ 2 := by
    dsimp only [M, L]
    nlinarith [Nat.one_le_pow 6 t ht_pos]
  obtain ⟨a, ha0, ha_bound, hzero_M⟩ := exists_sixExp_auxiliary α hm hH_ge1 hm_int hmH hαH hL_pos
    hM_pos hcard
  let θ : (Fin 2 → Fin L) → F := fun q ↦ ∑ j : Fin 2, ((q j : ℕ) : F) * x j
  have hθ_norm : ∀ q, ‖θ q‖ ≤ (p : ℝ) ^ (-3 : ℤ) := fun q ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F
        _)).trans (hx_norm j)
  let c : ℕ → F := fun n ↦ (n.factorial : F)⁻¹ * ∑ q : Fin 2 → Fin L, (a q : F) * θ q ^ n
  have hc_bound : ∀ n, ‖c n‖ * (p : ℝ) ^ n ≤ ((p : ℝ)⁻¹) ^ n := fun n ↦ by
    have hsum_norm : ‖∑ q : Fin 2 → Fin L, (a q : F) * θ q ^ n‖ ≤ ((p : ℝ) ^ (-3 : ℤ)) ^ n :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ ↦ by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) ((IsUltrametricDist.norm_intCast_le_norm_one (a
          q)).trans_eq norm_one)).trans (pow_le_pow_left₀ (norm_nonneg _) (hθ_norm q) n)
    rcases eq_or_ne n 0 with rfl | hn0
    · dsimp only [c]
      rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one, pow_zero]
      simpa only [pow_zero] using hsum_norm
    · rw [norm_mul, norm_inv, norm_natCast_eq_padic_norm hnorm,
        Padic.norm_natCast_eq_zpow n.factorial_ne_zero, zpow_neg, inv_inv]
      have hfac_le : (p : ℝ) ^ (padicValNat p n.factorial : ℤ) ≤ (p : ℝ) ^ (n : ℤ) := by
        refine zpow_le_zpow_right₀ hp_gt1.le ?_
        have h := padicValNat_factorial_le_pred (p := p) (by omega : 1 ≤ n)
        omega
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hfac_le hsum_norm (norm_nonneg _) (by
        positivity)) (by positivity)).trans_eq ?_
      rw [← zpow_natCast (p : ℝ) n, ← zpow_natCast ((p : ℝ) ^ (-3 : ℤ)), ← zpow_mul, ← zpow_add₀
        hp_pos.ne', ← zpow_add₀ hp_pos.ne', ← zpow_neg_one, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ←
        zpow_mul]
      congr 1
      omega
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hc_M1 : ∀ n, ‖c n‖ * (p : ℝ) ^ n ≤ 1 := fun n ↦ (hc_bound n).trans (pow_le_one₀ (by
    positivity) hpinv_lt1.le)
  have hc_tend : Tendsto (fun n ↦ ‖c n‖ * (p : ℝ) ^ n) atTop (𝓝 0) := squeeze_zero (fun _ ↦
    mul_nonneg (norm_nonneg _) (by positivity)) hc_bound (tendsto_pow_atTop_nhds_zero_of_lt_one (by
    positivity) hpinv_lt1)
  have hc_eval : ∀ z : F, ‖z‖ ≤ 1 → ∑' n : ℕ, c n * z ^ n = ∑ q : Fin 2 → Fin L, (a q : F) *
    NormedSpace.exp (θ q * z) := fun z hz ↦ by
      have hhas : HasSum (fun n : ℕ ↦ ∑ q : Fin 2 → Fin L, (a q : F) * ((θ q * z) ^ n / (n.factorial
        : F))) (∑ q : Fin 2 → Fin L, (a q : F) * NormedSpace.exp (θ q * z)) := hasSum_sum fun q _ ↦
        by
          have hθz : ‖θ q * z‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
            rw [norm_mul]
            exact ((mul_le_of_le_one_right (norm_nonneg _) hz).trans (hθ_norm q)).trans
              (zpow_le_zpow_right₀ hp_gt1.le (by omega))
          exact (hasSum_exp_of_norm_le_sq_inv hnorm hθz).mul_left (a q : F)
      rw [← hhas.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      dsimp only [c]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [mul_pow, div_eq_mul_inv]
      ring
  let zLat : (Fin 3 → ℕ) → F := fun u ↦ ∑ k : Fin 3, (u k : F) * y k
  have hzLat_norm : ∀ u, ‖zLat u‖ ≤ 1 := fun u ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F
        _)).trans (hy_norm k)
  have heval_lat : ∀ u : Fin 3 → ℕ, ∑' n : ℕ, c n * zLat u ^ n = ιF (∑ q : Fin 2 → Fin L, (a q : E)
    * sixExpMonomial α (fun j ↦ (q j : ℕ)) u) := fun u ↦ by
    rw [hc_eval (zLat u) (hzLat_norm u), map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [map_mul, map_intCast, map_sixExpMonomial_padic hnorm ιF hx_sq hy_norm hα]
  have hc_nontriv : ∃ k, c k ≠ 0 := by
    have hθ_inj : Set.InjOn θ (Finset.univ : Finset (Fin 2 → Fin L)) := fun _ _ _ _ hq ↦
      funext fun j ↦ Fin.ext (congrFun (injective_sum_natCast_mul_charZero hx_lin hq) j)
    have ha_ex : ∃ q ∈ (Finset.univ : Finset (Fin 2 → Fin L)), (a q : F) ≠ 0 := by
      obtain ⟨q, hq⟩ := Function.ne_iff.mp ha0
      exact ⟨q, Finset.mem_univ q, Int.cast_ne_zero.mpr hq⟩
    obtain ⟨k, -, hk_ne⟩ := TauCeti.exists_lt_card_sum_mul_pow_ne_zero hθ_inj ha_ex
    exact ⟨k, mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) hk_ne⟩
  have hcard_zLat : ∀ K : ℕ, (Finset.univ.image fun u : Fin 3 → Fin K ↦ zLat (fun k ↦ (u k :
    ℕ))).card = K ^ 3 := fun K ↦ by
      have hinj : Function.Injective (fun u : Fin 3 → Fin K ↦ zLat (fun k ↦ (u k : ℕ))) := fun _ _
        hu ↦ funext fun k ↦ Fin.ext (congrFun (injective_sum_natCast_mul_charZero hy_lin hu) k)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
      simp
  have hex_lat : ∃ u : Fin 3 → ℕ, ∑' n : ℕ, c n * zLat u ^ n ≠ 0 := by
    obtain ⟨z₀, hz₀_le1, hz₀_ne⟩ := exists_norm_le_tsum_mul_pow_ne_zero hp_pos zero_lt_one hp_gt1.le
      zero_le_one hc_tend hc_M1 hc_nontriv
    by_contra hall
    push Not at hall
    have hle_pow : ∀ B : ℕ, ‖∑' n : ℕ, c n * z₀ ^ n‖ ≤ ((p : ℝ)⁻¹) ^ B := fun B ↦ by
      have hsch := norm_tsum_mul_pow_le_of_finset_eq_zero zero_le_one hp_gt1 zero_le_one hc_tend
        hc_M1 (Finset.univ.image fun u : Fin 3 → Fin (B + 1) ↦ zLat (fun k ↦ (u k : ℕ)))
        (fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨_, -, rfl⟩
          exact hzLat_norm _)
        (fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨_, -, rfl⟩
          exact hall _) hz₀_le1
      rw [hcard_zLat (B + 1), one_div, mul_one] at hsch
      exact hsch.trans (pow_le_pow_of_le_one (by positivity) hpinv_lt1.le ((Nat.le_succ B).trans
        (Nat.le_self_pow (by omega) (B + 1))))
    exact hz₀_ne (norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpinv_lt1) (Eventually.of_forall
      hle_pow)) (norm_nonneg _)))
  obtain ⟨u_ex, hu_ex⟩ := hex_lat
  have hP : ∃ S : ℕ, ∃ u : Fin 3 → ℕ, (∀ k, u k ≤ S) ∧ ∑' n : ℕ, c n * zLat u ^ n ≠ 0 := by
    refine ⟨max (u_ex 0) (max (u_ex 1) (u_ex 2)), u_ex, fun k ↦ ?_, hu_ex⟩
    fin_cases k
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  let S : ℕ := Nat.find hP
  obtain ⟨u₀, hu₀_le, hu₀_ne⟩ := Nat.find_spec hP
  have hMS : M ≤ S := by
    by_contra hlt
    have hzero_u₀ := hzero_M u₀ fun k ↦ lt_of_le_of_lt (hu₀_le k) (Nat.lt_of_not_le hlt)
    exact hu₀_ne (by rw [heval_lat u₀, hzero_u₀, map_zero])
  have hS_pos : 1 ≤ S := le_trans hM_pos hMS
  have hzero_S : ∀ u : Fin 3 → ℕ, (∀ k, u k < S) → ∑' n : ℕ, c n * zLat u ^ n = 0 := fun u hu ↦ by
    by_contra hne
    exact Nat.find_min hP (m := S - 1) (by omega) ⟨u, fun k ↦ Nat.le_sub_one_of_lt (hu k), hne⟩
  let y₀ : E := ∑ q : Fin 2 → Fin L, (a q : E) * sixExpMonomial α (fun j ↦ (q j : ℕ)) u₀
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hu₀_ne ((heval_lat u₀).trans (congrArg ιF h0 |>.trans (map_zero
    ιF)))
  have hy₀_padic : ‖ι y₀‖ ≤ ((p : ℝ)⁻¹) ^ (S ^ 3) := by
    have hsch := norm_tsum_mul_pow_le_of_finset_eq_zero zero_le_one hp_gt1 zero_le_one hc_tend hc_M1
      (Finset.univ.image fun u : Fin 3 → Fin S ↦ zLat (fun k ↦ (u k : ℕ)))
      (fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨_, -, rfl⟩
        exact hzLat_norm _)
      (fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨u, -, rfl⟩
        exact hzero_S (fun k ↦ (u k : ℕ)) fun k ↦ (u k).isLt) (hzLat_norm u₀)
    rwa [hcard_zLat S, one_div, mul_one, heval_lat u₀] at hsch
  let Y₀ : E := ∑ q : Fin 2 → Fin L, (a q : E) * ((m : E) ^ (6 * L * S) * sixExpMonomial α
    (fun j ↦ (q j : ℕ)) u₀)
  have hY₀_eq : Y₀ = (m : E) ^ (6 * L * S) * y₀ := (Finset.mul_sum _ _ _).trans (Finset.sum_congr
    rfl fun _ _ ↦ by ring) |>.symm
  have hY₀_ne : Y₀ ≠ 0 := hY₀_eq ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hm)) hy₀_ne
  have hY₀_int : IsIntegral ℤ Y₀ := IsIntegral.sum _ fun q _ ↦ (isIntegral_intCast _).mul
    (isIntegral_and_house_mul_sixExpMonomial hm_int hmH hαH (L := L) (B := S) (fun j ↦ (q
    j).isLt.le) hu₀_le).1
  have hY₀_padic : ‖ι Y₀‖ ≤ Real.exp (-Real.log p * (S : ℝ) ^ 3) := by
    have hm_padic : ‖ι (m : E)‖ ≤ 1 := by
      rw [map_intCast, ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, PadicAlgCl.norm_extends]
      exact Padic.norm_int_le_one m
    rw [hY₀_eq, map_mul, map_pow, norm_mul, norm_pow]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hm_padic)).trans
      hy₀_padic).trans_eq ?_
    rw [inv_pow, ← Real.exp_log (pow_pos hp_pos (S ^ 3)), Real.log_pow, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hY₀_house_max : max 1 (NumberField.house Y₀) ≤ Real.exp (c_Y * L * S) := by
    refine max_le (Real.one_le_exp (mul_nonneg (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by
      norm_num) (Real.log_nonneg hH_ge1))) (Nat.cast_nonneg L)) (Nat.cast_nonneg S))) ?_
    have h3L4 : 3 * (L : ℝ) ^ 4 ≤ Real.exp (6 * L * S) := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hLe : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
      calc 3 * (L : ℝ) ^ 4 ≤ Real.exp 2 * (Real.exp L) ^ 4 := by gcongr
        _ = Real.exp (2 + 4 * L) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            ring_nf
        _ ≤ Real.exp (6 * L * S) := Real.exp_le_exp.mpr
            (by nlinarith [show (1 : ℝ) ≤ L by exact_mod_cast hL_pos,
              show (1 : ℝ) ≤ S by exact_mod_cast hS_pos])
    have hH12 : H ^ (12 * L * S) = Real.exp (12 * Real.log H * L * S) := by
      rw [← Real.exp_log (pow_pos (by linarith) _), Real.log_pow]
      push_cast
      ring_nf
    calc NumberField.house Y₀
      _ ≤ ∑ q : Fin 2 → Fin L, NumberField.house ((a q : E) * ((m : E) ^ (6 * L * S) *
        sixExpMonomial α (fun j ↦ (q j : ℕ)) u₀)) := NumberField.house_sum_le_sum_house _ _
      _ ≤ ∑ _q : Fin 2 → Fin L, (3 * (L : ℝ) ^ 2 * H ^ (6 * L * S)) * H ^ (6 * L * S) := by
          refine Finset.sum_le_sum fun q _ ↦ (NumberField.house_mul_le _ _).trans ?_
          rw [NumberField.house_intCast, Int.cast_abs]
          exact mul_le_mul ((ha_bound q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH_ge1
            (Nat.mul_le_mul_left (6 * L) hMS)) (by positivity)))
            (isIntegral_and_house_mul_sixExpMonomial hm_int hmH hαH (L := L) (B := S) (fun j ↦ (q
            j).isLt.le) hu₀_le).2 (NumberField.house_nonneg _) (by positivity)
      _ = 3 * (L : ℝ) ^ 4 * H ^ (12 * L * S) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (6 * L * S) * Real.exp (12 * Real.log H * L * S) := hH12 ▸ by gcongr
      _ = Real.exp (c_Y * L * S) := by
          rw [← Real.exp_add]
          dsimp only [c_Y]
          ring_nf
  have hliouv := one_le_norm_padicAlgCl_mul_max_one_house_pow ι hY₀_ne hY₀_int
  have hprod_le : ‖ι Y₀‖ * (max 1 (NumberField.house Y₀)) ^ d ≤ Real.exp ((d : ℝ) * c_Y * L * S -
    Real.log p * (S : ℝ) ^ 3) := by
    refine (mul_le_mul hY₀_padic (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hY₀_house_max d)
      (pow_nonneg (le_max_of_le_left zero_le_one) d) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  have hexp_neg : (d : ℝ) * c_Y * L * S - Real.log p * (S : ℝ) ^ 3 < 0 := by
    have ht_gt : K_tot < (t : ℝ) := (Nat.le_ceil K_tot).trans_lt (by
      dsimp only [t]
      push_cast
      linarith)
    have hmul_K : 2 * (d : ℝ) ^ 2 * c_Y < Real.log p * (t : ℝ) := by
      have hLHS : Real.log p * K_tot = 2 * (d : ℝ) ^ 2 * c_Y := by
        dsimp only [K_tot]
        field_simp [hlogp_pos.ne']
      linarith [mul_lt_mul_of_pos_left ht_gt hlogp_pos]
    have ht4_le : (t : ℝ) ^ 4 ≤ (S : ℝ) ^ 2 := by
      have hMS_R : (t : ℝ) ^ 2 ≤ (S : ℝ) := by simpa [M] using (Nat.cast_le (α := ℝ)).mpr hMS
      nlinarith
    have hlt_S2 : (d : ℝ) * c_Y * (L : ℝ) < Real.log p * (S : ℝ) ^ 2 :=
      calc (d : ℝ) * c_Y * (L : ℝ) = (2 * (d : ℝ) ^ 2 * c_Y) * (t : ℝ) ^ 3 := by
            dsimp only [L]
            push_cast
            ring
        _ < (Real.log p * (t : ℝ)) * (t : ℝ) ^ 3 := mul_lt_mul_of_pos_right hmul_K (pow_pos
          (Nat.cast_pos.mpr ht_pos) 3)
        _ = Real.log p * (t : ℝ) ^ 4 := by ring
        _ ≤ Real.log p * (S : ℝ) ^ 2 := mul_le_mul_of_nonneg_left ht4_le hlogp_pos.le
    nlinarith [mul_lt_mul_of_pos_right hlt_S2 (Nat.cast_pos.mpr hS_pos)]
  linarith [hliouv.trans hprod_le, Real.exp_lt_one_iff.mpr hexp_neg]
/-- `ℚ`-linear independence of `log_p(ℓ_0), log_p(ℓ_1), log_p(ℓ_2)` for three distinct rational
primes `ℓ_i` satisfying `‖(ℓ_i : ℚ_[p]) - 1‖ ≤ p ^ (-2)`. -/
theorem linearIndependent_padic_log_primes {p : ℕ} [Fact p.Prime] {ℓ : Fin 3 → ℕ} (hprime : ∀ i, (ℓ
    i).Prime) (hinj : Function.Injective ℓ) (hnorm : ∀ i, ‖((ℓ i : ℕ) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2
    : ℤ)) : LinearIndependent ℚ (fun i : Fin 3 ↦ NormedSpace.log ((ℓ i : ℕ) : ℚ_[p])) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  let D : ℕ := ∏ i : Fin 3, (q i).den
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (q i).den_nz
  let m : Fin 3 → ℤ := fun i ↦ (q i).num * ↑(∏ j ∈ Finset.univ.erase i, (q j).den)
  have hm_cast : ∀ i : Fin 3, (m i : ℚ) = (D : ℚ) * q i := fun i ↦ by
    have hq_num : ((q i).num : ℚ) = q i * ((q i).den : ℚ) := (div_eq_iff (Nat.cast_ne_zero.mpr (q
      i).den_nz)).mp (q i).num_div_den
    dsimp only [m, D]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ i)]
    push_cast
    rw [hq_num]
    ring
  have hm_sum : ∑ i : Fin 3, (m i : ℚ_[p]) * NormedSpace.log ((ℓ i : ℕ) : ℚ_[p]) = 0 := by
    have hmul := congrArg ((D : ℚ_[p]) * ·) hq
    rw [mul_zero, Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
    have hcast : (m i : ℚ_[p]) = (D : ℚ_[p]) * (q i : ℚ_[p]) := by exact_mod_cast hm_cast i
    rw [Rat.smul_def, hcast, mul_assoc]
  let a : Fin 3 → ℕ := fun i ↦ (m i).toNat
  let b : Fin 3 → ℕ := fun i ↦ (-m i).toNat
  have hab_sub : ∀ i, (m i : ℚ_[p]) = (a i : ℚ_[p]) - (b i : ℚ_[p]) := fun i ↦ by
    have hz : m i = (a i : ℤ) - (b i : ℤ) := by
      dsimp only [a, b]
      omega
    exact_mod_cast hz
  have hab_eq : ∑ i : Fin 3, (a i : ℚ_[p]) * NormedSpace.log ((ℓ i : ℕ) : ℚ_[p]) = ∑ i : Fin 3, (b i
    : ℚ_[p]) * NormedSpace.log ((ℓ i : ℕ) : ℚ_[p]) := by
    refine sub_eq_zero.mp (Eq.trans ?_ hm_sum)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hab_sub i, sub_mul]
  have hlog_norm : ∀ i, ‖NormedSpace.log ((ℓ i : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun i ↦
    (norm_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hnorm i)).trans_le (hnorm i)
  have hexp_prod : ∀ c : Fin 3 → ℕ, NormedSpace.exp (∑ i : Fin 3, (c i : ℚ_[p]) * NormedSpace.log
    ((ℓ i : ℕ) : ℚ_[p])) = ((∏ i : Fin 3, ℓ i ^ c i : ℕ) : ℚ_[p]) := fun c ↦ by
    have hterm : ∀ i, ‖(c i : ℚ_[p]) * NormedSpace.log ((ℓ i : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
      fun i ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one (c i))).trans (hlog_norm
        i)
    have h01 : ‖(c 0 : ℚ_[p]) * NormedSpace.log ((ℓ 0 : ℕ) : ℚ_[p]) + (c 1 : ℚ_[p]) *
      NormedSpace.log ((ℓ 1 : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) := (Padic.nonarchimedean _ _).trans
      (max_le (hterm 0) (hterm 1))
    rw [Fin.sum_univ_three, Fin.prod_univ_three, exp_add_of_norm_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) h01
      (hterm 2), exp_add_of_norm_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hterm 0) (hterm 1)]
    simp only [exp_natCast_mul_of_norm_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hlog_norm _),
      exp_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hnorm _), Nat.cast_mul, Nat.cast_pow]
  have hprod_nat : ∏ i : Fin 3, ℓ i ^ a i = ∏ i : Fin 3, ℓ i ^ b i := Nat.cast_injective (R :=
    ℚ_[p]) ((hexp_prod a).symm.trans (congrArg NormedSpace.exp hab_eq |>.trans (hexp_prod b)))
  intro i
  have hfac := congrArg (fun n : ℕ ↦ n.factorization (ℓ i)) hprod_nat
  have hfac_eval : ∀ c : Fin 3 → ℕ, (∏ j : Fin 3, ℓ j ^ c j).factorization (ℓ i) = c i := fun c ↦ by
    rw [Nat.factorization_prod fun j _ ↦ pow_ne_zero _ (hprime j).ne_zero]
    change Finsupp.lapply (R := ℕ) (ℓ i) (∑ j : Fin 3, (ℓ j ^ c j).factorization) = c i
    rw [map_sum]
    simp only [Finsupp.lapply_apply, (hprime _).factorization_pow]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hinj.ne hji]) (by simp)]
    simp
  rw [hfac_eval a, hfac_eval b] at hfac
  have hmi : m i = 0 := by
    dsimp only [a, b] at hfac
    omega
  have hqi : (D : ℚ) * q i = 0 := by exact_mod_cast (hm_cast i).symm.trans (by simp [hmi])
  exact (mul_eq_zero.mp hqi).resolve_left (Nat.cast_ne_zero.mpr hD_ne)
/-- **Rational Logarithm Ratio from Ultrametric Six Exponentials**: if three distinct primes `ℓ_0,
ℓ_1, ℓ_2` satisfy `‖(ℓ_0 : ℚ_[p]) - 1‖ = p ^ (-B₁)` (`B₁ ≥ 3`) and `‖(ℓ_i : ℚ_[p]) - 1‖ ≤ p ^
(-B₁)`, and if `α₀ ∈ F` (`‖α₀ - 1‖ ≤ p ^ (-3)`) has `ℤ`-integral powers `α_v i = exp ((log ℓ_i / log
ℓ_0) * log α₀)` in `F`, then `log α₀ / log ℓ_0 ∈ ℚ`. -/
theorem exists_rat_log_eq_mul_log_prime {p : ℕ} [hp : Fact p.Prime] (F : IntermediateField ℚ_[p]
    (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] {B₁ : ℕ} (hB₁ : 3 ≤ B₁) {ℓ_vec : Fin 3 → ℕ} (hprime
    : ∀ i, (ℓ_vec i).Prime) (hinj : Function.Injective ℓ_vec) (hnorm0 : ‖((ℓ_vec 0 : ℕ) : ℚ_[p]) -
    1‖ = (p : ℝ) ^ (-(B₁ : ℤ))) (hnorm_le : ∀ i, ‖((ℓ_vec i : ℕ) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(B₁ :
    ℤ))) {α₀ : F} (hα₀_sub : ‖α₀ - 1‖ ≤ (p : ℝ) ^ (-3 : ℤ)) {α_v : Fin 3 → F} (hα_int : ∀ i,
    IsIntegral ℤ (α_v i : PadicAlgCl p)) (hα_exp : ∀ i, α_v i = NormedSpace.exp (algebraMap ℚ_[p] F
    (NormedSpace.log ((ℓ_vec i : ℕ) : ℚ_[p]) / NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])) *
    NormedSpace.log α₀)) : ∃ q : ℚ, NormedSpace.log α₀ = (q : F) * algebraMap ℚ_[p] F
    (NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])) := by
  let _ : IsUltrametricDist F := isUltrametricDist_intermediateField F
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hnormF := norm_algebraMap_intermediateField F
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hℓ_sq : ∀ i, ‖((ℓ_vec i : ℕ) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun i ↦ (hnorm_le i).trans
    (zpow_le_zpow_right₀ hp_gt1.le (by omega))
  have hlog0_norm : ‖NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(B₁ : ℤ)) :=
    (norm_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hℓ_sq 0)).trans hnorm0
  have hlog0_ne : NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (hlog0_norm ▸
    (zpow_pos hp_pos _).ne')
  have hα₀_sq : ‖α₀ - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := hα₀_sub.trans (zpow_le_zpow_right₀ hp_gt1.le (by
    omega))
  have hlog_α₀_norm : ‖NormedSpace.log α₀‖ ≤ (p : ℝ) ^ (-3 : ℤ) :=
    (norm_log_of_norm_sub_one_le_sq_inv hnormF hα₀_sq).trans_le hα₀_sub
  let t_vec : Fin 3 → ℚ_[p] := fun i ↦ NormedSpace.log ((ℓ_vec i : ℕ) : ℚ_[p]) / NormedSpace.log
    ((ℓ_vec 0 : ℕ) : ℚ_[p])
  have ht_norm : ∀ i, ‖t_vec i‖ ≤ 1 := fun i ↦ by
    dsimp only [t_vec]
    rw [norm_div, hlog0_norm, div_le_one (zpow_pos hp_pos _)]
    exact (norm_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hℓ_sq i)).trans_le (hnorm_le i)
  have ht_exp : ∀ i, NormedSpace.exp (t_vec i * NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])) = ((ℓ_vec i
    : ℕ) : ℚ_[p]) := fun i ↦ by
    dsimp only [t_vec]
    rw [div_mul_cancel₀ _ hlog0_ne]
    exact exp_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hℓ_sq i)
  let E_six : IntermediateField ℚ (PadicAlgCl p) := IntermediateField.adjoin ℚ (Set.range fun i :
    Fin 3 ↦ (α_v i : PadicAlgCl p))
  have _ : Finite (Set.range fun i : Fin 3 ↦ (α_v i : PadicAlgCl p)) := Set.finite_range _
  have _ : FiniteDimensional ℚ E_six := IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hx⟩ ↦
    hx ▸ (hα_int i).tower_top
  let _ : NumberField E_six := ⟨⟩
  have hE_sub_F : ∀ e : E_six, (e : PadicAlgCl p) ∈ F := by
    have hle : E_six ≤ F.restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact (α_v i).2
    exact fun e ↦ hle e.2
  let x_vec : Fin 2 → F := fun j ↦ if (j : ℕ) = 0 then algebraMap ℚ_[p] F (NormedSpace.log ((ℓ_vec 0
    : ℕ) : ℚ_[p])) else NormedSpace.log α₀
  let y_vec : Fin 3 → F := fun i ↦ algebraMap ℚ_[p] F (t_vec i)
  have hy_lin : LinearIndependent ℚ y_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hqp : ∑ i : Fin 3, c i • NormedSpace.log ((ℓ_vec i : ℕ) : ℚ_[p]) = 0 := by
      have hmap : algebraMap ℚ_[p] F (∑ i : Fin 3, (c i : ℚ_[p]) * t_vec i) = 0 := by
        rw [map_sum]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc
        rw [map_mul, map_ratCast, Rat.smul_def]
      have hzero := (RingHom.injective (algebraMap ℚ_[p] F)) (hmap.trans (map_zero _).symm)
      have hmul := congrArg (· * NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])) hzero
      rw [zero_mul, Finset.sum_mul] at hmul
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
      dsimp only [t_vec]
      rw [Rat.smul_def, mul_assoc, div_mul_cancel₀ _ hlog0_ne]
    exact Fintype.linearIndependent_iff.mp (linearIndependent_padic_log_primes hprime hinj hℓ_sq) c
      hqp
  have hx_not_lin : ¬ LinearIndependent ℚ x_vec := fun hx_lin ↦ by
    have hx_norm : ∀ j, ‖x_vec j‖ ≤ (p : ℝ) ^ (-3 : ℤ) := fun j ↦ by
      fin_cases j
      · change ‖algebraMap ℚ_[p] F (NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-3 : ℤ)
        rw [hnormF, hlog0_norm]
        exact zpow_le_zpow_right₀ hp_gt1.le (by omega)
      · exact hlog_α₀_norm
    have hy_norm : ∀ i, ‖y_vec i‖ ≤ 1 := fun i ↦ (hnormF (t_vec i)).trans_le (ht_norm i)
    let α_mat : Fin 2 → Fin 3 → E_six := fun j i ↦ if (j : ℕ) = 0 then ((ℓ_vec i : ℕ) : E_six) else
      ⟨(α_v i : PadicAlgCl p), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    exact padic_six_exponentials F E_six.val.toRingHom hE_sub_F hx_lin hx_norm hy_lin hy_norm (α :=
      α_mat) fun j i ↦ by
        apply Subtype.ext
        fin_cases j
        · have hprod_norm : ‖t_vec i * NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])‖ ≤
              (p : ℝ) ^ (-2 : ℤ) := by
            dsimp only [t_vec]
            rw [div_mul_cancel₀ _ hlog0_ne]
            exact (norm_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) (hℓ_sq i)).trans_le
              (hℓ_sq i)
          have hexp_eq : NormedSpace.exp (algebraMap ℚ_[p] F (NormedSpace.log ((ℓ_vec 0 : ℕ) :
            ℚ_[p])) * algebraMap ℚ_[p] F (t_vec i)) = ((ℓ_vec i : ℕ) : F) := by
            rw [mul_comm, ← map_mul, ← algebraMap_padic_exp F hprod_norm, ht_exp i, map_natCast]
          change ((ℓ_vec i : ℕ) : PadicAlgCl p) = (NormedSpace.exp (algebraMap ℚ_[p] F
            (NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])) * algebraMap ℚ_[p] F (t_vec i)) : F)
          rw [hexp_eq]
          simp
        · change (α_v i : PadicAlgCl p) =
            (NormedSpace.exp (NormedSpace.log α₀ * algebraMap ℚ_[p] F (t_vec i)) : F)
          rw [mul_comm]
          exact congrArg Subtype.val (hα_exp i)
  rw [Fintype.not_linearIndependent_iff] at hx_not_lin
  obtain ⟨c_lin, hc_sum, j_nz, hcj_nz⟩ := hx_not_lin
  rw [Fin.sum_univ_two] at hc_sum
  have hx0_ne : x_vec 0 ≠ 0 := (map_ne_zero_iff (algebraMap ℚ_[p] F) (RingHom.injective _)).mpr
    hlog0_ne
  have hc1_ne : c_lin 1 ≠ 0 := fun hc1_0 ↦ by
    rw [hc1_0, zero_smul, add_zero, smul_eq_zero] at hc_sum
    have hc0_0 : c_lin 0 = 0 := hc_sum.resolve_right hx0_ne
    fin_cases j_nz
    · exact hcj_nz hc0_0
    · exact hcj_nz hc1_0
  refine ⟨-(c_lin 0 / c_lin 1), ?_⟩
  have hsmul : (c_lin 0 : F) * algebraMap ℚ_[p] F (NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])) + (c_lin
    1 : F) * NormedSpace.log α₀ = 0 := by
    have hx0_def : x_vec 0 = algebraMap ℚ_[p] F (NormedSpace.log ((ℓ_vec 0 : ℕ) : ℚ_[p])) := rfl
    have hx1_def : x_vec 1 = NormedSpace.log α₀ := rfl
    rw [hx0_def, hx1_def, Rat.smul_def, Rat.smul_def] at hc_sum
    exact hc_sum
  have hc1F_ne : (c_lin 1 : F) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
  push_cast
  field_simp [hc1F_ne]
  linear_combination hsmul
/-- `ℤ`-integrality of roots of `X ^ 2 - ιK(a) X + ιK(c) ℓ ^ m = 0` in `PadicAlgCl p`. -/
theorem isIntegral_int_of_quad_rel {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K] (ιK
    : K →+* PadicAlgCl p) {a c : 𝓞 K} {ℓ m : ℕ} {α β : PadicAlgCl p} (hsum : α + β = ιK (a : K))
    (hprod : α * β = ιK (c : K) * (ℓ : PadicAlgCl p) ^ m) : IsIntegral ℤ α ∧ IsIntegral ℤ β := by
  let _ : Algebra (𝓞 K) (PadicAlgCl p) := (ιK.comp (algebraMap (𝓞 K) K)).toAlgebra
  let P : Polynomial (𝓞 K) := Polynomial.X ^ 2 + (Polynomial.C (-a) * Polynomial.X + Polynomial.C (c
    * (ℓ : 𝓞 K) ^ m))
  have hPm : P.Monic := by
    refine (Polynomial.monic_X_pow 2).add_of_left ((Polynomial.degree_add_le _ _).trans_lt ?_)
    rw [Polynomial.degree_X_pow]
    exact max_lt (Polynomial.degree_C_mul_X_le (-a) |>.trans_lt (by norm_num))
      (Polynomial.degree_C_le.trans_lt (by norm_num))
  have hroot : ∀ z : PadicAlgCl p, z ^ 2 - ιK (a : K) * z + ιK (c : K) * (ℓ : PadicAlgCl p) ^ m = 0
    → IsIntegral ℤ z :=
    fun z hz ↦ isIntegral_trans (R := ℤ) (A := 𝓞 K) z ⟨P, hPm, by
      simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      change z ^ 2 + (ιK (algebraMap (𝓞 K) K (-a)) * z + ιK (algebraMap (𝓞 K) K (c * (ℓ : 𝓞 K) ^
        m))) = 0
      simp only [map_neg, map_mul, map_pow, map_natCast]
      linear_combination hz⟩
  refine ⟨hroot α ?_, hroot β ?_⟩
  · rw [← hsum, ← hprod]
    ring
  · rw [← hsum, ← hprod]
    ring
/-- No `ℤ`-integral element `α ∈ PadicAlgCl p` satisfies `α ^ s = ℓ ^ r` for a prime `ℓ` and `r <
0`. -/
theorem not_neg_pow_prime_of_isIntegral {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} (hα : IsIntegral ℤ
    α) {ℓ s : ℕ} (hℓ : ℓ.Prime) {r : ℤ} (hr : r < 0) (hpow : α ^ s = (ℓ : PadicAlgCl p) ^ r) : False
    := by
  set m : ℕ := (-r).toNat
  have hm_pos : 1 ≤ m := by omega
  have hr_eq : r = -(m : ℤ) := by omega
  have hℓ_ne : (ℓ : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hmul_one : α ^ s * (ℓ : PadicAlgCl p) ^ m = 1 := by
    rw [hpow, hr_eq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hℓ_ne)]
  have hinv_eq : (algebraMap ℚ (PadicAlgCl p) (ℓ : ℚ)⁻¹) = α ^ s * (ℓ : PadicAlgCl p) ^ (m - 1) :=
    by
    apply mul_right_cancel₀ hℓ_ne
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos, hmul_one, ← _root_.map_natCast (algebraMap
      ℚ (PadicAlgCl p)) ℓ, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero), map_one]
  have hinv_int_Q : IsIntegral ℤ ((ℓ : ℚ)⁻¹ : ℚ) := (isIntegral_algHom_iff (algebraMap ℚ (PadicAlgCl
    p)).toIntAlgHom (RingHom.injective _)).mp (hinv_eq ▸ (hα.pow s).mul ((isIntegral_natCast ℓ).pow
    (m - 1)))
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hinv_int_Q
  have hz1 : (ℓ : ℤ) * z = 1 := by
    have hq : (ℓ : ℚ) * (z : ℚ) = 1 := by
      rw [← eq_intCast (algebraMap ℤ ℚ) z, hz, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero)]
    exact_mod_cast hq
  exact hℓ.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ⟨z, hz1.symm⟩))
/-- If `ℓ` is unramified in `K` and `α + β = ιK(a)`, `α * β = ℓ ^ (k - 1)`, `α ^ s = ℓ ^ r₀` with
`Nat.Coprime r₀ s` (`s ≥ 1`), then `s = 1`. -/
theorem den_eq_one_of_unramified_prime {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (ιK : K →+* PadicAlgCl p) {ℓ k r₀ s : ℕ} (hℓ : ℓ.Prime) (hunr : ℓ ∉ NumberField.ramifiedPrimes
    K) (hs : 1 ≤ s) (hcop : Nat.Coprime r₀ s) {a : 𝓞 K} {α β : PadicAlgCl p} (hsum : α + β = ιK (a :
    K)) (hprod : α * β = (ℓ : PadicAlgCl p) ^ (k - 1)) (hpow : α ^ s = (ℓ : PadicAlgCl p) ^ r₀) : s
    = 1 := by
  by_contra hs_ne1
  have hs2 : 2 ≤ s := by omega
  let K₀ : IntermediateField ℚ (PadicAlgCl p) := ιK.toRatAlgHom.fieldRange
  let eK : K ≃ₐ[ℚ] K₀ := AlgEquiv.ofInjectiveField ιK.toRatAlgHom
  have _ : FiniteDimensional ℚ K₀ := LinearMap.finiteDimensional_range ιK.toRatAlgHom.toLinearMap
  let a₀ : K₀ := eK (a : K)
  let P₀ : Polynomial K₀ := Polynomial.X ^ 2 + (Polynomial.C (-a₀) * Polynomial.X + Polynomial.C ((ℓ
    : K₀) ^ (k - 1)))
  have hP₀m : P₀.Monic := by
    refine (Polynomial.monic_X_pow 2).add_of_left ((Polynomial.degree_add_le _ _).trans_lt ?_)
    rw [Polynomial.degree_X_pow]
    exact max_lt (Polynomial.degree_C_mul_X_le (-a₀) |>.trans_lt (by norm_num))
      (Polynomial.degree_C_le.trans_lt (by norm_num))
  have hP₀_deg : P₀.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_mul_le.trans (by simp))
    (by simp))))
  have hP₀_aeval : Polynomial.aeval α P₀ = 0 := by
    simp only [P₀, a₀, Polynomial.aeval_add, Polynomial.aeval_X_pow, Polynomial.aeval_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, map_neg]
    change α ^ 2 + (-(ιK (a : K)) * α + (ℓ : PadicAlgCl p) ^ (k - 1)) = 0
    rw [← hsum, ← hprod]
    ring
  have hα_int : IsIntegral K₀ α := ⟨P₀, hP₀m, hP₀_aeval⟩
  let K₁ : IntermediateField K₀ (PadicAlgCl p) := IntermediateField.adjoin K₀ {α}
  have _ : FiniteDimensional K₀ K₁ := IntermediateField.adjoin.finiteDimensional hα_int
  set d : ℕ := Module.finrank K₀ K₁
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_le2 : d ≤ 2 := by
    dsimp only [d, K₁]
    rw [IntermediateField.adjoin.finrank hα_int]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K₀ α hP₀_aeval) hP₀m.ne_zero).trans hP₀_deg
  let α₁ : K₁ := ⟨α, IntermediateField.mem_adjoin_simple_self K₀ α⟩
  have hpow₁ : α₁ ^ s = (ℓ : K₁) ^ r₀ := Subtype.ext hpow
  have hbez := Nat.gcd_eq_gcd_ab r₀ s
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let γ : K₁ := α₁ ^ (Nat.gcdA r₀ s) * (ℓ : K₁) ^ (Nat.gcdB r₀ s)
  have hγ_pow : γ ^ s = algebraMap K₀ K₁ (ℓ : K₀) := by
    dsimp only [γ]
    have hℓ₁_ne : (ℓ : K₁) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    rw [mul_pow, ← zpow_natCast (α₁ ^ _) s, ← zpow_mul, mul_comm (Nat.gcdA r₀ s) (s : ℤ), zpow_mul,
      zpow_natCast, hpow₁, ← zpow_natCast (ℓ : K₁) r₀, ← zpow_mul, ← zpow_natCast ((ℓ : K₁) ^ _) s,
      ← zpow_mul, mul_comm (Nat.gcdB r₀ s) (s : ℤ), ← zpow_add₀ hℓ₁_ne, ← hbez, zpow_one,
      map_natCast]
  let _ : Module.Free K₀ K₁ := Module.Free.of_divisionRing K₀ K₁
  let zK : K := eK.symm (Algebra.norm K₀ γ)
  have hzK_pow : zK ^ s = (ℓ : K) ^ d := by
    dsimp only [zK]
    rw [← map_pow, ← map_pow, hγ_pow, Algebra.norm_algebraMap, map_pow, map_natCast]
  let v_Z : HeightOneSpectrum ℤ := ⟨Ideal.span {(ℓ : ℤ)}, (Ideal.span_singleton_prime (by
    exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ),
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hℓ.ne_zero)⟩
  obtain ⟨𝔓, h𝔓⟩ := HeightOneSpectrum.under_surjective ℤ (𝓞 K) v_Z
  have _ : 𝔓.asIdeal.LiesOver v_Z.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal h𝔓).symm⟩
  have hunr_in : Algebra.IsUnramifiedIn (𝓞 K) v_Z.asIdeal := by
    simpa [NumberField.mem_ramifiedPrimes_iff, hℓ, v_Z] using hunr
  have he1 : 𝔓.asIdeal.ramificationIdx ℤ = 1 :=
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr_in 𝔓.asIdeal inferInstance
  have h𝔓_ℓ : 𝔓.valuation K (ℓ : K) = WithZero.exp (-1 : ℤ) := by
    have hint := v_Z.intValuation_liesOver 𝔓 (ℓ : ℤ)
    rw [he1, pow_one, v_Z.intValuation_singleton (by exact_mod_cast hℓ.ne_zero) rfl] at hint
    simp only [map_natCast] at hint
    rw [← map_natCast (algebraMap (𝓞 K) K) ℓ, 𝔓.valuation_of_algebraMap, ← hint]
  have hval_eq : (𝔓.valuation K zK) ^ s = (WithZero.exp (-1 : ℤ)) ^ d := by
    rw [← map_pow, hzK_pow, map_pow, h𝔓_ℓ]
  have hlog_eq := congrArg WithZero.log hval_eq
  rw [WithZero.log_pow, ← WithZero.exp_nsmul, WithZero.log_exp] at hlog_eq
  have hs_le_d : s ≤ d := Nat.le_of_dvd hd_pos (Int.natCast_dvd_natCast.mp ⟨-(𝔓.valuation K zK).log,
    by
      simp only [nsmul_eq_mul, mul_neg, mul_one] at hlog_eq
      linarith⟩)
  have hs_eq2 : s = 2 := by omega
  subst hs_eq2
  have haα : ιK (a : K) * α = ((ℓ ^ r₀ + ℓ ^ (k - 1) : ℕ) : PadicAlgCl p) := by
    calc ιK (a : K) * α = (α + β) * α := by rw [hsum]
      _ = α ^ 2 + α * β := by ring
      _ = (ℓ : PadicAlgCl p) ^ r₀ + (ℓ : PadicAlgCl p) ^ (k - 1) := by rw [hpow, hprod]
      _ = ((ℓ ^ r₀ + ℓ ^ (k - 1) : ℕ) : PadicAlgCl p) := by simp [Nat.cast_pow]
  have hιKa_ne : ιK (a : K) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at haα
    exact Nat.cast_ne_zero.mpr (Nat.add_pos_left (pow_pos hℓ.pos r₀) _).ne' haα.symm
  have hα_mem_K₀ : α ∈ K₀ := by
    rw [show α = ((ℓ ^ r₀ + ℓ ^ (k - 1) : ℕ) : PadicAlgCl p) * (ιK (a : K))⁻¹ by rw [← haα,
      mul_comm, ← mul_assoc, inv_mul_cancel₀ hιKa_ne, one_mul]]
    exact K₀.mul_mem (K₀.natCast_mem _) (K₀.inv_mem ⟨a, rfl⟩)
  have hK₁_bot : K₁ = ⊥ :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr ⟨⟨α, hα_mem_K₀⟩, rfl⟩) bot_le
  have hd_eq1 : d = 1 := by
    dsimp only [d]
    rw [hK₁_bot]
    exact IntermediateField.finrank_bot
  omega
end PaperLib.GaloisRepresentation.ModularNewform.PadicSixExponentials
end
