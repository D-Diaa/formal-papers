module

public import PaperLib.Analysis.QCalculus.ComplexBessel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder.Exponential

/-!
# Zeros of the Second Jackson $q$-Bessel Function (Ismail 1982, Theorem 4.2)

Formal proof of Ismail's theorem (1982, Theorem 4.2) on the zeros of the normalized second Jackson
$q$-Bessel entire function $z \mapsto {}_0\phi_1(-; q^{\nu + 1}; q, -q^{\nu + 1} c z)$ for
$0 < q < 1$, $\nu > -1$, and $c > 0$:

1. **Reality, positivity, and simplicity** (`phi01_qBessel2_zero_pos_and_simple`): every complex
   zero is real, strictly positive, and simple, proved via the three-term recurrence, Lagrangian
   telescoping, complex conjugation symmetry, and Wronskian positivity.
2. **Infinitude of zeros** (`phi01_qBessel2_infinite_zeros`): the zero set is infinite, proved by
   divisor factorization (`TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq`) and
   zero-order entire rigidity (`TauCeti.OrderLE.eq_affine_of_cexp`).
3. **Explicit positive zero** (`phi01_qBessel2_pos_zero_witness`): existence of a strictly
   positive real zero at $\nu = 0$, $q = 1 / 2$, $c = 1$.

## Main declarations

* `QCalculus.phi01_qBessel2_zero_pos_and_simple`.
* `QCalculus.phi01_qBessel2_infinite_zeros`.
* `QCalculus.phi01_qBessel2_pos_zero_witness`.
-/

@[expose] public section

namespace QCalculus

open Complex Filter Finset Metric Topology Asymptotics

section IsmailZeros

private lemma norm_ofReal_lt_one_bz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma ofReal_qPochhammerInf_bz {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a : ℝ) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have htR := ((Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)).congr
    fun n ↦ by simpa [Complex.ofRealHom] using TauCeti.map_qPochhammer Complex.ofRealHom a q n
  exact tendsto_nhds_unique htR (TauCeti.tendsto_qPochhammer hqc (a : ℂ))

private lemma summable_qPow_mul_pow_bz {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ r ^ (k * (k - 1)) * R ^ k := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hkn : k * (k - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    simp [zero_pow hkn]
  · have hlim : Tendsto (fun n : ℕ ↦ r ^ n * R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const R
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine Summable.of_norm_bounded_eventually (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    rw [Nat.cofinite_eq_atTop]
    refine eventually_atTop.mpr ⟨K + 1, fun k hk ↦ ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hR k))]
    have hstep : r ^ (k - 1) * R ≤ 1 / 2 := by
      have hle : r ^ (k - 1) ≤ r ^ K := pow_le_pow_of_le_one hr0 hr1.le (by omega)
      exact (mul_le_mul_of_nonneg_right hle hR).trans (hK K le_rfl)
    calc r ^ (k * (k - 1)) * R ^ k
        = (r ^ (k - 1) * R) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k (k - 1)]
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0 _) hR) hstep k

private lemma isLittleO_const_rpow_atTop_bz (c : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun _ : ℝ ↦ c) =o[atTop] fun r : ℝ ↦ r ^ s := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact False.elim ((Real.rpow_pos_of_pos hr s).ne' h0))]
  simpa using tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hs)

private noncomputable def ismailA (ν q : ℝ) (m : ℕ) : ℝ := q ^ (ν + (m : ℝ) + 1)

private lemma ismailA_pos {ν q : ℝ} (hq0 : 0 < q) (m : ℕ) : 0 < ismailA ν q m :=
  Real.rpow_pos_of_pos hq0 _

private lemma ismailA_lt_one {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν) (m : ℕ) :
    ismailA ν q m < 1 :=
  Real.rpow_lt_one hq0.le hq1 (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])

private lemma ismailA_succ {ν q : ℝ} (hq0 : 0 < q) (m : ℕ) :
    ismailA ν q (m + 1) = q * ismailA ν q m := by
  rw [ismailA, ismailA, Nat.cast_add, Nat.cast_one,
    show ν + ((m : ℝ) + 1) + 1 = 1 + (ν + (m : ℝ) + 1) by ring, Real.rpow_add hq0, Real.rpow_one]

private lemma ismailA_add {ν q : ℝ} (hq0 : 0 < q) (m k : ℕ) :
    ismailA ν q (m + k) = ismailA ν q m * q ^ k := by
  rw [ismailA, ismailA, Nat.cast_add,
    show ν + ((m : ℝ) + (k : ℝ)) + 1 = (ν + (m : ℝ) + 1) + (k : ℝ) by ring,
    Real.rpow_add hq0, Real.rpow_natCast]

private lemma tendsto_ismailA {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ ↦ ismailA ν q m) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (ismailA ν q 0)).congr
    fun m ↦ by rw [← ismailA_add hq0 0 m, zero_add]
  simpa using h

private noncomputable def ismailPsi (ν q : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) *
    phi01 ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) (-((ismailA ν q m : ℝ) : ℂ) * z)

private noncomputable def ismailCoeffReal (ν q : ℝ) (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * q ^ (k * (k - 1)) * ismailA ν q m ^ k *
    TauCeti.qPochhammerInf (ismailA ν q (m + k)) q / TauCeti.qPochhammer q q k

private lemma ismailTerm_eq_coeffReal {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (m k : ℕ) (z : ℂ) :
    TauCeti.qPochhammerInf ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) *
      (((q : ℂ) ^ (k * (k - 1)) /
        (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k *
          TauCeti.qPochhammer ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) k)) *
        (-((ismailA ν q m : ℝ) : ℂ) * z) ^ k) =
      (ismailCoeffReal ν q m k : ℂ) * z ^ k := by
  have hqc : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one_bz hq0 hq1
  have hinf : TauCeti.qPochhammerInf ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) =
      TauCeti.qPochhammer ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) k *
        ((TauCeti.qPochhammerInf (ismailA ν q (m + k)) q : ℝ) : ℂ) := by
    rw [ofReal_qPochhammerInf_bz hq0.le hq1,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hqc ((ismailA ν q m : ℝ) : ℂ) k,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← ismailA_add hq0 m k]
  have hne : TauCeti.qPochhammer ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) k ≠ 0 := by
    have hp : 0 < TauCeti.qPochhammer (ismailA ν q m) q k :=
      TauCeti.qPochhammer_pos (ismailA_lt_one hq0 hq1 hν m) hq0.le hq1.le k
    have hmap : TauCeti.qPochhammer ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) k =
        ((TauCeti.qPochhammer (ismailA ν q m) q k : ℝ) : ℂ) := by
      simpa [Complex.ofRealHom] using
        (TauCeti.map_qPochhammer Complex.ofRealHom (ismailA ν q m) q k).symm
    rw [hmap]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have harg : (-((ismailA ν q m : ℝ) : ℂ) * z) ^ k =
      (-1 : ℂ) ^ k * ((ismailA ν q m : ℝ) : ℂ) ^ k * z ^ k := by
    rw [show -((ismailA ν q m : ℝ) : ℂ) * z = (-1 : ℂ) * ((ismailA ν q m : ℝ) : ℂ) * z by ring,
      mul_pow, mul_pow]
  have hmapq : TauCeti.qPochhammer (q : ℂ) (q : ℂ) k = ((TauCeti.qPochhammer q q k : ℝ) : ℂ) := by
    simpa [Complex.ofRealHom] using (TauCeti.map_qPochhammer Complex.ofRealHom q q k).symm
  rw [harg, hinf, ismailCoeffReal, hmapq]
  push_cast
  field_simp [hne]

private lemma ismailPsi_eq_tsum_ofReal {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (m : ℕ) (z : ℂ) :
    ismailPsi ν q m z = ∑' k : ℕ, (ismailCoeffReal ν q m k : ℂ) * z ^ k := by
  rw [ismailPsi, phi01_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun k ↦ ismailTerm_eq_coeffReal hq0 hq1 hν m k z

private lemma ismailPsi_differentiable {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (m : ℕ) : Differentiable ℂ (ismailPsi ν q m) := by
  have hqc : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one_bz hq0 hq1
  have hb : ∀ k : ℕ, ((ismailA ν q m : ℝ) : ℂ) * (q : ℂ) ^ k ≠ 1 :=
    fun k ↦ by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← ismailA_add hq0 m k]
      exact Complex.ofReal_ne_one.mpr (ismailA_lt_one hq0 hq1 hν (m + k)).ne
  have hfun : ismailPsi ν q m = fun z ↦
      TauCeti.qPochhammerInf ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) *
        phi01 ((ismailA ν q m : ℝ) : ℂ) (q : ℂ) (-((ismailA ν q m : ℝ) : ℂ) * z) := rfl
  rw [hfun]
  exact ((differentiable_phi01 hqc hb).comp (by fun_prop)).const_mul _

private lemma ismailPsi_ofReal_im_zero {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (m : ℕ) (x : ℝ) : (ismailPsi ν q m (x : ℂ)).im = 0 := by
  rw [ismailPsi_eq_tsum_ofReal hq0 hq1 hν,
    show (fun k : ℕ ↦ (ismailCoeffReal ν q m k : ℂ) * (x : ℂ) ^ k) =
      fun k : ℕ ↦ ((ismailCoeffReal ν q m k * x ^ k : ℝ) : ℂ) from funext fun k ↦ by
        push_cast; rfl,
    ← Complex.ofReal_tsum _, Complex.ofReal_im]

private lemma ismailPsi_coeff_bound_mul_pow {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m k : ℕ,
      |ismailCoeffReal ν q m k| ≤ C₀ * q ^ (k * (k - 1)) * ismailA ν q m ^ k := by
  have hqr : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  set L := TauCeti.qPochhammerInf q q
  have hL : L ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hqr
  have ht : Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer q q k) atTop (𝓝 L) :=
    TauCeti.tendsto_qPochhammer hqr q
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.norm.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hL))))
  have hpos : ∀ k : ℕ, 0 < TauCeti.qPochhammer q q k := fun k ↦
    TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k
  let m0 := Finset.inf' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ TauCeti.qPochhammer q q k
  have hm0 : 0 < m0 :=
    (Finset.lt_inf'_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩).mpr fun k _ ↦ hpos k
  let c0 := min (‖L‖ / 2) m0
  have hc0 : 0 < c0 := lt_min (half_pos (norm_pos_iff.mpr hL)) hm0
  set E := Real.exp (q / (1 - q))
  refine ⟨c0⁻¹ * E, by positivity, fun m k ↦ ?_⟩
  have hq_inv : (TauCeti.qPochhammer q q k)⁻¹ ≤ c0⁻¹ := by
    refine inv_anti₀ hc0 ?_
    rcases le_or_gt N k with hk | hk
    · exact (min_le_left _ _).trans (by simpa [Real.norm_of_nonneg (hpos k).le] using hN k hk)
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))
  have hinf_le : |TauCeti.qPochhammerInf (ismailA ν q (m + k)) q| ≤ E := by
    have h0 := TauCeti.norm_qPochhammerInf_le hqr (ismailA ν q (m + k))
    have h1a : ‖1 - ismailA ν q (m + k)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (ismailA_lt_one hq0 hq1 hν _).le)]
      linarith [ismailA_pos (ν := ν) hq0 (m + k)]
    have h2a : Real.exp (‖q‖ * ‖ismailA ν q (m + k)‖ / (1 - ‖q‖)) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      rw [Real.norm_of_nonneg hq0.le, Real.norm_of_nonneg (ismailA_pos hq0 _).le]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hq0.le (ismailA_lt_one hq0 hq1 hν _).le) (sub_pos.mpr hq1).le
    exact (Real.norm_eq_abs _).symm.trans_le
      (h0.trans ((mul_le_mul h1a h2a (Real.exp_pos _).le zero_le_one).trans_eq (one_mul E)))
  rw [ismailCoeffReal, abs_div, abs_mul, abs_mul, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg hq0.le _), abs_of_nonneg (ismailA_pos hq0 m).le,
    abs_of_pos (hpos k)]
  rw [div_eq_mul_inv, mul_assoc (q ^ (k * (k - 1)))]
  calc q ^ (k * (k - 1)) * (ismailA ν q m ^ k *
        |TauCeti.qPochhammerInf (ismailA ν q (m + k)) q|) * (TauCeti.qPochhammer q q k)⁻¹
      ≤ q ^ (k * (k - 1)) * (ismailA ν q m ^ k * E) * c0⁻¹ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinf_le (pow_nonneg (ismailA_pos hq0 m).le _))
          (pow_nonneg hq0.le _)) hq_inv (inv_nonneg.mpr (hpos k).le)
          (mul_nonneg (pow_nonneg hq0.le _)
            (mul_nonneg (pow_nonneg (ismailA_pos hq0 m).le _) (Real.exp_pos _).le))
    _ = (c0⁻¹ * E) * q ^ (k * (k - 1)) * ismailA ν q m ^ k := by ring

private lemma ismailPsi_coeff_uniform_bound {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m k : ℕ, |ismailCoeffReal ν q m k| ≤ C₀ * q ^ (k * (k - 1)) := by
  obtain ⟨C₀, hC₀, hC⟩ := ismailPsi_coeff_bound_mul_pow hq0 hq1 hν
  exact ⟨C₀, hC₀, fun m k ↦ (hC m k).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (ismailA_pos hq0 m).le (ismailA_lt_one hq0 hq1 hν m).le))⟩

private lemma summable_ismailPsi_term {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (m : ℕ) (z : ℂ) : Summable fun k : ℕ ↦ ‖(ismailCoeffReal ν q m k : ℂ) * z ^ k‖ := by
  obtain ⟨C₀, _, hC⟩ := ismailPsi_coeff_uniform_bound hq0 hq1 hν
  refine ((summable_qPow_mul_pow_bz hq0.le hq1 (norm_nonneg z)).mul_left C₀).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  calc |ismailCoeffReal ν q m k| * ‖z‖ ^ k
      ≤ (C₀ * q ^ (k * (k - 1))) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right (hC m k) (pow_nonneg (norm_nonneg z) k)
    _ = C₀ * (q ^ (k * (k - 1)) * ‖z‖ ^ k) := by ring

private lemma ismailPsi_three_term {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (m : ℕ) (z : ℂ) :
    ismailPsi ν q m z + (ismailA ν q m : ℂ) * z * ismailPsi ν q (m + 2) z =
      (1 - (ismailA ν q m : ℂ)) * ismailPsi ν q (m + 1) z := by
  have hqr : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hm0 := (summable_ismailPsi_term hq0 hq1 hν m z).of_norm
  have hm1 := (summable_ismailPsi_term hq0 hq1 hν (m + 1) z).of_norm
  have hm2 := (summable_ismailPsi_term hq0 hq1 hν (m + 2) z).of_norm
  rw [ismailPsi_eq_tsum_ofReal hq0 hq1 hν m z, ismailPsi_eq_tsum_ofReal hq0 hq1 hν (m + 1) z,
    ismailPsi_eq_tsum_ofReal hq0 hq1 hν (m + 2) z, hm0.tsum_eq_zero_add, hm1.tsum_eq_zero_add,
    mul_add, ← tsum_mul_left, ← tsum_mul_left]
  have hm0' : Summable fun k : ℕ ↦ (ismailCoeffReal ν q m (k + 1) : ℂ) * z ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr hm0
  have hm2' : Summable fun k : ℕ ↦
      (ismailA ν q m : ℂ) * z * ((ismailCoeffReal ν q (m + 2) k : ℂ) * z ^ k) :=
    hm2.mul_left _
  rw [add_assoc, ← hm0'.tsum_add hm2']
  have h0 : (ismailCoeffReal ν q m 0 : ℂ) * z ^ 0 =
      (1 - (ismailA ν q m : ℂ)) * ((ismailCoeffReal ν q (m + 1) 0 : ℂ) * z ^ 0) := by
    simp only [ismailCoeffReal, pow_zero, mul_one, zero_mul, add_zero, TauCeti.qPochhammer_zero,
      div_one]
    norm_cast
    rw [TauCeti.qPochhammerInf_eq_mul_shift hqr, ismailA_succ hq0 m, mul_comm q]; ring
  have htail : ∀ k : ℕ,
      (ismailCoeffReal ν q m (k + 1) : ℂ) * z ^ (k + 1) +
        (ismailA ν q m : ℂ) * z * ((ismailCoeffReal ν q (m + 2) k : ℂ) * z ^ k) =
      (1 - (ismailA ν q m : ℂ)) * ((ismailCoeffReal ν q (m + 1) (k + 1) : ℂ) * z ^ (k + 1)) := by
    intro k
    have hcoeff : ismailCoeffReal ν q m (k + 1) + ismailA ν q m * ismailCoeffReal ν q (m + 2) k =
        (1 - ismailA ν q m) * ismailCoeffReal ν q (m + 1) (k + 1) := by
      have hk_exp : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ k => simp; ring
      have hpoch_q : TauCeti.qPochhammer q q (k + 1) =
          TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      have hne_q : TauCeti.qPochhammer q q k ≠ 0 :=
        (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k).ne'
      have hne_qk1 : 1 - q ^ (k + 1) ≠ 0 :=
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne'
      have hinf_step : TauCeti.qPochhammerInf (ismailA ν q (m + (k + 1))) q =
          (1 - ismailA ν q m * q ^ (k + 1)) *
            TauCeti.qPochhammerInf (ismailA ν q (m + 2 + k)) q := by
        rw [TauCeti.qPochhammerInf_eq_mul_shift hqr, ismailA_add hq0 m (k + 1), mul_assoc,
          ← pow_succ, show m + 2 + k = m + (k + 2) by omega, ismailA_add hq0 m (k + 2)]
      have hm1_inf : ismailA ν q (m + 1 + (k + 1)) = ismailA ν q (m + 2 + k) := by
        congr 1; omega
      simp only [ismailCoeffReal]
      rw [hinf_step, hm1_inf, ismailA_succ hq0 m,
        show ismailA ν q (m + 2) = q ^ 2 * ismailA ν q m by
          rw [show m + 2 = m + 1 + 1 by omega, ismailA_succ hq0, ismailA_succ hq0]; ring,
        hpoch_q, hk_exp, pow_add q (k * (k - 1)) (2 * k), pow_add (-1 : ℝ) k 1, pow_one,
        mul_pow q (ismailA ν q m), mul_pow (q ^ 2) (ismailA ν q m), ← pow_mul q 2 k,
        show ismailA ν q m ^ (k + 1) = ismailA ν q m * ismailA ν q m ^ k by ring]
      field_simp [hne_q, hne_qk1]; ring
    calc (ismailCoeffReal ν q m (k + 1) : ℂ) * z ^ (k + 1) +
          (ismailA ν q m : ℂ) * z * ((ismailCoeffReal ν q (m + 2) k : ℂ) * z ^ k)
        = (((ismailCoeffReal ν q m (k + 1) + ismailA ν q m * ismailCoeffReal ν q (m + 2) k : ℝ) :
            ℂ)) * z ^ (k + 1) := by push_cast; rw [pow_succ]; ring
      _ = (((1 - ismailA ν q m) * ismailCoeffReal ν q (m + 1) (k + 1) : ℝ) : ℂ) * z ^ (k + 1) := by
            rw [hcoeff]
      _ = (1 - (ismailA ν q m : ℂ)) *
            ((ismailCoeffReal ν q (m + 1) (k + 1) : ℂ) * z ^ (k + 1)) := by
            push_cast; ring
  rw [h0, tsum_congr htail]

private lemma ismailPsi_uniform_bounds {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (z : ℂ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ m : ℕ, ‖ismailPsi ν q m z‖ ≤ M₀ ∧ ‖deriv (ismailPsi ν q m) z‖ ≤ M₀ := by
  obtain ⟨C₀, hC₀, hC⟩ := ismailPsi_coeff_uniform_bound hq0 hq1 hν
  set R : ℝ := ‖z‖ + 1
  have hsumR : Summable fun k : ℕ ↦ C₀ * (q ^ (k * (k - 1)) * R ^ k) :=
    (summable_qPow_mul_pow_bz hq0.le hq1 (by positivity)).mul_left C₀
  set M₀ : ℝ := max (∑' k : ℕ, C₀ * (q ^ (k * (k - 1)) * R ^ k)) 1
  have hbound : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.closedBall z 1 → ‖ismailPsi ν q m w‖ ≤ M₀ := by
    intro m w hw
    have hwR : ‖w‖ ≤ R := by
      have htri := norm_le_norm_sub_add w z
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      linarith
    have hsumW := summable_ismailPsi_term hq0 hq1 hν m w
    rw [ismailPsi_eq_tsum_ofReal hq0 hq1 hν]
    refine (norm_tsum_le_tsum_norm hsumW).trans
      ((hsumW.tsum_le_tsum (fun k ↦ ?_) hsumR).trans (le_max_left _ _))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    calc |ismailCoeffReal ν q m k| * ‖w‖ ^ k
        ≤ (C₀ * q ^ (k * (k - 1))) * R ^ k :=
          mul_le_mul (hC m k) (pow_le_pow_left₀ (norm_nonneg w) hwR k)
            (pow_nonneg (norm_nonneg w) k) (mul_nonneg hC₀.le (pow_nonneg hq0.le _))
      _ = C₀ * (q ^ (k * (k - 1)) * R ^ k) := by ring
  refine ⟨M₀, by positivity, fun m ↦ ⟨hbound m z (Metric.mem_closedBall_self zero_le_one), ?_⟩⟩
  have hdiff := ((ismailPsi_differentiable hq0 hq1 hν m).differentiableOn.diffContOnCl_ball
    (Set.subset_univ (Metric.closedBall z 1)))
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdiff
    fun w hw ↦ hbound m w (Metric.sphere_subset_closedBall hw)

private lemma tendsto_ismailPsi_atTop {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (z : ℂ) : Tendsto (fun m : ℕ ↦ ismailPsi ν q m z) atTop (𝓝 1) := by
  have hqr : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  obtain ⟨C₀, _, hC⟩ := ismailPsi_coeff_bound_mul_pow hq0 hq1 hν
  set B : ℕ → ℝ := fun k ↦ C₀ * (q ^ (k * (k - 1)) * ‖z‖ ^ k)
  have hB : Summable B := (summable_qPow_mul_pow_bz hq0.le hq1 (norm_nonneg z)).mul_left C₀
  have heq : (fun m : ℕ ↦ ismailPsi ν q m z) =
      fun m : ℕ ↦ ∑' k : ℕ, (ismailCoeffReal ν q m k : ℂ) * z ^ k :=
    funext fun m ↦ ismailPsi_eq_tsum_ofReal hq0 hq1 hν m z
  have hg : ∑' k : ℕ, (if k = 0 then (1 : ℂ) else 0) = 1 := by
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp
  rw [heq, ← hg]
  refine tendsto_tsum_of_dominated_convergence hB (fun k ↦ ?_) (Eventually.of_forall fun m k ↦ ?_)
  · cases k with
    | zero =>
      simp only [ite_true, ismailCoeffReal, pow_zero, mul_one, zero_mul, add_zero,
        TauCeti.qPochhammer_zero, div_one]
      have hcomp := (Complex.continuous_ofReal.tendsto 1).comp
        (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hqr (tendsto_ismailA (ν := ν) hq0 hq1))
      exact hcomp.congr fun m ↦ by simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have ht0 : Tendsto (fun m : ℕ ↦ C₀ * (q ^ ((k + 1) * k) * ‖z‖ ^ (k + 1)) *
          ismailA ν q m ^ (k + 1)) atTop (𝓝 0) := by
        simpa using ((tendsto_ismailA hq0 hq1).pow (k + 1)).const_mul _
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ht0
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc |ismailCoeffReal ν q m (k + 1)| * ‖z‖ ^ (k + 1)
          ≤ (C₀ * q ^ ((k + 1) * (k + 1 - 1)) * ismailA ν q m ^ (k + 1)) * ‖z‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (hC m (k + 1)) (pow_nonneg (norm_nonneg z) _)
        _ = C₀ * (q ^ ((k + 1) * k) * ‖z‖ ^ (k + 1)) * ismailA ν q m ^ (k + 1) := by
            rw [Nat.add_sub_cancel]; ring
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hle := mul_le_of_le_one_right (by positivity : 0 ≤ C₀ * q ^ (k * (k - 1)))
      (pow_le_one₀ (ismailA_pos hq0 m).le (ismailA_lt_one hq0 hq1 hν m).le (n := k))
    calc |ismailCoeffReal ν q m k| * ‖z‖ ^ k
        ≤ (C₀ * q ^ (k * (k - 1)) * ismailA ν q m ^ k) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right (hC m k) (pow_nonneg (norm_nonneg z) _)
      _ ≤ (C₀ * q ^ (k * (k - 1))) * ‖z‖ ^ k := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = B k := by dsimp only [B]; ring

private noncomputable def ismailWeight (ν q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ismailA ν q m * ismailWeight ν q m

private lemma ismailWeight_pos {ν q : ℝ} (hq0 : 0 < q) (m : ℕ) : 0 < ismailWeight ν q m := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih => exact mul_pos (ismailA_pos hq0 m) ih

private lemma tendsto_ismailWeight_mul_pow {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {C : ℝ}
    (hC : 0 ≤ C) : Tendsto (fun m : ℕ ↦ (m + 2 : ℝ) * ismailWeight ν q m * C ^ m) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 3) / ((m : ℝ) + 2)) * (ismailA ν q m * C))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have hsub : ∀ m : ℕ, ((m : ℝ) + 3) / ((m : ℝ) + 2) = 1 + 1 / ((m : ℝ) + 2) := fun m ↦ by
        have hm : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      simpa [hsub] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    simpa using hr.mul ((tendsto_ismailA hq0 hq1).mul_const C)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set a0 : ℝ := ((M : ℝ) + 2) * ismailWeight ν q M * C ^ M
  have ha0 : 0 ≤ a0 := mul_nonneg (mul_nonneg (by positivity) (ismailWeight_pos hq0 M).le)
    (pow_nonneg hC M)
  have hbound : ∀ k : ℕ, ((M + k : ℕ) + 2 : ℝ) * ismailWeight ν q (M + k) * C ^ (M + k) ≤
      a0 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [a0]
    | succ k ih =>
      have hkM : M ≤ M + k := Nat.le_add_right M k
      have hstep := hM (M + k) hkM
      have hmk0 : (0 : ℝ) < ((M + k : ℕ) : ℝ) + 2 := by positivity
      have hlhs0 : 0 ≤ ((M + k : ℕ) + 2 : ℝ) * ismailWeight ν q (M + k) * C ^ (M + k) :=
        mul_nonneg (mul_nonneg hmk0.le (ismailWeight_pos hq0 (M + k)).le) (pow_nonneg hC _)
      calc ((M + (k + 1) : ℕ) + 2 : ℝ) * ismailWeight ν q (M + (k + 1)) * C ^ (M + (k + 1))
          = ((((M + k : ℕ) : ℝ) + 3) / (((M + k : ℕ) : ℝ) + 2) * (ismailA ν q (M + k) * C)) *
              ((((M + k : ℕ) : ℝ) + 2) * ismailWeight ν q (M + k) * C ^ (M + k)) := by
            rw [← add_assoc M k 1, ismailWeight, pow_succ (C) (M + k), Nat.cast_add, Nat.cast_one]
            field_simp [hmk0.ne']; ring
        _ ≤ (1 / 2 : ℝ) * (a0 * (1 / 2 : ℝ) ^ k) := mul_le_mul hstep ih hlhs0 (by norm_num)
        _ = a0 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hgeo : Tendsto (fun m : ℕ ↦ a0 * (1 / 2 : ℝ) ^ (m - M)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_sub_atTop_nat M)
    simpa using hpow.const_mul a0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo
    (Eventually.of_forall fun m ↦
      mul_nonneg (mul_nonneg (by positivity) (ismailWeight_pos hq0 m).le) (pow_nonneg hC m)) ?_
  refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa [Nat.add_sub_cancel_left] using hbound k

private lemma ismailPsi_zero_ne_zero {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν) :
    ismailPsi ν q 0 0 ≠ 0 := by
  have hqr : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hphi0 : phi01 ((ismailA ν q 0 : ℝ) : ℂ) (q : ℂ) 0 = 1 := by
    rw [phi01_eq_tsum, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp
  have hval : ismailPsi ν q 0 0 = ((TauCeti.qPochhammerInf (ismailA ν q 0) q : ℝ) : ℂ) := by
    rw [ismailPsi, mul_zero, hphi0, mul_one, ofReal_qPochhammerInf_bz hq0.le hq1 _]
  rw [hval, Complex.ofReal_ne_zero]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr
    (by rw [Real.norm_of_nonneg (ismailA_pos hq0 0).le]; exact ismailA_lt_one hq0 hq1 hν 0)

private lemma ismailPsi_y_rec_and_y1 {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    {z₀ μ : ℂ} (hz₀ : ismailPsi ν q 0 z₀ = 0) (hμ_ne : μ ≠ 0) (hμ_sq : μ ^ 2 = z₀⁻¹) :
    let y : ℕ → ℂ := fun m ↦ μ ^ (-(m : ℤ)) * ismailPsi ν q m z₀
    y 0 = 0 ∧
    (∀ m : ℕ, y m + (ismailA ν q m : ℂ) * y (m + 2) = (1 - (ismailA ν q m : ℂ)) * μ * y (m + 1)) ∧
    y 1 ≠ 0 := by
  intro y
  have hy0 : y 0 = 0 := by simp [y, hz₀]
  have hy_rec : ∀ m : ℕ, y m + (ismailA ν q m : ℂ) * y (m + 2) =
      (1 - (ismailA ν q m : ℂ)) * μ * y (m + 1) := fun m ↦ by
    have hrec := ismailPsi_three_term hq0 hq1 hν m z₀
    have hz_inv : z₀ * μ ^ (-(m : ℤ)) = μ ^ (-((m + 2 : ℕ) : ℤ)) := by
      rw [show -((m + 2 : ℕ) : ℤ) = (-(m : ℤ)) - 2 by omega, zpow_sub₀ hμ_ne,
        show μ ^ (2 : ℤ) = μ ^ 2 from zpow_ofNat _ 2, hμ_sq, div_inv_eq_mul, mul_comm]
    have h1_pow : μ ^ (-((m + 1 : ℕ) : ℤ)) * μ = μ ^ (-(m : ℤ)) := by
      rw [show -((m + 1 : ℕ) : ℤ) = (-(m : ℤ)) - 1 by omega, zpow_sub₀ hμ_ne, zpow_one,
        div_mul_cancel₀ _ hμ_ne]
    have hm := congrArg (μ ^ (-(m : ℤ)) * ·) hrec
    dsimp only [y]
    calc μ ^ (-(m : ℤ)) * ismailPsi ν q m z₀ +
          (ismailA ν q m : ℂ) * (μ ^ (-((m + 2 : ℕ) : ℤ)) * ismailPsi ν q (m + 2) z₀)
        = μ ^ (-(m : ℤ)) * (ismailPsi ν q m z₀ +
            (ismailA ν q m : ℂ) * z₀ * ismailPsi ν q (m + 2) z₀) := by rw [← hz_inv]; ring
      _ = μ ^ (-(m : ℤ)) * ((1 - (ismailA ν q m : ℂ)) * ismailPsi ν q (m + 1) z₀) := hm
      _ = (1 - (ismailA ν q m : ℂ)) *
            ((μ ^ (-((m + 1 : ℕ) : ℤ)) * μ) * ismailPsi ν q (m + 1) z₀) := by
          rw [h1_pow]; ring
      _ = (1 - (ismailA ν q m : ℂ)) * μ *
            (μ ^ (-((m + 1 : ℕ) : ℤ)) * ismailPsi ν q (m + 1) z₀) := by ring
  refine ⟨hy0, hy_rec, fun h1 ↦ ?_⟩
  have hall : ∀ m : ℕ, y m = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | _ | m
      · exact hy0
      · exact h1
      · have hm := hy_rec m
        rw [ih m (by omega), ih (m + 1) (by omega), zero_add, mul_zero] at hm
        exact (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr (ismailA_pos hq0 m).ne')
  have hlim : Tendsto (fun m : ℕ ↦ ismailPsi ν q m z₀) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℂ))).congr fun m ↦ by
      have hm := hall m; dsimp only [y] at hm
      rw [(mul_eq_zero.mp hm).resolve_left (zpow_ne_zero _ hμ_ne)]
  exact one_ne_zero (tendsto_nhds_unique (tendsto_ismailPsi_atTop hq0 hq1 hν z₀) hlim)

private lemma ismailPsi_S_im (ν q : ℝ) (y : ℕ → ℂ) (hy0 : y 0 = 0) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.range N,
      (ismailWeight ν q m : ℂ) * (y m + (ismailA ν q m : ℂ) * y (m + 2)) *
        starRingEnd ℂ (y (m + 1))).im =
      ((ismailWeight ν q N : ℂ) * starRingEnd ℂ (y N) * y (N + 1)).im := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hadd1 : ∀ j ∈ Finset.range n,
      (ismailWeight ν q (j + 1) : ℂ) * y (j + 1) * starRingEnd ℂ (y (j + 2)) +
        (ismailWeight ν q (j + 1) : ℂ) * starRingEnd ℂ (y (j + 1)) * y (j + 2) =
      ((2 * ismailWeight ν q (j + 1) * (y (j + 1) * starRingEnd ℂ (y (j + 2))).re : ℝ) : ℂ) := by
    intro j _
    have hconj_eq : starRingEnd ℂ (y (j + 1)) * y (j + 2) =
        starRingEnd ℂ (y (j + 1) * starRingEnd ℂ (y (j + 2))) := by simp [mul_comm]
    rw [mul_assoc (ismailWeight ν q (j + 1) : ℂ) (starRingEnd ℂ _), hconj_eq,
      mul_assoc (ismailWeight ν q (j + 1) : ℂ) (y _), ← mul_add, Complex.add_conj]
    push_cast; ring
  have hterm : ∀ m : ℕ, (ismailWeight ν q m : ℂ) * (y m + (ismailA ν q m : ℂ) * y (m + 2)) *
        starRingEnd ℂ (y (m + 1)) =
      (ismailWeight ν q m : ℂ) * y m * starRingEnd ℂ (y (m + 1)) +
        (ismailWeight ν q (m + 1) : ℂ) * starRingEnd ℂ (y (m + 1)) * y (m + 2) := fun m ↦ by
    rw [ismailWeight]; push_cast; ring
  have hsplit : (∑ m ∈ Finset.range (1 + n),
      (ismailWeight ν q m : ℂ) * (y m + (ismailA ν q m : ℂ) * y (m + 2)) *
        starRingEnd ℂ (y (m + 1))) =
      ((∑ j ∈ Finset.range n, (2 * ismailWeight ν q (j + 1) *
          (y (j + 1) * starRingEnd ℂ (y (j + 2))).re : ℝ) : ℝ) : ℂ) +
        (ismailWeight ν q (1 + n) : ℂ) * starRingEnd ℂ (y (1 + n)) * y (1 + n + 1) := by
    simp only [hterm, Finset.sum_add_distrib, add_comm 1 n]
    rw [Finset.sum_range_succ'
        (fun m ↦ (ismailWeight ν q m : ℂ) * y m * starRingEnd ℂ (y (m + 1))),
      hy0, mul_zero, zero_mul, add_zero,
      Finset.sum_range_succ (fun m ↦ (ismailWeight ν q (m + 1) : ℂ) *
        starRingEnd ℂ (y (m + 1)) * y (m + 2)) n,
      ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl hadd1]
    push_cast; rfl
  rw [hsplit, Complex.add_im, Complex.ofReal_im, zero_add]

private lemma ismailPsi_zero_pos {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    {z₀ : ℂ} (hz₀ : ismailPsi ν q 0 z₀ = 0) : z₀.im = 0 ∧ 0 < z₀.re := by
  have hz0_ne : z₀ ≠ 0 := fun h0 ↦ ismailPsi_zero_ne_zero hq0 hq1 hν (h0 ▸ hz₀)
  set μ : ℂ := (z₀⁻¹) ^ (1 / 2 : ℂ)
  have hμ_ne : μ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (inv_ne_zero hz0_ne))
  have hμ_sq : μ ^ 2 = z₀⁻¹ := by
    rw [← Complex.cpow_two, cpow_half_cpow (inv_ne_zero hz0_ne),
      show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  let y : ℕ → ℂ := fun m ↦ μ ^ (-(m : ℤ)) * ismailPsi ν q m z₀
  obtain ⟨hy0, hy_rec, hy1⟩ := ismailPsi_y_rec_and_y1 hq0 hq1 hν hz₀ hμ_ne hμ_sq
  obtain ⟨M₀, _, hM₀⟩ := ismailPsi_uniform_bounds hq0 hq1 hν z₀
  let S : ℕ → ℂ := fun N ↦ ∑ m ∈ Finset.range N,
    (ismailWeight ν q m : ℂ) * (y m + (ismailA ν q m : ℂ) * y (m + 2)) * starRingEnd ℂ (y (m + 1))
  have hS_rhs : ∀ N : ℕ, S N = μ * ∑ m ∈ Finset.range N,
      ((ismailWeight ν q m * (1 - ismailA ν q m) * ‖y (m + 1)‖ ^ 2 : ℝ) : ℂ) := fun N ↦ by
    dsimp only [S]
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    have hconj : y (m + 1) * starRingEnd ℂ (y (m + 1)) = ((‖y (m + 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hy_rec m]
    calc (ismailWeight ν q m : ℂ) * ((1 - (ismailA ν q m : ℂ)) * μ * y (m + 1)) *
          starRingEnd ℂ (y (m + 1))
        = μ * ((ismailWeight ν q m : ℂ) * (1 - (ismailA ν q m : ℂ)) *
            (y (m + 1) * starRingEnd ℂ (y (m + 1)))) := by ring
      _ = μ * ((ismailWeight ν q m * (1 - ismailA ν q m) * ‖y (m + 1)‖ ^ 2 : ℝ) : ℂ) := by
          rw [hconj]; push_cast; rfl
  have hμ_im : μ.im = 0 := by
    by_contra hne
    set δ : ℝ := (1 - ismailA ν q 0) * ‖y 1‖ ^ 2
    have hδ : 0 < δ := mul_pos (sub_pos.mpr (ismailA_lt_one hq0 hq1 hν 0))
      (sq_pos_of_pos (norm_pos_iff.mpr hy1))
    have h_low : ∀ N : ℕ, 1 ≤ N → |μ.im| * δ ≤
        ‖(ismailWeight ν q N : ℂ) * starRingEnd ℂ (y N) * y (N + 1)‖ := fun N hN ↦ by
      set S_re : ℝ := ∑ m ∈ Finset.range N, ismailWeight ν q m * (1 - ismailA ν q m) *
        ‖y (m + 1)‖ ^ 2
      have h_ge : δ ≤ S_re := by
        have hpos_m : ∀ m ∈ Finset.range N,
            0 ≤ ismailWeight ν q m * (1 - ismailA ν q m) * ‖y (m + 1)‖ ^ 2 := fun m _ ↦
          mul_nonneg (mul_nonneg (ismailWeight_pos hq0 m).le
            (sub_nonneg.mpr (ismailA_lt_one hq0 hq1 hν m).le)) (sq_nonneg _)
        simpa [ismailWeight, δ, S_re] using
          Finset.single_le_sum hpos_m (Finset.mem_range.mpr hN)
      have hSim := ismailPsi_S_im ν q y hy0 N hN
      change (S N).im = _ at hSim
      rw [hS_rhs N, Complex.mul_im, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add] at hSim
      calc |μ.im| * δ ≤ |μ.im| * S_re := mul_le_mul_of_nonneg_left h_ge (abs_nonneg _)
        _ = |μ.im| * |S_re| := by rw [abs_of_nonneg (hδ.le.trans h_ge)]
        _ = |((ismailWeight ν q N : ℂ) * starRingEnd ℂ (y N) * y (N + 1)).im| := by
          rw [← abs_mul, hSim]
        _ ≤ ‖(ismailWeight ν q N : ℂ) * starRingEnd ℂ (y N) * y (N + 1)‖ :=
          Complex.abs_im_le_norm _
    have ht_zero : Tendsto (fun N : ℕ ↦
        ‖(ismailWeight ν q N : ℂ) * starRingEnd ℂ (y N) * y (N + 1)‖) atTop (𝓝 0) := by
      have hlim : Tendsto (fun m : ℕ ↦ (M₀ ^ 2 * ‖μ⁻¹‖) *
          ((m + 2 : ℝ) * ismailWeight ν q m * (‖μ⁻¹‖ ^ 2) ^ m)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_ismailWeight_mul_pow (ν := ν) hq0 hq1 (sq_nonneg ‖μ⁻¹‖)).const_mul
            (M₀ ^ 2 * ‖μ⁻¹‖)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
      have hyN : ∀ k : ℕ, ‖y k‖ ≤ M₀ * ‖μ⁻¹‖ ^ k := fun k ↦ by
        rw [show y k = (μ⁻¹) ^ k * ismailPsi ν q k z₀ by simp [y, zpow_neg, inv_pow],
          norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM₀ k).1 (pow_nonneg (norm_nonneg _) _)
      calc ‖(ismailWeight ν q N : ℂ) * starRingEnd ℂ (y N) * y (N + 1)‖
          = ismailWeight ν q N * ‖y N‖ * ‖y (N + 1)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (ismailWeight_pos hq0 N).le, Complex.norm_conj]
        _ ≤ ismailWeight ν q N * (M₀ * ‖μ⁻¹‖ ^ N) * (M₀ * ‖μ⁻¹‖ ^ (N + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hyN N) (ismailWeight_pos hq0 N).le)
              (hyN (N + 1)) (norm_nonneg _) (mul_nonneg (ismailWeight_pos hq0 N).le (by positivity))
        _ ≤ (M₀ ^ 2 * ‖μ⁻¹‖) * ((N + 2 : ℝ) * ismailWeight ν q N * (‖μ⁻¹‖ ^ 2) ^ N) := by
            have hN1 : (1 : ℝ) ≤ (N + 2 : ℝ) := by
              linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
            rw [pow_succ ‖μ⁻¹‖ N, ← pow_mul ‖μ⁻¹‖ 2 N]
            calc ismailWeight ν q N * (M₀ * ‖μ⁻¹‖ ^ N) * (M₀ * (‖μ⁻¹‖ ^ N * ‖μ⁻¹‖))
                = (M₀ ^ 2 * ‖μ⁻¹‖) * (1 * ismailWeight ν q N * ‖μ⁻¹‖ ^ (N + N)) := by
                  rw [pow_add]; ring
              _ ≤ (M₀ ^ 2 * ‖μ⁻¹‖) * ((N + 2 : ℝ) * ismailWeight ν q N * ‖μ⁻¹‖ ^ (2 * N)) := by
                  rw [two_mul]
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hN1 (ismailWeight_pos hq0 N).le) (by positivity))
                    (by positivity)
    have hle0 : |μ.im| * δ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht_zero
      (eventually_atTop.mpr ⟨1, h_low⟩)
    linarith [mul_pos (abs_pos.mpr hne) hδ]
  have hμ_re : μ.re ≠ 0 := fun h0 ↦ hμ_ne (Complex.ext h0 hμ_im)
  have hμ_sq_eq : μ ^ 2 = ((μ.re ^ 2 : ℝ) : ℂ) := by
    rw [show μ = (μ.re : ℂ) from Complex.ext rfl hμ_im]; push_cast; rfl
  have hz_eq : z₀ = (((μ.re ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← inv_inv z₀, ← hμ_sq, hμ_sq_eq]; push_cast; rfl
  rw [hz_eq]
  exact ⟨Complex.ofReal_im _,
    by rw [Complex.ofReal_re]; exact inv_pos.mpr (sq_pos_of_ne_zero hμ_re)⟩

private lemma ismailY_diff_and_rec {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν) :
    let Y : ℕ → ℝ → ℝ := fun m μ ↦ μ ^ (-(m : ℤ)) * (ismailPsi ν q m (((μ ^ 2)⁻¹ : ℝ) : ℂ)).re
    (∀ (m : ℕ) {μ : ℝ}, μ ≠ 0 → DifferentiableAt ℝ (Y m) μ) ∧
    (∀ (m : ℕ) {μ : ℝ}, μ ≠ 0 →
      Y m μ + ismailA ν q m * Y (m + 2) μ = (1 - ismailA ν q m) * μ * Y (m + 1) μ) := by
  intro Y
  refine ⟨fun m {μ} hμ ↦ ?_, fun m {μ} hμ ↦ ?_⟩
  · have hpow : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (-(m : ℤ))) μ :=
      (differentiableAt_id : DifferentiableAt ℝ id μ).zpow (m := -(m : ℤ)) (Or.inl hμ)
    have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ (t ^ 2)⁻¹) μ :=
      ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hμ))
    let ψ : ℝ → ℝ := fun x ↦ (ismailPsi ν q m (x : ℂ)).re
    have hpsi : DifferentiableAt ℝ ψ ((μ ^ 2)⁻¹) :=
      (ismailPsi_differentiable hq0 hq1 hν m (((μ ^ 2)⁻¹ : ℝ) : ℂ)
        ).hasDerivAt.real_of_complex.differentiableAt
    have hpsi2 : DifferentiableAt ℝ (ψ ∘ fun t : ℝ ↦ (t ^ 2)⁻¹) μ := hpsi.comp μ hinv
    exact hpow.mul hpsi2
  · have hre_psi : ∀ k : ℕ, ((ismailPsi ν q k (((μ ^ 2)⁻¹ : ℝ) : ℂ)).re : ℂ) =
        ismailPsi ν q k (((μ ^ 2)⁻¹ : ℝ) : ℂ) := fun k ↦
      Complex.conj_eq_iff_re.mp
        (Complex.conj_eq_iff_im.mpr (ismailPsi_ofReal_im_zero hq0 hq1 hν k _))
    have hrec := ismailPsi_three_term hq0 hq1 hν m (((μ ^ 2)⁻¹ : ℝ) : ℂ)
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    have hμ2 : (((μ ^ 2)⁻¹ : ℝ) : ℂ) = ((μ : ℂ) ^ 2)⁻¹ := by push_cast; rfl
    have hz_inv : (((μ ^ 2)⁻¹ : ℝ) : ℂ) * (μ : ℂ) ^ (-(m : ℤ)) =
        (μ : ℂ) ^ (-((m + 2 : ℕ) : ℤ)) := by
      rw [show -((m + 2 : ℕ) : ℤ) = (-(m : ℤ)) - 2 by omega, zpow_sub₀ hμC,
        show (μ : ℂ) ^ (2 : ℤ) = (μ : ℂ) ^ 2 from zpow_ofNat _ 2,
        div_eq_mul_inv, mul_comm, hμ2]
    have h1_pow : (μ : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * (μ : ℂ) = (μ : ℂ) ^ (-(m : ℤ)) := by
      rw [show -((m + 1 : ℕ) : ℤ) = (-(m : ℤ)) - 1 by omega, zpow_sub₀ hμC, zpow_one,
        div_mul_cancel₀ _ hμC]
    have hmC := congrArg ((μ : ℂ) ^ (-(m : ℤ)) * ·) hrec
    have hEqC : ((Y m μ + ismailA ν q m * Y (m + 2) μ : ℝ) : ℂ) =
        (((1 - ismailA ν q m) * μ * Y (m + 1) μ : ℝ) : ℂ) := by
      dsimp only [Y]; push_cast
      rw [← hμ2, hre_psi m, hre_psi (m + 1), hre_psi (m + 2)]
      calc (μ : ℂ) ^ (-(m : ℤ)) * ismailPsi ν q m (((μ ^ 2)⁻¹ : ℝ) : ℂ) +
            (ismailA ν q m : ℂ) * ((μ : ℂ) ^ (-((m + 2 : ℕ) : ℤ)) *
              ismailPsi ν q (m + 2) (((μ ^ 2)⁻¹ : ℝ) : ℂ))
          = (μ : ℂ) ^ (-(m : ℤ)) * (ismailPsi ν q m (((μ ^ 2)⁻¹ : ℝ) : ℂ) +
              (ismailA ν q m : ℂ) * (((μ ^ 2)⁻¹ : ℝ) : ℂ) *
                ismailPsi ν q (m + 2) (((μ ^ 2)⁻¹ : ℝ) : ℂ)) := by
            rw [← hz_inv]; ring
        _ = (μ : ℂ) ^ (-(m : ℤ)) * ((1 - (ismailA ν q m : ℂ)) *
              ismailPsi ν q (m + 1) (((μ ^ 2)⁻¹ : ℝ) : ℂ)) := hmC
        _ = (1 - (ismailA ν q m : ℂ)) *
              (((μ : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * (μ : ℂ)) *
                ismailPsi ν q (m + 1) (((μ ^ 2)⁻¹ : ℝ) : ℂ)) := by
            rw [h1_pow]; ring
        _ = (1 - (ismailA ν q m : ℂ)) * (μ : ℂ) *
              ((μ : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) *
                ismailPsi ν q (m + 1) (((μ ^ 2)⁻¹ : ℝ) : ℂ)) := by ring
    exact Complex.ofReal_inj.mp hEqC

private lemma ismailY_deriv_formula {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    let μ₀ : ℝ := 1 / Real.sqrt x₀
    let Y : ℕ → ℝ → ℝ := fun m μ ↦ μ ^ (-(m : ℤ)) * (ismailPsi ν q m (((μ ^ 2)⁻¹ : ℝ) : ℂ)).re
    ∀ m : ℕ, deriv (Y m) μ₀ =
      (-(m : ℝ) * μ₀ ^ (-(m : ℤ) - 1)) * (ismailPsi ν q m (x₀ : ℂ)).re +
        μ₀ ^ (-(m : ℤ)) * ((-2 / μ₀ ^ 3) * (deriv (ismailPsi ν q m) (x₀ : ℂ)).re) := by
  intro μ₀ Y m
  have hμ₀ : 0 < μ₀ := one_div_pos.mpr (Real.sqrt_pos.mpr hx₀)
  have hx₀_eq : x₀ = (μ₀ ^ 2)⁻¹ := by
    dsimp only [μ₀]; rw [div_pow, one_pow, Real.sq_sqrt hx₀.le, one_div, inv_inv]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(m : ℤ))) (-(m : ℝ) * μ₀ ^ (-(m : ℤ) - 1)) μ₀ := by
    simpa using (hasDerivAt_zpow (-(m : ℤ)) μ₀ (Or.inl hμ₀.ne'))
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 / μ₀ ^ 3) μ₀ := by
    rw [show (-2 / μ₀ ^ 3 : ℝ) = -(((2 : ℕ) : ℝ) * μ₀ ^ (2 - 1)) / (μ₀ ^ 2) ^ 2 by
      field_simp [hμ₀.ne']; ring]
    exact (hasDerivAt_pow 2 μ₀).inv (pow_ne_zero 2 hμ₀.ne')
  have hpsi_re : HasDerivAt (fun x : ℝ ↦ (ismailPsi ν q m (x : ℂ)).re)
      ((deriv (ismailPsi ν q m) (x₀ : ℂ)).re) x₀ :=
    (ismailPsi_differentiable hq0 hq1 hν m (x₀ : ℂ)).hasDerivAt.real_of_complex
  have hder := (hpow.mul (hpsi_re.comp_of_eq μ₀ hinv hx₀_eq)).deriv
  have hY_eq : Y m = (fun t : ℝ ↦ t ^ (-(m : ℤ))) *
      ((fun x : ℝ ↦ (ismailPsi ν q m (x : ℂ)).re) ∘ fun t : ℝ ↦ (t ^ 2)⁻¹) := rfl
  rw [hY_eq, hder, Function.comp_apply, ← hx₀_eq]; ring

private lemma ismailD_tendsto_zero {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    let μ₀ : ℝ := 1 / Real.sqrt x₀
    let Y : ℕ → ℝ → ℝ := fun m μ ↦ μ ^ (-(m : ℤ)) * (ismailPsi ν q m (((μ ^ 2)⁻¹ : ℝ) : ℂ)).re
    Tendsto (fun m : ℕ ↦
      ismailWeight ν q m * (deriv (Y m) μ₀ * Y (m + 1) μ₀ - Y m μ₀ * deriv (Y (m + 1)) μ₀))
      atTop (𝓝 0) := by
  intro μ₀ Y
  have hμ₀ : 0 < μ₀ := one_div_pos.mpr (Real.sqrt_pos.mpr hx₀)
  have hx₀_eq : x₀ = (μ₀ ^ 2)⁻¹ := by
    dsimp only [μ₀]; rw [div_pow, one_pow, Real.sq_sqrt hx₀.le, one_div, inv_inv]
  obtain ⟨M₀, hM₀, hpsi⟩ := ismailPsi_uniform_bounds hq0 hq1 hν (x₀ : ℂ)
  set C₁ : ℝ := max (μ₀⁻¹ + 2 / μ₀ ^ 3) 1 * M₀
  have hC₁ : 0 ≤ C₁ := by positivity
  have hY0_le : ∀ m : ℕ, |Y m μ₀| ≤ M₀ * (μ₀⁻¹) ^ m := fun m ↦ by
    dsimp only [Y]
    rw [← hx₀_eq, abs_mul, zpow_neg, zpow_natCast, ← inv_pow,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ₀.le) m), mul_comm]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hpsi m).1) (by positivity)
  have hY'_le : ∀ m : ℕ, |deriv (Y m) μ₀| ≤ (m + 1 : ℝ) * C₁ * (μ₀⁻¹) ^ m := fun m ↦ by
    rw [ismailY_deriv_formula hq0 hq1 hν hx₀ m]
    have hpow_m1 : μ₀ ^ (-(m : ℤ) - 1) = (μ₀⁻¹) ^ m * μ₀⁻¹ := by
      rw [zpow_sub₀ hμ₀.ne', zpow_neg, zpow_natCast, zpow_one, ← inv_pow, div_eq_mul_inv]
    have hpow_m : μ₀ ^ (-(m : ℤ)) = (μ₀⁻¹) ^ m := by rw [zpow_neg, zpow_natCast, ← inv_pow]
    calc |(-(m : ℝ) * μ₀ ^ (-(m : ℤ) - 1)) * (ismailPsi ν q m (x₀ : ℂ)).re +
          μ₀ ^ (-(m : ℤ)) * ((-2 / μ₀ ^ 3) * (deriv (ismailPsi ν q m) (x₀ : ℂ)).re)|
        ≤ |-(m : ℝ) * μ₀ ^ (-(m : ℤ) - 1)| * |(ismailPsi ν q m (x₀ : ℂ)).re| +
          |μ₀ ^ (-(m : ℤ))| * |-2 / μ₀ ^ 3| * |(deriv (ismailPsi ν q m) (x₀ : ℂ)).re| := by
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
          rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ ((m : ℝ) * μ₀⁻¹ * (μ₀⁻¹) ^ m) * M₀ + (μ₀⁻¹) ^ m * (2 / μ₀ ^ 3) * M₀ := by
          have hre1 := (Complex.abs_re_le_norm _).trans (hpsi m).1
          have hre2 := (Complex.abs_re_le_norm _).trans (hpsi m).2
          rw [hpow_m1, hpow_m, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg m),
            abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ₀.le) m)
              (inv_nonneg.mpr hμ₀.le)),
            abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ₀.le) m),
            show |-2 / μ₀ ^ 3| = 2 / μ₀ ^ 3 by
              rw [abs_div, abs_neg, abs_two, abs_of_pos (pow_pos hμ₀ 3)]]
          refine add_le_add (mul_le_mul (le_of_eq (by ring)) hre1 (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left le_rfl (by positivity)) hre2 (abs_nonneg _)
              (by positivity))
      _ = ((m : ℝ) * μ₀⁻¹ + 2 / μ₀ ^ 3) * M₀ * (μ₀⁻¹) ^ m := by ring
      _ ≤ (m + 1 : ℝ) * C₁ * (μ₀⁻¹) ^ m := by
          have hpos3 : 0 ≤ (m : ℝ) * (2 / μ₀ ^ 3) := by positivity
          have hpos1 : 0 ≤ μ₀⁻¹ := inv_nonneg.mpr hμ₀.le
          have h1 : (m : ℝ) * μ₀⁻¹ + 2 / μ₀ ^ 3 ≤ (m + 1 : ℝ) * (μ₀⁻¹ + 2 / μ₀ ^ 3) := by
            linarith only [hpos3, hpos1,
              show (m + 1 : ℝ) * (μ₀⁻¹ + 2 / μ₀ ^ 3) =
                (m : ℝ) * μ₀⁻¹ + 2 / μ₀ ^ 3 + μ₀⁻¹ + (m : ℝ) * (2 / μ₀ ^ 3) by ring]
          have h2 : (m + 1 : ℝ) * (μ₀⁻¹ + 2 / μ₀ ^ 3) ≤
              (m + 1 : ℝ) * max (μ₀⁻¹ + 2 / μ₀ ^ 3) 1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          have hlin := h1.trans h2
          exact mul_le_mul_of_nonneg_right
            (by simpa [C₁, mul_assoc] using mul_le_mul_of_nonneg_right hlin hM₀.le) (by positivity)
  have hlim : Tendsto (fun m : ℕ ↦ (2 * C₁ * M₀ * μ₀⁻¹) *
      ((m + 2 : ℝ) * ismailWeight ν q m * ((μ₀⁻¹) ^ 2) ^ m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_ismailWeight_mul_pow (ν := ν) hq0 hq1 (sq_nonneg μ₀⁻¹)).const_mul
        (2 * C₁ * M₀ * μ₀⁻¹)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ismailWeight_pos hq0 m)]
  calc ismailWeight ν q m * |deriv (Y m) μ₀ * Y (m + 1) μ₀ - Y m μ₀ * deriv (Y (m + 1)) μ₀|
      ≤ ismailWeight ν q m *
          (|deriv (Y m) μ₀| * |Y (m + 1) μ₀| + |Y m μ₀| * |deriv (Y (m + 1)) μ₀|) := by
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (ismailWeight_pos hq0 m).le
        rw [abs_mul (deriv (Y m) μ₀), abs_mul (Y m μ₀)]
    _ ≤ ismailWeight ν q m * (((m + 1 : ℝ) * C₁ * (μ₀⁻¹) ^ m) * (M₀ * (μ₀⁻¹) ^ (m + 1)) +
          (M₀ * (μ₀⁻¹) ^ m) * ((m + 2 : ℝ) * C₁ * (μ₀⁻¹) ^ (m + 1))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (hY'_le m) (hY0_le (m + 1)) (abs_nonneg _) (by positivity))
          (mul_le_mul (hY0_le m) ((hY'_le (m + 1)).trans_eq (by push_cast; ring))
            (abs_nonneg _) (by positivity)))
          (ismailWeight_pos hq0 m).le
    _ ≤ (2 * C₁ * M₀ * μ₀⁻¹) * ((m + 2 : ℝ) * ismailWeight ν q m * ((μ₀⁻¹) ^ 2) ^ m) := by
        have hm_le : ((m + 1 : ℝ) + (m + 2 : ℝ)) ≤ 2 * (m + 2 : ℝ) := by linarith
        have hsq : ((μ₀⁻¹) ^ 2) ^ m = (μ₀⁻¹) ^ m * (μ₀⁻¹) ^ m := by rw [sq, mul_pow]
        rw [pow_succ (μ₀⁻¹) m, hsq]
        have hfac : ismailWeight ν q m *
              (((m + 1 : ℝ) * C₁ * (μ₀⁻¹) ^ m) * (M₀ * ((μ₀⁻¹) ^ m * μ₀⁻¹)) +
                (M₀ * (μ₀⁻¹) ^ m) * ((m + 2 : ℝ) * C₁ * ((μ₀⁻¹) ^ m * μ₀⁻¹))) =
              ((m + 1 : ℝ) + (m + 2 : ℝ)) *
                (C₁ * M₀ * μ₀⁻¹ * ismailWeight ν q m * ((μ₀⁻¹) ^ m * (μ₀⁻¹) ^ m)) := by ring
        rw [hfac]
        calc ((m + 1 : ℝ) + (m + 2 : ℝ)) *
              (C₁ * M₀ * μ₀⁻¹ * ismailWeight ν q m * ((μ₀⁻¹) ^ m * (μ₀⁻¹) ^ m))
            ≤ (2 * (m + 2 : ℝ)) *
              (C₁ * M₀ * μ₀⁻¹ * ismailWeight ν q m * ((μ₀⁻¹) ^ m * (μ₀⁻¹) ^ m)) :=
              mul_le_mul_of_nonneg_right hm_le
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₁ hM₀.le)
                  (inv_nonneg.mpr hμ₀.le)) (ismailWeight_pos hq0 m).le) (by positivity))
          _ = (2 * C₁ * M₀ * μ₀⁻¹) *
              ((m + 2 : ℝ) * ismailWeight ν q m * ((μ₀⁻¹) ^ m * (μ₀⁻¹) ^ m)) := by ring

private lemma ismailPsi_zero_simple {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hz₀ : ismailPsi ν q 0 (x₀ : ℂ) = 0) :
    deriv (ismailPsi ν q 0) (x₀ : ℂ) ≠ 0 := by
  set μ₀ : ℝ := 1 / Real.sqrt x₀
  have hμ₀ : 0 < μ₀ := one_div_pos.mpr (Real.sqrt_pos.mpr hx₀)
  have hx₀_eq : x₀ = (μ₀ ^ 2)⁻¹ := by
    dsimp only [μ₀]; rw [div_pow, one_pow, Real.sq_sqrt hx₀.le, one_div, inv_inv]
  let Y : ℕ → ℝ → ℝ := fun m μ ↦ μ ^ (-(m : ℤ)) * (ismailPsi ν q m (((μ ^ 2)⁻¹ : ℝ) : ℂ)).re
  obtain ⟨hY_diff, hY_rec⟩ := ismailY_diff_and_rec hq0 hq1 hν
  let Y₀ : ℕ → ℝ := fun m ↦ Y m μ₀
  let Y' : ℕ → ℝ := fun m ↦ deriv (Y m) μ₀
  have hY₀0 : Y₀ 0 = 0 := by
    dsimp only [Y₀, Y]; rw [← hx₀_eq, hz₀, Complex.zero_re, mul_zero]
  have hY₀_rec : ∀ m : ℕ,
      Y₀ m + ismailA ν q m * Y₀ (m + 2) = (1 - ismailA ν q m) * μ₀ * Y₀ (m + 1) :=
    fun m ↦ hY_rec m hμ₀.ne'
  have hY'_rec : ∀ m : ℕ,
      Y' m + ismailA ν q m * Y' (m + 2) = (1 - ismailA ν q m) * (Y₀ (m + 1) + μ₀ * Y' (m + 1)) := by
    intro m
    have hL : HasDerivAt (fun μ ↦ Y m μ + ismailA ν q m * Y (m + 2) μ)
        (Y' m + ismailA ν q m * Y' (m + 2)) μ₀ :=
      ((hY_diff m hμ₀.ne').hasDerivAt).add (((hY_diff (m + 2) hμ₀.ne').hasDerivAt).const_mul _)
    have hR : HasDerivAt (fun μ ↦ (1 - ismailA ν q m) * μ * Y (m + 1) μ)
        ((1 - ismailA ν q m) * (1 * Y₀ (m + 1) + μ₀ * Y' (m + 1))) μ₀ := by
      have h1 : HasDerivAt (fun μ : ℝ ↦ (1 - ismailA ν q m) * μ) (1 - ismailA ν q m) μ₀ := by
        simpa using (hasDerivAt_id μ₀).const_mul (1 - ismailA ν q m)
      convert h1.mul ((hY_diff (m + 1) hμ₀.ne').hasDerivAt) using 1
      dsimp only [Y₀, Y']; ring
    have hEq : (fun μ ↦ (1 - ismailA ν q m) * μ * Y (m + 1) μ) =ᶠ[𝓝 μ₀]
        fun μ ↦ Y m μ + ismailA ν q m * Y (m + 2) μ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hμ₀.ne'] with μ hμ
      exact (hY_rec m hμ).symm
    simpa only [one_mul] using (hL.congr_of_eventuallyEq hEq).unique hR
  have hY₀1 : Y₀ 1 ≠ 0 := by
    intro h1
    have hall : ∀ m : ℕ, Y₀ m = 0 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rcases m with _ | _ | m
        · exact hY₀0
        · exact h1
        · have hm := hY₀_rec m
          rw [ih m (by omega), ih (m + 1) (by omega), zero_add, mul_zero] at hm
          exact (mul_eq_zero.mp hm).resolve_left (ismailA_pos hq0 m).ne'
    have hlim : Tendsto (fun m : ℕ ↦ ismailPsi ν q m (x₀ : ℂ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℂ))).congr fun m ↦ by
        have hm := hall m
        have hre : (ismailPsi ν q m (x₀ : ℂ)).re = 0 := by
          dsimp only [Y₀, Y] at hm; rw [← hx₀_eq] at hm
          exact (mul_eq_zero.mp hm).resolve_left (zpow_ne_zero _ hμ₀.ne')
        exact (Complex.ext hre (ismailPsi_ofReal_im_zero hq0 hq1 hν m x₀)).symm
    exact one_ne_zero (tendsto_nhds_unique (tendsto_ismailPsi_atTop hq0 hq1 hν (x₀ : ℂ)) hlim)
  let D : ℕ → ℝ := fun m ↦ ismailWeight ν q m * (Y' m * Y₀ (m + 1) - Y₀ m * Y' (m + 1))
  have hD_step : ∀ m : ℕ,
      D m - D (m + 1) = ismailWeight ν q m * (1 - ismailA ν q m) * (Y₀ (m + 1)) ^ 2 := fun m ↦ by
    have hm1 := hY'_rec m; have hm0 := hY₀_rec m; dsimp only [D]; rw [ismailWeight]
    linear_combination ismailWeight ν q m * Y₀ (m + 1) * hm1 - ismailWeight ν q m * Y' (m + 1) * hm0
  have hD_sum : ∀ N : ℕ, D 0 - D N =
      ∑ m ∈ Finset.range N, ismailWeight ν q m * (1 - ismailA ν q m) * (Y₀ (m + 1)) ^ 2 :=
    fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ← ih, ← hD_step N]; ring
  have hD_tendsto : Tendsto D atTop (𝓝 0) := ismailD_tendsto_zero hq0 hq1 hν hx₀
  have hD0_ge : ismailWeight ν q 0 * (1 - ismailA ν q 0) * (Y₀ 1) ^ 2 ≤ D 0 := by
    have hle : ∀ N : ℕ, 1 ≤ N →
        ismailWeight ν q 0 * (1 - ismailA ν q 0) * (Y₀ 1) ^ 2 ≤ D 0 - D N := fun N hN ↦ by
      rw [hD_sum N]
      exact Finset.single_le_sum
        (f := fun m ↦ ismailWeight ν q m * (1 - ismailA ν q m) * (Y₀ (m + 1)) ^ 2)
        (fun m _ ↦ mul_nonneg (mul_nonneg (ismailWeight_pos hq0 m).le
          (sub_nonneg.mpr (ismailA_lt_one hq0 hq1 hν m).le)) (sq_nonneg _))
        (Finset.mem_range.mpr hN)
    simpa using ge_of_tendsto ((tendsto_const_nhds (x := D 0)).sub hD_tendsto)
      (eventually_atTop.mpr ⟨1, hle⟩)
  have hD0_pos : 0 < D 0 := lt_of_lt_of_le
    (mul_pos (mul_pos (ismailWeight_pos hq0 0) (sub_pos.mpr (ismailA_lt_one hq0 hq1 hν 0)))
      (sq_pos_of_ne_zero hY₀1)) hD0_ge
  have hD0_eq : D 0 = (-2 / μ₀ ^ 3) * (deriv (ismailPsi ν q 0) (x₀ : ℂ)).re * Y₀ 1 := by
    have h0deriv := ismailY_deriv_formula hq0 hq1 hν hx₀ 0
    have h0deriv' : Y' 0 = (-2 / μ₀ ^ 3) * (deriv (ismailPsi ν q 0) (x₀ : ℂ)).re := by
      dsimp only [Y']
      dsimp only [Y] at h0deriv ⊢
      rw [show μ₀ = 1 / Real.sqrt x₀ from rfl, h0deriv]
      simp
    dsimp only [D]
    rw [ismailWeight, hY₀0, zero_mul, sub_zero, one_mul, h0deriv']
  intro hderiv
  rw [hderiv, Complex.zero_re, mul_zero, zero_mul] at hD0_eq
  exact hD0_pos.ne' hD0_eq

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ w ∈ s, 1 ≤ f w) : 1 ≤ ∏ w ∈ s, f w :=
  Finset.prod_induction f (fun x ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl h

private lemma ismailPsi_divisor_eq {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (S₀ : Finset ℂ) (hS₀ : ∀ z : ℂ, z ∈ S₀ ↔ ismailPsi ν q 0 z = 0) :
    MeromorphicOn.divisor (ismailPsi ν q 0) Set.univ =
      MeromorphicOn.divisor (fun z ↦ ∏ w ∈ S₀, (z - w)) Set.univ := by
  have hpsi_an : AnalyticOnNhd ℂ (ismailPsi ν q 0) Set.univ :=
    (ismailPsi_differentiable hq0 hq1 hν 0).differentiableOn.analyticOnNhd isOpen_univ
  have hlin_an : ∀ w ∈ S₀, MeromorphicOn (fun z : ℂ ↦ z - w) Set.univ := fun w _ ↦
    ((differentiable_id.sub_const w).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  have hlin_ord : ∀ w ∈ S₀, ∀ z ∈ (Set.univ : Set ℂ),
      meromorphicOrderAt (fun u : ℂ ↦ u - w) z ≠ ⊤ := fun w _ z _ ↦ by
    have ha : AnalyticAt ℂ (fun u : ℂ ↦ u - w) z := analyticAt_id.sub analyticAt_const
    rw [ha.meromorphicOrderAt_eq]
    by_cases hzw : z = w
    · subst hzw
      rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self z) (by simp)]
      exact WithTop.coe_ne_top
    · rw [ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hzw)]
      exact WithTop.coe_ne_top
  ext z
  rw [MeromorphicOn.divisor_fun_prod hlin_an hlin_ord, Function.locallyFinsuppWithin.coe_sum,
    Finset.sum_apply, MeromorphicOn.AnalyticOnNhd.divisor_apply hpsi_an (Set.mem_univ z)]
  by_cases hz : ismailPsi ν q 0 z = 0
  · obtain ⟨him, hre⟩ := ismailPsi_zero_pos hq0 hq1 hν hz
    have hsimp : deriv (ismailPsi ν q 0) z ≠ 0 := by
      rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him])] at hz ⊢
      exact ismailPsi_zero_simple hq0 hq1 hν hre hz
    rw [(hpsi_an z (Set.mem_univ z)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hsimp]
    have hzs : z ∈ S₀ := (hS₀ z).mpr hz
    have hsum1 : ∑ w ∈ S₀, MeromorphicOn.divisor (fun u : ℂ ↦ u - w) Set.univ z = 1 := by
      rw [Finset.sum_eq_single z (fun w _ hwz ↦ ?_) (fun hnot ↦ False.elim (hnot hzs))]
      · have ha : AnalyticOnNhd ℂ (fun u : ℂ ↦ u - z) Set.univ := fun u _ ↦
          analyticAt_id.sub analyticAt_const
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha (Set.mem_univ z),
          (ha z (Set.mem_univ z)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
            (sub_self z) (by simp)]
        rfl
      · have ha : AnalyticOnNhd ℂ (fun u : ℂ ↦ u - w) Set.univ := fun u _ ↦
          analyticAt_id.sub analyticAt_const
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha (Set.mem_univ z),
          (ha z (Set.mem_univ z)).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hwz.symm)]
        rfl
    simpa using hsum1.symm
  · rw [(hpsi_an z (Set.mem_univ z)).analyticOrderAt_eq_zero.mpr hz]
    have hsum0 : ∑ w ∈ S₀, MeromorphicOn.divisor (fun u : ℂ ↦ u - w) Set.univ z = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have ha : AnalyticOnNhd ℂ (fun u : ℂ ↦ u - w) Set.univ := fun u _ ↦
          analyticAt_id.sub analyticAt_const
        have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun heq ↦ hz (heq ▸ (hS₀ w).mp hw)
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha (Set.mem_univ z),
          (ha z (Set.mem_univ z)).analyticOrderAt_eq_zero.mpr hzw]
        rfl
    simpa using hsum0.symm

private lemma ismailPsi_eq_prod_mul_const_absurd {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : -1 < ν) (S₀ : Finset ℂ) (a : ℂ)
    (hpsi_eqP : ∀ z : ℂ, ismailPsi ν q 0 z = (∏ w ∈ S₀, (z - w)) * Complex.exp a) : False := by
  have hqr : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  set P : ℂ → ℂ := fun z ↦ ∏ w ∈ S₀, (z - w)
  set R₀ : ℝ := ∑ w ∈ S₀, ‖w‖
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set K : ℕ := S₀.card + 1
  set cK : ℝ := q ^ (K * (K - 1)) * ismailA ν q 0 ^ K *
    TauCeti.qPochhammerInf (ismailA ν q (0 + K)) q / TauCeti.qPochhammer q q K
  have hcK : 0 < cK := by
    have hne : TauCeti.qPochhammerInf (ismailA ν q (0 + K)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr
        (by rw [Real.norm_of_nonneg (ismailA_pos hq0 _).le]; exact ismailA_lt_one hq0 hq1 hν _)
    have hnn : 0 ≤ TauCeti.qPochhammerInf (ismailA ν q (0 + K)) q := ge_of_tendsto
      (TauCeti.tendsto_qPochhammer hqr (ismailA ν q (0 + K)))
      (Eventually.of_forall fun m ↦
        (TauCeti.qPochhammer_pos (ismailA_lt_one hq0 hq1 hν (0 + K)) hq0.le hq1.le m).le)
    exact div_pos (mul_pos (mul_pos (pow_pos hq0 _) (pow_pos (ismailA_pos hq0 0) K))
      (lt_of_le_of_ne hnn hne.symm)) (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le K)
  set M : ℝ := 2 ^ S₀.card * ‖Complex.exp a‖
  set r : ℝ := max (R₀ + 1) (M / cK + 1)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (by linarith) (le_max_left _ _))
  have hP_upper : ‖P (-(r : ℂ))‖ ≤ (2 * r) ^ S₀.card := by
    calc ‖P (-(r : ℂ))‖
        = ∏ w ∈ S₀, ‖-(r : ℂ) - w‖ := by simp [P, norm_prod]
      _ ≤ ∏ _w ∈ S₀, (2 * r) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w hw ↦ by
          have hwR : ‖w‖ ≤ R₀ :=
            Finset.single_le_sum (f := fun x : ℂ ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hw
          calc ‖-(r : ℂ) - w‖ ≤ ‖-(r : ℂ)‖ + ‖w‖ := norm_sub_le _ _
            _ ≤ r + R₀ := by rw [norm_neg, Complex.norm_of_nonneg hr_pos.le]; linarith
            _ ≤ 2 * r := by linarith [le_max_left (R₀ + 1) (M / cK + 1)]
      _ = (2 * r) ^ S₀.card := by simp
  have hterm_ge : cK * r ^ K ≤ ‖ismailPsi ν q 0 (-(r : ℂ))‖ := by
    have hsumR := summable_ismailPsi_term hq0 hq1 hν 0 (-(r : ℂ))
    have hterm_nn : ∀ k : ℕ, 0 ≤ ismailCoeffReal ν q 0 k * (-r) ^ k := fun k ↦ by
      have hinf_nn : 0 ≤ TauCeti.qPochhammerInf (ismailA ν q (0 + k)) q := ge_of_tendsto
        (TauCeti.tendsto_qPochhammer hqr (ismailA ν q (0 + k)))
        (Eventually.of_forall fun m ↦
          (TauCeti.qPochhammer_pos (ismailA_lt_one hq0 hq1 hν (0 + k)) hq0.le hq1.le m).le)
      rw [ismailCoeffReal, show (-r) ^ k = (-1 : ℝ) ^ k * r ^ k by rw [← neg_one_mul, mul_pow],
        show (-1 : ℝ) ^ k * q ^ (k * (k - 1)) * ismailA ν q 0 ^ k *
            TauCeti.qPochhammerInf (ismailA ν q (0 + k)) q / TauCeti.qPochhammer q q k *
            ((-1 : ℝ) ^ k * r ^ k) =
          (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (q ^ (k * (k - 1)) * ismailA ν q 0 ^ k *
            TauCeti.qPochhammerInf (ismailA ν q (0 + k)) q * r ^ k)) /
            TauCeti.qPochhammer q q k by ring, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq0.le _)
        (pow_nonneg (ismailA_pos hq0 0).le _)) hinf_nn) (pow_nonneg hr_pos.le k))
        (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k).le
    have htermK : cK * r ^ K = ismailCoeffReal ν q 0 K * (-r) ^ K := by
      rw [ismailCoeffReal, show (-r) ^ K = (-1 : ℝ) ^ K * r ^ K by rw [← neg_one_mul, mul_pow],
        show (-1 : ℝ) ^ K * q ^ (K * (K - 1)) * ismailA ν q 0 ^ K *
            TauCeti.qPochhammerInf (ismailA ν q (0 + K)) q / TauCeti.qPochhammer q q K *
            ((-1 : ℝ) ^ K * r ^ K) =
          (((-1 : ℝ) ^ K * (-1 : ℝ) ^ K) * cK) * r ^ K by dsimp only [cK]; ring,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hsum_real : Summable fun k : ℕ ↦ ismailCoeffReal ν q 0 k * (-r) ^ k :=
      Complex.summable_ofReal.mp (hsumR.of_norm.congr fun k ↦ by push_cast; rfl)
    have hre : (ismailPsi ν q 0 (-(r : ℂ))).re =
        ∑' k : ℕ, ismailCoeffReal ν q 0 k * (-r) ^ k := by
      rw [ismailPsi_eq_tsum_ofReal hq0 hq1 hν, show (fun k : ℕ ↦ (ismailCoeffReal ν q 0 k : ℂ) *
          (-(r : ℂ)) ^ k) = fun k ↦ ((ismailCoeffReal ν q 0 k * (-r) ^ k : ℝ) : ℂ) from
          funext fun k ↦ by push_cast; rfl,
        ← Complex.ofReal_tsum _, Complex.ofReal_re]
    calc cK * r ^ K = ismailCoeffReal ν q 0 K * (-r) ^ K := htermK
      _ ≤ ∑' k : ℕ, ismailCoeffReal ν q 0 k * (-r) ^ k :=
          hsum_real.le_tsum K (fun k _ ↦ hterm_nn k)
      _ = (ismailPsi ν q 0 (-(r : ℂ))).re := hre.symm
      _ ≤ ‖ismailPsi ν q 0 (-(r : ℂ))‖ := Complex.re_le_norm _
  have hcontra : cK * r ^ K ≤ M * r ^ S₀.card := by
    calc cK * r ^ K ≤ ‖ismailPsi ν q 0 (-(r : ℂ))‖ := hterm_ge
      _ = ‖P (-(r : ℂ))‖ * ‖Complex.exp a‖ := by rw [hpsi_eqP, norm_mul]
      _ ≤ (2 * r) ^ S₀.card * ‖Complex.exp a‖ :=
          mul_le_mul_of_nonneg_right hP_upper (norm_nonneg _)
      _ = M * r ^ S₀.card := by rw [mul_pow]; dsimp only [M]; ring
  have h_div : cK * r ≤ M := by
    rw [show K = S₀.card + 1 from rfl, pow_succ] at hcontra
    have hrS : 0 < r ^ S₀.card := pow_pos hr_pos _
    nlinarith
  have hr_gt : M < cK * r := by
    calc M = cK * (M / cK) := by field_simp [hcK.ne']
      _ < cK * (M / cK + 1) := by nlinarith
      _ ≤ cK * r := mul_le_mul_of_nonneg_left (le_max_right _ _) hcK.le
  linarith

private lemma ismailPsi_eq_prod_mul_cexp_absurd {ν q : ℝ}
    (S₀ : Finset ℂ) (a b : ℂ) (hb : b ≠ 0) (hord_psi : TauCeti.OrderLE (ismailPsi ν q 0) 0)
    (hpsi_eq : ∀ z : ℂ, ismailPsi ν q 0 z = (∏ w ∈ S₀, (z - w)) * Complex.exp (a + b * z)) :
    False := by
  let P : ℂ → ℂ := fun z ↦ ∏ w ∈ S₀, (z - w)
  set R₀ : ℝ := ∑ w ∈ S₀, ‖w‖
  have hP_ge_one : ∀ z : ℂ, R₀ + 1 ≤ ‖z‖ → 1 ≤ ‖P z‖ := fun z hz ↦ by
    rw [show ‖P z‖ = ∏ w ∈ S₀, ‖z - w‖ from by simp [P, norm_prod]]
    refine one_le_prod_real S₀ _ fun w hw ↦ ?_
    have hwR : ‖w‖ ≤ R₀ :=
      Finset.single_le_sum (f := fun x : ℂ ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hw
    exact (by linarith [norm_sub_norm_le z w] : 1 ≤ ‖z - w‖)
  have hb_norm : 0 < ‖b‖ := norm_pos_iff.mpr hb
  obtain ⟨C, hC⟩ := (hord_psi.isBigO (by norm_num : (0 : ℝ) < 1 / 2)).bound
  obtain ⟨R₁, _, hR₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hC
  have hgrowth : Tendsto
      (fun r : ℝ ↦ ‖b‖ * r - (r ^ (1 / 2 : ℝ) + |Real.log (max C 1)| + |a.re|))
      atTop atTop := by
    have h12 : (fun r : ℝ ↦ r ^ (1 / 2 : ℝ) + |Real.log (max C 1)| + |a.re|) =o[atTop]
        fun r : ℝ ↦ ‖b‖ * r := by
      refine IsLittleO.add (IsLittleO.add ?_ ?_) ?_
      · have hhalf : (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) =o[atTop] fun r : ℝ ↦ r := by
          refine Asymptotics.isLittleO_of_tendsto' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hz
            exact False.elim (hr.ne' hz)) ?_
          refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          conv_rhs => rhs; rw [← Real.rpow_one r]
          rw [← Real.rpow_sub hr]; norm_num
        exact hhalf.const_mul_right hb_norm.ne'
      · simpa [Real.rpow_one] using
          (isLittleO_const_rpow_atTop_bz |Real.log (max C 1)| one_pos).const_mul_right hb_norm.ne'
      · simpa [Real.rpow_one] using
          (isLittleO_const_rpow_atTop_bz |a.re| one_pos).const_mul_right hb_norm.ne'
    have hdiv : Tendsto (fun r : ℝ ↦ 1 - (r ^ (1 / 2 : ℝ) + |Real.log (max C 1)| + |a.re|) /
        (‖b‖ * r)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h12.tendsto_div_nhds_zero
    have hmul := (tendsto_id.const_mul_atTop hb_norm).atTop_mul_pos
      (by norm_num : (0 : ℝ) < 1) hdiv
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hbr : ‖b‖ * r ≠ 0 := (mul_pos hb_norm hr).ne'
    change ‖b‖ * r * (1 - (r ^ (1 / 2 : ℝ) + |Real.log (max C 1)| + |a.re|) / (‖b‖ * r)) =
      ‖b‖ * r - (r ^ (1 / 2 : ℝ) + |Real.log (max C 1)| + |a.re|)
    field_simp [hbr]
  obtain ⟨r, ⟨⟨hr_pos, hr_R0⟩, hr_R1⟩, hr_big⟩ :=
    (eventually_gt_atTop (0 : ℝ) |>.and (eventually_ge_atTop (R₀ + 1)) |>.and
      (eventually_ge_atTop R₁) |>.and (hgrowth.eventually_gt_atTop 0)).exists
  let u : ℂ := starRingEnd ℂ b / (‖b‖ : ℂ)
  let z : ℂ := (r : ℂ) * u
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hb_norm.le, div_self hb_norm.ne']
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
  have hbz : b * z = ((‖b‖ * r : ℝ) : ℂ) := by
    dsimp only [z, u]
    have hmul : b * starRingEnd ℂ b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc b * ((r : ℂ) * (starRingEnd ℂ b / (‖b‖ : ℂ)))
        = (r : ℂ) * (b * starRingEnd ℂ b) / (‖b‖ : ℂ) := by ring
      _ = (r : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ) / (‖b‖ : ℂ) := by rw [hmul]
      _ = ((‖b‖ * r : ℝ) : ℂ) := by push_cast; field_simp [hb_norm.ne']
  have hlow : Real.exp (a.re + ‖b‖ * r) ≤ ‖ismailPsi ν q 0 z‖ := by
    have h1P : 1 ≤ ‖P z‖ := hP_ge_one z (by rw [hz_norm]; exact hr_R0)
    rw [hpsi_eq z, norm_mul, hbz, Complex.norm_exp, Complex.add_re, Complex.ofReal_re]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1P
  have hupp : ‖ismailPsi ν q 0 z‖ ≤ max C 1 * Real.exp (r ^ (1 / 2 : ℝ)) := by
    have hC_z := hR₁ (x := z) (by simpa [hz_norm] using hr_R1)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hz_norm] at hC_z
    exact hC_z.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)
  have hC1_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hexp_le : Real.exp (a.re + ‖b‖ * r) ≤
      Real.exp (Real.log (max C 1) + r ^ (1 / 2 : ℝ)) := by
    rw [Real.exp_add (Real.log (max C 1)), Real.exp_log hC1_pos]; exact hlow.trans hupp
  have harg_le := Real.exp_le_exp.mp hexp_le
  linarith [neg_le_abs a.re, le_abs_self (Real.log (max C 1))]

private lemma ismailPsi_infinite_zeros {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (S : Finset ℂ) : ∃ x : ℝ, 0 < x ∧ (x : ℂ) ∉ S ∧ ismailPsi ν q 0 (x : ℂ) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hall_mem : ∀ z : ℂ, ismailPsi ν q 0 z = 0 → z ∈ S := fun z hz ↦ by
    obtain ⟨him, hre⟩ := ismailPsi_zero_pos hq0 hq1 hν hz
    have hx := hno z.re hre
    rw [show (z.re : ℂ) = z from Complex.ext rfl him.symm] at hx
    exact by_contra fun hnot ↦ hx hnot hz
  set S₀ : Finset ℂ := S.filter (fun z ↦ ismailPsi ν q 0 z = 0)
  have hS₀ : ∀ z : ℂ, z ∈ S₀ ↔ ismailPsi ν q 0 z = 0 := fun z ↦
    ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hall_mem z h, h⟩⟩
  let P : ℂ → ℂ := fun z ↦ ∏ w ∈ S₀, (z - w)
  have hP_an : AnalyticOnNhd ℂ P Set.univ :=
    (by fun_prop : Differentiable ℂ P).differentiableOn.analyticOnNhd isOpen_univ
  have hpsi_an : AnalyticOnNhd ℂ (ismailPsi ν q 0) Set.univ :=
    (ismailPsi_differentiable hq0 hq1 hν 0).differentiableOn.analyticOnNhd isOpen_univ
  have hpsi0 : ismailPsi ν q 0 0 ≠ 0 := ismailPsi_zero_ne_zero hq0 hq1 hν
  have hP0 : P 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw ↦
    sub_ne_zero.mpr fun h0 ↦ hpsi0 (h0 ▸ (hS₀ w).mp hw)
  obtain ⟨L, hL, hfac⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hpsi_an hP_an
    ⟨0, Set.mem_univ 0, hpsi0⟩ ⟨0, Set.mem_univ 0, hP0⟩
    (ismailPsi_divisor_eq hq0 hq1 hν S₀ hS₀)
  have hL_diff : Differentiable ℂ L := differentiableOn_univ.mp hL
  have hfac_all : ∀ z : ℂ, ismailPsi ν q 0 z = P z * Complex.exp (L z) :=
    fun z ↦ hfac (Set.mem_univ z)
  have hqc : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one_bz hq0 hq1
  have hb0 : ∀ k : ℕ, ((ismailA ν q 0 : ℝ) : ℂ) * (q : ℂ) ^ k ≠ 1 := fun k ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← ismailA_add hq0 0 k, zero_add]
    exact Complex.ofReal_ne_one.mpr (ismailA_lt_one hq0 hq1 hν k).ne
  have hord_psi : TauCeti.OrderLE (ismailPsi ν q 0) 0 := by
    have hfun : ismailPsi ν q 0 = fun z ↦
        TauCeti.qPochhammerInf ((ismailA ν q 0 : ℝ) : ℂ) (q : ℂ) *
          phi01 ((ismailA ν q 0 : ℝ) : ℂ) (q : ℂ) (-((ismailA ν q 0 : ℝ) : ℂ) * z + 0) :=
      funext fun z ↦ by simp [ismailPsi]
    rw [hfun]
    exact ((orderLE_zero_phi01 hqc hb0).comp_mul_add _ 0).const_mul _
  set R₀ : ℝ := ∑ w ∈ S₀, ‖w‖
  have hP_ge_one : ∀ z : ℂ, R₀ + 1 ≤ ‖z‖ → 1 ≤ ‖P z‖ := fun z hz ↦ by
    rw [show ‖P z‖ = ∏ w ∈ S₀, ‖z - w‖ from by simp [P, norm_prod]]
    refine one_le_prod_real S₀ _ fun w hw ↦ ?_
    have hwR : ‖w‖ ≤ R₀ :=
      Finset.single_le_sum (f := fun x : ℂ ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hw
    exact (by linarith [norm_sub_norm_le z w] : 1 ≤ ‖z - w‖)
  have hord_exp : TauCeti.OrderLE (fun z ↦ Complex.exp (L z)) 1 := by
    refine (Asymptotics.IsBigO.orderLE (Asymptotics.IsBigO.of_bound 1 ?_) hord_psi).mono one_pos.le
    filter_upwards [eventually_cobounded_le_norm (R₀ + 1)] with z hz
    calc ‖Complex.exp (L z)‖ ≤ ‖P z‖ * ‖Complex.exp (L z)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (hP_ge_one z hz)
      _ = 1 * ‖ismailPsi ν q 0 z‖ := by rw [one_mul, ← norm_mul, hfac_all z]
  have hL_aff := hord_exp.eq_affine_of_cexp hL_diff
  by_cases hb : deriv L 0 = 0
  · exact ismailPsi_eq_prod_mul_const_absurd hq0 hq1 hν S₀ (L 0) fun z ↦ by
      rw [hfac_all z, hL_aff z, hb, zero_mul, add_zero]
  · exact ismailPsi_eq_prod_mul_cexp_absurd S₀ (L 0) (deriv L 0) hb hord_psi
      fun z ↦ by rw [hfac_all z, hL_aff z]

/-- Positivity, reality, and simplicity of every zero of
$z \mapsto {}_0\phi_1(-; q^{\nu+1}; q, -q^{\nu+1} c z)$
for $0 < q < 1$, $\nu > -1$, and $c > 0$ (Ismail 1982, Theorem 4.2, part 1). -/
theorem phi01_qBessel2_zero_pos_and_simple {ν q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (hc : 0 < c) {z₀ : ℂ}
    (hz₀ : phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
      (-((q : ℂ) ^ ((ν : ℂ) + 1)) * (c : ℂ) * z₀) = 0) :
    z₀.im = 0 ∧ 0 < z₀.re ∧
      deriv (fun z : ℂ ↦ phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
        (-((q : ℂ) ^ ((ν : ℂ) + 1)) * (c : ℂ) * z)) z₀ ≠ 0 := by
  have ha_eq : ((ismailA ν q 0 : ℝ) : ℂ) = (q : ℂ) ^ ((ν : ℂ) + 1) := by
    rw [ismailA, Nat.cast_zero, add_zero, Complex.ofReal_cpow hq0.le]
    push_cast; rfl
  have hpsi_eq : ∀ z : ℂ, ismailPsi ν q 0 ((c : ℂ) * z) =
      TauCeti.qPochhammerInf ((ismailA ν q 0 : ℝ) : ℂ) (q : ℂ) *
        phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
          (-((q : ℂ) ^ ((ν : ℂ) + 1)) * (c : ℂ) * z) := fun z ↦ by
    rw [ismailPsi, ha_eq]; ring_nf
  have hcz : ismailPsi ν q 0 ((c : ℂ) * z₀) = 0 := by rw [hpsi_eq z₀, hz₀, mul_zero]
  obtain ⟨him, hre⟩ := ismailPsi_zero_pos hq0 hq1 hν hcz
  have hz₀_im : z₀.im = 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_left hc.ne'
  have hz₀_re : 0 < z₀.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact (mul_pos_iff_of_pos_left hc).mp hre
  have hsimp : deriv (ismailPsi ν q 0) ((c : ℂ) * z₀) ≠ 0 := by
    have hcz_eq : (c : ℂ) * z₀ = ((c * z₀.re : ℝ) : ℂ) := Complex.ext (by simp) him
    rw [hcz_eq] at hcz ⊢
    exact ismailPsi_zero_simple hq0 hq1 hν (mul_pos hc hz₀_re) hcz
  have hderiv_rel : deriv (fun z : ℂ ↦ ismailPsi ν q 0 ((c : ℂ) * z)) z₀ =
      (c : ℂ) * deriv (ismailPsi ν q 0) ((c : ℂ) * z₀) := by
    have h1 := ((ismailPsi_differentiable hq0 hq1 hν 0 ((c : ℂ) * z₀)).hasDerivAt).comp z₀
      ((hasDerivAt_id z₀).const_mul (c : ℂ))
    rw [show (fun z : ℂ ↦ ismailPsi ν q 0 ((c : ℂ) * z)) =
        ismailPsi ν q 0 ∘ fun z : ℂ ↦ (c : ℂ) * z from rfl, h1.deriv, mul_comm, mul_one]
  refine ⟨hz₀_im, hz₀_re, fun h0 ↦ ?_⟩
  have hd_psi : deriv (fun z : ℂ ↦ ismailPsi ν q 0 ((c : ℂ) * z)) z₀ = 0 := by
    rw [show (fun z : ℂ ↦ ismailPsi ν q 0 ((c : ℂ) * z)) =
        fun z : ℂ ↦ TauCeti.qPochhammerInf ((ismailA ν q 0 : ℝ) : ℂ) (q : ℂ) *
          phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
            (-((q : ℂ) ^ ((ν : ℂ) + 1)) * (c : ℂ) * z) from
        funext hpsi_eq, deriv_const_mul_field, h0, mul_zero]
  rw [hderiv_rel] at hd_psi
  exact hsimp ((mul_eq_zero.mp hd_psi).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne'))

/-- Infinitely many positive real zeros of
$z \mapsto {}_0\phi_1(-; q^{\nu+1}; q, -q^{\nu+1} c z)$
for $0 < q < 1$, $\nu > -1$, and $c > 0$ (Ismail 1982, Theorem 4.2, part 2). -/
theorem phi01_qBessel2_infinite_zeros {ν q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : -1 < ν)
    (hc : 0 < c) (S : Finset ℂ) :
    ∃ x : ℝ, 0 < x ∧ (x : ℂ) ∉ S ∧
      phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
        (-((q : ℂ) ^ ((ν : ℂ) + 1)) * (c : ℂ) * (x : ℂ)) = 0 := by
  have hqr : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have ha_eq : ((ismailA ν q 0 : ℝ) : ℂ) = (q : ℂ) ^ ((ν : ℂ) + 1) := by
    rw [ismailA, Nat.cast_zero, add_zero, Complex.ofReal_cpow hq0.le]
    push_cast; rfl
  have hinf_ne : TauCeti.qPochhammerInf ((ismailA ν q 0 : ℝ) : ℂ) (q : ℂ) ≠ 0 := by
    rw [← ofReal_qPochhammerInf_bz hq0.le hq1, Complex.ofReal_ne_zero]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr
      (by rw [Real.norm_of_nonneg (ismailA_pos hq0 0).le]; exact ismailA_lt_one hq0 hq1 hν 0)
  rw [ha_eq] at hinf_ne
  obtain ⟨y, hy0, hyS, hy_zero⟩ :=
    ismailPsi_infinite_zeros hq0 hq1 hν (S.image (fun z ↦ (c : ℂ) * z))
  refine ⟨y / c, div_pos hy0 hc, fun hmem ↦ hyS ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨((y / c : ℝ) : ℂ), hmem, ?_⟩
    push_cast; field_simp [hc.ne']
  · rw [ismailPsi, ha_eq] at hy_zero
    have hmul : -((q : ℂ) ^ ((ν : ℂ) + 1)) * (y : ℂ) =
        -((q : ℂ) ^ ((ν : ℂ) + 1)) * (c : ℂ) * ((y / c : ℝ) : ℂ) := by
      push_cast; field_simp [hc.ne']
    rw [← hmul]
    exact (mul_eq_zero.mp hy_zero).resolve_left hinf_ne

end IsmailZeros

/-! ### Non-vacuity witness -/

section Witnesses

/-- Witness guaranteeing the existence of a strictly positive real zero of the $q$-Bessel entire
kernel ${}_0\phi_1(-; 1 / 2; 1 / 2, -(1 / 2) z)$. -/
theorem phi01_qBessel2_pos_zero_witness :
    ∃ x : ℝ, 0 < x ∧ phi01 (1 / 2 : ℂ) (1 / 2 : ℂ) (-(1 / 2 : ℂ) * (x : ℂ)) = 0 := by
  simpa using phi01_qBessel2_infinite_zeros (ν := 0) (q := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos ∅

end Witnesses

end QCalculus
