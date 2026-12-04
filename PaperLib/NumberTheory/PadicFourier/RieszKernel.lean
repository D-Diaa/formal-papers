module

public import PaperLib.NumberTheory.PadicFourier.Vladimirov

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $p$-adic Gamma Function, Power Distributions, Riesz Kernels, and Taibleson's Fourier Theorem

This module develops the meromorphic family of homogeneous power distributions $|x|_p^s$ and
Riesz kernel distributions $R_s$ on $\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$ over
`Vladimirov`, proving all results under standard Lean axioms:

1. **$p$-adic Gamma function (`padicGamma`)**: $\Gamma_p^{(n)}(s) = (1 - p^{s - n})/(1 - p^{-s})$,
   non-vanishing of $p^w - 1$ for $\mathrm{Re}(w) \ne 0$, and
   $\Gamma_p^{(n)}(s)\,\Gamma_p^{(n)}(n - s) = 1$.
2. **Power distribution (`padicPowerDistrib`, `padicPowerClearedDistrib`)**: meromorphic
   continuation of $|x|_p^s$ on $\mathcal{D}(\mathbb{Q}_p^n)$, integral representation for
   $\mathrm{Re}(s) > -n$, pole locus $\mathrm{Re}(s) = -n$, and global integral on $\Psi$.
3. **Riesz kernel (`rieszKernelDistrib`, `rieszKernelClearedDistrib`)**: meromorphic $R_s$,
   denominator-cleared variant, $R_0 = \delta_0$,
   $R_s = \Gamma_p^{(n)}(s)^{-1}|x|_p^{s - n}$, and half-plane integral formulas.
4. **Taibleson's Fourier transform theorem**: duality $\mathcal{F}_p(R_s) = |x|_p^{-s}$ for
   $p^{s - n} \ne 1$ and $\mathcal{F}_p(|x|_p^s) = R_{-s}$ for $p^{-s - n} \ne 1$, via the
   truncated Riesz kernel identity on $(-\infty, 0)$ and Laurent-polynomial continuation.
5. **Concrete $2$-adic non-vacuity witnesses**: explicit evaluations on $\mathbb{Q}_2^1$.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace PadicAnalysis

/-! ### The $p$-adic Gamma Function and Prime Power Non-Vanishing -/

section PadicGamma

/-- The $n$-dimensional $p$-adic Gamma function
$\Gamma_p^{(n)}(s) = \frac{1 - p^{s - n}}{1 - p^{-s}}$ for $s \in \mathbb{C}$. -/
noncomputable def padicGamma (p n : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (s - n)) / (1 - (p : ℂ) ^ (-s))

/-- Definitional formula for `PadicAnalysis.padicGamma`. -/
theorem padicGamma_def (p n : ℕ) (s : ℂ) :
    padicGamma p n s = (1 - (p : ℂ) ^ (s - n)) / (1 - (p : ℂ) ^ (-s)) := by rw [padicGamma]

/-- Evaluation of `PadicAnalysis.padicGamma` at $s = 0$. -/
@[simp, grind =]
theorem padicGamma_zero (p n : ℕ) : padicGamma p n 0 = 0 := by simp [padicGamma_def]

/-- For a prime $p$ and $w \in \mathbb{C}$ with $\mathrm{Re}(w) \ne 0$, $p^w \ne 1$. -/
theorem cpow_prime_ne_one_of_re_ne_zero (p : ℕ) [Fact p.Prime] {w : ℂ} (hw : w.re ≠ 0) :
    (p : ℂ) ^ w ≠ 1 := by
  intro h
  have hnorm : ‖(p : ℂ) ^ w‖ = 1 := by rw [h, norm_one]
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  rw [Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos] at hnorm
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · exact absurd hnorm (Real.rpow_lt_one_of_one_lt_of_neg hp_gt hlt).ne
  · exact absurd hnorm (Real.one_lt_rpow hp_gt hgt).ne'

/-- If $p^w = 1$ for a prime $p$ and $w \in \mathbb{C}$, then $\mathrm{Re}(w) = 0$. -/
theorem re_eq_zero_of_cpow_prime_eq_one (p : ℕ) [Fact p.Prime] {w : ℂ} (hw : (p : ℂ) ^ w = 1) :
    w.re = 0 := by by_contra hne; exact cpow_prime_ne_one_of_re_ne_zero p hne hw

/-- For a prime $p$ and $r \in \mathbb{R}$ with $r \ne 0$, $p^r \ne 1$ in $\mathbb{C}$. -/
theorem cpow_prime_ofReal_ne_one_of_ne_zero (p : ℕ) [Fact p.Prime] {r : ℝ} (hr : r ≠ 0) :
    (p : ℂ) ^ (r : ℂ) ≠ 1 := cpow_prime_ne_one_of_re_ne_zero p (by simpa using hr)

/-- Functional equation $\Gamma_p^{(n)}(s)\,\Gamma_p^{(n)}(n - s) = 1$ away from poles and
zeros. -/
theorem padicGamma_mul_padicGamma_sub (p n : ℕ) {s : ℂ}
    (hs1 : (p : ℂ) ^ (-s) ≠ 1) (hs2 : (p : ℂ) ^ (s - n) ≠ 1) :
    padicGamma p n s * padicGamma p n (n - s) = 1 := by
  rw [padicGamma_def, padicGamma_def,
    show (n : ℂ) - s - n = -s by ring, show -((n : ℂ) - s) = s - n by ring]
  have hd1 : 1 - (p : ℂ) ^ (-s) ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hd2 : 1 - (p : ℂ) ^ (s - n) ≠ 0 := sub_ne_zero.mpr hs2.symm
  field_simp

end PadicGamma

/-! ### Private Ultrametric and Complex-Power Infrastructure -/

section PrivateInfra

private lemma prime_real_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma prime_real_gt_one (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma prime_complex_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma padicAddHaar_singleton_zero (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (hn : 1 ≤ n) : padicAddHaar p n ({0} : Set (Fin n → ℚ_[p])) = 0 := by
  rw [padicAddHaar_def, Measure.pi_singleton]
  change ∏ _ : Fin n, TauCeti.localAddHaar ℚ_[p] {0} = 0
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField, zero_pow (by omega)]

private lemma mem_padicBall_of_mem_sphere (p n : ℕ) [Fact p.Prime] {γ N : ℤ}
    {x : Fin n → ℚ_[p]} (hx : x ∈ padicSphere p n γ) : x ∈ padicBall p n N ↔ γ ≤ N := by
  rw [mem_padicBall_iff, (mem_padicSphere_iff p n).mp hx]
  exact (zpow_right_strictMono₀ (prime_real_gt_one p)).le_iff_le

private lemma ofReal_rpow_natCast_cpow {r : ℝ} (hr : 0 ≤ r) (w : ℂ) (k : ℕ) :
    ((r ^ k : ℝ) : ℂ) ^ w = ((r : ℂ) ^ w) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (pow_nonneg hr k) hr,
      ih, pow_succ]

private lemma inv_natCast_cpow (p : ℕ) [Fact p.Prime] (w : ℂ) :
    (((p : ℝ)⁻¹ : ℝ) : ℂ) ^ w = (p : ℂ) ^ (-w) := by
  have hp : (0 : ℝ) < p := prime_real_pos p
  rw [Complex.cpow_neg]; refine eq_inv_of_mul_eq_one_right ?_
  rw [← Complex.ofReal_natCast p, ← Complex.mul_cpow_ofReal_nonneg hp.le (inv_nonneg.mpr hp.le),
    ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one, Complex.one_cpow]

private lemma norm_cpow_on_padicSphere (p n : ℕ) [Fact p.Prime] (w : ℂ) (γ : ℤ)
    {x : Fin n → ℚ_[p]} (hx : x ∈ padicSphere p n γ) : (‖x‖ : ℂ) ^ w = ((p : ℂ) ^ w) ^ γ := by
  rw [(mem_padicSphere_iff p n).mp hx]
  rcases Int.eq_nat_or_neg γ with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast]; exact ofReal_rpow_natCast_cpow (prime_real_pos p).le w k
  · simp only [zpow_neg, zpow_natCast, ← inv_pow]
    rw [ofReal_rpow_natCast_cpow (inv_nonneg.mpr (prime_real_pos p).le) w k, inv_natCast_cpow,
      Complex.cpow_neg]

private lemma setIntegral_padicSphere_norm_cpow (p n : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (hn : 1 ≤ n) (w : ℂ) (γ : ℤ) :
    ∫ x in padicSphere p n γ, (‖x‖ : ℂ) ^ w ∂(padicAddHaar p n) =
      (1 - (p : ℂ) ^ (-((n : ℂ)))) * ((p : ℂ) ^ (w + n)) ^ γ := by
  rw [setIntegral_congr_fun (measurableSet_padicSphere p n hn γ)
      (fun _ hx ↦ norm_cpow_on_padicSphere p n w γ hx), setIntegral_const,
    Complex.real_smul, padicAddHaar_real_padicSphere p n hn, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zpow, Complex.ofReal_natCast,
    Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_intCast (p : ℂ) (-(n : ℤ)),
    zpow_mul, zpow_natCast, ← Complex.cpow_natCast, mul_assoc, ← mul_zpow,
    ← Complex.cpow_add _ _ (prime_complex_ne_zero p), add_comm (n : ℂ) w]
  push_cast; rfl

private lemma setIntegral_padicSphere_norm_cpow_norm (p n : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (hn : 1 ≤ n) (w : ℂ) (γ : ℤ) :
    ∫ x in padicSphere p n γ, ‖(‖x‖ : ℂ) ^ w‖ ∂(padicAddHaar p n) =
      (1 - (p : ℝ) ^ (-(n : ℤ))) * ((p : ℝ) ^ (w.re + n)) ^ γ := by
  have hp : (0 : ℝ) < p := prime_real_pos p
  have hcongr : EqOn (fun x : Fin n → ℚ_[p] ↦ ‖(‖x‖ : ℂ) ^ w‖)
      (fun _ ↦ (p : ℝ) ^ (γ * w.re)) (padicSphere p n γ) := fun x hx ↦ by
    dsimp only
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (ne_zero_of_mem_padicSphere p n hx)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, (mem_padicSphere_iff p n).mp hx,
      ← Real.rpow_intCast (p : ℝ) γ, ← Real.rpow_mul hp.le]
  rw [setIntegral_congr_fun (measurableSet_padicSphere p n hn γ) hcongr, setIntegral_const,
    smul_eq_mul, padicAddHaar_real_padicSphere p n hn, mul_assoc]
  congr 1
  rw [← Real.rpow_intCast ((p : ℝ) ^ (w.re + n)) γ, ← Real.rpow_mul hp.le,
    ← Real.rpow_intCast (p : ℝ) ((n : ℤ) * γ), ← Real.rpow_add hp]
  congr 1; push_cast; ring

private lemma continuousOn_norm_cpow (p n : ℕ) [Fact p.Prime] (w : ℂ)
    (S : Set (Fin n → ℚ_[p])) (hS : ∀ x ∈ S, x ≠ 0) :
    ContinuousOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ w) S :=
  (Complex.continuous_ofReal.comp continuous_norm).continuousOn.cpow_const
    fun x hx ↦ Or.inl (by simpa using norm_pos_iff.mpr (hS x hx))

private lemma integral_iUnion_padicSphere_norm_cpow (p n : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (hn : 1 ≤ n) (w : ℂ) (a d : ℤ) (hd : d ≠ 0)
    (hr_lt : ((p : ℝ) ^ (w.re + n)) ^ d < 1) :
    IntegrableOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ w)
      (⋃ k : ℕ, padicSphere p n (a + d * k)) (padicAddHaar p n) ∧
    ∫ x in ⋃ k : ℕ, padicSphere p n (a + d * k), (‖x‖ : ℂ) ^ w ∂(padicAddHaar p n) =
      ((1 - (p : ℂ) ^ (-((n : ℂ)))) * ((p : ℂ) ^ (w + n)) ^ a) /
        (1 - ((p : ℂ) ^ (w + n)) ^ d) := by
  have hp : (0 : ℝ) < p := prime_real_pos p
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint (padicSphere p n (a + d * i)) (padicSphere p n (a + d * j)) :=
    fun _ _ hij ↦ pairwiseDisjoint_padicSphere p n fun h ↦
      hij (Int.ofNat.inj (mul_left_cancel₀ hd (add_left_cancel h)))
  have hsum_norm : Summable fun k : ℕ ↦
      ∫ x in padicSphere p n (a + d * k), ‖(‖x‖ : ℂ) ^ w‖ ∂(padicAddHaar p n) := by
    simp_rw [setIntegral_padicSphere_norm_cpow_norm p n hn w,
      zpow_add₀ (Real.rpow_pos_of_pos hp _).ne', zpow_mul, zpow_natCast, ← mul_assoc]
    exact (summable_geometric_of_lt_one (zpow_nonneg (Real.rpow_nonneg hp.le _) _)
      hr_lt).mul_left _
  have hint : IntegrableOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ w)
      (⋃ k : ℕ, padicSphere p n (a + d * k)) (padicAddHaar p n) :=
    integrableOn_iUnion_of_summable_integral_norm (fun k ↦ (continuousOn_norm_cpow p n w _
      fun _ hx ↦ ne_zero_of_mem_padicSphere p n hx).integrableOn_compact
      (isCompact_padicSphere p n hn (a + d * k))) hsum_norm
  refine ⟨hint, ?_⟩
  have hpwn_ne : (p : ℂ) ^ (w + n) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (prime_complex_ne_zero p))
  rw [integral_iUnion (fun k : ℕ ↦ measurableSet_padicSphere p n hn (a + d * k)) hdisj hint]
  simp_rw [setIntegral_padicSphere_norm_cpow p n hn w,
    zpow_add₀ hpwn_ne, zpow_mul, zpow_natCast, ← mul_assoc, tsum_mul_left]
  have hnorm_lt : ‖((p : ℂ) ^ (w + n)) ^ d‖ < 1 := by
    rw [norm_zpow, Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos]
    simpa [Complex.add_re, Complex.natCast_re] using hr_lt
  rw [tsum_geometric_of_norm_lt_one hnorm_lt, div_eq_mul_inv]

private lemma integrableOn_norm_cpow_mul_of_split (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (w : ℂ) {K U Z S : Set (Fin n → ℚ_[p])} (hK : IsCompact K)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hZ : MeasurableSet Z) {g : (Fin n → ℚ_[p]) → ℂ}
    (hg : Continuous g) (hgZ : ∀ x ∈ Z, g x = 0) (hS : S ⊆ (K \ U) ∪ Z) :
    IntegrableOn (fun x ↦ (‖x‖ : ℂ) ^ w * g x) S (padicAddHaar p n) :=
  have h1 : IntegrableOn (fun x ↦ (‖x‖ : ℂ) ^ w * g x) (K \ U) (padicAddHaar p n) :=
    ((continuousOn_norm_cpow p n w (K \ U) fun _ hx h0' ↦ hx.2 (h0' ▸ h0)).mul
      hg.continuousOn).integrableOn_compact (hK.diff hU)
  have h2 : IntegrableOn (fun x ↦ (‖x‖ : ℂ) ^ w * g x) Z (padicAddHaar p n) :=
    (integrableOn_zero (μ := padicAddHaar p n)).congr_fun
      (fun x hx ↦ by dsimp only; rw [hgZ x hx, mul_zero]) hZ
  (h1.union h2).mono_set hS

private lemma integrableOn_norm_cpow_mul_compl (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (w : ℂ) (φ : BruhatTestFunction p n) :
    IntegrableOn (fun x ↦ (‖x‖ : ℂ) ^ w * φ x) (padicBall p n 0)ᶜ (padicAddHaar p n) := by
  obtain ⟨k, hk⟩ := exists_nat_mem_bruhatLevelSubmodule p n φ
  exact integrableOn_norm_cpow_mul_of_split p n w (isCompact_padicBall p n k)
    (isOpen_padicBall p n 0) (zero_mem_padicBall p n 0) (measurableSet_padicBall p n k).compl
    φ.continuous hk.1
    fun x hx ↦ by by_cases h : x ∈ padicBall p n k <;> [exact Or.inl ⟨h, hx⟩; exact Or.inr h]

private lemma integrableOn_norm_cpow_mul_sub_ball (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (w : ℂ) (φ : BruhatTestFunction p n) :
    IntegrableOn (fun x ↦ (‖x‖ : ℂ) ^ w * (φ x - φ 0)) (padicBall p n 0) (padicAddHaar p n) := by
  obtain ⟨k, hk⟩ := exists_nat_mem_bruhatLevelSubmodule p n φ
  exact integrableOn_norm_cpow_mul_of_split p n w (isCompact_padicBall p n 0)
    (isOpen_padicBall p n (-k)) (zero_mem_padicBall p n (-k)) (measurableSet_padicBall p n (-k))
    (φ.continuous.sub continuous_const)
    (fun x hx ↦ by rw [show φ x = φ 0 by simpa using hk.2 0 x hx, sub_self])
    fun x hx ↦ by by_cases h : x ∈ padicBall p n (-k) <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]

private noncomputable def padicPowerRegPart (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (w : ℂ) : BruhatDistribution p n :=
  BruhatTestFunction.clm p n
    { toFun := fun φ ↦
        (∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ w * φ x ∂(padicAddHaar p n)) +
        (∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ w * (φ x - φ 0) ∂(padicAddHaar p n))
      map_add' := fun φ ψ ↦ by
        simp only [BruhatTestFunction.add_apply, mul_add]
        rw [integral_add (integrableOn_norm_cpow_mul_compl p n w φ)
            (integrableOn_norm_cpow_mul_compl p n w ψ),
          show (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ w * (φ x + ψ x - (φ 0 + ψ 0))) =
              fun x ↦ (‖x‖ : ℂ) ^ w * (φ x - φ 0) + (‖x‖ : ℂ) ^ w * (ψ x - ψ 0) by
            ext x; ring,
          integral_add (integrableOn_norm_cpow_mul_sub_ball p n w φ)
            (integrableOn_norm_cpow_mul_sub_ball p n w ψ)]; ring
      map_smul' := fun c φ ↦ by
        simp only [BruhatTestFunction.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_sub, mul_left_comm _ c]
        rw [integral_const_mul, integral_const_mul]; ring }

private lemma padicPowerRegPart_apply (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (w : ℂ) (φ : BruhatTestFunction p n) :
    padicPowerRegPart p n w φ =
      (∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ w * φ x ∂(padicAddHaar p n)) +
      (∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ w * (φ x - φ 0) ∂(padicAddHaar p n)) := by
  rw [padicPowerRegPart, BruhatTestFunction.clm_apply]; rfl

private lemma mem_padicBall_sdiff_iff (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    {a b : ℤ} {x : Fin n → ℚ_[p]} :
    x ∈ padicBall p n b \ padicBall p n a ↔
      ∃ γ : ℤ, a < γ ∧ γ ≤ b ∧ x ∈ padicSphere p n γ := by
  simp only [Set.mem_sdiff]
  refine ⟨fun ⟨hxb, hxa⟩ ↦ ?_, fun ⟨γ, hlt, hle, hx⟩ ↦
    ⟨(mem_padicBall_of_mem_sphere p n hx).mpr hle,
     by rw [mem_padicBall_of_mem_sphere p n hx]; omega⟩⟩
  obtain ⟨γ, hγ⟩ := norm_eq_zpow_of_ne_zero p n hn (x := x) fun h ↦
    hxa (h ▸ zero_mem_padicBall p n a)
  have hxs : x ∈ padicSphere p n γ := (mem_padicSphere_iff p n).mpr hγ
  exact ⟨γ, not_le.mp ((mem_padicBall_of_mem_sphere p n hxs).not.mp hxa),
    (mem_padicBall_of_mem_sphere p n hxs).mp hxb, hxs⟩

private lemma padicBall_zero_sdiff_singleton (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    padicBall p n 0 \ {0} = ⋃ k : ℕ, padicSphere p n (0 + (-1 : ℤ) * k) := by
  ext x; simp only [Set.mem_sdiff, mem_singleton_iff, mem_iUnion]
  refine ⟨fun ⟨hxle, hx0⟩ ↦ ?_, fun ⟨k, hk⟩ ↦
    ⟨(mem_padicBall_of_mem_sphere p n hk).mpr (by omega), ne_zero_of_mem_padicSphere p n hk⟩⟩
  obtain ⟨γ, hγ⟩ := norm_eq_zpow_of_ne_zero p n hn hx0
  have hle : γ ≤ 0 := (mem_padicBall_of_mem_sphere p n ((mem_padicSphere_iff p n).mpr hγ)).mp hxle
  refine ⟨(-γ).toNat, (mem_padicSphere_iff p n).mpr ?_⟩
  rwa [show (0 : ℤ) + (-1 : ℤ) * (-γ).toNat = γ from by omega]

private lemma compl_padicBall_zero_eq_iUnion (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    (padicBall p n 0)ᶜ = ⋃ k : ℕ, padicSphere p n (1 + (1 : ℤ) * k) := by
  ext y; simp only [mem_compl_iff, mem_iUnion]
  refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [mem_padicBall_of_mem_sphere p n hk]; omega⟩
  obtain ⟨γ, hγ⟩ := norm_eq_zpow_of_ne_zero p n hn (x := y) fun h ↦
    hy (h ▸ zero_mem_padicBall p n 0)
  have hgt : 0 < γ := by
    simpa [mem_padicBall_of_mem_sphere p n ((mem_padicSphere_iff p n).mpr hγ)] using hy
  refine ⟨(γ - 1).toNat, (mem_padicSphere_iff p n).mpr ?_⟩
  rwa [show (1 : ℤ) + (1 : ℤ) * (γ - 1).toNat = γ from by omega]

private lemma padicBall_sdiff_padicBall_zero_eq_biUnion (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (r : ℕ) :
    padicBall p n r \ padicBall p n 0 = ⋃ j ∈ Finset.Icc 1 r, padicSphere p n (j : ℤ) := by
  ext x; simp only [mem_padicBall_sdiff_iff p n hn, mem_iUnion, Finset.mem_Icc, exists_prop]
  exact ⟨fun ⟨γ, h0, hr, hxs⟩ ↦ ⟨γ.toNat, ⟨by omega, by omega⟩, by
      rwa [show (γ.toNat : ℤ) = γ from by omega]⟩,
    fun ⟨j, ⟨_, _⟩, hjx⟩ ↦ ⟨j, by omega, by omega, hjx⟩⟩

private lemma padicBall_zero_sdiff_padicBall_neg_eq_biUnion (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (r : ℕ) :
    padicBall p n 0 \ padicBall p n (-r) =
      ⋃ j ∈ Finset.range r, padicSphere p n (-(j : ℤ)) := by
  ext x; simp only [mem_padicBall_sdiff_iff p n hn, mem_iUnion, Finset.mem_range, exists_prop]
  exact ⟨fun ⟨γ, hr, h0, hxs⟩ ↦ ⟨(-γ).toNat, by omega, by
      rwa [show -((-γ).toNat : ℤ) = γ from by omega]⟩,
    fun ⟨j, _, hjx⟩ ↦ ⟨-j, by omega, by omega, hjx⟩⟩

private lemma integral_padicBall_zero_norm_cpow (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (hn : 1 ≤ n) {s : ℂ} (hs : -(n : ℝ) < s.re) :
    IntegrableOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ s) (padicBall p n 0) (padicAddHaar p n) ∧
    ∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ s ∂(padicAddHaar p n) =
      (1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (-s - n)) := by
  have hr_lt : ((p : ℝ) ^ (s.re + n)) ^ (-1 : ℤ) < 1 := by
    rw [zpow_neg_one, ← Real.rpow_neg (prime_real_pos p).le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (prime_real_gt_one p) (by linarith)
  obtain ⟨hint_union, hval⟩ :=
    integral_iUnion_padicSphere_norm_cpow p n hn s 0 (-1) (by omega) hr_lt
  have hdiff := padicBall_zero_sdiff_singleton p n hn
  have hball_eq : padicBall p n 0 = ({0} : Set (Fin n → ℚ_[p])) ∪
      ⋃ k : ℕ, padicSphere p n (0 + (-1 : ℤ) * k) := by
    rw [← hdiff, Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr (zero_mem_padicBall p n 0))]
  have hint_zero : IntegrableOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ s)
      ({0} : Set (Fin n → ℚ_[p])) (padicAddHaar p n) := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (padicAddHaar_singleton_zero p n hn)]
    exact integrable_zero_measure
  refine ⟨hball_eq ▸ hint_zero.union hint_union, ?_⟩
  rw [hball_eq, setIntegral_union (hdiff ▸ Set.disjoint_sdiff_right)
      (MeasurableSet.iUnion fun k ↦ measurableSet_padicSphere p n hn _) hint_zero hint_union,
    setIntegral_measure_zero _ (padicAddHaar_singleton_zero p n hn), zero_add, hval, zpow_zero,
    mul_one, zpow_neg_one, ← Complex.cpow_neg, show -(s + n) = -s - n by ring]

private lemma integral_biUnion_padicSphere_mul (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (hn : 1 ≤ n) {ι : Type*} (s : Finset ι) (γ : ι → ℤ)
    (hγ : Function.Injective γ) (w : ℂ) {f : (Fin n → ℚ_[p]) → ℂ} (hf : Continuous f) :
    ∫ x in ⋃ i ∈ s, padicSphere p n (γ i), (‖x‖ : ℂ) ^ w * f x ∂(padicAddHaar p n) =
      ∑ i ∈ s, (∫ x in padicSphere p n (γ i), f x ∂(padicAddHaar p n)) * ((p : ℂ) ^ w) ^ γ i := by
  rw [integral_biUnion_finset s (f := fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ w * f x)
    (fun i _ ↦ measurableSet_padicSphere p n hn (γ i))
    (fun _ _ _ _ hij ↦ pairwiseDisjoint_padicSphere p n (hγ.ne hij))
    (fun i _ ↦ ((continuousOn_norm_cpow p n w _ fun _ hx ↦
      ne_zero_of_mem_padicSphere p n hx).mul hf.continuousOn).integrableOn_compact
      (isCompact_padicSphere p n hn (γ i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : EqOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ w * f x)
      (fun x ↦ ((p : ℂ) ^ w) ^ γ i * f x) (padicSphere p n (γ i)) := fun x hx ↦ by
    dsimp only; rw [norm_cpow_on_padicSphere p n w (γ i) hx]
  rw [setIntegral_congr_fun (measurableSet_padicSphere p n hn (γ i)) hcongr,
    integral_const_mul, mul_comm]

end PrivateInfra

/-! ### Meromorphic Power Distribution $|x|_p^s$ -/

section PowerDistrib

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The meromorphic homogeneous power distribution $|x|_p^s \in \mathcal{D}'(\mathbb{Q}_p^n)$. -/
noncomputable def padicPowerDistrib (s : ℂ) : BruhatDistribution p n :=
  (((1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (-s - n))) • bruhatEvalZeroCLM p n) +
    padicPowerRegPart p n s

/-- Definitional formula for `PadicAnalysis.padicPowerDistrib`. -/
theorem padicPowerDistrib_def (s : ℂ) :
    (padicPowerDistrib p n s : BruhatTestFunction p n → ℂ) = fun φ ↦
      ((1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (-s - n))) * φ 0 +
        (∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ s * φ x ∂(padicAddHaar p n)) +
        (∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ s * (φ x - φ 0) ∂(padicAddHaar p n)) := by
  ext φ; simp [padicPowerDistrib, padicPowerRegPart_apply, add_assoc]

/-- Evaluation of `PadicAnalysis.padicPowerDistrib` on a test function. -/
@[simp, grind =]
theorem padicPowerDistrib_apply (s : ℂ) (φ : BruhatTestFunction p n) :
    padicPowerDistrib p n s φ =
      ((1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (-s - n))) * φ 0 +
        (∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ s * φ x ∂(padicAddHaar p n)) +
        (∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ s * (φ x - φ 0) ∂(padicAddHaar p n)) :=
  congrFun (padicPowerDistrib_def p n s) φ

/-- Denominator-cleared power distribution $(1 - p^{-s - n})\,|x|_p^s \in
\mathcal{D}'(\mathbb{Q}_p^n)$. -/
noncomputable def padicPowerClearedDistrib (s : ℂ) : BruhatDistribution p n :=
  ((1 - (p : ℂ) ^ (-((n : ℂ)))) • bruhatEvalZeroCLM p n) +
    (1 - (p : ℂ) ^ (-s - n)) • padicPowerRegPart p n s

/-- Definitional formula for `PadicAnalysis.padicPowerClearedDistrib`. -/
theorem padicPowerClearedDistrib_def (s : ℂ) :
    (padicPowerClearedDistrib p n s : BruhatTestFunction p n → ℂ) = fun φ ↦
      (1 - (p : ℂ) ^ (-((n : ℂ)))) * φ 0 + (1 - (p : ℂ) ^ (-s - n)) *
        ((∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ s * φ x ∂(padicAddHaar p n)) +
         (∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ s * (φ x - φ 0) ∂(padicAddHaar p n))) := by
  ext φ; simp [padicPowerClearedDistrib, padicPowerRegPart_apply]

/-- Evaluation of `PadicAnalysis.padicPowerClearedDistrib` on a test function. -/
@[simp, grind =]
theorem padicPowerClearedDistrib_apply (s : ℂ) (φ : BruhatTestFunction p n) :
    padicPowerClearedDistrib p n s φ =
      (1 - (p : ℂ) ^ (-((n : ℂ)))) * φ 0 + (1 - (p : ℂ) ^ (-s - n)) *
        ((∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ s * φ x ∂(padicAddHaar p n)) +
         (∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ s * (φ x - φ 0) ∂(padicAddHaar p n))) :=
  congrFun (padicPowerClearedDistrib_def p n s) φ

/-- Relationship between `padicPowerDistrib` and `padicPowerClearedDistrib` away from the poles
$p^{-s - n} = 1$. -/
theorem one_sub_cpow_smul_padicPowerDistrib {s : ℂ} (hs : (p : ℂ) ^ (-s - n) ≠ 1) :
    (1 - (p : ℂ) ^ (-s - n)) • padicPowerDistrib p n s = padicPowerClearedDistrib p n s := by
  ext φ; have hd : 1 - (p : ℂ) ^ (-s - n) ≠ 0 := sub_ne_zero.mpr hs.symm
  simp only [smul_apply, smul_eq_mul, padicPowerDistrib_apply, padicPowerClearedDistrib_apply]
  rw [mul_add, mul_add]; field_simp; ring

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
/-- Pole locus of `padicPowerDistrib`: if $p^{-s - n} = 1$, then $\mathrm{Re}(s) = -n$. -/
theorem padicPowerDistrib_pole_re {s : ℂ} (hs : (p : ℂ) ^ (-s - n) = 1) : s.re = -(n : ℝ) := by
  have hre := re_eq_zero_of_cpow_prime_eq_one p hs
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re] at hre; linarith

/-- For $n \ge 1$ and $\mathrm{Re}(s) > -n$, the power distribution agrees with the classical
convergent integral $\int_{\mathbb{Q}_p^n} \|x\|^s\,\varphi(x)\,d\mu_p^n(x)$. -/
theorem padicPowerDistrib_eq_integral (hn : 1 ≤ n) {s : ℂ} (hs : -(n : ℝ) < s.re)
    (φ : BruhatTestFunction p n) :
    padicPowerDistrib p n s φ = ∫ x, (‖x‖ : ℂ) ^ s * φ x ∂(padicAddHaar p n) := by
  obtain ⟨hint_ball, hint_val⟩ := integral_padicBall_zero_norm_cpow p n hn hs
  have hint_sub := integrableOn_norm_cpow_mul_sub_ball p n s φ
  have hint_const := hint_ball.mul_const (φ 0)
  have heq : (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ s * φ x) =
      fun x ↦ (‖x‖ : ℂ) ^ s * (φ x - φ 0) + (‖x‖ : ℂ) ^ s * φ 0 := by ext x; ring
  rw [padicPowerDistrib_apply, ← hint_val, ← integral_mul_const, add_right_comm,
    add_comm (∫ x in padicBall p n 0, (‖x‖ : ℂ) ^ s * φ 0 ∂(padicAddHaar p n)),
    ← integral_add hint_sub hint_const, ← heq,
    ← setIntegral_union disjoint_compl_right (measurableSet_padicBall p n 0).compl
      (heq ▸ hint_sub.add hint_const) (integrableOn_norm_cpow_mul_compl p n s φ),
    union_compl_self, setIntegral_univ]

/-- Global integral representation on the punctured space $\Psi(\mathbb{Q}_p^n)$. -/
theorem padicPowerDistrib_eq_integral_of_punctured (ψ : PuncturedTestFunction p n) (s : ℂ) :
    padicPowerDistrib p n s ψ.1 = ∫ x, (‖x‖ : ℂ) ^ s * ψ.1 x ∂(padicAddHaar p n) := by
  have h0 : ψ.1 0 = 0 := (mem_puncturedSubmodule_iff p n).mp ψ.2
  have hint_ball : IntegrableOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ s * ψ.1 x)
      (padicBall p n 0) (padicAddHaar p n) := by
    simpa [h0] using integrableOn_norm_cpow_mul_sub_ball p n s ψ.1
  rw [padicPowerDistrib_apply, h0, mul_zero, zero_add]
  simp_rw [sub_zero]
  rw [add_comm, ← setIntegral_union disjoint_compl_right (measurableSet_padicBall p n 0).compl
    hint_ball (integrableOn_norm_cpow_mul_compl p n s ψ.1), union_compl_self, setIntegral_univ]

end PowerDistrib

/-! ### Riesz Kernel Distributions $R_s$ and Cleared Variant -/

section RieszKernelDistrib

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The meromorphic $p$-adic Riesz kernel distribution $R_s \in \mathcal{D}'(\mathbb{Q}_p^n)$. -/
noncomputable def rieszKernelDistrib (s : ℂ) : BruhatDistribution p n :=
  (((1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (s - n))) • bruhatEvalZeroCLM p n) +
    ((1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (s - n))) • padicPowerRegPart p n (s - n)

/-- Definitional formula for `PadicAnalysis.rieszKernelDistrib`. -/
theorem rieszKernelDistrib_def (s : ℂ) :
    (rieszKernelDistrib p n s : BruhatTestFunction p n → ℂ) = fun φ ↦
      ((1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (s - n))) * φ 0 +
        ((1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (s - n))) *
          ((∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ (s - n) * φ x ∂(padicAddHaar p n)) +
           (∫ x in padicBall p n 0,
             (‖x‖ : ℂ) ^ (s - n) * (φ x - φ 0) ∂(padicAddHaar p n))) := by
  ext φ; simp [rieszKernelDistrib, padicPowerRegPart_apply]

/-- Evaluation of `PadicAnalysis.rieszKernelDistrib` on a test function. -/
@[simp, grind =]
theorem rieszKernelDistrib_apply (s : ℂ) (φ : BruhatTestFunction p n) :
    rieszKernelDistrib p n s φ =
      ((1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (s - n))) * φ 0 +
        ((1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (s - n))) *
          ((∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ (s - n) * φ x ∂(padicAddHaar p n)) +
           (∫ x in padicBall p n 0,
             (‖x‖ : ℂ) ^ (s - n) * (φ x - φ 0) ∂(padicAddHaar p n))) :=
  congrFun (rieszKernelDistrib_def p n s) φ

/-- Denominator-cleared Riesz kernel distribution $(1 - p^{s - n})\,R_s \in
\mathcal{D}'(\mathbb{Q}_p^n)$. -/
noncomputable def rieszKernelClearedDistrib (s : ℂ) : BruhatDistribution p n :=
  ((1 - (p : ℂ) ^ (-((n : ℂ)))) • bruhatEvalZeroCLM p n) +
    (1 - (p : ℂ) ^ (-s)) • padicPowerRegPart p n (s - n)

/-- Definitional formula for `PadicAnalysis.rieszKernelClearedDistrib`. -/
theorem rieszKernelClearedDistrib_def (s : ℂ) :
    (rieszKernelClearedDistrib p n s : BruhatTestFunction p n → ℂ) = fun φ ↦
      (1 - (p : ℂ) ^ (-((n : ℂ)))) * φ 0 + (1 - (p : ℂ) ^ (-s)) *
        ((∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ (s - n) * φ x ∂(padicAddHaar p n)) +
         (∫ x in padicBall p n 0,
           (‖x‖ : ℂ) ^ (s - n) * (φ x - φ 0) ∂(padicAddHaar p n))) := by
  ext φ; simp [rieszKernelClearedDistrib, padicPowerRegPart_apply]

/-- Evaluation of `PadicAnalysis.rieszKernelClearedDistrib` on a test function. -/
@[simp, grind =]
theorem rieszKernelClearedDistrib_apply (s : ℂ) (φ : BruhatTestFunction p n) :
    rieszKernelClearedDistrib p n s φ =
      (1 - (p : ℂ) ^ (-((n : ℂ)))) * φ 0 + (1 - (p : ℂ) ^ (-s)) *
        ((∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ (s - n) * φ x ∂(padicAddHaar p n)) +
         (∫ x in padicBall p n 0,
           (‖x‖ : ℂ) ^ (s - n) * (φ x - φ 0) ∂(padicAddHaar p n))) :=
  congrFun (rieszKernelClearedDistrib_def p n s) φ

/-- Relationship between `rieszKernelDistrib` and `rieszKernelClearedDistrib` away from
$p^{s - n} = 1$. -/
theorem one_sub_cpow_smul_rieszKernelDistrib {s : ℂ} (hs : (p : ℂ) ^ (s - n) ≠ 1) :
    (1 - (p : ℂ) ^ (s - n)) • rieszKernelDistrib p n s = rieszKernelClearedDistrib p n s := by
  ext φ; have hd : 1 - (p : ℂ) ^ (s - n) ≠ 0 := sub_ne_zero.mpr hs.symm
  simp only [smul_apply, smul_eq_mul, rieszKernelDistrib_apply, rieszKernelClearedDistrib_apply]
  rw [mul_add]; field_simp

/-- Evaluation of `rieszKernelClearedDistrib` at $s = 0$: $(1 - p^{-n})\,\delta_0$. -/
theorem rieszKernelClearedDistrib_zero :
    rieszKernelClearedDistrib p n 0 = (1 - (p : ℂ) ^ (-((n : ℂ)))) • bruhatEvalZeroCLM p n := by
  ext φ; simp [rieszKernelClearedDistrib_apply]

/-- Evaluation of `rieszKernelClearedDistrib` at $s = n$: $(1 - p^{-n})\,\mu_p^n$. -/
theorem rieszKernelClearedDistrib_dim :
    rieszKernelClearedDistrib p n n = (1 - (p : ℂ) ^ (-((n : ℂ)))) • bruhatIntegralCLM p n := by
  ext φ; simp only [rieszKernelClearedDistrib_apply, sub_self, Complex.cpow_zero, one_mul,
    smul_apply, smul_eq_mul, bruhatIntegralCLM_apply]
  have hint_c : IntegrableOn (fun _ : Fin n → ℚ_[p] ↦ φ 0) (padicBall p n 0)
      (padicAddHaar p n) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_padicBall p n 0)
  rw [integral_sub φ.integrable.integrableOn hint_c, setIntegral_const, Complex.real_smul,
    padicAddHaar_real_padicBall, mul_zero, zpow_zero, Complex.ofReal_one, one_mul,
    add_sub_assoc', add_comm (∫ x in (padicBall p n 0)ᶜ, φ x ∂(padicAddHaar p n)),
    ← setIntegral_union disjoint_compl_right (measurableSet_padicBall p n 0).compl
      φ.integrable.integrableOn φ.integrable.integrableOn, union_compl_self, setIntegral_univ]
  ring

/-- Dirac delta specialization: for $n \ge 1$, $R_0 = \delta_0$ in
$\mathcal{D}'(\mathbb{Q}_p^n)$. -/
theorem rieszKernelDistrib_zero (hn : 1 ≤ n) :
    rieszKernelDistrib p n 0 = bruhatEvalZeroCLM p n := by
  have hd : 1 - (p : ℂ) ^ (-((n : ℂ))) ≠ 0 :=
    sub_ne_zero.mpr (cpow_prime_ne_one_of_re_ne_zero p (by simp; omega)).symm
  ext φ; simp [rieszKernelDistrib_apply, div_self hd]

/-- Relation $R_s = \Gamma_p^{(n)}(s)^{-1}\,|x|_p^{s - n}$ away from poles and zeros of
$\Gamma_p^{(n)}(s)$. -/
theorem rieszKernelDistrib_eq_padicPowerDistrib {s : ℂ} (hs1 : (p : ℂ) ^ (s - n) ≠ 1)
    (hs2 : (p : ℂ) ^ (-s) ≠ 1) :
    rieszKernelDistrib p n s = (padicGamma p n s)⁻¹ • padicPowerDistrib p n (s - n) := by
  have hd1 : 1 - (p : ℂ) ^ (s - n) ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hd2 : 1 - (p : ℂ) ^ (-s) ≠ 0 := sub_ne_zero.mpr hs2.symm
  ext φ; simp only [rieszKernelDistrib_apply, smul_apply, smul_eq_mul, padicPowerDistrib_apply,
    padicGamma_def]
  rw [show -(s - (n : ℂ)) - n = -s by ring, inv_div, mul_add, mul_add]; field_simp; ring

/-- Integral representation of $R_s$ in the half-plane $\mathrm{Re}(s) > 0$ (away from
$p^{s - n} = 1$). -/
theorem rieszKernelDistrib_eq_integral_of_pos_re (hn : 1 ≤ n) {s : ℂ} (hs_re : 0 < s.re)
    (hs : (p : ℂ) ^ (s - n) ≠ 1) (φ : BruhatTestFunction p n) :
    rieszKernelDistrib p n s φ =
      (padicGamma p n s)⁻¹ * ∫ x, (‖x‖ : ℂ) ^ (s - n) * φ x ∂(padicAddHaar p n) := by
  have hs2 : (p : ℂ) ^ (-s) ≠ 1 := cpow_prime_ne_one_of_re_ne_zero p (by simp; linarith)
  rw [rieszKernelDistrib_eq_padicPowerDistrib p n hs hs2, smul_apply, smul_eq_mul,
    padicPowerDistrib_eq_integral p n hn (by simp [Complex.sub_re]; linarith)]

private lemma integral_compl_padicBall_zero_norm_cpow_sub (hn : 1 ≤ n) {s : ℂ}
    (hs_re : s.re < 0) :
    IntegrableOn (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ (s - n))
      (padicBall p n 0)ᶜ (padicAddHaar p n) ∧
    ∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ (s - n) ∂(padicAddHaar p n) =
      ((1 - (p : ℂ) ^ (-((n : ℂ)))) * (p : ℂ) ^ s) / (1 - (p : ℂ) ^ s) := by
  have hr_lt : ((p : ℝ) ^ ((s - n).re + n)) ^ (1 : ℤ) < 1 := by
    rw [zpow_one, show (s - (n : ℂ)).re + n = s.re by simp [Complex.sub_re, Complex.natCast_re]]
    exact Real.rpow_lt_one_of_one_lt_of_neg (prime_real_gt_one p) hs_re
  simpa [compl_padicBall_zero_eq_iUnion p n hn, sub_add_cancel, zpow_one] using
    integral_iUnion_padicSphere_norm_cpow p n hn (s - n) 1 1 (by omega) hr_lt

/-- Integral representation of $R_s$ in the half-plane $\mathrm{Re}(s) < 0$. -/
theorem rieszKernelDistrib_eq_integral_of_neg_re (hn : 1 ≤ n) {s : ℂ} (hs_re : s.re < 0)
    (φ : BruhatTestFunction p n) :
    rieszKernelDistrib p n s φ =
      ((1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (s - n))) *
        ∫ x, (‖x‖ : ℂ) ^ (s - n) * (φ x - φ 0) ∂(padicAddHaar p n) := by
  obtain ⟨hint_compl_k, hint_val⟩ := integral_compl_padicBall_zero_norm_cpow_sub p n hn hs_re
  have hint_compl_phi := integrableOn_norm_cpow_mul_compl p n (s - n) φ
  have hint_compl_const := hint_compl_k.mul_const (φ 0)
  have heq : (fun x : Fin n → ℚ_[p] ↦ (‖x‖ : ℂ) ^ (s - n) * (φ x - φ 0)) =
      fun x ↦ (‖x‖ : ℂ) ^ (s - n) * φ x - (‖x‖ : ℂ) ^ (s - n) * φ 0 := by ext x; ring
  have hd_s : 1 - (p : ℂ) ^ s ≠ 0 :=
    sub_ne_zero.mpr (cpow_prime_ne_one_of_re_ne_zero p hs_re.ne).symm
  have hd_sn : 1 - (p : ℂ) ^ (s - n) ≠ 0 :=
    sub_ne_zero.mpr (cpow_prime_ne_one_of_re_ne_zero p (by simp; linarith)).symm
  have hps : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (prime_complex_ne_zero p))
  have hconst_term :
      ((1 - (p : ℂ) ^ (-((n : ℂ)))) / (1 - (p : ℂ) ^ (s - n))) * φ 0 =
        ((1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (s - n))) *
          -(∫ x in (padicBall p n 0)ᶜ, (‖x‖ : ℂ) ^ (s - n) * φ 0 ∂(padicAddHaar p n)) := by
    rw [integral_mul_const, hint_val, Complex.cpow_neg (p : ℂ) s]; field_simp; ring
  rw [rieszKernelDistrib_apply, hconst_term, ← mul_add]; congr 1
  rw [← add_assoc, neg_add_eq_sub, ← integral_sub hint_compl_phi hint_compl_const, ← heq,
    add_comm, ← setIntegral_union disjoint_compl_right (measurableSet_padicBall p n 0).compl
      (integrableOn_norm_cpow_mul_sub_ball p n (s - n) φ)
      (heq ▸ hint_compl_phi.sub hint_compl_const), union_compl_self, setIntegral_univ]

end RieszKernelDistrib

/-! ### Taibleson's Fourier Transform Theorem -/

section TaiblesonFourier

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma bruhatDistribFourier_rieszKernelDistrib_neg_real (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) (φ : BruhatTestFunction p n) :
    bruhatDistribFourier p n (rieszKernelDistrib p n (-(α : ℂ))) φ =
      padicPowerDistrib p n (α : ℂ) φ := by
  have hneg_re : (-(α : ℂ)).re < 0 := by simpa using neg_lt_zero.mpr hα
  rw [bruhatDistribFourier_apply, rieszKernelDistrib_eq_integral_of_neg_re p n hn hneg_re]
  obtain ⟨ℓ, N, -, hφ⟩ := exists_mem_bruhatLevelSubmodule p n φ
  have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
  have hψ_cont : Continuous (padicCanonicalAddChar p) := (isSmoothUnitaryAddChar_iff.mp hψ).1
  have hF_const : ∀ y ∈ padicBall p n (-N),
      padicFourier p n φ y = padicFourier p n φ 0 := fun y hy ↦ by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ padicBall p n N
    · have hle : ‖padicDot x y‖ ≤ 1 := (norm_padicDot_le x y).trans <| by
        calc ‖x‖ * ‖y‖ ≤ (p : ℝ) ^ N * (p : ℝ) ^ (-N) := mul_le_mul
              ((mem_padicBall_iff p n).mp hx) ((mem_padicBall_iff p n).mp hy)
              (norm_nonneg y) (zpow_nonneg (prime_real_pos p).le N)
          _ = 1 := by rw [← zpow_add₀ (prime_real_pos p).ne', add_neg_cancel, zpow_zero]
      rw [padicDot_zero_right, AddChar.map_zero_eq_one,
        padicCanonicalAddChar_apply_of_norm_le_one p hle]
    · rw [hφ.1 x hx, zero_mul, zero_mul]
  have hrew (y : Fin n → ℚ_[p]) :
      ((‖y‖ : ℂ) ^ (-(α : ℂ) - n)) * (bruhatFourierCLE p n φ y - bruhatFourierCLE p n φ 0) =
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicFourier p n φ y - padicFourier p n φ 0) := by
    rw [show -(α : ℂ) - (n : ℂ) = ((-α - n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (norm_nonneg y), bruhatFourierCLE_apply, bruhatFourierCLE_apply]
  simp_rw [hrew]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (padicBall p n (-N))ᶜ)
    fun y hy ↦ by rw [hF_const y (by simpa using hy), sub_self, mul_zero]]
  let F : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ := fun y x ↦
    ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (φ x * (padicCanonicalAddChar p (padicDot x y) - 1))
  have hcont_dot : Continuous (fun q : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ padicDot q.2 q.1) := by
    simp_rw [padicDot_def]; fun_prop
  have hF_int : Integrable (Function.uncurry F)
      (((padicAddHaar p n).restrict (padicBall p n (-N))ᶜ).prod (padicAddHaar p n)) := by
    refine Integrable.mono' (((integrableOn_norm_rpow_compl_padicBall p n hn hα (-N)).const_mul
        2).mul_prod φ.integrable.norm)
      ((Complex.measurable_ofReal.comp ((measurable_norm.comp measurable_fst).pow_const
        (-α - n))).aestronglyMeasurable.mul ((φ.continuous.comp continuous_snd).mul
        ((hψ_cont.comp hcont_dot).sub continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg q.1) _)]
    have hdiff : ‖padicCanonicalAddChar p (padicDot q.2 q.1) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [(isSmoothUnitaryAddChar_iff.mp hψ).2.1, norm_one]; norm_num)
    calc ‖q.1‖ ^ (-α - n) * (‖φ q.2‖ * ‖padicCanonicalAddChar p (padicDot q.2 q.1) - 1‖)
        ≤ ‖q.1‖ ^ (-α - n) * (‖φ q.2‖ * 2) := by gcongr
      _ = 2 * ‖q.1‖ ^ (-α - n) * ‖φ q.2‖ := by ring
  have hinner (y : Fin n → ℚ_[p]) :
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicFourier p n φ y - padicFourier p n φ 0) =
        ∫ x, F y x ∂(padicAddHaar p n) := by
    rw [padicFourier_def, padicFourier_zero]
    have hdot_c : Continuous (fun x : Fin n → ℚ_[p] ↦ padicDot x y) := by
      simp_rw [padicDot_def]; fun_prop
    have hint1 : Integrable (fun x : Fin n → ℚ_[p] ↦
        φ x * padicCanonicalAddChar p (padicDot x y)) (padicAddHaar p n) :=
      (φ.integrable.bdd_mul (hψ_cont.comp hdot_c).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          change ‖padicCanonicalAddChar p (padicDot x y)‖ ≤ 1
          rw [(isSmoothUnitaryAddChar_iff.mp hψ).2.1])).congr
        (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [← integral_sub hint1 φ.integrable, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [F]; ring)
  simp_rw [hinner]; rw [integral_integral_swap hF_int, neg_neg, ← integral_const_mul]
  have houter : (fun x : Fin n → ℚ_[p] ↦
        ((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
          ∫ y in (padicBall p n (-N))ᶜ, F y x ∂(padicAddHaar p n)) =
      fun x ↦ (‖x‖ : ℂ) ^ (α : ℂ) * φ x := by
    ext x; dsimp only [F]
    rw [show (fun y : Fin n → ℚ_[p] ↦ ((‖y‖ ^ (-α - n) : ℝ) : ℂ) *
          (φ x * (padicCanonicalAddChar p (padicDot x y) - 1))) = fun y ↦
        (((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (padicCanonicalAddChar p (padicDot x y) - 1)) * φ x by
      ext y; ring, integral_mul_const]
    by_cases hx : x ∈ padicBall p n N
    · have hle : ‖x‖ ≤ (p : ℝ) ^ (-(-N)) := by simpa using (mem_padicBall_iff p n).mp hx
      rw [← mul_assoc, integral_rieszKernel_sub_one p n hn hα (-N) hle,
        Complex.ofReal_cpow (norm_nonneg x)]
    · rw [hφ.1 x hx, mul_zero, mul_zero, mul_zero]
  rw [houter,
    ← padicPowerDistrib_eq_integral p n hn (by simpa using by linarith : -(n : ℝ) < (α : ℂ).re) φ]

private lemma padicPowerRegPart_eq_sum (hn : 1 ≤ n) {r : ℕ} {u : BruhatTestFunction p n}
    (hu : u ∈ bruhatLevelSubmodule p n (-r) r) (w : ℂ) :
    padicPowerRegPart p n w u =
      (∑ j ∈ Finset.Icc 1 r,
        (∫ x in padicSphere p n (j : ℤ), u x ∂(padicAddHaar p n)) * ((p : ℂ) ^ w) ^ j) +
      (∑ j ∈ Finset.range r,
        (∫ x in padicSphere p n (-(j : ℤ)), (u x - u 0) ∂(padicAddHaar p n)) *
          ((p : ℂ) ^ (-w)) ^ j) := by
  rw [padicPowerRegPart_apply]; congr 1
  · have hsub : padicBall p n 0 ⊆ padicBall p n r := padicBall_monotone p n (by omega)
    have hcompl_eq :
        (padicBall p n 0)ᶜ = (padicBall p n r \ padicBall p n 0) ∪ (padicBall p n r)ᶜ := by
      ext x; exact ⟨fun hx ↦ by_cases (fun h : x ∈ padicBall p n r ↦ Or.inl ⟨h, hx⟩) Or.inr,
        fun h ↦ h.elim (·.2) fun hx hx0 ↦ hx (hsub hx0)⟩
    have hint_c := integrableOn_norm_cpow_mul_compl p n w u
    have hdisj : Disjoint (padicBall p n r \ padicBall p n 0) (padicBall p n r)ᶜ :=
      Set.disjoint_left.mpr fun _ ⟨hxr, _⟩ hnot ↦ hnot hxr
    have hint2 : ∫ x in (padicBall p n r)ᶜ, (‖x‖ : ℂ) ^ w * u x ∂(padicAddHaar p n) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hu.1 x hx, mul_zero]
    rw [hcompl_eq, setIntegral_union hdisj (measurableSet_padicBall p n r).compl
        (hint_c.mono_set fun _ hx ↦ hx.2) (hint_c.mono_set fun _ hx hx0 ↦ hx (hsub hx0)),
      hint2, add_zero, padicBall_sdiff_padicBall_zero_eq_biUnion p n hn r,
      integral_biUnion_padicSphere_mul p n hn (Finset.Icc 1 r) (fun j ↦ (j : ℤ))
        (fun _ _ h ↦ Int.ofNat.inj h) w u.continuous]
    simp_rw [zpow_natCast]
  · have hsub : padicBall p n (-r) ⊆ padicBall p n 0 := padicBall_monotone p n (by omega)
    have hball_eq : padicBall p n 0 =
        (padicBall p n 0 \ padicBall p n (-r)) ∪ padicBall p n (-r) := by
      rw [Set.sdiff_union_self, Set.union_eq_left.mpr hsub]
    have hint_b := integrableOn_norm_cpow_mul_sub_ball p n w u
    have hint2 : ∫ x in padicBall p n (-r),
        (‖x‖ : ℂ) ^ w * (u x - u 0) ∂(padicAddHaar p n) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [show u x = u 0 by simpa using hu.2 0 x hx, sub_self, mul_zero]
    rw [hball_eq, setIntegral_union Set.disjoint_sdiff_left (measurableSet_padicBall p n (-r))
        (hint_b.mono_set fun _ hx ↦ hx.1) (hint_b.mono_set hsub), hint2, add_zero,
      padicBall_zero_sdiff_padicBall_neg_eq_biUnion p n hn r,
      integral_biUnion_padicSphere_mul p n hn (Finset.range r) (fun j ↦ -(j : ℤ))
        (fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)) w (f := fun x ↦ u x - u 0)
        (u.continuous.sub continuous_const)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← Complex.cpow_neg]

private lemma zpow_nat_mul_neg_pow {z : ℂ} (hz : z ≠ 0) {M : ℕ} {s : Finset ℕ}
    (hs : ∀ j ∈ s, j ≤ M) (c : ℕ → ℂ) :
    z ^ M * ∑ j ∈ s, c j * (z⁻¹) ^ j = ∑ j ∈ s, c j * z ^ (M - j) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  calc z ^ M * (c j * (z⁻¹) ^ j)
      = c j * (z ^ (M - j) * (z * z⁻¹) ^ j) := by
        conv_lhs => rw [← Nat.sub_add_cancel (hs j hj), pow_add]
        rw [mul_pow]; ring
    _ = c j * z ^ (M - j) := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]

private lemma zpow_nat_mul_pos_pow (z : ℂ) (M : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    z ^ M * ∑ j ∈ s, c j * z ^ j = ∑ j ∈ s, c j * z ^ (M + j) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm, ← pow_add]

private lemma eval_sum_C_mul_X_pow {ι : Type*} (s : Finset ι) (c : ι → ℂ) (d : ι → ℕ) (z : ℂ) :
    (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ d i).eval z = ∑ i ∈ s, c i * z ^ d i := by
  rw [← Polynomial.coe_evalRingHom, _root_.map_sum]; simp [Polynomial.coe_evalRingHom]

private lemma exists_poly_fourier_riesz_and_power (hn : 1 ≤ n) (φ : BruhatTestFunction p n) :
    ∃ (M : ℕ) (P Q : Polynomial ℂ), ∀ s : ℂ,
      ((p : ℂ) ^ s) ^ M *
          bruhatDistribFourier p n (rieszKernelClearedDistrib p n s) φ =
        P.eval ((p : ℂ) ^ s) ∧
      ((p : ℂ) ^ s) ^ M * padicPowerClearedDistrib p n (-s) φ = Q.eval ((p : ℂ) ^ s) := by
  obtain ⟨k, hk⟩ := exists_nat_mem_bruhatLevelSubmodule p n φ
  let ψ : BruhatTestFunction p n := bruhatFourierCLE p n φ
  obtain ⟨m, hm⟩ := exists_nat_mem_bruhatLevelSubmodule p n ψ
  let ap (u : BruhatTestFunction p n) (j : ℕ) : ℂ :=
    ∫ x in padicSphere p n (j : ℤ), u x ∂(padicAddHaar p n)
  let am (u : BruhatTestFunction p n) (j : ℕ) : ℂ :=
    ∫ x in padicSphere p n (-(j : ℤ)), (u x - u 0) ∂(padicAddHaar p n)
  let M' : ℕ := max k m
  let M : ℕ := M' + 1
  let P : Polynomial ℂ :=
    Polynomial.C ((1 - (p : ℂ) ^ (-((n : ℂ)))) * ψ 0) * Polynomial.X ^ M + (Polynomial.X - 1) *
      (∑ j ∈ Finset.Icc 1 m,
          Polynomial.C (ap ψ j * ((p : ℂ) ^ (-((n : ℂ)))) ^ j) * Polynomial.X ^ (M' + j) +
       ∑ j ∈ Finset.range m,
          Polynomial.C (am ψ j * ((p : ℂ) ^ (n : ℂ)) ^ j) * Polynomial.X ^ (M' - j))
  let Q : Polynomial ℂ :=
    Polynomial.C ((1 - (p : ℂ) ^ (-((n : ℂ)))) * φ 0) * Polynomial.X ^ M +
      (1 - Polynomial.C ((p : ℂ) ^ (-((n : ℂ)))) * Polynomial.X) *
        (∑ j ∈ Finset.Icc 1 k, Polynomial.C (ap φ j) * Polynomial.X ^ (M - j) +
         ∑ j ∈ Finset.range k, Polynomial.C (am φ j) * Polynomial.X ^ (M + j))
  refine ⟨M, P, Q, fun s ↦ ?_⟩
  set z : ℂ := (p : ℂ) ^ s
  have hz : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (prime_complex_ne_zero p))
  have hz_neg : (p : ℂ) ^ (-s) = z⁻¹ := Complex.cpow_neg (p : ℂ) s
  have hz_sn : (p : ℂ) ^ (s - n) = (p : ℂ) ^ (-((n : ℂ))) * z := by
    rw [← Complex.cpow_add _ _ (prime_complex_ne_zero p)]; congr 1; ring
  have hz_nsn : (p : ℂ) ^ (-(s - n)) = (p : ℂ) ^ (n : ℂ) * z⁻¹ := by
    rw [← hz_neg, ← Complex.cpow_add _ _ (prime_complex_ne_zero p)]; congr 1; ring
  constructor
  · have hR : bruhatDistribFourier p n (rieszKernelClearedDistrib p n s) φ =
        (1 - (p : ℂ) ^ (-((n : ℂ)))) * ψ 0 + (1 - z⁻¹) * padicPowerRegPart p n (s - n) ψ := by
      rw [bruhatDistribFourier_apply, rieszKernelClearedDistrib_apply, ← hz_neg]
      exact congrArg (_ + _ * ·) (padicPowerRegPart_apply p n (s - n) ψ).symm
    have hzM : z ^ M * ((1 - z⁻¹) * padicPowerRegPart p n (s - n) ψ) =
        (z - 1) * (z ^ M' * padicPowerRegPart p n (s - n) ψ) := by
      have hz1 : z * (1 - z⁻¹) = z - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hz]
      rw [show M = M' + 1 from rfl, pow_succ]; linear_combination
        (z ^ M' * padicPowerRegPart p n (s - n) ψ) * hz1
    have hreg : z ^ M' * padicPowerRegPart p n (s - n) ψ =
        (∑ j ∈ Finset.Icc 1 m, (ap ψ j * ((p : ℂ) ^ (-((n : ℂ)))) ^ j) * z ^ (M' + j)) +
        (∑ j ∈ Finset.range m, (am ψ j * ((p : ℂ) ^ (n : ℂ)) ^ j) * z ^ (M' - j)) := by
      rw [padicPowerRegPart_eq_sum p n hn hm (s - n)]
      simp_rw [hz_sn, hz_nsn, mul_pow, ← mul_assoc]
      rw [mul_add, zpow_nat_mul_pos_pow z M' (Finset.Icc 1 m) _,
        zpow_nat_mul_neg_pow hz (fun j hj ↦ ((Finset.mem_range.mp hj).trans_le
          (le_max_right k m)).le) _]
    rw [hR, mul_add, hzM, hreg]
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      eval_sum_C_mul_X_pow]; ring
  · have hP_eq : padicPowerClearedDistrib p n (-s) φ =
        (1 - (p : ℂ) ^ (-((n : ℂ)))) * φ 0 +
          (1 - (p : ℂ) ^ (-((n : ℂ))) * z) * padicPowerRegPart p n (-s) φ := by
      rw [padicPowerClearedDistrib_apply, ← padicPowerRegPart_apply p n (-s) φ,
        show -(-s) - n = s - n by ring, hz_sn]
    have hreg : z ^ M * padicPowerRegPart p n (-s) φ =
        (∑ j ∈ Finset.Icc 1 k, ap φ j * z ^ (M - j)) +
        (∑ j ∈ Finset.range k, am φ j * z ^ (M + j)) := by
      rw [padicPowerRegPart_eq_sum p n hn hk (-s), mul_add]
      simp only [neg_neg, hz_neg]
      rw [zpow_nat_mul_neg_pow hz (fun j hj ↦
          ((Finset.mem_Icc.mp hj).2.trans (le_max_left k m)).trans (by omega)) _,
        zpow_nat_mul_pos_pow z M (Finset.range k) _]
    rw [hP_eq, mul_add, mul_left_comm (z ^ M), mul_left_comm (z ^ M), hreg]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      eval_sum_C_mul_X_pow]; ring

/-- **Taibleson's Fourier transform theorem (denominator-cleared form)**: for $n \ge 1$ and every
$s \in \mathbb{C}$,
$$\mathcal{F}_p\bigl((1 - p^{s - n}) R_s\bigr) = (1 - p^{s - n})\,|x|_p^{-s}$$
everywhere in $\mathcal{D}'(\mathbb{Q}_p^n)$, including at the poles $p^{s - n} = 1$. -/
theorem bruhatDistribFourier_rieszKernelClearedDistrib (hn : 1 ≤ n) (s : ℂ) :
    bruhatDistribFourier p n (rieszKernelClearedDistrib p n s) =
      padicPowerClearedDistrib p n (-s) := by
  ext φ; obtain ⟨M, P, Q, hPQ⟩ := exists_poly_fourier_riesz_and_power p n hn φ
  have hpoly : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    let N : ℕ := (P - Q).natDegree + 1
    let f : ℕ → ℂ := fun k ↦ (p : ℂ) ^ (-(k : ℂ))
    have hinj : Function.Injective f := fun i j hij ↦ by
      have hn' := congrArg norm hij
      simp only [f, Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos,
        Complex.neg_re, Complex.natCast_re] at hn'
      have := (zpow_right_strictMono₀ (prime_real_gt_one p)).injective
        (by simpa [← Real.rpow_intCast] using hn' : (p : ℝ) ^ (-(i : ℤ)) = (p : ℝ) ^ (-(j : ℤ)))
      omega
    have hroot : ∀ k ∈ Finset.Icc 1 N, f k ∈ (P - Q).roots := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hα' : rieszKernelDistrib p n (-(k : ℂ)) (bruhatFourierCLE p n φ) =
          padicPowerDistrib p n (k : ℂ) φ := by
        simpa [bruhatDistribFourier_apply] using
          bruhatDistribFourier_rieszKernelDistrib_neg_real p n hn hk_pos φ
      have hpole : (p : ℂ) ^ (-(k : ℂ) - n) ≠ 1 :=
        cpow_prime_ne_one_of_re_ne_zero p (by simp; linarith)
      have h1 := congrArg (fun T : BruhatDistribution p n ↦ T (bruhatFourierCLE p n φ))
        (one_sub_cpow_smul_rieszKernelDistrib p n hpole)
      have h2 := congrArg (fun T : BruhatDistribution p n ↦ T φ)
        (one_sub_cpow_smul_padicPowerDistrib p n (s := (k : ℂ)) (by simpa using hpole))
      simp only [smul_apply, smul_eq_mul] at h1 h2
      have hP := (hPQ (-(k : ℂ))).1
      have hQ := (hPQ (-(k : ℂ))).2; rw [neg_neg] at hQ
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero,
        ← hP, ← hQ, bruhatDistribFourier_apply, ← h1, ← h2, hα']
    have hcard_le : (Finset.Icc 1 N).card ≤ (P - Q).roots.card := by
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card fun _ hz ↦ let ⟨k, hk, hkz⟩ := Finset.mem_image.mp hz
        Multiset.mem_toFinset.mpr (hkz ▸ hroot k hk)).trans (Multiset.toFinset_card_le _)
    have hdeg := Polynomial.card_roots' (P - Q)
    simp only [Nat.card_Icc, add_tsub_cancel_right, N] at hcard_le; omega
  have hpow_ne : ((p : ℂ) ^ s) ^ M ≠ 0 :=
    pow_ne_zero M (Complex.cpow_ne_zero_iff.mpr (Or.inl (prime_complex_ne_zero p)))
  exact mul_left_cancel₀ hpow_ne ((hPQ s).1.trans (hpoly ▸ (hPQ s).2.symm))

/-- **Taibleson's Fourier transform theorem**: for $n \ge 1$ and $s \in \mathbb{C}$ with
$p^{s - n} \ne 1$,
$$\mathcal{F}_p(R_s) = |x|_p^{-s} \quad\text{in }\mathcal{D}'(\mathbb{Q}_p^n).$$ -/
theorem bruhatDistribFourier_rieszKernelDistrib (hn : 1 ≤ n) {s : ℂ}
    (hs : (p : ℂ) ^ (s - n) ≠ 1) :
    bruhatDistribFourier p n (rieszKernelDistrib p n s) = padicPowerDistrib p n (-s) := by
  have hd : 1 - (p : ℂ) ^ (s - n) ≠ 0 := sub_ne_zero.mpr hs.symm
  have hcl := bruhatDistribFourier_rieszKernelClearedDistrib p n hn s
  have hpole : (p : ℂ) ^ (-(-s) - n) ≠ 1 := by simpa [neg_neg] using hs
  rw [← one_sub_cpow_smul_rieszKernelDistrib p n hs,
    ← one_sub_cpow_smul_padicPowerDistrib p n hpole, map_smul, neg_neg] at hcl
  exact smul_right_injective (BruhatDistribution p n) hd hcl

private lemma setIntegral_neg_invariant {S : Set (Fin n → ℚ_[p])} (hS_meas : MeasurableSet S)
    (hS_neg : ∀ x, -x ∈ S ↔ x ∈ S) {f g : (Fin n → ℚ_[p]) → ℂ} (hfg : ∀ x, g x = f (-x)) :
    ∫ x in S, g x ∂(padicAddHaar p n) = ∫ x in S, f x ∂(padicAddHaar p n) := by
  rw [← integral_indicator hS_meas, ← integral_indicator hS_meas,
    ← integral_neg_eq_self _ (padicAddHaar p n)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hS_neg x).mpr hx), hfg]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hS_neg x).mp hx)]

private lemma rieszKernelDistrib_eq_of_neg_eq (s : ℂ) {φ ψ : BruhatTestFunction p n}
    (h : ∀ x, ψ x = φ (-x)) : rieszKernelDistrib p n s ψ = rieszKernelDistrib p n s φ := by
  have h0 : ψ 0 = φ 0 := by simpa using h 0
  have hmem : ∀ x : Fin n → ℚ_[p], -x ∈ padicBall p n 0 ↔ x ∈ padicBall p n 0 := fun x ↦ by
    simp [mem_padicBall_iff, norm_neg]
  rw [rieszKernelDistrib_apply, rieszKernelDistrib_apply, h0,
    setIntegral_neg_invariant p n (measurableSet_padicBall p n 0).compl
      (fun x ↦ not_congr (hmem x)) (f := fun x ↦ (‖x‖ : ℂ) ^ (s - n) * φ x)
      (fun x ↦ by simp [norm_neg, h]),
    setIntegral_neg_invariant p n (measurableSet_padicBall p n 0) hmem
      (f := fun x ↦ (‖x‖ : ℂ) ^ (s - n) * (φ x - φ 0)) (fun x ↦ by simp [norm_neg, h])]

/-- **Inverse Taibleson Fourier transform theorem**: for $n \ge 1$ and $s \in \mathbb{C}$ with
$p^{-s - n} \ne 1$,
$$\mathcal{F}_p(|x|_p^s) = R_{-s} \quad\text{in }\mathcal{D}'(\mathbb{Q}_p^n).$$ -/
theorem bruhatDistribFourier_padicPowerDistrib (hn : 1 ≤ n) {s : ℂ}
    (hs : (p : ℂ) ^ (-s - n) ≠ 1) :
    bruhatDistribFourier p n (padicPowerDistrib p n s) = rieszKernelDistrib p n (-s) := by
  have h1 := bruhatDistribFourier_rieszKernelDistrib p n hn (s := -s) hs
  rw [neg_neg] at h1; rw [← h1]
  ext φ; rw [bruhatDistribFourier_apply, bruhatDistribFourier_apply]
  exact rieszKernelDistrib_eq_of_neg_eq p n (-s) fun x ↦ by
    simp [bruhatFourierCLE_apply, padicFourier_padicFourier p n φ.mem_localSchwartz x]

end TaiblesonFourier

/-! ### Concrete $2$-adic Non-Vacuity Witnesses -/

section PadicTwoWitnesses

/-- **Concrete $2$-adic witness ($p$-adic Gamma evaluation and functional equation):**
for $p = 2$ and $n = 1$, $\Gamma_2^{(1)}(2) = -4/3$, $\Gamma_2^{(1)}(-1) = -3/4$, and
$\Gamma_2^{(1)}(2)\,\Gamma_2^{(1)}(1 - 2) = 1$. -/
theorem padicGamma_two_witness :
    padicGamma 2 1 2 = -(4 : ℂ) / 3 ∧ padicGamma 2 1 (-1) = -(3 : ℂ) / 4 ∧
      padicGamma 2 1 2 * padicGamma 2 1 (1 - 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [padicGamma_def]; norm_num [show (2 : ℂ) - (1 : ℕ) = 1 by norm_num, Complex.cpow_neg]
  · rw [padicGamma_def, show (-1 : ℂ) - (1 : ℕ) = (-2 : ℤ) by norm_num,
      show -(-1 : ℂ) = 1 by norm_num, Complex.cpow_intCast, Complex.cpow_one]; norm_num
  · simpa using padicGamma_mul_padicGamma_sub 2 1 (s := 2)
      (cpow_prime_ne_one_of_re_ne_zero 2 (by norm_num))
      (cpow_prime_ne_one_of_re_ne_zero 2 (by norm_num))

/-- **Concrete $2$-adic witness (Dirac specialization $R_0 = \delta_0$):** on $\mathbb{Q}_2^1$,
`rieszKernelDistrib 2 1 0 = bruhatEvalZeroCLM 2 1`, sending $\mathbf{1}_{\mathbb{Z}_2}$ to $1$
and $\mathbf{1}_{1 + 2\mathbb{Z}_2}$ to $0$. -/
theorem rieszKernelDistrib_zero_two_witness :
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    rieszKernelDistrib 2 1 0 = bruhatEvalZeroCLM 2 1 ∧
      rieszKernelDistrib 2 1 0 (bruhatUnitBallIndicator 2 1) = 1 ∧
      rieszKernelDistrib 2 1 0 (bruhatCosetIndicator 2 1 (fun _ ↦ 1) (-1)) = 0 := by
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hzero := rieszKernelDistrib_zero 2 1 (by decide)
  refine ⟨hzero, by rw [hzero, bruhatEvalZeroCLM_apply, bruhatUnitBallIndicator_apply_zero], ?_⟩
  rw [hzero, bruhatEvalZeroCLM_apply, bruhatCosetIndicator_apply]
  refine Set.indicator_of_notMem (fun hm ↦ ?_) (fun _ ↦ (1 : ℂ))
  rcases mem_vadd_set.mp hm with ⟨h, hh, hh0⟩
  rw [vadd_eq_add] at hh0; rw [mem_padicBall_iff] at hh
  have hh0' : ‖h 0‖ ≤ (2 : ℝ) ^ (-1 : ℤ) :=
    (pi_norm_le_iff_of_nonneg (zpow_nonneg (by positivity) _)).mp hh 0
  have hlt : ‖h 0‖ < ‖(1 : ℚ_[2])‖ := by norm_num at hh0' ⊢; linarith
  have hnorm := (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne').trans
    (max_eq_left hlt.le)
  rw [show (1 : ℚ_[2]) + h 0 = 0 from congrFun hh0 0, norm_zero, norm_one] at hnorm
  exact one_ne_zero hnorm.symm

/-- **Concrete $2$-adic witness (Taibleson Fourier duality):** on $\mathbb{Q}_2^1$,
$\mathcal{F}_2(R_{-1}) = |x|_2^1$ in $\mathcal{D}'(\mathbb{Q}_2^1)$, and testing both against
$\mathbf{1}_{\mathbb{Z}_2}$ yields $2/3$. -/
theorem bruhatDistribFourier_rieszKernelDistrib_two_witness :
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    bruhatDistribFourier 2 1 (rieszKernelDistrib 2 1 (-1)) = padicPowerDistrib 2 1 1 ∧
      bruhatDistribFourier 2 1 (rieszKernelDistrib 2 1 (-1)) (bruhatUnitBallIndicator 2 1) =
        (2 : ℂ) / 3 ∧
      padicPowerDistrib 2 1 1 (bruhatUnitBallIndicator 2 1) = (2 : ℂ) / 3 := by
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hF : bruhatDistribFourier 2 1 (rieszKernelDistrib 2 1 (-1)) = padicPowerDistrib 2 1 1 := by
    simpa using bruhatDistribFourier_rieszKernelDistrib 2 1 (by decide)
      (cpow_prime_ne_one_of_re_ne_zero 2 (by norm_num) : (2 : ℂ) ^ ((-1 : ℂ) - (1 : ℕ)) ≠ 1)
  have hval : padicPowerDistrib 2 1 1 (bruhatUnitBallIndicator 2 1) = (2 : ℂ) / 3 := by
    rw [padicPowerDistrib_apply, setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by
        simp [bruhatUnitBallIndicator_def, bruhatBallIndicator_apply,
          Set.indicator_of_notMem hx]),
      setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by
        simp [bruhatUnitBallIndicator_def, bruhatBallIndicator_apply, Set.indicator_of_mem hx]),
      bruhatUnitBallIndicator_apply_zero, add_zero, add_zero, mul_one,
      show (-((1 : ℕ) : ℂ)) = (-1 : ℤ) by norm_num,
      show -(1 : ℂ) - (1 : ℕ) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, Complex.cpow_intCast]
    norm_num
  refine ⟨hF, by rw [hF, hval], hval⟩

end PadicTwoWitnesses

end PadicAnalysis
