module

public import PaperLib.NumberTheory.LSeries.PrimeZeta.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.LSeries.PrimeZeta.ExponentialIntegralContinuation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.PNat.Equiv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ZetaValues

/-!
# Artin–Hasse Identity and Glaisher–Fröberg Möbius Inversion for the Prime Zeta Function

This module develops the Artin–Hasse exponential product identity on the open unit disk and
interval, the Glaisher–Fröberg log-zeta series expansions relating the prime zeta function
$P(s)$ and the Riemann zeta function $\zeta(s)$ for $\mathrm{Re}(s) > 1$, the Möbius-inverted
continuations `PaperLib.Complex.primeZetaCont` (on $\mathrm{Re}(s) > 0$) and
`PaperLib.Real.primeZetaCont` (on $s > 0$), the polar locus `PaperLib.Complex.primeZetaPolarSet`,
and the exponential and logarithmic Glaisher–Fröberg Möbius inversion identities for $P(s)$ and
$P_{\mathbb{R}}(s)$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Complex.primeZetaCont`, `PaperLib.Complex.primeZetaCont_def`:
  Möbius-inverted continuation $P_{\mathrm{cont}}(s)$ on $\mathrm{Re}(s) > 0$.
- `PaperLib.Complex.primeZetaPolarSet`, `PaperLib.Complex.primeZetaPolarSet_def`,
  `PaperLib.Complex.mem_primeZetaPolarSet_iff`,
  `PaperLib.Complex.notMem_primeZetaPolarSet_of_re_nonpos`,
  `PaperLib.Complex.zero_notMem_primeZetaPolarSet`,
  `PaperLib.Complex.one_mem_primeZetaPolarSet`: polar locus $\mathcal{S}_{\mathrm{pol}}$ in
  $\mathrm{Re}(s) > 0$ and its membership API.
- `PaperLib.Real.primeZetaCont`, `PaperLib.Real.primeZetaCont_def`:
  real Möbius-inverted continuation $P_{\mathrm{cont},\mathbb{R}}(s)$ on $s > 0$.

## Main results

- `PaperLib.Complex.summable_moebius_div_log_one_sub`,
  `PaperLib.Complex.exp_eq_tprod_one_sub_moebius`,
  `PaperLib.Real.exp_eq_tprod_one_sub_moebius`: Artin–Hasse exponential product identities on the
  open unit disk and interval.
- `PaperLib.Complex.summable_primeZeta_div_nat`,
  `PaperLib.Complex.exp_tsum_primeZeta_div_eq_riemannZeta`,
  `PaperLib.Real.summable_primeZeta_div_nat`, `PaperLib.Real.log_riemannZeta_eq_tsum_primeZeta`:
  Glaisher–Fröberg log-zeta expansions on $\mathrm{Re}(s) > 1$ and $s > 1$.
- `PaperLib.Complex.summable_moebius_div_log_riemannZeta`,
  `PaperLib.Real.summable_moebius_div_log_riemannZeta`: summability of the Möbius-inverted
  continuations on $\mathrm{Re}(s) > 0$ and $s > 0$.
- `PaperLib.Complex.exp_primeZetaCont_eq_exp_primeZeta`,
  `PaperLib.Complex.primeZeta_eq_tsum_moebius_log_riemannZeta_of_im_mem_Ioc`,
  `PaperLib.Complex.primeZeta_eq_tsum_moebius_log_riemannZeta`,
  `PaperLib.Complex.exp_primeZetaCont_eq_tprod`, `PaperLib.Complex.exp_primeZeta_eq_tprod`,
  `PaperLib.Complex.primeZeta_eq_log_tprod_riemannZeta`:
  complex exponential and logarithmic Glaisher–Fröberg Möbius inversion formulas.
- `PaperLib.Real.primeZeta_eq_primeZetaCont`, `PaperLib.Real.exp_primeZeta_eq_tprod`:
  unconditional real-axis Möbius inversion and Euler product formulas for all $s > 1$.

## References

- C.-E. Fröberg, *On the prime zeta function*, BIT **8** (1968), 187–202,
  doi:10.1007/bf01933420.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, doi:10.1017/cbo9780511618314.
- S. J. Patterson, *An Introduction to the Theory of the Riemann Zeta-Function*,
  Cambridge University Press, 1988, doi:10.1017/cbo9780511623707.
- T. M. Apostol, *Introduction to Analytic Number Theory*,
  Springer, 1976, doi:10.1007/978-1-4757-5579-4.
-/

public section

open Filter Set Metric
open scoped Topology ArithmeticFunction.Moebius

/-! ### Section 1: Artin–Hasse exponential identity -/

private lemma pnat_mul_fiber_card_sum {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℕ+ → α} {g : ℕ+ × ℕ+ → α} (hg_sum : Summable g)
    (hg_fib : ∀ N : ℕ+, HasSum (fun d : (N : ℕ).divisors ↦
      g (⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
         ⟨(N : ℕ) / d.1, Nat.div_pos (Nat.le_of_dvd N.pos (Nat.dvd_of_mem_divisors d.2))
           (Nat.pos_of_mem_divisors d.2)⟩)) (f N)) :
    ∑' p : ℕ+ × ℕ+, g p = ∑' N : ℕ+, f N := by
  let π : ℕ+ × ℕ+ → ℕ+ := fun p ↦ p.1 * p.2
  let e := Equiv.sigmaFiberEquiv π
  have h1 : ∑' p : ℕ+ × ℕ+, g p = ∑' N : ℕ+, ∑' p : π ⁻¹' {N}, g p := by
    rw [← (e.hasSum_iff.mpr hg_sum.hasSum).tsum_eq]
    have hsig : Summable (g ∘ e) := e.summable_iff.mpr hg_sum
    exact hsig.tsum_sigma' fun N ↦ hsig.sigma_factor N
  rw [h1]
  refine tsum_congr fun N ↦ ?_
  let φ : (N : ℕ).divisors ≃ π ⁻¹' {N} :=
    { toFun := fun d ↦
        ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
          ⟨(N : ℕ) / d.1, Nat.div_pos (Nat.le_of_dvd N.pos (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2)⟩), PNat.eq (Nat.mul_div_cancel'
              (Nat.dvd_of_mem_divisors d.2))⟩
      invFun := fun p ↦
        ⟨(p.1.1 : ℕ), Nat.mem_divisors.mpr ⟨⟨(p.1.2 : ℕ), by
          have hp : (p.1.1 : ℕ) * (p.1.2 : ℕ) = (N : ℕ) := congrArg PNat.val p.2
          exact hp.symm⟩, N.ne_zero⟩⟩
      left_inv := fun d ↦ by ext; rfl
      right_inv := fun p ↦ by
        ext1
        refine Prod.ext (PNat.eq rfl) (PNat.eq ?_)
        have hp : (p.1.1 : ℕ) * (p.1.2 : ℕ) = (N : ℕ) := congrArg PNat.val p.2
        exact Nat.div_eq_of_eq_mul_right p.1.1.pos hp.symm }
  have hsum_phi : HasSum ((fun p : π ⁻¹' {N} ↦ g p.1) ∘ φ) (f N) := hg_fib N
  exact (φ.hasSum_iff.mp hsum_phi).tsum_eq

private lemma sum_moebius_divisors_complex (N : ℕ) :
    ∑ d ∈ N.divisors, (μ d : ℂ) = if N = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ ↦ f N)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [ArithmeticFunction.one_apply] using h

namespace PaperLib.Complex

private lemma norm_log_one_sub_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖_root_.Complex.log (1 - z)‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 + ‖z‖ := by
  simpa [sub_eq_add_neg, norm_neg] using
    _root_.Complex.norm_log_one_add_le (z := -z) (by simpa using hz)

private lemma summable_pnat_pow_of_norm_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ+ ↦ r ^ (n : ℕ)) :=
  (summable_geometric_of_lt_one hr0 hr1).comp_injective PNat.coe_injective

/-- Summability of the logarithmic Möbius series $\sum_{n \ge 1} \frac{-\mu(n)}{n} \log(1 - x^n)$
on the open unit disk $\|x\| < 1$. -/
theorem summable_moebius_div_log_one_sub {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ+ ↦ -(μ n : ℂ) / (n : ℂ) * _root_.Complex.log (1 - x ^ (n : ℕ)) := by
  have hgeom : Summable (fun n : ℕ+ ↦ (‖x‖ * (1 - ‖x‖)⁻¹ / 2 + 1) * ‖x‖ ^ (n : ℕ)) :=
    (summable_pnat_pow_of_norm_lt_one (norm_nonneg x) hx).mul_left _
  refine hgeom.of_norm_bounded fun n ↦ ?_
  have hxn : ‖x ^ (n : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx n.ne_zero
  have hlog := norm_log_one_sub_le hxn
  have hμ : ‖-(μ n : ℂ) / (n : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_neg, _root_.Complex.norm_intCast, _root_.Complex.norm_natCast]
    have h1 : (|(μ n : ℝ)|) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    exact div_le_one_of_le₀ (h1.trans hn1) (Nat.cast_nonneg _)
  have hxn_le : ‖x ^ (n : ℕ)‖ ≤ ‖x‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg x) hx.le n.ne_zero
  have hsub : 1 - ‖x‖ ≤ 1 - ‖x ^ (n : ℕ)‖ := by linarith
  have hinv : (1 - ‖x ^ (n : ℕ)‖)⁻¹ ≤ (1 - ‖x‖)⁻¹ := inv_anti₀ (sub_pos.mpr hx) hsub
  have hlog' : ‖_root_.Complex.log (1 - x ^ (n : ℕ))‖ ≤
      (‖x‖ * (1 - ‖x‖)⁻¹ / 2 + 1) * ‖x‖ ^ (n : ℕ) := by
    refine hlog.trans ?_
    rw [norm_pow, sq]
    have hpow_le : ‖x‖ ^ (n : ℕ) * ‖x‖ ^ (n : ℕ) * (1 - ‖x‖ ^ (n : ℕ))⁻¹ / 2 ≤
        ‖x‖ * (1 - ‖x‖)⁻¹ / 2 * ‖x‖ ^ (n : ℕ) := by
      have h1 : ‖x‖ ^ (n : ℕ) * (1 - ‖x‖ ^ (n : ℕ))⁻¹ ≤ ‖x‖ * (1 - ‖x‖)⁻¹ := by
        have hpos_sub : 0 < 1 - ‖x‖ ^ (n : ℕ) := by
          simpa [norm_pow] using sub_pos.mpr hxn
        refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg x)
        · simpa [norm_pow] using hxn_le
        · simpa [norm_pow] using hinv
      have h2 : ‖x‖ ^ (n : ℕ) * ‖x‖ ^ (n : ℕ) * (1 - ‖x‖ ^ (n : ℕ))⁻¹ =
          (‖x‖ ^ (n : ℕ) * (1 - ‖x‖ ^ (n : ℕ))⁻¹) * ‖x‖ ^ (n : ℕ) := by ring
      rw [h2]
      calc (‖x‖ ^ (n : ℕ) * (1 - ‖x‖ ^ (n : ℕ))⁻¹) * ‖x‖ ^ (n : ℕ) / 2
        _ ≤ (‖x‖ * (1 - ‖x‖)⁻¹) * ‖x‖ ^ (n : ℕ) / 2 := by gcongr
        _ = ‖x‖ * (1 - ‖x‖)⁻¹ / 2 * ‖x‖ ^ (n : ℕ) := by ring
    linarith
  rw [norm_mul]
  calc ‖-(μ n : ℂ) / (n : ℂ)‖ * ‖_root_.Complex.log (1 - x ^ (n : ℕ))‖
    _ ≤ 1 * ‖_root_.Complex.log (1 - x ^ (n : ℕ))‖ :=
        mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
    _ = ‖_root_.Complex.log (1 - x ^ (n : ℕ))‖ := one_mul _
    _ ≤ (‖x‖ * (1 - ‖x‖)⁻¹ / 2 + 1) * ‖x‖ ^ (n : ℕ) := hlog'

private lemma hasSum_moebius_div_log_one_sub {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ+ ↦ -(μ n : ℂ) / (n : ℂ) * _root_.Complex.log (1 - x ^ (n : ℕ))) x := by
  refine (summable_moebius_div_log_one_sub hx).hasSum_iff.mpr ?_
  let g : ℕ+ × ℕ+ → ℂ :=
    fun p ↦ (μ p.1 : ℂ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ)) / (((p.1 : ℕ) * (p.2 : ℕ) : ℕ) : ℂ)
  have hg_norm_le : ∀ n k : ℕ+, ‖g (n, k)‖ ≤ (‖x‖ ^ (n : ℕ)) ^ (k : ℕ) := by
    intro n k
    dsimp [g]
    rw [norm_div, norm_mul, _root_.Complex.norm_intCast, _root_.Complex.norm_natCast, pow_mul,
      norm_pow, norm_pow]
    have hμ1 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have hnk1 : (1 : ℝ) ≤ (((n : ℕ) * (k : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos n.pos k.pos
    calc |(μ n : ℝ)| * (‖x‖ ^ (n : ℕ)) ^ (k : ℕ) / (((n : ℕ) * (k : ℕ) : ℕ) : ℝ)
      _ ≤ 1 * (‖x‖ ^ (n : ℕ)) ^ (k : ℕ) / 1 := by gcongr
      _ = (‖x‖ ^ (n : ℕ)) ^ (k : ℕ) := by ring
  have hg_sum : Summable g := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have _h1x : 0 < 1 - ‖x‖ := sub_pos.mpr hx
    refine ⟨fun n ↦ ?_, ?_⟩
    · have hxn : ‖x‖ ^ (n : ℕ) < 1 := pow_lt_one₀ (norm_nonneg x) hx n.ne_zero
      exact (summable_pnat_pow_of_norm_lt_one (pow_nonneg (norm_nonneg x) _) hxn).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (hg_norm_le n)
    · refine ((summable_pnat_pow_of_norm_lt_one (norm_nonneg x) hx).div_const
        (1 - ‖x‖)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hxn : ‖x‖ ^ (n : ℕ) < 1 := pow_lt_one₀ (norm_nonneg x) hx n.ne_zero
      have hgeom : Summable (fun k : ℕ+ ↦ (‖x‖ ^ (n : ℕ)) ^ (k : ℕ)) :=
        summable_pnat_pow_of_norm_lt_one (pow_nonneg (norm_nonneg x) _) hxn
      have hg_n : Summable (fun k : ℕ+ ↦ ‖g (n, k)‖) :=
        hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hg_norm_le n)
      have hsum_k : ∑' k : ℕ+, (‖x‖ ^ (n : ℕ)) ^ (k : ℕ) =
          ‖x‖ ^ (n : ℕ) / (1 - ‖x‖ ^ (n : ℕ)) := by
        have hnat : ∑' m : ℕ, (‖x‖ ^ (n : ℕ)) ^ (m + 1) =
            ‖x‖ ^ (n : ℕ) / (1 - ‖x‖ ^ (n : ℕ)) := by
          simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one
            (pow_nonneg (norm_nonneg x) _) hxn, div_eq_mul_inv]
        rw [← Equiv.pnatEquivNat.symm.tsum_eq]
        convert hnat using 2 with m
        simp [Equiv.pnatEquivNat]
      calc ∑' k : ℕ+, ‖g (n, k)‖
        _ ≤ ∑' k : ℕ+, (‖x‖ ^ (n : ℕ)) ^ (k : ℕ) :=
            hg_n.tsum_le_tsum (hg_norm_le n) hgeom
        _ = ‖x‖ ^ (n : ℕ) / (1 - ‖x‖ ^ (n : ℕ)) := hsum_k
        _ ≤ ‖x‖ ^ (n : ℕ) / (1 - ‖x‖) := by
            gcongr
            exact pow_le_of_le_one (norm_nonneg x) hx.le n.ne_zero
  have hinner : ∀ n : ℕ+,
      ∑' k : ℕ+, g (n, k) = -(μ n : ℂ) / (n : ℂ) * _root_.Complex.log (1 - x ^ (n : ℕ)) := by
    intro n
    have hxn : ‖x ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx n.ne_zero
    have htay := _root_.Complex.hasSum_taylorSeries_neg_log' hxn
    have hpnat : HasSum (fun k : ℕ+ ↦ (x ^ (n : ℕ)) ^ (k : ℕ) / (k : ℂ))
        (-_root_.Complex.log (1 - x ^ (n : ℕ))) := by
      rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
      convert htay using 2 with m
      simp [Equiv.pnatEquivNat]
    have hmul := hpnat.mul_left ((μ n : ℂ) / (n : ℂ))
    calc ∑' k : ℕ+, g (n, k)
      _ = ∑' k : ℕ+, (μ n : ℂ) / (n : ℂ) * ((x ^ (n : ℕ)) ^ (k : ℕ) / (k : ℂ)) := by
          refine tsum_congr fun k ↦ ?_
          dsimp [g]
          rw [pow_mul]
          push_cast
          ring
      _ = (μ n : ℂ) / (n : ℂ) * -_root_.Complex.log (1 - x ^ (n : ℕ)) := hmul.tsum_eq
      _ = -(μ n : ℂ) / (n : ℂ) * _root_.Complex.log (1 - x ^ (n : ℕ)) := by ring
  have hprod : ∑' n : ℕ+, -(μ n : ℂ) / (n : ℂ) * _root_.Complex.log (1 - x ^ (n : ℕ)) =
      ∑' p : ℕ+ × ℕ+, g p := by
    simp_rw [← hinner]
    exact (hg_sum.tsum_prod' fun n ↦ hg_sum.prod_factor n).symm
  rw [hprod]
  let f : ℕ+ → ℂ := fun N ↦ if N = 1 then x else 0
  have hfib := pnat_mul_fiber_card_sum (f := f) hg_sum fun N ↦ ?_
  · rw [hfib]
    exact (hasSum_ite_eq (1 : ℕ+) x).tsum_eq
  · have heq : (fun d : (N : ℕ).divisors ↦
        g (⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
           ⟨(N : ℕ) / d.1, Nat.div_pos (Nat.le_of_dvd N.pos (Nat.dvd_of_mem_divisors d.2))
             (Nat.pos_of_mem_divisors d.2)⟩)) =
        fun d : (N : ℕ).divisors ↦ (μ d.1 : ℂ) * (x ^ (N : ℕ) / (N : ℂ)) := by
      ext d
      dsimp [g]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)]
      ring
    rw [heq]
    have hsum_d : (∑ d : (N : ℕ).divisors, (μ d.1 : ℂ) * (x ^ (N : ℕ) / (N : ℂ))) = f N := by
      simp only [Finset.univ_eq_attach, Finset.sum_attach (N : ℕ).divisors
        (fun d ↦ (μ d : ℂ) * (x ^ (N : ℕ) / (N : ℂ)))]
      rw [← Finset.sum_mul, sum_moebius_divisors_complex]
      by_cases hN : N = 1
      · subst hN; simp [f]
      · have hN' : (N : ℕ) ≠ 1 := fun h ↦ hN (PNat.eq h)
        simp [f, hN, hN']
    rw [← hsum_d]
    exact hasSum_fintype _

/-- **Artin–Hasse exponential identity (complex)**: for $\|x\| < 1$,
$\exp(x) = \prod_{n=1}^{\infty} (1 - x^n)^{-\mu(n)/n}$. -/
theorem exp_eq_tprod_one_sub_moebius {x : ℂ} (hx : ‖x‖ < 1) :
    _root_.Complex.exp x =
      ∏' n : ℕ+, (1 - x ^ (n : ℕ)) ^ (-(μ n : ℂ) / (n : ℂ)) := by
  have hprod := (hasSum_moebius_div_log_one_sub hx).cexp
  rw [← hprod.tprod_eq]
  refine tprod_congr fun n ↦ ?_
  have hxn : ‖x ^ (n : ℕ)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx n.ne_zero
  have hne : 1 - x ^ (n : ℕ) ≠ 0 := by
    intro h
    have := sub_eq_zero.mp h
    rw [← this, norm_one] at hxn
    linarith
  rw [Function.comp_apply, _root_.Complex.cpow_def_of_ne_zero hne, mul_comm]

end PaperLib.Complex

namespace PaperLib.Real

/-- **Artin–Hasse exponential identity (real)**: for $|x| < 1$,
$\exp(x) = \prod_{n=1}^{\infty} (1 - x^n)^{-\mu(n)/n}$. -/
theorem exp_eq_tprod_one_sub_moebius {x : ℝ} (hx : |x| < 1) :
    _root_.Real.exp x =
      ∏' n : ℕ+, (1 - x ^ (n : ℕ)) ^ (-(μ n : ℝ) / (n : ℝ)) := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [_root_.Complex.norm_real] using hx
  have hsum := _root_.Complex.reCLM.hasSum
    (PaperLib.Complex.hasSum_moebius_div_log_one_sub hxC)
  have hpos : ∀ n : ℕ+, 0 < 1 - x ^ (n : ℕ) := fun n ↦ by
    have hpow : |x ^ (n : ℕ)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx n.ne_zero
    linarith [abs_lt.mp hpow]
  have heq : (fun n : ℕ+ ↦
      _root_.Complex.reCLM
        (-(μ n : ℂ) / (n : ℂ) * _root_.Complex.log (1 - (x : ℂ) ^ (n : ℕ)))) =
      fun n : ℕ+ ↦ -(μ n : ℝ) / (n : ℝ) * _root_.Real.log (1 - x ^ (n : ℕ)) := by
    ext n
    have hlog : _root_.Complex.log (1 - (x : ℂ) ^ (n : ℕ)) =
        ((_root_.Real.log (1 - x ^ (n : ℕ)) : ℝ) : ℂ) := by
      rw [← _root_.Complex.ofReal_pow, ← _root_.Complex.ofReal_one, ← _root_.Complex.ofReal_sub,
        ← _root_.Complex.ofReal_log (hpos n).le]
    rw [_root_.Complex.reCLM_apply, hlog]
    have hcoeff : -(μ n : ℂ) / (n : ℂ) = (((-(μ n : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoeff, ← _root_.Complex.ofReal_mul, _root_.Complex.ofReal_re]
  rw [heq, _root_.Complex.reCLM_apply, _root_.Complex.ofReal_re] at hsum
  have hprod := hsum.rexp
  rw [← hprod.tprod_eq]
  refine tprod_congr fun n ↦ ?_
  rw [Function.comp_apply, _root_.Real.rpow_def_of_pos (hpos n), mul_comm]

end PaperLib.Real

/-! ### Section 2: Glaisher–Fröberg Möbius inversion and continuations -/

private lemma summable_pnat_of_tail {α : Type*} [NormedAddCommGroup α]
    {f : ℕ+ → α} {N : ℕ} (hN : 1 ≤ N)
    (htail : Summable fun m : ℕ ↦ f ⟨m + N, by omega⟩) :
    Summable f := by
  refine Equiv.pnatEquivNat.symm.summable_iff.mp ((summable_nat_add_iff (N - 1)).mp ?_)
  refine htail.congr fun m ↦ ?_
  congr 1
  exact PNat.eq (by dsimp [Equiv.pnatEquivNat]; omega)

private lemma norm_riemannZeta_sub_one_le {w : ℂ} (hw : 2 ≤ w.re) :
    ‖riemannZeta w - 1‖ ≤ 4 * (2 : ℝ) ^ (-w.re) := by
  have hw1 : 1 < w.re := by linarith
  have hsum_s : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ w) := by
    have h := (Real.summable_nat_rpow_inv.mpr hw1).comp_injective Nat.succ_injective
    refine Summable.of_norm (h.congr fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, norm_inv,
      show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn, Function.comp_apply, Nat.cast_succ]
  have hpeel : riemannZeta w - 1 = ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ w := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw1, hsum_s.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hzeta2 : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hzeta2_shift : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 2).mpr hzeta2
    have hfin : (∑ i ∈ Finset.range 2, (1 / (i : ℝ) ^ 2)) = 1 := by
      simp [Finset.sum_range_succ]
    rw [hfin] at h1
    exact h1.congr_fun fun n ↦ by push_cast; rfl
  have hsum_tail := hzeta2_shift.summable
  have hterm_le (n : ℕ) :
      ‖1 / ((n : ℂ) + 2) ^ w‖ ≤ 4 * (2 : ℝ) ^ (-w.re) * (1 / ((n : ℝ) + 2) ^ 2) := by
    have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [one_div, norm_inv,
      show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, ← Real.rpow_neg hn0.le]
    have hsplit : ((n : ℝ) + 2) ^ (-w.re) =
        ((n : ℝ) + 2) ^ (-(w.re - 2)) * ((n : ℝ) + 2) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hpow_le : ((n : ℝ) + 2) ^ (-(w.re - 2)) ≤ (2 : ℝ) ^ (-(w.re - 2)) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two hn2 (by linarith)
    have h2_eq : (2 : ℝ) ^ (-(w.re - 2)) = 4 * (2 : ℝ) ^ (-w.re) := by
      have : -(w.re - 2) = 2 + (-w.re) := by ring
      rw [this, Real.rpow_add zero_lt_two]
      norm_num
    have hinv2 : ((n : ℝ) + 2) ^ (-2 : ℝ) = 1 / ((n : ℝ) + 2) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le,
        Real.rpow_natCast, one_div]
    rw [hsplit, hinv2]
    exact mul_le_mul_of_nonneg_right (hpow_le.trans_eq h2_eq) (by positivity)
  have hsum_dom := hsum_tail.mul_left (4 * (2 : ℝ) ^ (-w.re))
  have hsum_norm : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 2) ^ w‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hpi : Real.pi ^ 2 / 6 - 1 ≤ 1 := by
    have hpi3 : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  calc ‖riemannZeta w - 1‖
    _ = ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ w‖ := by rw [hpeel]
    _ ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 2) ^ w‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, 4 * (2 : ℝ) ^ (-w.re) * (1 / ((n : ℝ) + 2) ^ 2) :=
        hsum_norm.tsum_le_tsum hterm_le hsum_dom
    _ = 4 * (2 : ℝ) ^ (-w.re) * (Real.pi ^ 2 / 6 - 1) := by
        rw [tsum_mul_left, hzeta2_shift.tsum_eq]
    _ ≤ 4 * (2 : ℝ) ^ (-w.re) * 1 := by gcongr
    _ = 4 * (2 : ℝ) ^ (-w.re) := mul_one _

private lemma norm_log_riemannZeta_le {w : ℂ} (hw : 3 ≤ w.re) :
    ‖Complex.log (riemannZeta w)‖ ≤ 6 * (2 : ℝ) ^ (-w.re) := by
  have hbd := norm_riemannZeta_sub_one_le (by linarith : 2 ≤ w.re)
  have hpow : (2 : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hhalf : ‖riemannZeta w - 1‖ ≤ 1 / 2 := by
    calc ‖riemannZeta w - 1‖ ≤ 4 * (2 : ℝ) ^ (-w.re) := hbd
      _ ≤ 4 * (2 : ℝ) ^ (-(3 : ℝ)) := by gcongr
      _ = 1 / 2 := by norm_num
  have hlog := Complex.norm_log_one_add_half_le_self hhalf
  rw [add_sub_cancel] at hlog
  linarith

private lemma abs_log_riemannZeta_re_le {w : ℝ} (hw : 3 ≤ w) :
    |Real.log (|(riemannZeta (w : ℂ)).re|)| ≤ 8 * (2 : ℝ) ^ (-w) := by
  have hbd := norm_riemannZeta_sub_one_le (w := (w : ℂ))
    (by rw [Complex.ofReal_re]; linarith)
  simp only [Complex.ofReal_re] at hbd
  have hpow : (2 : ℝ) ^ (-w) ≤ (2 : ℝ) ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hre_sub : |(riemannZeta (w : ℂ)).re - 1| ≤ 4 * (2 : ℝ) ^ (-w) := by
    calc |(riemannZeta (w : ℂ)).re - 1|
      _ = |(riemannZeta (w : ℂ) - 1).re| := by simp
      _ ≤ ‖riemannZeta (w : ℂ) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 4 * (2 : ℝ) ^ (-w) := hbd
  have hhalf : |(riemannZeta (w : ℂ)).re - 1| ≤ 1 / 2 := by
    calc |(riemannZeta (w : ℂ)).re - 1| ≤ 4 * (2 : ℝ) ^ (-w) := hre_sub
      _ ≤ 4 * (2 : ℝ) ^ (-(3 : ℝ)) := by gcongr
      _ = 1 / 2 := by norm_num
  set x : ℝ := (riemannZeta (w : ℂ)).re
  have hx_ge : 1 / 2 ≤ x := by linarith [(abs_le.mp hhalf).1]
  have hx_pos : 0 < x := by linarith
  rw [abs_of_pos hx_pos]
  have hlog_le : |Real.log x| ≤ 2 * |x - 1| := by
    rcases le_or_gt 1 x with hx1 | hx1
    · rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (sub_nonneg.mpr hx1)]
      linarith [Real.log_le_sub_one_of_pos hx_pos]
    · have hlog_neg : Real.log x ≤ 0 := (Real.log_nonpos_iff hx_pos.le).mpr hx1.le
      rw [abs_of_nonpos hlog_neg, abs_of_neg (sub_neg.mpr hx1), ← Real.log_inv]
      have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp
      have h3 : (1 - x) / x ≤ (1 - x) / (1 / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hx_ge
      linarith
  linarith

namespace PaperLib.Complex

/-- Summability of the Glaisher–Fröberg series $\sum_{n \ge 1} P(n s) / n$ on the half-plane
$\mathrm{Re}(s) > 1$. -/
theorem summable_primeZeta_div_nat {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ+ ↦ primeZeta ((n : ℂ) * s) / (n : ℂ) := by
  have hs_half : (1 / 2 : ℝ) < s.re := by linarith
  have h1 : Summable fun m : ℕ ↦ primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_primeZetaHigherPowerSum hs_half).congr fun n ↦ ?_
    push_cast; ring_nf
  exact Equiv.pnatEquivNat.symm.summable_iff.mp (h1.congr fun m ↦ by simp [Equiv.pnatEquivNat])

/-- Glaisher–Fröberg exponential identity: for $\mathrm{Re}(s) > 1$,
$\exp\bigl(\sum_{n=1}^{\infty} P(ns)/n\bigr) = \zeta(s)$. -/
theorem exp_tsum_primeZeta_div_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    _root_.Complex.exp (∑' n : ℕ+, primeZeta ((n : ℂ) * s) / (n : ℂ)) = riemannZeta s := by
  have hs_half : (1 / 2 : ℝ) < s.re := by linarith
  have hsum_nat : Summable fun m : ℕ ↦
      primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_primeZetaHigherPowerSum hs_half).congr fun n ↦ ?_
    push_cast; ring_nf
  have htsum : (∑' n : ℕ+, primeZeta ((n : ℂ) * s) / (n : ℂ)) =
      primeZeta s + primeZetaHigherPowerSum s := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    have hcomp :
        (∑' m : ℕ, ((fun n : ℕ+ ↦ primeZeta ((n : ℂ) * s) / (n : ℂ))
          (Equiv.pnatEquivNat.symm m))) =
        ∑' m : ℕ, primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ) :=
      tsum_congr fun m ↦ by simp [Equiv.pnatEquivNat]
    rw [hcomp, hsum_nat.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, one_mul, div_one, primeZetaHigherPowerSum_def,
      Nat.add_assoc]
  rw [htsum]
  exact exp_primeZeta_add_higherPowerSum hs

end PaperLib.Complex

namespace PaperLib.Real

/-- Summability of the real Glaisher–Fröberg series $\sum_{n \ge 1} P_{\mathbb{R}}(n s) / n$
for $s > 1$. -/
theorem summable_primeZeta_div_nat {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ+ ↦ PaperLib.Real.primeZeta ((n : ℝ) * s) / (n : ℝ) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hsum := _root_.Complex.reCLM.summable (PaperLib.Complex.summable_primeZeta_div_nat hsC)
  refine hsum.congr fun n ↦ ?_
  rw [_root_.Complex.reCLM_apply, ← _root_.Complex.ofReal_natCast, ← _root_.Complex.ofReal_mul,
    PaperLib.Complex.primeZeta_ofReal, ← _root_.Complex.ofReal_div, _root_.Complex.ofReal_re]

/-- Glaisher–Fröberg real log-zeta identity: for $s > 1$,
$\log \zeta(s) = \sum_{n=1}^{\infty} P_{\mathbb{R}}(n s) / n$. -/
theorem log_riemannZeta_eq_tsum_primeZeta {s : ℝ} (hs : 1 < s) :
    _root_.Real.log (riemannZeta (s : ℂ)).re =
      ∑' n : ℕ+, PaperLib.Real.primeZeta ((n : ℝ) * s) / (n : ℝ) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hexp := PaperLib.Complex.exp_tsum_primeZeta_div_eq_riemannZeta hsC
  have heq : (∑' n : ℕ+, PaperLib.Complex.primeZeta ((n : ℂ) * (s : ℂ)) / (n : ℂ)) =
      ((∑' n : ℕ+, PaperLib.Real.primeZeta ((n : ℝ) * s) / (n : ℝ) : ℝ) : ℂ) := by
    rw [_root_.Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [← _root_.Complex.ofReal_natCast, ← _root_.Complex.ofReal_mul,
      PaperLib.Complex.primeZeta_ofReal, ← _root_.Complex.ofReal_div]
  rw [heq, ← _root_.Complex.ofReal_exp] at hexp
  have hre : _root_.Real.exp (∑' n : ℕ+, PaperLib.Real.primeZeta ((n : ℝ) * s) / (n : ℝ)) =
      (riemannZeta (s : ℂ)).re := by
    have := congrArg _root_.Complex.re hexp
    simpa only [_root_.Complex.ofReal_re] using this
  rw [← hre, _root_.Real.log_exp]

end PaperLib.Real

namespace PaperLib.Complex

/-- The Möbius-inverted continuation of the prime zeta function on $\mathrm{Re}(s) > 0$,
defined using the principal complex logarithm:
$P_{\mathrm{cont}}(s) = \sum_{n=1}^{\infty} \frac{\mu(n)}{n} \log \zeta(ns)$. -/
noncomputable def primeZetaCont (s : ℂ) : ℂ :=
  ∑' n : ℕ+, (μ n : ℂ) / (n : ℂ) * _root_.Complex.log (riemannZeta ((n : ℂ) * s))

/-- Definitional unfolding lemma for `PaperLib.Complex.primeZetaCont`. -/
theorem primeZetaCont_def (s : ℂ) :
    primeZetaCont s =
      ∑' n : ℕ+, (μ n : ℂ) / (n : ℂ) * _root_.Complex.log (riemannZeta ((n : ℂ) * s)) := by
  rfl

/-- Summability of `PaperLib.Complex.primeZetaCont` everywhere in the right half-plane
$\mathrm{Re}(s) > 0$. -/
theorem summable_moebius_div_log_riemannZeta {s : ℂ} (hs : 0 < s.re) :
    Summable fun n : ℕ+ ↦
      (μ n : ℂ) / (n : ℂ) * _root_.Complex.log (riemannZeta ((n : ℂ) * s)) := by
  let N : ℕ := Nat.ceil (3 / s.re) + 1
  have hN1 : 1 ≤ N := by omega
  refine summable_pnat_of_tail hN1 ?_
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-s.re) := _root_.Real.rpow_nonneg zero_le_two _
  have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
    _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have hgeom : Summable fun m : ℕ ↦ 6 * ((2 : ℝ) ^ (-s.re)) ^ m :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left 6
  refine hgeom.of_norm_bounded fun m ↦ ?_
  have hmN_re : 3 ≤ (((⟨m + N, by omega⟩ : ℕ+) : ℂ) * s).re := by
    have hre : (((⟨m + N, by omega⟩ : ℕ+) : ℂ) * s).re = ((m + N : ℕ) : ℝ) * s.re := by
      simp
    rw [hre]
    have h1 : 3 / s.re ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (N : ℝ) ≤ (m + N : ℕ) := by exact_mod_cast Nat.le_add_left N m
    calc (3 : ℝ) = (3 / s.re) * s.re := by field_simp
      _ ≤ (m + N : ℕ) * s.re := by gcongr; linarith
  have hμ : ‖(μ (m + N) : ℂ) / ((m + N : ℕ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, _root_.Complex.norm_intCast, _root_.Complex.norm_natCast]
    have h1 : (|(μ (m + N) : ℝ)|) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m + N)
    have h2 : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + N)
    exact div_le_one_of_le₀ (h1.trans h2) (Nat.cast_nonneg _)
  have hlog := norm_log_riemannZeta_le hmN_re
  have hpow : (2 : ℝ) ^ (-(((⟨m + N, by omega⟩ : ℕ+) : ℂ) * s).re) ≤ ((2 : ℝ) ^ (-s.re)) ^ m := by
    have hre : -(((⟨m + N, by omega⟩ : ℕ+) : ℂ) * s).re =
        (-s.re) * ((m + N : ℕ) : ℝ) := by
      simp [mul_comm]
    rw [hre, _root_.Real.rpow_mul zero_le_two, _root_.Real.rpow_natCast]
    exact pow_le_pow_of_le_one hr_nn hr_lt.le (Nat.le_add_right m N)
  rw [norm_mul]
  calc ‖(μ (⟨m + N, by omega⟩ : ℕ+) : ℂ) / ((⟨m + N, by omega⟩ : ℕ+) : ℂ)‖ *
        ‖_root_.Complex.log (riemannZeta (((⟨m + N, by omega⟩ : ℕ+) : ℂ) * s))‖
    _ ≤ 1 * (6 * (2 : ℝ) ^ (-(((⟨m + N, by omega⟩ : ℕ+) : ℂ) * s).re)) :=
        mul_le_mul hμ hlog (norm_nonneg _) zero_le_one
    _ ≤ 6 * ((2 : ℝ) ^ (-s.re)) ^ m := by linarith

/-- Polar locus in the right half-plane $\mathrm{Re}(s) > 0$, consisting of points $s$ where
$n s = 1$ or $\zeta(n s) = 0$ for some squarefree $n \ge 1$. -/
def primeZetaPolarSet : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ ∃ n : ℕ+, μ n ≠ 0 ∧ ((n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0)}

/-- Definitional unfolding lemma for `PaperLib.Complex.primeZetaPolarSet`. -/
theorem primeZetaPolarSet_def :
    primeZetaPolarSet =
      {s : ℂ |
        0 < s.re ∧ ∃ n : ℕ+, μ n ≠ 0 ∧ ((n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0)} := by
  rfl

/-- Membership characterization for `PaperLib.Complex.primeZetaPolarSet`. -/
theorem mem_primeZetaPolarSet_iff {s : ℂ} :
    s ∈ primeZetaPolarSet ↔
      0 < s.re ∧ ∃ n : ℕ+, μ n ≠ 0 ∧ ((n : ℂ) * s = 1 ∨ riemannZeta ((n : ℂ) * s) = 0) :=
  Iff.rfl

/-- Points in the closed left half-plane $\mathrm{Re}(s) \le 0$ do not lie in
`PaperLib.Complex.primeZetaPolarSet`. -/
theorem notMem_primeZetaPolarSet_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    s ∉ primeZetaPolarSet :=
  fun h ↦ (not_lt.mpr hs) h.1

/-- The origin `0` does not lie in `PaperLib.Complex.primeZetaPolarSet`. -/
@[simp]
theorem zero_notMem_primeZetaPolarSet : (0 : ℂ) ∉ primeZetaPolarSet :=
  notMem_primeZetaPolarSet_of_re_nonpos (by simp)

/-- The pole `1` of $\zeta$ lies in `PaperLib.Complex.primeZetaPolarSet`. -/
@[simp]
theorem one_mem_primeZetaPolarSet : (1 : ℂ) ∈ primeZetaPolarSet :=
  ⟨by simp, 1, by simp, Or.inl (by simp)⟩

end PaperLib.Complex

namespace PaperLib.Real

/-- Real Möbius-inverted continuation of the prime zeta function on $(0, \infty)$:
$P_{\mathrm{cont},\mathbb{R}}(s) = \sum_{n=1}^{\infty} \frac{\mu(n)}{n} \log |\zeta(n s)|$. -/
noncomputable def primeZetaCont (s : ℝ) : ℝ :=
  ∑' n : ℕ+, (μ n : ℝ) / (n : ℝ) * _root_.Real.log |(riemannZeta ((n : ℝ) * s)).re|

/-- Definitional unfolding lemma for `PaperLib.Real.primeZetaCont`. -/
theorem primeZetaCont_def (s : ℝ) :
    primeZetaCont s =
      ∑' n : ℕ+, (μ n : ℝ) / (n : ℝ) * _root_.Real.log |(riemannZeta ((n : ℝ) * s)).re| := by
  rfl

/-- Summability of `PaperLib.Real.primeZetaCont` for all $s > 0$. -/
theorem summable_moebius_div_log_riemannZeta {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℕ+ ↦
      (μ n : ℝ) / (n : ℝ) * _root_.Real.log |(riemannZeta ((n : ℝ) * s)).re| := by
  let N : ℕ := Nat.ceil (3 / s) + 1
  have hN1 : 1 ≤ N := by omega
  refine summable_pnat_of_tail hN1 ?_
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-s) := _root_.Real.rpow_nonneg zero_le_two _
  have hr_lt : (2 : ℝ) ^ (-s) < 1 :=
    _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have hgeom : Summable fun m : ℕ ↦ 8 * ((2 : ℝ) ^ (-s)) ^ m :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left 8
  refine hgeom.of_norm_bounded fun m ↦ ?_
  have hmN3 : 3 ≤ ((m + N : ℕ) : ℝ) * s := by
    have h1 : 3 / s ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (N : ℝ) ≤ (m + N : ℕ) := by exact_mod_cast Nat.le_add_left N m
    calc (3 : ℝ) = (3 / s) * s := by field_simp
      _ ≤ (m + N : ℕ) * s := by gcongr; linarith
  have hμ : |(μ (m + N) : ℝ) / ((m + N : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_div]
    have h1 : (|(μ (m + N) : ℝ)|) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m + N)
    have h2 : (1 : ℝ) ≤ |((m + N : ℕ) : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : 1 ≤ m + N)
    exact div_le_one_of_le₀ (h1.trans h2) (abs_nonneg _)
  have hlog := abs_log_riemannZeta_re_le hmN3
  have hpow : (2 : ℝ) ^ (-(((m + N : ℕ) : ℝ) * s)) ≤ ((2 : ℝ) ^ (-s)) ^ m := by
    have hre : -(((m + N : ℕ) : ℝ) * s) = (-s) * ((m + N : ℕ) : ℝ) := by ring
    rw [hre, _root_.Real.rpow_mul zero_le_two, _root_.Real.rpow_natCast]
    exact pow_le_pow_of_le_one hr_nn hr_lt.le (Nat.le_add_right m N)
  rw [_root_.Real.norm_eq_abs, abs_mul, PNat.mk_coe, ← _root_.Complex.ofReal_mul]
  calc |(μ (m + N) : ℝ) / ((m + N : ℕ) : ℝ)| *
        |_root_.Real.log (|(riemannZeta ((((m + N : ℕ) : ℝ) * s : ℝ) : ℂ)).re|)|
    _ ≤ 1 * (8 * (2 : ℝ) ^ (-(((m + N : ℕ) : ℝ) * s))) :=
        mul_le_mul hμ hlog (abs_nonneg _) zero_le_one
    _ ≤ 8 * ((2 : ℝ) ^ (-s)) ^ m := by linarith

end PaperLib.Real

namespace PaperLib.Complex

private lemma norm_primeZeta_le_real {w : ℂ} (hw : 1 < w.re) :
    ‖primeZeta w‖ ≤ PaperLib.Real.primeZeta w.re := by
  rw [primeZeta_def, PaperLib.Real.primeZeta_def]
  have hsum := summable_prime_cpow_neg_iff.mpr hw
  calc ‖∑' p : Nat.Primes, (p : ℂ) ^ (-w)‖
    _ ≤ ∑' p : Nat.Primes, ‖(p : ℂ) ^ (-w)‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' p : Nat.Primes, (p : ℝ) ^ (-w.re) := by
        refine tsum_congr fun p ↦ ?_
        have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
        rw [← _root_.Complex.ofReal_natCast, _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp,
          _root_.Complex.neg_re]

private lemma norm_primeZeta_mul_le {s : ℂ} (hs : 1 < s.re) (k : ℕ+) :
    ‖primeZeta ((k : ℂ) * s)‖ ≤
      ((2 : ℝ) ^ (-s.re)) ^ ((k : ℕ) - 1) * PaperLib.Real.primeZeta s.re := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
  have hks : 1 < ((k : ℂ) * s).re := by
    have : ((k : ℂ) * s).re = (k : ℝ) * s.re := by simp
    rw [this]; nlinarith
  refine (norm_primeZeta_le_real hks).trans ?_
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hkre : ((k : ℂ) * s).re = (k : ℝ) * s.re := by simp
  rw [hkre, PaperLib.Real.primeZeta_def, PaperLib.Real.primeZeta_def, ← tsum_mul_left]
  have hsum_lhs : Summable fun p : Nat.Primes ↦ (p : ℝ) ^ (-((k : ℝ) * s.re)) :=
    PaperLib.Real.summable_prime_rpow_neg_iff.mpr (by nlinarith)
  have hsum_rhs : Summable fun p : Nat.Primes ↦
      ((2 : ℝ) ^ (-s.re)) ^ ((k : ℕ) - 1) * (p : ℝ) ^ (-s.re) :=
    (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hs).mul_left _
  refine hsum_lhs.tsum_le_tsum (fun p ↦ ?_) hsum_rhs
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hk_eq : (k : ℝ) = (((k : ℕ) - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel k.pos).symm
  have hexp : -((k : ℝ) * s.re) = (-s.re) * (((k : ℕ) - 1 : ℕ) : ℝ) + (-s.re) := by
    rw [hk_eq]; ring
  rw [hexp, _root_.Real.rpow_add hp_pos, _root_.Real.rpow_mul hp_pos.le,
    _root_.Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (_root_.Real.rpow_nonneg hp_pos.le _)
  exact pow_le_pow_left₀ (_root_.Real.rpow_nonneg hp_pos.le _)
    (_root_.Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le)) _

private lemma tsum_moebius_div_tsum_primeZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, (μ n : ℂ) / (n : ℂ) *
      ∑' m : ℕ+, primeZeta ((m : ℂ) * ((n : ℂ) * s)) / (m : ℂ)) = primeZeta s := by
  let r : ℝ := (2 : ℝ) ^ (-s.re)
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hr_nn : 0 ≤ r := _root_.Real.rpow_nonneg zero_le_two _
  have hr_lt : r < 1 := _root_.Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  let g : ℕ+ × ℕ+ → ℂ := fun p ↦
    (μ p.1 : ℂ) * primeZeta (((p.1 * p.2 : ℕ+) : ℂ) * s) / (((p.1 * p.2 : ℕ+) : ℂ))
  have hg_norm : ∀ n m : ℕ+,
      ‖g (n, m)‖ ≤ PaperLib.Real.primeZeta s.re * (r ^ ((n : ℕ) - 1) * r ^ ((m : ℕ) - 1)) := by
    intro n m
    dsimp [g]
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have hnm1 : (1 : ℝ) ≤ (((n * m : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (n * m).pos
    have hbd := norm_primeZeta_mul_le hs (n * m)
    have hexp_le : (n : ℕ) - 1 + ((m : ℕ) - 1) ≤ ((n * m : ℕ+) : ℕ) - 1 := by
      rw [PNat.mul_coe]
      have hn1 : 1 ≤ (n : ℕ) := n.pos
      have hm1 : 1 ≤ (m : ℕ) := m.pos
      have hmul1 : 1 ≤ (n : ℕ) * (m : ℕ) := Nat.mul_pos hn1 hm1
      zify [hn1, hm1, hmul1]
      nlinarith
    have hr_le : r ^ (((n * m : ℕ+) : ℕ) - 1) ≤ r ^ ((n : ℕ) - 1) * r ^ ((m : ℕ) - 1) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hr_nn hr_lt.le hexp_le
    rw [norm_div, norm_mul, _root_.Complex.norm_intCast, _root_.Complex.norm_natCast]
    have hnum : |(μ n : ℝ)| * ‖primeZeta (((n * m : ℕ+) : ℂ) * s)‖ ≤
        1 * (r ^ (((n * m : ℕ+) : ℕ) - 1) * PaperLib.Real.primeZeta s.re) :=
      mul_le_mul hμ hbd (norm_nonneg _) zero_le_one
    have hdiv :
        |(μ n : ℝ)| * ‖primeZeta (((n * m : ℕ+) : ℂ) * s)‖ / (((n * m : ℕ+) : ℕ) : ℝ) ≤
          1 * (r ^ (((n * m : ℕ+) : ℕ) - 1) * PaperLib.Real.primeZeta s.re) / 1 :=
      div_le_div₀ (mul_nonneg zero_le_one
        (mul_nonneg (pow_nonneg hr_nn _) (PaperLib.Real.primeZeta_nonneg s.re)))
        hnum zero_lt_one hnm1
    calc |(μ n : ℝ)| * ‖primeZeta (((n * m : ℕ+) : ℂ) * s)‖ / (((n * m : ℕ+) : ℕ) : ℝ)
      _ ≤ 1 * (r ^ (((n * m : ℕ+) : ℕ) - 1) * PaperLib.Real.primeZeta s.re) / 1 := hdiv
      _ = PaperLib.Real.primeZeta s.re * r ^ (((n * m : ℕ+) : ℕ) - 1) := by ring
      _ ≤ PaperLib.Real.primeZeta s.re * (r ^ ((n : ℕ) - 1) * r ^ ((m : ℕ) - 1)) :=
          mul_le_mul_of_nonneg_left hr_le (PaperLib.Real.primeZeta_nonneg s.re)
  have hr_sum : Summable fun n : ℕ+ ↦ r ^ ((n : ℕ) - 1) := by
    refine Equiv.pnatEquivNat.symm.summable_iff.mp ?_
    refine (summable_geometric_of_lt_one hr_nn hr_lt).congr fun m ↦ ?_
    simp [Equiv.pnatEquivNat]
  have hprod_sum : Summable fun p : ℕ+ × ℕ+ ↦
      PaperLib.Real.primeZeta s.re * (r ^ ((p.1 : ℕ) - 1) * r ^ ((p.2 : ℕ) - 1)) :=
    (hr_sum.mul_of_nonneg hr_sum (fun _ ↦ pow_nonneg hr_nn _)
      (fun _ ↦ pow_nonneg hr_nn _)).mul_left _
  have hg_sum : Summable g := hprod_sum.of_norm_bounded fun ⟨n, m⟩ ↦ hg_norm n m
  have hinner : ∀ n : ℕ+,
      ∑' m : ℕ+, g (n, m) =
        (μ n : ℂ) / (n : ℂ) * ∑' m : ℕ+, primeZeta ((m : ℂ) * ((n : ℂ) * s)) / (m : ℂ) := by
    intro n
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp [g]
    simp only [Nat.cast_mul]
    rw [show ((n : ℂ) * (m : ℂ)) * s = (m : ℂ) * ((n : ℂ) * s) by ring]
    ring
  have hlhs : (∑' n : ℕ+, (μ n : ℂ) / (n : ℂ) *
      ∑' m : ℕ+, primeZeta ((m : ℂ) * ((n : ℂ) * s)) / (m : ℂ)) = ∑' p : ℕ+ × ℕ+, g p := by
    simp_rw [← hinner]
    exact (hg_sum.tsum_prod' fun n ↦ hg_sum.prod_factor n).symm
  rw [hlhs]
  let f : ℕ+ → ℂ := fun N ↦ if N = 1 then primeZeta s else 0
  have hfib := pnat_mul_fiber_card_sum (f := f) hg_sum fun N ↦ ?_
  · rw [hfib]
    exact (hasSum_ite_eq (1 : ℕ+) (primeZeta s)).tsum_eq
  · have heq : (fun d : (N : ℕ).divisors ↦
        g (⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
           ⟨(N : ℕ) / d.1, Nat.div_pos (Nat.le_of_dvd N.pos (Nat.dvd_of_mem_divisors d.2))
             (Nat.pos_of_mem_divisors d.2)⟩)) =
        fun d : (N : ℕ).divisors ↦ (μ d.1 : ℂ) * (primeZeta ((N : ℂ) * s) / (N : ℂ)) := by
      ext d
      dsimp [g]
      have hmul_val : (d : ℕ) * ((N : ℕ) / (d : ℕ)) = (N : ℕ) :=
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)
      rw [hmul_val]
      ring
    rw [heq]
    have hsum_d : (∑ d : (N : ℕ).divisors,
        (μ d.1 : ℂ) * (primeZeta ((N : ℂ) * s) / (N : ℂ))) = f N := by
      simp only [Finset.univ_eq_attach, Finset.sum_attach (N : ℕ).divisors
        (fun d ↦ (μ d : ℂ) * (primeZeta ((N : ℂ) * s) / (N : ℂ)))]
      rw [← Finset.sum_mul, sum_moebius_divisors_complex]
      by_cases hN : N = 1
      · subst hN; simp [f]
      · have hN' : (N : ℕ) ≠ 1 := fun h ↦ hN (PNat.eq h)
        simp [f, hN, hN']
    rw [← hsum_d]
    exact hasSum_fintype _

private lemma norm_tsum_primeZeta_div_nat_le {s : ℂ} (hs : 1 < s.re) :
    ‖∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ)‖ ≤
      _root_.Real.log (riemannZeta (s.re : ℂ)).re := by
  have hs_real : 1 < s.re := hs
  have hsum_c : Summable fun m : ℕ+ ↦ primeZeta ((m : ℂ) * s) / (m : ℂ) :=
    summable_primeZeta_div_nat hs
  have hsum_r : Summable fun m : ℕ+ ↦ PaperLib.Real.primeZeta ((m : ℝ) * s.re) / (m : ℝ) :=
    PaperLib.Real.summable_primeZeta_div_nat hs_real
  calc ‖∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ)‖
    _ ≤ ∑' m : ℕ+, ‖primeZeta ((m : ℂ) * s) / (m : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum_c.norm
    _ ≤ ∑' m : ℕ+, PaperLib.Real.primeZeta ((m : ℝ) * s.re) / (m : ℝ) := by
        refine hsum_c.norm.tsum_le_tsum (fun m ↦ ?_) hsum_r
        rw [norm_div, _root_.Complex.norm_natCast]
        have hm1 : 1 < ((m : ℂ) * s).re := by
          have : ((m : ℂ) * s).re = (m : ℝ) * s.re := by simp
          rw [this]
          have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
          nlinarith
        have hle := norm_primeZeta_le_real hm1
        have hre : ((m : ℂ) * s).re = (m : ℝ) * s.re := by simp
        rw [hre] at hle
        exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    _ = _root_.Real.log (riemannZeta (s.re : ℂ)).re :=
        (PaperLib.Real.log_riemannZeta_eq_tsum_primeZeta hs_real).symm

private lemma log_riemannZeta_eq_tsum_of_two_le_re {w : ℂ} (hw : 2 ≤ w.re) :
    _root_.Complex.log (riemannZeta w) = ∑' m : ℕ+, primeZeta ((m : ℂ) * w) / (m : ℂ) := by
  have hw1 : 1 < w.re := by linarith
  have hexp := exp_tsum_primeZeta_div_eq_riemannZeta hw1
  have hnorm_sub := norm_riemannZeta_sub_one_le (w := (w.re : ℂ)) (by simpa using hw)
  have h2_le : (riemannZeta (w.re : ℂ)).re ≤ 2 := by
    have hre_sub : |(riemannZeta (w.re : ℂ)).re - 1| ≤ 4 * (2 : ℝ) ^ (-w.re) := by
      have := _root_.Complex.abs_re_le_norm (riemannZeta (w.re : ℂ) - 1)
      simp only [_root_.Complex.sub_re, _root_.Complex.one_re,
        _root_.Complex.ofReal_re] at this hnorm_sub
      linarith
    have hpow : 4 * (2 : ℝ) ^ (-w.re) ≤ 1 := by
      have : (2 : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
        _root_.Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      linarith [show (4 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ)) = 1 by norm_num]
    linarith [(abs_le.mp hre_sub).2]
  have hpos_ζ : 0 < (riemannZeta (w.re : ℂ)).re :=
    riemannZeta_re_pos_of_one_lt hw1
  have hlog2 : _root_.Real.log 2 < 1 := by
    rw [_root_.Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [_root_.Real.exp_one_gt_d9]
  have hnorm_lt : ‖∑' m : ℕ+, primeZeta ((m : ℂ) * w) / (m : ℂ)‖ < _root_.Real.pi := by
    calc ‖∑' m : ℕ+, primeZeta ((m : ℂ) * w) / (m : ℂ)‖
      _ ≤ _root_.Real.log (riemannZeta (w.re : ℂ)).re := norm_tsum_primeZeta_div_nat_le hw1
      _ ≤ _root_.Real.log 2 := _root_.Real.log_le_log hpos_ζ h2_le
      _ < 1 := hlog2
      _ < _root_.Real.pi := by linarith [_root_.Real.pi_gt_three]
  have him : |(∑' m : ℕ+, primeZeta ((m : ℂ) * w) / (m : ℂ)).im| < _root_.Real.pi :=
    (_root_.Complex.abs_im_le_norm _).trans_lt hnorm_lt
  rw [← hexp]
  exact _root_.Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le

private lemma primeZetaCont_sub_primeZeta {s : ℂ} (hs : 1 < s.re) :
    primeZetaCont s - primeZeta s =
      _root_.Complex.log (riemannZeta s) - ∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hsum1 := summable_moebius_div_log_riemannZeta hs_pos
  have hsum2 : Summable fun n : ℕ+ ↦
      (μ n : ℂ) / (n : ℂ) * ∑' m : ℕ+, primeZeta ((m : ℂ) * ((n : ℂ) * s)) / (m : ℂ) := by
    refine hsum1.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (1 : ℕ+)).subset fun n hn ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hn2 : 2 ≤ (n : ℕ) := by
      have := n.pos
      have : (n : ℕ) ≠ 1 := fun h ↦ hne (PNat.eq h)
      omega
    have hns : 2 ≤ ((n : ℂ) * s).re := by
      have : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
      rw [this]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    exact hn (by simp [log_riemannZeta_eq_tsum_of_two_le_re hns])
  have hdiff : primeZetaCont s - primeZeta s =
      ∑' n : ℕ+, ((μ n : ℂ) / (n : ℂ) * _root_.Complex.log (riemannZeta ((n : ℂ) * s)) -
        (μ n : ℂ) / (n : ℂ) * ∑' m : ℕ+, primeZeta ((m : ℂ) * ((n : ℂ) * s)) / (m : ℂ)) := by
    rw [primeZetaCont_def, ← tsum_moebius_div_tsum_primeZeta hs, hsum1.tsum_sub hsum2]
  rw [hdiff]
  refine (tsum_eq_single (1 : ℕ+) fun n hn ↦ ?_).trans ?_
  · have hn2 : 2 ≤ (n : ℕ) := by
      have := n.pos
      have : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.eq h)
      omega
    have hns : 2 ≤ ((n : ℂ) * s).re := by
      have : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
      rw [this]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    rw [log_riemannZeta_eq_tsum_of_two_le_re hns, sub_self]
  · simp

/-- Exponential agreement of `PaperLib.Complex.primeZetaCont` and `PaperLib.Complex.primeZeta` on
the entire half-plane $\mathrm{Re}(s) > 1$ (independent of branch cuts of the complex
logarithm). -/
theorem exp_primeZetaCont_eq_exp_primeZeta {s : ℂ} (hs : 1 < s.re) :
    _root_.Complex.exp (primeZetaCont s) = _root_.Complex.exp (primeZeta s) := by
  have hsub := primeZetaCont_sub_primeZeta hs
  have hcont : primeZetaCont s =
      primeZeta s + (_root_.Complex.log (riemannZeta s) -
        ∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ)) := by
    linear_combination hsub
  rw [hcont, _root_.Complex.exp_add, _root_.Complex.exp_sub,
    _root_.Complex.exp_log (riemannZeta_ne_zero_of_one_lt_re hs),
    exp_tsum_primeZeta_div_eq_riemannZeta hs,
    div_self (riemannZeta_ne_zero_of_one_lt_re hs), mul_one]

/-- Glaisher–Fröberg Möbius inversion formula on $\mathrm{Re}(s) > 1$ whenever the continuous
log-zeta series stays inside the principal-argument strip $(-\pi, \pi]$. -/
theorem primeZeta_eq_tsum_moebius_log_riemannZeta_of_im_mem_Ioc {s : ℂ} (hs : 1 < s.re)
    (him : (∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ)).im ∈
      Set.Ioc (-_root_.Real.pi) _root_.Real.pi) :
    primeZeta s = primeZetaCont s := by
  have hsub := primeZetaCont_sub_primeZeta hs
  have hlog : _root_.Complex.log (riemannZeta s) =
      ∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ) := by
    rw [← exp_tsum_primeZeta_div_eq_riemannZeta hs]
    exact _root_.Complex.log_exp him.1 him.2
  rw [hlog, sub_self] at hsub
  linear_combination -hsub

private lemma log_riemannZeta_ofReal_re_lt_pi {x : ℝ} (hx : (5 / 4 : ℝ) ≤ x) :
    _root_.Real.log (riemannZeta (x : ℂ)).re < _root_.Real.pi := by
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < (x : ℂ).re := by simpa using zero_lt_one.trans hx1
  have hx_ne1 : (x : ℂ) ≠ 1 := by
    intro h
    have := congrArg _root_.Complex.re h
    simp only [_root_.Complex.ofReal_re, _root_.Complex.one_re] at this
    linarith
  have hζ_norm := ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos hx_pos hx_ne1
  have hre_le : (riemannZeta (x : ℂ)).re ≤ 6 := by
    have h1 : (riemannZeta (x : ℂ)).re ≤ ‖riemannZeta (x : ℂ)‖ :=
      (_root_.Complex.abs_re_le_norm _).trans' (le_abs_self _)
    have hnorm_x : ‖(x : ℂ)‖ = x := by
      rw [_root_.Complex.norm_real, _root_.Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hx1)]
    have hnorm_x1 : ‖(x : ℂ) - 1‖ = x - 1 := by
      rw [← _root_.Complex.ofReal_one, ← _root_.Complex.ofReal_sub, _root_.Complex.norm_real,
        _root_.Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx1)]
    rw [hnorm_x, hnorm_x1, _root_.Complex.ofReal_re,
      div_self (zero_lt_one.trans hx1).ne'] at hζ_norm
    have hinv : (x - 1)⁻¹ ≤ 4 :=
      inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 4) (by linarith)
    linarith
  have hpos_ζ : 0 < (riemannZeta (x : ℂ)).re := riemannZeta_re_pos_of_one_lt hx1
  have hexp6 : (6 : ℝ) < _root_.Real.exp _root_.Real.pi := by
    have he3 : (6 : ℝ) < (_root_.Real.exp 1) ^ (3 : ℕ) := by
      have : (6 : ℝ) < (2.7182818283 : ℝ) ^ (3 : ℕ) := by norm_num
      exact this.trans (pow_lt_pow_left₀ _root_.Real.exp_one_gt_d9 (by positivity) (by norm_num))
    rw [← _root_.Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at he3
    exact he3.trans (_root_.Real.exp_lt_exp.mpr (by linarith [_root_.Real.pi_gt_three]))
  calc _root_.Real.log (riemannZeta (x : ℂ)).re
    _ ≤ _root_.Real.log 6 := _root_.Real.log_le_log hpos_ζ hre_le
    _ < _root_.Real.pi := (_root_.Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp6

/-- Glaisher–Fröberg Möbius inversion formula on the half-plane $\mathrm{Re}(s) \ge 5/4$:
$P(s) = \sum_{n=1}^{\infty} \frac{\mu(n)}{n} \log \zeta(n s)$. -/
theorem primeZeta_eq_tsum_moebius_log_riemannZeta {s : ℂ} (hs : (5 / 4 : ℝ) ≤ s.re) :
    primeZeta s = primeZetaCont s := by
  have hs1 : 1 < s.re := by linarith
  refine primeZeta_eq_tsum_moebius_log_riemannZeta_of_im_mem_Ioc hs1 ?_
  have hnorm_lt : ‖∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ)‖ < _root_.Real.pi :=
    (norm_tsum_primeZeta_div_nat_le hs1).trans_lt (log_riemannZeta_ofReal_re_lt_pi hs)
  have him : |(∑' m : ℕ+, primeZeta ((m : ℂ) * s) / (m : ℂ)).im| < _root_.Real.pi :=
    (_root_.Complex.abs_im_le_norm _).trans_lt hnorm_lt
  exact ⟨(abs_lt.mp him).1, (abs_lt.mp him).2.le⟩

/-- Exponential-product formula for `PaperLib.Complex.primeZetaCont` away from
`PaperLib.Complex.primeZetaPolarSet`:
$\exp(P_{\mathrm{cont}}(s)) = \prod_{n=1}^{\infty} \zeta(ns)^{\mu(n)/n}$. -/
theorem exp_primeZetaCont_eq_tprod {s : ℂ} (hs : 0 < s.re) (hpol : s ∉ primeZetaPolarSet) :
    _root_.Complex.exp (primeZetaCont s) =
      ∏' n : ℕ+, riemannZeta ((n : ℂ) * s) ^ ((μ n : ℂ) / (n : ℂ)) := by
  have hprod := (summable_moebius_div_log_riemannZeta hs).hasSum.cexp
  rw [primeZetaCont_def, ← hprod.tprod_eq]
  refine tprod_congr fun n ↦ ?_
  rw [Function.comp_apply]
  by_cases hμ : μ n = 0
  · simp [hμ]
  · have hne : riemannZeta ((n : ℂ) * s) ≠ 0 := by
      intro h0
      exact hpol ⟨hs, n, hμ, Or.inr h0⟩
    rw [_root_.Complex.cpow_def_of_ne_zero hne, mul_comm]

/-- Möbius-inverted Euler product for $\exp(P(s))$ on $\mathrm{Re}(s) > 1$:
$\exp(P(s)) = \prod_{n=1}^{\infty} \zeta(n s)^{\mu(n)/n}$. -/
theorem exp_primeZeta_eq_tprod {s : ℂ} (hs : 1 < s.re) :
    _root_.Complex.exp (primeZeta s) =
      ∏' n : ℕ+, riemannZeta ((n : ℂ) * s) ^ ((μ n : ℂ) / (n : ℂ)) := by
  have hpol : s ∉ primeZetaPolarSet := by
    rintro ⟨_, n, _, h⟩
    have hns : 1 < ((n : ℂ) * s).re := by
      have : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
      rw [this]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
      nlinarith
    rcases h with h1 | h0
    · have := congrArg _root_.Complex.re h1
      simp only [_root_.Complex.one_re] at this
      linarith
    · exact riemannZeta_ne_zero_of_one_lt_re hns h0
  rw [← exp_primeZetaCont_eq_exp_primeZeta hs,
    exp_primeZetaCont_eq_tprod (zero_lt_one.trans hs) hpol]

/-- Logarithmic product representation of `PaperLib.Complex.primeZeta` on $\mathrm{Re}(s) \ge 5/4$:
$P(s) = \log\bigl(\prod_{n=1}^{\infty} \zeta(n s)^{\mu(n)/n}\bigr)$. -/
theorem primeZeta_eq_log_tprod_riemannZeta {s : ℂ} (hs : (5 / 4 : ℝ) ≤ s.re) :
    primeZeta s =
      _root_.Complex.log (∏' n : ℕ+, riemannZeta ((n : ℂ) * s) ^ ((μ n : ℂ) / (n : ℂ))) := by
  have hs1 : 1 < s.re := by linarith
  rw [← exp_primeZeta_eq_tprod hs1]
  have hnorm_lt : ‖primeZeta s‖ < _root_.Real.pi := by
    calc ‖primeZeta s‖
      _ ≤ PaperLib.Real.primeZeta s.re := norm_primeZeta_le_real hs1
      _ ≤ _root_.Real.log (riemannZeta (s.re : ℂ)).re := by
          have hlog_eq := PaperLib.Real.log_riemannZeta_eq_tsum_primeZeta hs1
          have hsum_r := PaperLib.Real.summable_primeZeta_div_nat hs1
          rw [hlog_eq]
          have hterm1 : PaperLib.Real.primeZeta s.re =
              (fun n : ℕ+ ↦ PaperLib.Real.primeZeta ((n : ℝ) * s.re) / (n : ℝ)) 1 := by simp
          rw [hterm1]
          exact hsum_r.le_tsum 1 fun n _ ↦
            div_nonneg (PaperLib.Real.primeZeta_nonneg _) (Nat.cast_nonneg _)
      _ < _root_.Real.pi := log_riemannZeta_ofReal_re_lt_pi hs
  have hhim : |(primeZeta s).im| < _root_.Real.pi :=
    (_root_.Complex.abs_im_le_norm _).trans_lt hnorm_lt
  exact (_root_.Complex.log_exp (abs_lt.mp hhim).1 (abs_lt.mp hhim).2.le).symm

end PaperLib.Complex

namespace PaperLib.Real

/-- Real Glaisher–Fröberg Möbius inversion identity for all $s > 1$:
$P_{\mathbb{R}}(s) = P_{\mathrm{cont},\mathbb{R}}(s) =
\sum_{n=1}^{\infty} \frac{\mu(n)}{n} \log |\zeta(n s)| =
\sum_{n=1}^{\infty} \frac{\mu(n)}{n} \log \zeta(n s)$. -/
theorem primeZeta_eq_primeZetaCont {s : ℝ} (hs : 1 < s) :
    PaperLib.Real.primeZeta s = PaperLib.Real.primeZetaCont s := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hsum := PaperLib.Complex.tsum_moebius_div_tsum_primeZeta hsC
  have hpos : ∀ n : ℕ+, 0 < (riemannZeta ((n : ℝ) * s : ℂ)).re := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    simpa [_root_.Complex.ofReal_mul] using
      riemannZeta_re_pos_of_one_lt (by nlinarith : 1 < (n : ℝ) * s)
  have hterm : ∀ n : ℕ+,
      (μ n : ℂ) / (n : ℂ) *
          ∑' m : ℕ+, PaperLib.Complex.primeZeta ((m : ℂ) * ((n : ℂ) * (s : ℂ))) / (m : ℂ) =
        (((μ n : ℝ) / (n : ℝ) * _root_.Real.log |(riemannZeta ((n : ℝ) * s)).re| : ℝ) : ℂ) := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hns : 1 < (n : ℝ) * s := by nlinarith
    have hlog := PaperLib.Real.log_riemannZeta_eq_tsum_primeZeta hns
    have hinner :
        (∑' m : ℕ+, PaperLib.Complex.primeZeta ((m : ℂ) * ((n : ℂ) * (s : ℂ))) / (m : ℂ)) =
          ((∑' m : ℕ+, PaperLib.Real.primeZeta ((m : ℝ) * ((n : ℝ) * s)) /
            (m : ℝ) : ℝ) : ℂ) := by
      rw [_root_.Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      rw [← _root_.Complex.ofReal_natCast, ← _root_.Complex.ofReal_natCast,
        ← _root_.Complex.ofReal_mul, ← _root_.Complex.ofReal_mul,
        PaperLib.Complex.primeZeta_ofReal, ← _root_.Complex.ofReal_div]
    rw [hinner, ← hlog, abs_of_pos (by simpa [_root_.Complex.ofReal_mul] using hpos n)]
    push_cast
    rfl
  have hcont :
      ((PaperLib.Real.primeZetaCont s : ℝ) : ℂ) = PaperLib.Complex.primeZeta (s : ℂ) := by
    rw [PaperLib.Real.primeZetaCont_def, _root_.Complex.ofReal_tsum]
    calc (∑' n : ℕ+, (((μ n : ℝ) / (n : ℝ) *
            _root_.Real.log |(riemannZeta ((n : ℝ) * s)).re| : ℝ) : ℂ))
      _ = ∑' n : ℕ+, (μ n : ℂ) / (n : ℂ) *
            ∑' m : ℕ+, PaperLib.Complex.primeZeta ((m : ℂ) * ((n : ℂ) * (s : ℂ))) / (m : ℂ) := by
          refine tsum_congr fun n ↦ (hterm n).symm
      _ = PaperLib.Complex.primeZeta (s : ℂ) := hsum
  rw [PaperLib.Complex.primeZeta_ofReal] at hcont
  exact (_root_.Complex.ofReal_injective hcont).symm

/-- Real Möbius-inverted Euler product for $\exp(P_{\mathbb{R}}(s))$ for all $s > 1$:
$\exp(P_{\mathbb{R}}(s)) = \prod_{n=1}^{\infty} \zeta(n s)^{\mu(n)/n}$. -/
theorem exp_primeZeta_eq_tprod {s : ℝ} (hs : 1 < s) :
    _root_.Real.exp (PaperLib.Real.primeZeta s) =
      ∏' n : ℕ+, (riemannZeta ((n : ℝ) * s : ℂ)).re ^ ((μ n : ℝ) / (n : ℝ)) := by
  rw [PaperLib.Real.primeZeta_eq_primeZetaCont hs, PaperLib.Real.primeZetaCont_def]
  have hprod :=
    (PaperLib.Real.summable_moebius_div_log_riemannZeta (zero_lt_one.trans hs)).hasSum.rexp
  rw [← hprod.tprod_eq]
  refine tprod_congr fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hns : 1 < (n : ℝ) * s := by nlinarith
  have hpos : 0 < (riemannZeta ((n : ℝ) * s : ℂ)).re := by
    simpa [_root_.Complex.ofReal_mul] using riemannZeta_re_pos_of_one_lt hns
  rw [Function.comp_apply, abs_of_pos (by simpa [_root_.Complex.ofReal_mul] using hpos),
    _root_.Real.rpow_def_of_pos hpos, mul_comm]

end PaperLib.Real
