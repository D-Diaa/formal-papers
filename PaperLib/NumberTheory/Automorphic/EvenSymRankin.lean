module

public import PaperLib.NumberTheory.Automorphic.EvenSymLocal
public import PaperLib.NumberTheory.Automorphic.SL3Maass.UnitaryKimSarnak

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.LFunctions.Data.Growth
import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
import TauCeti.NumberTheory.LSeries.EulerProduct
import TauCeti.NumberTheory.LSeries.WienerIkehara.Chebyshev

/-!
# Even-Adjoint Rankin–Selberg $L$-Functions for Self-Dual $\mathrm{SL}_3(\mathbb{Z})$ Maass Forms

This module develops the unconditional analytic transfer theorems (Kim–Sarnak $p^{1/4}$ Satake
extraction, abstract Mertens first theorem from convolution and Landau's asymptotic, Chebyshev
linear upper bound via Wiener–Ikehara, and Selberg orthogonality $\sum_{p \le x}
(\mathrm{Re}\,\lambda_\phi(p, 1))^2 / p = \log\log x + O(1)$), the unconditional Riemann-zeta
base-case verification at $(k, k', q, \chi) = (0, 0, 1, 1)$, and hypothesis-sharpness
counterexamples for the even-adjoint Rankin–Selberg family $\mathrm{Ad}^{2k}(f) \times
(\mathrm{Ad}^{2k'}(f) \otimes \chi)$ ($k, k' \in \mathrm{Fin}\,3$).

It registers the single canonical automorphic Rankin–Selberg pillar
`PaperLib.AutomorphicForm.sl3MaassCuspForm_evenSymRankinSelberg`, from which both
`PaperLib.AutomorphicForm.sl3MaassCuspForm_kimSarnak_and_quadTwist_lFunction` and
`PaperLib.AutomorphicForm.liuWangYe_sl3_prime_sq_sum` follow in `TwistedMoment.lean`.

## Main results

- **Unconditional extraction and transfer theorems (standard Lean axioms)**:
  `norm_satake_le_rpow_quarter_of_hasAverageCoefficientGrowth`,
  `satisfiesUnitaryKimSarnakAt_of_satake_quarter`, `mertens_first_of_convolution_and_landau`,
  `chebyshev_linear_of_rankinSelberg_card`, `prime_sq_sum_log_log_of_evenSymRankinSelberg`.
- **Base-case witness and sharpness counterexamples (standard Lean axioms)**:
  `evenSymRankinCard_zero_zero_one_props`, `not_evenSymRankinSelberg_of_unit`,
  `not_evenSymSatake_of_nonreal_coeff`.
- **Canonical Rankin–Selberg megatheorem**: `sl3MaassCuspForm_evenSymRankinSelberg`.

## References

- S. S. Gelbart and H. Jacquet, *A relation between automorphic representations of
  $\mathrm{GL}(2)$ and $\mathrm{GL}(3)$*, Ann. Sci. École Norm. Sup. (4) **11** (1978), 471–542,
  doi:10.24033/asens.1355.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I, II*, Amer. J. Math. **103** (1981), 499–558 and 777–815,
  doi:10.2307/2374103.
- F. Shahidi, *On certain $L$-functions*, Amer. J. Math. **103** (1981), 297–355,
  doi:10.2307/2374219.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. **105** (1983), 367–464, doi:10.2307/2374264.
- D. Ginzburg, S. Rallis, and D. Soudry, *On explicit lifts of cusp forms from $\mathrm{GL}_m$ to
  classical groups*, Ann. of Math. (2) **150** (1999), 807–866, doi:10.2307/121057.
- H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of
  $\mathrm{GL}_2$*, with Appendix 1 by D. Ramakrishnan and Appendix 2 by H. H. Kim and P. Sarnak,
  J. Amer. Math. Soc. **16** (2003), 139–183, doi:10.1090/s0894-0347-02-00410-1.
- K. Chandrasekharan and R. Narasimhan, *Functional equations with multiple gamma factors and the
  average order of arithmetical functions*, Ann. of Math. (2) **76** (1962), 93–136,
  doi:10.2307/1970267.
- D. Ramakrishnan, *An exercise concerning the selfdual cusp forms on $\mathrm{GL}(3)$*,
  Indian J. Pure Appl. Math. **45** (2014), 777–785, doi:10.1007/s13226-014-0088-1.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Studies in Advanced Mathematics **99**, Cambridge University Press, 2006.

## Tags

SL(3, Z), Hecke-Maass cusp forms, Rankin-Selberg L-functions, symmetric fourth power, Kim-Sarnak,
Selberg orthogonality
-/

public section

open Complex ComplexConjugate Filter Topology

namespace PaperLib.AutomorphicForm

open PaperLib.LSeries

/-! ### 1. Unconditional Kim–Sarnak Extraction and Chebyshev–Mertens Transfer -/

section TransferTheorems

/-- Kim–Sarnak $p^{1/4}$ extraction from `HasAverageCoefficientGrowth` of the
$\mathrm{Ad}^4 \times \mathrm{Ad}^4$ Rankin–Selberg card $\mathcal{D}(\phi, \gamma; 2, 2, 1)$. -/
theorem norm_satake_le_rpow_quarter_of_hasAverageCoefficientGrowth {ϕ : HeckeWhittakerForm}
    {γ : ℕ → ℂ}
    (hgrowth : (evenSymRankinCard ϕ γ 2 2 (1 : DirichletCharacter ℂ 1)).HasAverageCoefficientGrowth)
    {p : ℕ} (hp : p.Prime) (hz : γ p ≠ 0) :
    ‖γ p‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) ∧ ‖(γ p)⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hbound : ∀ (a : ℂ) (i j : Fin 5),
      evenSymSatake (γ p) 2 i * evenSymSatake (γ p) 2 j = a → a ≠ 0 → ‖a‖ ≤ (p : ℝ) := by
    intro a i j hij ha
    by_contra hlt
    push Not at hlt
    set s : ℂ := Complex.log a / (Real.log (p : ℝ) : ℂ)
    have hsre : 1 < s.re := by
      have hre : s.re = Real.log ‖a‖ / Real.log (p : ℝ) := by
        simp only [s, Complex.div_ofReal_re, Complex.log_re]
      rw [hre, one_lt_div hlogp]
      exact Real.log_lt_log hp0 hlt
    have hLs : LSeriesSummable (evenSymRankinCoeff γ 2 2 (1 : DirichletCharacter ℂ 1)) s := by
      simpa only [evenSymRankinCard_def] using hgrowth.LSeriesSummable hsre
    have hpow_sum : Summable fun e : ℕ ↦
        evenSymLocalCoeff (γ p) 1 2 2 e * ((p : ℂ) ^ (-s)) ^ e := by
      have hsub := hLs.comp_injective (Nat.pow_right_injective hp.two_le)
      refine hsub.congr fun e ↦ ?_
      rw [Function.comp_apply, TauCeti.LSeries.term_pow p hp.ne_zero e,
        evenSymRankinCoeff_prime_pow γ 2 2 1 hp e]
      have h1 : ((1 : DirichletCharacter ℂ 1) p) = 1 := by
        rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
      rw [h1]
    have hne := evenSymLocalPoly_ne_zero_of_summable (γ p) 1 2 2 hpow_sum
    have hps : (p : ℂ) ^ (-s) = a⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
        show (p : ℂ) = ((p : ℝ) : ℂ) from (Complex.ofReal_natCast p).symm,
        ← Complex.ofReal_log hp0.le]
      have harg : (Real.log (p : ℝ) : ℂ) * (-s) = -Complex.log a := by
        dsimp only [s]
        have hlp : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogp.ne'
        field_simp
      rw [harg, Complex.exp_neg, Complex.exp_log ha]
    have hzero_fac : 1 - evenSymSatake (γ p) 2 i * evenSymSatake (γ p) 2 j * 1 *
        (p : ℂ) ^ (-s) = 0 := by
      rw [mul_one, hij, hps, mul_inv_cancel₀ ha, sub_self]
    have hprod_zero :
        (∏ u : Fin 5, ∏ v : Fin 5,
          (1 - evenSymSatake (γ p) 2 u * evenSymSatake (γ p) 2 v * 1 * (p : ℂ) ^ (-s))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) hzero_fac)
    exact hne hprod_zero
  have h4 : ‖(γ p) ^ 4‖ ≤ (p : ℝ) := by
    refine hbound ((γ p) ^ 4) ⟨4, by decide⟩ ⟨4, by decide⟩ ?_ (pow_ne_zero 4 hz)
    simp only [evenSymSatake_def]
    rw [show ((4 : ℕ) : ℤ) - (2 : ℕ) = (2 : ℤ) by decide, ← zpow_add₀ hz]
    norm_cast
  have hm4 : ‖((γ p)⁻¹) ^ 4‖ ≤ (p : ℝ) := by
    refine hbound (((γ p)⁻¹) ^ 4) ⟨0, by decide⟩ ⟨0, by decide⟩ ?_ (pow_ne_zero 4 (inv_ne_zero hz))
    simp only [evenSymSatake_def]
    rw [show ((0 : ℕ) : ℤ) - (2 : ℕ) = (-2 : ℤ) by decide, ← zpow_add₀ hz,
      show (-2 : ℤ) + (-2 : ℤ) = -(4 : ℕ) by decide, zpow_neg, zpow_natCast, inv_pow]
  have hroot (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ^ 4 ≤ (p : ℝ)) : r ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (r ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hr0 4) hr4 (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hr0,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hroot ‖γ p‖ (norm_nonneg _) (by simpa [norm_pow] using h4),
    hroot ‖(γ p)⁻¹‖ (norm_nonneg _) (by simpa [norm_pow] using hm4)⟩

/-- Converting the $p^{1/4}$ unitary Satake bound into `SatisfiesUnitaryKimSarnakAt ϕ p`
(since $1/4 \le 5/14 = \theta_3$). -/
theorem satisfiesUnitaryKimSarnakAt_of_satake_quarter {ϕ : HeckeWhittakerForm}
    (hdual : ϕ.dual = ϕ) {p : ℕ} (hp : p.Prime) {z : ℂ}
    (hz : z ≠ 0) (hu : ‖z‖ = 1 ∨ z.im = 0) (hc1 : ϕ.coeff p 1 = z + 1 + z⁻¹)
    (hbd1 : ‖z‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ)) (hbd2 : ‖z⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ)) :
    SatisfiesUnitaryKimSarnakAt ϕ p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hq_le : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ theta3 :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by rw [theta3_def]; norm_num)
  have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ theta3 := Real.one_le_rpow hp1 theta3_pos.le
  rw [satisfiesUnitaryKimSarnakAt_iff]
  refine ⟨z, 1, z⁻¹, by rw [mul_one, mul_inv_cancel₀ hz], ?_, ?_, hc1, ?_⟩
  · rcases hu with hnorm | him
    · have hconj : star z = z⁻¹ := by
        have h1 : z * star z = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
        exact eq_inv_of_mul_eq_one_right h1
      have hconj_inv : star z⁻¹ = z := by rw [star_inv₀, hconj, inv_inv]
      simp only [hconj, hconj_inv, star_one, inv_one, inv_inv]
    · have hconj : star z = z := Complex.conj_eq_iff_im.mpr him
      have hconj_inv : star z⁻¹ = z⁻¹ := by rw [star_inv₀, hconj]
      simp only [hconj, hconj_inv, star_one, inv_one, inv_inv]
      have hswap : ({z, 1, z⁻¹} : Multiset ℂ) = {z⁻¹, 1, z} := by
        simp only [Multiset.insert_eq_cons]
        rw [Multiset.cons_swap,
          show (z ::ₘ {z⁻¹} : Multiset ℂ) = z⁻¹ ::ₘ {z} from Multiset.cons_swap _ _ _,
          Multiset.cons_swap]
      exact hswap
  · intro α hα
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · exact hbd1.trans hq_le
    · simpa using h1_le
    · exact hbd2.trans hq_le
  · rw [ϕ.coeff_comm_of_dual_eq hdual 1 p, hc1, mul_one, mul_inv_cancel₀ hz, one_mul]

/-- **Abstract Mertens first theorem from convolution and Landau's asymptotic.**
Given nonnegative $c, \Lambda : \mathbb{N} \to \mathbb{R}$ with
$c(n)\log n = \sum_{d \mid n} \Lambda(d)\,c(n/d)$, Landau asymptotic
$\lvert \sum_{1 \le n \le y} c(n) - \kappa y \rvert \le C y^{1 - \delta}$ ($\kappa > 0$,
$\delta \in (0, 1)$), and Chebyshev bound $\sum_{1 \le n \le t} \Lambda(n) \le D t$,
we have $\sum_{1 \le n \le x} \Lambda(n) / n = \log x + O(1)$ on $x \ge 1$. -/
theorem mertens_first_of_convolution_and_landau {c Λ : ℕ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hΛ : ∀ n, 0 ≤ Λ n)
    (hconv : ∀ n : ℕ, n ≠ 0 → c n * Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d * c (n / d))
    {κ δ C D : ℝ} (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hLandau : ∀ y : ℝ, 1 ≤ y → |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n) - κ * y| ≤ C * y ^ (1 - δ))
    (hCheb : ∀ t : ℝ, 1 ≤ t → ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, Λ n ≤ D * t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)) - Real.log x| ≤ M := by
  set θ : ℝ := 1 - δ
  have hθ0 : 0 < θ := sub_pos.mpr hδ1
  have hθ1 : θ < 1 := sub_lt_self 1 hδ0
  set S : ℝ → ℝ := fun y ↦ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n
  have hS_nn : ∀ y : ℝ, 0 ≤ S y := fun y ↦ Finset.sum_nonneg fun n _ ↦ hc n
  -- Step 1: Chebyshev's double-sum identity.
  have hcheb_id : ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * Real.log (n : ℝ) =
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * S (x / (d : ℝ)) := by
    intro x hx
    have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, Λ d * c (n / d) :=
      Finset.sum_congr rfl fun n hn ↦ hconv n (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [h1]
    have hIoc (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    let fΛ : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else Λ n, rfl⟩
    let fc : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else c n, rfl⟩
    have hLHS : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, Λ d * c (n / d)) =
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (fΛ * fc) n := by
      rw [← hIoc]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ fΛ a * fc b)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 (Nat.mem_divisors.mp hd).1
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.mem_divisors.mp hd).1⟩
      simp [fΛ, fc, hd0, hnd0]
    rw [hLHS, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ← hIoc]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    simp only [fΛ, ArithmeticFunction.coe_mk, hd0, ↓reduceIte, S, ← hIoc]
    congr 1
    have hfl_eq : ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      rw [Nat.floor_eq_iff (div_nonneg (zero_le_one.trans hx) hdR.le), le_div_iff₀ hdR,
        div_lt_iff₀ hdR]
      refine ⟨le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d)
          (Nat.floor_le (zero_le_one.trans hx)),
        (Nat.lt_floor_add_one x).trans_le ?_⟩
      have hlt : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / d + 1) * d := by
        rw [add_mul, one_mul]
        have := Nat.lt_div_mul_add (a := ⌊x⌋₊) hd_pos; omega
      exact_mod_cast hlt
    rw [hfl_eq]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    simp [fc, hm0]
  -- Step 2: Abel summation for `∑_{1 ≤ n ≤ x} c n * log n = log x * S x + O(x)`.
  have hT_abel : ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * Real.log (n : ℝ)) - Real.log x * S x| ≤ (κ + C) * x := by
    intro x hx
    have habel := sum_mul_eq_sub_integral_mul₀ (f := Real.log)
      (fun k ↦ if 1 ≤ k then c k else 0) (by simp) x
      (fun t ht ↦ Real.differentiableAt_log (zero_lt_one.trans_le ht.1).ne')
      (by
        rw [Real.deriv_log']
        exact (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc 1 x) ↦
          (zero_lt_one.trans_le ht.1).ne').integrableOn_Icc)
    have hsum1 (m : ℕ) :
        ∑ k ∈ Finset.Icc 0 m, Real.log (k : ℝ) * (if 1 ≤ k then c k else 0) =
          ∑ k ∈ Finset.Icc 1 m, c k * Real.log (k : ℝ) := by
      have hflt : (Finset.Icc 0 m).filter (fun k ↦ 1 ≤ k) = Finset.Icc 1 m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc ∑ k ∈ Finset.Icc 0 m, Real.log (k : ℝ) * (if 1 ≤ k then c k else 0)
          = ∑ k ∈ Finset.Icc 0 m, if 1 ≤ k then c k * Real.log (k : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ k ∈ Finset.Icc 1 m, c k * Real.log (k : ℝ) := by rw [← Finset.sum_filter, hflt]
    have hsum0 (t : ℝ) :
        ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if 1 ≤ k then c k else 0) = S t := by
      dsimp only [S]
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [hsum1, hsum0, Real.deriv_log'] at habel
    rw [habel, sub_sub_cancel_left, abs_neg]
    have hint : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t⁻¹ * S t) (Set.Ioc 1 x) := by
      have hloc := TauCeti.locallyIntegrableOn_sum_Icc_natFloor c 1
      have h1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ S t) (Set.Icc 1 x) :=
        hloc.integrableOn_compact_subset (fun t ht ↦ zero_le_one.trans ht.1) isCompact_Icc
      have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc 1 x) :=
        continuousOn_inv₀.mono fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
      exact (h1.mul_continuousOn_of_subset hcont measurableSet_Icc isCompact_Icc
        Set.Subset.rfl).congr_fun
        (fun t _ ↦ mul_comm _ _) measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hle : ∀ t ∈ Set.Ioc 1 x, t⁻¹ * S t ≤ κ + C := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1.le
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      have hbd := (abs_le.mp (hLandau t ht1)).2
      have hpow : t ^ θ ≤ t := Real.rpow_le_self_of_one_le ht1 hθ1.le
      rw [inv_mul_le_iff₀ ht0]
      nlinarith [mul_le_mul_of_nonneg_left hpow hC0]
    have hI0 : 0 ≤ ∫ t in Set.Ioc 1 x, t⁻¹ * S t :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        mul_nonneg (inv_nonneg.mpr (zero_le_one.trans ht.1.le)) (hS_nn t)
    have hI_le : ∫ t in Set.Ioc 1 x, t⁻¹ * S t ≤ (x - 1) * (κ + C) := by
      have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ κ + C) (Set.Ioc 1 x) :=
        MeasureTheory.integrableOn_const (by simp)
      calc ∫ t in Set.Ioc 1 x, t⁻¹ * S t
          ≤ ∫ _ in Set.Ioc 1 x, (κ + C) :=
            MeasureTheory.setIntegral_mono_on hint hconst measurableSet_Ioc hle
        _ = (x - 1) * (κ + C) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx)]
    rw [abs_of_nonneg hI0]
    nlinarith
  -- Step 3: Abel summation for `∑_{1 ≤ d ≤ x} Λ d * d ^ (-θ) ≤ (D / δ) * x ^ δ`.
  have hΛ_rpow : ∀ x : ℝ, 1 ≤ x →
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (d : ℝ) ^ (-θ) ≤ (D / δ) * x ^ δ := by
    intro x hx
    have habel := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ ↦ t ^ (-θ))
      (fun k ↦ if 1 ≤ k then Λ k else 0) (by simp) x
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (zero_lt_one.trans_le ht.1).ne')).differentiableAt)
      (by
        have hcont : ContinuousOn (fun t : ℝ ↦ (-θ) * t ^ (-θ - 1)) (Set.Icc 1 x) :=
          continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
            Or.inl (zero_lt_one.trans_le ht.1).ne')
        refine hcont.integrableOn_Icc.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
        exact ((Real.hasDerivAt_rpow_const
          (Or.inl (zero_lt_one.trans_le ht.1).ne')).deriv).symm)
    have hsum1 (m : ℕ) :
        ∑ k ∈ Finset.Icc 0 m, (k : ℝ) ^ (-θ) * (if 1 ≤ k then Λ k else 0) =
          ∑ k ∈ Finset.Icc 1 m, Λ k * (k : ℝ) ^ (-θ) := by
      have hflt : (Finset.Icc 0 m).filter (fun k ↦ 1 ≤ k) = Finset.Icc 1 m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc ∑ k ∈ Finset.Icc 0 m, (k : ℝ) ^ (-θ) * (if 1 ≤ k then Λ k else 0)
          = ∑ k ∈ Finset.Icc 0 m, if 1 ≤ k then Λ k * (k : ℝ) ^ (-θ) else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ k ∈ Finset.Icc 1 m, Λ k * (k : ℝ) ^ (-θ) := by rw [← Finset.sum_filter, hflt]
    have hsum0 (t : ℝ) :
        ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if 1 ≤ k then Λ k else 0) = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [hsum1, hsum0] at habel
    rw [habel]
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hterm1 : x ^ (-θ) * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k ≤ D * x ^ δ := by
      calc x ^ (-θ) * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k
          ≤ x ^ (-θ) * (D * x) :=
            mul_le_mul_of_nonneg_left (hCheb x hx) (Real.rpow_nonneg hx0.le _)
        _ = D * (x ^ (-θ) * x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = D * x ^ δ := by rw [← Real.rpow_add hx0, show -θ + 1 = δ by dsimp [θ]; ring]
    have hderiv_eq : ∀ t ∈ Set.Ioc 1 x,
        deriv (fun u : ℝ ↦ u ^ (-θ)) t = (-θ) * t ^ (-θ - 1) := fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans ht.1).ne')).deriv
    have hneg_int :
        -(∫ t in Set.Ioc 1 x, deriv (fun u : ℝ ↦ u ^ (-θ)) t * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k) =
          ∫ t in Set.Ioc 1 x, θ * t ^ (-θ - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [hderiv_eq t ht]; ring
    rw [sub_eq_add_neg, hneg_int]
    have hint1 : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ θ * t ^ (-θ - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k) (Set.Ioc 1 x) := by
      have hloc := TauCeti.locallyIntegrableOn_sum_Icc_natFloor Λ 1
      have h1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k)
          (Set.Icc 1 x) :=
        hloc.integrableOn_compact_subset (fun t ht ↦ zero_le_one.trans ht.1) isCompact_Icc
      have hcont : ContinuousOn (fun t : ℝ ↦ θ * t ^ (-θ - 1)) (Set.Icc 1 x) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (zero_lt_one.trans_le ht.1).ne')
      exact (h1.mul_continuousOn_of_subset hcont measurableSet_Icc isCompact_Icc
        Set.Subset.rfl).congr_fun
        (fun t _ ↦ mul_comm _ _) measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hint2 : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ θ * D * t ^ (δ - 1)) (Set.Ioc 1 x) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ θ * D * t ^ (δ - 1)) (Set.Icc 1 x) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (zero_lt_one.trans_le ht.1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hI_le :
        ∫ t in Set.Ioc 1 x, θ * t ^ (-θ - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k ≤
          θ * D * ((x ^ δ - 1) / δ) := by
      have hmono :
          ∫ t in Set.Ioc 1 x, θ * t ^ (-θ - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k ≤
            ∫ t in Set.Ioc 1 x, θ * D * t ^ (δ - 1) := by
        refine MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t ht ↦ ?_
        have ht0 : 0 < t := zero_lt_one.trans ht.1
        calc θ * t ^ (-θ - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k
            ≤ θ * t ^ (-θ - 1) * (D * t) :=
              mul_le_mul_of_nonneg_left (hCheb t ht.1.le)
                (mul_nonneg hθ0.le (Real.rpow_nonneg ht0.le _))
          _ = θ * D * (t ^ (-θ - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = θ * D * t ^ (δ - 1) := by
              rw [← Real.rpow_add ht0, show -θ - 1 + 1 = δ - 1 by dsimp [θ]; ring]
      refine hmono.trans_eq ?_
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hx,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < δ - 1))]
      simp only [sub_add_cancel, Real.one_rpow]
    have hfrac : θ * D * ((x ^ δ - 1) / δ) ≤ θ * D * (x ^ δ / δ) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hδ0.le)
        (mul_nonneg hθ0.le hD0)
    have hcomb : D * x ^ δ + θ * D * (x ^ δ / δ) = (D / δ) * x ^ δ := by
      dsimp only [θ]; field_simp; ring
    linarith
  -- Step 4: Combine everything.
  set M : ℝ := (C / δ + (κ + C) + C * (D / δ)) / κ
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  set W : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)
  set P : ℝ := ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * S (x / (d : ℝ))
  have hP_err : |P - κ * x * W| ≤ C * (D / δ) * x := by
    dsimp only [P, W]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (Λ d * S (x / (d : ℝ)) - κ * x * (Λ d / (d : ℝ)))|
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |Λ d * S (x / (d : ℝ)) - κ * x * (Λ d / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, C * x ^ θ * (Λ d * (d : ℝ) ^ (-θ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans
            (Nat.floor_le hx0.le)
          have hy : 1 ≤ x / (d : ℝ) := (one_le_div hd0).mpr hdx
          have hsplit : Λ d * S (x / (d : ℝ)) - κ * x * (Λ d / (d : ℝ)) =
              Λ d * (S (x / (d : ℝ)) - κ * (x / (d : ℝ))) := by ring
          rw [hsplit, abs_mul, abs_of_nonneg (hΛ d)]
          calc Λ d * |S (x / (d : ℝ)) - κ * (x / (d : ℝ))|
              ≤ Λ d * (C * (x / (d : ℝ)) ^ θ) :=
                mul_le_mul_of_nonneg_left (hLandau _ hy) (hΛ d)
            _ = C * x ^ θ * (Λ d * (d : ℝ) ^ (-θ)) := by
                rw [Real.div_rpow hx0.le hd0.le, Real.rpow_neg hd0.le]; ring
      _ = C * x ^ θ * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (d : ℝ) ^ (-θ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * x ^ θ * ((D / δ) * x ^ δ) :=
          mul_le_mul_of_nonneg_left (hΛ_rpow x hx) (mul_nonneg hC0 (Real.rpow_nonneg hx0.le _))
      _ = C * (D / δ) * (x ^ θ * x ^ δ) := by ring
      _ = C * (D / δ) * x := by
          rw [← Real.rpow_add hx0, show θ + δ = 1 by dsimp [θ]; ring, Real.rpow_one]
  have hE_log : |(S x - κ * x) * Real.log x| ≤ (C / δ) * x := by
    have hlx : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ0
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx)]
    calc |S x - κ * x| * Real.log x
        ≤ (C * x ^ θ) * (x ^ δ / δ) :=
          mul_le_mul (hLandau x hx) hlx (Real.log_nonneg hx)
            (mul_nonneg hC0 (Real.rpow_nonneg hx0.le _))
      _ = (C / δ) * (x ^ θ * x ^ δ) := by ring
      _ = (C / δ) * x := by
          rw [← Real.rpow_add hx0, show θ + δ = 1 by dsimp [θ]; ring, Real.rpow_one]
  have h1 := hT_abel x hx
  rw [hcheb_id x hx] at h1
  have key : κ * x * |W - Real.log x| ≤ (C / δ + (κ + C) + C * (D / δ)) * x := by
    have hdecomp : κ * x * (W - Real.log x) =
        -(P - κ * x * W) + (P - Real.log x * S x) + (S x - κ * x) * Real.log x := by ring
    rw [← abs_of_pos (mul_pos hκ hx0), ← abs_mul, hdecomp]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    linarith
  rw [le_div_iff₀ hκ]
  nlinarith

private lemma abs_evenSymPowerSum_one_le {z : ℂ} {p : ℕ} (hp : p.Prime)
    (h1 : ‖z‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ)) (h2 : ‖z⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ)) (m : ℕ) :
    ‖evenSymPowerSum z 1 m‖ ≤ 3 * (p : ℝ) ^ ((m : ℝ) / 4) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hr1 : 1 ≤ (p : ℝ) ^ ((m : ℝ) / 4) := Real.one_le_rpow hp1 (by positivity)
  rw [evenSymPowerSum_def, Fin.sum_univ_three]
  simp only [evenSymSatake_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero, one_pow,
    show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  have hp_pow : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ m = (p : ℝ) ^ ((m : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; congr 1; ring
  have hzm : ‖z ^ m‖ ≤ (p : ℝ) ^ ((m : ℝ) / 4) := by
    rw [norm_pow, ← hp_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have hzmi : ‖(z⁻¹) ^ m‖ ≤ (p : ℝ) ^ ((m : ℝ) / 4) := by
    rw [norm_pow, ← hp_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 m
  calc ‖(z⁻¹) ^ m + 1 + z ^ m‖
      ≤ ‖(z⁻¹) ^ m + 1‖ + ‖z ^ m‖ := norm_add_le _ _
    _ ≤ (‖(z⁻¹) ^ m‖ + ‖(1 : ℂ)‖) + ‖z ^ m‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (p : ℝ) ^ ((m : ℝ) / 4) + 1 + (p : ℝ) ^ ((m : ℝ) / 4) := by
        rw [norm_one]; linarith
    _ ≤ 3 * (p : ℝ) ^ ((m : ℝ) / 4) := by linarith

private lemma sq_evenSymPowerSum_one_two_le {z : ℂ} (hz : z ≠ 0) {p : ℕ} (hp : p.Prime)
    (h1 : ‖z‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ)) (h2 : ‖z⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ)) :
    ‖evenSymPowerSum z 1 2‖ ^ 2 ≤ 25 * (p : ℝ) ^ (1 / 2 : ℝ) * ‖evenSymPowerSum z 1 1‖ ^ 2 := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hS1 : evenSymPowerSum z 1 1 = z⁻¹ + 1 + z := by
    rw [evenSymPowerSum_def, Fin.sum_univ_three]
    simp [evenSymSatake_def, show ((2 : ℤ) - 1) = 1 by norm_num]
  have hS2 : evenSymPowerSum z 1 2 = evenSymPowerSum z 1 1 * (evenSymPowerSum z 1 1 - 2) := by
    rw [hS1, evenSymPowerSum_def, Fin.sum_univ_three]
    simp only [evenSymSatake_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero, one_pow,
      show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
    have hzi : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    linear_combination -2 * hzi
  have hbd1 : ‖evenSymPowerSum z 1 1‖ ≤ 3 * (p : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using abs_evenSymPowerSum_one_le hp h1 h2 1
  have h1p : 1 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
  have hsub : ‖evenSymPowerSum z 1 1 - 2‖ ≤ 5 * (p : ℝ) ^ (1 / 4 : ℝ) := by
    calc ‖evenSymPowerSum z 1 1 - 2‖
        ≤ ‖evenSymPowerSum z 1 1‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 * (p : ℝ) ^ (1 / 4 : ℝ) + 2 := by simp; linarith
      _ ≤ 5 * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith
  rw [hS2, norm_mul, mul_pow]
  have hsq : (5 * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 25 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hp0]; norm_num
  calc ‖evenSymPowerSum z 1 1‖ ^ 2 * ‖evenSymPowerSum z 1 1 - 2‖ ^ 2
      ≤ ‖evenSymPowerSum z 1 1‖ ^ 2 * (5 * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsub 2) (sq_nonneg _)
    _ = 25 * (p : ℝ) ^ (1 / 2 : ℝ) * ‖evenSymPowerSum z 1 1‖ ^ 2 := by rw [hsq]; ring

private lemma summable_nonprime_evenSymRankinVonMangoldt_div {ϕ : HeckeWhittakerForm} {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → γ p ≠ 0 ∧ (‖γ p‖ = 1 ∨ (γ p).im = 0) ∧
      ‖γ p‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) ∧ ‖(γ p)⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ))
    (hgrowth :
      (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasAverageCoefficientGrowth) :
    Summable fun n : ℕ ↦
      if n.Prime then (0 : ℝ) else evenSymRankinVonMangoldt γ 1 n / (n : ℝ) := by
  let f : ℕ → ℝ := fun n ↦
    if n.Prime then 0 else evenSymRankinVonMangoldt γ 1 n / (n : ℝ)
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact div_nonneg (evenSymRankinVonMangoldt_nonneg γ 1 n) (Nat.cast_nonneg n)
  have hL54 : LSeriesSummable (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1))
      (5 / 4 : ℂ) := by
    simpa only [evenSymRankinCard_def] using
      hgrowth.LSeriesSummable (by norm_num : (1 : ℝ) < (5 / 4 : ℂ).re)
  have hsum_sq : Summable fun p : ℕ ↦
      if p.Prime then evenSymRankinVonMangoldt γ 1 (p ^ 2) / ((p ^ 2 : ℕ) : ℝ) else 0 := by
    have hmaj : Summable fun p : ℕ ↦
        100 * ‖LSeries.term (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1))
          (5 / 4 : ℂ) p‖ :=
      hL54.norm.mul_left 100
    refine hmaj.of_nonneg_of_le (fun p ↦ by
      split_ifs
      · exact div_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _) (Nat.cast_nonneg _)
      · exact le_rfl) fun p ↦ ?_
    split_ifs with hp
    · obtain ⟨hz, _, h1, h2⟩ := hγ p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have h1char : ((1 : DirichletCharacter ℂ 1) p) = 1 := by
        rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
      have hlogp : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      have hcp : evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1) p =
          (evenSymPowerSum (γ p) 1 1) ^ 2 := by
        have h := evenSymRankinCoeff_prime_pow γ 1 1 (1 : DirichletCharacter ℂ 1) hp 1
        rw [pow_one, h1char, evenSymLocalCoeff_one_prime] at h
        rw [h, evenSymPowerSum_def, Fin.sum_univ_three]
        simp only [evenSymSatake_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero, pow_one,
          show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
        ring
      have hre_le : ((evenSymPowerSum (γ p) 1 2).re) ^ 2 ≤ ‖evenSymPowerSum (γ p) 1 2‖ ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
      have hterm_norm :
          ‖LSeries.term (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1)) (5 / 4 : ℂ) p‖ =
            ‖evenSymPowerSum (γ p) 1 1‖ ^ 2 / (p : ℝ) ^ (5 / 4 : ℝ) := by
        rw [LSeries.term_of_ne_zero hp.ne_zero, norm_div, hcp, norm_pow,
          Complex.norm_natCast_cpow_of_pos hp.pos]
        norm_num
      rw [evenSymRankinVonMangoldt_prime_pow γ 1 hp (by decide), hterm_norm, Nat.cast_pow]
      have hpow_eq : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) ^ 2) =
          1 / (p : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add hp0, ← Real.rpow_natCast, ← Real.rpow_sub hp0]
        norm_num
        rw [Real.rpow_neg hp0.le]
      calc ((evenSymPowerSum (γ p) 1 2).re) ^ 2 * Real.log (p : ℝ) / (p : ℝ) ^ 2
          ≤ (25 * (p : ℝ) ^ (1 / 2 : ℝ) * ‖evenSymPowerSum (γ p) 1 1‖ ^ 2) *
              (4 * (p : ℝ) ^ (1 / 4 : ℝ)) / (p : ℝ) ^ 2 := by
            gcongr
            exact hre_le.trans (sq_evenSymPowerSum_one_two_le hz hp h1 h2)
        _ = 100 * ‖evenSymPowerSum (γ p) 1 1‖ ^ 2 *
              ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ) ^ 2) := by ring
        _ = 100 * (‖evenSymPowerSum (γ p) 1 1‖ ^ 2 / (p : ℝ) ^ (5 / 4 : ℝ)) := by
            rw [hpow_eq]; ring
    · positivity
  have hsum_cube : Summable fun pm : ℕ × ℕ ↦
      if pm.1.Prime ∧ 3 ≤ pm.2 then
        evenSymRankinVonMangoldt γ 1 (pm.1 ^ pm.2) / ((pm.1 ^ pm.2 : ℕ) : ℝ)
      else 0 := by
    have hpseries : Summable fun p : ℕ ↦ (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
      simpa using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
    have hgeom : Summable fun m : ℕ ↦ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ m :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
    have hprod_sum : Summable fun pm : ℕ × ℕ ↦
        (36 * (2 : ℝ) ^ (3 / 2 : ℝ)) * ((pm.1 : ℝ) ^ (-(5 / 4 : ℝ)) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ pm.2) :=
      (hpseries.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
    refine hprod_sum.of_nonneg_of_le (fun pm ↦ by
      split_ifs
      · exact div_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _) (Nat.cast_nonneg _)
      · exact le_rfl) fun ⟨p, m⟩ ↦ ?_
    split_ifs with hpm
    · obtain ⟨hp, hm3⟩ := hpm
      dsimp only at hp hm3
      obtain ⟨-, -, h1, h2⟩ := hγ p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlogp : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      have hS := abs_evenSymPowerSum_one_le hp h1 h2 m
      have hre_le : ((evenSymPowerSum (γ p) 1 m).re) ^ 2 ≤ 9 * (p : ℝ) ^ ((m : ℝ) / 2) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _)
          ((Complex.abs_re_le_norm _).trans hS) 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((m : ℝ) / 4)),
          ← Real.rpow_mul hp0.le] at hsq
        have hexp : ((m : ℝ) / 4) * ((2 : ℕ) : ℝ) = (m : ℝ) / 2 := by push_cast; ring
        rw [hexp] at hsq
        norm_num at hsq
        linarith
      rw [evenSymRankinVonMangoldt_prime_pow γ 1 hp (by omega), Nat.cast_pow]
      have hsplit : (p : ℝ) ^ ((m : ℝ) / 2) * (p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ) ^ m =
          (p : ℝ) ^ (-(5 / 4 : ℝ)) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m - 3) := by
        rw [← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_add hp0, ← Real.rpow_sub hp0,
          ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hp0.le,
          ← Real.rpow_add hp0]
        congr 1
        have hm_sub : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub hm3
        rw [hm_sub]; ring
      have h2le : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m - 3) ≤
          (2 : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by
        have hbase : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos two_pos hp2 (by norm_num)
        have hpow : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m - 3) ≤
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m - 3) :=
          pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hbase _
        refine hpow.trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1
        rw [Nat.cast_sub hm3]; ring
      calc ((evenSymPowerSum (γ p) 1 m).re) ^ 2 * Real.log (p : ℝ) / (p : ℝ) ^ m
          ≤ (9 * (p : ℝ) ^ ((m : ℝ) / 2)) * (4 * (p : ℝ) ^ (1 / 4 : ℝ)) / (p : ℝ) ^ m := by
            gcongr
        _ = 36 * ((p : ℝ) ^ ((m : ℝ) / 2) * (p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ) ^ m) := by ring
        _ = 36 * ((p : ℝ) ^ (-(5 / 4 : ℝ)) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m - 3)) := by
            rw [hsplit]
        _ ≤ 36 * ((p : ℝ) ^ (-(5 / 4 : ℝ)) *
              ((2 : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ m)) := by
            gcongr
        _ = 36 * (2 : ℝ) ^ (3 / 2 : ℝ) *
              ((p : ℝ) ^ (-(5 / 4 : ℝ)) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ m) := by ring
    · positivity
  refine summable_of_sum_le hf_nn (c := (∑' p, if p.Prime then
      evenSymRankinVonMangoldt γ 1 (p ^ 2) / ((p ^ 2 : ℕ) : ℝ) else 0) +
      (∑' pm : ℕ × ℕ, if pm.1.Prime ∧ 3 ≤ pm.2 then
        evenSymRankinVonMangoldt γ 1 (pm.1 ^ pm.2) / ((pm.1 ^ pm.2 : ℕ) : ℝ) else 0))
    fun s ↦ ?_
  let s2 : Finset ℕ := s.filter fun n ↦ IsPrimePow n ∧ n.factorization n.minFac = 2
  let s3 : Finset ℕ := s.filter fun n ↦ IsPrimePow n ∧ 3 ≤ n.factorization n.minFac
  have hsum_s : ∑ n ∈ s, f n = (∑ n ∈ s2, f n) + (∑ n ∈ s3, f n) := by
    have hdisj : Disjoint s2 s3 := by
      rw [Finset.disjoint_left]; intro n h2 h3
      simp only [s2, s3, Finset.mem_filter] at h2 h3; omega
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun n hns hnot ↦ ?_
    dsimp only [f]
    by_cases hpr : n.Prime
    · simp [hpr]
    · rw [ite_eq_right hpr]
      by_cases hpp : IsPrimePow n
      · obtain ⟨p, k, hp, hk, rfl⟩ := hpp
        have hpn : p.Prime := Nat.prime_iff.mpr hp
        have hmf : (p ^ k).minFac = p := Nat.Prime.pow_minFac hpn hk.ne'
        have hfac : (p ^ k).factorization (p ^ k).minFac = k := by
          rw [hmf, hpn.factorization_pow, Finsupp.single_eq_same]
        have hk1 : k ≠ 1 := fun h ↦ hpr (by simpa [h] using hpn)
        have hmem : p ^ k ∈ s2 ∪ s3 := by
          rw [Finset.mem_union]
          by_cases hk2 : k = 2
          · exact Or.inl (Finset.mem_filter.mpr ⟨hns, hpn.isPrimePow.pow hk.ne', by omega⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hns, hpn.isPrimePow.pow hk.ne', by omega⟩)
        exact (hnot hmem).elim
      · rw [evenSymRankinVonMangoldt_eq_zero_of_not_isPrimePow _ _ hpp, zero_div]
  rw [hsum_s]
  refine add_le_add ?_ ?_
  · have hle2 : ∑ n ∈ s2, f n ≤
        ∑ p ∈ s2.image Nat.minFac,
          (if p.Prime then evenSymRankinVonMangoldt γ 1 (p ^ 2) / ((p ^ 2 : ℕ) : ℝ) else 0) := by
      rw [Finset.sum_image]
      · refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨-, hpp, hfac⟩ := Finset.mem_filter.mp hn
        obtain ⟨p, k, hp, hk, rfl⟩ := hpp
        have hpn : p.Prime := Nat.prime_iff.mpr hp
        have hmf : (p ^ k).minFac = p := Nat.Prime.pow_minFac hpn hk.ne'
        have hk2 : k = 2 := by
          rw [hmf, hpn.factorization_pow, Finsupp.single_eq_same] at hfac; exact hfac
        subst hk2
        have hnp : ¬ (p ^ 2).Prime := fun h ↦ h.not_prime_pow (by decide)
        simp [f, hmf, hpn, hnp]
      · intro a ha b hb hab
        obtain ⟨-, hppa, hfaca⟩ := Finset.mem_filter.mp ha
        obtain ⟨-, hppb, hfacb⟩ := Finset.mem_filter.mp hb
        obtain ⟨pa, ka, hpa, hka, rfl⟩ := hppa
        obtain ⟨pb, kb, hpb, hkb, rfl⟩ := hppb
        have hpan : pa.Prime := Nat.prime_iff.mpr hpa
        have hpbn : pb.Prime := Nat.prime_iff.mpr hpb
        have hmfa : (pa ^ ka).minFac = pa := Nat.Prime.pow_minFac hpan hka.ne'
        have hmfb : (pb ^ kb).minFac = pb := Nat.Prime.pow_minFac hpbn hkb.ne'
        rw [hmfa, hpan.factorization_pow, Finsupp.single_eq_same] at hfaca
        rw [hmfb, hpbn.factorization_pow, Finsupp.single_eq_same] at hfacb
        rw [hmfa, hmfb] at hab
        rw [hab, hfaca, hfacb]
    exact hle2.trans (hsum_sq.sum_le_tsum _ fun p _ ↦ by
      split_ifs
      · exact div_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _) (Nat.cast_nonneg _)
      · exact le_rfl)
  · have hle3 : ∑ n ∈ s3, f n ≤
        ∑ pm ∈ s3.image (fun n ↦ (n.minFac, n.factorization n.minFac)),
          (if pm.1.Prime ∧ 3 ≤ pm.2 then
            evenSymRankinVonMangoldt γ 1 (pm.1 ^ pm.2) / ((pm.1 ^ pm.2 : ℕ) : ℝ) else 0) := by
      rw [Finset.sum_image]
      · refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨-, hpp, hfac⟩ := Finset.mem_filter.mp hn
        obtain ⟨p, k, hp, hk, rfl⟩ := hpp
        have hpn : p.Prime := Nat.prime_iff.mpr hp
        have hmf : (p ^ k).minFac = p := Nat.Prime.pow_minFac hpn hk.ne'
        have hfk : (p ^ k).factorization p = k := by
          rw [hpn.factorization_pow, Finsupp.single_eq_same]
        have hk3 : 3 ≤ k := by rw [hmf, hfk] at hfac; exact hfac
        have hnp : ¬ (p ^ k).Prime := fun h ↦ h.not_prime_pow (by omega)
        simp [f, hmf, hpn, hk3, hnp]
      · intro a ha b hb hab
        obtain ⟨-, hppa, -⟩ := Finset.mem_filter.mp ha
        obtain ⟨-, hppb, -⟩ := Finset.mem_filter.mp hb
        obtain ⟨pa, ka, hpa, hka, rfl⟩ := hppa
        obtain ⟨pb, kb, hpb, hkb, rfl⟩ := hppb
        have hpan : pa.Prime := Nat.prime_iff.mpr hpa
        have hpbn : pb.Prime := Nat.prime_iff.mpr hpb
        have hmfa : (pa ^ ka).minFac = pa := Nat.Prime.pow_minFac hpan hka.ne'
        have hmfb : (pb ^ kb).minFac = pb := Nat.Prime.pow_minFac hpbn hkb.ne'
        have hfka : (pa ^ ka).factorization pa = ka := by
          rw [hpan.factorization_pow, Finsupp.single_eq_same]
        have hfkb : (pb ^ kb).factorization pb = kb := by
          rw [hpbn.factorization_pow, Finsupp.single_eq_same]
        dsimp only at hab
        rw [hmfa, hmfb, hfka, hfkb] at hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        rfl
    exact hle3.trans (hsum_cube.sum_le_tsum _ fun pm _ ↦ by
      split_ifs
      · exact div_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _) (Nat.cast_nonneg _)
      · exact le_rfl)

private lemma lSeriesSummable_evenSymRankinVonMangoldt {ϕ : HeckeWhittakerForm} {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → γ p ≠ 0 ∧ (‖γ p‖ = 1 ∨ (γ p).im = 0) ∧
      ‖γ p‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) ∧ ‖(γ p)⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ))
    (hgrowth : (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasAverageCoefficientGrowth)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (evenSymRankinVonMangoldt γ 1 n : ℂ)) s := by
  have hnonprime := summable_nonprime_evenSymRankinVonMangoldt_div hγ hgrowth
  set ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hLmid : LSeriesSummable (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1))
      ((1 + ε : ℝ) : ℂ) := by
    simpa only [evenSymRankinCard_def] using hgrowth.LSeriesSummable (by simp [hε])
  have hmaj : Summable fun n : ℕ ↦
      (if n.Prime then (0 : ℝ) else evenSymRankinVonMangoldt γ 1 n / (n : ℝ)) +
        (1 / ε) * ‖LSeries.term (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1))
          ((1 + ε : ℝ) : ℂ) n‖ :=
    hnonprime.add (hLmid.norm.mul_left _)
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [evenSymRankinVonMangoldt_eq_zero_of_not_isPrimePow _ _ not_isPrimePow_zero]
  · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
    by_cases hpr : n.Prime
    · simp only [hpr, ↓reduceIte, zero_add]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpr.pos
      have h1char : ((1 : DirichletCharacter ℂ 1) n) = 1 := by
        rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
      have hcn : (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1) n) =
          (evenSymPowerSum (γ n) 1 1) ^ 2 := by
        have h := evenSymRankinCoeff_prime_pow γ 1 1 (1 : DirichletCharacter ℂ 1) hpr 1
        rw [pow_one, h1char, evenSymLocalCoeff_one_prime] at h
        rw [h, evenSymPowerSum_def, Fin.sum_univ_three]
        simp only [evenSymSatake_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero, pow_one,
          show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
        ring
      have hΛn : evenSymRankinVonMangoldt γ 1 n =
          ‖evenSymPowerSum (γ n) 1 1‖ ^ 2 * Real.log (n : ℝ) := by
        have h := evenSymRankinVonMangoldt_prime_pow γ 1 hpr one_pos
        rw [pow_one] at h
        rw [h]
        have him := evenSymPowerSum_im_eq_zero (hγ n hpr).2.1 1 1
        have hnorm : ‖evenSymPowerSum (γ n) 1 1‖ ^ 2 = ((evenSymPowerSum (γ n) 1 1).re) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
        rw [hnorm]
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn_pos.le hε
      have hterm :
          ‖LSeries.term (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1))
              ((1 + ε : ℝ) : ℂ) n‖ =
            ‖evenSymPowerSum (γ n) 1 1‖ ^ 2 / (n : ℝ) ^ (1 + ε) := by
        rw [LSeries.term_of_ne_zero hn0, norm_div, hcn, norm_pow,
          Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.ofReal_re]
      rw [hΛn, hterm]
      have hexp : (n : ℝ) ^ ε / (n : ℝ) ^ s.re = 1 / (n : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_sub hn_pos, show ε - s.re = -(1 + ε) by dsimp [ε]; ring,
          Real.rpow_neg hn_pos.le, one_div]
      calc ‖evenSymPowerSum (γ n) 1 1‖ ^ 2 * Real.log (n : ℝ) / (n : ℝ) ^ s.re
          ≤ ‖evenSymPowerSum (γ n) 1 1‖ ^ 2 * ((n : ℝ) ^ ε / ε) / (n : ℝ) ^ s.re := by
            gcongr
        _ = (1 / ε) * ‖evenSymPowerSum (γ n) 1 1‖ ^ 2 * ((n : ℝ) ^ ε / (n : ℝ) ^ s.re) := by ring
        _ = (1 / ε) * (‖evenSymPowerSum (γ n) 1 1‖ ^ 2 / (n : ℝ) ^ (1 + ε)) := by
            rw [hexp]; ring
    · simp only [hpr, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hs.le
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact div_le_div_of_nonneg_left (evenSymRankinVonMangoldt_nonneg _ _ _)
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hpow

private lemma gammaFactor_evenSym_one_one_ne_zero {ϕ : HeckeWhittakerForm}
    (hjs : SatisfiesJacquetShalika ϕ) {γ : ℕ → ℂ} {s : ℂ} (hs : 1 ≤ s.re) :
    (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).gammaFactor s ≠ 0 := by
  intro h0
  rw [TauCeti.LFunctions.AnalyticLFunctionData.gammaFactor_eq_zero_iff] at h0
  rcases h0 with ⟨μ, hμ, n, hsn⟩ | ⟨ν, hν, -⟩
  · simp only [evenSymRankinCard_def, evenSymGammaR_def, Multiset.mem_map] at hμ
    obtain ⟨ij, -, rfl⟩ := hμ
    have hcoeff_abs : |(((ij.1 : ℤ) - 1 + ((ij.2 : ℤ) - 1) : ℤ) : ℝ)| ≤ 2 := by
      have h1 : (ij.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ ij.1.isLt
      have h2 : (ij.2 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ ij.2.isLt
      push_cast
      rw [abs_le]
      constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (ij.1 : ℕ), Nat.cast_nonneg (α := ℝ) (ij.2 : ℕ)]
    have hα : |(ϕ.langlandsParam 0).re| < 1 / 2 := hjs 0
    have hμre : -1 < (-((((ij.1 : ℤ) - 1 + ((ij.2 : ℤ) - 1) : ℤ) : ℂ) *
        ϕ.langlandsParam 0)).re := by
      rw [Complex.neg_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
        sub_zero]
      have habs :
          |(((ij.1 : ℤ) - 1 + ((ij.2 : ℤ) - 1) : ℤ) : ℝ) * (ϕ.langlandsParam 0).re| < 1 := by
        rw [abs_mul]
        calc |(((ij.1 : ℤ) - 1 + ((ij.2 : ℤ) - 1) : ℤ) : ℝ)| * |(ϕ.langlandsParam 0).re|
            ≤ 2 * |(ϕ.langlandsParam 0).re| := mul_le_mul_of_nonneg_right hcoeff_abs (abs_nonneg _)
          _ < 2 * (1 / 2) := by linarith
          _ = 1 := by norm_num
      linarith [(abs_lt.mp habs).2]
    have hsn' : s + -((((ij.1 : ℤ) - 1 + ((ij.2 : ℤ) - 1) : ℤ) : ℂ) * ϕ.langlandsParam 0) =
        -(2 * (n : ℂ)) := by
      simpa only [neg_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one,
        Nat.cast_one] using hsn
    have hre := congr_arg Complex.re hsn'
    rw [Complex.add_re] at hre
    have hnr : (-(2 * (n : ℂ))).re = -(2 * (n : ℝ)) := by simp
    rw [hnr] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · simp [evenSymRankinCard_def] at hν

/-- **Chebyshev linear upper bound $\sum_{1 \le n \le t} \Lambda_1(n) \le D t$** via
Wiener–Ikehara applied to $-L'/L(s, \phi \times \phi)$. -/
theorem chebyshev_linear_of_rankinSelberg_card {ϕ : HeckeWhittakerForm}
    (hjs : SatisfiesJacquetShalika ϕ) {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → γ p ≠ 0 ∧ (‖γ p‖ = 1 ∨ (γ p).im = 0) ∧
      ‖γ p‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) ∧ ‖(γ p)⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ))
    (hgrowth : (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasAverageCoefficientGrowth)
    (hD : (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasDirichletAgreement)
    (hM : (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasMeromorphicContinuation)
    (hne1 : ∀ s : ℂ, s.re = 1 → s ≠ 1 →
      lFunction (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)) s ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 1 ≤ t →
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, evenSymRankinVonMangoldt γ 1 n ≤ D * t := by
  let card := evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)
  have hcoeff : card.coeff = evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1) := by
    simp [card, evenSymRankinCard_def]
  have hγ_ne : ∀ s : ℂ, 1 ≤ s.re → card.gammaFactor s ≠ 0 :=
    fun s hs ↦ gammaFactor_evenSym_one_one_ne_zero hjs hs
  have hpol_eq : card.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    simp [card, evenSymRankinCard_def]
  have hpol_zero : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → card.polarOrder s = 0 := by
    intro s hs hs1
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [hpol_eq, Ne.symm hs0, Ne.symm hs1]
  have hL_eq : ∀ s : ℂ, 1 < s.re → lFunction card s = LSeries card.coeff s := fun s hs ↦
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hs
      (hpol_zero s hs.le (by rintro rfl; norm_num at hs)) (hγ_ne s hs.le)
  have hL_ne_gt : ∀ s : ℂ, 1 < s.re → LSeries card.coeff s ≠ 0 := by
    intro s hs
    refine TauCeti.LSeries.LSeries_ne_zero_of_tsum_term_prime_pow_ne_zero
      (by rw [hcoeff]; exact evenSymRankinCoeff_one γ 1 1 1)
      (fun hm hn hcop ↦ by rw [hcoeff]; exact evenSymRankinCoeff_mul_of_coprime γ 1 1 1 hm hn hcop)
      (hgrowth.LSeriesSummable hs) fun p ↦ ?_
    have hpow_sum : Summable fun e : ℕ ↦
        evenSymLocalCoeff (γ p) 1 1 1 e * ((p : ℂ) ^ (-s)) ^ e := by
      have hsub := (hgrowth.LSeriesSummable hs).comp_injective
        (Nat.pow_right_injective p.prop.two_le)
      refine hsub.congr fun e ↦ ?_
      rw [Function.comp_apply, TauCeti.LSeries.term_pow p p.prop.ne_zero e,
        hcoeff, evenSymRankinCoeff_prime_pow γ 1 1 1 p.prop e]
      rw [Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one]
    have h1 := evenSymLocalPoly_mul_tsum_eq_one (γ p) 1 1 1 hpow_sum
    have htsum_eq : (∑' e : ℕ, LSeries.term card.coeff s ((p : ℕ) ^ e)) =
        ∑' e : ℕ, evenSymLocalCoeff (γ p) 1 1 1 e * ((p : ℂ) ^ (-s)) ^ e := by
      refine tsum_congr fun e ↦ ?_
      rw [TauCeti.LSeries.term_pow p p.prop.ne_zero e,
        hcoeff, evenSymRankinCoeff_prime_pow γ 1 1 1 p.prop e,
        Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one]
    rw [htsum_eq]
    exact right_ne_zero_of_mul_eq_one h1
  have hlogDeriv : ∀ s : ℂ, 1 < s.re →
      -deriv (lFunction card) s / lFunction card s =
        LSeries (fun n ↦ (evenSymRankinVonMangoldt γ 1 n : ℂ)) s := by
    intro s hs
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    have hderiv_eq : deriv (lFunction card) s = deriv (LSeries card.coeff) s :=
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hopen fun z hz ↦ hL_eq z hz)
    rw [hderiv_eq, hL_eq s hs]
    have habs : LSeries.abscissaOfAbsConv card.coeff < s.re :=
      (TauCeti.LFunctions.AnalyticLFunctionData.hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le
        |>.mp hgrowth).trans_lt (by exact_mod_cast hs)
    rw [LSeries_deriv habs]
    have hconv_L : LSeries (fun n ↦ (evenSymRankinVonMangoldt γ 1 n : ℂ)) s *
        LSeries card.coeff s = LSeries (fun n ↦ LSeries.logMul card.coeff n) s := by
      rw [← LSeries_convolution' (lSeriesSummable_evenSymRankinVonMangoldt hγ hgrowth hs)
        (hgrowth.LSeriesSummable hs)]
      congr 1; funext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.convolution, LSeries.logMul]
      · rw [LSeries.logMul, mul_comm]
        have hre_id := evenSymRankinCoeff_mul_log_eq_sum_divisors
          (fun p hp ↦ (hγ p hp).2.1) 1 hn0
        have hcc (m : ℕ) : card.coeff m = ((card.coeff m).re : ℂ) := by
          apply Complex.ext
          · simp
          · simpa [card, evenSymRankinCard_def] using
              evenSymRankinCoeff_diag_im (fun p hp ↦ (hγ p hp).2.1) 1 m
        rw [LSeries.convolution_def]
        dsimp only
        rw [Nat.sum_divisorsAntidiagonal
          (fun a b ↦ (evenSymRankinVonMangoldt γ 1 a : ℂ) * card.coeff b)]
        have hlog_n : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        rw [hcc n, hlog_n, ← Complex.ofReal_mul]
        have hsum_cast : (∑ d ∈ n.divisors, (evenSymRankinVonMangoldt γ 1 d : ℂ) *
            card.coeff (n / d)) =
            ((∑ d ∈ n.divisors, evenSymRankinVonMangoldt γ 1 d *
              (card.coeff (n / d)).re : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Complex.ofReal_mul]
          exact congr_arg _ (hcc (n / d))
        rw [hsum_cast, hcoeff]
        exact congr_arg Complex.ofReal hre_id.symm
    rw [neg_neg, ← hconv_L, mul_div_cancel_right₀ _ (hL_ne_gt s hs)]
  have hord1 : meromorphicOrderAt (lFunction card) 1 = (-1 : ℤ) := by
    have hpol1 : card.polarOrder 1 ≠ 0 := by simp [hpol_eq]
    rw [HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero hM hpol1]
    have hinv_ne : card.invGammaFactor 1 ≠ 0 := by
      have h1 := card.invGammaFactor_mul_gammaFactor (hγ_ne 1 le_rfl)
      exact left_ne_zero_of_mul_eq_one h1
    have hord_inv : analyticOrderNatAt card.invGammaFactor 1 = 0 := by
      have ha := card.analyticAt_invGammaFactor 1
      have h0 : analyticOrderAt card.invGammaFactor 1 = 0 :=
        ha.analyticOrderAt_eq_zero.mpr hinv_ne
      simp [analyticOrderNatAt, h0]
    change ((analyticOrderNatAt card.invGammaFactor 1 : ℤ) : WithTop ℤ) -
        ((card.polarOrder 1 : ℤ) : WithTop ℤ) = (-1 : ℤ)
    rw [hord_inv, hpol_eq]
    simp
  obtain ⟨g, hg_an, hg1, hfg⟩ :=
    (meromorphicOrderAt_eq_int_iff (meromorphic_lFunction card 1)).mp hord1
  let G : ℂ → ℂ := fun z ↦
    if z = 1 then -deriv g 1 / g 1 else -deriv (lFunction card) z / lFunction card z - 1 / (z - 1)
  have hG_cont : ContinuousOn G {z : ℂ | 1 ≤ z.re} := by
    intro z hz
    change 1 ≤ z.re at hz
    by_cases hz1 : z = 1
    · subst hz1
      have hcont_g : ContinuousAt (fun w : ℂ ↦ -deriv g w / g w) 1 :=
        ((hg_an.deriv.continuousAt.neg).div hg_an.continuousAt hg1)
      have hev : G =ᶠ[𝓝 1] fun w : ℂ ↦ -deriv g w / g w := by
        have hg_ne_ev : ∀ᶠ w in 𝓝 (1 : ℂ), g w ≠ 0 :=
          hg_an.continuousAt.eventually_ne hg1
        have hopen_an : ∀ᶠ w in 𝓝 (1 : ℂ), AnalyticAt ℂ g w :=
          hg_an.eventually_analyticAt
        rw [Filter.eventuallyEq_iff_exists_mem]
        obtain ⟨U, hU, hUfg⟩ := Filter.eventually_iff_exists_mem.mp hfg
        obtain ⟨V, hV, hVne⟩ := Filter.eventually_iff_exists_mem.mp hg_ne_ev
        obtain ⟨W, hW, hWan⟩ := Filter.eventually_iff_exists_mem.mp hopen_an
        rw [mem_nhdsWithin] at hU
        obtain ⟨U₀, hU₀_open, h1U₀, hU₀_sub⟩ := hU
        refine ⟨U₀ ∩ V ∩ W, Filter.inter_mem (Filter.inter_mem (hU₀_open.mem_nhds h1U₀) hV) hW,
          fun w hw ↦ ?_⟩
        by_cases hw1 : w = 1
        · subst hw1; simp [G]
        · have hwU₀ : w ∈ U₀ := hw.1.1
          have hwV : w ∈ V := hw.1.2
          have hwW : w ∈ W := hw.2
          have hgw_ne : g w ≠ 0 := hVne w hwV
          have hsub1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
          have heq_w : lFunction card =ᶠ[𝓝 w] fun u ↦ (u - 1)⁻¹ * g u := by
            filter_upwards [hU₀_open.mem_nhds hwU₀, isOpen_ne.mem_nhds hw1] with u hu hu1
            simpa [zpow_neg_one, smul_eq_mul] using hUfg u (hU₀_sub ⟨hu, hu1⟩)
          have hfw : lFunction card w = (w - 1)⁻¹ * g w := heq_w.self_of_nhds
          have hdw : deriv (lFunction card) w =
              -((w - 1) ^ 2)⁻¹ * g w + (w - 1)⁻¹ * deriv g w := by
            rw [heq_w.deriv_eq]
            have hd1 : HasDerivAt (fun u : ℂ ↦ (u - 1)⁻¹) (-((w - 1) ^ 2)⁻¹) w := by
              convert ((hasDerivAt_id' w).sub_const (1 : ℂ)).inv hsub1 using 1
              simp [neg_div, one_div]
            have hd2 : HasDerivAt g (deriv g w) w := (hWan w hwW).differentiableAt.hasDerivAt
            exact (hd1.mul hd2).deriv
          simp only [G, hw1, ↓reduceIte, hfw, hdw]
          field_simp [hsub1, hgw_ne]
          ring
      exact (hcont_g.congr hev.symm).continuousWithinAt
    · have han : AnalyticAt ℂ (lFunction card) z :=
        HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM
          (hpol_zero z hz hz1)
      have hne : lFunction card z ≠ 0 := by
        rcases eq_or_lt_of_le hz with hre | hre
        · exact hne1 z hre.symm hz1
        · rw [hL_eq z hre]; exact hL_ne_gt z hre
      have hcont : ContinuousAt
          (fun w : ℂ ↦ -deriv (lFunction card) w / lFunction card w - 1 / (w - 1)) z :=
        ((han.deriv.continuousAt.neg).div han.continuousAt hne).sub
          (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz1))
      have hev : G =ᶠ[𝓝 z]
          fun w : ℂ ↦ -deriv (lFunction card) w / lFunction card w - 1 / (w - 1) := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
        simp [G, hw]
      exact (hcont.congr hev.symm).continuousWithinAt
  have hG_eq : ∀ z : ℂ, 1 < z.re →
      G z = LSeries (fun n ↦ (evenSymRankinVonMangoldt γ 1 n : ℂ)) z - 1 / (z - 1) := by
    intro z hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    simp only [G, hz1, ↓reduceIte, hlogDeriv z hz]
  have hbigO := TauCeti.LSeries.isBigO_sum_Icc_norm_id_of_boundary
    (a := fun n ↦ (evenSymRankinVonMangoldt γ 1 n : ℂ)) (A := 1) (G := G)
    (fun n ↦ Complex.zero_le_real.mpr (evenSymRankinVonMangoldt_nonneg γ 1 n))
    hG_cont hG_eq
    (fun σ hσ ↦ lSeriesSummable_evenSymRankinVonMangoldt hγ hgrowth (by simpa using hσ))
  obtain ⟨C₀, hC₀⟩ := hbigO.bound
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hC₀
  set T : ℝ := max T₀ 1
  set D : ℝ := max (max C₀ 0) (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, evenSymRankinVonMangoldt γ 1 n)
  refine ⟨D, le_trans (le_max_right C₀ 0) (le_max_left _ _), fun t ht ↦ ?_⟩
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, evenSymRankinVonMangoldt γ 1 n =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖(evenSymRankinVonMangoldt γ 1 n : ℂ)‖ :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _)]
  by_cases htT : T ≤ t
  · have h := hT₀ t ((le_max_left T₀ 1).trans htT)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (zero_le_one.trans ht), ← hsum_eq] at h
    have hC₀D : C₀ ≤ D := (le_max_left C₀ 0).trans (le_max_left _ _)
    nlinarith
  · push Not at htT
    have hmono : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, evenSymRankinVonMangoldt γ 1 n ≤
        ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, evenSymRankinVonMangoldt γ 1 n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_mono htT.le))
        fun n _ _ ↦ evenSymRankinVonMangoldt_nonneg _ _ _
    have hD1 : ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, evenSymRankinVonMangoldt γ 1 n ≤ D := le_max_right _ _
    have hD0 : 0 ≤ D := le_trans (le_max_right C₀ 0) (le_max_left _ _)
    nlinarith

/-- **Unconditional deduction of Selberg orthogonality (`liuWangYe_sl3_prime_sq_sum`)** from the
$(1, 1, 1, 1)$ Rankin–Selberg card and $p^{1/4}$ local Satake bounds. -/
theorem prime_sq_sum_log_log_of_evenSymRankinSelberg {ϕ : HeckeWhittakerForm}
    (hjs : SatisfiesJacquetShalika ϕ) {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → γ p ≠ 0 ∧ (‖γ p‖ = 1 ∨ (γ p).im = 0) ∧
      ϕ.coeff p 1 = γ p + 1 + (γ p)⁻¹ ∧
      ‖γ p‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) ∧ ‖(γ p)⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ))
    (hgrowth : (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasAverageCoefficientGrowth)
    (hD : (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasDirichletAgreement)
    (hM : (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).HasMeromorphicContinuation)
    (hne1 : ∀ s : ℂ, s.re = 1 → s ≠ 1 →
      lFunction (evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)) s ≠ 0)
    (hLandau : ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x →
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((evenSymRankinCard ϕ γ 1 1 (1 : DirichletCharacter ℂ 1)).coeff n).re) - κ * x| ≤
          C * x ^ (1 - δ)) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
          ((ϕ.coeff p 1).re) ^ 2 / (p : ℝ)) - Real.log (Real.log x)| ≤ C := by
  have hγ4 : ∀ p : ℕ, p.Prime → γ p ≠ 0 ∧ (‖γ p‖ = 1 ∨ (γ p).im = 0) ∧
      ‖γ p‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) ∧ ‖(γ p)⁻¹‖ ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
    fun p hp ↦ ⟨(hγ p hp).1, (hγ p hp).2.1, (hγ p hp).2.2.2.1, (hγ p hp).2.2.2.2⟩
  obtain ⟨D, hD0, hCheb⟩ := chebyshev_linear_of_rankinSelberg_card hjs hγ4 hgrowth hD hM hne1
  obtain ⟨κ, δ, C_L, hκ, hδ0, hδ1, hCL0, hL⟩ := hLandau
  have hL' : ∀ y : ℝ, 1 ≤ y →
      |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1) n).re) - κ * y| ≤
        C_L * y ^ (1 - δ) := by
    simpa only [evenSymRankinCard_def] using hL
  obtain ⟨M₁, hM₁0, hMert⟩ := mertens_first_of_convolution_and_landau
    (c := fun n ↦ (evenSymRankinCoeff γ 1 1 (1 : DirichletCharacter ℂ 1) n).re)
    (Λ := evenSymRankinVonMangoldt γ 1)
    (fun n ↦ evenSymRankinCoeff_diag_nonneg (fun p hp ↦ (hγ p hp).2.1) 1 n)
    (fun n ↦ evenSymRankinVonMangoldt_nonneg γ 1 n)
    (fun n hn ↦ evenSymRankinCoeff_mul_log_eq_sum_divisors
      (fun p hp ↦ (hγ p hp).2.1) 1 hn)
    hκ hδ0 hδ1 hCL0 hD0 hL' hCheb
  have htail_sum := summable_nonprime_evenSymRankinVonMangoldt_div hγ4 hgrowth
  set T : ℝ := ∑' n : ℕ, if n.Prime then (0 : ℝ) else evenSymRankinVonMangoldt γ 1 n / (n : ℝ)
  have hT0 : 0 ≤ T := tsum_nonneg fun n ↦ by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _) (Nat.cast_nonneg n)
  let w : ℕ → ℝ := fun n ↦
    if n.Prime then ((ϕ.coeff n 1).re) ^ 2 * Real.log (n : ℝ) / (n : ℝ) else 0
  have hw_prime (p : ℕ) (hp : p.Prime) :
      evenSymRankinVonMangoldt γ 1 p / (p : ℝ) =
        ((ϕ.coeff p 1).re) ^ 2 * Real.log (p : ℝ) / (p : ℝ) := by
    have h := evenSymRankinVonMangoldt_prime_pow γ 1 hp one_pos
    rw [pow_one] at h
    rw [h]
    have hS : evenSymPowerSum (γ p) 1 1 = ϕ.coeff p 1 := by
      rw [evenSymPowerSum_def, Fin.sum_univ_three, (hγ p hp).2.2.1]
      simp only [evenSymSatake_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero, pow_one,
        show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
      ring
    rw [hS]
  have hMert_prime : ∀ t : ℝ, 2 ≤ t →
      |(∑ k ∈ Finset.Icc 2 ⌊t⌋₊, w k) - Real.log t| ≤ M₁ + T := by
    intro t ht
    have h1 := hMert t (one_le_two.trans ht)
    have hsplit : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, evenSymRankinVonMangoldt γ 1 n / (n : ℝ) =
        (∑ k ∈ Finset.Icc 2 ⌊t⌋₊, w k) +
          ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
            (if n.Prime then 0 else evenSymRankinVonMangoldt γ 1 n / (n : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊t⌋₊) Nat.Prime]
      congr 1
      · have hflt :
            (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime = (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨⟨hp.two_le, h⟩, hp⟩, fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨⟨hp.one_le, h⟩, hp⟩⟩
        rw [hflt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [w]; split_ifs with hk
        · exact hw_prime k hk
        · rfl
      · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> rfl
    have htail_le : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
        (if n.Prime then (0 : ℝ) else evenSymRankinVonMangoldt γ 1 n / (n : ℝ)) ≤ T :=
      htail_sum.sum_le_tsum _ fun n _ ↦ by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _) (Nat.cast_nonneg n)
    have htail_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
        (if n.Prime then (0 : ℝ) else evenSymRankinVonMangoldt γ 1 n / (n : ℝ)) :=
      Finset.sum_nonneg fun n _ ↦ by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (evenSymRankinVonMangoldt_nonneg _ _ _) (Nat.cast_nonneg n)
    rw [hsplit] at h1; rw [abs_le] at h1 ⊢; constructor <;> linarith
  obtain ⟨B, hB⟩ := TauCeti.exists_abs_sum_Icc_div_log_sub_log_log_sub_le hMert_prime
  refine ⟨|B| + 2 * (M₁ + T) / Real.log 2, fun x hx ↦ ?_⟩
  have hsum_eq : ∑ k ∈ Finset.Icc 2 ⌊x⌋₊, w k / Real.log (k : ℝ) =
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ((ϕ.coeff p 1).re) ^ 2 / (p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w]; split_ifs with hk
    · have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp [hlogk]
    · simp
  have hBx := hB x hx
  rw [hsum_eq] at hBx
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hdiv_le : 2 * (M₁ + T) / Real.log x ≤ 2 * (M₁ + T) / Real.log 2 :=
    div_le_div_of_nonneg_left (by positivity) hlog2 (Real.log_le_log two_pos hx)
  have htri := abs_add_le
    ((∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ((ϕ.coeff p 1).re) ^ 2 / (p : ℝ)) -
      Real.log (Real.log x) - B) B
  rw [sub_add_cancel] at htri
  linarith

end TransferTheorems

/-! ### 2. Unconditional Riemann-Zeta Base Case and Sharpness Witnesses -/

section BaseCaseAndWitnesses

/-- Unconditional base-case verification of all six analytic properties of
`sl3MaassCuspForm_evenSymRankinSelberg` at $(k, k', q, \chi) = (0, 0, 1, 1)$ (reducing to the
Riemann zeta function $\zeta(s)$). -/
theorem evenSymRankinCard_zero_zero_one_props (ϕ : HeckeWhittakerForm) (γ : ℕ → ℂ) :
    let D := evenSymRankinCard ϕ γ 0 0 (1 : DirichletCharacter ℂ 1)
    D.HasAverageCoefficientGrowth ∧
      D.HasDirichletAgreement ∧
      D.HasMeromorphicContinuation ∧
      IsSelfDual D ∧
      (∀ s : ℂ, s.re = 1 → s ≠ 1 → lFunction D s ≠ 0) ∧
      (∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧
        ∀ x : ℝ, 1 ≤ x →
          |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (D.coeff n).re) - κ * x| ≤ C * x ^ (1 - δ)) := by
  intro D
  let Z : TauCeti.LFunctions.AnalyticLFunctionData :=
    { TauCeti.LFunctions.riemannZetaData with
      completed := toMeromorphicNFOn completedRiemannZeta Set.univ }
  have hZ_coeff : Z.coeff = TauCeti.LFunctions.riemannZetaData.coeff := rfl
  have hZ_cond : Z.conductor = 1 := TauCeti.LFunctions.riemannZetaData_conductor
  have hZ_gR : Z.gammaR = {0} := TauCeti.LFunctions.riemannZetaData_gammaR
  have hZ_gC : Z.gammaC = 0 := TauCeti.LFunctions.riemannZetaData_gammaC
  have hZ_rn : Z.rootNumber = 1 := TauCeti.LFunctions.riemannZetaData_rootNumber
  have hZ_comp : Z.completed = toMeromorphicNFOn completedRiemannZeta Set.univ := rfl
  have hZ_pol : Z.polarOrder = TauCeti.LFunctions.riemannZetaData.polarOrder := rfl
  have hZ_gf (s : ℂ) : Z.gammaFactor s = Complex.Gammaℝ s := by
    simp [TauCeti.LFunctions.AnalyticLFunctionData.gammaFactor_def, hZ_gR, hZ_gC]
  have hD_eq : D = Z := by
    have hcoeff : evenSymRankinCoeff γ 0 0 (1 : DirichletCharacter ℂ 1) =
        TauCeti.LFunctions.riemannZetaData.coeff := funext fun n ↦
      (evenSymRankinCoeff_zero_zero_one γ n).trans
        (TauCeti.LFunctions.riemannZetaData_coeff n).symm
    have hgammaR : evenSymGammaR ϕ 0 0 = {0} := by
      have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)).val = {(0, 0)} := by decide
      simp [evenSymGammaR_def, huniv]
    have hcomp : D.completed = toMeromorphicNFOn completedRiemannZeta Set.univ := by
      have h1 := congr_arg TauCeti.LFunctions.AnalyticLFunctionData.completed
        TauCeti.LFunctions.ofSeries_riemannZetaData
      dsimp only at h1
      rw [← h1]
      simp only [D, evenSymRankinCard_def,
        TauCeti.LFunctions.AnalyticLFunctionData.ofSeries_completed,
        TauCeti.LFunctions.AnalyticLFunctionData.gammaFactor_def,
        TauCeti.LFunctions.AnalyticLFunctionData.ofSeries_gammaR,
        TauCeti.LFunctions.AnalyticLFunctionData.ofSeries_gammaC,
        TauCeti.LFunctions.riemannZetaData_conductor, TauCeti.LFunctions.riemannZetaData_gammaR,
        TauCeti.LFunctions.riemannZetaData_gammaC]
      congr 1; funext s; simp [hcoeff, hgammaR]
    apply TauCeti.LFunctions.AnalyticLFunctionData.ext
    · simpa only [D, evenSymRankinCard_def, hZ_coeff] using hcoeff
    · rw [hZ_cond]; apply Subtype.ext; simp [D, evenSymRankinCard_def]
    · simpa only [D, evenSymRankinCard_def, hZ_gR] using hgammaR
    · simp [D, evenSymRankinCard_def, hZ_gC]
    · simp [D, evenSymRankinCard_def, hZ_rn]
    · exact hcomp
    · simp [D, evenSymRankinCard_def, hZ_pol]
  have hMZ := TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
  have hDZ := TauCeti.LFunctions.riemannZetaData_hasDirichletAgreement
  have hnf_ev (p : ℂ) :
      toMeromorphicNFOn completedRiemannZeta Set.univ =ᶠ[𝓝[≠] p] completedRiemannZeta := by
    simpa only [TauCeti.LFunctions.riemannZetaData_completed] using
      hMZ.meromorphic.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ p)
  have hnf_apply (p : ℂ) (hp : TauCeti.LFunctions.riemannZetaData.polarOrder p = 0) :
      toMeromorphicNFOn completedRiemannZeta Set.univ p = completedRiemannZeta p := by
    simpa only [TauCeti.LFunctions.riemannZetaData_completed] using
      TauCeti.toMeromorphicNFOn_apply_of_analyticAt hMZ.meromorphic (hMZ.analyticAt p hp)
  have hM : D.HasMeromorphicContinuation := by
    rw [hD_eq]
    refine ⟨(meromorphicNFOn_toMeromorphicNFOn completedRiemannZeta Set.univ).meromorphicOn
      |> meromorphicOn_univ.mp, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hZ_comp, meromorphicOrderAt_congr (hnf_ev p)]
      simpa only [TauCeti.LFunctions.riemannZetaData_completed] using hMZ.meromorphicOrderAt_eq p hp
    · have han : AnalyticAt ℂ completedRiemannZeta p := by
        simpa only [TauCeti.LFunctions.riemannZetaData_completed] using hMZ.analyticAt p hp
      have hev := (meromorphicNFOn_toMeromorphicNFOn completedRiemannZeta Set.univ
        (Set.mem_univ p)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds han.meromorphicNFAt |>.mp
        (hnf_ev p)
      exact han.congr hev.symm
  have hDir : D.HasDirichletAgreement := by
    rw [hD_eq]
    refine ⟨hDZ.coeff_one, ?_, fun s hs ↦ ?_⟩
    · simp [TauCeti.LFunctions.AnalyticLFunctionData.degree_def, hZ_gR, hZ_gC]
    · have hp : TauCeti.LFunctions.riemannZetaData.polarOrder s = 0 := by
        have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
        have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
        simp [Ne.symm h0, Ne.symm h1]
      rw [hZ_comp, hnf_apply s hp, hZ_cond, hZ_gf, hZ_coeff]
      simpa only [TauCeti.LFunctions.riemannZetaData_completed,
        TauCeti.LFunctions.riemannZetaData_conductor,
        TauCeti.LFunctions.riemannZetaData_gammaFactor] using hDZ.completed_eq s hs
  refine ⟨?_, hDir, hM, ?_, ?_, ?_⟩
  · rw [hD_eq]
    apply TauCeti.LFunctions.AnalyticLFunctionData.hasAverageCoefficientGrowth_of_norm_coeff_le
    exact ⟨1, fun n hn ↦ by simp [hZ_coeff, hn]⟩
  · rw [hD_eq, isSelfDual_iff]
    apply TauCeti.LFunctions.AnalyticLFunctionData.ext
    · funext n; simp [hZ_coeff]
    · simp [hZ_cond]
    · simp [hZ_gR]
    · simp [hZ_gC]
    · simp [hZ_rn]
    · funext s
      simp only [TauCeti.LFunctions.AnalyticLFunctionData.dual_completed_apply, hZ_comp]
      by_cases hs : s = 0 ∨ s = 1
      · have hcs : conj s = s := by rcases hs with rfl | rfl <;> simp
        have hpol : TauCeti.LFunctions.riemannZetaData.polarOrder s ≠ 0 := by
          rcases hs with rfl | rfl <;> simp
        have hord : meromorphicOrderAt completedRiemannZeta s ≠ 0 := by
          rw [← TauCeti.LFunctions.riemannZetaData_completed, hMZ.meromorphicOrderAt_eq s hpol]
          rcases hs with rfl | rfl <;> simp
        have hnf : toMeromorphicNFOn completedRiemannZeta Set.univ s = 0 := by
          have h1 := (meromorphicNFOn_toMeromorphicNFOn completedRiemannZeta Set.univ
            (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff
          have hord' : meromorphicOrderAt (toMeromorphicNFOn completedRiemannZeta Set.univ) s ≠ 0 :=
            (meromorphicOrderAt_congr (hnf_ev s)).symm ▸ hord
          by_contra hne; exact hord' (h1.mpr hne)
        rw [hcs, hnf, map_zero]
      · push Not at hs
        have hpol : TauCeti.LFunctions.riemannZetaData.polarOrder s = 0 := by
          simp [Ne.symm hs.1, Ne.symm hs.2]
        have hpolc : TauCeti.LFunctions.riemannZetaData.polarOrder (conj s) = 0 := by
          have hc0 : conj s ≠ 0 := fun h ↦ hs.1 (by simpa using congr_arg conj h)
          have hc1 : conj s ≠ 1 := fun h ↦ hs.2 (by simpa using congr_arg conj h)
          simp [Ne.symm hc0, Ne.symm hc1]
        rw [hnf_apply _ hpolc, hnf_apply _ hpol, completedRiemannZeta_conj, Complex.conj_conj]
    · ext s
      rw [TauCeti.LFunctions.AnalyticLFunctionData.dual_polarOrder_apply, hZ_pol,
        ← TauCeti.LFunctions.AnalyticLFunctionData.dual_polarOrder_apply,
        TauCeti.LFunctions.riemannZetaData_dual]
  · intro s hs hs1
    have hpolZ : TauCeti.LFunctions.riemannZetaData.polarOrder s = 0 := by
      have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
      simp [Ne.symm hs0, Ne.symm hs1]
    have hpol : D.polarOrder s = 0 := by rw [hD_eq, hZ_pol]; exact hpolZ
    have hγ : D.gammaFactor s ≠ 0 := by
      rw [hD_eq, hZ_gf]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hcomp_eq : D.completed s = completedRiemannZeta s := by
      rw [hD_eq, hZ_comp]; exact hnf_apply s hpolZ
    rw [HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hpol, hcomp_eq]
    have hcond : ((D.conductor : ℕ) : ℂ) = 1 := by rw [hD_eq, hZ_cond]; simp
    have hinv : D.invGammaFactor s = (Complex.Gammaℝ s)⁻¹ := by
      have h1 := D.invGammaFactor_mul_gammaFactor hγ
      rw [hD_eq] at h1 ⊢; rw [hZ_gf] at h1; exact eq_inv_of_mul_eq_one_left h1
    rw [hcond, Complex.one_cpow, one_mul, hinv]
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    rw [show (Complex.Gammaℝ s)⁻¹ * completedRiemannZeta s = riemannZeta s by
      rw [riemannZeta_def_of_ne_zero hs0, inv_mul_eq_div]]
    exact riemannZeta_ne_zero_of_one_le_re (by linarith)
  · refine ⟨1, 1 / 2, 1, one_pos, by norm_num, by norm_num, zero_le_one, fun x hx ↦ ?_⟩
    have hsum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (D.coeff n).re = (⌊x⌋₊ : ℝ) := by
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (D.coeff n).re = 1 := fun n hn ↦ by
        rw [hD_eq, hZ_coeff]
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [ArithmeticFunction.zeta_apply, hn0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]; simp
    rw [hsum, one_mul, one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have h1 : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := abs_le.mpr
      ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le (zero_le_one.trans hx)]⟩
    exact h1.trans (Real.one_le_rpow hx (by norm_num))

/-- Sharpness counterexample for analytic cuspidality: the self-dual algebraic Hecke form
`HeckeWhittakerForm.unit` admits no Satake map $\gamma$ satisfying the conclusion of
`sl3MaassCuspForm_evenSymRankinSelberg`, showing that `IsSL3MaassCuspForm` cannot be weakened to
`IsSL3HeckeMaassCuspForm`. -/
theorem not_evenSymRankinSelberg_of_unit :
    HeckeWhittakerForm.unit.dual = HeckeWhittakerForm.unit ∧
      IsSL3HeckeMaassCuspForm HeckeWhittakerForm.unit ∧
      ¬ ∃ γ : ℕ → ℂ,
        (∀ p : ℕ, p.Prime →
          γ p ≠ 0 ∧ (‖γ p‖ = 1 ∨ (γ p).im = 0) ∧
            HeckeWhittakerForm.unit.coeff p 1 = γ p + 1 + (γ p)⁻¹) ∧
        ∀ (k k' : Fin 3) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive → χ (-1) = 1 → χ ^ 2 = 1 →
            let D := evenSymRankinCard HeckeWhittakerForm.unit γ k k' χ
            D.HasAverageCoefficientGrowth ∧
            D.HasDirichletAgreement ∧
            D.HasMeromorphicContinuation ∧
            IsSelfDual D ∧
            (∀ s : ℂ, s.re = 1 → s ≠ 1 → lFunction D s ≠ 0) ∧
            (k = k' ∧ q = 1 →
              ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧
                ∀ x : ℝ, 1 ≤ x →
                  |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (D.coeff n).re) - κ * x| ≤
                    C * x ^ (1 - δ)) := by
  have hdual : HeckeWhittakerForm.unit.dual = HeckeWhittakerForm.unit := by
    ext g
    · simp only [HeckeWhittakerForm.dual_waveFn, dualAutomorphicWave_apply,
        HeckeWhittakerForm.unit_waveFn]
    · simp only [HeckeWhittakerForm.dual_ν₁, HeckeWhittakerForm.unit_ν₂,
        HeckeWhittakerForm.unit_ν₁]
    · simp only [HeckeWhittakerForm.dual_ν₂, HeckeWhittakerForm.unit_ν₁,
        HeckeWhittakerForm.unit_ν₂]
    · simp only [HeckeWhittakerForm.dual_coeff, HeckeWhittakerForm.unit_coeff, and_comm]
  refine ⟨hdual, inferInstance, ?_⟩
  rintro ⟨γ, hγ, hRS⟩
  have h1prim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    exact Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
  have h1even : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
  have h1sq : (1 : DirichletCharacter ℂ 1) ^ 2 = 1 := one_pow 2
  have h22 := hRS ⟨2, by decide⟩ ⟨2, by decide⟩ (1 : DirichletCharacter ℂ 1) h1prim h1even h1sq
  have h11 := hRS ⟨1, by decide⟩ ⟨1, by decide⟩ (1 : DirichletCharacter ℂ 1) h1prim h1even h1sq
  have hlog := prime_sq_sum_log_log_of_evenSymRankinSelberg satisfiesJacquetShalika_unit
    (fun p hp ↦ by
      have hbd := norm_satake_le_rpow_quarter_of_hasAverageCoefficientGrowth h22.1 hp (hγ p hp).1
      exact ⟨(hγ p hp).1, (hγ p hp).2.1, (hγ p hp).2.2, hbd.1, hbd.2⟩)
    h11.1 h11.2.1 h11.2.2.1 h11.2.2.2.2.1 (h11.2.2.2.2.2 ⟨rfl, rfl⟩)
  obtain ⟨C, hC⟩ := hlog
  set M : ℝ := max C 1 + 1
  have hM2 : (2 : ℝ) ≤ M := by dsimp [M]; linarith [le_max_right C 1]
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 1]
  set x : ℝ := Real.exp (Real.exp M)
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    linarith [Real.add_one_le_exp (Real.exp M)]
  have hzero : (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
      ((HeckeWhittakerForm.unit.coeff p 1).re) ^ 2 / (p : ℝ)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      simp [HeckeWhittakerForm.unit_coeff, (Finset.mem_filter.mp hp).2.ne_one]
  have hxC := hC x hx2
  rw [hzero, zero_sub, abs_neg, Real.log_exp, Real.log_exp, abs_of_pos (by linarith)] at hxC
  linarith

/-- Sharpness counterexample for self-duality: a form with non-real prime eigenvalue
$\lambda(2, 1) = i$ admits no unitary self-dual Satake parameter $\gamma(2)$ satisfying
$\lambda(2, 1) = \gamma(2) + 1 + \gamma(2)^{-1}$. -/
theorem not_evenSymSatake_of_nonreal_coeff :
    ∃ ϕ : HeckeWhittakerForm,
      ¬ ∃ z : ℂ, z ≠ 0 ∧ (‖z‖ = 1 ∨ z.im = 0) ∧ ϕ.coeff 2 1 = z + 1 + z⁻¹ := by
  let ϕ₀ : HeckeWhittakerForm :=
    ⟨fun _ ↦ 0, fun _ _ ↦ rfl, 0, 0, fun m n ↦ if m = 2 ∧ n = 1 then Complex.I else 0⟩
  refine ⟨ϕ₀, ?_⟩
  rintro ⟨z, _, hu, hcoeff⟩
  have hS : evenSymPowerSum z 1 1 = ϕ₀.coeff 2 1 := by
    rw [evenSymPowerSum_def, Fin.sum_univ_three, hcoeff]
    simp only [evenSymSatake_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero, pow_one,
      show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
    ring
  have him := evenSymPowerSum_im_eq_zero hu 1 1
  rw [hS] at him
  simp [ϕ₀] at him

end BaseCaseAndWitnesses

/-! ### 3. Canonical General Even-Adjoint Rankin–Selberg Megatheorem -/

section EvenSymRankinSelbergMegatheorem

/-- **Even-adjoint Rankin–Selberg analytic theory for self-dual $\mathrm{SL}_3(\mathbb{Z})$
Hecke–Maass cusp forms** (Gelbart–Jacquet 1978, *Ann. Sci. École Norm. Sup.* 11, 471–542;
Jacquet–Shalika 1981, *Amer. J. Math.* 103, 499–558 & 777–815; Shahidi 1981, *Amer. J. Math.* 103,
297–355; Jacquet–Piatetski-Shapiro–Shalika 1983, *Amer. J. Math.* 105, 367–464; Ginzburg–Rallis–
Soudry 1999, *Ann. of Math.* 150, 807–866; Kim 2003, *J. Amer. Math. Soc.* 16, 139–183;
Chandrasekharan–Narasimhan 1962, *Ann. of Math.* 76, 93–136; Ramakrishnan 2014, *Indian J. Pure
Appl. Math.* 45, 777–785; Goldfeld 2006, *Automorphic Forms and $L$-Functions for the Group
$\mathrm{GL}(n, \mathbb{R})$*):

Every self-dual normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form $\phi$ admits
a unitary local Satake parameter map $\gamma : \mathbb{N} \to \mathbb{C}$ generating
$\lambda_\phi(p, 1) = \gamma(p) + 1 + \gamma(p)^{-1}$ at every prime $p$ such that, for all even
adjoint degrees $k, k' \in \mathrm{Fin}\,3$ ($\mathbf{1}$, $\phi = \mathrm{Ad}(f)$, and
$\mathrm{Ad}^4(f)$) and every primitive even quadratic Dirichlet character $\chi \pmod q$
($q \ge 1$), the Rankin–Selberg card $D = \mathrm{evenSymRankinCard}\,\phi\,\gamma\,k\,k'\,\chi$
satisfies `HasAverageCoefficientGrowth`, `HasDirichletAgreement`, `HasMeromorphicContinuation`,
`IsSelfDual`, nonvanishing of `lFunction D` on $\{\mathrm{Re}\,s = 1,\, s \neq 1\}$, and
(when $k = k'$ and $q = 1$) Landau's power-saving partial-sum asymptotic. -/
megatheorem sl3MaassCuspForm_evenSymRankinSelberg :
    ∀ (ϕ : HeckeWhittakerForm) [IsSL3MaassCuspForm ϕ], ϕ.dual = ϕ →
      ∃ γ : ℕ → ℂ,
        (∀ p : ℕ, p.Prime →
          γ p ≠ 0 ∧ (‖γ p‖ = 1 ∨ (γ p).im = 0) ∧
            ϕ.coeff p 1 = γ p + 1 + (γ p)⁻¹) ∧
        ∀ (k k' : Fin 3) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive → χ (-1) = 1 → χ ^ 2 = 1 →
            let D := evenSymRankinCard ϕ γ k k' χ
            D.HasAverageCoefficientGrowth ∧
            D.HasDirichletAgreement ∧
            D.HasMeromorphicContinuation ∧
            IsSelfDual D ∧
            (∀ s : ℂ, s.re = 1 → s ≠ 1 → lFunction D s ≠ 0) ∧
            (k = k' ∧ q = 1 →
              ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧
                ∀ x : ℝ, 1 ≤ x →
                  |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (D.coeff n).re) - κ * x| ≤
                    C * x ^ (1 - δ))

end EvenSymRankinSelbergMegatheorem

end PaperLib.AutomorphicForm
