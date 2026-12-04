module

public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex

/-!
# Height-One Multiple Zeta Star Identity, Euler's Weight-Three Sum, and Zeta Bounds

This module proves three self-contained identities and estimates for multiple zeta star values,
harmonic Dirichlet series, and special values of the Riemann zeta function:
* the height-one multiple zeta star evaluation
  $\zeta^\ast(2, \{1\}^r) = (r + 1)\,\zeta(r + 2)$ for every $r \in \mathbb{N}$ (proved via the
  Arakawa--Kaneko Mellin integral representation and dominated convergence interchange), together
  with its complex and real `riemannZeta` aliases;
* Euler's weight-$3$ harmonic identity
  $\sum_{n=1}^\infty \frac{H_n}{n^2} = 2\,\zeta(3)$ (proved via Fubini interchange on
  $\mathbb{N} \times \mathbb{N}$ applied to $\frac{1}{(a+1)(b+1)(a+b+2)}$);
* concrete elementary lower and upper bounds on $\zeta(2)$, $\zeta(3)$, $\zeta(s)$ ($s \ge 2$),
  and $3\,\zeta(4)$ via partial sums and telescoping comparison series.

## Main declarations

- `MultipleZeta.multipleZetaStar_two_cons_replicate`: height-one evaluation
  $\zeta^\ast(2, \{1\}^r) = (r + 1)\sum_{n=0}^\infty \frac{1}{(n+1)^{r+2}}$
- `MultipleZeta.multipleZetaStar_two_cons_replicate_eq_riemannZeta`,
  `MultipleZeta.multipleZetaStar_two_cons_replicate_eq_re_riemannZeta`: complex and real
  `riemannZeta` formulations of the height-one evaluation
- `MultipleZeta.sum_harmonic_div_sq_eq_two_mul_zeta_three`: Euler's weight-$3$ harmonic identity
  $\sum_{n=0}^\infty \frac{H_{n+1}}{(n+1)^2} = 2\sum_{n=0}^\infty \frac{1}{(n+1)^3}$
- `MultipleZeta.inv_succ_le_tsum_inv_sq_tail`, `MultipleZeta.tsum_inv_sq_tail_le_inv_succ`:
  general telescoping lower and upper bounds
  $\frac{1}{k+1} \le \sum_{m=0}^\infty \frac{1}{(m+k+1)^2}$ and
  $\sum_{m=0}^\infty \frac{1}{(m+k+2)^2} \le \frac{1}{k+1}$ for every $k \in \mathbb{N}$
- `MultipleZeta.thirteen_div_eight_lt_tsum_inv_sq`,
  `MultipleZeta.tsum_inv_sq_lt_five_div_three`: elementary bounds
  $\frac{13}{8} < \sum_{n=0}^\infty \frac{1}{(n+1)^2} < \frac{5}{3}$
- `MultipleZeta.nineteen_div_sixteen_lt_tsum_inv_cube`: elementary lower bound
  $\frac{19}{16} < \sum_{n=0}^\infty \frac{1}{(n+1)^3}$
- `MultipleZeta.one_lt_tsum_inv_pow`: strict lower bound $1 < \sum_{n=0}^\infty \frac{1}{(n+1)^s}$
  for every integer $s \ge 2$
- `MultipleZeta.three_lt_three_mul_tsum_inv_pow_four`: strict lower bound
  $3 < 3\sum_{n=0}^\infty \frac{1}{(n+1)^4}$
-/

namespace MultipleZeta

open Filter MeasureTheory Set
open scoped Topology Nat

/-! ### Common Summability and Telescoping Helpers -/

section Helpers

private lemma summable_one_div_succ_pow {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ s)) := by
  have h := ((Real.summable_nat_pow_inv (p := s)).mpr (by omega)).comp_injective
    (add_left_injective 1)
  simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using h

private lemma cast_harmonic_eq_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, 1 / (i + 1 : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  rw [one_div]

private lemma hasSum_inv_add_sub_inv_add (k d : ℕ) :
    HasSum
      (fun m : ℕ ↦ 1 / ((m + k : ℝ) + 1) - 1 / ((m + k + d : ℝ) + 2))
      (∑ j ∈ Finset.range (d + 1), 1 / ((k + j : ℝ) + 1)) := by
  let g : ℕ → ℝ := fun m ↦ 1 / ((m + k : ℝ) + 1) - 1 / ((m + k + d : ℝ) + 2)
  let L : ℝ := ∑ j ∈ Finset.range (d + 1), 1 / ((k + j : ℝ) + 1)
  have hg0 : ∀ m : ℕ, 0 ≤ g m := fun m ↦ sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  let u : ℕ → ℝ := fun n ↦ 1 / ((k + n : ℝ) + 1)
  have hpartial : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, g m) =
        L - ∑ j ∈ Finset.range (d + 1), 1 / ((N + k + j : ℝ) + 1) := by
    intro N
    have h1 := Finset.sum_range_add u N (d + 1)
    have h2 := Finset.sum_range_add u (d + 1) N
    rw [Nat.add_comm (d + 1) N] at h2
    have hsub : (∑ m ∈ Finset.range N, g m) =
        (∑ m ∈ Finset.range N, u m) - ∑ m ∈ Finset.range N, u (d + 1 + m) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [u]; ring_nf
      · exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [u]; push_cast; ring_nf
    have htail : (∑ j ∈ Finset.range (d + 1), u (N + j)) =
        ∑ j ∈ Finset.range (d + 1), 1 / ((N + k + j : ℝ) + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [u]; push_cast; ring_nf
    linarith
  have htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, g m) atTop (𝓝 L) := by
    simp_rw [hpartial]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        Tendsto (fun N : ℕ ↦ 1 / ((N + k + j : ℝ) + 1)) atTop (𝓝 0) := fun j _ ↦ by
      have hden : Tendsto (fun N : ℕ ↦ (N : ℝ) + ((k : ℝ) + (j : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [add_assoc] using tendsto_const_nhds.div_atTop hden
    have hzero : Tendsto
        (fun N : ℕ ↦ ∑ j ∈ Finset.range (d + 1), 1 / ((N + k + j : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (d + 1)) hterm
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hmono : Monotone (fun N : ℕ ↦ ∑ m ∈ Finset.range N, g m) :=
    monotone_nat_of_le_succ fun N ↦ by rw [Finset.sum_range_succ]; linarith [hg0 N]
  have hle : ∀ N : ℕ, (∑ m ∈ Finset.range N, g m) ≤ L := fun N ↦
    ge_of_tendsto (f := fun M : ℕ ↦ ∑ m ∈ Finset.range M, g m) htend
      (eventually_atTop.mpr ⟨N, fun _ hNM ↦ hmono hNM⟩)
  exact (summable_of_sum_range_le hg0 hle).hasSum_iff_tendsto_nat.mpr htend

end Helpers

/-! ### Height-One Multiple Zeta Star Identity -/

section HeightOne

private lemma eqOn_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    EqOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u)))
      (fun u : ℝ ↦ (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k)) (Ioi 0) := fun u _ ↦ by
  dsimp only
  rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹) (Real.exp (-(b * u))),
    mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm]

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr (by simpa only [mul_zero] using hgamma)
  exact IntegrableOn.congr_fun (hcomp.const_mul ((b ^ k)⁻¹))
    (eqOn_pow_mul_exp_neg_mul k hb).symm measurableSet_Ioi

private lemma integral_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) = (k ! : ℝ) / b ^ (k + 1) := by
  have hgamma : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k ! : ℝ) := by
    simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
      (Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)).symm
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_pow_mul_exp_neg_mul k hb),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul, hgamma, pow_succ, div_eq_mul_inv, mul_inv]
  ring

private lemma tsum_pow_mul_exp_neg_succ_mul (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t ^ (r + 1) * Real.exp (-((n + 1 : ℝ) * t))) =
      t ^ (r + 1) / (Real.exp t - 1) := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_sub_ne : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne'
  simp_rw [fun n : ℕ ↦ show t ^ (r + 1) * Real.exp (-((n + 1 : ℝ) * t)) =
      (t ^ (r + 1) * Real.exp (-t)) * Real.exp (-t) ^ n by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hexp_pos.le hexp_lt,
    show 1 - Real.exp (-t) = (Real.exp t - 1) * Real.exp (-t) by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]]
  field_simp [hexp_pos.ne', hexp_sub_ne]

/-- **Height-one multiple zeta star identity**: for every $r \in \mathbb{N}$,
$\zeta^\ast(2, \{1\}^r) = (r + 1) \sum_{n=0}^\infty \frac{1}{(n + 1)^{r + 2}}$. -/
public theorem multipleZetaStar_two_cons_replicate (r : ℕ) :
    multipleZetaStar (2 :: List.replicate r 1) =
      ((r + 1 : ℕ) : ℝ) * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (r + 2)) := by
  have hak := (arakawaKanekoZeta_nat (k := 1) (m := r + 1) le_rfl (Nat.succ_pos r)).symm
  rw [Nat.add_sub_cancel] at hak
  rw [hak, arakawaKanekoZeta_def, show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; rfl,
    Real.Gamma_nat_eq_factorial r, add_sub_cancel_right]
  let g : ℕ → ℝ → ℝ := fun n t ↦ t ^ (r + 1) * Real.exp (-((n + 1 : ℝ) * t))
  have hcongr : EqOn
      (fun t : ℝ ↦ t ^ (r : ℝ) / (Real.exp t - 1) * polylog 1 (1 - Real.exp (-t)))
      (fun t : ℝ ↦ ∑' n : ℕ, g n t) (Ioi (0 : ℝ)) := fun t ht ↦ by
    dsimp only [g]
    rw [Real.rpow_natCast, polylog_one_one_sub_exp_neg (le_of_lt ht),
      tsum_pow_mul_exp_neg_succ_mul r ht, pow_succ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Ioi (0 : ℝ)) := fun n ↦
    integrableOn_Ioi_pow_mul_exp_neg_mul (r + 1) (b := (n + 1 : ℝ)) (by positivity)
  have hg_val : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), g n t) =
      ((r + 1)! : ℝ) / ((n + 1 : ℝ) ^ (r + 2)) := fun n ↦
    integral_Ioi_pow_mul_exp_neg_mul (r + 1) (b := (n + 1 : ℝ)) (by positivity)
  have hg_norm : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), ‖g n t‖) =
      ((r + 1)! : ℝ) / ((n + 1 : ℝ) ^ (r + 2)) := fun n ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      Real.norm_of_nonneg (by have := mem_Ioi.mp ht; dsimp only [g]; positivity)]
    exact hg_val n
  have hg_sum : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖g n t‖) := by
    simp_rw [hg_norm]
    exact ((summable_one_div_succ_pow (by omega : 2 ≤ r + 2)).mul_left
      ((r + 1)! : ℝ)).congr fun n ↦ by ring
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_sum, tsum_congr hg_val]
  simp only [div_eq_mul_inv, tsum_mul_left, ← mul_assoc]
  congr 1
  have hfac_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [Nat.factorial_succ r]; push_cast; field_simp [hfac_ne]

/-- Complex Riemann zeta form of the height-one multiple zeta star identity:
$\zeta^\ast(2, \{1\}^r) = (r + 1)\,\zeta(r + 2)$ for every $r \in \mathbb{N}$. -/
public theorem multipleZetaStar_two_cons_replicate_eq_riemannZeta (r : ℕ) :
    (multipleZetaStar (2 :: List.replicate r 1) : ℂ) =
      ((r + 1 : ℕ) : ℂ) * riemannZeta (r + 2) := by
  rw [multipleZetaStar_two_cons_replicate, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  have hzeta := zeta_nat_eq_tsum_of_gt_one (by omega : 1 < r + 2)
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ (r + 2)) := by
    have hs1 : 1 < ((r + 2 : ℕ) : ℂ).re := by
      simp only [Complex.natCast_re]
      exact_mod_cast Nat.one_lt_succ_succ r
    simpa only [Complex.cpow_natCast] using Complex.summable_one_div_nat_cpow.mpr hs1
  rw [hsum.tsum_eq_zero_add] at hzeta
  have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ (r + 2) = 0 := by
    simp only [CharP.cast_eq_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      not_false_eq_true, zero_pow, div_zero]
  rw [h0, zero_add, show ((r + 2 : ℕ) : ℂ) = (r : ℂ) + 2 by push_cast; rfl] at hzeta
  rw [hzeta, Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl

/-- Real-valued Riemann zeta form of the height-one multiple zeta star identity:
$\zeta^\ast(2, \{1\}^r) = (r + 1)\,\mathrm{Re}\,\zeta(r + 2)$ for every $r \in \mathbb{N}$. -/
public theorem multipleZetaStar_two_cons_replicate_eq_re_riemannZeta (r : ℕ) :
    multipleZetaStar (2 :: List.replicate r 1) =
      ((r + 1 : ℕ) : ℝ) * (riemannZeta (r + 2)).re := by
  have h := congrArg Complex.re (multipleZetaStar_two_cons_replicate_eq_riemannZeta r)
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] using h

end HeightOne

/-! ### Euler's Weight-Three Harmonic Identity -/

section EulerWeightThree

private lemma summable_harmonic_div_sq :
    Summable (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
  refine (summable_boundedAntitoneSum_div_pow (k := 1) le_rfl 1).congr fun n ↦ ?_
  rw [boundedAntitoneSum_succ n 0]
  have hsum : (∑ j ∈ Finset.range (n + 1), boundedAntitoneSum j 0) = (harmonic (n + 1) : ℝ) := by
    rw [cast_harmonic_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ boundedAntitoneSum_zero j
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [hsum, pow_one]; field_simp

private lemma hasSum_eulerWeightThreeKernel_left (b : ℕ) :
    HasSum
      (fun a : ℕ ↦ 1 / ((a + 1 : ℝ) * ((b + 1 : ℝ) * (a + b + 2 : ℝ))))
      ((harmonic (b + 1) : ℝ) / ((b + 1 : ℝ) ^ 2)) := by
  have htel := (hasSum_inv_add_sub_inv_add 0 b).mul_left (1 / ((b + 1 : ℝ) ^ 2))
  have hcongr : (fun a : ℕ ↦
      (1 / ((b + 1 : ℝ) ^ 2)) *
        (1 / ((a + (0 : ℕ) : ℝ) + 1) - 1 / ((a + (0 : ℕ) + b : ℝ) + 2))) =
      fun a : ℕ ↦ 1 / ((a + 1 : ℝ) * ((b + 1 : ℝ) * (a + b + 2 : ℝ))) := by
    ext a
    have ha : (0 : ℝ) < a + 1 := by positivity
    have hb : (0 : ℝ) < b + 1 := by positivity
    have hab : (0 : ℝ) < a + b + 2 := by positivity
    field_simp; ring
  have hsum_eq : (∑ j ∈ Finset.range (b + 1), (1 : ℝ) / (((0 : ℕ) + j : ℝ) + 1)) =
      (harmonic (b + 1) : ℝ) := by
    rw [cast_harmonic_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
  rw [hcongr, hsum_eq] at htel
  convert htel using 1
  ring

private def prodNatEquivSigmaFin : ℕ × ℕ ≃ Σ m : ℕ, Fin (m + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  invFun q := (q.2.1, q.1 - q.2.1)
  left_inv p := Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)
  right_inv q := by
    rcases q with ⟨m, ⟨a, ha⟩⟩
    have hm : a + (m - a) = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp ha)
    exact Sigma.ext hm ((Fin.heq_ext_iff (congrArg Nat.succ hm)).mpr rfl)

private lemma prodNatEquivSigmaFin_symm_fst (q : Σ m : ℕ, Fin (m + 1)) :
    (prodNatEquivSigmaFin.symm q).1 = q.2.1 := rfl

private lemma prodNatEquivSigmaFin_symm_snd (q : Σ m : ℕ, Fin (m + 1)) :
    (prodNatEquivSigmaFin.symm q).2 = q.1 - q.2.1 := rfl

private lemma summable_and_tsum_antidiag_kernel :
    Summable (fun p : ℕ × ℕ ↦ 1 / ((p.1 + 1 : ℝ) * ((p.1 + p.2 + 2 : ℝ) ^ 2))) ∧
      (∑' p : ℕ × ℕ, 1 / ((p.1 + 1 : ℝ) * ((p.1 + p.2 + 2 : ℝ) ^ 2))) =
        (∑' k : ℕ, (harmonic (k + 1) : ℝ) / ((k + 1 : ℝ) ^ 2)) -
          ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 3) := by
  let g₁ : ℕ × ℕ → ℝ := fun p ↦ 1 / ((p.1 + 1 : ℝ) * ((p.1 + p.2 + 2 : ℝ) ^ 2))
  let h₁ : (Σ m : ℕ, Fin (m + 1)) → ℝ := fun q ↦ 1 / ((q.2.1 + 1 : ℝ) * ((q.1 + 2 : ℝ) ^ 2))
  have hcomp : ∀ q : Σ m : ℕ, Fin (m + 1), g₁ (prodNatEquivSigmaFin.symm q) = h₁ q := by
    rintro ⟨m, ⟨a, ha⟩⟩
    dsimp only [g₁, h₁]
    rw [prodNatEquivSigmaFin_symm_fst, prodNatEquivSigmaFin_symm_snd]
    dsimp only; congr 3
    exact_mod_cast congrArg (· + 2) (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp ha))
  have hfib_sum : ∀ m : ℕ,
      (∑' i : Fin (m + 1), h₁ ⟨m, i⟩) =
        (harmonic ((m + 1) + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 -
          1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 3 := fun m ↦ by
    dsimp only [h₁]
    rw [tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ 1 / ((i + 1 : ℝ) * ((m + 2 : ℝ) ^ 2))) (m + 1)]
    have hdiv : (∑ i ∈ Finset.range (m + 1), 1 / ((i + 1 : ℝ) * ((m + 2 : ℝ) ^ 2))) =
        (harmonic (m + 1) : ℝ) / ((m + 2 : ℝ) ^ 2) := by
      rw [cast_harmonic_eq_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ (div_div _ _ _).symm
    rw [hdiv, harmonic_succ (m + 1), Rat.cast_add, Rat.cast_inv]
    have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm2]; ring
  have hS := summable_harmonic_div_sq
  have hZ3 := summable_one_div_succ_pow (by omega : 2 ≤ 3)
  have hbase_sum : Summable (fun m : ℕ ↦ ∑' i : Fin (m + 1), h₁ ⟨m, i⟩) :=
    (((summable_nat_add_iff 1).mpr hS).sub ((summable_nat_add_iff 1).mpr hZ3)).congr
      fun m ↦ (hfib_sum m).symm
  have hh₁_sum : Summable h₁ :=
    (summable_sigma_of_nonneg (fun _ ↦ by dsimp only [h₁]; positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hbase_sum⟩
  refine ⟨prodNatEquivSigmaFin.symm.summable_iff.mp (hh₁_sum.congr fun q ↦ (hcomp q).symm), ?_⟩
  rw [← prodNatEquivSigmaFin.symm.tsum_eq, tsum_congr hcomp, hh₁_sum.tsum_sigma,
    tsum_congr hfib_sum]
  have hdiff := (hS.sub hZ3).tsum_eq_zero_add
  rw [show (harmonic (0 + 1) : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 - 1 / (((0 : ℕ) : ℝ) + 1) ^ 3 = 0 by
    norm_num [harmonic_succ, harmonic_zero], zero_add] at hdiff
  rw [← hdiff, hS.tsum_sub hZ3]

/-- **Euler's weight-3 harmonic identity**:
$\sum_{n=0}^\infty \frac{H_{n+1}}{(n+1)^2} = 2 \sum_{n=0}^\infty \frac{1}{(n+1)^3}$. -/
public theorem sum_harmonic_div_sq_eq_two_mul_zeta_three :
    (∑' n : ℕ, (harmonic (n + 1) : ℝ) / ((n + 1 : ℝ) ^ 2)) =
      2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 3) := by
  let f : ℕ → ℕ → ℝ := fun a b ↦ 1 / ((a + 1 : ℝ) * ((b + 1 : ℝ) * (a + b + 2 : ℝ)))
  let g₁ : ℕ × ℕ → ℝ := fun p ↦ 1 / ((p.1 + 1 : ℝ) * ((p.1 + p.2 + 2 : ℝ) ^ 2))
  let g₂ : ℕ × ℕ → ℝ := fun p ↦ g₁ p.swap
  obtain ⟨hg₁_sum, hg₁_tsum⟩ := summable_and_tsum_antidiag_kernel
  have hg₂_sum : Summable g₂ := hg₁_sum.prod_symm
  have hg₂_tsum : (∑' p : ℕ × ℕ, g₂ p) = ∑' p : ℕ × ℕ, g₁ p := (Equiv.prodComm ℕ ℕ).tsum_eq g₁
  have hsplit : ∀ p : ℕ × ℕ, Function.uncurry f p = g₁ p + g₂ p := by
    rintro ⟨a, b⟩
    dsimp only [Function.uncurry, f, g₁, g₂, Prod.swap]
    have ha : (0 : ℝ) < a + 1 := by positivity
    have hb : (0 : ℝ) < b + 1 := by positivity
    have hab : (0 : ℝ) < a + b + 2 := by positivity
    have hba : (b : ℝ) + (a : ℝ) + 2 = (a : ℝ) + (b : ℝ) + 2 := by ring
    rw [hba]; field_simp; ring
  have hf_prod_sum : Summable (Function.uncurry f) :=
    (hg₁_sum.add hg₂_sum).congr fun p ↦ (hsplit p).symm
  have hf_rhs : (∑' p : ℕ × ℕ, Function.uncurry f p) =
      2 * ((∑' k : ℕ, (harmonic (k + 1) : ℝ) / ((k + 1 : ℝ) ^ 2)) -
        ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 3)) := by
    simp_rw [hsplit]
    rw [hg₁_sum.tsum_add hg₂_sum, hg₂_tsum, hg₁_tsum]
    ring
  have hf_lhs : (∑' p : ℕ × ℕ, Function.uncurry f p) =
      ∑' n : ℕ, (harmonic (n + 1) : ℝ) / ((n + 1 : ℝ) ^ 2) := by
    rw [hf_prod_sum.tsum_prod]
    refine tsum_congr fun a ↦ ?_
    dsimp only [Function.uncurry]
    have hsymm : (fun b : ℕ ↦ f a b) = fun b : ℕ ↦ f b a := by ext b; dsimp only [f]; ring_nf
    rw [hsymm, (hasSum_eulerWeightThreeKernel_left a).tsum_eq]
  linarith

end EulerWeightThree

/-! ### Elementary Lower and Upper Bounds on Special Zeta Values -/

section ZetaBounds

private lemma hasSum_inv_add_sub_inv_add_two (k : ℕ) :
    HasSum
      (fun m : ℕ ↦ 1 / (((m + k : ℕ) + 1 : ℝ) * ((m + k : ℕ) + 2 : ℝ)))
      (1 / ((k : ℝ) + 1)) := by
  have h := hasSum_inv_add_sub_inv_add k 0
  have hcongr : (fun m : ℕ ↦ 1 / ((m + k : ℝ) + 1) - 1 / ((m + k + (0 : ℕ) : ℝ) + 2)) =
      fun m : ℕ ↦ 1 / (((m + k : ℕ) + 1 : ℝ) * ((m + k : ℕ) + 2 : ℝ)) := by
    ext m
    have h1 : (0 : ℝ) < (m + k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (m + k + (0 : ℕ) : ℝ) + 2 := by positivity
    push_cast; field_simp; ring
  rw [hcongr] at h
  simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    add_zero] using h

/-- Elementary telescoping lower bound on the tail of $\sum_{n=0}^\infty \frac{1}{(n + 1)^2}$:
$\frac{1}{k + 1} \le \sum_{m=0}^\infty \frac{1}{(m + k + 1)^2}$ for every $k \in \mathbb{N}$. -/
public theorem inv_succ_le_tsum_inv_sq_tail (k : ℕ) :
    (1 : ℝ) / ((k : ℝ) + 1) ≤ ∑' m : ℕ, 1 / (((m + k : ℕ) + 1 : ℝ) ^ 2) := by
  have htel := hasSum_inv_add_sub_inv_add_two k
  rw [← htel.tsum_eq]
  exact htel.summable.tsum_le_tsum
    (fun m ↦ one_div_le_one_div_of_le (by positivity) (by nlinarith))
    ((summable_nat_add_iff k).mpr (summable_one_div_succ_pow le_rfl))

/-- Elementary telescoping upper bound on the tail of $\sum_{n=0}^\infty \frac{1}{(n + 1)^2}$:
$\sum_{m=0}^\infty \frac{1}{(m + k + 2)^2} \le \frac{1}{k + 1}$ for every $k \in \mathbb{N}$. -/
public theorem tsum_inv_sq_tail_le_inv_succ (k : ℕ) :
    (∑' m : ℕ, 1 / (((m + (k + 1) : ℕ) + 1 : ℝ) ^ 2)) ≤ 1 / ((k : ℝ) + 1) := by
  have htel := hasSum_inv_add_sub_inv_add_two k
  rw [← htel.tsum_eq]
  exact ((summable_nat_add_iff (k + 1)).mpr (summable_one_div_succ_pow le_rfl)).tsum_le_tsum
    (fun m ↦ one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)) htel.summable

private lemma sum_range_five_inv_sq :
    (∑ n ∈ Finset.range 5, (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) = 5269 / 3600 := by
  norm_num [Finset.sum_range_succ]

/-- Elementary lower bound $\frac{13}{8} < \sum_{n=0}^\infty \frac{1}{(n + 1)^2}$. -/
public theorem thirteen_div_eight_lt_tsum_inv_sq :
    (13 / 8 : ℝ) < ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2) := by
  have hsplit := (summable_one_div_succ_pow le_rfl).sum_add_tsum_nat_add 5
  have htail := inv_succ_le_tsum_inv_sq_tail 5
  rw [show (1 : ℝ) / (((5 : ℕ) : ℝ) + 1) = 1 / 6 by norm_num] at htail
  linarith [sum_range_five_inv_sq]

/-- Elementary upper bound $\sum_{n=0}^\infty \frac{1}{(n + 1)^2} < \frac{5}{3}$. -/
public theorem tsum_inv_sq_lt_five_div_three :
    (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2)) < 5 / 3 := by
  have hsplit := (summable_one_div_succ_pow le_rfl).sum_add_tsum_nat_add 5
  have htail := tsum_inv_sq_tail_le_inv_succ 4
  rw [show (1 : ℝ) / (((4 : ℕ) : ℝ) + 1) = 1 / 5 by norm_num] at htail
  linarith [sum_range_five_inv_sq]

/-- Elementary lower bound $\frac{19}{16} < \sum_{n=0}^\infty \frac{1}{(n + 1)^3}$. -/
public theorem nineteen_div_sixteen_lt_tsum_inv_cube :
    (19 / 16 : ℝ) < ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 3) := by
  have hle := (summable_one_div_succ_pow (by omega : 2 ≤ 3)).sum_le_tsum
    (Finset.range 6) fun _ _ ↦ by positivity
  have hfin : (∑ n ∈ Finset.range 6, (1 : ℝ) / ((n + 1 : ℝ) ^ 3)) = 257103 / 216000 := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- Strict lower bound $1 < \sum_{n=0}^\infty \frac{1}{(n + 1)^s}$ for every integer $s \ge 2$. -/
public theorem one_lt_tsum_inv_pow {s : ℕ} (hs : 2 ≤ s) :
    (1 : ℝ) < ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s) := by
  have hle := (summable_one_div_succ_pow hs).sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
  have hfin : (∑ n ∈ Finset.range 2, (1 : ℝ) / ((n + 1 : ℝ) ^ s)) = 1 + 1 / ((2 : ℝ) ^ s) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have hpos : (0 : ℝ) < 1 / ((2 : ℝ) ^ s) := by positivity
  linarith

/-- Strict lower bound $3 < 3 \sum_{n=0}^\infty \frac{1}{(n + 1)^4}$. -/
public theorem three_lt_three_mul_tsum_inv_pow_four :
    (3 : ℝ) < 3 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 4) := by
  linarith [one_lt_tsum_inv_pow (by omega : 2 ≤ 4)]

end ZetaBounds

end MultipleZeta
