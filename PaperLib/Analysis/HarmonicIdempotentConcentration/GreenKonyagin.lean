module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.CyclicIdempotent
public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent

import PaperLib.Analysis.HarmonicIdempotentConcentration.BohrSetDescent
import PaperLib.Analysis.HarmonicIdempotentConcentration.LittlewoodL1
import PaperLib.Meta.Megatheorem
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The Green–Konyagin Cyclic Littlewood Megatheorem and McGehee–Pigno–Smith $L^1$ Theorem

This module connects one-sided Taylor idempotent trigonometric polynomials on `UnitAddCircle` with
cyclic convolution idempotents on `ZMod q`, proves unconditional discrete Fourier, Parseval, and
sharpness results, declares the canonical Green–Konyagin cyclic Littlewood polylogarithmic
megatheorem, proves the McGehee–Pigno–Smith / Konyagin solution of Littlewood's $L^1$ norm
conjecture under standard Lean axioms, and deduces their quantitative and qualitative corollaries:
1. **Unconditional discrete bounds, Parseval identity, and hypothesis sharpness**: evaluating
   `AddCircle.taylorIdempotent` on the rational $q$-torsion grid recovers `ZMod.cyclicIdempotent`
   (`ZMod.taylorIdempotent_coe_grid_eq_cyclicIdempotent`); discrete Fourier inversion yields
   $\ell^1 \to \ell^\infty$ estimates (`ZMod.abs_le_sum_norm_invDFT`,
   `ZMod.one_le_sum_norm_invDFT_of_one_le_abs`), small-modulus identities on `ZMod 3` and `ZMod 2`,
   the sharp $2/3$ ceiling (`ZMod.two_mul_norm_rpow_le_two_thirds_sum`,
   `ZMod.two_mul_norm_rpow_eq_two_thirds_sum_zmod_three`), the Bonami–Révész exponent upgrade
   (`ZMod.cyclic_conc_rpow_upgrade`, `ZMod.cyclic_conc_one_of_le_one`), discrete Parseval
   (`ZMod.sum_norm_sq_cyclicIdempotent`), and sharpness counterexamples showing that both the
   mean-zero and primality hypotheses are indispensable in Green–Konyagin
   (`ZMod.sum_norm_invDFT_const_one`, `ZMod.not_greenKonyagin_polylog_without_mean_zero`,
   `ZMod.not_greenKonyagin_polylog_without_prime`).
2. **Green–Konyagin cyclic Littlewood megatheorem and failure of uniform $\ell^p$ concentration**:
   the canonical megatheorem `ZMod.greenKonyagin_polylog_bound` (for every $\alpha < 1/3$) implies
   the qualitative cyclic Littlewood theorem (`ZMod.greenKonyagin_cyclic_littlewood`), its
   `ZMod.dft` dual (`ZMod.exists_dft_lt_of_l1_le`), prime-threshold decay and impossibility of
   prime-uniform $\ell^p$ concentration for $0 < p \le 1$ (`ZMod.exists_prime_threshold_l1_conc`,
   `ZMod.not_uniform_l1_conc`, `ZMod.exists_prime_threshold_lp_conc_of_le_one`,
   `ZMod.not_uniform_lp_conc_of_le_one`), and polylogarithmic $\ell^1$ concentration decay
   (`ZMod.cyclic_l1_conc_le_log_rpow`).
3. **McGehee–Pigno–Smith / Konyagin solution of Littlewood's $L^1$ norm conjecture**: proved under
   standard Lean axioms, singleton evaluation, Cauchy–Schwarz $\sqrt{|S|}$ upper bound, and failure
   without strict
   monotonicity (`AddCircle.integral_norm_trigIdempotent_singleton`,
   `AddCircle.integral_norm_trigIdempotent_le_sqrt`,
   `AddCircle.not_mcGeheePignoSmith_without_strictMono`), followed by the theorem in Lean with
   standard axioms
   `AddCircle.mcGeheePignoSmith_l1_lower_bound` and logarithmic $L^1$ lower bounds for unit-lower-
   bounded exponential sums, idempotent trigonometric polynomials, Taylor idempotents, and
   general-period `AddCircle T` (`AddCircle.littlewood_l1_norm_of_one_le_norm`,
   `AddCircle.littlewood_l1_norm_trigIdempotent`, `AddCircle.littlewood_l1_norm_taylorIdempotent`,
   `AddCircle.littlewood_l1_norm_trigIdempotent_addCircle`).

## Main declarations

- `ZMod.taylorIdempotent_coe_grid_eq_cyclicIdempotent`, `ZMod.abs_le_sum_norm_invDFT`,
  `ZMod.exists_norm_invDFT_le_zmod_three`, `ZMod.exists_norm_invDFT_le_zmod_two`,
  `ZMod.two_mul_norm_rpow_le_two_thirds_sum`, `ZMod.two_mul_norm_rpow_eq_two_thirds_sum_zmod_three`,
  `ZMod.cyclic_conc_rpow_upgrade`, `ZMod.cyclic_conc_one_of_le_one`: unconditional rational-grid,
  inverse-Fourier, $2/3$-ceiling, and exponent-upgrade bounds on `ZMod q`.
- `ZMod.one_le_sum_norm_invDFT_of_one_le_abs`, `ZMod.sum_norm_sq_cyclicIdempotent`,
  `ZMod.sum_norm_invDFT_const_one`, `ZMod.not_greenKonyagin_polylog_without_mean_zero`,
  `ZMod.not_greenKonyagin_polylog_without_prime`: proved under standard Lean axioms, base-case
  bounds, discrete Parseval,
  and hypothesis-sharpness counterexamples for Green–Konyagin.
- `ZMod.greenKonyagin_polylog_bound`, `ZMod.greenKonyagin_cyclic_littlewood`,
  `ZMod.exists_dft_lt_of_l1_le`, `ZMod.exists_prime_threshold_l1_conc`,
  `ZMod.not_uniform_l1_conc`, `ZMod.exists_prime_threshold_lp_conc_of_le_one`,
  `ZMod.not_uniform_lp_conc_of_le_one`, `ZMod.cyclic_l1_conc_le_log_rpow`: the Green–Konyagin
  polylogarithmic megatheorem, Fourier duality, and failure of prime-uniform $\ell^p$
  concentration for $0 < p \le 1$.
- `AddCircle.integral_norm_trigIdempotent_singleton`,
  `AddCircle.integral_norm_trigIdempotent_le_sqrt`,
  `AddCircle.not_mcGeheePignoSmith_without_strictMono`,
  `AddCircle.mcGeheePignoSmith_l1_lower_bound`, `AddCircle.littlewood_l1_norm_of_one_le_norm`,
  `AddCircle.littlewood_l1_norm_trigIdempotent`, `AddCircle.littlewood_l1_norm_taylorIdempotent`,
  `AddCircle.littlewood_l1_norm_trigIdempotent_addCircle`: base cases under standard Lean axioms
  and sharpness
  witness, the McGehee–Pigno–Smith $L^1$ theorem, and Littlewood $L^1$ norm corollaries.

## Source correspondence

- `sec:hic-gk` ↔ Module root
- `prop:hic-unconditional-gk-bounds` ↔ `ZMod.taylorIdempotent_coe_grid_eq_cyclicIdempotent`,
  `ZMod.abs_le_sum_norm_invDFT`, `ZMod.exists_norm_invDFT_le_zmod_three`,
  `ZMod.exists_norm_invDFT_le_zmod_two`, `ZMod.two_mul_norm_rpow_le_two_thirds_sum`,
  `ZMod.two_mul_norm_rpow_eq_two_thirds_sum_zmod_three`, `ZMod.cyclic_conc_rpow_upgrade`,
  `ZMod.cyclic_conc_one_of_le_one`
- `prop:hic-gk-parseval-sharpness` ↔ `ZMod.one_le_sum_norm_invDFT_of_one_le_abs`,
  `ZMod.sum_norm_sq_cyclicIdempotent`, `ZMod.sum_norm_invDFT_const_one`,
  `ZMod.not_greenKonyagin_polylog_without_mean_zero`,
  `ZMod.not_greenKonyagin_polylog_without_prime`
- `rem:hic-green-konyagin-architecture` ↔ Architectural overview comment preceding
  `ZMod.greenKonyagin_polylog_bound`
- `thm:hic-green-konyagin-polylog` ↔ `ZMod.greenKonyagin_polylog_bound`
- `prop:hic-gk-dft-and-polylog` ↔ `ZMod.greenKonyagin_cyclic_littlewood`,
  `ZMod.exists_dft_lt_of_l1_le`
- `thm:hic-failure-uniform-l1-lp` ↔ `ZMod.exists_prime_threshold_l1_conc`,
  `ZMod.not_uniform_l1_conc`, `ZMod.exists_prime_threshold_lp_conc_of_le_one`,
  `ZMod.not_uniform_lp_conc_of_le_one`, `ZMod.cyclic_l1_conc_le_log_rpow`
- `thm:hic-mcgehee-pigno-smith` ↔ `AddCircle.integral_norm_trigIdempotent_singleton`,
  `AddCircle.integral_norm_trigIdempotent_le_sqrt`,
  `AddCircle.not_mcGeheePignoSmith_without_strictMono`,
  `AddCircle.mcGeheePignoSmith_l1_lower_bound`, `AddCircle.littlewood_l1_norm_of_one_le_norm`,
  `AddCircle.littlewood_l1_norm_trigIdempotent`, `AddCircle.littlewood_l1_norm_taylorIdempotent`,
  `AddCircle.littlewood_l1_norm_trigIdempotent_addCircle`
-/

@[expose] public section

namespace ZMod

section UnconditionalBounds

/-- **Grid evaluation bridge**: if every $h \in H \subset \mathbb{N}$ satisfies $h < q$
($q \neq 0$),
then evaluating `AddCircle.taylorIdempotent H` at the rational $q$-torsion point
$\overline{\mathrm{val}(k) / q} \in \mathrm{UnitAddCircle}$ recovers `ZMod.cyclicIdempotent` for the
reduced spectrum $H \bmod q \subseteq \mathbb{Z}/q\mathbb{Z}$ at $k$. -/
theorem taylorIdempotent_coe_grid_eq_cyclicIdempotent {q : ℕ} [NeZero q] {H : Finset ℕ}
    (hH : ∀ h ∈ H, h < q) (k : ZMod q) :
    AddCircle.taylorIdempotent H (((k.val : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
      ZMod.cyclicIdempotent q (H.image fun h : ℕ ↦ (h : ZMod q)) k := by
  have hinj : Set.InjOn (fun h : ℕ ↦ (h : ZMod q)) (H : Set ℕ) := by
    intro a ha b hb hab
    have haq : a < q := hH a ha
    have hbq : b < q := hH b hb
    have hval := congr_arg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt haq, ZMod.val_natCast_of_lt hbq] at hval
  rw [AddCircle.taylorIdempotent_apply, ZMod.cyclicIdempotent_apply, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [ZMod.fourier_val_div_eq_stdAddChar k (h : ℤ), Int.cast_natCast, mul_comm]

/-- **Inverse-Fourier $\ell^1 \to \ell^\infty$ bound on `ZMod q`**: for every $q \neq 0$, every
real-valued function $\psi : \mathbb{Z}/q\mathbb{Z} \to \mathbb{R}$, and every
$\xi \in \mathbb{Z}/q\mathbb{Z}$, $|\psi(\xi)|$ is bounded by the $\ell^1$ norm of the normalized
inverse discrete Fourier transform
$x \mapsto q^{-1} \sum_{\eta \in \mathbb{Z}/q\mathbb{Z}} \psi(\eta) e(\eta x / q)$. -/
theorem abs_le_sum_norm_invDFT {q : ℕ} [NeZero q] (ψ : ZMod q → ℝ) (ξ : ZMod q) :
    |ψ ξ| ≤ ∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  let Ψ : ZMod q → ℂ := fun η ↦ (ψ η : ℂ)
  have hg_eq : ∀ x : ZMod q,
      (q : ℂ)⁻¹ * (∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)) =
        ZMod.dft.symm Ψ x := fun x ↦ by
    rw [ZMod.invDFT_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  simp_rw [hg_eq]
  have hdft := congr_fun (ZMod.dft.apply_symm_apply Ψ) ξ
  rw [ZMod.dft_apply] at hdft
  have hnorm_eq : |ψ ξ| = ‖∑ x : ZMod q, ZMod.stdAddChar (-(x * ξ)) • ZMod.dft.symm Ψ x‖ := by
    rw [hdft, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  calc ‖∑ x : ZMod q, ZMod.stdAddChar (-(x * ξ)) • ZMod.dft.symm Ψ x‖
    _ ≤ ∑ x : ZMod q, ‖ZMod.stdAddChar (-(x * ξ)) • ZMod.dft.symm Ψ x‖ := norm_sum_le _ _
    _ = ∑ x : ZMod q, ‖ZMod.dft.symm Ψ x‖ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

/-- On `ZMod 3`, every real-valued function $\psi : \mathbb{Z}/3\mathbb{Z} \to \mathbb{R}$
satisfies
$|\psi(0)| \le 3 \sum_{x \in \mathbb{Z}/3\mathbb{Z}}
\|\frac{1}{3} \sum_{\eta \in \mathbb{Z}/3\mathbb{Z}} \psi(\eta) e(\eta x / 3)\|$. -/
theorem exists_norm_invDFT_le_zmod_three (ψ : ZMod 3 → ℝ) :
    |ψ 0| ≤ 3 * ∑ x : ZMod 3,
      ‖(3 : ℂ)⁻¹ * ∑ η : ZMod 3, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  have hle := abs_le_sum_norm_invDFT (q := 3) ψ 0
  have hnn : 0 ≤ ∑ x : ZMod 3,
      ‖((3 : ℕ) : ℂ)⁻¹ * ∑ η : ZMod 3, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  norm_num at hle hnn ⊢
  linarith

/-- On `ZMod 2`, every real-valued mean-zero function $\psi : \mathbb{Z}/2\mathbb{Z} \to \mathbb{R}$
satisfies the exact identity
$|\psi(0)| = \sum_{x \in \mathbb{Z}/2\mathbb{Z}}
\|\frac{1}{2} \sum_{\eta \in \mathbb{Z}/2\mathbb{Z}} \psi(\eta) e(\eta x / 2)\|$. -/
theorem exists_norm_invDFT_le_zmod_two (ψ : ZMod 2 → ℝ) (hmean : (∑ ξ : ZMod 2, ψ ξ) = 0) :
    |ψ 0| = ∑ x : ZMod 2,
      ‖(2 : ℂ)⁻¹ * ∑ η : ZMod 2, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hmean ⊢
  have hψ1 : ψ 1 = -ψ 0 := by linarith
  have hch1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    simpa [ZMod.stdAddChar_apply] using ZMod.coe_toCircle_natCast_self 1
  rw [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [mul_zero, mul_one, AddChar.map_zero_eq_one, hch1, hψ1]
  have ht0 : (2 : ℂ)⁻¹ * ((ψ 0 : ℂ) + ((-ψ 0 : ℝ) : ℂ)) = 0 := by push_cast; ring
  have ht1 : (2 : ℂ)⁻¹ * ((ψ 0 : ℂ) + ((-ψ 0 : ℝ) : ℂ) * (-1)) = (ψ 0 : ℂ) := by push_cast; ring
  rw [ht0, ht1, norm_zero, zero_add, Complex.norm_real, Real.norm_eq_abs]

/-- **Universal $2/3$ upper bound for cyclic $\ell^p$ concentration**: for every $q \neq 0$,
$p > 0$, $H \subseteq \mathbb{Z}/q\mathbb{Z}$, and $a \in \mathbb{Z}/q\mathbb{Z}$ with $a \neq 0$
and $a \neq -a$,
$2 \|f_H(a)\|^p \le \frac{2}{3} \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^p$. -/
theorem two_mul_norm_rpow_le_two_thirds_sum {q : ℕ} [NeZero q] {p : ℝ} (hp : 0 < p)
    {H : Finset (ZMod q)} {a : ZMod q} (ha0 : a ≠ 0) (hane : a ≠ -a) :
    2 * ‖cyclicIdempotent q H a‖ ^ p ≤
      (2 / 3 : ℝ) * ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p := by
  have h0a : (0 : ZMod q) ≠ a := ha0.symm
  have h0na : (0 : ZMod q) ≠ -a := fun h ↦ ha0 (neg_eq_zero.mp h.symm)
  have hsub : ({0, a, -a} : Finset (ZMod q)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum3 : (∑ k ∈ ({0, a, -a} : Finset (ZMod q)), ‖cyclicIdempotent q H k‖ ^ p) ≤
      ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p
  have hexpand : (∑ k ∈ ({0, a, -a} : Finset (ZMod q)), ‖cyclicIdempotent q H k‖ ^ p) =
      ‖cyclicIdempotent q H 0‖ ^ p + ‖cyclicIdempotent q H a‖ ^ p +
        ‖cyclicIdempotent q H (-a)‖ ^ p := by
    rw [Finset.sum_insert (by simp [h0a, h0na]), Finset.sum_pair hane, add_assoc]
  have hmax : ‖cyclicIdempotent q H a‖ ^ p ≤ ‖cyclicIdempotent q H 0‖ ^ p := by
    rw [cyclicIdempotent_zero, Complex.norm_natCast]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_cyclicIdempotent_le_card q H a) hp.le
  rw [hexpand, norm_cyclicIdempotent_neg] at hsum3
  linarith

/-- Sharpness of `ZMod.two_mul_norm_rpow_le_two_thirds_sum` at $q = 3$, $H = \{0\}$, and $a = 1$:
for every $p \in \mathbb{R}$,
$2 \|f_{\{0\}}(1)\|^p = \frac{2}{3} \sum_{k \in \mathbb{Z}/3\mathbb{Z}} \|f_{\{0\}}(k)\|^p$. -/
theorem two_mul_norm_rpow_eq_two_thirds_sum_zmod_three (p : ℝ) :
    2 * ‖cyclicIdempotent 3 {0} 1‖ ^ p =
      (2 / 3 : ℝ) * ∑ k : ZMod 3, ‖cyclicIdempotent 3 {0} k‖ ^ p := by
  simp_rw [cyclicIdempotent_singleton_zero, norm_one, Real.one_rpow]
  simp [ZMod.card]

/-- **Bonami–Révész exponent upgrade for cyclic $\ell^p$ concentration**: for $q \neq 0$,
$0 < p' \le p$, and $\gamma > 0$, if
$2 \|f_H(a)\|^{p'} \ge \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^{p'}$, then
$2 \|f_H(a)\|^p \ge 2 (\gamma / 2)^{p / p'} \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^p$. -/
theorem cyclic_conc_rpow_upgrade {q : ℕ} [NeZero q] {p' p γ : ℝ}
    (hp' : 0 < p') (hpp : p' ≤ p) (hγ : 0 < γ) (H : Finset (ZMod q)) (a : ZMod q)
    (hconc : γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p') ≤
      2 * ‖cyclicIdempotent q H a‖ ^ p') :
    2 * (γ / 2) ^ (p / p') * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p) ≤
      2 * ‖cyclicIdempotent q H a‖ ^ p := by
  have hp : 0 < p := lt_of_lt_of_le hp' hpp
  by_cases hzero : (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p) = 0
  · rw [hzero, mul_zero]
    positivity
  · have hpos_p : 0 < ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Ne.symm hzero)
    set r : ℝ := p / p'
    have hr1 : 1 ≤ r := (one_le_div hp').mpr hpp
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    set S : ℝ := ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p'
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p'
    have hterm_le : ∀ k : ZMod q,
        ‖cyclicIdempotent q H k‖ ^ p ≤ S ^ (r - 1) * ‖cyclicIdempotent q H k‖ ^ p' := fun k ↦ by
      have huk_le : ‖cyclicIdempotent q H k‖ ^ p' ≤ S :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p') (Finset.mem_univ k)
      have hpow_eq : ‖cyclicIdempotent q H k‖ ^ p =
          (‖cyclicIdempotent q H k‖ ^ p') ^ r := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp'.ne']
      rw [hpow_eq]
      by_cases hk0 : ‖cyclicIdempotent q H k‖ ^ p' = 0
      · rw [hk0, Real.zero_rpow hr0.ne', mul_zero]
      · have hk_pos : 0 < ‖cyclicIdempotent q H k‖ ^ p' :=
          lt_of_le_of_ne (Real.rpow_nonneg (norm_nonneg _) p') (Ne.symm hk0)
        calc (‖cyclicIdempotent q H k‖ ^ p') ^ r
          _ = (‖cyclicIdempotent q H k‖ ^ p') ^ (r - 1) * ‖cyclicIdempotent q H k‖ ^ p' := by
              rw [← Real.rpow_add_one hk_pos.ne', sub_add_cancel]
          _ ≤ S ^ (r - 1) * ‖cyclicIdempotent q H k‖ ^ p' :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hk_pos.le huk_le (sub_nonneg.mpr hr1)) hk_pos.le
    have hsum_rpow : (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p) ≤ S ^ r := by
      calc ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p
        _ ≤ ∑ k : ZMod q, S ^ (r - 1) * ‖cyclicIdempotent q H k‖ ^ p' :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = S ^ (r - 1) * S := by rw [← Finset.mul_sum]
        _ = S ^ r := by
            have hS_pos : 0 < S := by
              by_contra hS0
              have hS_eq0 : S = 0 := le_antisymm (not_lt.mp hS0) hS_nn
              have hall0 : ∀ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p = 0 := fun k ↦ by
                have hk0 : ‖cyclicIdempotent q H k‖ ^ p' = 0 :=
                  le_antisymm ((Finset.single_le_sum
                    (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p') (Finset.mem_univ k)).trans
                    hS_eq0.le) (Real.rpow_nonneg (norm_nonneg _) p')
                have hnorm0 : ‖cyclicIdempotent q H k‖ = 0 := by
                  by_contra hn
                  exact absurd hk0 (Real.rpow_pos_of_pos
                    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) p').ne'
                rw [hnorm0, Real.zero_rpow hp.ne']
              exact absurd (Finset.sum_eq_zero fun k _ ↦ hall0 k) hpos_p.ne'
            rw [← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
    have hγ2_nn : 0 ≤ γ / 2 := (half_pos hγ).le
    have hγ2r_nn : 0 ≤ (γ / 2) ^ r := Real.rpow_nonneg hγ2_nn r
    have hbound_S : (γ / 2) * S ≤ ‖cyclicIdempotent q H a‖ ^ p' := by linarith
    have hpow_S : ((γ / 2) * S) ^ r ≤ (‖cyclicIdempotent q H a‖ ^ p') ^ r :=
      Real.rpow_le_rpow (mul_nonneg hγ2_nn hS_nn) hbound_S hr0.le
    rw [Real.mul_rpow hγ2_nn hS_nn,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp'.ne'] at hpow_S
    calc 2 * (γ / 2) ^ r * ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p
      _ ≤ 2 * (γ / 2) ^ r * S ^ r :=
          mul_le_mul_of_nonneg_left hsum_rpow (mul_nonneg zero_le_two hγ2r_nn)
      _ = 2 * ((γ / 2) ^ r * S ^ r) := by ring
      _ ≤ 2 * ‖cyclicIdempotent q H a‖ ^ p :=
          mul_le_mul_of_nonneg_left hpow_S zero_le_two

/-- Specialization of `ZMod.cyclic_conc_rpow_upgrade` to $0 < p \le 1$: $\ell^p$ concentration
with constant $\gamma > 0$ implies $\ell^1$ concentration with constant $2 (\gamma / 2)^{1 / p}$. -/
theorem cyclic_conc_one_of_le_one {q : ℕ} [NeZero q] {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ : 0 < γ) (H : Finset (ZMod q)) (a : ZMod q)
    (hconc : γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p) ≤
      2 * ‖cyclicIdempotent q H a‖ ^ p) :
    2 * (γ / 2) ^ (1 / p) * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖) ≤
      2 * ‖cyclicIdempotent q H a‖ := by
  have h := cyclic_conc_rpow_upgrade hp0 hp1 hγ H a hconc
  simpa only [Real.rpow_one] using h

private lemma sum_stdAddChar_mul_eq {q : ℕ} [NeZero q] (t : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (t * x)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private lemma exists_nat_one_lt_mul_log_rpow {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → 1 < C * (Real.log (q : ℝ)) ^ α := by
  let B : ℝ := (2 / C) ^ (1 / α)
  refine ⟨Nat.ceil (Real.exp B) + 1, fun q hq ↦ ?_⟩
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_pos zero_lt_two hC).le _
  have hq_gt : Real.exp B < (q : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (Real.exp B) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    push_cast at h2
    linarith
  have hlog_gt : B < Real.log (q : ℝ) := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hq_gt
  have hbase_nn : 0 ≤ 2 / C := (div_pos zero_lt_two hC).le
  have hrpow_le : 2 / C ≤ (Real.log (q : ℝ)) ^ α := by
    have hB_rpow : B ^ α = 2 / C := by
      dsimp only [B]
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [← hB_rpow]
    exact Real.rpow_le_rpow hB_nn hlog_gt.le hα.le
  have hmul := mul_le_mul_of_nonneg_left hrpow_le hC.le
  rw [mul_div_cancel₀ _ hC.ne'] at hmul
  linarith

/-- **Trivial $\ell^1$ base-case lower bound on `ZMod q`**: for every $q \neq 0$, if
$\psi : \mathbb{Z}/q\mathbb{Z} \to \mathbb{R}$ satisfies $|\psi(\xi)| \ge 1$ everywhere, then its
normalized inverse Fourier transform has $\ell^1$ norm at least $1$. -/
theorem one_le_sum_norm_invDFT_of_one_le_abs {q : ℕ} [NeZero q] {ψ : ZMod q → ℝ}
    (hψ : ∀ ξ : ZMod q, 1 ≤ |ψ ξ|) :
    1 ≤ ∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ :=
  (hψ 0).trans (abs_le_sum_norm_invDFT ψ 0)

/-- **Discrete Parseval identity for `ZMod.cyclicIdempotent`**: for every $q \neq 0$ and every
frequency subset $H \subseteq \mathbb{Z}/q\mathbb{Z}$,
$\sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^2 = q \cdot |H|$. -/
theorem sum_norm_sq_cyclicIdempotent (q : ℕ) [NeZero q] (H : Finset (ZMod q)) :
    (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ 2) = (q : ℝ) * (H.card : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ k : ZMod q,
      ((‖cyclicIdempotent q H k‖ : ℂ) ^ 2) =
        cyclicIdempotent q H k * cyclicIdempotent q H (-k) := fun k ↦ by
    rw [cyclicIdempotent_neg, Complex.mul_conj']
  simp_rw [hsq, cyclicIdempotent_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ h₁ ∈ H, ∑ k : ZMod q, ∑ h₂ ∈ H,
          ZMod.stdAddChar (h₁ * k) * ZMod.stdAddChar (h₂ * -k)) =
        ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ∑ k : ZMod q, ZMod.stdAddChar ((h₁ - h₂) * k) := by
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ZMod.stdAddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hswap]
  have hinner : ∀ h₁ ∈ H,
      (∑ h₂ ∈ H, ∑ k : ZMod q, ZMod.stdAddChar ((h₁ - h₂) * k)) = (q : ℂ) := fun h₁ hh₁ ↦ by
    simp_rw [sum_stdAddChar_mul_eq, sub_eq_zero]
    simp [hh₁]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Inverse-Fourier $\ell^1$ norm of the constant function $1$ on `ZMod q`**: for every
$q \neq 0$, the normalized inverse DFT of $\psi \equiv 1$ is $\delta_{x, 0}$ and hence has $\ell^1$
norm identically equal to $1$. -/
theorem sum_norm_invDFT_const_one (q : ℕ) [NeZero q] :
    (∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, ((1 : ℝ) : ℂ) * ZMod.stdAddChar (η * x)‖) = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hterm : ∀ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, ((1 : ℝ) : ℂ) * ZMod.stdAddChar (η * x)‖ =
        if x = 0 then (1 : ℝ) else 0 := fun x ↦ by
    have hsum : (∑ η : ZMod q, ((1 : ℝ) : ℂ) * ZMod.stdAddChar (η * x)) =
        if x = 0 then (q : ℂ) else 0 := by
      simpa only [Complex.ofReal_one, one_mul, mul_comm _ x] using sum_stdAddChar_mul_eq x
    rw [hsum]
    split_ifs with hx
    · rw [inv_mul_cancel₀ hq_ne, norm_one]
    · rw [mul_zero, norm_zero]
  simp_rw [hterm]
  simp

/-- **Sharpness of the mean-zero hypothesis in Green–Konyagin**: for every $\alpha > 0$, no
polylogarithmic lower bound $C (\log q)^\alpha$ holds across large primes $q$ without the
mean-zero condition $\sum_{\xi} \psi(\xi) = 0$, as witnessed by $\psi \equiv 1$. -/
theorem not_greenKonyagin_polylog_without_mean_zero {α : ℝ} (hα : 0 < α) :
    ¬ ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ ψ : ZMod q → ℝ,
          (∀ ξ : ZMod q, 1 ≤ |ψ ξ|) →
          C * (Real.log (q : ℝ)) ^ α ≤
            ∑ x : ZMod q,
              ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  rintro ⟨C, hC, Q₀, _, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_one_lt_mul_log_rpow hC hα
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max Q₀ N)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hle := hbound q (le_trans (le_max_left _ _) hq_ge) (fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
  rw [sum_norm_invDFT_const_one q] at hle
  have hgt := hN q (le_trans (le_max_right _ _) hq_ge)
  linarith

/-- **Sharpness of the primality hypothesis in Green–Konyagin**: for every $\alpha > 0$, no
polylogarithmic lower bound $C (\log q)^\alpha$ holds across arbitrary nonzero moduli $q$, as
witnessed on even moduli $q = 2m$ by the alternating character
$\psi(\xi) = (-1)^{\mathrm{val}(\xi)}$, which is mean-zero with $|\psi| \equiv 1$ yet has
inverse-DFT $\ell^1$ norm identically $1$. -/
theorem not_greenKonyagin_polylog_without_prime {α : ℝ} (hα : 0 < α) :
    ¬ ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [NeZero q], Q₀ ≤ q →
        ∀ ψ : ZMod q → ℝ,
          (∑ ξ : ZMod q, ψ ξ) = 0 →
          (∀ ξ : ZMod q, 1 ≤ |ψ ξ|) →
          C * (Real.log (q : ℝ)) ^ α ≤
            ∑ x : ZMod q,
              ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  rintro ⟨C, hC, Q₀, _, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_one_lt_mul_log_rpow hC hα
  let m : ℕ := max (max Q₀ N) 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let q : ℕ := 2 * m
  have hq_ne0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq_ne0⟩
  have hm_lt : m < q := by omega
  have hm_ne0 : (m : ZMod q) ≠ 0 := by
    intro h0
    have hval := congr_arg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_zero] at hval
    omega
  have hm_add : (m : ZMod q) + (m : ZMod q) = 0 := by
    have h2m : ((m + m : ℕ) : ZMod q) = 0 := by
      have heq : m + m = q := by omega
      rw [heq, ZMod.natCast_self]
    simpa [Nat.cast_add] using h2m
  have hch_m : ZMod.stdAddChar (m : ZMod q) = -1 := by
    have hsq : ZMod.stdAddChar (m : ZMod q) * ZMod.stdAddChar (m : ZMod q) = 1 := by
      rw [← ZMod.stdAddChar.map_add_eq_mul, hm_add, AddChar.map_zero_eq_one]
    have hne1 : ZMod.stdAddChar (m : ZMod q) ≠ 1 := by
      intro h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h1
      exact hm_ne0 (ZMod.injective_stdAddChar h1)
    have hfac : (ZMod.stdAddChar (m : ZMod q) - 1) * (ZMod.stdAddChar (m : ZMod q) + 1) = 0 := by
      linear_combination hsq
    have hadd0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    linear_combination hadd0
  let ψ : ZMod q → ℝ := fun ξ ↦ if Even ξ.val then 1 else -1
  have hψ_char : ∀ ξ : ZMod q, (ψ ξ : ℂ) = ZMod.stdAddChar ((m : ZMod q) * ξ) := fun ξ ↦ by
    have hmul : (m : ZMod q) * ξ = ξ.val • (m : ZMod q) := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    rw [hmul, AddChar.map_nsmul_eq_pow, hch_m]
    dsimp only [ψ]
    split_ifs with hev
    · rw [Complex.ofReal_one, hev.neg_one_pow]
    · rw [Complex.ofReal_neg, Complex.ofReal_one, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
  have hmean : (∑ ξ : ZMod q, ψ ξ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    simp_rw [hψ_char, sum_stdAddChar_mul_eq]
    simp [hm_ne0]
  have hge1 : ∀ ξ : ZMod q, 1 ≤ |ψ ξ| := fun ξ ↦ by
    dsimp only [ψ]
    split_ifs <;> norm_num
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0
  have hl1 : (∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖) = 1 := by
    have hterm : ∀ x : ZMod q,
        ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ =
          if x = -(m : ZMod q) then (1 : ℝ) else 0 := fun x ↦ by
      have hsum : (∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)) =
          if (m : ZMod q) + x = 0 then (q : ℂ) else 0 := by
        have harg : ∀ η : ZMod q,
            (ψ η : ℂ) * ZMod.stdAddChar (η * x) =
              ZMod.stdAddChar (((m : ZMod q) + x) * η) := fun η ↦ by
          rw [hψ_char η, ← ZMod.stdAddChar.map_add_eq_mul]
          congr 1
          ring
        simp_rw [harg, sum_stdAddChar_mul_eq]
      rw [hsum]
      have hiff : (m : ZMod q) + x = 0 ↔ x = -(m : ZMod q) := add_eq_zero_iff_eq_neg'
      simp only [hiff]
      split_ifs
      · rw [inv_mul_cancel₀ hqC_ne, norm_one]
      · rw [mul_zero, norm_zero]
    simp_rw [hterm]
    simp
  have hq_ge_Q₀ : Q₀ ≤ q := by
    have h1 : Q₀ ≤ max Q₀ N := le_max_left _ _
    have h2 : max Q₀ N ≤ m := le_max_left _ _
    omega
  have hq_ge_N : N ≤ q := by
    have h1 : N ≤ max Q₀ N := le_max_right _ _
    have h2 : max Q₀ N ≤ m := le_max_left _ _
    omega
  have hle := hbound q hq_ge_Q₀ ψ hmean hge1
  rw [hl1] at hle
  have hgt := hN q hq_ge_N
  linarith

end UnconditionalBounds

section GreenKonyaginMegatheorem

/- Architectural overview (`rem:hic-green-konyagin-architecture`):
Green and Konyagin (2009) establish `ZMod.greenKonyagin_polylog_bound` for every
$\alpha < 1/3$ (subsequently sharpened by Sanders to $(\log q)^{1 - o(1)}$ via quasi-polynomial
Bogolyubov–Ruzsa theory) on $\mathbb{Z}/q\mathbb{Z}$ for primes $q$ by combining three mechanisms:
1. Regular Bohr-neighborhood localization $B(\Gamma, \rho) \subseteq \mathbb{Z}/q\mathbb{Z}$ of the
   sign partition $\{\psi \ge 1\} \sqcup \{\psi \le -1\}$ associated to a real mean-zero function
   $\psi : \mathbb{Z}/q\mathbb{Z} \to \mathbb{R}$ avoiding $(-1, 1)$.
2. A multiscale dichotomy at each Bohr scale between dissociated large-spectrum increments to
   $\|\mathcal{F}^{-1}\psi\|_{\ell^1}$ and low-rank spectral confinement via Chang's theorem,
   Plünnecke–Ruzsa inequalities, and Bogolyubov–Chang sumset estimates yielding a density increment
   on a narrower Bohr set.
3. Absence of nontrivial proper subgroups in $\mathbb{Z}/q\mathbb{Z}$ when $q$ is prime, preventing
   premature termination of the density-increment iteration across $\asymp (\log q)^{1/3}$
   scales. -/

/-- **Green–Konyagin cyclic Littlewood polylogarithmic bound**:
for every real exponent $\alpha < 1/3$, there exist $C > 0$ and $Q_0 \ge 3$ such that for every
prime $q \ge Q_0$ and every real-valued mean-zero function
$\psi : \mathbb{Z}/q\mathbb{Z} \to \mathbb{R}$ satisfying $|\psi(\xi)| \ge 1$ for all
$\xi \in \mathbb{Z}/q\mathbb{Z}$, the normalized inverse Fourier transform of $\psi$ has $\ell^1$
norm at least $C (\log q)^\alpha$. -/
theorem greenKonyagin_polylog_bound {α : ℝ} (hα : α < 1 / 3) :
    ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ ψ : ZMod q → ℝ,
          (∑ ξ : ZMod q, ψ ξ) = 0 →
          (∀ ξ : ZMod q, 1 ≤ |ψ ξ|) →
          C * (Real.log (q : ℝ)) ^ α ≤
            ∑ x : ZMod q,
              ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ :=
  greenKonyagin_polylog_bound_proof hα

/-- **Qualitative Green–Konyagin cyclic Littlewood theorem**: for every $M > 0$ and every
$\varepsilon > 0$, there exists $Q_0 \in \mathbb{N}$ such that for every prime $q \ge Q_0$ and
every real-valued mean-zero function $\psi : \mathbb{Z}/q\mathbb{Z} \to \mathbb{R}$ whose
normalized inverse Fourier transform has $\ell^1$ norm at most $M$, there exists
$\xi \in \mathbb{Z}/q\mathbb{Z}$ with $|\psi(\xi)| < \varepsilon$. -/
theorem greenKonyagin_cyclic_littlewood {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
      ∀ ψ : ZMod q → ℝ,
        (∑ ξ : ZMod q, ψ ξ) = 0 →
        (∑ x : ZMod q,
          ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖) ≤ M →
        ∃ ξ : ZMod q, |ψ ξ| < ε := by
  obtain ⟨C, hC, Q₀, _, hbound⟩ := greenKonyagin_polylog_bound (α := (1 / 4 : ℝ)) (by norm_num)
  let B : ℝ := ((M + 1) * ε⁻¹ / C) ^ (4 : ℕ)
  let Q₁ : ℕ := max Q₀ (Nat.ceil (Real.exp B) + 1)
  refine ⟨Q₁, fun q _ hq ψ hmean hsum ↦ ?_⟩
  by_contra hno
  simp only [not_exists, not_lt] at hno
  let ψ' : ZMod q → ℝ := fun ξ ↦ ε⁻¹ * ψ ξ
  have hmean' : (∑ ξ : ZMod q, ψ' ξ) = 0 := by
    simp only [ψ', ← Finset.mul_sum, hmean, mul_zero]
  have hge1 : ∀ ξ : ZMod q, 1 ≤ |ψ' ξ| := fun ξ ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
    exact (le_inv_mul_iff₀ hε).mpr (by simpa using hno ξ)
  have hq0 : Q₀ ≤ q := le_trans (le_max_left _ _) hq
  have hlow := hbound q hq0 ψ' hmean' hge1
  have hscale : (∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ' η : ℂ) * ZMod.stdAddChar (η * x)‖) =
      ε⁻¹ * ∑ x : ZMod q,
        ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfactor : (q : ℂ)⁻¹ * (∑ η : ZMod q, (ψ' η : ℂ) * ZMod.stdAddChar (η * x)) =
        ((ε⁻¹ : ℝ) : ℂ) *
          ((q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)) := by
      have hsum_eq : (∑ η : ZMod q, (ψ' η : ℂ) * ZMod.stdAddChar (η * x)) =
          ((ε⁻¹ : ℝ) : ℂ) * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        dsimp only [ψ']
        push_cast
        ring
      rw [hsum_eq]
      ring
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hε).le]
  rw [hscale] at hlow
  have hq_gt_exp : Real.exp B < (q : ℝ) := by
    have hceil : Nat.ceil (Real.exp B) + 1 ≤ q := le_trans (le_max_right _ _) hq
    have hle_ceil : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (Real.exp B) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hceil
    push_cast at hcast
    linarith
  have hB_nn : 0 ≤ B := by positivity
  have hlog_gt : B < Real.log (q : ℝ) := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hq_gt_exp
  have hrpow_gt : (M + 1) * ε⁻¹ / C ≤ (Real.log (q : ℝ)) ^ (1 / 4 : ℝ) := by
    have hbase_nn : 0 ≤ (M + 1) * ε⁻¹ / C := by positivity
    have heq_rpow : B ^ (1 / 4 : ℝ) = (M + 1) * ε⁻¹ / C := by
      dsimp only [B]
      rw [← Real.rpow_natCast ((M + 1) * ε⁻¹ / C) 4, ← Real.rpow_mul hbase_nn]
      norm_num
    rw [← heq_rpow]
    exact Real.rpow_le_rpow hB_nn hlog_gt.le (by norm_num)
  have hC_gt : M * ε⁻¹ < C * (Real.log (q : ℝ)) ^ (1 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow_gt hC.le
    rw [mul_div_cancel₀ _ hC.ne'] at hmul
    have hlt : M * ε⁻¹ < (M + 1) * ε⁻¹ :=
      mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hε)
    linarith
  have hM_le : ε⁻¹ * (∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖) ≤ M * ε⁻¹ := by
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hε).le
  linarith

/-- `ZMod.dft` dual formulation of `ZMod.greenKonyagin_cyclic_littlewood`: for every $M > 0$
and $\varepsilon > 0$, there exists $Q_0 \in \mathbb{N}$ such that for every prime $q \ge Q_0$ and
every $g : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ with $g(0) = 0$, real-valued `ZMod.dft`, and
$\sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|g(x)\| \le M$, there exists
$\xi \in \mathbb{Z}/q\mathbb{Z}$ with $\|\widehat{g}(\xi)\| < \varepsilon$. -/
theorem exists_dft_lt_of_l1_le {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
      ∀ g : ZMod q → ℂ,
        g 0 = 0 →
        (∀ ξ : ZMod q, (ZMod.dft g ξ).im = 0) →
        (∑ x : ZMod q, ‖g x‖) ≤ M →
        ∃ ξ : ZMod q, ‖ZMod.dft g ξ‖ < ε := by
  obtain ⟨Q₀, hQ₀⟩ := greenKonyagin_cyclic_littlewood hM hε
  refine ⟨Q₀, fun q _ hq g hg0 hreal hsum ↦ ?_⟩
  let ψ : ZMod q → ℝ := fun ξ ↦ (ZMod.dft g ξ).re
  have hdft_eq : ∀ ξ : ZMod q, ZMod.dft g ξ = (ψ ξ : ℂ) := fun ξ ↦
    Complex.ext rfl ((hreal ξ).trans (Complex.ofReal_im _).symm)
  have hmean : (∑ ξ : ZMod q, ψ ξ) = 0 := by
    have hinv0 := congr_fun (ZMod.dft.symm_apply_apply g) 0
    rw [hg0, ZMod.invDFT_apply] at hinv0
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hsumC : (∑ ξ : ZMod q, (ψ ξ : ℂ)) = 0 := by
      have hsmul : (q : ℂ)⁻¹ * (∑ ξ : ZMod q, (ψ ξ : ℂ)) = 0 := by
        rw [smul_eq_mul] at hinv0
        rw [← hinv0]
        congr 1
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [mul_zero, AddChar.map_zero_eq_one, one_smul, hdft_eq ξ]
      exact (mul_eq_zero.mp hsmul).resolve_left (inv_ne_zero hq_ne)
    exact Complex.ofReal_injective (by rw [Complex.ofReal_sum, Complex.ofReal_zero]; exact hsumC)
  have hinv_eq : ∀ x : ZMod q,
      (q : ℂ)⁻¹ * (∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)) = g x := fun x ↦ by
    have hinvx := congr_fun (ZMod.dft.symm_apply_apply g) x
    rw [ZMod.invDFT_apply, smul_eq_mul] at hinvx
    rw [← hinvx]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [hdft_eq η, smul_eq_mul, mul_comm]
  have hsum_inv : (∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖) ≤ M := by
    simpa only [hinv_eq] using hsum
  obtain ⟨ξ, hξ⟩ := hQ₀ q hq ψ hmean hsum_inv
  refine ⟨ξ, ?_⟩
  rw [hdft_eq ξ, Complex.norm_real, Real.norm_eq_abs]
  exact hξ

/-- **Prime-threshold decay of cyclic $\ell^1$ idempotent concentration**: for every $\gamma > 0$
there exists $Q_0 \in \mathbb{N}$ such that for every prime $q \ge Q_0$ and every nonempty subset
$H \subseteq \mathbb{Z}/q\mathbb{Z}$,
$2 \|f_H(1)\| < \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|$. -/
theorem exists_prime_threshold_l1_conc {γ : ℝ} (hγ : 0 < γ) :
    ∃ Q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
      ∀ (H : Finset (ZMod q)), H.Nonempty →
        2 * ‖cyclicIdempotent q H 1‖ <
          γ * ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by
  have hM : 0 < 2 / γ := div_pos zero_lt_two hγ
  obtain ⟨Q₀, hQ₀⟩ := greenKonyagin_cyclic_littlewood hM zero_lt_one
  refine ⟨max Q₀ 2, fun q _ hq H hH ↦ ?_⟩
  by_contra hnot
  rw [not_lt] at hnot
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
  have hqQ : Q₀ ≤ q := le_trans (le_max_left _ _) hq
  obtain ⟨H', h1, hle_half, hconc'⟩ :=
    exists_card_le_half_cyclicIdempotent_conc_of_nonempty hq2 hγ hH hnot
  have hH'_ne : H'.Nonempty := Finset.card_pos.mp (by omega)
  have hmean := sum_gkSpectrum (q := q) hH'_ne
  have hl1 : (∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (gkSpectrum q H' η : ℂ) * ZMod.stdAddChar (η * x)‖) ≤
      2 / γ := by
    simp_rw [invDFT_gkSpectrum_eq_gkTestFun hH'_ne]
    rw [sum_norm_gkTestFun hH'_ne]
    have hf1_le : ‖cyclicIdempotent q H' 1‖ ≤ (H'.card : ℝ) :=
      norm_cyclicIdempotent_le_card q H' 1
    have hsum_le : ∑ k : ZMod q, ‖cyclicIdempotent q H' k‖ ≤ (2 / γ) * (H'.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm _ γ]
      linarith
    have hr_pos : (0 : ℝ) < (H'.card : ℝ) := Nat.cast_pos.mpr hH'_ne.card_pos
    have hinv_le : ((H'.card : ℝ))⁻¹ * (∑ x : ZMod q, ‖cyclicIdempotent q H' x‖) ≤ 2 / γ := by
      rw [inv_mul_le_iff₀ hr_pos, mul_comm]
      exact hsum_le
    linarith
  obtain ⟨ξ, hξ⟩ := hQ₀ q hqQ (gkSpectrum q H') hmean hl1
  have hge1 := one_le_abs_gkSpectrum (q := q) h1 hle_half ξ
  linarith

/-- **Failure of prime-uniform $\ell^1$ concentration on `ZMod q`**: no constant $\gamma > 0$
satisfies $2 \|f_H(1)\| \ge \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|$ across every
prime $q$ for some nonempty $H \subseteq \mathbb{Z}/q\mathbb{Z}$. -/
theorem not_uniform_l1_conc :
    ¬ ∃ γ > 0, ∀ (q : ℕ) [Fact q.Prime],
        ∃ H : Finset (ZMod q), H.Nonempty ∧
          γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖) ≤
            2 * ‖cyclicIdempotent q H 1‖ := by
  rintro ⟨γ, hγ, hunif⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_prime_threshold_l1_conc hγ
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes Q₀
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨H, hH_ne, hconc⟩ := hunif q
  have hlt := hQ₀ q hq_ge H hH_ne
  linarith

/-- **Prime-threshold decay of cyclic $\ell^p$ idempotent concentration for $0 < p \le 1$**:
for every $0 < p \le 1$ and $\gamma > 0$ there exists $Q_0 \in \mathbb{N}$ such that for every
prime $q \ge Q_0$ and every nonempty subset $H \subseteq \mathbb{Z}/q\mathbb{Z}$,
$2 \|f_H(1)\|^p < \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^p$. -/
theorem exists_prime_threshold_lp_conc_of_le_one {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ : 0 < γ) :
    ∃ Q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
      ∀ (H : Finset (ZMod q)), H.Nonempty →
        2 * ‖cyclicIdempotent q H 1‖ ^ p <
          γ * ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p := by
  set γ₁ : ℝ := 2 * (γ / 2) ^ (1 / p)
  have hγ₁ : 0 < γ₁ := mul_pos zero_lt_two (Real.rpow_pos_of_pos (half_pos hγ) (1 / p))
  obtain ⟨Q₀, hQ₀⟩ := exists_prime_threshold_l1_conc hγ₁
  refine ⟨Q₀, fun q _ hq H hH ↦ ?_⟩
  by_contra hnot
  rw [not_lt] at hnot
  have hl1 := cyclic_conc_one_of_le_one hp0 hp1 hγ H 1 hnot
  have hlt := hQ₀ q hq H hH
  linarith

/-- **Failure of prime-uniform $\ell^p$ concentration on `ZMod q` for all $0 < p \le 1$**: for every
$0 < p \le 1$, no constant $\gamma > 0$ satisfies
$2 \|f_H(1)\|^p \ge \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^p$ across every prime $q$
for some nonempty $H \subseteq \mathbb{Z}/q\mathbb{Z}$. -/
theorem not_uniform_lp_conc_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ ∃ γ > 0, ∀ (q : ℕ) [Fact q.Prime],
        ∃ H : Finset (ZMod q), H.Nonempty ∧
          γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p) ≤
            2 * ‖cyclicIdempotent q H 1‖ ^ p := by
  rintro ⟨γ, hγ, hunif⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_prime_threshold_lp_conc_of_le_one hp0 hp1 hγ
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes Q₀
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨H, hH_ne, hconc⟩ := hunif q
  have hlt := hQ₀ q hq_ge H hH_ne
  linarith

/-- **Quantitative polylogarithmic upper bound on cyclic $\ell^1$ concentration**: for every
$\alpha < 1/3$ there exist $K > 0$ and $Q_0 \ge 3$ such that for every prime $q \ge Q_0$ and every
subset $H \subseteq \mathbb{Z}/q\mathbb{Z}$,
$2 \|f_H(1)\| \le K (\log q)^{-\alpha} \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|$. -/
theorem cyclic_l1_conc_le_log_rpow {α : ℝ} (hα : α < 1 / 3) :
    ∃ K > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ H : Finset (ZMod q),
          2 * ‖cyclicIdempotent q H 1‖ ≤
            K * (Real.log (q : ℝ)) ^ (-α) *
              ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by
  obtain ⟨C, hC, Q₀, hQ₀3, hbound⟩ := greenKonyagin_polylog_bound hα
  refine ⟨2 / C, div_pos zero_lt_two hC, Q₀, hQ₀3, fun q _ hq H ↦ ?_⟩
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have : 3 ≤ q := le_trans hQ₀3 hq
    exact_mod_cast (by omega : 1 < q)
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  by_cases hf1 : ‖cyclicIdempotent q H 1‖ = 0
  · rw [hf1, mul_zero]
    exact mul_nonneg (mul_nonneg (div_pos zero_lt_two hC).le (Real.rpow_nonneg hlog_pos.le (-α)))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · have hf1_pos : 0 < ‖cyclicIdempotent q H 1‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf1)
    have hH_ne : H.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [cyclicIdempotent_empty, norm_zero] at hf1_pos
      exact lt_irrefl 0 hf1_pos
    have hsum_pos : 0 < ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by
      refine Finset.sum_pos' (fun k _ ↦ norm_nonneg _) ⟨0, Finset.mem_univ 0, ?_⟩
      rw [cyclicIdempotent_zero, Complex.norm_natCast]
      exact Nat.cast_pos.mpr hH_ne.card_pos
    set γ : ℝ := 2 * ‖cyclicIdempotent q H 1‖ / ∑ k : ZMod q, ‖cyclicIdempotent q H k‖
    have hγ_pos : 0 < γ := div_pos (by positivity) hsum_pos
    have hconc : γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖) ≤
        2 * ‖cyclicIdempotent q H 1‖ := by
      dsimp only [γ]
      rw [div_mul_cancel₀ _ hsum_pos.ne']
    have hq2 : 2 ≤ q := by omega
    obtain ⟨H', h1, hle_half, hconc'⟩ :=
      exists_card_le_half_cyclicIdempotent_conc_of_nonempty hq2 hγ_pos hH_ne hconc
    have hH'_ne : H'.Nonempty := Finset.card_pos.mp (by omega)
    have hlow := hbound q hq (gkSpectrum q H') (sum_gkSpectrum hH'_ne)
      (one_le_abs_gkSpectrum h1 hle_half)
    simp_rw [invDFT_gkSpectrum_eq_gkTestFun hH'_ne] at hlow
    rw [sum_norm_gkTestFun hH'_ne] at hlow
    have hr_pos : (0 : ℝ) < (H'.card : ℝ) := Nat.cast_pos.mpr hH'_ne.card_pos
    have hf1'_le : ‖cyclicIdempotent q H' 1‖ ≤ (H'.card : ℝ) :=
      norm_cyclicIdempotent_le_card q H' 1
    have hsum'_le : ∑ k : ZMod q, ‖cyclicIdempotent q H' k‖ ≤ (2 / γ) * (H'.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ_pos, mul_comm _ γ]
      linarith
    have hinv_le : ((H'.card : ℝ))⁻¹ * (∑ x : ZMod q, ‖cyclicIdempotent q H' x‖) ≤ 2 / γ := by
      rw [inv_mul_le_iff₀ hr_pos, mul_comm]
      exact hsum'_le
    have hC_le : C * (Real.log (q : ℝ)) ^ α ≤ 2 / γ := by linarith
    have hrpow_pos : 0 < (Real.log (q : ℝ)) ^ α := Real.rpow_pos_of_pos hlog_pos α
    have hγ_le : γ ≤ (2 / C) * (Real.log (q : ℝ)) ^ (-α) := by
      rw [Real.rpow_neg hlog_pos.le]
      have hmul_le : γ * (C * (Real.log (q : ℝ)) ^ α) ≤ 2 := by
        have h1_le := (le_div_iff₀ hγ_pos).mp hC_le
        linarith
      have h2 : (2 / C) * ((Real.log (q : ℝ)) ^ α)⁻¹ = 2 / (C * (Real.log (q : ℝ)) ^ α) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ring
      rw [h2, le_div_iff₀ (mul_pos hC hrpow_pos)]
      exact hmul_le
    have hfin := mul_le_mul_of_nonneg_right hγ_le hsum_pos.le
    dsimp only [γ] at hfin
    rwa [div_mul_cancel₀ _ hsum_pos.ne'] at hfin

end GreenKonyaginMegatheorem

end ZMod

namespace AddCircle

open MeasureTheory

section McGeheePignoSmithBaseCases

private lemma integral_const_one_unitAddCircle :
    (∫ _ : UnitAddCircle, (1 : ℝ)) = 1 := by
  have h := UnitAddCircle.intervalIntegral_preimage (0 : ℝ) (fun _ : UnitAddCircle ↦ (1 : ℝ))
  rw [← h]
  simp

private lemma log_add_one_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ j : Fin N, (1 : ℝ) / ((j : ℕ) + 1 : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤
        (1 : ℝ) / ((n : ℝ) + 1) := by
      rw [← Real.log_div hn2.ne' hn1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
      have hsub : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- **Singleton $L^1$ norm of `AddCircle.trigIdempotent`**: for every integer frequency $k$,
$\int_{\mathrm{UnitAddCircle}} \|e_k(u)\|\,du = 1$. -/
theorem integral_norm_trigIdempotent_singleton (k : ℤ) :
    (∫ u : UnitAddCircle, ‖trigIdempotent {k} u‖) = 1 := by
  have h1 : (fun u : UnitAddCircle ↦ ‖trigIdempotent {k} u‖) = fun _ ↦ (1 : ℝ) := by
    ext u
    rw [trigIdempotent_apply, Finset.sum_singleton, fourier_apply, Circle.norm_coe]
  rw [h1, integral_const_one_unitAddCircle]

/-- **Cauchy–Schwarz $L^1 \le L^2$ upper bound for `AddCircle.trigIdempotent`**: for every finite
frequency set $S \subset \mathbb{Z}$,
$\int_{\mathrm{UnitAddCircle}} \|\sum_{k \in S} e_k(u)\|\,du \le \sqrt{|S|}$. -/
theorem integral_norm_trigIdempotent_le_sqrt (S : Finset ℤ) :
    (∫ u : UnitAddCircle, ‖trigIdempotent S u‖) ≤ Real.sqrt (S.card : ℝ) := by
  let f : UnitAddCircle → ℝ := fun u ↦ ‖trigIdempotent S u‖
  have hf_cont : Continuous f := (continuous_trigIdempotent S).norm
  have hf2_int : Integrable (fun u ↦ f u ^ 2) volume :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let m : ℝ := ∫ u : UnitAddCircle, f u
  have hvar_nn : 0 ≤ ∫ u : UnitAddCircle, (f u - m) ^ 2 :=
    integral_nonneg fun u ↦ sq_nonneg _
  have hmul_int : Integrable (fun u ↦ 2 * m * f u) volume :=
    (continuous_const.mul hf_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub_int : Integrable (fun u ↦ f u ^ 2 - 2 * m * f u) volume :=
    ((hf_cont.pow 2).sub (continuous_const.mul hf_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand : (fun u : UnitAddCircle ↦ (f u - m) ^ 2) =
      fun u ↦ (f u ^ 2 - 2 * m * f u) + m ^ 2 * (1 : ℝ) := by
    ext u
    ring
  rw [hexpand, integral_add hsub_int (integrable_const (m ^ 2 * (1 : ℝ))),
    integral_sub hf2_int hmul_int] at hvar_nn
  have h1 : (∫ u : UnitAddCircle, 2 * m * f u) = 2 * m * m := by
    simpa only [mul_assoc, m] using integral_const_mul (2 * m) f
  have h2 : (∫ _ : UnitAddCircle, m ^ 2 * (1 : ℝ)) = m ^ 2 := by
    rw [integral_const_mul (m ^ 2) (fun _ : UnitAddCircle ↦ (1 : ℝ)),
      integral_const_one_unitAddCircle, mul_one]
  rw [h1, h2] at hvar_nn
  have hsq_eq : (∫ u : UnitAddCircle, f u ^ 2) = (S.card : ℝ) := by
    have hhaar :=
      integral_haarAddCircle (T := 1) (f := fun u : UnitAddCircle ↦ ‖trigIdempotent S u‖ ^ 2)
    rw [inv_one, one_smul] at hhaar
    rw [← hhaar, integral_norm_sq_trigIdempotent]
  have hsq_le : m ^ 2 ≤ (S.card : ℝ) := by
    rw [hsq_eq] at hvar_nn
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le

/-- **Sharpness of strict monotonicity in McGehee–Pigno–Smith**: relaxing `StrictMono n` to weak
monotonicity (`Monotone n`) allows repeated frequencies with destructive cancellation
$e_0 - e_0 = 0$ and positive weighted coefficient sum, refuting any universal lower bound
$C > 0$. -/
theorem not_mcGeheePignoSmith_without_strictMono :
    ¬ ∃ C > 0, ∀ (N : ℕ) (n : Fin N → ℤ) (c : Fin N → ℂ), Monotone n →
      C * ∑ j : Fin N, ‖c j‖ / ((j : ℕ) + 1 : ℝ) ≤
        ∫ u : UnitAddCircle, ‖∑ j : Fin N, c j * fourier (n j) u‖ := by
  rintro ⟨C, hC, hbound⟩
  let n : Fin 2 → ℤ := fun _ ↦ 0
  let c : Fin 2 → ℂ := fun j ↦ if j.val = 0 then 1 else -1
  have hspec := hbound 2 n c monotone_const
  have hzero : ∀ u : UnitAddCircle, ‖∑ j : Fin 2, c j * fourier (n j) u‖ = 0 := fun u ↦ by
    rw [Fin.sum_univ_two]
    simp [n, c]
  simp_rw [hzero, integral_zero] at hspec
  rw [Fin.sum_univ_two] at hspec
  simp only [c, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, norm_one, norm_neg,
    Nat.cast_zero, Nat.cast_one] at hspec
  linarith

end McGeheePignoSmithBaseCases

section McGeheePignoSmith

/-- **McGehee–Pigno–Smith / Konyagin solution of Littlewood's $L^1$ norm conjecture**
(McGehee–Pigno–Smith 1981; Konyagin 1981): there exists an absolute constant $C > 0$ such that for
every $N \in \mathbb{N}$, every strictly increasing integer frequency sequence
$n : \mathrm{Fin}\,N \to \mathbb{Z}$, and every complex coefficient vector
$c : \mathrm{Fin}\,N \to \mathbb{C}$,
$$C \sum_{j = 0}^{N - 1} \frac{\|c_j\|}{j + 1} \le
  \int_{\mathrm{UnitAddCircle}} \left\|\sum_{j = 0}^{N - 1} c_j e_{n_j}(u)\right\|\,du.$$ -/
theorem mcGeheePignoSmith_l1_lower_bound :
    ∃ C > 0, ∀ (N : ℕ) (n : Fin N → ℤ) (c : Fin N → ℂ), StrictMono n →
      C * ∑ j : Fin N, ‖c j‖ / ((j : ℕ) + 1 : ℝ) ≤
        ∫ u : UnitAddCircle, ‖∑ j : Fin N, c j * fourier (n j) u‖ :=
  ⟨1 / 80, by norm_num, mcGeheePignoSmith_l1_lower_bound_const⟩

/-- **Littlewood's $L^1$ norm conjecture for unit-lower-bounded coefficients**: there exists an
absolute constant $C > 0$ such that for every finite set $S \subset \mathbb{Z}$ and every
$c : \mathbb{Z} \to \mathbb{C}$ with $\|c_k\| \ge 1$ on $S$,
$C \log(|S| + 1) \le \int_{\mathrm{UnitAddCircle}} \|\sum_{k \in S} c_k e_k(u)\|\,du$. -/
theorem littlewood_l1_norm_of_one_le_norm :
    ∃ C > 0, ∀ (S : Finset ℤ) (c : ℤ → ℂ), (∀ k ∈ S, 1 ≤ ‖c k‖) →
      C * Real.log ((S.card : ℝ) + 1) ≤
        ∫ u : UnitAddCircle, ‖∑ k ∈ S, c k * fourier k u‖ := by
  obtain ⟨C, hC, hMPS⟩ := mcGeheePignoSmith_l1_lower_bound
  refine ⟨C, hC, fun S c hc ↦ ?_⟩
  let e := S.orderEmbOfFin rfl
  let iso := S.orderIsoOfFin rfl
  have hsum_eq : ∀ u : UnitAddCircle,
      (∑ j : Fin S.card, c (e j) * fourier (e j) u) = ∑ k ∈ S, c k * fourier k u := fun u ↦ by
    rw [← Finset.sum_coe_sort S (fun k ↦ c k * fourier k u)]
    exact Equiv.sum_comp iso.toEquiv (fun k : S ↦ c k * fourier k u)
  have hharm : Real.log ((S.card : ℝ) + 1) ≤
      ∑ j : Fin S.card, ‖c (e j)‖ / ((j : ℕ) + 1 : ℝ) := by
    refine (log_add_one_le_harmonic S.card).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact div_le_div_of_nonneg_right (hc (e j) (Finset.orderEmbOfFin_mem S rfl j)) (by positivity)
  have hlow := hMPS S.card e (fun j ↦ c (e j)) e.strictMono
  simp_rw [hsum_eq] at hlow
  exact (mul_le_mul_of_nonneg_left hharm hC.le).trans hlow

/-- **Littlewood's $L^1$ norm bound for idempotent trigonometric polynomials on `UnitAddCircle`**:
there exists an absolute constant $C > 0$ such that for every finite frequency subset
$S \subset \mathbb{Z}$,
$C \log(|S| + 1) \le \int_{\mathrm{UnitAddCircle}} \|\sum_{k \in S} e_k(u)\|\,du$. -/
theorem littlewood_l1_norm_trigIdempotent :
    ∃ C > 0, ∀ S : Finset ℤ,
      C * Real.log ((S.card : ℝ) + 1) ≤
        ∫ u : UnitAddCircle, ‖trigIdempotent S u‖ := by
  obtain ⟨C, hC, hL⟩ := littlewood_l1_norm_of_one_le_norm
  refine ⟨C, hC, fun S ↦ ?_⟩
  have h := hL S (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ by simp)
  simpa only [one_mul, ← trigIdempotent_apply] using h

/-- **Littlewood's $L^1$ norm bound for one-sided Taylor idempotents**: there exists an absolute
constant $C > 0$ such that for every finite subset $H \subset \mathbb{N}$,
$C \log(|H| + 1) \le \int_0^1 \|T_H(\bar{x})\|\,dx$. -/
theorem littlewood_l1_norm_taylorIdempotent :
    ∃ C > 0, ∀ H : Finset ℕ,
      C * Real.log ((H.card : ℝ) + 1) ≤
        ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ := by
  obtain ⟨C, hC, hT⟩ := littlewood_l1_norm_trigIdempotent
  refine ⟨C, hC, fun H ↦ ?_⟩
  have h := hT (H.map ⟨Nat.cast, Nat.cast_injective⟩)
  rw [Finset.card_map, ← taylorIdempotent_def] at h
  have hint := UnitAddCircle.intervalIntegral_preimage (0 : ℝ) (fun u ↦ ‖taylorIdempotent H u‖)
  rw [zero_add] at hint
  rwa [← hint] at h

/-- **Littlewood's $L^1$ norm bound on `AddCircle T` with normalized Haar measure**: there exists a
period-independent constant $C > 0$ such that for every period $T > 0$ and every finite subset
$S \subset \mathbb{Z}$,
$C \log(|S| + 1) \le \int_{\mathrm{AddCircle}\,T} \|\sum_{k \in S} e_k(u)\|\,d\mu_{\mathrm{Haar}}$.
-/
theorem littlewood_l1_norm_trigIdempotent_addCircle :
    ∃ C > 0, ∀ (T : ℝ) [Fact (0 < T)] (S : Finset ℤ),
      C * Real.log ((S.card : ℝ) + 1) ≤
        ∫ u : AddCircle T, ‖trigIdempotent S u‖ ∂haarAddCircle := by
  obtain ⟨C, hC, hT⟩ := littlewood_l1_norm_trigIdempotent
  refine ⟨C, hC, fun T _ S ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := Fact.out
  have hscale : ∀ t : ℝ,
      trigIdempotent (T := T) S ((T * t : ℝ) : AddCircle T) =
        trigIdempotent (T := 1) S (t : UnitAddCircle) := fun t ↦ by
    simp only [trigIdempotent_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourier_coe_apply, fourier_coe_apply]
    congr 1
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
    push_cast
    field_simp [hTC]
  have hint :
      (∫ u : AddCircle T, ‖trigIdempotent S u‖ ∂haarAddCircle) =
        ∫ u : UnitAddCircle, ‖trigIdempotent S u‖ := by
    rw [integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage T (0 : ℝ)
        (fun u : AddCircle T ↦ ‖trigIdempotent S u‖), zero_add]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ ‖trigIdempotent (T := T) S (x : AddCircle T)‖) (a := (0 : ℝ)) (b := 1) hTpos.ne'
    simp only [mul_zero, mul_one, hscale] at hcomp
    rw [← hcomp]
    have hunit := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
      (fun u : UnitAddCircle ↦ ‖trigIdempotent S u‖)
    rw [zero_add] at hunit
    exact hunit
  rw [hint]
  exact hT S

end McGeheePignoSmith

end AddCircle
