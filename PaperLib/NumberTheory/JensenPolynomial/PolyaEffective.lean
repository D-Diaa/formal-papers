module

public import PaperLib.NumberTheory.JensenPolynomial.SectorOperator

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Polya's Hyperbolicity Criterion and Unconditional Hyperbolicity for $1 \le d \le 8$

This module establishes the symmetric Hadamard product of $\xi(1/2 + z)$, Polya's equivalence
between `RiemannHypothesis` and hyperbolicity of all Jensen polynomials $J_\gamma^{d, n}(X)$ of
`riemannXiGamma`, and the unconditional hyperbolicity of $J_\gamma^{d, n}(X)$ for $1 \le d \le 8$
and all $n \in \mathbb{N}$:

1. **Symmetric Hadamard Product (`riemannXi_half_add_eq_tprod_upper`)**:
   $$\xi\!\left(\frac{1}{2} + z\right) = \xi\!\left(\frac{1}{2}\right)
     \prod_{\mathrm{Im}\,\rho > 0} \left(1 - \frac{z^2}{(\rho - 1/2)^2}\right).$$
2. **Polya's Criterion (`riemannHypothesis_iff_forall_isHyperbolic_jensenPoly`,
   `riemannHypothesis_iff_forall_isHyperbolic_jensenPoly_zero`)**:
   `RiemannHypothesis` holds if and only if $J_\gamma^{d, n}(X)$ is hyperbolic for all
   $d, n \in \mathbb{N}$, and equivalently if and only if $J_\gamma^{d, 0}(X)$ is hyperbolic for
   all $d \ge 1$.
3. **Unconditional Hyperbolicity for $1 \le d \le 8$
   (`isHyperbolic_jensenPoly_riemannXiGamma_of_le_eight`)**:
   Combining `four_lt_abs_im_zetaZeroVal` with `Polynomial.isHyperbolic_polyDiffOp_of_sector_roots`
   at cone slope $\kappa = 16 / 63$ and Hurwitz closedness gives hyperbolicity of
   $J_\gamma^{d, n}(X)$ for all $1 \le d \le 8$ and all $n \in \mathbb{N}$.

## Main declarations

* `riemannXi_half_add_eq_tprod_upper`.
* `isHyperbolic_jensenPoly_riemannXiGamma_of_le_eight`.
* `isHyperbolic_jensenPoly_riemannXiGamma_of_riemannHypothesis`.
* `riemannHypothesis_iff_criticalStrip`.
-/

@[expose] public section

open Filter Set Topology
open scoped Polynomial ComplexConjugate

/-! ### 1. Symmetric Hadamard Product and Real Polynomial Approximants -/

private abbrev UpperZetaZeroIdx : Type :=
  {i : Complex.ZetaZeroIdx // 0 < (Complex.zetaZeroVal i).im}

private noncomputable def zetaZeroBeta (u : UpperZetaZeroIdx) : ℂ :=
  Complex.zetaZeroVal u.1 - 1 / 2

private lemma four_lt_norm_zetaZeroBeta (u : UpperZetaZeroIdx) :
    4 < ‖zetaZeroBeta u‖ := by
  have him : 4 < |(Complex.zetaZeroVal u.1).im| := four_lt_abs_im_zetaZeroVal u.1
  have him_eq : (zetaZeroBeta u).im = (Complex.zetaZeroVal u.1).im := by
    dsimp [zetaZeroBeta]; simp
  calc
    (4 : ℝ) < |(zetaZeroBeta u).im| := by rwa [him_eq]
    _ ≤ ‖zetaZeroBeta u‖ := Complex.abs_im_le_norm _

private lemma zetaZeroBeta_ne_zero (u : UpperZetaZeroIdx) : zetaZeroBeta u ≠ 0 :=
  norm_pos_iff.mp (by linarith [four_lt_norm_zetaZeroBeta u])

private lemma summable_inv_norm_zetaZeroBeta_sq :
    Summable (fun u : UpperZetaZeroIdx ↦ (‖zetaZeroBeta u‖ ^ 2)⁻¹) := by
  have hsub : Summable (fun u : UpperZetaZeroIdx ↦ (‖Complex.zetaZeroVal u.1‖ ^ 2)⁻¹) :=
    Complex.summable_zetaZeroVal_inv_norm_sq.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun u ↦ ?_) (hsub.mul_left 4)
  have hval_le : ‖Complex.zetaZeroVal u.1‖ ≤ 2 * ‖zetaZeroBeta u‖ := by
    have h4 : 4 < ‖zetaZeroBeta u‖ := four_lt_norm_zetaZeroBeta u
    have h1 : Complex.zetaZeroVal u.1 = zetaZeroBeta u + 1 / 2 := by dsimp [zetaZeroBeta]; ring
    rw [h1]
    have htri := norm_add_le (zetaZeroBeta u) (1 / 2 : ℂ)
    norm_num at htri
    linarith
  have hv_pos : 0 < ‖Complex.zetaZeroVal u.1‖ :=
    norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero u.1)
  have hsq : ‖Complex.zetaZeroVal u.1‖ ^ 2 ≤ 4 * ‖zetaZeroBeta u‖ ^ 2 := by nlinarith
  have hb_pos : 0 < ‖zetaZeroBeta u‖ ^ 2 :=
    sq_pos_of_pos (lt_trans (by norm_num) (four_lt_norm_zetaZeroBeta u))
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hb_pos (sq_pos_of_pos hv_pos)]
  linarith

private lemma hasProdLocallyUniformlyOn_xiEvenProd :
    HasProdLocallyUniformlyOn
      (fun (u : UpperZetaZeroIdx) (w : ℂ) ↦ 1 - w / (zetaZeroBeta u) ^ 2)
      (fun w : ℂ ↦ ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2))
      Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set B : ℝ := max M 0
  have hbd : ∀ᶠ u : UpperZetaZeroIdx in cofinite, ∀ w ∈ K,
      ‖(-w / (zetaZeroBeta u) ^ 2)‖ ≤ B * (‖zetaZeroBeta u‖ ^ 2)⁻¹ := by
    refine Eventually.of_forall fun u w hw ↦ ?_
    have hwB : ‖w‖ ≤ B := by
      have h1 := Metric.mem_closedBall.mp (hM hw)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left M 0)
    rw [norm_div, norm_neg, norm_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hwB (by positivity)
  have hprod := Summable.hasProdUniformlyOn_one_add
    (f := fun (u : UpperZetaZeroIdx) (w : ℂ) ↦ -w / (zetaZeroBeta u) ^ 2)
    hK (summable_inv_norm_zetaZeroBeta_sq.mul_left B) hbd
    (fun u ↦ (differentiable_id.neg.div_const ((zetaZeroBeta u) ^ 2)).continuous.continuousOn)
  refine (hprod.congr (Eventually.of_forall fun F w _ ↦
    Finset.prod_congr rfl fun _ _ ↦ by ring)).congr_right fun w _ ↦ ?_
  exact tprod_congr fun _ ↦ by ring

private lemma summable_norm_weierstrassFactorOne_sub_one (s : ℂ) :
    Summable (fun i : Complex.ZetaZeroIdx ↦
      ‖Complex.weierstrassFactor 1 (s / Complex.zetaZeroVal i) - 1‖) := by
  set M : ℝ := max ‖s‖ 0
  refine (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (M ^ 2)).of_norm_bounded_eventually ?_
  filter_upwards [(Complex.finite_zetaZeroIdx_norm_le M).eventually_cofinite_notMem] with i hi
  have hiM : M < ‖Complex.zetaZeroVal i‖ := not_le.mp hi
  have hi0 : 0 < ‖Complex.zetaZeroVal i‖ := (le_max_right ‖s‖ 0).trans_lt hiM
  have hsM : ‖s‖ ≤ M := le_max_left _ _
  have hdiv : ‖s / Complex.zetaZeroVal i‖ ≤ 1 := by
    rw [norm_div, div_le_one hi0]
    exact hsM.trans hiM.le
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖Complex.weierstrassFactor 1 (s / Complex.zetaZeroVal i) - 1‖
      ≤ ‖s / Complex.zetaZeroVal i‖ ^ 2 := Complex.norm_weierstrassFactor_sub_one_le 1 hdiv
    _ = ‖s‖ ^ 2 * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
          rw [norm_div, div_pow, div_eq_mul_inv]
    _ ≤ M ^ 2 * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by gcongr

private lemma multipliable_and_tprod_zetaZeroIdx_even (w : ℂ)
    (hprod_half_ne : Complex.zetaCanonicalProd (1 / 2) ≠ 0) :
    Summable (fun i : Complex.ZetaZeroIdx ↦
      ‖-(w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2)‖) ∧
    Multipliable (fun i : Complex.ZetaZeroIdx ↦
      1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2) ∧
    (∏' i : Complex.ZetaZeroIdx, (1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2)) =
      (Complex.zetaCanonicalProd (1 / 2 + w) * Complex.zetaCanonicalProd (1 / 2 - w)) /
        (Complex.zetaCanonicalProd (1 / 2)) ^ 2 := by
  have hp_of : ∀ s : ℂ, HasProd
      (fun i : Complex.ZetaZeroIdx ↦ Complex.weierstrassFactor 1 (s / Complex.zetaZeroVal i))
      (Complex.zetaCanonicalProd s) := by
    intro s
    have hm : Multipliable (fun i : Complex.ZetaZeroIdx ↦
        Complex.weierstrassFactor 1 (s / Complex.zetaZeroVal i)) := by
      simpa [add_sub_cancel] using
        multipliable_one_add_of_summable (summable_norm_weierstrassFactorOne_sub_one s)
    rw [Complex.zetaCanonicalProd_def]
    exact hm.hasProd
  have hp_num := (hp_of (1 / 2 + w)).mul (hp_of (1 / 2 - w))
  have hp_den := (hp_of (1 / 2)).mul (hp_of (1 / 2))
  rw [← sq] at hp_den
  have hsum_even : Summable
      (fun i : Complex.ZetaZeroIdx ↦ ‖-(w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2)‖) := by
    have hsum_inv2 : Summable
        (fun i : Complex.ZetaZeroIdx ↦ (4 * ‖w‖ ^ 2) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) :=
      Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (4 * ‖w‖ ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsum_inv2
    have hρ_gt : 4 < ‖Complex.zetaZeroVal i‖ :=
      (four_lt_abs_im_zetaZeroVal i).trans_le (Complex.abs_im_le_norm _)
    have hβ_ge : (1 / 2 : ℝ) * ‖Complex.zetaZeroVal i‖ ≤ ‖Complex.zetaZeroVal i - 1 / 2‖ := by
      have htri := norm_sub_norm_le (Complex.zetaZeroVal i) (1 / 2 : ℂ)
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    have hρ_pos : 0 < ‖Complex.zetaZeroVal i‖ := by linarith
    rw [norm_neg, norm_div, norm_pow, norm_pow]
    have hsq_ge : ((1 / 2 : ℝ) * ‖Complex.zetaZeroVal i‖) ^ 2 ≤
        ‖Complex.zetaZeroVal i - 1 / 2‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hβ_ge 2
    calc
      ‖w‖ ^ 2 / ‖Complex.zetaZeroVal i - 1 / 2‖ ^ 2
        ≤ ‖w‖ ^ 2 / ((1 / 2 : ℝ) * ‖Complex.zetaZeroVal i‖) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_ge
      _ = (4 * ‖w‖ ^ 2) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by ring
  have hm_even : Multipliable
      (fun i : Complex.ZetaZeroIdx ↦ 1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2) := by
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hsum_even
  have hp_prod_eq : HasProd
      (fun i : Complex.ZetaZeroIdx ↦
        (1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2) *
          (Complex.weierstrassFactor 1 ((1 / 2) / Complex.zetaZeroVal i) *
            Complex.weierstrassFactor 1 ((1 / 2) / Complex.zetaZeroVal i)))
      ((∏' i : Complex.ZetaZeroIdx, (1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2)) *
        (Complex.zetaCanonicalProd (1 / 2)) ^ 2) :=
    hm_even.hasProd.mul hp_den
  have hp_prod_num : HasProd
      (fun i : Complex.ZetaZeroIdx ↦
        (1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2) *
          (Complex.weierstrassFactor 1 ((1 / 2) / Complex.zetaZeroVal i) *
            Complex.weierstrassFactor 1 ((1 / 2) / Complex.zetaZeroVal i)))
      (Complex.zetaCanonicalProd (1 / 2 + w) * Complex.zetaCanonicalProd (1 / 2 - w)) := by
    refine hp_num.congr_fun fun i ↦ ?_
    simp only [Complex.weierstrassFactor_one_left]
    set ρ : ℂ := Complex.zetaZeroVal i
    have hρ_ne : ρ ≠ 0 := Complex.zetaZeroVal_ne_zero i
    have hβ_ne : ρ - 1 / 2 ≠ 0 := by
      intro h0
      have him := (Complex.zetaZeroVal_mem_criticalStrip i).2.2
      have heq : ρ = 1 / 2 := sub_eq_zero.mp h0
      dsimp [ρ] at heq
      rw [heq] at him; norm_num at him
    have hexp_sum : Complex.exp ((1 / 2 + w) / ρ) * Complex.exp ((1 / 2 - w) / ρ) =
        Complex.exp ((1 / 2) / ρ) * Complex.exp ((1 / 2) / ρ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hfac : ∀ u : ℂ, 1 - u / ρ = (ρ - u) / ρ := fun u ↦ one_sub_div hρ_ne
    symm
    calc
      (1 - (1 / 2 + w) / ρ) * Complex.exp ((1 / 2 + w) / ρ) *
          ((1 - (1 / 2 - w) / ρ) * Complex.exp ((1 / 2 - w) / ρ))
        = ((1 - (1 / 2 + w) / ρ) * (1 - (1 / 2 - w) / ρ)) *
            (Complex.exp ((1 / 2 + w) / ρ) * Complex.exp ((1 / 2 - w) / ρ)) := by ring
      _ = ((1 - (1 / 2 + w) / ρ) * (1 - (1 / 2 - w) / ρ)) *
            (Complex.exp ((1 / 2) / ρ) * Complex.exp ((1 / 2) / ρ)) := by rw [hexp_sum]
      _ = ((1 - w ^ 2 / (ρ - 1 / 2) ^ 2) * ((1 - (1 / 2) / ρ) * (1 - (1 / 2) / ρ))) *
            (Complex.exp ((1 / 2) / ρ) * Complex.exp ((1 / 2) / ρ)) := by
          congr 1
          rw [hfac, hfac, hfac, one_sub_div (pow_ne_zero 2 hβ_ne),
            div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
            div_eq_div_iff (mul_ne_zero hρ_ne hρ_ne)
              (mul_ne_zero (pow_ne_zero 2 hβ_ne) (mul_ne_zero hρ_ne hρ_ne))]
          ring
      _ = (1 - w ^ 2 / (ρ - 1 / 2) ^ 2) *
            ((1 - (1 / 2) / ρ) * Complex.exp ((1 / 2) / ρ) *
              ((1 - (1 / 2) / ρ) * Complex.exp ((1 / 2) / ρ))) := by ring
  have htprod_eq :
      (∏' i : Complex.ZetaZeroIdx, (1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2)) =
        (Complex.zetaCanonicalProd (1 / 2 + w) * Complex.zetaCanonicalProd (1 / 2 - w)) /
          (Complex.zetaCanonicalProd (1 / 2)) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hprod_half_ne)]
    exact hp_prod_eq.unique hp_prod_num
  exact ⟨hsum_even, hm_even, htprod_eq⟩

private lemma riemannXi_div_sq_eq_tprod_sq (w : ℂ) :
    (riemannXi (1 / 2 + w) / riemannXi (1 / 2)) ^ 2 =
      (∏' u : UpperZetaZeroIdx, (1 - w ^ 2 / (zetaZeroBeta u) ^ 2)) ^ 2 := by
  let f : ℂ → ℂ := fun z ↦ riemannXi (1 / 2 + z) / riemannXi (1 / 2)
  let g : ℂ → ℂ := fun z ↦ ∏' u : UpperZetaZeroIdx, (1 - z ^ 2 / (zetaZeroBeta u) ^ 2)
  have hxi_ne : riemannXi (1 / 2) ≠ 0 := riemannXi_half_ne_zero
  obtain ⟨a, b, hhad⟩ := Complex.hadamard_factorization_zetaEntireCompletion
  have h_even : riemannXi (1 / 2 - w) = riemannXi (1 / 2 + w) := by
    have h1 := riemannXi_one_sub (1 / 2 + w)
    rw [show (1 : ℂ) - (1 / 2 + w) = 1 / 2 - w by ring] at h1
    exact h1
  have h2xi : ∀ s : ℂ, 2 * riemannXi s =
      Complex.exp (a + b * s) * Complex.zetaCanonicalProd s :=
    fun s ↦ (two_mul_riemannXi s).trans (hhad s)
  have hprod_half_ne : Complex.zetaCanonicalProd (1 / 2) ≠ 0 := by
    intro h0
    have h := h2xi (1 / 2)
    rw [h0, mul_zero] at h
    exact mul_ne_zero two_ne_zero hxi_ne h
  have hf_sq_prod : (f w) ^ 2 =
      (Complex.zetaCanonicalProd (1 / 2 + w) * Complex.zetaCanonicalProd (1 / 2 - w)) /
        (Complex.zetaCanonicalProd (1 / 2)) ^ 2 := by
    dsimp only [f]
    have h_num1 := h2xi (1 / 2 + w)
    have h_num2 := h2xi (1 / 2 - w)
    have h_den := h2xi (1 / 2)
    rw [h_even] at h_num2
    have hmul_eq : (2 * riemannXi (1 / 2 + w)) ^ 2 =
        Complex.exp (2 * a + b) *
          (Complex.zetaCanonicalProd (1 / 2 + w) * Complex.zetaCanonicalProd (1 / 2 - w)) := by
      calc
        (2 * riemannXi (1 / 2 + w)) ^ 2
          = (2 * riemannXi (1 / 2 + w)) * (2 * riemannXi (1 / 2 + w)) := sq _
        _ = (Complex.exp (a + b * (1 / 2 + w)) * Complex.zetaCanonicalProd (1 / 2 + w)) *
              (Complex.exp (a + b * (1 / 2 - w)) * Complex.zetaCanonicalProd (1 / 2 - w)) := by
              rw [← h_num1, ← h_num2]
        _ = (Complex.exp (a + b * (1 / 2 + w)) * Complex.exp (a + b * (1 / 2 - w))) *
              (Complex.zetaCanonicalProd (1 / 2 + w) *
                Complex.zetaCanonicalProd (1 / 2 - w)) := by ring
        _ = Complex.exp (2 * a + b) *
              (Complex.zetaCanonicalProd (1 / 2 + w) *
                Complex.zetaCanonicalProd (1 / 2 - w)) := by
              rw [← Complex.exp_add]; congr 2; ring
    have hden_sq : (2 * riemannXi (1 / 2)) ^ 2 =
        Complex.exp (2 * a + b) * (Complex.zetaCanonicalProd (1 / 2)) ^ 2 := by
      rw [h_den, mul_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hexp_ne : Complex.exp (2 * a + b) ≠ 0 := Complex.exp_ne_zero _
    have h4_eq : (riemannXi (1 / 2 + w) / riemannXi (1 / 2)) ^ 2 =
        (2 * riemannXi (1 / 2 + w)) ^ 2 / (2 * riemannXi (1 / 2)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 two_ne_zero)]
    rw [h4_eq, hmul_eq, hden_sq, mul_div_mul_left _ _ hexp_ne]
  obtain ⟨hsum_even, hm_even, htprod_eq⟩ :=
    multipliable_and_tprod_zetaZeroIdx_even w hprod_half_ne
  let S : Set Complex.ZetaZeroIdx := {i | 0 < (Complex.zetaZeroVal i).im}
  let feven : Complex.ZetaZeroIdx → ℂ :=
    fun i ↦ 1 - w ^ 2 / (Complex.zetaZeroVal i - 1 / 2) ^ 2
  have hm_S : Multipliable (feven ∘ (↑) : S → ℂ) := by
    dsimp only [feven, Function.comp_def]
    simpa [sub_eq_add_neg] using
      multipliable_one_add_of_summable (hsum_even.comp_injective Subtype.val_injective)
  have hm_Sc : Multipliable (feven ∘ (↑) : ↑Sᶜ → ℂ) := by
    dsimp only [feven, Function.comp_def]
    simpa [sub_eq_add_neg] using
      multipliable_one_add_of_summable (hsum_even.comp_injective Subtype.val_injective)
  have hsplit : (∏' i : Complex.ZetaZeroIdx, feven i) =
      (∏' x : S, feven x) * ∏' x : ↑Sᶜ, feven x :=
    (Multipliable.tprod_mul_tprod_compl (f := feven) hm_S hm_Sc).symm
  change (f w) ^ 2 = (g w) ^ 2
  rw [hf_sq_prod, ← htprod_eq]
  change (∏' i : Complex.ZetaZeroIdx, feven i) = (g w) ^ 2
  rw [hsplit]
  let e_compl : UpperZetaZeroIdx ≃ ↑Sᶜ :=
    { toFun := fun u ↦ ⟨Complex.zetaZeroOneSub u.1, by
        change ¬ 0 < (Complex.zetaZeroVal (Complex.zetaZeroOneSub u.1)).im
        rw [Complex.zetaZeroVal_zetaZeroOneSub]
        simp only [Complex.sub_im, Complex.one_im, zero_sub, Left.neg_pos_iff]
        linarith [u.2]⟩
      invFun := fun v ↦ ⟨Complex.zetaZeroOneSub.symm v.1, by
        have hv : ¬ 0 < (Complex.zetaZeroVal v.1).im := v.2
        have him_ne : (Complex.zetaZeroVal v.1).im ≠ 0 :=
          (Complex.zetaZeroVal_mem_criticalStrip v.1).2.2
        have hlt : (Complex.zetaZeroVal v.1).im < 0 := lt_of_le_of_ne (not_lt.mp hv) him_ne
        have hval := Complex.zetaZeroVal_zetaZeroOneSub (Complex.zetaZeroOneSub.symm v.1)
        rw [Complex.zetaZeroOneSub.apply_symm_apply] at hval
        have hre_im := congrArg Complex.im hval
        simp only [Complex.sub_im, Complex.one_im, zero_sub] at hre_im
        linarith⟩
      left_inv := fun u ↦ Subtype.ext (Complex.zetaZeroOneSub.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (Complex.zetaZeroOneSub.apply_symm_apply v.1) }
  have hprod_compl :
      (∏' v : ↑Sᶜ, feven v) = g w := by
    rw [← e_compl.tprod_eq]
    dsimp only [feven, g, e_compl, zetaZeroBeta]
    congr 1
    ext u
    simp only [Equiv.coe_fn_mk]
    rw [Complex.zetaZeroVal_zetaZeroOneSub]
    have hsq_neg : (1 - Complex.zetaZeroVal u.1 - 1 / 2) ^ 2 =
        (Complex.zetaZeroVal u.1 - 1 / 2) ^ 2 := by ring
    rw [hsq_neg]
  have hprod_S : (∏' u : S, feven u) = g w := rfl
  rw [hprod_S, hprod_compl, sq]

/-- **Symmetric Hadamard Product Formula for $\xi(1/2 + z)$**:
$$\xi\!\left(\frac{1}{2} + z\right) =
  \xi\!\left(\frac{1}{2}\right) \prod_{\mathrm{Im}\,\rho > 0}
    \left(1 - \frac{z^2}{(\rho - 1/2)^2}\right) \qquad (z \in \mathbb{C}).$$ -/
theorem riemannXi_half_add_eq_tprod_upper (z : ℂ) :
    riemannXi (1 / 2 + z) =
      riemannXi (1 / 2) *
        ∏' u : {i : Complex.ZetaZeroIdx // 0 < (Complex.zetaZeroVal i).im},
          (1 - z ^ 2 / (Complex.zetaZeroVal u.1 - 1 / 2) ^ 2) := by
  let f : ℂ → ℂ := fun w ↦ riemannXi (1 / 2 + w) / riemannXi (1 / 2)
  let g : ℂ → ℂ := fun w ↦ ∏' u : UpperZetaZeroIdx, (1 - w ^ 2 / (zetaZeroBeta u) ^ 2)
  have hxi_ne : riemannXi (1 / 2) ≠ 0 := riemannXi_half_ne_zero
  have hf_diff : Differentiable ℂ f :=
    (differentiable_riemannXi.comp ((differentiable_const (1 / 2 : ℂ)).add differentiable_id)
      ).div_const _
  have hg_base_diff : Differentiable ℂ
      (fun w : ℂ ↦ ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2)) := by
    rw [← differentiableOn_univ]
    have htend : TendstoLocallyUniformlyOn
        (fun (F : Finset UpperZetaZeroIdx) (w : ℂ) ↦
          ∏ u ∈ F, (1 - w / (zetaZeroBeta u) ^ 2))
        (fun w : ℂ ↦ ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2))
        atTop Set.univ := hasProdLocallyUniformlyOn_xiEvenProd
    refine htend.differentiableOn (Eventually.of_forall fun F ↦ ?_) isOpen_univ
    have hprod_diff : Differentiable ℂ (fun w : ℂ ↦ ∏ u ∈ F, (1 - w / (zetaZeroBeta u) ^ 2)) := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 : Differentiable ℂ (fun w : ℂ ↦ 1 - w / (zetaZeroBeta a) ^ 2) :=
          (differentiable_const 1).sub (differentiable_id.div_const _)
        simpa [Finset.prod_insert ha] using h1.fun_mul ih
    exact hprod_diff.differentiableOn
  have hg_diff : Differentiable ℂ g := hg_base_diff.comp (differentiable_id.pow 2)
  have hsq_eq : ∀ w : ℂ, (f w) ^ 2 = (g w) ^ 2 := riemannXi_div_sq_eq_tprod_sq
  have hf0 : f 0 = 1 := by dsimp [f]; rw [add_zero, div_self hxi_ne]
  have hg0 : g 0 = 1 := by dsimp [g]; simp
  have hsum0 : f 0 + g 0 ≠ 0 := by rw [hf0, hg0]; norm_num
  have hcont_sum : ContinuousAt (fun w ↦ f w + g w) 0 :=
    (hf_diff.continuous.add hg_diff.continuous).continuousAt
  have hev_ne : ∀ᶠ w in 𝓝 (0 : ℂ), f w + g w ≠ 0 := hcont_sum.eventually_ne hsum0
  have hev_eq : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hev_ne] with w hw_ne
    have hfac : (f w - g w) * (f w + g w) = 0 := by linear_combination hsq_eq w
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hw_ne)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w :=
    (hev_eq.filter_mono nhdsWithin_le_nhds).frequently
  have han_f : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf_diff.analyticAt w
  have han_g : AnalyticOnNhd ℂ g Set.univ := fun w _ ↦ hg_diff.analyticAt w
  have hall_eq := han_f.eqOn_of_preconnected_of_frequently_eq han_g isPreconnected_univ
    (mem_univ 0) hfreq (mem_univ z)
  dsimp only [f, g, zetaZeroBeta] at hall_eq
  rw [mul_comm]
  exact (div_eq_iff hxi_ne).mp hall_eq

private lemma eq_zero_of_hasSum_pow_eq_zero_on_unit_ball {d : ℕ → ℂ}
    (hball : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun m : ℕ ↦ d m * w ^ m) 0) (k : ℕ) :
    d k = 0 := by
  have hlim0 : Tendsto (fun j : ℕ ↦ ‖d j * ((3 / 4 : ℝ) : ℂ) ^ j‖) atTop (𝓝 0) :=
    tendsto_norm_zero.comp ((hball ((3 / 4 : ℝ) : ℂ) (by norm_num)).summable.tendsto_atTop_zero)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim0 1 one_pos
  let B : ℝ := 1 + ∑ j ∈ Finset.range N₀, ‖d j‖ * (3 / 4 : ℝ) ^ j
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range N₀, ‖d j‖ * (3 / 4 : ℝ) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [B]; linarith
  have hdj_bd : ∀ j : ℕ, ‖d j‖ * (3 / 4 : ℝ) ^ j ≤ B := by
    intro j
    by_cases hj : j < N₀
    · have hsingle := Finset.single_le_sum
        (f := fun i : ℕ ↦ ‖d i‖ * (3 / 4 : ℝ) ^ i) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr hj)
      dsimp [B]; linarith
    · have h1 := hN₀ j (not_lt.mp hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] at h1
      have hnn : 0 ≤ ∑ i ∈ Finset.range N₀, ‖d i‖ * (3 / 4 : ℝ) ^ i :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp [B]; linarith
  induction k using Nat.strong_induction_on with
  | ind m ihm =>
    by_contra hdm
    have htail : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
        ‖d m‖ ≤ (3 * B / (3 / 4 : ℝ) ^ (m + 1)) * x := by
      intro x hx_pos hx_le
      have hx_sum := hball (x : ℂ) (by rw [Complex.norm_of_nonneg hx_pos.le]; linarith)
      have hshift := (hasSum_nat_add_iff' (m + 1)).mpr hx_sum
      have hpre : ∑ i ∈ Finset.range (m + 1), d i * (x : ℂ) ^ i = d m * (x : ℂ) ^ m := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
          rw [ihm i (Finset.mem_range.mp hi), zero_mul]), zero_add]
      rw [hpre, zero_sub] at hshift
      have hterm : ∀ j : ℕ,
          ‖d (j + (m + 1)) * (x : ℂ) ^ (j + (m + 1))‖ ≤
            (B * x ^ (m + 1) / (3 / 4 : ℝ) ^ (m + 1)) * (2 / 3 : ℝ) ^ j := by
        intro j
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg hx_pos.le]
        have hd_le : ‖d (j + (m + 1))‖ ≤ B / (3 / 4 : ℝ) ^ (j + (m + 1)) :=
          (le_div_iff₀ (by positivity)).mpr (hdj_bd (j + (m + 1)))
        calc
          ‖d (j + (m + 1))‖ * x ^ (j + (m + 1))
            ≤ (B / (3 / 4 : ℝ) ^ (j + (m + 1))) * x ^ (j + (m + 1)) :=
              mul_le_mul_of_nonneg_right hd_le (by positivity)
          _ = (B * x ^ (m + 1) / (3 / 4 : ℝ) ^ (m + 1)) * (x / (3 / 4 : ℝ)) ^ j := by
              rw [pow_add (3 / 4 : ℝ) j (m + 1), pow_add x j (m + 1), div_pow x (3 / 4 : ℝ) j]
              ring
          _ ≤ (B * x ^ (m + 1) / (3 / 4 : ℝ) ^ (m + 1)) * (2 / 3 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity)
      have hgeom : HasSum (fun j : ℕ ↦ (2 / 3 : ℝ) ^ j) 3 := by
        have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        norm_num at h; exact h
      have hmaj := hgeom.mul_left (B * x ^ (m + 1) / (3 / 4 : ℝ) ^ (m + 1))
      have hns : ‖-(d m * (x : ℂ) ^ m)‖ ≤
          (B * x ^ (m + 1) / (3 / 4 : ℝ) ^ (m + 1)) * 3 := by
        rw [← hshift.tsum_eq]
        exact (norm_tsum_le_tsum_norm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj.summable)).trans
          ((Summable.tsum_le_tsum hterm
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj.summable)
            hmaj.summable).trans (le_of_eq hmaj.tsum_eq))
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg hx_pos.le,
        pow_succ x m] at hns
      have hcancel : ‖d m‖ * x ^ m ≤
          ((3 * B / (3 / 4 : ℝ) ^ (m + 1)) * x) * x ^ m := by
        calc
          ‖d m‖ * x ^ m ≤ (B * (x ^ m * x) / (3 / 4 : ℝ) ^ (m + 1)) * 3 := hns
          _ = ((3 * B / (3 / 4 : ℝ) ^ (m + 1)) * x) * x ^ m := by ring
      exact le_of_mul_le_mul_right hcancel (pow_pos hx_pos m)
    set K : ℝ := 3 * B / (3 / 4 : ℝ) ^ (m + 1)
    have hK_pos : 0 < K := by positivity
    have hdm_pos : 0 < ‖d m‖ := norm_pos_iff.mpr hdm
    set x₀ : ℝ := min (1 / 2) (‖d m‖ / (2 * K))
    have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (by positivity)
    have hx₀_lt : K * x₀ ≤ ‖d m‖ / 2 := by
      calc
        K * x₀ ≤ K * (‖d m‖ / (2 * K)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
        _ = ‖d m‖ / 2 := by field_simp [hK_pos.ne']
    linarith [htail x₀ hx₀_pos (min_le_left _ _)]

private noncomputable def upperZetaZeroTrunc (N : ℕ) : Finset UpperZetaZeroIdx :=
  (Set.Finite.of_finite_image
    (s := {u : UpperZetaZeroIdx | ‖zetaZeroBeta u‖ ≤ ((N + 1 : ℕ) : ℝ)})
    (f := Subtype.val)
    ((Complex.finite_zetaZeroIdx_norm_le (((N + 1 : ℕ) : ℝ) + 1 / 2)).subset fun i hi ↦ by
      rcases hi with ⟨u, hu, rfl⟩
      change ‖Complex.zetaZeroVal u.1‖ ≤ ((N + 1 : ℕ) : ℝ) + 1 / 2
      have h1 : Complex.zetaZeroVal u.1 = zetaZeroBeta u + 1 / 2 := by dsimp [zetaZeroBeta]; ring
      rw [h1]
      have htri := norm_add_le (zetaZeroBeta u) (1 / 2 : ℂ)
      norm_num at htri
      linarith [show ‖zetaZeroBeta u‖ ≤ ((N + 1 : ℕ) : ℝ) from hu])
    (Subtype.val_injective.injOn)).toFinset

private lemma mem_upperZetaZeroTrunc (N : ℕ) (u : UpperZetaZeroIdx) :
    u ∈ upperZetaZeroTrunc N ↔ ‖zetaZeroBeta u‖ ≤ ((N + 1 : ℕ) : ℝ) := by
  simp [upperZetaZeroTrunc]

private noncomputable def xiApproxPolyC (M N : ℕ) : ℂ[X] :=
  Polynomial.C (((8 * (riemannXi (1 / 2)).re : ℝ) : ℂ)) *
    (1 + Polynomial.C ((1 : ℂ) / (((N + 1 : ℕ) : ℂ) ^ 2)) * Polynomial.X) ^ M *
    ∏ u ∈ upperZetaZeroTrunc N, (1 - Polynomial.C ((1 : ℂ) / (zetaZeroBeta u) ^ 2) * Polynomial.X)

private lemma map_conj_xiApproxPolyC (M N : ℕ) :
    (xiApproxPolyC M N).map (starRingEnd ℂ) = xiApproxPolyC M N := by
  dsimp only [xiApproxPolyC]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X, Complex.conj_ofReal, map_div₀, map_one, map_pow,
    map_natCast]
  congr 1
  rw [Polynomial.map_prod]
  let τ : UpperZetaZeroIdx ≃ UpperZetaZeroIdx :=
    { toFun := fun u ↦ ⟨Complex.zetaZeroOneSubConj u.1, by
        rw [Complex.zetaZeroVal_zetaZeroOneSubConj]
        simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
        exact u.2⟩
      invFun := fun u ↦ ⟨Complex.zetaZeroOneSubConj.symm u.1, by
        have hval := Complex.zetaZeroVal_zetaZeroOneSubConj
          (Complex.zetaZeroOneSubConj.symm u.1)
        rw [Complex.zetaZeroOneSubConj.apply_symm_apply] at hval
        have him := congrArg Complex.im hval
        simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg] at him
        linarith [u.2]⟩
      left_inv := fun u ↦ Subtype.ext (Complex.zetaZeroOneSubConj.symm_apply_apply u.1)
      right_inv := fun u ↦ Subtype.ext (Complex.zetaZeroOneSubConj.apply_symm_apply u.1) }
  have hβ_τ : ∀ u : UpperZetaZeroIdx, zetaZeroBeta (τ u) = -conj (zetaZeroBeta u) := by
    intro u
    change Complex.zetaZeroVal (Complex.zetaZeroOneSubConj u.1) - 1 / 2 =
      -conj (Complex.zetaZeroVal u.1 - 1 / 2)
    rw [Complex.zetaZeroVal_zetaZeroOneSubConj]
    apply Complex.ext
    · simp; ring
    · simp
  have hτ_mem : ∀ u : UpperZetaZeroIdx, τ u ∈ upperZetaZeroTrunc N ↔ u ∈ upperZetaZeroTrunc N := by
    intro u
    rw [mem_upperZetaZeroTrunc, mem_upperZetaZeroTrunc, hβ_τ, norm_neg, RCLike.norm_conj]
  refine Finset.prod_bij (fun u _ ↦ τ u) (fun u hu ↦ (hτ_mem u).mpr hu)
    (fun _ _ _ _ h ↦ τ.injective h)
    (fun v hv ↦ ⟨τ.symm v, ?_, τ.apply_symm_apply v⟩) (fun u _ ↦ ?_)
  · rw [← hτ_mem (τ.symm v), τ.apply_symm_apply]; exact hv
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, map_div₀, map_one, map_pow]
    rw [hβ_τ u]
    have hsq : (-conj (zetaZeroBeta u)) ^ 2 = conj (zetaZeroBeta u) ^ 2 := by ring
    rw [hsq]

private lemma tendstoUniformlyOn_mul_of_compact {K : Set ℂ} (hK : IsCompact K)
    {A B : ℕ → ℂ → ℂ} {a b : ℂ → ℂ}
    (hA : TendstoUniformlyOn A a atTop K) (hB : TendstoUniformlyOn B b atTop K)
    (ha : ContinuousOn a K) (hb : ContinuousOn b K) :
    TendstoUniformlyOn (fun N w ↦ A N w * B N w) (fun w ↦ a w * b w) atTop K := by
  obtain ⟨Ma, hMa⟩ := (hK.image_of_continuousOn ha).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨Mb, hMb⟩ := (hK.image_of_continuousOn hb).isBounded.subset_closedBall (0 : ℂ)
  set Ca : ℝ := max Ma 0 + 1
  set Cb : ℝ := max Mb 0 + 2
  have ha_le : ∀ w ∈ K, ‖a w‖ ≤ Ca := fun w hw ↦ by
    have hm := Metric.mem_closedBall.mp (hMa ⟨w, hw, rfl⟩)
    rw [dist_zero_right] at hm
    linarith [le_max_left Ma 0, le_max_right Ma 0]
  have hb_le : ∀ w ∈ K, ‖b w‖ ≤ max Mb 0 := fun w hw ↦ by
    have hm := Metric.mem_closedBall.mp (hMb ⟨w, hw, rfl⟩)
    rw [dist_zero_right] at hm
    exact hm.trans (le_max_left Mb 0)
  have hCa_pos : 0 < Ca := by positivity
  have hCb_pos : 0 < Cb := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hA hB ⊢
  intro ε hε
  filter_upwards [hA (ε / (4 * Cb)) (by positivity),
    hB (ε / (4 * Ca)) (by positivity), hB 1 one_pos] with N hAN hBN hB1 w hwK
  have hBw_le : ‖B N w‖ ≤ Cb := by
    have h1 := hB1 w hwK
    rw [dist_eq_norm] at h1
    have htri := norm_sub_norm_le (B N w) (b w)
    rw [norm_sub_rev] at h1
    linarith [hb_le w hwK]
  have hdA : ‖a w - A N w‖ < ε / (4 * Cb) := by simpa [dist_eq_norm] using hAN w hwK
  have hdB : ‖b w - B N w‖ < ε / (4 * Ca) := by simpa [dist_eq_norm] using hBN w hwK
  rw [dist_eq_norm, show a w * b w - A N w * B N w =
    (a w - A N w) * B N w + a w * (b w - B N w) by ring]
  have hsum_le : ‖(a w - A N w) * B N w + a w * (b w - B N w)‖ ≤ ε / 2 := calc
    ‖(a w - A N w) * B N w + a w * (b w - B N w)‖
      ≤ ‖(a w - A N w) * B N w‖ + ‖a w * (b w - B N w)‖ := norm_add_le _ _
    _ = ‖a w - A N w‖ * ‖B N w‖ + ‖a w‖ * ‖b w - B N w‖ := by rw [norm_mul, norm_mul]
    _ ≤ (ε / (4 * Cb)) * Cb + Ca * (ε / (4 * Ca)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hdA.le hBw_le (norm_nonneg _) (by positivity)
        · exact mul_le_mul (ha_le w hwK) hdB.le (norm_nonneg _) hCa_pos.le
    _ = ε / 2 := by field_simp [hCa_pos.ne', hCb_pos.ne']; ring
  linarith

private lemma tendstoLocallyUniformlyOn_xiApproxPolyC (M : ℕ)
    (hc0_C : (((8 * (riemannXi (1 / 2)).re : ℝ) : ℂ)) = 8 * riemannXi (1 / 2)) :
    TendstoLocallyUniformlyOn (fun N (w : ℂ) ↦ (xiApproxPolyC M N).eval w)
      (fun w : ℂ ↦ 8 * riemannXi (1 / 2) *
        ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2))
      atTop Set.univ := by
  let G : ℂ → ℂ := fun w ↦
    8 * riemannXi (1 / 2) * ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2)
  have hU_tendsto : Tendsto upperZetaZeroTrunc atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro F
    let R : ℝ := ∑ u ∈ F, ‖zetaZeroBeta u‖
    refine ⟨Nat.ceil R, fun N hN u hu ↦ (mem_upperZetaZeroTrunc N u).mpr ?_⟩
    have hu_le : ‖zetaZeroBeta u‖ ≤ R :=
      Finset.single_le_sum (f := fun v : UpperZetaZeroIdx ↦ ‖zetaZeroBeta v‖)
        (fun _ _ ↦ norm_nonneg _) hu
    have hR_le : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hN_le : (Nat.ceil R : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil R ≤ N + 1)
    linarith
  have h_tlu : TendstoLocallyUniformlyOn
      (fun (F : Finset UpperZetaZeroIdx) (w : ℂ) ↦
        ∏ u ∈ F, (1 - w / (zetaZeroBeta u) ^ 2))
      (fun w : ℂ ↦ ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2))
      atTop Set.univ := hasProdLocallyUniformlyOn_xiEvenProd
  have hprod_lu : TendstoLocallyUniformlyOn
      (fun N (w : ℂ) ↦ ∏ u ∈ upperZetaZeroTrunc N, (1 - w / (zetaZeroBeta u) ^ 2))
      (fun w : ℂ ↦ ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2))
      atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    have hK_unif :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp h_tlu K (subset_univ K) hK
    rw [Metric.tendstoUniformlyOn_iff] at hK_unif ⊢
    intro ε hε
    exact hU_tendsto.eventually (hK_unif ε hε)
  have hlin_lu : TendstoLocallyUniformlyOn
      (fun N (w : ℂ) ↦ (1 + w / (((N + 1 : ℕ) : ℂ) ^ 2)) ^ M)
      (fun _ : ℂ ↦ (1 : ℂ)) atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    have hbase : TendstoUniformlyOn
        (fun N (w : ℂ) ↦ 1 + w / (((N + 1 : ℕ) : ℂ) ^ 2))
        (fun _ : ℂ ↦ (1 : ℂ)) atTop K := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      set B : ℝ := max R 0
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hlim0 : Tendsto (fun N : ℕ ↦ B / (((N + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        simpa [div_eq_mul_inv] using h1.const_mul B
      filter_upwards [Metric.tendsto_nhds.mp hlim0 ε hε] with N hN w hwK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
      have hwB : ‖w‖ ≤ B := by
        have h1 := Metric.mem_closedBall.mp (hR hwK)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left R 0)
      rw [dist_eq_norm, show (1 : ℂ) - (1 + w / (((N + 1 : ℕ) : ℂ) ^ 2)) =
        -(w / (((N + 1 : ℕ) : ℂ) ^ 2)) by ring, norm_neg, norm_div, norm_pow,
        Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right hwB (by positivity)).trans_lt hN
    have hpow_unif : ∀ m : ℕ, TendstoUniformlyOn
        (fun N (w : ℂ) ↦ (1 + w / (((N + 1 : ℕ) : ℂ) ^ 2)) ^ m)
        (fun _ : ℂ ↦ (1 : ℂ)) atTop K := by
      intro m
      induction m with
      | zero =>
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Eventually.of_forall fun _ _ _ ↦ by simpa using hε
      | succ m ihm =>
        have hmul := tendstoUniformlyOn_mul_of_compact hK ihm hbase
          continuousOn_const continuousOn_const
        exact (hmul.congr (Eventually.of_forall fun _ _ _ ↦ (pow_succ _ _).symm)).congr_right
          fun _ _ ↦ mul_one 1
    exact hpow_unif M
  have hQC_lu : TendstoLocallyUniformlyOn
      (fun N (w : ℂ) ↦ (xiApproxPolyC M N).eval w) G atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    have h1 :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hlin_lu K
        (subset_univ K) hK
    have h2 :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hprod_lu K
        (subset_univ K) hK
    have hprod_cont : Continuous (fun w : ℂ ↦
        ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2)) := by
      have hdiff : DifferentiableOn ℂ
          (fun w : ℂ ↦ ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2)) Set.univ := by
        refine h_tlu.differentiableOn (Eventually.of_forall fun F ↦ ?_) isOpen_univ
        have hpd : Differentiable ℂ (fun w : ℂ ↦ ∏ u ∈ F, (1 - w / (zetaZeroBeta u) ^ 2)) := by
          induction F using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            have hf1 : Differentiable ℂ (fun w : ℂ ↦ 1 - w / (zetaZeroBeta a) ^ 2) :=
              (differentiable_const 1).sub (differentiable_id.div_const _)
            simpa [Finset.prod_insert ha] using hf1.fun_mul ih
        exact hpd.differentiableOn
      exact (differentiableOn_univ.mp hdiff).continuous
    have hmul12 := tendstoUniformlyOn_mul_of_compact hK h1 h2
      continuousOn_const hprod_cont.continuousOn
    have hmul := tendstoUniformlyOn_mul_of_compact hK (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun _ _ _ ↦ by simpa using hε :
      TendstoUniformlyOn (fun (_ : ℕ) (_ : ℂ) ↦ (((8 * (riemannXi (1 / 2)).re : ℝ) : ℂ)))
        (fun _ ↦ (((8 * (riemannXi (1 / 2)).re : ℝ) : ℂ))) atTop K)
      hmul12 continuousOn_const (continuousOn_const.mul hprod_cont.continuousOn)
    refine (hmul.congr (Eventually.of_forall fun N w _ ↦ ?_)).congr_right fun w _ ↦ ?_
    · dsimp only [xiApproxPolyC]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod, one_div_mul_eq_div,
        ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, one_div_mul_eq_div]
    · dsimp only [G]
      rw [hc0_C, one_mul]
  exact hQC_lu

private lemma tendsto_factorial_mul_coeff_of_xiApproxPolyC {M : ℕ} {Q : ℕ → ℝ[X]}
    (hQ_map : ∀ N, (Q N).map (algebraMap ℝ ℂ) = xiApproxPolyC M N)
    (hQC_lu : TendstoLocallyUniformlyOn (fun N (w : ℂ) ↦ (xiApproxPolyC M N).eval w)
      (fun w : ℂ ↦ 8 * riemannXi (1 / 2) *
        ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2))
      atTop Set.univ) :
    ∀ k : ℕ, Tendsto (fun N ↦ (k.factorial : ℝ) * (Q N).coeff k)
      atTop (𝓝 (riemannXiGamma k)) := by
  let G : ℂ → ℂ := fun w ↦
    8 * riemannXi (1 / 2) * ∏' u : UpperZetaZeroIdx, (1 - w / (zetaZeroBeta u) ^ 2)
  have hG_hasSum : ∀ w : ℂ,
      HasSum (fun k : ℕ ↦ ((riemannXiGamma k : ℂ) / (k.factorial : ℂ)) * w ^ k) (G w) := by
    intro w
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, z ^ 2 = w := by
      have hdeg : ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C w).degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C two_pos w]
        norm_num
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C w) hdeg
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hz
      exact ⟨z, hz⟩
    have hsum_z := hasSum_riemannXiGamma z
    have hprod_z := riemannXi_half_add_eq_tprod_upper z
    have hG_eq : 8 * riemannXi (1 / 2 + z) = G (z ^ 2) := by
      rw [hprod_z]
      dsimp only [G, zetaZeroBeta]
      ring
    rw [← hG_eq]
    refine hsum_z.congr_fun fun k ↦ ?_
    rw [pow_mul]
  have hpoly_iter : ∀ (j : ℕ) (P : ℂ[X]) (z : ℂ),
      iteratedDeriv j (fun w ↦ P.eval w) z = (Polynomial.derivative^[j] P).eval z := by
    intro j
    induction j with
    | zero => intro P z; simp
    | succ j ih =>
      intro P z
      have hij : iteratedDeriv j (fun w ↦ P.eval w) =
          fun w ↦ (Polynomial.derivative^[j] P).eval w := funext fun w ↦ ih P w
      rw [iteratedDeriv_succ, hij, (Polynomial.derivative^[j] P).deriv,
        ← Function.iterate_succ_apply' Polynomial.derivative j P]
  have hiter_lu : ∀ k : ℕ,
      TendstoLocallyUniformlyOn
        (fun N (w : ℂ) ↦ iteratedDeriv k (fun z ↦ (xiApproxPolyC M N).eval z) w)
        (iteratedDeriv k G) atTop Set.univ := by
    intro k
    induction k with
    | zero => dsimp only [G]; simpa using hQC_lu
    | succ k ih =>
      have hdiff_k : ∀ᶠ N : ℕ in atTop,
          DifferentiableOn ℂ (fun w : ℂ ↦ iteratedDeriv k (fun z ↦ (xiApproxPolyC M N).eval z) w)
            Set.univ := by
        refine Eventually.of_forall fun N ↦ ?_
        simp_rw [hpoly_iter k (xiApproxPolyC M N)]
        exact (Polynomial.derivative^[k] (xiApproxPolyC M N)).differentiable.differentiableOn
      have hder := ih.deriv hdiff_k isOpen_univ
      refine (hder.congr fun _ _ _ ↦ ?_).congr_right fun _ _ ↦ ?_
      · simp [iteratedDeriv_succ]
      · simp [iteratedDeriv_succ]
  intro k
  have hG_diff : Differentiable ℂ G := by
    rw [← differentiableOn_univ]
    exact hQC_lu.differentiableOn
      (Eventually.of_forall fun N ↦ (xiApproxPolyC M N).differentiable.differentiableOn) isOpen_univ
  have hG_iter0 : iteratedDeriv k G 0 = (riemannXiGamma k : ℂ) := by
    have hball : ∀ w : ℂ, ‖w‖ < 1 →
        HasSum (fun m : ℕ ↦
          (((riemannXiGamma m : ℂ) / (m.factorial : ℂ)) -
            (m.factorial : ℂ)⁻¹ * iteratedDeriv m G 0) * w ^ m) 0 := by
      intro w hw
      have hmem : w ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
      have htaylor := Complex.hasSum_taylorSeries_on_ball hG_diff.differentiableOn hmem
      have htaylor' : HasSum
          (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m G 0) * w ^ m) (G w) :=
        htaylor.congr_fun fun m ↦ by simp only [sub_zero, smul_eq_mul]; ring
      have hsub := (hG_hasSum w).sub htaylor'
      rw [sub_self] at hsub
      exact hsub.congr_fun fun m ↦ by ring
    have hk0 := sub_eq_zero.mp (eq_zero_of_hasSum_pow_eq_zero_on_unit_ball hball k)
    have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmul := congrArg ((k.factorial : ℂ) * ·) hk0
    rw [mul_div_cancel₀ _ hkf_ne, ← mul_assoc, mul_inv_cancel₀ hkf_ne, one_mul] at hmul
    exact hmul.symm
  have hpt0 := (hiter_lu k).tendsto_at (mem_univ (0 : ℂ))
  rw [hG_iter0] at hpt0
  have hQC_iter0 : ∀ N : ℕ,
      iteratedDeriv k (fun z ↦ (xiApproxPolyC M N).eval z) 0 =
        (((k.factorial : ℝ) * (Q N).coeff k : ℝ) : ℂ) := by
    intro N
    rw [hpoly_iter k (xiApproxPolyC M N) 0, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
      ← hQ_map N, Polynomial.coeff_map, Complex.coe_algebraMap]
    push_cast; rfl
  simp_rw [hQC_iter0] at hpt0
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hpt0
  simpa [Function.comp_def] using hre_lim

/-- Radial finite truncations $U_N = \{u : \mathrm{UpperZetaZeroIdx} \mid \|\beta_u\| \le N + 1\}$,
together with real-coefficient polynomial approximants $\widetilde{Q}_N \in \mathbb{R}[X]$ of
degree $\ge M$ whose coefficients satisfy $k! \cdot [\widetilde{Q}_N]\,X^k \to \gamma(k)$ and whose
complex roots lie in $\{-((N + 1)^2)\} \cup \{\beta_u^2 \mid u \in U_N\}$. -/
private lemma exists_real_poly_approximants_riemannXiGamma (M : ℕ) :
    ∃ Q : ℕ → ℝ[X],
      (∀ N, Q N ≠ 0) ∧
      (∀ N, M ≤ (Q N).natDegree) ∧
      (∀ N (w : ℂ), Polynomial.aeval w (Q N) = 0 →
        w = -(((N + 1 : ℕ) : ℂ) ^ 2) ∨ ∃ u : UpperZetaZeroIdx, w = (zetaZeroBeta u) ^ 2) ∧
      (∀ k : ℕ, Tendsto (fun N ↦ (k.factorial : ℝ) * (Q N).coeff k)
        atTop (𝓝 (riemannXiGamma k))) := by
  let c0 : ℝ := 8 * (riemannXi (1 / 2)).re
  have hc0_pos : 0 < c0 := mul_pos (by norm_num) riemannXi_half_re_pos
  have hc0_C : (c0 : ℂ) = 8 * riemannXi (1 / 2) := by
    have him0 : (riemannXi (1 / 2)).im = 0 := by
      simpa using riemannXi_ofReal_im_eq_zero (1 / 2)
    apply Complex.ext
    · simp [c0]
    · rw [Complex.ofReal_im, Complex.mul_im]
      norm_num [him0]
  let QC : ℕ → ℂ[X] := xiApproxPolyC M
  have hQC_conj : ∀ N, (QC N).map (starRingEnd ℂ) = QC N := map_conj_xiApproxPolyC M
  let Q : ℕ → ℝ[X] := fun N ↦
    ∑ k ∈ Finset.range ((QC N).natDegree + 1), Polynomial.monomial k ((QC N).coeff k).re
  have hQ_map : ∀ N, (Q N).map (algebraMap ℝ ℂ) = QC N := by
    intro N
    ext k
    rw [Polynomial.coeff_map, Complex.coe_algebraMap]
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    have him0 : ((QC N).coeff k).im = 0 := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff k) (hQC_conj N)
      rw [Polynomial.coeff_map] at hc
      have him := congrArg Complex.im hc
      simp only [Complex.conj_im] at him
      linarith
    by_cases hk : k ≤ (QC N).natDegree
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        exact Complex.ext rfl him0.symm
      · intro b _ hbk; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hbk h)
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    · have hzero : (QC N).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)
      rw [hzero]
      refine Complex.ofReal_eq_zero.mpr ?_
      refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun _ ↦ ?_
      have := Finset.mem_range.mp hb
      omega
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro N h0
    have hmap := hQ_map N
    rw [h0, Polynomial.map_zero] at hmap
    have hev0 := congrArg (Polynomial.eval 0) hmap.symm
    dsimp only [QC, xiApproxPolyC] at hev0
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_zero] at hev0
    have hprod1 : (∏ x ∈ upperZetaZeroTrunc N,
        Polynomial.eval 0 (1 - Polynomial.C (1 / zetaZeroBeta x ^ 2) * Polynomial.X)) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp
    rw [hprod1] at hev0
    simp only [mul_zero, add_zero, one_pow, mul_one] at hev0
    exact (Complex.ofReal_ne_zero.mpr hc0_pos.ne') hev0
  · intro N
    rw [← Polynomial.natDegree_map (algebraMap ℝ ℂ), hQ_map N]
    dsimp only [QC, xiApproxPolyC]
    have h1_ne : Polynomial.C (c0 : ℂ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc0_pos.ne')
    have hlin_deg :
        (1 + Polynomial.C ((1 : ℂ) / (((N + 1 : ℕ) : ℂ) ^ 2)) * Polynomial.X).natDegree = 1 := by
      have hc_ne : ((1 : ℂ) / (((N + 1 : ℕ) : ℂ) ^ 2)) ≠ 0 :=
        one_div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)))
      rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_add_C,
        Polynomial.natDegree_C_mul_X _ hc_ne]
    have hlin_ne :
        (1 + Polynomial.C ((1 : ℂ) / (((N + 1 : ℕ) : ℂ) ^ 2)) * Polynomial.X) ^ M ≠ 0 :=
      pow_ne_zero M (fun h0 ↦ by rw [h0] at hlin_deg; norm_num at hlin_deg)
    have hprod_ne : (∏ u ∈ upperZetaZeroTrunc N,
        (1 - Polynomial.C ((1 : ℂ) / (zetaZeroBeta u) ^ 2) * Polynomial.X)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u _ h0
      have hev := congrArg (Polynomial.eval 0) h0
      simp at hev
    rw [Polynomial.natDegree_mul (mul_ne_zero h1_ne hlin_ne) hprod_ne,
      Polynomial.natDegree_mul h1_ne hlin_ne, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_pow, hlin_deg, mul_one]
    exact Nat.le_add_right M _
  · intro N w hw
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ_map N] at hw
    dsimp only [QC, xiApproxPolyC] at hw
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_prod] at hw
    rcases mul_eq_zero.mp hw with h_left | h_prod
    · rcases mul_eq_zero.mp h_left with hc0_z | hpow_z
      · exfalso; exact (Complex.ofReal_ne_zero.mpr hc0_pos.ne') hc0_z
      · left
        have hbase0 : 1 + 1 / ((N + 1 : ℕ) : ℂ) ^ 2 * w = 0 := eq_zero_of_pow_eq_zero hpow_z
        have hN_ne : (((N + 1 : ℕ) : ℂ) ^ 2) ≠ 0 :=
          pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
        field_simp [hN_ne] at hbase0
        linear_combination hbase0
    · right
      rw [Finset.prod_eq_zero_iff] at h_prod
      obtain ⟨u, _, hu0⟩ := h_prod
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hu0
      refine ⟨u, ?_⟩
      have hb_ne : (zetaZeroBeta u) ^ 2 ≠ 0 := pow_ne_zero 2 (zetaZeroBeta_ne_zero u)
      rw [one_div_mul_eq_div, sub_eq_zero] at hu0
      exact (div_eq_one_iff_eq hb_ne).mp hu0.symm
  · exact tendsto_factorial_mul_coeff_of_xiApproxPolyC hQ_map
      (tendstoLocallyUniformlyOn_xiApproxPolyC M hc0_C)
/-! ### 2. Polya's Hyperbolicity Criterion and Unconditional Hyperbolicity for $1 \le d \le 8$ -/

/-- Critical-strip formulation of `RiemannHypothesis`: every zero of `riemannZeta` in the open
critical strip $0 < \mathrm{Re}\,s < 1$ lies on $\mathrm{Re}\,s = 1 / 2$. -/
theorem riemannHypothesis_iff_criticalStrip :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs₀ hs₁ hζ ↦ ?_, fun h s hζ htriv hs₁ ↦ ?_⟩
  · have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.add_re,
        Complex.natCast_re, Complex.one_re, Complex.add_im, Complex.natCast_im,
        Complex.one_im, add_zero, mul_zero, sub_zero] at hs₀
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs₁' : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
    exact h s hζ htriv hs₁'
  · have hs₀ : 0 < s.re := by
      by_contra hle
      exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
    have hs₁' : s.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
    exact h s hs₀ hs₁' hζ

/-- **Unconditional Hyperbolicity for $1 \le d \le 8$**:
For every $1 \le d \le 8$ and every $n \in \mathbb{N}$, the Jensen polynomial
$J_\gamma^{d, n}(X)$ of the Riemann $\xi$-moments $\gamma(n)$ is hyperbolic. -/
theorem isHyperbolic_jensenPoly_riemannXiGamma_of_le_eight {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (n : ℕ) :
    (Polynomial.jensenPoly riemannXiGamma d n).IsHyperbolic := by
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_roots, hQ_coeff⟩ :=
    exists_real_poly_approximants_riemannXiGamma (n + d)
  set κ : ℝ := 16 / 63
  have hsector_Q : ∀ N (w : ℂ), Polynomial.aeval w (Q N) = 0 →
      w.re < 0 ∧ |w.im| ≤ κ * (-w.re) := by
    intro N w hw
    rcases hQ_roots N w hw with rfl | ⟨u, rfl⟩
    · refine ⟨?_, ?_⟩
      · have hre2 : ((((N + 1 : ℕ) : ℂ) ^ 2)).re = (((N + 1 : ℕ) : ℝ) ^ 2) := by
          exact_mod_cast Complex.ofReal_re (((N + 1 : ℕ) : ℝ) ^ 2)
        rw [Complex.neg_re, hre2]
        linarith [show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 by positivity]
      · have him : (((N + 1 : ℕ) : ℂ) ^ 2).im = 0 := by
          exact_mod_cast Complex.ofReal_im (((N + 1 : ℕ) : ℝ) ^ 2)
        have hre2 : ((((N + 1 : ℕ) : ℂ) ^ 2)).re = (((N + 1 : ℕ) : ℝ) ^ 2) := by
          exact_mod_cast Complex.ofReal_re (((N + 1 : ℕ) : ℝ) ^ 2)
        rw [Complex.neg_im, him, neg_zero, abs_zero, Complex.neg_re, neg_neg, hre2]
        dsimp [κ]; positivity
    · set σ : ℝ := (zetaZeroBeta u).re
      set t : ℝ := (zetaZeroBeta u).im
      have hstrip := Complex.zetaZeroVal_mem_criticalStrip u.1
      have hσ_abs : |σ| < 1 / 2 := by
        have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        dsimp only [σ, zetaZeroBeta]
        rw [Complex.sub_re, h12]
        exact abs_lt.mpr ⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩
      have ht_gt : 4 < t := by
        have him : 4 < |(Complex.zetaZeroVal u.1).im| := four_lt_abs_im_zetaZeroVal u.1
        have ht_pos : 0 < (Complex.zetaZeroVal u.1).im := u.2
        rw [abs_of_pos ht_pos] at him
        dsimp only [t, zetaZeroBeta]
        simpa using him
      have hw_re : ((zetaZeroBeta u) ^ 2).re = σ ^ 2 - t ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      have hw_im : ((zetaZeroBeta u) ^ 2).im = 2 * σ * t := by
        rw [sq, Complex.mul_im]; ring
      have hσ_sq : σ ^ 2 < 1 / 4 := by
        have h := sq_lt_sq.mpr (show |σ| < |(1 / 2 : ℝ)| by simpa [abs_of_pos] using hσ_abs)
        norm_num at h; exact h
      have ht_sq : 16 < t ^ 2 := by nlinarith
      refine ⟨by rw [hw_re]; linarith, ?_⟩
      rw [hw_im, hw_re, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith : 0 < t)]
      have h2σ : 2 * |σ| ≤ 1 := by linarith
      have hlhs : 2 * |σ| * t ≤ t := by nlinarith
      have hrhs : t ≤ κ * -(σ ^ 2 - t ^ 2) := by
        dsimp only [κ]
        have hquad : 0 ≤ (t - 4) * (16 * t + 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      exact hlhs.trans hrhs
  have hbenz : 1 - 1 / (d : ℝ) ≤ 1 / (1 + κ ^ 2) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_le : (d : ℝ) ≤ 8 := Nat.cast_le.mpr hd8
    have h1 : 1 / (8 : ℝ) ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd_pos hd_le
    dsimp only [κ]
    linarith [show (1 : ℝ) - 1 / 8 ≤ 1 / (1 + (16 / 63 : ℝ) ^ 2) by norm_num]
  let cseq : ℕ → ℕ → ℝ := fun N k ↦ (k.factorial : ℝ) * (Q N).coeff k
  have hP_hyp : ∀ N : ℕ, (Polynomial.jensenPoly (cseq N) d n).IsHyperbolic := by
    intro N
    have hn_le : n ≤ (Q N).natDegree := (Nat.le_add_right n d).trans (hQ_deg N)
    have hQn_ne : Polynomial.derivative^[n] (Q N) ≠ 0 :=
      Polynomial.derivative_iterate_ne_zero_of_le_natDegree (hQ_ne N) hn_le
    have hQn_roots : ∀ w : ℂ, Polynomial.aeval w (Polynomial.derivative^[n] (Q N)) = 0 →
        w.re < 0 ∧ |w.im| ≤ κ * (-w.re) :=
      fun _ hw ↦ Polynomial.sector_roots_derivative_iterate (hQ_ne N) (hsector_Q N) hn_le hw
    have hXd_hyp : ((Polynomial.X : ℝ[X]) ^ d).IsHyperbolic := by
      refine ⟨pow_ne_zero d Polynomial.X_ne_zero, fun z hz ↦ ?_⟩
      rw [map_pow, Polynomial.aeval_X, pow_eq_zero_iff (by omega : d ≠ 0)] at hz
      simp [hz]
    have hrefl_hyp : (Polynomial.reflect d (Polynomial.jensenPoly (cseq N) d n)).IsHyperbolic := by
      rw [← Polynomial.polyDiffOp_derivative_iterate_X_pow (Q N) d n]
      exact Polynomial.isHyperbolic_polyDiffOp_of_sector_roots hQn_ne hbenz hQn_roots
        hXd_hyp (by simp)
    have hcd_ne : (Polynomial.jensenPoly (cseq N) d n).coeff d ≠ 0 := by
      rw [Polynomial.coeff_jensenPoly]
      simp only [le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
      dsimp only [cseq]
      intro h0
      have hcoeff0 : (Polynomial.derivative^[n + d] (Q N)).coeff 0 = 0 := by
        rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
        exact h0
      have hroot0 : Polynomial.aeval (0 : ℂ) (Polynomial.derivative^[n + d] (Q N)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hcoeff0, map_zero]
      have hlt0 := (Polynomial.sector_roots_derivative_iterate (hQ_ne N) (hsector_Q N)
        (hQ_deg N) hroot0).1
      simp at hlt0
    exact Polynomial.isHyperbolic_of_reflect
      (Polynomial.natDegree_jensenPoly_le (cseq N) d n) hcd_ne hrefl_hyp
  have hL_ne : Polynomial.jensenPoly riemannXiGamma d n ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    rw [Polynomial.coeff_jensenPoly] at hc0
    simp only [zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul,
      Polynomial.coeff_zero] at hc0
    exact (riemannXiGamma_pos n).ne' hc0
  refine Polynomial.isHyperbolic_of_tendsto_coeff hL_ne
    (Polynomial.natDegree_jensenPoly_le riemannXiGamma d n)
    (fun N ↦ Polynomial.natDegree_jensenPoly_le (cseq N) d n) hP_hyp fun k hk ↦ ?_
  simp only [Polynomial.coeff_jensenPoly, hk, ↓reduceIte]
  exact (hQ_coeff (n + k)).const_mul (d.choose k : ℝ)

/-- **Forward Direction of Polya's Criterion**: under `RiemannHypothesis`, $J_\gamma^{d, n}(X)$ is
hyperbolic for all $d, n \in \mathbb{N}$. -/
theorem isHyperbolic_jensenPoly_riemannXiGamma_of_riemannHypothesis
    (hRH : RiemannHypothesis) (d n : ℕ) :
    (Polynomial.jensenPoly riemannXiGamma d n).IsHyperbolic := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : Polynomial.jensenPoly riemannXiGamma 0 n = Polynomial.C (riemannXiGamma n) := by
      rw [Polynomial.jensenPoly_def, Finset.sum_range_one]
      simp [Polynomial.monomial_zero_left]
    rw [h0]
    have hne := (riemannXiGamma_pos n).ne'
    refine ⟨Polynomial.C_ne_zero.mpr hne, fun z hz ↦ ?_⟩
    rw [Polynomial.aeval_C, Complex.coe_algebraMap] at hz
    exact False.elim (hne (Complex.ofReal_eq_zero.mp hz))
  · obtain ⟨Q, hQ_ne, hQ_deg, hQ_roots, hQ_coeff⟩ :=
      exists_real_poly_approximants_riemannXiGamma (n + d)
    have hstrip_RH := riemannHypothesis_iff_criticalStrip.mp hRH
    have hsector_0 : ∀ N (w : ℂ), Polynomial.aeval w (Q N) = 0 →
        w.re < 0 ∧ |w.im| ≤ 0 * (-w.re) := by
      intro N w hw
      rcases hQ_roots N w hw with rfl | ⟨u, rfl⟩
      · refine ⟨?_, ?_⟩
        · have hre : (-(((N + 1 : ℕ) : ℂ) ^ 2)).re = -(((N + 1 : ℕ) : ℝ) ^ 2) := by
            exact_mod_cast Complex.ofReal_re (-(((N + 1 : ℕ) : ℝ) ^ 2))
          rw [hre]; linarith [show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 by positivity]
        · have him : (-(((N + 1 : ℕ) : ℂ) ^ 2)).im = 0 := by
            exact_mod_cast Complex.ofReal_im (-(((N + 1 : ℕ) : ℝ) ^ 2))
          rw [him, abs_zero, zero_mul]
      · have hstrip := Complex.zetaZeroVal_mem_criticalStrip u.1
        have hζ0 : riemannZeta (Complex.zetaZeroVal u.1) = 0 :=
          (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1
            (fun h1 ↦ by rw [h1] at hstrip; norm_num at hstrip)).mp
            (Complex.zetaEntireCompletion_zetaZeroVal u.1)
        have hre_half : (Complex.zetaZeroVal u.1).re = 1 / 2 :=
          hstrip_RH _ hstrip.1 hstrip.2.1 hζ0
        have hβ_re : (zetaZeroBeta u).re = 0 := by
          dsimp [zetaZeroBeta]; simp [hre_half]
        have hβ_im_pos : 0 < (zetaZeroBeta u).im := by
          dsimp [zetaZeroBeta]; simpa using u.2
        have hw_re : ((zetaZeroBeta u) ^ 2).re = -(zetaZeroBeta u).im ^ 2 := by
          rw [sq, Complex.mul_re, hβ_re]; ring
        have hw_im : ((zetaZeroBeta u) ^ 2).im = 0 := by
          rw [sq, Complex.mul_im, hβ_re]; ring
        refine ⟨by rw [hw_re]; nlinarith, by rw [hw_im, abs_zero, zero_mul]⟩
    have hbenz : 1 - 1 / (d : ℝ) ≤ 1 / (1 + (0 : ℝ) ^ 2) := by
      have hd_nn : 0 ≤ 1 / (d : ℝ) := by positivity
      linarith
    let cseq : ℕ → ℕ → ℝ := fun N k ↦ (k.factorial : ℝ) * (Q N).coeff k
    have hP_hyp : ∀ N : ℕ, (Polynomial.jensenPoly (cseq N) d n).IsHyperbolic := by
      intro N
      have hn_le : n ≤ (Q N).natDegree := (Nat.le_add_right n d).trans (hQ_deg N)
      have hQn_ne : Polynomial.derivative^[n] (Q N) ≠ 0 :=
        Polynomial.derivative_iterate_ne_zero_of_le_natDegree (hQ_ne N) hn_le
      have hQn_roots : ∀ w : ℂ, Polynomial.aeval w (Polynomial.derivative^[n] (Q N)) = 0 →
          w.re < 0 ∧ |w.im| ≤ 0 * (-w.re) :=
        fun _ hw ↦ Polynomial.sector_roots_derivative_iterate (hQ_ne N) (hsector_0 N) hn_le hw
      have hXd_hyp : ((Polynomial.X : ℝ[X]) ^ d).IsHyperbolic := by
        refine ⟨pow_ne_zero d Polynomial.X_ne_zero, fun z hz ↦ ?_⟩
        rw [map_pow, Polynomial.aeval_X, pow_eq_zero_iff hd_pos.ne'] at hz
        simp [hz]
      have hrefl_hyp :
          (Polynomial.reflect d (Polynomial.jensenPoly (cseq N) d n)).IsHyperbolic := by
        rw [← Polynomial.polyDiffOp_derivative_iterate_X_pow (Q N) d n]
        exact Polynomial.isHyperbolic_polyDiffOp_of_sector_roots hQn_ne hbenz hQn_roots
          hXd_hyp (by simp)
      have hcd_ne : (Polynomial.jensenPoly (cseq N) d n).coeff d ≠ 0 := by
        rw [Polynomial.coeff_jensenPoly]
        simp only [le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
        dsimp only [cseq]
        intro h0
        have hcoeff0 : (Polynomial.derivative^[n + d] (Q N)).coeff 0 = 0 := by
          rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
          exact h0
        have hroot0 : Polynomial.aeval (0 : ℂ) (Polynomial.derivative^[n + d] (Q N)) = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hcoeff0, map_zero]
        have hlt0 := (Polynomial.sector_roots_derivative_iterate (hQ_ne N) (hsector_0 N)
          (hQ_deg N) hroot0).1
        simp at hlt0
      exact Polynomial.isHyperbolic_of_reflect
        (Polynomial.natDegree_jensenPoly_le (cseq N) d n) hcd_ne hrefl_hyp
    have hL_ne : Polynomial.jensenPoly riemannXiGamma d n ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
      rw [Polynomial.coeff_jensenPoly] at hc0
      simp only [zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul,
        Polynomial.coeff_zero] at hc0
      exact (riemannXiGamma_pos n).ne' hc0
    refine Polynomial.isHyperbolic_of_tendsto_coeff hL_ne
      (Polynomial.natDegree_jensenPoly_le riemannXiGamma d n)
      (fun N ↦ Polynomial.natDegree_jensenPoly_le (cseq N) d n) hP_hyp fun k hk ↦ ?_
    simp only [Polynomial.coeff_jensenPoly, hk, ↓reduceIte]
    exact (hQ_coeff (n + k)).const_mul (d.choose k : ℝ)
