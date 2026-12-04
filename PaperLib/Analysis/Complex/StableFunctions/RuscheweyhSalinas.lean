module

public import PaperLib.Analysis.Complex.StableFunctions.Basic

import PaperLib.Analysis.Prestarlike.DiscMultiplier
import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Self-Stability of Binomial Reciprocals and Ruscheweyh–Salinas Subordination

Establishes the binomial reciprocal self-stability theorem for $(1 - z)^{-\lambda}$
($\lambda \in (0, 1]$), the open-convex separation multiplier lemma combining Hahn–Banach
separation with Ruscheweyh's disc convolution multiplier theorem, the inverse Ruscheweyh operator on
$\mathcal{S}_\alpha$ ($\alpha \in [1/2, 1)$), and the Ruscheweyh–Salinas (2000) partial-sum
subordination theorem $s_n(f, z) / f(z) \prec (1 - z)^{2(1 - \alpha)}$ with sharpness witnesses.

## Main results

- `PaperLib.Complex.partialTaylorSum_one_sub_cpow_neg_ne_zero`,
  `PaperLib.Complex.isNStableWith_one_sub_cpow_neg`,
  `PaperLib.Complex.isStable_one_sub_cpow_neg`: Eneström–Kakeya nonvanishing and self-stability of
  $(1 - z)^{-\lambda}$ for $\lambda \in (0, 1]$.
- `PaperLib.Complex.dslope_hadamardProd_mul_div_mem_of_convex_open`: convex-hull preservation for
  Ruscheweyh Hadamard quotients via open-convex Hahn–Banach separation.
- `PaperLib.Complex.exists_isPrestarlikeOfOrder_ruscheweyhOp_eqOn`: inverse Ruscheweyh preimage
  in $\mathcal{R}_\alpha$ for $\alpha \in [1/2, 1)$ and $g \in \mathcal{S}_\alpha$.
- `PaperLib.Complex.ne_zero_of_isStarlikeOfOrder`,
  `PaperLib.Complex.isSubordinate_partialTaylorSum_div_of_isStarlikeOfOrder`,
  `PaperLib.Complex.isStableWith_one_sub_cpow_neg_of_isStarlikeOfOrder`,
  `PaperLib.Complex.partialTaylorSum_ne_zero_of_isStarlikeOfOrder`,
  `PaperLib.Complex.isSubordinate_of_isStarlikeOfOrder`,
  `PaperLib.Complex.re_partialTaylorSum_div_pos_of_isStarlikeOfOrder_half`: Ruscheweyh–Salinas
  nonvanishing, partial-sum subordination, and stability for $z f(z) \in \mathcal{S}_\alpha$,
  $\alpha \in [1/2, 1)$.
- `PaperLib.Complex.not_isStable_one_sub_cpow_neg_of_one_lt`,
  `PaperLib.Complex.exists_isStarlikeOfOrder_not_isStable`: sharpness counterexamples for
  $\lambda > 1$ and $\alpha < 1 / 2$.

## References

- J. A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer, 1958.
  DOI: 10.1007/978-3-642-88563-1.
- M. Rosenblum and J. Rovnyak, *Topics in Hardy Classes and Univalent Functions*, Birkhäuser,
  1994. DOI: 10.1007/978-3-0348-8520-1.
- St. Ruscheweyh and T. Sheil-Small, *Hadamard products of Schlicht functions and the
  Pólya–Schoenberg conjecture*, Comment. Math. Helv. 48 (1973), 119–135.
  DOI: 10.1007/bf02566116.
- St. Ruscheweyh, *New criteria for univalent functions*, Proc. Amer. Math. Soc. 49 (1975),
  109–115. DOI: 10.1090/s0002-9939-1975-0367176-1.
- S. S. Miller and P. T. Mocanu, *Differential subordinations and univalent functions*,
  Michigan Math. J. 28 (1981), 157–172. DOI: 10.1307/mmj/1029002507.
- H. Silverman, *Partial sums of starlike and convex functions*, J. Math. Anal. Appl. 209 (1997),
  221–227. DOI: 10.1006/jmaa.1997.5361.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Real ENNReal

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Binomial reciprocal self-stability -/

section BinomialStability

private def binomCoeff (lam : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval lam / (k.factorial : ℝ)

private lemma binomCoeff_zero (lam : ℝ) : binomCoeff lam 0 = 1 := by simp [binomCoeff]

private lemma binomCoeff_succ (lam : ℝ) (k : ℕ) :
    binomCoeff lam (k + 1) = ((lam + k) / (k + 1 : ℝ)) * binomCoeff lam k := by
  rw [binomCoeff, binomCoeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
  push_cast; field_simp

private lemma mul_binomCoeff_succ (lam : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * binomCoeff lam (k + 1) = (lam + k) * binomCoeff lam k := by
  rw [binomCoeff_succ]; have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hk]

private lemma binomCoeff_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : 0 < binomCoeff lam k :=
  div_pos (ascPochhammer_pos k lam hlam) (Nat.cast_pos.mpr (Nat.factorial_pos k))

private lemma binomCoeff_succ_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    binomCoeff lam (k + 1) ≤ binomCoeff lam k := by
  rw [binomCoeff_succ]
  exact mul_le_of_le_one_left (binomCoeff_pos hlam0 k).le
    (div_le_one_of_le₀ (by linarith) (by positivity))

private lemma one_sub_mem_slitPlane_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hz)

private lemma one_sub_ne_zero_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ≠ 0 :=
  slitPlane_ne_zero (one_sub_mem_slitPlane_ball hz)

private lemma isNormalizedOneAnalytic_one_sub_cpow (c : ℂ) :
    IsNormalizedOneAnalytic (fun z : ℂ ↦ (1 - z) ^ c) :=
  isNormalizedOneAnalytic_iff.mpr ⟨(differentiableOn_one_add_mul_cpow (B := -1) (by norm_num)
    c).congr fun z _ ↦ by ring_nf, by simp⟩

private lemma taylorCoeffZero_one_sub_cpow_neg (lam : ℝ) (k : ℕ) :
    taylorCoeffZero (fun w ↦ (1 - w) ^ (-lam : ℂ)) k = ((binomCoeff lam k : ℝ) : ℂ) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ ((binomCoeff lam m : ℝ) : ℂ))
    (fun _ hz ↦ by simpa [binomCoeff] using hasSum_one_sub_cpow_neg lam hz) k

private lemma partialTaylorSum_one_sub_cpow_neg_eq (lam : ℝ) (n : ℕ) (z : ℂ) :
    partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n z =
      ∑ k ∈ Finset.range (n + 1), ((binomCoeff lam k : ℝ) : ℂ) * z ^ k := by
  rw [partialTaylorSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [taylorCoeffZero_one_sub_cpow_neg]

private lemma one_sub_mul_partialTaylorSum_binom (lam : ℝ) (n : ℕ) (z : ℂ) :
    (1 - z) * (∑ k ∈ Finset.range (n + 1), ((binomCoeff lam k : ℝ) : ℂ) * z ^ k) =
      1 - (∑ k ∈ Finset.range n,
          ((binomCoeff lam k - binomCoeff lam (k + 1) : ℝ) : ℂ) * z ^ (k + 1) +
        ((binomCoeff lam n : ℝ) : ℂ) * z ^ (n + 1)) := by
  induction n with
  | zero => simp [binomCoeff_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast
    rw [pow_succ _ (n + 1)]; ring

private lemma sum_sub_binomCoeff_add (lam : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (binomCoeff lam k - binomCoeff lam (k + 1))) + binomCoeff lam n = 1 := by
  induction n with
  | zero => simp [binomCoeff_zero]
  | succ n ih => rw [Finset.sum_range_succ]; linarith

/-- Eneström–Kakeya nonvanishing of Taylor partial sums of `(1 - z) ^ (-lam)` on
`Metric.ball (0 : ℂ) 1` for `0 < lam ≤ 1` and every `n : ℕ`. -/
theorem partialTaylorSum_one_sub_cpow_neg_ne_zero {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n z ≠ 0 := by
  rw [partialTaylorSum_one_sub_cpow_neg_eq]; intro hP0
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set R : ℂ := ∑ k ∈ Finset.range n,
      ((binomCoeff lam k - binomCoeff lam (k + 1) : ℝ) : ℂ) * z ^ (k + 1) +
    ((binomCoeff lam n : ℝ) : ℂ) * z ^ (n + 1)
  have h1R : 1 - R = 0 := by rw [← one_sub_mul_partialTaylorSum_binom lam n z, hP0, mul_zero]
  have hterm_le : ∀ k ∈ Finset.range n,
      ‖((binomCoeff lam k - binomCoeff lam (k + 1) : ℝ) : ℂ) * z ^ (k + 1)‖ ≤
        binomCoeff lam k - binomCoeff lam (k + 1) := fun k _ ↦ by
    have hdiff := sub_nonneg.mpr (binomCoeff_succ_le hlam0 hlam1 k)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hdiff, norm_pow]
    exact mul_le_of_le_one_right hdiff (pow_le_one₀ (norm_nonneg z) hz1.le)
  have hlast_lt : ‖((binomCoeff lam n : ℝ) : ℂ) * z ^ (n + 1)‖ < binomCoeff lam n := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (binomCoeff_pos hlam0 n).le, norm_pow]
    exact mul_lt_of_lt_one_right (binomCoeff_pos hlam0 n)
      (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero n))
  have hR_norm : ‖R‖ < 1 := (norm_add_le _ _).trans_lt <| (add_lt_add_of_le_of_lt
    ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)) hlast_lt).trans_eq
    (sum_sub_binomCoeff_add lam n)
  rw [(sub_eq_zero.mp h1R).symm, norm_one] at hR_norm; exact lt_irrefl 1 hR_norm

private lemma binom_ode_polynomial_complex (lam : ℝ) (n : ℕ) (z : ℂ) :
    (lam : ℂ) * (∑ k ∈ Finset.range (n + 1), ((binomCoeff lam k : ℝ) : ℂ) * z ^ k) -
      (1 - z) * (∑ k ∈ Finset.range n,
        ((k + 1 : ℕ) : ℂ) * ((binomCoeff lam (k + 1) : ℝ) : ℂ) * z ^ k) =
      ((n + 1 : ℕ) : ℂ) * ((binomCoeff lam (n + 1) : ℝ) : ℂ) * z ^ n := by
  induction n with
  | zero =>
    have h1 : ((1 : ℕ) : ℝ) * binomCoeff lam 1 = lam := by
      simpa [binomCoeff_zero] using mul_binomCoeff_succ lam 0
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, binomCoeff_zero, ofReal_one,
      mul_one, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, zero_add]
    exact_mod_cast h1.symm
  | succ n ih =>
    have hfac : ((n + 1 + 1 : ℕ) : ℂ) * ((binomCoeff lam (n + 1 + 1) : ℝ) : ℂ) =
        ((lam : ℂ) + ((n + 1 : ℕ) : ℂ)) * ((binomCoeff lam (n + 1) : ℝ) : ℂ) := by
      exact_mod_cast mul_binomCoeff_succ lam (n + 1)
    nth_rw 1 [Finset.sum_range_succ]; nth_rw 2 [Finset.sum_range_succ]
    linear_combination ih - z ^ (n + 1) * hfac

private lemma binom_ode_polynomial_real (lam : ℝ) (n : ℕ) (r : ℝ) :
    lam * (∑ k ∈ Finset.range (n + 1), binomCoeff lam k * r ^ k) -
      (1 - r) * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * binomCoeff lam (k + 1) * r ^ k) =
      ((n + 1 : ℕ) : ℝ) * binomCoeff lam (n + 1) * r ^ n := by
  simpa [← ofReal_pow, ← ofReal_mul, ← ofReal_sum, ← ofReal_sub] using
    congrArg Complex.re (binom_ode_polynomial_complex lam n (r : ℂ))

private lemma real_binom_poly_ge_one {lam : ℝ} (hlam0 : 0 < lam) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ ∑ k ∈ Finset.range (n + 1), binomCoeff lam k * r ^ k :=
  calc (1 : ℝ) = binomCoeff lam 0 * r ^ 0 := by simp [binomCoeff_zero]
    _ ≤ ∑ k ∈ Finset.range (n + 1), binomCoeff lam k * r ^ k :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg (binomCoeff_pos hlam0 k).le (pow_nonneg hr k))
          (Finset.mem_range.mpr (Nat.zero_lt_succ n))

private lemma exists_normalized_log_on_ball {P : ℂ → ℂ}
    (hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1))
    (hP_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, P z ≠ 0) (hP0 : P 0 = 1) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ L) P (Metric.ball 0 1) := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := Metric.contractibleSpace_ball one_pos
    SimplyConnectedSpace.ofContractible _
  obtain ⟨L₀, hL₀_diff, hL₀_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hP_diff (by rintro ⟨z, hz, hz0⟩; exact hP_ne z hz hz0)
  refine ⟨fun z ↦ L₀ z - L₀ 0, hL₀_diff.sub_const (L₀ 0), sub_self _, fun z hz ↦ ?_⟩
  have h0exp : Complex.exp (L₀ 0) = 1 := by
    simpa [Function.comp_apply, hP0] using hL₀_exp (mem_ball_self one_pos)
  rw [Function.comp_apply, Complex.exp_sub, h0exp, div_one]; exact hL₀_exp hz

private lemma binomSchwarz_hasDerivAt {lam : ℝ} (hlam0 : 0 < lam) (n : ℕ) {L : ℂ → ℂ}
    (hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1))
    (hL_exp : Set.EqOn (Complex.exp ∘ L)
      (partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n) (Metric.ball 0 1))
    (hP_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ 1 - (1 - w) * Complex.exp ((lam : ℂ)⁻¹ * L w))
      (((((n + 1 : ℕ) : ℝ) / lam * binomCoeff lam (n + 1) : ℝ) : ℂ) * z ^ n *
        Complex.exp (((lam : ℂ)⁻¹ - 1) * L z)) z := by
  let P := partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n
  have hlamC : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam0.ne'
  have hdL : HasDerivAt L (deriv P z / P z) z := by
    have hdl := TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hL_diff hL_exp hz
    rw [logDeriv_apply] at hdl; rw [← hdl]
    exact (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_1z : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  refine ((hd_1z.fun_mul (hdL.const_mul (lam : ℂ)⁻¹).cexp).const_sub (1 : ℂ)).congr_deriv ?_
  have hexp_split : Complex.exp ((lam : ℂ)⁻¹ * L z) =
      Complex.exp (((lam : ℂ)⁻¹ - 1) * L z) * P z := by
    have hLP : Complex.exp (L z) = P z := hL_exp hz
    rw [← hLP, ← Complex.exp_add]; congr 1; ring
  have hP'_eq : deriv P z = ∑ k ∈ Finset.range n,
      ((k + 1 : ℕ) : ℂ) * ((binomCoeff lam (k + 1) : ℝ) : ℂ) * z ^ k := by
    rw [(hasDerivAt_partialTaylorSum _ n z).deriv]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [taylorCoeffZero_one_sub_cpow_neg]
  have hode : (lam : ℂ) * P z - (1 - z) * deriv P z =
      ((n + 1 : ℕ) : ℂ) * ((binomCoeff lam (n + 1) : ℝ) : ℂ) * z ^ n := by
    rw [show P z = ∑ k ∈ Finset.range (n + 1), ((binomCoeff lam k : ℝ) : ℂ) * z ^ k from
      partialTaylorSum_one_sub_cpow_neg_eq lam n z, hP'_eq]
    exact binom_ode_polynomial_complex lam n z
  have hPne : P z ≠ 0 := hP_ne z hz
  calc -((-1) * Complex.exp ((lam : ℂ)⁻¹ * L z) +
          (1 - z) * (Complex.exp ((lam : ℂ)⁻¹ * L z) * ((lam : ℂ)⁻¹ * (deriv P z / P z))))
      = (lam : ℂ)⁻¹ * Complex.exp (((lam : ℂ)⁻¹ - 1) * L z) *
          ((lam : ℂ) * P z - (1 - z) * deriv P z) := by
        rw [hexp_split]; field_simp [hlamC, hPne]; ring
    _ = _ := by rw [hode]; push_cast; ring

private lemma realBinomFun_hasDerivAt {lam : ℝ} (hlam0 : 0 < lam) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - (1 - s) *
        (∑ k ∈ Finset.range (n + 1), binomCoeff lam k * s ^ k) ^ (lam⁻¹))
      ((((n + 1 : ℕ) : ℝ) / lam * binomCoeff lam (n + 1)) * r ^ n *
        (∑ k ∈ Finset.range (n + 1), binomCoeff lam k * r ^ k) ^ (lam⁻¹ - 1)) r := by
  let P_R : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range (n + 1), binomCoeff lam k * s ^ k
  let P_R' : ℝ := ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * binomCoeff lam (k + 1) * r ^ k
  have hPR_pos : 0 < P_R r := lt_of_lt_of_le zero_lt_one (real_binom_poly_ge_one hlam0 n hr)
  have hdPR : HasDerivAt P_R P_R' r := by
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
      (hasDerivAt_pow k r).const_mul (binomCoeff lam k)
    refine hsum.congr_deriv ?_
    change ∑ k ∈ Finset.range (n + 1), binomCoeff lam k * ((k : ℝ) * r ^ (k - 1)) = P_R'
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hd_1r : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
  refine ((hd_1r.fun_mul (hdPR.rpow_const (Or.inl hPR_pos.ne'))).const_sub (1 : ℝ)).congr_deriv ?_
  have hpow_split : P_R r ^ (lam⁻¹) = P_R r ^ (lam⁻¹ - 1) * P_R r := by
    rw [Real.rpow_sub_one hPR_pos.ne']; field_simp [hPR_pos.ne']
  calc -((-1) * P_R r ^ (lam⁻¹) + (1 - r) * (P_R' * lam⁻¹ * P_R r ^ (lam⁻¹ - 1)))
      = lam⁻¹ * P_R r ^ (lam⁻¹ - 1) * (lam * P_R r - (1 - r) * P_R') := by
        rw [hpow_split]; field_simp [hlam0.ne']; ring
    _ = _ := by rw [binom_ode_polynomial_real lam n r]; ring

private lemma binomSchwarz_norm_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (n : ℕ)
    {L : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1)) (hL0 : L 0 = 0)
    (hL_exp : Set.EqOn (Complex.exp ∘ L)
      (partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n) (Metric.ball 0 1))
    (hP_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖1 - (1 - z) * Complex.exp ((lam : ℂ)⁻¹ * L z)‖ < 1 := by
  let P := partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n
  let h : ℂ → ℂ := fun w ↦ 1 - (1 - w) * Complex.exp ((lam : ℂ)⁻¹ * L w)
  have hh0 : h 0 = 0 := by simp [h, hL0]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let C_R : ℝ := ((n + 1 : ℕ) : ℝ) / lam * binomCoeff lam (n + 1)
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff]; dsimp [γ]; rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
  let g_d : ℝ → ℂ := fun t ↦
    z * ((C_R : ℂ) * (γ t) ^ n * Complex.exp (((lam : ℂ)⁻¹ - 1) * L (γ t)))
  have hcomp_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ h (γ s)) (g_d t) t :=
    fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hγd : HasDerivAt γ z t := by simpa [γ] using (hasDerivAt_id t).ofReal_comp.mul_const z
      exact (binomSchwarz_hasDerivAt hlam0 n hL_diff hL_exp hP_ne (hγ_mem t ht)).scomp t hγd
  have hg_cont : ContinuousOn g_d (Icc (0 : ℝ) 1) := by
    have hγ_cont : Continuous γ := continuous_ofReal.mul continuous_const
    have hL_cont : ContinuousOn (fun t : ℝ ↦ L (γ t)) (Icc 0 1) :=
      hL_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht
    exact continuousOn_const.mul ((continuousOn_const.mul (hγ_cont.pow n).continuousOn).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hL_cont)))
  have hint_g : IntervalIntegrable g_d MeasureTheory.volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : h z = ∫ t in (0 : ℝ)..1, g_d t := by
    simpa [γ, hh0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_d hint_g).symm
  let P_R : ℝ → ℝ := fun r ↦ ∑ k ∈ Finset.range (n + 1), binomCoeff lam k * r ^ k
  let f_R : ℝ → ℝ := fun r ↦ 1 - (1 - r) * P_R r ^ (lam⁻¹)
  let f_R' : ℝ → ℝ := fun r ↦ C_R * r ^ n * P_R r ^ (lam⁻¹ - 1)
  have hnorm_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖g_d t‖ ≤ ‖z‖ * f_R' (t * ‖z‖) := fun t ht ↦ by
    have hwt : γ t ∈ Metric.ball (0 : ℂ) 1 := hγ_mem t ht
    have hre_L : (L (γ t)).re = Real.log ‖P (γ t)‖ := by
      have hn : ‖P (γ t)‖ = Real.exp (L (γ t)).re := by
        rw [← Complex.norm_exp, ← Function.comp_apply (f := Complex.exp) (g := L), hL_exp hwt]
      rw [hn, Real.log_exp]
    have hexp_re : ‖Complex.exp (((lam : ℂ)⁻¹ - 1) * L (γ t))‖ = ‖P (γ t)‖ ^ (lam⁻¹ - 1) := by
      rw [Complex.norm_exp, show ((lam : ℂ)⁻¹ - 1) = ((lam⁻¹ - 1 : ℝ) : ℂ) by push_cast; rfl,
        re_ofReal_mul, hre_L, mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr (hP_ne _ hwt))]
    have hP_tri : ‖P (γ t)‖ ≤ P_R (t * ‖z‖) := by
      change ‖partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) n (γ t)‖ ≤ _
      rw [partialTaylorSum_one_sub_cpow_neg_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_real, Real.norm_of_nonneg (binomCoeff_pos hlam0 k).le, norm_pow,
        show ‖γ t‖ = t * ‖z‖ by simp [γ, Real.norm_of_nonneg ht.1]]
    have hpow_le : ‖P (γ t)‖ ^ (lam⁻¹ - 1) ≤ P_R (t * ‖z‖) ^ (lam⁻¹ - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hP_tri (sub_nonneg.mpr ((one_le_inv₀ hlam0).mpr hlam1))
    have hC_nn : 0 ≤ C_R :=
      mul_nonneg (div_nonneg (by positivity) hlam0.le) (binomCoeff_pos hlam0 (n + 1)).le
    dsimp [g_d, f_R']
    rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hC_nn, norm_pow,
      show ‖γ t‖ = t * ‖z‖ by simp [γ, Real.norm_of_nonneg ht.1], hexp_re]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le
      (mul_nonneg hC_nn (pow_nonneg (mul_nonneg ht.1 (norm_nonneg z)) n))) (norm_nonneg z)
  have hf_comp_d : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f_R (s * ‖z‖)) (‖z‖ * f_R' (t * ‖z‖)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖z‖) ‖z‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖z‖
    exact ((realBinomFun_hasDerivAt hlam0 n (mul_nonneg ht.1 (norm_nonneg z))).comp t
      hlin).congr_deriv (mul_comm _ _)
  have hf'_cont : ContinuousOn (fun t : ℝ ↦ ‖z‖ * f_R' (t * ‖z‖)) (Icc 0 1) := by
    have hPR_cont : Continuous fun t : ℝ ↦ P_R (t * ‖z‖) := by dsimp [P_R]; fun_prop
    refine continuousOn_const.mul ((continuousOn_const.mul
      ((continuous_id.mul continuous_const).pow n).continuousOn).mul
      (hPR_cont.continuousOn.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le zero_lt_one
        (real_binom_poly_ge_one hlam0 n (mul_nonneg ht.1 (norm_nonneg z)))).ne'))
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ ‖z‖ * f_R' (t * ‖z‖)) MeasureTheory.volume 0 1 :=
    hf'_cont.intervalIntegrable_of_Icc zero_le_one
  have hf_ftc : ∫ t in (0 : ℝ)..1, ‖z‖ * f_R' (t * ‖z‖) = f_R ‖z‖ := by
    have hPR0 : P_R 0 = 1 := by simp [P_R, Finset.sum_range_succ', binomCoeff_zero]
    have hf0 : f_R 0 = 0 := by dsimp [f_R]; rw [hPR0]; norm_num
    simpa [hf0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hf_comp_d hint_f
  have hnorm_int : ‖h z‖ ≤ f_R ‖z‖ :=
    (hftc ▸ intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one hint_g.norm hint_f hnorm_bound).trans_eq
        hf_ftc)
  have hpos : 0 < (1 - ‖z‖) * P_R ‖z‖ ^ (lam⁻¹) := mul_pos (sub_pos.mpr hz1)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (real_binom_poly_ge_one hlam0 n
      (norm_nonneg z))) _)
  exact hnorm_int.trans_lt (by dsimp [f_R]; linarith)

/-- **Binomial reciprocal `n`-self-stability**: for `0 < lam ≤ 1` and every `n : ℕ`
(including `n = 0`), `z ↦ (1 - z) ^ (-lam : ℂ)` is `n`-stable with respect to itself on
`Metric.ball (0 : ℂ) 1`. -/
theorem isNStableWith_one_sub_cpow_neg {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (n : ℕ) :
    IsNStableWith (fun z ↦ (1 - z) ^ (-lam : ℂ)) (fun z ↦ (1 - z) ^ (-lam : ℂ)) n := by
  let g : ℂ → ℂ := fun z ↦ (1 - z) ^ (-lam : ℂ); let P : ℂ → ℂ := partialTaylorSum g n
  have hg_norm : IsNormalizedOneAnalytic g := isNormalizedOneAnalytic_one_sub_cpow (-lam : ℂ)
  have hP_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, P z ≠ 0 :=
    fun z hz ↦ partialTaylorSum_one_sub_cpow_neg_ne_zero hlam0 hlam1 n hz
  obtain ⟨L, hL_diff, hL0, hL_exp⟩ := exists_normalized_log_on_ball
    (differentiableOn_partialTaylorSum g n (Metric.ball 0 1)) hP_ne
    ((partialTaylorSum_apply_zero g n).trans hg_norm.map_zero)
  let h : ℂ → ℂ := fun z ↦ 1 - (1 - z) * Complex.exp ((lam : ℂ)⁻¹ * L z)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := (differentiableOn_const 1).sub
    (((differentiableOn_const 1).sub differentiableOn_id).mul
      ((hL_diff.const_mul (lam : ℂ)⁻¹).cexp))
  have hh0 : h 0 = 0 := by simp [h, hL0]
  have hh_maps : Set.MapsTo h (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
    mem_ball_zero_iff.mpr (binomSchwarz_norm_lt_one hlam0 hlam1 n hL_diff hL0 hL_exp hP_ne hz)
  have hlog_eq : Set.EqOn (fun z ↦ Complex.log (1 - h z))
      (fun z ↦ Complex.log (1 - z) + (lam : ℂ)⁻¹ * L z) (Metric.ball 0 1) := by
    refine TauCeti.eqOn_of_eqOn_exp_comp (g := fun z ↦ 1 - h z) isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected ?_ ?_ ?_ ?_ (mem_ball_self one_pos)
      (by simp [hh0, hL0])
    · intro z hz
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - h w) (-deriv h z) z := by
        simpa using (hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_sub 1
      exact (hlin.clog (one_sub_mem_slitPlane_ball (hh_maps hz))).differentiableAt
        |>.differentiableWithinAt
    · exact ((differentiableOn_log_one_add_mul (B := -1) (by norm_num)).congr fun z _ ↦ by
        ring_nf).add (hL_diff.const_mul _)
    · exact fun z hz ↦ Complex.exp_log (one_sub_ne_zero_ball (hh_maps hz))
    · intro z hz
      rw [Function.comp_apply, Complex.exp_add, Complex.exp_log (one_sub_ne_zero_ball hz)]
      simp [h]
  have hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 := fun z hz ↦
    cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero_ball hz))
  refine isNStableWith_iff.mpr ⟨hg_norm, hg_norm, hg_ne, hg_ne, isSubordinate_iff.mpr
    ⟨h, isSchwarzMap_iff.mpr ⟨hh_diff, hh_maps, hh0⟩, fun z hz ↦ ?_⟩⟩
  have hmul : Complex.log (1 - h z) * (lam : ℂ) = Complex.log (1 - z) * (lam : ℂ) + L z := by
    have hl := congrArg (· * (lam : ℂ)) (hlog_eq hz); dsimp only at hl
    rw [add_mul, mul_comm (lam : ℂ)⁻¹ (L z), mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr hlam0.ne'), mul_one] at hl
    exact hl
  have hexp := congrArg Complex.exp hmul
  rw [Complex.exp_add, ← cpow_def_of_ne_zero (one_sub_ne_zero_ball (hh_maps hz)),
    ← cpow_def_of_ne_zero (one_sub_ne_zero_ball hz), show Complex.exp (L z) = P z from hL_exp hz]
    at hexp
  dsimp only [Function.comp_apply, g, P] at hexp ⊢
  rw [cpow_neg (1 - h z) (lam : ℂ), inv_inv, hexp, cpow_neg (1 - z) (lam : ℂ), div_inv_eq_mul,
    mul_comm]

/-- **Binomial reciprocal self-stability**: for `0 < lam ≤ 1`, `z ↦ (1 - z) ^ (-lam : ℂ)` is
self-stable on `Metric.ball (0 : ℂ) 1`. -/
theorem isStable_one_sub_cpow_neg {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsStable (fun z ↦ (1 - z) ^ (-lam : ℂ)) :=
  isStable_iff.mpr <| isStableWith_iff.mpr fun n ↦
    isNStableWith_one_sub_cpow_neg hlam0 hlam1 n

end BinomialStability

/-! ### 2. Convex-hull multiplier lemma via Hahn–Banach separation -/

section ConvexMultiplier

private lemma taylorCoeffZero_linear {F₁ F₂ : ℂ → ℂ} (a b : ℂ)
    (hF₁ : DifferentiableOn ℂ F₁ (Metric.ball 0 1))
    (hF₂ : DifferentiableOn ℂ F₂ (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (fun w ↦ a * F₁ w + b * F₂ w) k =
      a * taylorCoeffZero F₁ k + b * taylorCoeffZero F₂ k := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun m ↦ a * taylorCoeffZero F₁ m + b * taylorCoeffZero F₂ m) (fun z hz ↦ ?_) k
  exact (((hasSum_taylorCoeffZero_mul_pow hF₁ hz).mul_left a).add
    ((hasSum_taylorCoeffZero_mul_pow hF₂ hz).mul_left b)).congr_fun fun m ↦ by ring

private lemma hadamardProd_linear_ball {φ F₁ F₂ : ℂ → ℂ} (a b : ℂ)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hF₁ : DifferentiableOn ℂ F₁ (Metric.ball 0 1))
    (hF₂ : DifferentiableOn ℂ F₂ (Metric.ball 0 1)) :
    Set.EqOn (hadamardProd φ (fun w ↦ a * F₁ w + b * F₂ w))
      (fun w ↦ a * hadamardProd φ F₁ w + b * hadamardProd φ F₂ w) (Metric.ball 0 1) := by
  intro z hz
  have hsum := hasSum_hadamardProd hφ ((hF₁.const_mul a).fun_add (hF₂.const_mul b)) hz
  have hsum_rhs := ((hasSum_hadamardProd hφ hF₁ hz).mul_left a).add
    ((hasSum_hadamardProd hφ hF₂ hz).mul_left b)
  refine hsum.unique (hsum_rhs.congr_fun fun m ↦ ?_)
  rw [taylorCoeffZero_linear a b hF₁ hF₂ m]; ring

private lemma dslope_eqOn_ball {A B : ℂ → ℂ}
    (heq : Set.EqOn A B (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope A 0 z = dslope B 0 z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      heq hz, heq (mem_ball_self one_pos)]

private lemma dslope_linear_ball {A B : ℂ → ℂ} (a b : ℂ)
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1)) (hB : DifferentiableOn ℂ B (Metric.ball 0 1))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (fun w ↦ a * A w + b * B w) 0 z = a * dslope A 0 z + b * dslope B 0 z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hdA := (hA.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hdB := (hB.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    rw [dslope_same, dslope_same, dslope_same, ((hdA.const_mul a).fun_add (hdB.const_mul b)).deriv]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, dslope_of_ne _ hz0,
      slope_def_field, slope_def_field, slope_def_field, hA0, hB0]
    simp only [mul_zero, add_zero, sub_zero]; ring

/-- **Convex-hull multiplier lemma**: if `φ ∈ IsPrestarlikeOfOrder α`, `g ∈ IsStarlikeOfOrder α`,
`h` is holomorphic on `Metric.ball 0 1`, `U` is open and convex over `ℝ`, and
`h '' Metric.ball 0 1 ⊆ U`, then the Ruscheweyh Hadamard quotient
`dslope (hadamardProd φ (fun w ↦ g w * h w)) 0 z / dslope (hadamardProd φ g) 0 z` lies in `U` for
every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem dslope_hadamardProd_mul_div_mem_of_convex_open {α : ℝ} {φ g h : ℂ → ℂ} {U : Set ℂ}
    (hφ : IsPrestarlikeOfOrder α φ) (hg : IsStarlikeOfOrder α g)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hsub : h '' Metric.ball 0 1 ⊆ U) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (hadamardProd φ (fun w ↦ g w * h w)) 0 z / dslope (hadamardProd φ g) 0 z ∈ U := by
  let w₀ : ℂ := dslope (hadamardProd φ (fun w ↦ g w * h w)) 0 z / dslope (hadamardProd φ g) 0 z
  change w₀ ∈ U; by_contra hw₀
  obtain ⟨L, hL⟩ := RCLike.geometric_hahn_banach_point_open (𝕜 := ℂ) (E := ℂ) hU_conv hU_open hw₀
  let c : ℂ := L 1
  have hL_eq : ∀ u : ℂ, L u = c * u := fun u ↦ by
    calc L u = L (u • (1 : ℂ)) := by simp
      _ = u • L 1 := L.map_smul u 1
      _ = c * u := by rw [smul_eq_mul, mul_comm]
  let H : ℂ → ℂ := fun w ↦ c * (h w - w₀)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    (hh.sub (differentiableOn_const w₀)).const_mul c
  have hH_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (H w).re := fun w hw ↦ by
    have hhw : (L w₀).re < (L (h w)).re := hL (h w) (hsub (mem_image_of_mem h hw))
    rw [hL_eq, hL_eq] at hhw; dsimp [H]; rw [mul_sub, sub_re]; linarith
  have hgt := re_dslope_hadamardProd_mul_div_gt hφ hg hH_diff hH_re hz
  have hgh_diff : DifferentiableOn ℂ (fun w ↦ g w * h w) (Metric.ball 0 1) := hg.1.1.mul hh
  have h_had_eq : Set.EqOn (hadamardProd φ (fun w ↦ g w * H w))
      (fun w ↦ c * hadamardProd φ (fun u ↦ g u * h u) w +
        (-(c * w₀)) * hadamardProd φ g w) (Metric.ball 0 1) := fun w hw ↦ by
    rw [show (fun w ↦ g w * H w) = fun w ↦ c * (g w * h w) + (-(c * w₀)) * g w from
      funext fun _ ↦ by dsimp [H]; ring]
    exact hadamardProd_linear_ball c (-(c * w₀)) hφ.1.1 hgh_diff hg.1.1 hw
  have h0_gh : hadamardProd φ (fun u ↦ g u * h u) 0 = 0 := by
    rw [← taylorCoeffZero_zero (hadamardProd φ _), taylorCoeffZero_hadamardProd hφ.1.1 hgh_diff 0,
      taylorCoeffZero_zero, hφ.1.2.1, zero_mul]
  have h0_g : hadamardProd φ g 0 = 0 := by
    rw [← taylorCoeffZero_zero (hadamardProd φ g), taylorCoeffZero_hadamardProd hφ.1.1 hg.1.1 0,
      taylorCoeffZero_zero, hφ.1.2.1, zero_mul]
  have hd_num : dslope (hadamardProd φ (fun w ↦ g w * H w)) 0 z =
      c * dslope (hadamardProd φ (fun w ↦ g w * h w)) 0 z -
        c * w₀ * dslope (hadamardProd φ g) 0 z := by
    rw [dslope_eqOn_ball h_had_eq hz,
      dslope_linear_ball c (-(c * w₀)) (differentiableOn_hadamardProd hφ.1.1 hgh_diff)
        (differentiableOn_hadamardProd hφ.1.1 hg.1.1) h0_gh h0_g hz]
    ring
  have hdiv0 : dslope (hadamardProd φ (fun w ↦ g w * H w)) 0 z /
      dslope (hadamardProd φ g) 0 z = 0 := by
    rw [hd_num]; dsimp [w₀]; field_simp [dslope_hadamardProd_ne_zero hφ hg hz]; ring
  rw [hdiv0, zero_re] at hgt; exact lt_irrefl 0 hgt

end ConvexMultiplier

/-! ### 3. Inverse Ruscheweyh operator, Ruscheweyh–Salinas theorem, and sharpness -/

section RuscheweyhSalinas

private lemma pochhammer_ge_mul_factorial {c : ℝ} (hc : 0 < c) (k : ℕ) :
    c * (k.factorial : ℝ) ≤ (ascPochhammer ℝ (k + 1)).eval c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    calc c * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = (c * (k.factorial : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
      _ ≤ (ascPochhammer ℝ (k + 1)).eval c * (c + ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_pos (k + 1) c hc).le

private lemma binomCoeff_inv_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (binomCoeff c k)⁻¹ ≤ (k + 1 : ℝ) / min 1 c := by
  have hm : 0 < min 1 c := lt_min zero_lt_one hc
  cases k with
  | zero =>
    rw [binomCoeff_zero, inv_one, Nat.cast_zero, zero_add]; exact (le_div_iff₀ hm).mpr (by simp)
  | succ m =>
    have hlow : c / ((m + 1 : ℕ) : ℝ) ≤ binomCoeff c (m + 1) := by
      rw [binomCoeff, Nat.factorial_succ, Nat.cast_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc c * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
          = (c * (m.factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) := by ring
        _ ≤ (ascPochhammer ℝ (m + 1)).eval c * ((m + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (pochhammer_ge_mul_factorial hc m) (by positivity)
    have hinv : (binomCoeff c (m + 1))⁻¹ ≤ ((m + 1 : ℕ) : ℝ) / c := by
      rw [← one_div, one_div_le (binomCoeff_pos hc (m + 1)) (div_pos (by positivity) hc),
        one_div_div]; exact hlow
    have hle : ((m + 1 : ℕ) : ℝ) / c ≤ (((m + 1 : ℕ) : ℝ) + 1) / min 1 c :=
      (div_le_div_of_nonneg_left (by positivity) hm (min_le_right 1 c)).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm.le)
    exact (hinv.trans hle).trans_eq (by push_cast; rfl)

private lemma nat_mul_pow_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) * r ^ n ≤ C := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · exact ⟨1, zero_le_one, fun n ↦ by cases n <;> simp [zero_pow]⟩
  · let u : ℝ := r⁻¹ - 1
    have hu : 0 < u := sub_pos.mpr ((one_lt_inv₀ hrpos).mpr hr1)
    refine ⟨u⁻¹, (inv_pos.mpr hu).le, fun n ↦ ?_⟩
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u) n
    rw [show 1 + u = r⁻¹ by dsimp [u]; ring, inv_pow] at hbern
    have hrn_pos : 0 < r ^ n := pow_pos hrpos n
    calc (n : ℝ) * r ^ n = ((n : ℝ) * u * r ^ n) * u⁻¹ := by field_simp [hu.ne']
      _ ≤ ((r ^ n)⁻¹ * r ^ n) * u⁻¹ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hrn_pos.le) (inv_pos.mpr hu).le
      _ = u⁻¹ := by rw [inv_mul_cancel₀ hrn_pos.ne', one_mul]

private lemma norm_taylorCoeffZero_succ_le_one_of_isStarlikeOfOrder_half {g : ℂ → ℂ}
    (hg : IsStarlikeOfOrder (1 / 2) g) (k : ℕ) : ‖taylorCoeffZero g (k + 1)‖ ≤ 1 := by
  have hcar := hg.isNormalizedCaratheodory_two_mul_dslope_sub_one
  have hd_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ taylorCoeffZero g (m + 1) * z ^ m) (dslope g 0 z) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      have h0 : HasSum (fun m : ℕ ↦ taylorCoeffZero g (m + 1) * (0 : ℂ) ^ m)
          (∑ m ∈ Finset.range 1, taylorCoeffZero g (m + 1) * (0 : ℂ) ^ m) :=
        hasSum_sum_of_ne_finset_zero fun m hm ↦ by
          rw [zero_pow (show m ≠ 0 from fun h ↦ by subst h; simp at hm), mul_zero]
      simpa [dslope_same, taylorCoeffZero_one, hg.1.2.2] using h0
    · have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hg.1.1 hz)
      simp only [Finset.sum_range_one, taylorCoeffZero_zero, hg.1.2.1, zero_mul, sub_zero] at hs
      rw [dslope_of_ne _ hz0, slope_def_field, hg.1.2.1, sub_zero, sub_zero]
      exact (hs.div_const z).congr_fun fun m ↦ by
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz0]
  have hcar_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 2 * taylorCoeffZero g (m + 1)) * z ^ m)
        (2 * dslope g 0 z - 1) := fun z hz ↦ by
    refine (((hd_sum z hz).mul_left 2).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun fun m ↦ ?_
    cases m with | zero => simp [taylorCoeffZero_one, hg.1.2.2]; ring | succ m => simp [mul_assoc]
  cases k with
  | zero => rw [taylorCoeffZero_one, hg.1.2.2, norm_one]
  | succ m =>
    have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hcar_sum (m + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcoeff
    have hbd := hcar.norm_iteratedDeriv_zero_div_factorial_le (n := m + 1) (by omega)
    rw [← taylorCoeffZero_def, hcoeff, norm_mul, norm_ofNat] at hbd; linarith

/-- **Inverse Ruscheweyh preimage on $\mathcal{S}_\alpha$**: for `α ∈ Set.Ico (1 / 2) 1` and
`g ∈ IsStarlikeOfOrder α`, there exists `φ ∈ IsPrestarlikeOfOrder α` satisfying
`ruscheweyhOp (2 * (1 - α)) φ = g` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_isPrestarlikeOfOrder_ruscheweyhOp_eqOn {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1)
    {g : ℂ → ℂ} (hg : IsStarlikeOfOrder α g) :
    ∃ φ : ℂ → ℂ, IsPrestarlikeOfOrder α φ ∧
      Set.EqOn (ruscheweyhOp (2 * (1 - α)) φ) g (Metric.ball 0 1) := by
  let c : ℝ := 2 * (1 - α)
  have hc_pos : 0 < c := by dsimp [c]; linarith [hα.2]
  have hm_pos : 0 < min 1 c := lt_min zero_lt_one hc_pos
  have hcoeff_bd := norm_taylorCoeffZero_succ_le_one_of_isStarlikeOfOrder_half (hg.mono hα.1)
  let b : ℕ → ℂ := fun k ↦ ((binomCoeff c k : ℝ) : ℂ)⁻¹ * taylorCoeffZero g (k + 1)
  let a : ℕ → ℂ := fun m ↦ match m with | 0 => 0 | k + 1 => b k
  have ha_bd : ∀ m : ℕ, ‖a m‖ ≤ (m : ℝ) / min 1 c := fun m ↦ by
    cases m with
    | zero => simp [a]
    | succ k =>
      dsimp only [a, b]
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (binomCoeff_pos hc_pos k).le]
      exact ((mul_le_mul_of_nonneg_left (hcoeff_bd k) (inv_nonneg.mpr
        (binomCoeff_pos hc_pos k).le)).trans_eq (mul_one _)).trans
        ((binomCoeff_inv_le hc_pos k).trans_eq (by push_cast; rfl))
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    obtain ⟨C, _, hC⟩ := nat_mul_pow_le_of_lt_one ρ.coe_nonneg (by exact_mod_cast hρ)
    refine FormalMultilinearSeries.le_radius_of_bound _ (C / min 1 c) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact (mul_le_mul_of_nonneg_right (ha_bd m) (pow_nonneg ρ.coe_nonneg m)).trans <|
      by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hC m) hm_pos.le
  let φ : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) a
  have hfps : HasFPowerSeriesOnBall φ (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
    rw [← show Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 by
      simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)]
    exact hfps.analyticOnNhd.differentiableOn
  have hφ_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ a m * z ^ m) (φ z) := by
    intro z hz
    have hs := hfps.hasSum (by rwa [← ENNReal.ofReal_one, Metric.eball_ofReal]); rw [zero_add] at hs
    exact hs.congr_fun fun m ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hφ_coeff : ∀ m : ℕ, taylorCoeffZero φ m = a m :=
    fun m ↦ taylorCoeffZero_eq_of_hasSum_on_ball hφ_sum m
  have hφ_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) φ :=
    ⟨hφ_diff, by simpa [taylorCoeffZero_zero, a] using hφ_coeff 0, by
      simpa [taylorCoeffZero_one, a, b, binomCoeff_zero, hg.1.2.2] using hφ_coeff 1⟩
  have hEq : Set.EqOn (ruscheweyhOp c φ) g (Metric.ball 0 1) := fun z hz ↦ by
    have hg_sum := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hg.1.1 hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hg.1.2.1, zero_mul, sub_zero] at hg_sum
    refine (hasSum_ruscheweyhOp c hφ_diff hz).unique (hg_sum.congr_fun fun k ↦ ?_)
    rw [hφ_coeff (k + 1)]
    change ((binomCoeff c k : ℝ) : ℂ) * (((binomCoeff c k : ℝ) : ℂ)⁻¹ * taylorCoeffZero g (k + 1)) *
      z ^ (k + 1) = _
    rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr (binomCoeff_pos hc_pos k).ne'), one_mul]
  exact ⟨φ, ⟨hφ_norm, hg.congr hEq.symm⟩, hEq⟩

private lemma dslope_id_mul {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F 0) :
    dslope (fun w ↦ w * F w) 0 = F := by
  ext w; by_cases hw : w = 0
  · subst hw; rw [dslope_same]
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul hF.hasDerivAt).deriv
  · rw [dslope_of_ne _ hw, slope_def_field]; simp [mul_div_cancel_left₀ _ hw]

private lemma taylorCoeffZero_id_mul {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (k : ℕ) : taylorCoeffZero (fun w ↦ w * F w) (k + 1) = taylorCoeffZero F k := by
  let a : ℕ → ℂ := fun m ↦ match m with | 0 => 0 | j + 1 => taylorCoeffZero F j
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦ ?_) (k + 1)
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]; simp only [a, zero_mul, sub_zero]
  exact ((hasSum_taylorCoeffZero_mul_pow hF hz).mul_left z).congr_fun fun j ↦ by
    rw [pow_succ]; ring

private lemma hadamardProd_ruscheweyh_partial_eq {c : ℝ} {φ f : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hφ_eq : Set.EqOn (ruscheweyhOp c φ) (fun z ↦ z * f z) (Metric.ball 0 1)) (n : ℕ) :
    Set.EqOn (hadamardProd φ (fun w ↦ ruscheweyhKernel c w *
        (partialTaylorSum (fun u ↦ (1 - u) ^ (-c : ℂ)) n w / (1 - w) ^ (-c : ℂ))))
      (fun w ↦ w * partialTaylorSum f n w) (Metric.ball 0 1) := by
  let g_c : ℂ → ℂ := fun w ↦ (1 - w) ^ (-c : ℂ); let G := ruscheweyhKernel c
  let P_c := partialTaylorSum g_c n; let h_n : ℂ → ℂ := fun w ↦ P_c w / g_c w
  have hg_c : DifferentiableOn ℂ g_c (Metric.ball 0 1) :=
    (isNormalizedOneAnalytic_one_sub_cpow (-c : ℂ)).differentiableOn
  have hg_c_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g_c z ≠ 0 := fun z hz ↦
    cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero_ball hz))
  have hh_diff : DifferentiableOn ℂ h_n (Metric.ball 0 1) :=
    (differentiableOn_partialTaylorSum g_c n (Metric.ball 0 1)).div hg_c hg_c_ne
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    (isNormalizedHolomorphicOn_ball_ruscheweyhKernel c).1
  have hGh_eq : Set.EqOn (fun w ↦ G w * h_n w) (fun w ↦ w * P_c w) (Metric.ball 0 1) :=
    fun w hw ↦ by
      dsimp [G, ruscheweyhKernel_apply, h_n, g_c]; rw [mul_assoc, mul_div_cancel₀ _ (hg_c_ne w hw)]
  let c_seq : ℕ → ℂ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => if k ≤ n then taylorCoeffZero g_c k else 0
  have hcoeff_Gh : ∀ m : ℕ, taylorCoeffZero (fun w ↦ G w * h_n w) m = c_seq m := fun m ↦ by
    have hev : (fun w ↦ G w * h_n w) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ w * P_c w :=
      hGh_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun j : ℕ ↦ c_seq j * w ^ j) (w * P_c w) := fun w _ ↦ by
      have hfin : HasSum (fun j : ℕ ↦ c_seq j * w ^ j)
          (∑ j ∈ Finset.range (n + 2), c_seq j * w ^ j) :=
        hasSum_sum_of_ne_finset_zero fun j hj ↦ by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hj))
          rw [show n + 2 + d = (n + 1 + d) + 1 by omega]
          dsimp [c_seq]; rw [ite_eq_right (by omega), zero_mul]
      have hval : ∑ j ∈ Finset.range (n + 2), c_seq j * w ^ j = w * P_c w := by
        rw [Finset.sum_range_succ']; simp only [c_seq, zero_mul, add_zero]
        dsimp [P_c]; rw [partialTaylorSum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by
          simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), pow_succ]; ring
      rwa [hval] at hfin
    rw [taylorCoeffZero_def, hev.iteratedDeriv_eq, ← taylorCoeffZero_def]
    exact taylorCoeffZero_eq_of_hasSum_on_ball hsum m
  intro w hw
  have hfin : HasSum (fun j : ℕ ↦ taylorCoeffZero φ j * taylorCoeffZero (fun u ↦ G u * h_n u) j *
        w ^ j) (∑ j ∈ Finset.range (n + 2),
        taylorCoeffZero φ j * taylorCoeffZero (fun u ↦ G u * h_n u) j * w ^ j) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hj))
      rw [hcoeff_Gh (n + 2 + d), show n + 2 + d = (n + 1 + d) + 1 by omega]
      dsimp [c_seq]; rw [ite_eq_right (by omega), mul_zero, zero_mul]
  have hval : ∑ j ∈ Finset.range (n + 2),
      taylorCoeffZero φ j * taylorCoeffZero (fun u ↦ G u * h_n u) j * w ^ j =
      w * partialTaylorSum f n w := by
    rw [Finset.sum_range_succ', hcoeff_Gh 0]; simp only [c_seq, mul_zero, zero_mul, add_zero]
    rw [partialTaylorSum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff_Gh (k + 1)]
    simp only [c_seq, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]
    have hg_G : taylorCoeffZero g_c k = taylorCoeffZero G (k + 1) :=
      (taylorCoeffZero_id_mul hg_c k).symm
    have hR_coeff : taylorCoeffZero φ (k + 1) * taylorCoeffZero G (k + 1) =
        taylorCoeffZero (ruscheweyhOp c φ) (k + 1) := by
      rw [ruscheweyhOp_def, taylorCoeffZero_hadamardProd hG_diff hφ (k + 1), mul_comm]
    have hF_f : taylorCoeffZero (ruscheweyhOp c φ) (k + 1) = taylorCoeffZero f k := by
      have hev_R : ruscheweyhOp c φ =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * f z :=
        hφ_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      rw [taylorCoeffZero_def, hev_R.iteratedDeriv_eq, ← taylorCoeffZero_def,
        taylorCoeffZero_id_mul hf k]
    rw [hg_G, ← mul_assoc, hR_coeff, hF_f, pow_succ]; ring
  rw [hval] at hfin; exact (hasSum_hadamardProd hφ (hG_diff.mul hh_diff) hw).unique hfin

/-- Nonvanishing of starlike quotients: if `f ∈ IsNormalizedOneAnalytic` and `z ↦ z * f z` is
starlike of order `α`, then `f` is nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem ne_zero_of_isStarlikeOfOrder {α : ℝ} {f : ℂ → ℂ} (hf1 : IsNormalizedOneAnalytic f)
    (hstar : IsStarlikeOfOrder α (fun z ↦ z * f z)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 := by
  rw [← dslope_id_mul (hf1.differentiableOn.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos)))]
  exact hstar.2.1 z hz

/-- **Ruscheweyh–Salinas (2000) partial-sum subordination theorem**: if `α ∈ Set.Ico (1 / 2) 1`,
`f ∈ IsNormalizedOneAnalytic`, and `z ↦ z * f z` is starlike of order `α`, then for every
`n : ℕ`, `partialTaylorSum f n z / f z` is subordinate to `(1 - z) ^ (2 * (1 - α))` on
`Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_partialTaylorSum_div_of_isStarlikeOfOrder {α : ℝ}
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) {f : ℂ → ℂ} (hf1 : IsNormalizedOneAnalytic f)
    (hstar : IsStarlikeOfOrder α (fun z ↦ z * f z)) (n : ℕ) :
    IsSubordinate (fun z ↦ partialTaylorSum f n z / f z)
      (fun z ↦ (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ)) := by
  let c : ℝ := 2 * (1 - α)
  have hc_pos : 0 < c := by dsimp [c]; linarith [hα.2]
  have hc_le : c ≤ 1 := by dsimp [c]; linarith [hα.1]
  let F : ℂ → ℂ := fun z ↦ z * f z
  have hd_F : dslope F 0 = f := dslope_id_mul
    (hf1.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 := fun _ hz ↦
    ne_zero_of_isStarlikeOfOrder hf1 hstar hz
  obtain ⟨φ, hφ, hφ_eq⟩ := exists_isPrestarlikeOfOrder_ruscheweyhOp_eqOn hα hstar
  let G : ℂ → ℂ := ruscheweyhKernel c; let g_c : ℂ → ℂ := fun z ↦ (1 - z) ^ (-c : ℂ)
  let h_n : ℂ → ℂ := fun z ↦ partialTaylorSum g_c n z / g_c z
  have hh_diff : DifferentiableOn ℂ h_n (Metric.ball 0 1) :=
    (differentiableOn_partialTaylorSum g_c n (Metric.ball 0 1)).div
      (isNormalizedOneAnalytic_one_sub_cpow (-c : ℂ)).differentiableOn fun z hz ↦
        cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero_ball hz))
  let q_c : ℂ → ℂ := fun z ↦ (1 - z) ^ (c : ℂ)
  have hq_diff : DifferentiableOn ℂ q_c (Metric.ball 0 1) :=
    (differentiableOn_one_add_mul_cpow (B := -1) (by norm_num) (c : ℂ)).congr fun z _ ↦ by
      dsimp [q_c]; ring_nf
  have hq_inj : Set.InjOn q_c (Metric.ball 0 1) :=
    (injOn_one_add_mul_cpow (B := -1) (by norm_num) (by norm_num) ⟨hc_pos, hc_le⟩).congr
      fun z _ ↦ by dsimp [q_c]; ring_nf
  let U : Set ℂ := q_c '' Metric.ball 0 1
  have hU_conv : Convex ℝ U := by
    have him : U = (fun z : ℂ ↦ (1 + (-1 : ℂ) * z) ^ (c : ℂ)) '' Metric.ball 0 1 := by
      ext w; simp only [mem_image]
      constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, by dsimp [q_c]; ring_nf⟩
    rw [him]
    exact convex_image_ball_one_add_mul_cpow (B := -1) (by norm_num) (by norm_num) ⟨hc_pos, hc_le⟩
  have h_n_sub : h_n '' Metric.ball 0 1 ⊆ U :=
    ((isNStableWith_one_sub_cpow_neg hc_pos hc_le n).isSubordinate.congr_right fun z _ ↦ by
      dsimp [g_c, q_c]; rw [cpow_neg, inv_inv]).image_subset
  have hprod_num := hadamardProd_ruscheweyh_partial_eq hφ.1.1 hf1.differentiableOn hφ_eq n
  have hprod_den : Set.EqOn (hadamardProd φ G) F (Metric.ball 0 1) := fun w hw ↦ by
    rw [hadamardProd_comm φ G, ← ruscheweyhOp_def, hφ_eq hw]
  let Fn : ℂ → ℂ := fun z ↦ partialTaylorSum f n z / f z
  have hFn_diff : DifferentiableOn ℂ Fn (Metric.ball 0 1) :=
    (differentiableOn_partialTaylorSum f n (Metric.ball 0 1)).div hf1.differentiableOn hf_ne
  have hFn0 : Fn 0 = q_c 0 := by
    simp only [Fn, partialTaylorSum_apply_zero, hf1.map_zero, div_one, q_c, sub_zero, one_cpow]
  refine isSubordinate_of_injOn hFn_diff hq_diff hq_inj hFn0 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hratio : partialTaylorSum f n z / f z =
      dslope (hadamardProd φ (fun w ↦ G w * h_n w)) 0 z / dslope (hadamardProd φ G) 0 z := by
    rw [dslope_eqOn_ball hprod_num hz, dslope_eqOn_ball hprod_den hz,
      dslope_id_mul ((differentiable_partialTaylorSum f n).differentiableAt), hd_F]
  dsimp only [Fn]; rw [hratio]
  exact dslope_hadamardProd_mul_div_mem_of_convex_open hφ (isStarlikeOfOrder_ruscheweyhKernel hα.2)
    hh_diff (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hq_diff hq_inj) hU_conv
    h_n_sub hz

/-- **Ruscheweyh–Salinas (2000) stability theorem**: if `α ∈ Set.Ico (1 / 2) 1`,
`f ∈ IsNormalizedOneAnalytic`, and `z ↦ z * f z` is starlike of order `α`, then `f` is stable
with respect to `z ↦ (1 - z) ^ (-(2 * (1 - α) : ℝ) : ℂ)`. -/
theorem isStableWith_one_sub_cpow_neg_of_isStarlikeOfOrder {α : ℝ}
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) {f : ℂ → ℂ} (hf1 : IsNormalizedOneAnalytic f)
    (hstar : IsStarlikeOfOrder α (fun z ↦ z * f z)) :
    IsStableWith f (fun z ↦ (1 - z) ^ (-(2 * (1 - α) : ℝ) : ℂ)) :=
  isStableWith_iff.mpr fun n ↦
    isNStableWith_iff.mpr ⟨hf1, isNormalizedOneAnalytic_one_sub_cpow _,
      fun _ hz ↦ ne_zero_of_isStarlikeOfOrder hf1 hstar hz,
      fun _ hz ↦ cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero_ball hz)),
      (isSubordinate_partialTaylorSum_div_of_isStarlikeOfOrder hα hf1 hstar n).congr_right
        fun _ _ ↦ by dsimp only; rw [cpow_neg, inv_inv]⟩

/-- Nonvanishing of all Taylor partial sums `partialTaylorSum f n` on `Metric.ball (0 : ℂ) 1`
when `z ↦ z * f z` is starlike of order `α ∈ Set.Ico (1 / 2) 1`. -/
theorem partialTaylorSum_ne_zero_of_isStarlikeOfOrder {α : ℝ}
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) {f : ℂ → ℂ} (hf1 : IsNormalizedOneAnalytic f)
    (hstar : IsStarlikeOfOrder α (fun z ↦ z * f z)) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : partialTaylorSum f n z ≠ 0 := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp
    (isSubordinate_partialTaylorSum_div_of_isStarlikeOfOrder hα hf1 hstar n)
  have hpow : (1 - ω z) ^ ((2 * (1 - α) : ℝ) : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero_ball (hω.mapsTo hz)))
  intro h0; have hz_eq := heq hz; dsimp only [Function.comp_apply] at hz_eq
  rw [h0, zero_div] at hz_eq; exact hpow hz_eq.symm

/-- Marx–Strohhäcker subordination (`n = 0` case): if `α ∈ Set.Ico (1 / 2) 1`,
`f ∈ IsNormalizedOneAnalytic`, and `z ↦ z * f z` is starlike of order `α`, then `f` is subordinate
to `z ↦ (1 - z) ^ (-(2 * (1 - α) : ℝ) : ℂ)`. -/
theorem isSubordinate_of_isStarlikeOfOrder {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1)
    {f : ℂ → ℂ} (hf1 : IsNormalizedOneAnalytic f)
    (hstar : IsStarlikeOfOrder α (fun z ↦ z * f z)) :
    IsSubordinate f (fun z ↦ (1 - z) ^ (-(2 * (1 - α) : ℝ) : ℂ)) := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp
    (isSubordinate_partialTaylorSum_div_of_isStarlikeOfOrder hα hf1 hstar 0)
  refine isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ ?_⟩
  have hz_eq := heq hz; dsimp only [Function.comp_apply] at hz_eq ⊢
  rw [partialTaylorSum_zero, hf1.map_zero, one_div] at hz_eq
  rw [show f z = ((1 - ω z) ^ ((2 * (1 - α) : ℝ) : ℂ))⁻¹ by rw [← inv_inv (f z), hz_eq],
    ← cpow_neg]

/-- Boundary specialization at `α = 1 / 2`: if `f ∈ IsNormalizedOneAnalytic` and
`z ↦ z * f z` is starlike of order `1 / 2`, then `0 < (partialTaylorSum f n z / f z).re` and
`‖partialTaylorSum f n z / f z - 1‖ < 1` for all `n : ℕ` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_partialTaylorSum_div_pos_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf1 : IsNormalizedOneAnalytic f) (hstar : IsStarlikeOfOrder (1 / 2) (fun z ↦ z * f z))
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (partialTaylorSum f n z / f z).re ∧ ‖partialTaylorSum f n z / f z - 1‖ < 1 := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp
    (isSubordinate_partialTaylorSum_div_of_isStarlikeOfOrder ⟨le_rfl, by norm_num⟩ hf1 hstar n)
  have hz_eq := heq hz; dsimp only [Function.comp_apply] at hz_eq
  rw [show ((2 * (1 - (1 / 2 : ℝ)) : ℝ) : ℂ) = 1 by norm_num, cpow_one] at hz_eq
  rw [hz_eq]
  exact ⟨by simpa using one_add_mul_re_pos (B := -1) (by norm_num) (hω.mapsTo hz), by
    rw [show 1 - ω z - 1 = -ω z by ring, norm_neg]; exact mem_ball_zero_iff.mp (hω.mapsTo hz)⟩

/-- **Sharpness for `lam > 1`**: for every `lam > 1`, `(1 - z) ^ (-lam : ℂ)` is not self-stable
(the first Taylor partial sum `1 + lam * z` vanishes at `-lam⁻¹ ∈ Metric.ball (0 : ℂ) 1`). -/
theorem not_isStable_one_sub_cpow_neg_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ¬ IsStable (fun z ↦ (1 - z) ^ (-lam : ℂ)) := by
  intro hst
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp (hst.isNStableWith 1).isSubordinate
  let z₀ : ℂ := (-(lam⁻¹) : ℂ)
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp [z₀]
    rw [norm_neg, norm_real, Real.norm_of_nonneg (inv_pos.mpr (zero_lt_one.trans hlam)).le]
    exact inv_lt_one_of_one_lt₀ hlam
  have hP1 : partialTaylorSum (fun w ↦ (1 - w) ^ (-lam : ℂ)) 1 z₀ = 0 := by
    rw [partialTaylorSum_one_sub_cpow_neg_eq, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, binomCoeff_zero, binomCoeff_succ, binomCoeff_zero]
    dsimp [z₀]; push_cast; field_simp [ofReal_ne_zero.mpr (zero_lt_one.trans hlam).ne']; ring
  have hcontra := heq hz₀; dsimp only [Function.comp_apply] at hcontra
  rw [hP1, zero_div] at hcontra
  exact inv_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero_ball (hω.mapsTo hz₀))))
    hcontra.symm

/-- Negative sharpness witness for the `α ∈ [1/2, 1)` range: `f z = (1 - z) ^ (-2 : ℂ)` satisfies
`IsStarlikeOfOrder 0 (fun z ↦ z * f z)` yet is not self-stable. -/
theorem exists_isStarlikeOfOrder_not_isStable :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder 0 (fun z ↦ z * f z) ∧ ¬ IsStable f := by
  refine ⟨fun z ↦ (1 - z) ^ (-2 : ℂ), ?_, ?_⟩
  · have hk := isStarlikeOfOrder_ruscheweyhKernel (α := 0) zero_lt_one
    rw [show (2 : ℝ) * (1 - 0) = 2 by norm_num] at hk
    exact hk.congr fun z _ ↦ by simp [ruscheweyhKernel_apply]
  · simpa using not_isStable_one_sub_cpow_neg_of_one_lt (lam := 2) one_lt_two

end RuscheweyhSalinas

end PaperLib.Complex

end
