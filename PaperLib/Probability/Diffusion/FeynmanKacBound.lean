module

public import PaperLib.Probability.Diffusion.ErgodicAsympVariance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Moment Bounds for Stationary Reversible 1D Ergodic Diffusions

Proves under standard Lean axioms the sub-gamma exponential moment bound
(`ergodicDiffusionPathLaw_mgf_le`) for stationary additive functionals
$t \mapsto \int_0^t g(\omega_s)\,\mathrm{d}s$ of the canonical reversible Feller diffusion
`ergodicDiffusionPathLaw b σ` associated with any ergodic one-dimensional diffusion coefficient
pair `(b, σ)` (`IsErgodicDiffusionCoeff b σ`).

The proof avoids the unbounded spectral theorem and proceeds by an elementary discrete-time
Dirichlet-form Rayleigh-quotient method:
1. **Discrete Dirichlet form & zero-error discrete Poincaré**: for step size $h > 0$,
   $\mathcal{E}_h(u, v) := h^{-1} \langle u, v - P_h v \rangle_\pi$ satisfies
   $\|P_{h/2} w\|^2 \le C_P\,\mathcal{E}_h(w, w)$ for all $w \in \mathbf{1}^\perp$ with zero
   $O(h)$ error (from $\|P_{h/2} w\|^2 \le e^{-h/C_P}\|w\|^2$ and $1 + x \le e^x$).
2. **Discrete Poisson series & Riemann-sum variance bound**: for bounded measurable mean-zero $g$,
   $\phi_h := h \sum_{k=0}^\infty P_{k h} g$ solves $\phi_h - P_h \phi_h = h g$, and by
   monotonicity of $r \mapsto \langle g, P_r g \rangle_\pi$,
   $\mathcal{E}_h(P_{h/2} \phi_h, P_{h/2} \phi_h) = h \sum_{k=1}^\infty \langle g, P_{k h} g \rangle
   \le \frac{1}{2} \sigma^2(g)$.
3. **One-step symmetrized Feynman–Kac norm bound**: for $T_h := P_{h/2} M_{e^{\theta h g}} P_{h/2}$
   with $C_P M \theta < 1$, decomposing $f = \alpha \mathbf{1} + w$ ($w \perp \mathbf{1}$) and
   completing the square yields
   $\|T_h\| \le \exp\!\bigl(h \frac{\sigma^2(g)\theta^2}{2(1 - C_P M \theta)} +
   \frac{1}{2}(\theta h M)^2 e^{\theta h M}\bigr)$.
4. **Markov product, Riemann-sum limit & continuous-to-measurable extension**: iterating the
   Markov factorization gives $\mathbb{E}_\pi[\exp(\theta R_n)] = \langle \mathbf{1}, T_{t/n}^n
   \mathbf{1} \rangle \le \|T_{t/n}\|^n$; letting $n \to \infty$ gives the continuous-time MGF
   bound for continuous bounded $g$, and clamping $C_c(\mathbb{R})$ $L^2(\pi)$-approximations
   extends it to all bounded measurable mean-zero $g$.

## Main declarations

* `PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw_mgf_le`

## References

* C. Aeckerle-Willems and C. Strauch, *Concentration of scalar ergodic diffusions and some
  statistical implications*, Ann. Inst. Henri Poincaré Probab. Stat. 57 (2021), no. 4, 1857–1887.
* F. Gao, A. Guillin, and L. Wu, *Bernstein-type concentration inequalities for symmetric Markov
  processes*, Theory Probab. Appl. 58 (2014), no. 3, 358–382, Theorem 1.1.
* O. Loukianov, D. Loukianova, and S. Song, *Spectral gaps and exponential integrability of
  hitting times for diffusions*, Ann. Inst. Henri Poincaré Probab. Stat. 47 (2011), no. 3,
  679–698.

* `\label{sec:reversible-feynman-kac-mgf}`: module overview.
* `\label{lem:ergodic-mgf-bound}`: `ergodicDiffusionPathLaw_mgf_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary Real and Hilbert-Space Operator Inequalities -/

section ElementaryBounds

/-- Quadratic exponential upper bound `e^x ≤ 1 + x + (1/2) x^2 e^{|x|}` for all `x : ℝ`. -/
private lemma exp_le_one_add_add_half_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + (1 / 2 : ℝ) * x ^ 2 * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    let g : ℝ → ℝ := fun y ↦ Real.exp (-y) + y + (1 / 2 : ℝ) * y ^ 2 - 1
    have hg_deriv (y : ℝ) : HasDerivAt g (-Real.exp (-y) + 1 + y) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_id y).neg.exp
      have h2 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) y y := by
        refine ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
      exact (((h1.add (hasDerivAt_id y)).add h2).sub (hasDerivAt_const y 1)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun y ↦ (hg_deriv y).continuousAt).continuousOn
        (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
      rw [(hg_deriv y).deriv]
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      have hexp1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hg_nn (y : ℝ) (hy : 0 ≤ y) : 0 ≤ g y := by
      have h0 : g 0 = 0 := by dsimp [g]; norm_num
      linarith [hg_mono (le_refl 0) hy hy]
    let f : ℝ → ℝ := fun y ↦ 1 + y + (1 / 2 : ℝ) * y ^ 2 * Real.exp y - Real.exp y
    have hf_deriv (y : ℝ) : HasDerivAt f (Real.exp y * g y) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) y y := by
        refine ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
      have h3 := h2.mul (Real.hasDerivAt_exp y)
      refine ((h1.add h3).sub (Real.hasDerivAt_exp y)).congr_deriv ?_
      have he : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp [g]; nlinarith
    have hf_mono : MonotoneOn f (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun y ↦ (hf_deriv y).continuousAt).continuousOn
        (fun y _ ↦ (hf_deriv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
      rw [(hf_deriv y).deriv]
      exact mul_nonneg (Real.exp_pos y).le (hg_nn y (le_of_lt (by simpa [interior_Ici] using hy)))
    have hf0 : f 0 = 0 := by dsimp [f]; norm_num
    have hfx : 0 ≤ f x := by linarith [hf_mono (le_refl 0) hx hx]
    dsimp [f] at hfx; linarith
  · set y : ℝ := -x
    have hy : 0 ≤ y := neg_nonneg.mpr hx
    rw [abs_of_nonpos hx, show x = -y by simp [y], neg_sq, neg_neg]
    let k : ℝ → ℝ := fun z ↦ 1 - z + (1 / 2 : ℝ) * z ^ 2 - Real.exp (-z)
    have hk_deriv (z : ℝ) : HasDerivAt k (-1 + z + Real.exp (-z)) z := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) z := (hasDerivAt_id z).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) z z := by
        refine ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
      have h3 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-z)) z := by
        simpa using (hasDerivAt_id z).neg.exp
      exact ((h1.add h2).sub h3).congr_deriv (by ring)
    have hk_mono : MonotoneOn k (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun z ↦ (hk_deriv z).continuousAt).continuousOn
        (fun z _ ↦ (hk_deriv z).differentiableAt.differentiableWithinAt) fun z _ ↦ ?_
      rw [(hk_deriv z).deriv]
      linarith [Real.add_one_le_exp (-z)]
    have hk0 : k 0 = 0 := by dsimp [k]; norm_num
    have hky : 0 ≤ k y := by linarith [hk_mono (le_refl 0) hy hy]
    have hexp_ge : 1 ≤ Real.exp y := Real.one_le_exp hy
    have hmul : (1 / 2 : ℝ) * y ^ 2 ≤ (1 / 2 : ℝ) * y ^ 2 * Real.exp y :=
      le_mul_of_one_le_right (by positivity) hexp_ge
    dsimp [k, y] at hky hmul
    rw [neg_neg] at hky
    linarith

/-- Positive semidefinite symmetric quadratic form Cauchy–Schwarz inequality. -/
private lemma sq_inner_le_of_symm_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (B : H → H → ℝ)
    (hadd_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul_l : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x) (hnn : ∀ x, 0 ≤ B x x) (x y : H) :
    B x y ^ 2 ≤ B x x * B y y := by
  have hquad (t : ℝ) : 0 ≤ B x x + 2 * t * B x y + t ^ 2 * B y y := by
    have h1 := hnn (x + t • y)
    have hadd_r (u v w : H) : B u (v + w) = B u v + B u w := by
      rw [hsymm, hadd_l, hsymm v, hsymm w]
    have hsmul_r (c : ℝ) (u v : H) : B u (c • v) = c * B u v := by
      rw [hsymm, hsmul_l, hsymm v]
    rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_r, hsmul_l, hsymm y x] at h1
    linarith
  rcases eq_or_lt_of_le (hnn y) with hy0 | hy_pos
  · rw [← hy0] at hquad ⊢
    have hxy0 : B x y = 0 := by
      by_contra hne
      have h1 := hquad (-(B x x + 1) / (2 * B x y))
      have h2 : 2 * (-(B x x + 1) / (2 * B x y)) * B x y = -(B x x + 1) := by
        field_simp [hne]
      nlinarith
    rw [hxy0]; norm_num
  · have h1 := hquad (-B x y / B y y)
    have h2 : B x x + 2 * (-B x y / B y y) * B x y + (-B x y / B y y) ^ 2 * B y y =
        (B x x * B y y - B x y ^ 2) / B y y := by
      field_simp [hy_pos.ne']; ring
    rw [h2] at h1
    have h3 := mul_nonneg h1 hy_pos.le
    rw [div_mul_cancel₀ _ hy_pos.ne'] at h3
    linarith

/-- Norm bound for a positive semidefinite self-adjoint bounded operator from its Rayleigh
quotient. -/
private lemma norm_le_of_selfAdjoint_nonneg_rayleigh {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) {L : ℝ} (hL : 0 ≤ L)
    (hsymm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hnn : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hray : ∀ x, ⟪x, T x⟫_ℝ ≤ L * ‖x‖ ^ 2) (u : H) :
    ‖T u‖ ≤ L * ‖u‖ := by
  have hcs := sq_inner_le_of_symm_nonneg (fun x y ↦ ⟪x, T y⟫_ℝ)
    (fun x y z ↦ inner_add_left x y (T z))
    (fun c x y ↦ by rw [inner_smul_left]; simp)
    (fun x y ↦ by rw [← hsymm, real_inner_comm]) hnn (T u) u
  rw [real_inner_self_eq_norm_sq] at hcs
  have h1 : ⟪T u, T (T u)⟫_ℝ ≤ L * ‖T u‖ ^ 2 := hray (T u)
  have h2 : ⟪u, T u⟫_ℝ ≤ L * ‖u‖ ^ 2 := hray u
  have hpow : ‖T u‖ ^ 2 * ‖T u‖ ^ 2 ≤ (L * ‖u‖) ^ 2 * ‖T u‖ ^ 2 := by
    have hprod : ⟪T u, T (T u)⟫_ℝ * ⟪u, T u⟫_ℝ ≤ (L * ‖T u‖ ^ 2) * (L * ‖u‖ ^ 2) :=
      mul_le_mul h1 h2 (hnn u) (mul_nonneg hL (sq_nonneg _))
    linarith [show (‖T u‖ ^ 2) ^ 2 = ‖T u‖ ^ 2 * ‖T u‖ ^ 2 by ring,
      show (L * ‖T u‖ ^ 2) * (L * ‖u‖ ^ 2) = (L * ‖u‖) ^ 2 * ‖T u‖ ^ 2 by ring]
  rcases eq_or_lt_of_le (norm_nonneg (T u)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hL (norm_nonneg u)
  · have hsq : ‖T u‖ ^ 2 ≤ (L * ‖u‖) ^ 2 :=
      le_of_mul_le_mul_right hpow (sq_pos_of_pos hpos)
    exact le_of_sq_le_sq hsq (mul_nonneg hL (norm_nonneg u))

/-- Iterated operator norm bound for a positive semidefinite self-adjoint operator. -/
private lemma norm_iterate_le_of_selfAdjoint_nonneg_rayleigh {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) {L : ℝ} (hL : 0 ≤ L)
    (hsymm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hnn : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hray : ∀ x, ⟪x, T x⟫_ℝ ≤ L * ‖x‖ ^ 2) (n : ℕ) (u : H) :
    ‖T^[n] u‖ ≤ L ^ n * ‖u‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖T (T^[k] u)‖
        ≤ L * ‖T^[k] u‖ := norm_le_of_selfAdjoint_nonneg_rayleigh T hL hsymm hnn hray _
      _ ≤ L * (L ^ k * ‖u‖) := mul_le_mul_of_nonneg_left ih hL
      _ = L ^ (k + 1) * ‖u‖ := by rw [pow_succ']; ring

/-- Multiplication operator on `Lp ℝ 2 π` by a bounded measurable function `ψ`. -/
private def multL2Op (π : Measure ℝ) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {B : ℝ} (hB : 0 ≤ B)
    (hψ_bdd : ∀ x, |ψ x| ≤ B) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  let hmem (u : Lp ℝ 2 π) : MemLp (fun x ↦ ψ x * (u : ℝ → ℝ) x) 2 π :=
    ((Lp.memLp u).norm.const_mul B).mono'
      (hψ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _))
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp (fun x ↦ ψ x * (u : ℝ → ℝ) x)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(hmem (u + v)).coeFn_toLp, Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem u).toLp _),
          (hmem u).coeFn_toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    B fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      have h1 : eLpNorm (fun x ↦ ψ x * (u : ℝ → ℝ) x) 2 π ≤
          eLpNorm (fun x ↦ B * (u : ℝ → ℝ) x) 2 π :=
        eLpNorm_mono (hψ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB]
          exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)
      have h2 : (eLpNorm (fun x ↦ B * (u : ℝ → ℝ) x) 2 π).toReal = B * ‖u‖ := by
        have hsm := eLpNorm_const_smul B (u : ℝ → ℝ) (p := 2) (μ := π)
        rw [show (fun x ↦ B * (u : ℝ → ℝ) x) = B • (u : ℝ → ℝ) from rfl, hsm,
          ENNReal.toReal_mul, Real.eNorm_eq_ofReal hB, ENNReal.toReal_ofReal hB,
          Lp.norm_def]
      rw [← h2]
      exact ENNReal.toReal_mono ((Lp.memLp u).const_mul B).eLpNorm_lt_top.ne h1

private lemma coeFn_multL2Op (π : Measure ℝ) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {B : ℝ}
    (hB : 0 ≤ B) (hψ_bdd : ∀ x, |ψ x| ≤ B) (u : Lp ℝ 2 π) :
    (multL2Op π hψ_meas hB hψ_bdd u : ℝ → ℝ) =ᵐ[π] fun x ↦ ψ x * (u : ℝ → ℝ) x := by
  dsimp only [multL2Op, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma inner_multL2Op_symm (π : Measure ℝ) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {B : ℝ}
    (hB : 0 ≤ B) (hψ_bdd : ∀ x, |ψ x| ≤ B) (u v : Lp ℝ 2 π) :
    ⟪multL2Op π hψ_meas hB hψ_bdd u, v⟫_ℝ = ⟪u, multL2Op π hψ_meas hB hψ_bdd v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multL2Op π hψ_meas hB hψ_bdd u,
    coeFn_multL2Op π hψ_meas hB hψ_bdd v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial]; ring

private lemma inner_multL2Op_self_eq (π : Measure ℝ) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {B : ℝ}
    (hB : 0 ≤ B) (hψ_bdd : ∀ x, |ψ x| ≤ B) (u : Lp ℝ 2 π) :
    ⟪u, multL2Op π hψ_meas hB hψ_bdd u⟫_ℝ = ∫ x, ψ x * ((u : ℝ → ℝ) x) ^ 2 ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multL2Op π hψ_meas hB hψ_bdd u] with x hu
  rw [hu, RCLike.inner_apply, conj_trivial]; ring

end ElementaryBounds

/-! ### 2. Discrete Dirichlet Form and Exact Rayleigh Quotient Bound -/

section DiscreteRayleigh

/-- Discrete-time Dirichlet form `E_h(u, v) = h⁻¹ * ⟪u, v - P_h v⟫` on `Lp ℝ 2 π`. -/
private def discEnergy {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (h_step : ℝ)
    (u v : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) : ℝ :=
  h_step⁻¹ * ⟪u, v - ergodicDiffusionL2Op h h_step v⟫_ℝ

private lemma discEnergy_symm {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (h_step : ℝ)
    (u v : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    discEnergy h h_step u v = discEnergy h h_step v u := by
  dsimp only [discEnergy]
  rw [inner_sub_right, inner_sub_right, real_inner_comm u v,
    ← inner_ergodicDiffusionL2Op_symm h h_step u v,
    real_inner_comm (ergodicDiffusionL2Op h h_step u) v]

private lemma discEnergy_nonneg {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) {h_step : ℝ}
    (hh : 0 < h_step) (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    0 ≤ discEnergy h h_step u u := by
  dsimp only [discEnergy]
  refine mul_nonneg (inv_nonneg.mpr hh.le) ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq,
    inner_ergodicDiffusionL2Op_self_eq_norm_sq h hh.le]
  have h1 : ‖ergodicDiffusionL2Op h (h_step / 2) u‖ ≤ ‖u‖ := norm_ergodicDiffusionL2Op_le h _ u
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

private lemma discEnergy_cauchy_schwarz {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) {h_step : ℝ}
    (hh : 0 < h_step) (u v : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    |discEnergy h h_step u v| ≤
      Real.sqrt (discEnergy h h_step u u) * Real.sqrt (discEnergy h h_step v v) := by
  have hsq := sq_inner_le_of_symm_nonneg (discEnergy h h_step)
    (fun x y z ↦ by dsimp only [discEnergy]; rw [inner_add_left, mul_add])
    (fun c x y ↦ by dsimp only [discEnergy]; rw [inner_smul_left]; simp; ring)
    (discEnergy_symm h h_step) (discEnergy_nonneg h hh) u v
  rw [← Real.sqrt_mul (discEnergy_nonneg h hh u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Exact zero-error discrete Poincaré inequality: for `w ⊥ 1` and `h_step > 0`,
`‖P_{h_step / 2} w‖ ^ 2 ≤ C_P * discEnergy h h_step w w`. -/
private lemma discrete_poincare {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) {h_step : ℝ}
    (hh : 0 < h_step) {w : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hw : ⟪w, ergodicConstOne h⟫_ℝ = 0) :
    ‖ergodicDiffusionL2Op h (h_step / 2) w‖ ^ 2 ≤
      diffusionPoincareConst b (fun y ↦ σ y ^ 2) * discEnergy h h_step w w := by
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  have hdec := inner_ergodicDiffusionL2Op_le_exp h hh.le hw
  have hnn : 0 ≤ ⟪w, ergodicDiffusionL2Op h h_step w⟫_ℝ :=
    inner_ergodicDiffusionL2Op_self_nonneg h hh.le w
  have hexp_mul : Real.exp (h_step / C_P) * ⟪w, ergodicDiffusionL2Op h h_step w⟫_ℝ ≤ ‖w‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdec (Real.exp_pos (h_step / C_P)).le
    have h2 : Real.exp (h_step / C_P) * Real.exp (-h_step / C_P) = 1 := by
      rw [← Real.exp_add, show h_step / C_P + -h_step / C_P = 0 by ring, Real.exp_zero]
    linarith [show Real.exp (h_step / C_P) * (Real.exp (-h_step / C_P) * ‖w‖ ^ 2) = ‖w‖ ^ 2 by
      rw [← mul_assoc, h2, one_mul]]
  have hlin : (1 + h_step / C_P) * ⟪w, ergodicDiffusionL2Op h h_step w⟫_ℝ ≤ ‖w‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (h_step / C_P)]) hnn).trans
      hexp_mul
  have hdiff : (h_step / C_P) * ⟪w, ergodicDiffusionL2Op h h_step w⟫_ℝ ≤
      ⟪w, w - ergodicDiffusionL2Op h h_step w⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hCP_pos.le (inv_nonneg.mpr hh.le))
  rw [inner_ergodicDiffusionL2Op_self_eq_norm_sq h hh.le] at hmul
  dsimp only [discEnergy]
  have hsimp : C_P * h_step⁻¹ * (h_step / C_P * ‖ergodicDiffusionL2Op h (h_step / 2) w‖ ^ 2) =
      ‖ergodicDiffusionL2Op h (h_step / 2) w‖ ^ 2 := by
    field_simp [hCP_pos.ne', hh.ne']
  dsimp only [C_P] at hmul hsimp
  linarith

/-- Discrete Poisson solution and exact upper bound on its discrete Dirichlet energy by
`(1 / 2) * ergodicAsympVarSqLp h u`. -/
private lemma exists_discrete_poisson {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {h_step : ℝ} (hh : 0 < h_step)
    {u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hu : ⟪u, ergodicConstOne h⟫_ℝ = 0) :
    ∃ ψ : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)),
      (∀ w, ⟪u, ergodicDiffusionL2Op h (h_step / 2) w⟫_ℝ = discEnergy h h_step ψ w) ∧
      discEnergy h h_step ψ ψ ≤ (1 / 2 : ℝ) * ergodicAsympVarSqLp h u := by
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  let r : ℝ := Real.exp (-h_step / C_P)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hh) hCP_pos)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  let seq : ℕ → Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
    fun k ↦ ergodicDiffusionL2Op h ((k : ℝ) * h_step) u
  have hseq_summ : Summable seq := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_nn hr_lt).mul_right ‖u‖)
      fun k ↦ ?_
    have hk_nn : 0 ≤ (k : ℝ) * h_step := mul_nonneg (Nat.cast_nonneg k) hh.le
    have hdec := norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero h hk_nn hu
    have hpow : Real.exp (-((k : ℝ) * h_step) / C_P) = r ^ k := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp only [seq]
    rwa [show -((k : ℝ) * h_step) / diffusionPoincareConst b (fun y ↦ σ y ^ 2) =
      -((k : ℝ) * h_step) / C_P from rfl, hpow] at hdec
  let ϕ := h_step • ∑' k : ℕ, seq k
  have hϕ_eq : ϕ - ergodicDiffusionL2Op h h_step ϕ = h_step • u := by
    have hmap : ergodicDiffusionL2Op h h_step (∑' k : ℕ, seq k) = ∑' k : ℕ, seq (k + 1) := by
      rw [(ergodicDiffusionL2Op h h_step).map_tsum hseq_summ]
      congr 1; ext k
      dsimp only [seq]
      rw [← ergodicDiffusionL2Op_add h hh.le (mul_nonneg (Nat.cast_nonneg k) hh.le),
        show h_step + (k : ℝ) * h_step = ((k + 1 : ℕ) : ℝ) * h_step by push_cast; ring]
    have hshift : ∑' k : ℕ, seq k = u + ∑' k : ℕ, seq (k + 1) := by
      rw [hseq_summ.tsum_eq_zero_add]
      congr 1
      dsimp only [seq]; rw [Nat.cast_zero, zero_mul, ergodicDiffusionL2Op_zero]
    dsimp only [ϕ]
    rw [map_smul, hmap, ← smul_sub, hshift, add_sub_cancel_right]
  have hh2 : 0 ≤ h_step / 2 := div_nonneg hh.le zero_le_two
  refine ⟨ergodicDiffusionL2Op h (h_step / 2) ϕ, ?_, ?_⟩
  · intro w
    dsimp only [discEnergy]
    have hcomm : ergodicDiffusionL2Op h (h_step / 2) (ergodicDiffusionL2Op h h_step ϕ) =
        ergodicDiffusionL2Op h h_step (ergodicDiffusionL2Op h (h_step / 2) ϕ) := by
      rw [← ergodicDiffusionL2Op_add h hh2 hh.le,
        ← ergodicDiffusionL2Op_add h hh.le hh2, add_comm]
    have h1 : h_step • ⟪u, ergodicDiffusionL2Op h (h_step / 2) w⟫_ℝ =
        ⟪ergodicDiffusionL2Op h (h_step / 2) ϕ, w - ergodicDiffusionL2Op h h_step w⟫_ℝ := by
      rw [smul_eq_mul, ← real_inner_smul_left, ← hϕ_eq, inner_sub_left,
        ← inner_ergodicDiffusionL2Op_symm h (h_step / 2) ϕ w,
        ← inner_ergodicDiffusionL2Op_symm h (h_step / 2) (ergodicDiffusionL2Op h h_step ϕ) w,
        hcomm, inner_ergodicDiffusionL2Op_symm h h_step, inner_sub_right]
    rw [← h1, smul_eq_mul, inv_mul_cancel_left₀ hh.ne']
  · have he_eq : discEnergy h h_step (ergodicDiffusionL2Op h (h_step / 2) ϕ)
        (ergodicDiffusionL2Op h (h_step / 2) ϕ) =
        h_step * ∑' k : ℕ, ⟪u, ergodicDiffusionL2Op h (((k + 1 : ℕ) : ℝ) * h_step) u⟫_ℝ := by
      dsimp only [discEnergy]
      have hcomm : ergodicDiffusionL2Op h h_step (ergodicDiffusionL2Op h (h_step / 2) ϕ) =
          ergodicDiffusionL2Op h (h_step / 2) (ergodicDiffusionL2Op h h_step ϕ) := by
        rw [← ergodicDiffusionL2Op_add h hh.le hh2,
          ← ergodicDiffusionL2Op_add h hh2 hh.le, add_comm]
      rw [hcomm, ← map_sub, hϕ_eq, inner_ergodicDiffusionL2Op_symm h (h_step / 2),
        ← ergodicDiffusionL2Op_add h hh2 hh2, add_halves,
        map_smul, inner_smul_right, inv_mul_cancel_left₀ hh.ne']
      dsimp only [ϕ]
      rw [inner_smul_left]
      simp only [conj_trivial]
      congr 1
      let L := (innerSL ℝ (ergodicDiffusionL2Op h h_step u))
      have hL_eq : ⟪∑' k : ℕ, seq k, ergodicDiffusionL2Op h h_step u⟫_ℝ =
          L (∑' k : ℕ, seq k) := by
        dsimp [L]; exact real_inner_comm _ _
      rw [hL_eq, L.map_tsum hseq_summ]
      congr 1; ext k
      dsimp [L, seq]
      rw [real_inner_comm,
        inner_ergodicDiffusionL2Op_symm h ((k : ℝ) * h_step),
        ← ergodicDiffusionL2Op_add h (mul_nonneg (Nat.cast_nonneg k) hh.le) hh.le,
        show (k : ℝ) * h_step + h_step = ((k + 1 : ℕ) : ℝ) * h_step by push_cast; ring]
    rw [he_eq]
    let φ : ℝ → ℝ := fun t ↦ ⟪u, ergodicDiffusionL2Op h t u⟫_ℝ
    have hφ_anti := antitoneOn_inner_ergodicDiffusionL2Op h u
    have hφ_int := integrableOn_inner_ergodicDiffusionL2Op h hu
    have hterm_summ : Summable (fun k : ℕ ↦ h_step * φ (((k + 1 : ℕ) : ℝ) * h_step)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg hh.le (inner_ergodicDiffusionL2Op_self_nonneg h
          (mul_nonneg (Nat.cast_nonneg _) hh.le) u))
        (fun k ↦ ?_) ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (h_step * ‖u‖ ^ 2))
      have hk_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * h_step := mul_nonneg (Nat.cast_nonneg _) hh.le
      have h1 := inner_ergodicDiffusionL2Op_le_exp h hk_nn hu
      have h2 : Real.exp (-(((k + 1 : ℕ) : ℝ) * h_step) / C_P) ≤ r ^ k := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by
          have hdiff : -(((k + 1 : ℕ) : ℝ) * h_step) / C_P - (k : ℝ) * (-h_step / C_P) =
              -h_step / C_P := by push_cast; ring
          have hneg : -h_step / C_P < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hh) hCP_pos
          linarith)
      calc h_step * φ (((k + 1 : ℕ) : ℝ) * h_step)
          ≤ h_step * (Real.exp (-(((k + 1 : ℕ) : ℝ) * h_step) / C_P) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hh.le
        _ ≤ h_step * (r ^ k * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hh.le
        _ = h_step * ‖u‖ ^ 2 * r ^ k := by ring
    have hpart (N : ℕ) : ∑ k ∈ Finset.range N, h_step * φ (((k + 1 : ℕ) : ℝ) * h_step) ≤
        ∫ t in Ioi (0 : ℝ), φ t := by
      have hstep (k : ℕ) : h_step * φ (((k + 1 : ℕ) : ℝ) * h_step) ≤
          ∫ t in Ioc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step), φ t := by
        have hlen : ((k + 1 : ℕ) : ℝ) * h_step - (k : ℝ) * h_step = h_step := by push_cast; ring
        have hle : (k : ℝ) * h_step ≤ ((k + 1 : ℕ) : ℝ) * h_step := by linarith
        have hconst : h_step * φ (((k + 1 : ℕ) : ℝ) * h_step) =
            ∫ _ in Ioc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step),
              φ (((k + 1 : ℕ) : ℝ) * h_step) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, hlen, smul_eq_mul]
        rw [hconst]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hφ_int.mono_set fun t ht ↦ lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hh.le) ht.1)
          measurableSet_Ioc fun t ht ↦ ?_
        exact hφ_anti (le_of_lt (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hh.le) ht.1))
          (mul_nonneg (Nat.cast_nonneg _) hh.le) ht.2
      have hsum_eq : ∑ k ∈ Finset.range N,
          ∫ t in Ioc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step), φ t =
          ∫ t in Ioc (0 : ℝ) ((N : ℝ) * h_step), φ t := by
        induction N with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have hdisj : Disjoint (Ioc (0 : ℝ) ((m : ℝ) * h_step))
              (Ioc ((m : ℝ) * h_step) (((m + 1 : ℕ) : ℝ) * h_step)) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
          have hunion : Ioc (0 : ℝ) ((m : ℝ) * h_step) ∪
              Ioc ((m : ℝ) * h_step) (((m + 1 : ℕ) : ℝ) * h_step) =
              Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * h_step) :=
            Ioc_union_Ioc_eq_Ioc (mul_nonneg (Nat.cast_nonneg m) hh.le)
              (by push_cast; linarith)
          rw [← setIntegral_union hdisj measurableSet_Ioc
            (hφ_int.mono_set Ioc_subset_Ioi_self)
            (hφ_int.mono_set fun t ht ↦ lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg m) hh.le) ht.1),
            hunion]
      calc ∑ k ∈ Finset.range N, h_step * φ (((k + 1 : ℕ) : ℝ) * h_step)
          ≤ ∑ k ∈ Finset.range N,
              ∫ t in Ioc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step), φ t :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = ∫ t in Ioc (0 : ℝ) ((N : ℝ) * h_step), φ t := hsum_eq
        _ ≤ ∫ t in Ioi (0 : ℝ), φ t :=
            setIntegral_mono_set hφ_int
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  exact inner_ergodicDiffusionL2Op_self_nonneg h ht.le u)
              (Eventually.of_forall Ioc_subset_Ioi_self)
    have hlim : h_step * ∑' k : ℕ, φ (((k + 1 : ℕ) : ℝ) * h_step) ≤ ∫ t in Ioi (0 : ℝ), φ t := by
      rw [← tsum_mul_left]
      exact hterm_summ.tsum_le_of_sum_range_le hpart
    rw [ergodicAsympVarSqLp_eq]
    dsimp only [φ] at hlim
    linarith

/-- One-step symmetrized Feynman–Kac Rayleigh quotient bound for `P_{h/2} M_{e^{θ h g}} P_{h/2}`. -/
private lemma rayleigh_feynmanKac_step {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {h_step θ M : ℝ} (hh : 0 < h_step) (hθ : 0 ≤ θ) (hM0 : 0 ≤ M)
    (hθM : diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * θ < 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hmean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) :
    let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
    let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (θ * h_step * g x)
    let B : ℝ := Real.exp (θ * h_step * M)
    have hψ_meas : Measurable ψ := Real.continuous_exp.measurable.comp (hg_meas.const_mul _)
    have hψ_bdd : ∀ x, |ψ x| ≤ B := fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hg_bdd x)) (mul_nonneg hθ hh.le))
    let T := (ergodicDiffusionL2Op h (h_step / 2)).comp
      ((multL2Op π hψ_meas (Real.exp_pos _).le hψ_bdd).comp (ergodicDiffusionL2Op h (h_step / 2)))
    let L := Real.exp (h_step * (ergodicAsympVarSqLp h (hg_lp.toLp g) * θ ^ 2 /
        (2 * (1 - C_P * M * θ))) + (1 / 2 : ℝ) * (θ * h_step * M) ^ 2 * B)
    (∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) ∧
      (∀ x, 0 ≤ ⟪x, T x⟫_ℝ) ∧
      (∀ x, ⟪x, T x⟫_ℝ ≤ L * ‖x‖ ^ 2) := by
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (θ * h_step * g x)
  let B : ℝ := Real.exp (θ * h_step * M)
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have hψ_meas : Measurable ψ := Real.continuous_exp.measurable.comp (hg_meas.const_mul _)
  have hψ_bdd : ∀ x, |ψ x| ≤ B := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hg_bdd x)) (mul_nonneg hθ hh.le))
  let M_ψ := multL2Op π hψ_meas (Real.exp_pos _).le hψ_bdd
  let T := (ergodicDiffusionL2Op h (h_step / 2)).comp
    (M_ψ.comp (ergodicDiffusionL2Op h (h_step / 2)))
  let g_lp : Lp ℝ 2 π := hg_lp.toLp g
  have hg_orth : ⟪g_lp, ergodicConstOne h⟫_ℝ = 0 := by
    rw [L2.inner_def]
    calc ∫ x, ⟪(g_lp : ℝ → ℝ) x, (ergodicConstOne h : ℝ → ℝ) x⟫_ℝ ∂π
        = ∫ x, g x ∂π := by
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxg hx1
          rw [hxg, hx1, RCLike.inner_apply, conj_trivial, one_mul]
      _ = 0 := hmean
  obtain ⟨ϕ, hϕ_eq, hϕ_en⟩ := exists_discrete_poisson h hh hg_orth
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun f ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply]
    rw [inner_ergodicDiffusionL2Op_symm h (h_step / 2), inner_multL2Op_symm,
      inner_ergodicDiffusionL2Op_symm h (h_step / 2)]
  · simp only [ContinuousLinearMap.comp_apply]
    rw [← inner_ergodicDiffusionL2Op_symm h (h_step / 2), inner_multL2Op_self_eq]
    exact integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · let α : ℝ := ⟪f, ergodicConstOne h⟫_ℝ
    let w : Lp ℝ 2 π := f - α • ergodicConstOne h
    let u : Lp ℝ 2 π := ergodicDiffusionL2Op h (h_step / 2) w
    let v : Lp ℝ 2 π := ergodicDiffusionL2Op h (h_step / 2) f
    have h1_norm : ‖ergodicConstOne h‖ = 1 := norm_ergodicConstOne h
    have hw_orth : ⟪w, ergodicConstOne h⟫_ℝ = 0 := by
      dsimp only [w, α]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, h1_norm, one_pow,
        conj_trivial, mul_one, sub_self]
    have hf_split : f = α • ergodicConstOne h + w := by dsimp only [w]; abel
    have hv_split : v = α • ergodicConstOne h + u := by
      dsimp only [v, u]
      rw [hf_split, map_add, map_smul, ergodicDiffusionL2Op_ergodicConstOne]
    have hf_norm_sq : ‖f‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hf_split, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h1_norm, one_pow, real_inner_comm w (ergodicConstOne h),
        hw_orth]
      simp; ring
    have hu_orth : ⟪u, ergodicConstOne h⟫_ℝ = 0 := by
      dsimp only [u]
      rw [inner_ergodicDiffusionL2Op_symm, ergodicDiffusionL2Op_ergodicConstOne, hw_orth]
    have hv_norm_sq : ‖v‖ ^ 2 = α ^ 2 + ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hv_split, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h1_norm, one_pow, real_inner_comm u (ergodicConstOne h),
        hu_orth]
      simp; ring
    let ε_h : ℝ := (1 / 2 : ℝ) * (θ * h_step * M) ^ 2 * B
    have hε_nn : 0 ≤ ε_h := by dsimp [ε_h, B]; positivity
    have hpt (x : ℝ) : ψ x ≤ (1 + ε_h) + θ * h_step * g x := by
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (θ * h_step * g x)
      have habs : |θ * h_step * g x| ≤ θ * h_step * M := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hθ hh.le)]
        exact mul_le_mul_of_nonneg_left (hg_bdd x) (mul_nonneg hθ hh.le)
      have hsq : (θ * h_step * g x) ^ 2 ≤ (θ * h_step * M) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (mul_nonneg hθ hh.le) hM0)])
      have hmul : (1 / 2 : ℝ) * (θ * h_step * g x) ^ 2 * Real.exp |θ * h_step * g x| ≤ ε_h := by
        dsimp only [ε_h, B]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (Real.exp_le_exp.mpr habs) (Real.exp_pos _).le (by positivity)
      dsimp only [ψ]; linarith
    have hv_sq_int : Integrable (fun x ↦ ((v : ℝ → ℝ) x) ^ 2) π :=
      (Lp.memLp v).integrable_sq
    have hgv_int : Integrable (fun x ↦ g x * ((v : ℝ → ℝ) x) ^ 2) π :=
      (hv_sq_int.const_mul M).mono'
        (hg_meas.aestronglyMeasurable.mul hv_sq_int.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((v : ℝ → ℝ) x))]
          exact mul_le_mul_of_nonneg_right (hg_bdd x) (sq_nonneg _))
    have hray_step : ⟪f, T f⟫_ℝ ≤
        (1 + ε_h) * ‖v‖ ^ 2 + θ * h_step * ∫ x, g x * ((v : ℝ → ℝ) x) ^ 2 ∂π := by
      have hT : ⟪f, T f⟫_ℝ = ∫ x, ψ x * ((v : ℝ → ℝ) x) ^ 2 ∂π := by
        simp only [T, ContinuousLinearMap.comp_apply, v]
        rw [← inner_ergodicDiffusionL2Op_symm h (h_step / 2), inner_multL2Op_self_eq]
      rw [hT]
      have hψv_int : Integrable (fun x ↦ ψ x * ((v : ℝ → ℝ) x) ^ 2) π :=
        (hv_sq_int.const_mul B).mono'
          (hψ_meas.aestronglyMeasurable.mul hv_sq_int.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((v : ℝ → ℝ) x))]
            exact mul_le_mul_of_nonneg_right (hψ_bdd x) (sq_nonneg _))
      have hrhs_int : Integrable (fun x ↦
          (1 + ε_h) * ((v : ℝ → ℝ) x) ^ 2 + θ * h_step * (g x * ((v : ℝ → ℝ) x) ^ 2)) π :=
        (hv_sq_int.const_mul (1 + ε_h)).add (hgv_int.const_mul (θ * h_step))
      have hle := integral_mono hψv_int hrhs_int fun x ↦ by
        have := mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg ((v : ℝ → ℝ) x))
        linarith
      rw [integral_add (hv_sq_int.const_mul (1 + ε_h)) (hgv_int.const_mul (θ * h_step)),
        integral_const_mul, integral_const_mul] at hle
      have hv_norm : ∫ x, ((v : ℝ → ℝ) x) ^ 2 ∂π = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      rw [hv_norm] at hle
      exact hle
    have hv_ae : (v : ℝ → ℝ) =ᵐ[π] fun x ↦ α + (u : ℝ → ℝ) x := by
      rw [hv_split]
      filter_upwards [Lp.coeFn_add (α • ergodicConstOne h) u,
        Lp.coeFn_smul α (ergodicConstOne h), coeFn_ergodicConstOne h] with x ha hs h1
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hgu_int : Integrable (fun x ↦ g x * (u : ℝ → ℝ) x) π :=
      hg_lp.integrable_mul (Lp.memLp u)
    have hgu2_int : Integrable (fun x ↦ g x * ((u : ℝ → ℝ) x) ^ 2) π :=
      ((Lp.memLp u).integrable_sq.const_mul M).mono'
        (hg_meas.aestronglyMeasurable.mul (Lp.memLp u).integrable_sq.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((u : ℝ → ℝ) x))]
          exact mul_le_mul_of_nonneg_right (hg_bdd x) (sq_nonneg _))
    have hgv_expand : ∫ x, g x * ((v : ℝ → ℝ) x) ^ 2 ∂π =
        2 * α * ⟪g_lp, u⟫_ℝ + ∫ x, g x * ((u : ℝ → ℝ) x) ^ 2 ∂π := by
      have h1 : ∫ x, g x * ((v : ℝ → ℝ) x) ^ 2 ∂π =
          ∫ x, ((α ^ 2 * g x + 2 * α * (g x * (u : ℝ → ℝ) x)) +
            g x * ((u : ℝ → ℝ) x) ^ 2) ∂π := by
        refine integral_congr_ae ?_
        filter_upwards [hv_ae] with x hx
        rw [hx]; ring
      have hadd1 : Integrable (fun x ↦ α ^ 2 * g x + 2 * α * (g x * (u : ℝ → ℝ) x)) π :=
        ((hg_lp.integrable one_le_two).const_mul (α ^ 2)).add (hgu_int.const_mul (2 * α))
      rw [h1, integral_add hadd1 hgu2_int,
        integral_add ((hg_lp.integrable one_le_two).const_mul (α ^ 2))
          (hgu_int.const_mul (2 * α)),
        integral_const_mul, integral_const_mul, hmean, mul_zero, zero_add]
      congr 2
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_lp.coeFn_toLp] with x hxg
      rw [hxg, RCLike.inner_apply, conj_trivial, mul_comm]
    have hgu2_le : ∫ x, g x * ((u : ℝ → ℝ) x) ^ 2 ∂π ≤ M * ‖u‖ ^ 2 := by
      have hu_norm : ∫ x, ((u : ℝ → ℝ) x) ^ 2 ∂π = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, ← sq])
      rw [← hu_norm, ← integral_const_mul]
      exact integral_mono hgu2_int ((Lp.memLp u).integrable_sq.const_mul M) fun x ↦
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hg_bdd x)) (sq_nonneg _)
    let E_w := discEnergy h h_step w w
    let E_ϕ := discEnergy h h_step ϕ ϕ
    have hEw_nn : 0 ≤ E_w := discEnergy_nonneg h hh w
    have hEϕ_nn : 0 ≤ E_ϕ := discEnergy_nonneg h hh ϕ
    have hu_eq : ‖u‖ ^ 2 = ‖w‖ ^ 2 - h_step * E_w := by
      dsimp only [u, E_w, discEnergy]
      rw [← inner_ergodicDiffusionL2Op_self_eq_norm_sq h hh.le, inner_sub_right,
        real_inner_self_eq_norm_sq, mul_inv_cancel_left₀ hh.ne']
      ring
    have hu_poinc : ‖u‖ ^ 2 ≤ C_P * E_w := discrete_poincare h hh hw_orth
    have hgu_cs : 2 * α * ⟪g_lp, u⟫_ℝ ≤ 2 * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) := by
      have h1 : |2 * α * ⟪g_lp, u⟫_ℝ| = 2 * |α| * |⟪g_lp, u⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      calc 2 * α * ⟪g_lp, u⟫_ℝ
          ≤ |2 * α * ⟪g_lp, u⟫_ℝ| := le_abs_self _
        _ = 2 * |α| * |⟪g_lp, u⟫_ℝ| := h1
        _ ≤ 2 * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) := by
            rw [hϕ_eq w]
            exact mul_le_mul_of_nonneg_left (discEnergy_cauchy_schwarz h hh ϕ w) (by positivity)
    let γ : ℝ := 1 - C_P * M * θ
    have hγ_pos : 0 < γ := sub_pos.mpr hθM
    have hquad : 2 * θ * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) - γ * E_w ≤
        θ ^ 2 * α ^ 2 * E_ϕ / γ := by
      have hsq_nn : 0 ≤ (Real.sqrt γ * Real.sqrt E_w -
          θ * |α| * Real.sqrt E_ϕ / Real.sqrt γ) ^ 2 := sq_nonneg _
      have hγs_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
      have h1 : (Real.sqrt γ * Real.sqrt E_w) ^ 2 = γ * E_w := by
        rw [mul_pow, Real.sq_sqrt hγ_pos.le, Real.sq_sqrt hEw_nn]
      have h2 : (θ * |α| * Real.sqrt E_ϕ / Real.sqrt γ) ^ 2 = θ ^ 2 * α ^ 2 * E_ϕ / γ := by
        rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hEϕ_nn, Real.sq_sqrt hγ_pos.le]
      have h3 : 2 * (Real.sqrt γ * Real.sqrt E_w) * (θ * |α| * Real.sqrt E_ϕ / Real.sqrt γ) =
          2 * θ * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) := by
        field_simp [hγs_ne]
      linarith [sub_sq (Real.sqrt γ * Real.sqrt E_w) (θ * |α| * Real.sqrt E_ϕ / Real.sqrt γ)]
    have hα_le : α ^ 2 ≤ ‖f‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    have hquad2 : θ ^ 2 * α ^ 2 * E_ϕ / γ ≤
        (ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) * ‖f‖ ^ 2 := by
      have h1 : θ ^ 2 * α ^ 2 * E_ϕ ≤
          θ ^ 2 * ‖f‖ ^ 2 * ((1 / 2 : ℝ) * ergodicAsympVarSqLp h g_lp) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hα_le (sq_nonneg θ)) hϕ_en hEϕ_nn (by positivity)
      have h2 := div_le_div_of_nonneg_right h1 hγ_pos.le
      have h3 : θ ^ 2 * ‖f‖ ^ 2 * ((1 / 2 : ℝ) * ergodicAsympVarSqLp h g_lp) / γ =
          (ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) * ‖f‖ ^ 2 := by
        field_simp [hγ_pos.ne']
      linarith
    have hlin_bound : ⟪f, T f⟫_ℝ ≤
        (1 + (h_step * (ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) + ε_h)) * ‖f‖ ^ 2 := by
      have hv_norm2 : ‖v‖ ^ 2 = ‖f‖ ^ 2 - h_step * E_w := by linarith
      have hεE : 0 ≤ ε_h * (h_step * E_w) := by positivity
      have hgv_bd : ∫ x, g x * ((v : ℝ → ℝ) x) ^ 2 ∂π ≤
          2 * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) + M * C_P * E_w := by
        have hMC : M * ‖u‖ ^ 2 ≤ M * C_P * E_w := by
          have := mul_le_mul_of_nonneg_left hu_poinc hM0; linarith
        linarith
      have hθh : 0 ≤ θ * h_step := mul_nonneg hθ hh.le
      have hterm := mul_le_mul_of_nonneg_left hgv_bd hθh
      have hcomb : h_step * (2 * θ * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) - γ * E_w) ≤
          h_step * ((ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad.trans hquad2) hh.le
      have h1 : (1 + ε_h) * ‖v‖ ^ 2 ≤ (1 + ε_h) * ‖f‖ ^ 2 - h_step * E_w := by
        rw [hv_norm2]; linarith [hεE]
      have h2 : θ * h_step * (2 * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) + M * C_P * E_w) -
          h_step * E_w =
          h_step * (2 * θ * |α| * (Real.sqrt E_ϕ * Real.sqrt E_w) - γ * E_w) := by
        dsimp only [γ]; ring
      have h3 : (1 + ε_h) * ‖f‖ ^ 2 +
          h_step * ((ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) * ‖f‖ ^ 2) =
          (1 + (h_step * (ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) + ε_h)) * ‖f‖ ^ 2 := by
        ring
      linarith [hray_step, h1, hterm, h2, hcomb, h3]
    have hexp_ge : 1 + (h_step * (ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) + ε_h) ≤
        Real.exp (h_step * (ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) + ε_h) := by
      linarith [Real.add_one_le_exp
        (h_step * (ergodicAsympVarSqLp h g_lp * θ ^ 2 / (2 * γ)) + ε_h)]
    exact hlin_bound.trans (mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg ‖f‖))

end DiscreteRayleigh

/-! ### 3. Markov Product Identity and Continuous-Time MGF Bound -/

section MGFBound

/-- Discrete Markov product identity: for bounded nonnegative measurable `ψ`, `h_step > 0`, and
`n ≥ 1`, `∫ ω, ∏ k ∈ range n, ψ (ω (k * h_step)) ∂P_π = ⟪1, T^n 1⟫`. -/
private lemma integral_prod_stationary_eq_inner_iterate {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {h_step : ℝ} (hh : 0 < h_step) {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) {B : ℝ} (hB : 0 ≤ B) (hψ_bdd : ∀ x, |ψ x| ≤ B) (n : ℕ)
    (hn : 0 < n) :
    let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
    let T := (ergodicDiffusionL2Op h (h_step / 2)).comp
      ((multL2Op π hψ_meas hB hψ_bdd).comp (ergodicDiffusionL2Op h (h_step / 2)))
    ∫ ω, (∏ k ∈ Finset.range n, ψ (ω ((k : ℝ) * h_step).toNNReal))
        ∂stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ) =
      ⟪ergodicConstOne h, T^[n] (ergodicConstOne h)⟫_ℝ := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let P_π := stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P
  let M_ψ := multL2Op π hψ_meas hB hψ_bdd
  let T := (ergodicDiffusionL2Op h (h_step / 2)).comp
    (M_ψ.comp (ergodicDiffusionL2Op h (h_step / 2)))
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have hrev := isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hrev.isProbabilityMeasure_stationaryDiffusionPathLaw h
  let Φ : ℕ → C(ℝ≥0, ℝ) → ℝ :=
    fun m ω ↦ ∏ k ∈ Finset.range m, ψ (ω ((k : ℝ) * h_step).toNNReal)
  let Q : ℕ → ℝ → ℝ := fun m x ↦ ∫ ω, Φ m ω ∂P x
  have hΦ_meas (m : ℕ) : Measurable (Φ m) :=
    Finset.measurable_prod _ fun k _ ↦ hψ_meas.comp (continuous_eval_const _).measurable
  have hΦ_bdd (m : ℕ) (ω : C(ℝ≥0, ℝ)) : |Φ m ω| ≤ B ^ m := by
    dsimp only [Φ]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, abs_mul, pow_succ]
      exact mul_le_mul ih (hψ_bdd _) (abs_nonneg _) (pow_nonneg hB k)
  have hQ_meas (m : ℕ) : Measurable (Q m) := by
    have hm := measurable_integral_pathLaw hP.isMarkovPathLawFamily
      (α := Unit) (F := fun p ↦ Φ m p.2.2) ((hΦ_meas m).comp measurable_snd.snd)
    exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
  have hQ_bdd (m : ℕ) (x : ℝ) : |Q m x| ≤ B ^ m := by
    have := hP.isProbabilityMeasure x
    simpa [Q, Real.norm_eq_abs, probReal_univ, one_mul] using
      norm_integral_le_of_norm_le_const (μ := P x) (f := Φ m) (C := B ^ m)
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hΦ_bdd m ω))
  have hQ_lp (m : ℕ) : MemLp (Q m) 2 π :=
    MemLp.of_bound (hQ_meas m).aestronglyMeasurable (B ^ m)
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hQ_bdd m x))
  have hQ_one (x : ℝ) : Q 1 x = ψ x := by
    have := hP.isProbabilityMeasure x
    have h0 : Φ 1 =ᵐ[P x] fun _ ↦ ψ x := by
      filter_upwards [hP.isMarkovPathLawFamily.ae_eval_zero_eq x] with ω hω
      simp [Φ, hω]
    dsimp only [Q]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  have hQ_succ (m : ℕ) (x : ℝ) : Q (m + 1) x = ψ x * ∫ ω, Q m (ω h_step.toNNReal) ∂P x := by
    have hsplit (ω : C(ℝ≥0, ℝ)) :
        Φ (m + 1) ω = ψ (pathStop h_step.toNNReal ω 0) * Φ m (pathShift h_step.toNNReal ω) := by
      dsimp only [Φ]
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, zero_mul, Real.toNNReal_zero, pathStop_apply, zero_min]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [pathShift_apply]
      congr 2; ext
      simp only [NNReal.coe_add, Real.coe_toNNReal _ hh.le,
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg k) hh.le),
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg (k + 1)) hh.le)]
      push_cast; ring
    have hm := hP.isMarkovPathLawFamily.markov_integral h_step.toNNReal x
      (G := fun γ ↦ ψ (γ 0)) (H := Φ m)
      (hψ_meas.comp (continuous_eval_const 0).measurable) (hΦ_meas m)
      (fun γ ↦ hψ_bdd _) (fun γ ↦ hΦ_bdd m γ)
    have h0 : (fun ω : C(ℝ≥0, ℝ) ↦ ψ (pathStop h_step.toNNReal ω 0) *
        ∫ ω', Φ m ω' ∂P (ω h_step.toNNReal)) =ᵐ[P x]
        fun ω ↦ ψ x * Q m (ω h_step.toNNReal) := by
      filter_upwards [hP.isMarkovPathLawFamily.ae_eval_zero_eq x] with ω hω
      simp [Q, pathStop_apply, hω]
    dsimp only [Q]
    rw [show (∫ ω, Φ (m + 1) ω ∂P x) = ∫ ω, ψ (pathStop h_step.toNNReal ω 0) *
        Φ m (pathShift h_step.toNNReal ω) ∂P x from integral_congr_ae (.of_forall hsplit),
      hm, integral_congr_ae h0, integral_const_mul]
  have hh2 : 0 ≤ h_step / 2 := div_nonneg hh.le zero_le_two
  have hiter : ∀ m : ℕ, 0 < m →
      T^[m] (ergodicConstOne h) = ergodicDiffusionL2Op h (h_step / 2) ((hQ_lp m).toLp (Q m)) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    induction k with
    | zero =>
      rw [Function.iterate_one]
      dsimp only [T, ContinuousLinearMap.comp_apply]
      rw [ergodicDiffusionL2Op_ergodicConstOne]
      congr 1
      apply Lp.ext
      filter_upwards [coeFn_multL2Op π hψ_meas hB hψ_bdd (ergodicConstOne h),
        coeFn_ergodicConstOne h, (hQ_lp 1).coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, mul_one, h3, hQ_one]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.succ_pos j)]
      simp only [T, ContinuousLinearMap.comp_apply]
      rw [← ergodicDiffusionL2Op_add h hh2 hh2, add_halves]
      congr 1
      apply Lp.ext
      filter_upwards [coeFn_multL2Op π hψ_meas hB hψ_bdd
          (ergodicDiffusionL2Op h h_step ((hQ_lp (j + 1)).toLp (Q (j + 1)))),
        ergodicDiffusionL2Op_toLp_ae h hh.le (hQ_meas (j + 1)) (hQ_bdd (j + 1)) (hQ_lp (j + 1)),
        (hQ_lp (j + 2)).coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3, hQ_succ (j + 1) x]
  dsimp only
  change ∫ ω, Φ n ω ∂P_π = ⟪ergodicConstOne h, T^[n] (ergodicConstOne h)⟫_ℝ
  rw [hiter n hn, ← inner_ergodicDiffusionL2Op_symm h (h_step / 2),
    ergodicDiffusionL2Op_ergodicConstOne, L2.inner_def]
  have hrhs : ∫ x, ⟪(ergodicConstOne h : ℝ → ℝ) x, ((hQ_lp n).toLp (Q n) : ℝ → ℝ) x⟫_ℝ ∂π =
      ∫ x, Q n x ∂π := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ergodicConstOne h, (hQ_lp n).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
  rw [hrhs]
  have hΦ_int : Integrable (Φ n) P_π :=
    Integrable.of_bound (hΦ_meas n).aestronglyMeasurable (B ^ n)
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hΦ_bdd n ω))
  exact Measure.integral_bind hP.isMarkovPathLawFamily.measurable.aemeasurable hΦ_int

/-- Continuous-time exponential moment bound for continuous bounded mean-zero observables. -/
private lemma ergodicDiffusionPathLaw_mgf_le_continuous {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {g : ℝ → ℝ} {M : ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hmean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ)
    (hθM : diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * θ < 1) :
    ∫ ω, Real.exp (θ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal))
        ∂stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ) ≤
      Real.exp (t * ergodicAsympVarSqLp h (hg_lp.toLp g) * θ ^ 2 /
        (2 * (1 - diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * θ))) := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let P_π := stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hrev := isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hrev.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bdd 0)
  let R : ℕ → C(ℝ≥0, ℝ) → ℝ := fun n ω ↦
    (t / (n + 1 : ℕ)) * ∑ k ∈ Finset.range (n + 1),
      g (ω ((k : ℝ) * (t / (n + 1 : ℕ))).toNNReal)
  have hR_bdd (n : ℕ) (ω : C(ℝ≥0, ℝ)) : |R n ω| ≤ t * M := by
    dsimp only [R]
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [abs_mul, abs_of_pos (div_pos ht hn_pos)]
    calc (t / (n + 1 : ℕ)) * |∑ k ∈ Finset.range (n + 1),
            g (ω ((k : ℝ) * (t / (n + 1 : ℕ))).toNNReal)|
        ≤ (t / (n + 1 : ℕ)) * ∑ k ∈ Finset.range (n + 1),
            |g (ω ((k : ℝ) * (t / (n + 1 : ℕ))).toNNReal)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_pos ht hn_pos).le
      _ ≤ (t / (n + 1 : ℕ)) * ∑ _ ∈ Finset.range (n + 1), M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hg_bdd _) (div_pos ht hn_pos).le
      _ = t * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hR_lim (ω : C(ℝ≥0, ℝ)) :
      Tendsto (fun n ↦ R n ω) atTop (𝓝 (∫ s in (0 : ℝ)..t, g (ω s.toNNReal))) := by
    let f : ℝ → ℝ := fun s ↦ g (ω s.toNNReal)
    have hf_cont : Continuous f := hg_cont.comp (ω.continuous.comp continuous_real_toNNReal)
    have hf_uc : UniformContinuousOn f (Icc (0 : ℝ) t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / t) (div_pos hε ht)
    obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    set h_step : ℝ := t / (n + 1 : ℕ)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hh_pos : 0 < h_step := div_pos ht hn_pos
    have hh_lt : h_step < δ := by
      have h1 : t / δ < (n + 1 : ℕ) := by
        calc t / δ < (N : ℝ) := hN
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ < (n + 1 : ℕ) := by push_cast; linarith
      exact (div_lt_iff₀ hn_pos).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp h1; linarith)
    have hsplit : ∫ s in (0 : ℝ)..t, f s =
        ∑ k ∈ Finset.range (n + 1),
          ∫ s in ((k : ℝ) * h_step)..(((k + 1 : ℕ) : ℝ) * h_step), f s := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun k : ℕ ↦ (k : ℝ) * h_step) (f := f) (n := n + 1)
        fun k _ ↦ hf_cont.intervalIntegrable _ _
      rw [Nat.cast_zero, zero_mul, show ((n + 1 : ℕ) : ℝ) * h_step = t by
        dsimp [h_step]; field_simp [hn_pos.ne']] at hsum
      exact hsum.symm
    have hR_eq : R n ω = ∑ k ∈ Finset.range (n + 1),
        ∫ _ in ((k : ℝ) * h_step)..(((k + 1 : ℕ) : ℝ) * h_step), f ((k : ℝ) * h_step) := by
      dsimp only [R, h_step]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : ((k + 1 : ℕ) : ℝ) * (t / (n + 1 : ℕ)) - (k : ℝ) * (t / (n + 1 : ℕ)) =
          t / (n + 1 : ℕ) := by push_cast; ring
      rw [this]
    rw [Real.dist_eq, hR_eq, hsplit, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range (n + 1),
            ((∫ _ in ((k : ℝ) * h_step)..(((k + 1 : ℕ) : ℝ) * h_step), f ((k : ℝ) * h_step)) -
              ∫ s in ((k : ℝ) * h_step)..(((k + 1 : ℕ) : ℝ) * h_step), f s)|
        ≤ ∑ k ∈ Finset.range (n + 1),
            |(∫ _ in ((k : ℝ) * h_step)..(((k + 1 : ℕ) : ℝ) * h_step), f ((k : ℝ) * h_step)) -
              ∫ s in ((k : ℝ) * h_step)..(((k + 1 : ℕ) : ℝ) * h_step), f s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _ ∈ Finset.range (n + 1), h_step * (ε / t) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
            fun k hk ↦ ?_
          have hk_lt : k < n + 1 := Finset.mem_range.mp hk
          have hab : (k : ℝ) * h_step ≤ ((k + 1 : ℕ) : ℝ) * h_step := by push_cast; linarith
          rw [← intervalIntegral.integral_sub (intervalIntegrable_const)
            (hf_cont.intervalIntegrable _ _), intervalIntegral.integral_of_le hab]
          have hsub_le : ∀ s ∈ Icc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step),
              |f ((k : ℝ) * h_step) - f s| < ε / t := by
            intro s hs
            have hk_mem : (k : ℝ) * h_step ∈ Icc (0 : ℝ) t :=
              ⟨mul_nonneg (Nat.cast_nonneg k) hh_pos.le, by
                have hk_le : (k : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.mpr hk_lt.le
                calc (k : ℝ) * h_step ≤ ((n + 1 : ℕ) : ℝ) * h_step :=
                      mul_le_mul_of_nonneg_right hk_le hh_pos.le
                  _ = t := by dsimp [h_step]; field_simp [hn_pos.ne']⟩
            have hs_mem : s ∈ Icc (0 : ℝ) t :=
              ⟨(mul_nonneg (Nat.cast_nonneg k) hh_pos.le).trans hs.1,
                hs.2.trans (by
                  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.mpr hk_lt
                  calc ((k + 1 : ℕ) : ℝ) * h_step ≤ ((n + 1 : ℕ) : ℝ) * h_step :=
                        mul_le_mul_of_nonneg_right hk1_le hh_pos.le
                    _ = t := by dsimp [h_step]; field_simp [hn_pos.ne'])⟩
            have hdist : dist ((k : ℝ) * h_step) s < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
              have : ((k + 1 : ℕ) : ℝ) * h_step - (k : ℝ) * h_step = h_step := by push_cast; ring
              linarith [hs.2]
            simpa only [Real.dist_eq] using hδ _ hk_mem _ hs_mem hdist
          have hsup_lt : ∃ η < ε / t, ∀ s ∈ Icc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step),
              |f ((k : ℝ) * h_step) - f s| ≤ η := by
            obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
              (nonempty_Icc.mpr hab)
              ((continuous_const.sub hf_cont).abs).continuousOn
            exact ⟨|f ((k : ℝ) * h_step) - f s₀|, hsub_le s₀ hs₀, fun s hs ↦ hmax hs⟩
          obtain ⟨η, hη_lt, hη⟩ := hsup_lt
          calc |∫ s in Ioc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step),
                  (f ((k : ℝ) * h_step) - f s)|
              ≤ ∫ s in Ioc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step),
                  |f ((k : ℝ) * h_step) - f s| := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (f := fun s ↦ f ((k : ℝ) * h_step) - f s)
            _ ≤ ∫ _ in Ioc ((k : ℝ) * h_step) (((k + 1 : ℕ) : ℝ) * h_step), η :=
                setIntegral_mono_on
                  ((continuous_const.sub hf_cont).abs.continuousOn.integrableOn_Icc.mono_set
                    Ioc_subset_Icc_self)
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun s hs ↦ hη s (Ioc_subset_Icc_self hs)
            _ = h_step * η := by
                rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
                congr 1; push_cast; ring
            _ < h_step * (ε / t) := mul_lt_mul_of_pos_left hη_lt hh_pos
      _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [h_step]; field_simp [hn_pos.ne', ht.ne']
  have hlhs_lim : Tendsto (fun n ↦ ∫ ω, Real.exp (θ * R n ω) ∂P_π) atTop
      (𝓝 (∫ ω, Real.exp (θ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)) ∂P_π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (θ * t * M))
      (fun n ↦ (Real.continuous_exp.measurable.comp
        (((Finset.measurable_sum _ fun k _ ↦
          hg_cont.measurable.comp (continuous_eval_const _).measurable).const_mul _).const_mul _))
        |>.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ (Real.continuous_exp.tendsto _).comp ((hR_lim ω).const_mul θ))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hR_bdd n ω)) hθ
      linarith)
  let σ_sq := ergodicAsympVarSqLp h (hg_lp.toLp g)
  let L_seq : ℕ → ℝ := fun n ↦
    Real.exp (t * σ_sq * θ ^ 2 / (2 * (1 - C_P * M * θ)) +
      (n + 1 : ℕ) * ((1 / 2 : ℝ) * (θ * (t / (n + 1 : ℕ)) * M) ^ 2 *
        Real.exp (θ * (t / (n + 1 : ℕ)) * M)))
  have hstep_le (n : ℕ) : ∫ ω, Real.exp (θ * R n ω) ∂P_π ≤ L_seq n := by
    set h_step : ℝ := t / (n + 1 : ℕ)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hh_pos : 0 < h_step := div_pos ht hn_pos
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (θ * h_step * g x)
    let B : ℝ := Real.exp (θ * h_step * M)
    have hψ_meas : Measurable ψ :=
      Real.continuous_exp.measurable.comp (hg_cont.measurable.const_mul _)
    have hψ_bdd : ∀ x, |ψ x| ≤ B := fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg_bdd x)) (mul_nonneg hθ hh_pos.le))
    have hexp_prod (ω : C(ℝ≥0, ℝ)) :
        Real.exp (θ * R n ω) = ∏ k ∈ Finset.range (n + 1), ψ (ω ((k : ℝ) * h_step).toNNReal) := by
      dsimp only [R, ψ, h_step]
      rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [integral_congr_ae (.of_forall hexp_prod),
      integral_prod_stationary_eq_inner_iterate h hh_pos hψ_meas (Real.exp_pos _).le hψ_bdd
        (n + 1) (Nat.succ_pos n)]
    obtain ⟨hsymm, hnn, hray⟩ := rayleigh_feynmanKac_step h hh_pos hθ hM0 hθM hg_cont.measurable
      hg_bdd hg_lp hmean
    set L := Real.exp (h_step * (σ_sq * θ ^ 2 / (2 * (1 - C_P * M * θ))) +
      (1 / 2 : ℝ) * (θ * h_step * M) ^ 2 * B)
    have hnorm := norm_iterate_le_of_selfAdjoint_nonneg_rayleigh _ (Real.exp_pos _).le hsymm hnn
      hray (n + 1) (ergodicConstOne h)
    have h1_norm : ‖ergodicConstOne h‖ = 1 := norm_ergodicConstOne h
    rw [h1_norm] at hnorm
    calc ⟪ergodicConstOne h, _⟫_ℝ
        ≤ ‖ergodicConstOne h‖ * ‖_‖ := real_inner_le_norm _ _
      _ ≤ 1 * (L ^ (n + 1) * 1) := by
          rw [h1_norm]; exact mul_le_mul_of_nonneg_left hnorm zero_le_one
      _ = L_seq n := by
          rw [one_mul, mul_one]
          dsimp only [L, L_seq, h_step, B]
          rw [← Real.exp_nat_mul]
          congr 1
          have hnt : ((n + 1 : ℕ) : ℝ) * (t / (n + 1 : ℕ)) = t := by field_simp [hn_pos.ne']
          rw [mul_add, ← mul_assoc, hnt]
          ring
  have hL_lim : Tendsto L_seq atTop
      (𝓝 (Real.exp (t * σ_sq * θ ^ 2 / (2 * (1 - C_P * M * θ))))) := by
    have herr : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        ((1 / 2 : ℝ) * (θ * (t / (n + 1 : ℕ)) * M) ^ 2 *
          Real.exp (θ * (t / (n + 1 : ℕ)) * M))) atTop (𝓝 0) := by
      have hrew (n : ℕ) : ((n + 1 : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * (θ * (t / (n + 1 : ℕ)) * M) ^ 2 *
            Real.exp (θ * (t / (n + 1 : ℕ)) * M)) =
          ((1 / 2 : ℝ) * (θ * t * M) ^ 2 / ((n + 1 : ℕ) : ℝ)) *
            Real.exp (θ * t * M / ((n + 1 : ℕ) : ℝ)) := by
        have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'
        field_simp [hn_ne]
      simp_rw [hrew]
      have hcast : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (θ * t * M) ^ 2 / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hcast
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (θ * t * M / ((n + 1 : ℕ) : ℝ))) atTop
          (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop hcast)
      simpa only [zero_mul] using h1.mul h2
    have hsum := (tendsto_const_nhds (x := t * σ_sq * θ ^ 2 / (2 * (1 - C_P * M * θ)))).add herr
    have hexp := (Real.continuous_exp.tendsto _).comp hsum
    rw [add_zero] at hexp
    exact hexp
  exact le_of_tendsto_of_tendsto hlhs_lim hL_lim (.of_forall hstep_le)

/-- Exponential moment bound for arbitrary bounded measurable mean-zero observables under the
stationary path law of `ergodicDiffusionPathLaw b σ`. -/
theorem ergodicDiffusionPathLaw_mgf_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {g : ℝ → ℝ} {M : ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hmean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ)
    (hθM : diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * θ < 1) :
    ∫ ω, Real.exp (θ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal))
        ∂stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ) ≤
      Real.exp (t * ergodicAsympVarSqLp h (hg_lp.toLp g) * θ ^ 2 /
        (2 * (1 - diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * θ))) := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let P_π := stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have hrev := isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hrev.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  let u : Lp ℝ 2 π := hg_lp.toLp g
  have hu_orth : ⟪u, ergodicConstOne h⟫_ℝ = 0 := by
    rw [L2.inner_def]
    calc ∫ x, ⟪(u : ℝ → ℝ) x, (ergodicConstOne h : ℝ → ℝ) x⟫_ℝ ∂π
        = ∫ x, g x ∂π := by
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxg hx1
          rw [hxg, hx1, RCLike.inner_apply, conj_trivial, one_mul]
      _ = 0 := hmean
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      ∃ g' : ℝ → ℝ, Continuous g' ∧ (∀ x, |g' x| ≤ M + δ) ∧
        (∫ x, g' x ∂π = 0) ∧
        ∃ hg'_lp : MemLp g' 2 π, ‖u - hg'_lp.toLp g'‖ ≤ 2 * δ := by
    obtain ⟨f, _, hdist, hf_cont, hf_lp⟩ :=
      (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
        (ENNReal.ofReal_pos.mpr hδ).ne'
    let h_cl : ℝ → ℝ := fun x ↦ max (-M) (min M (f x))
    have hh_cont : Continuous h_cl :=
      continuous_const.max (continuous_const.min hf_cont)
    have hh_bdd (x : ℝ) : |h_cl x| ≤ M := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hh_lp : MemLp h_cl 2 π :=
      MemLp.of_bound hh_cont.aestronglyMeasurable M
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hh_bdd x))
    have hh_close (x : ℝ) : |g x - h_cl x| ≤ |g x - f x| := by
      have hgx := abs_le.mp (hg_bdd x)
      dsimp only [h_cl]
      rcases le_total (f x) (-M) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rcases le_total (f x) M with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
    have hh_norm : ‖u - hh_lp.toLp h_cl‖ ≤ δ := by
      have h1 : eLpNorm (fun x ↦ g x - h_cl x) 2 π ≤ eLpNorm (fun x ↦ g x - f x) 2 π :=
        eLpNorm_mono (hg_meas.aestronglyMeasurable.sub hh_cont.aestronglyMeasurable) fun x ↦ by
          simpa only [Real.norm_eq_abs] using hh_close x
      have h2 : eLpNorm (fun x ↦ g x - f x) 2 π = eLpNorm (⇑u - f) 2 π := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hg_lp.coeFn_toLp] with x hxg
        simp [u, hxg]
      have h3 : ‖u - hh_lp.toLp h_cl‖ = (eLpNorm (fun x ↦ g x - h_cl x) 2 π).toReal := by
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u (hh_lp.toLp h_cl), hg_lp.coeFn_toLp,
          hh_lp.coeFn_toLp] with x hs hxg hxh
        rw [hs, Pi.sub_apply, hxg, hxh]
      rw [h3]
      calc (eLpNorm (fun x ↦ g x - h_cl x) 2 π).toReal
          ≤ (ENNReal.ofReal δ).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top ((h1.trans_eq h2).trans hdist)
        _ = δ := ENNReal.toReal_ofReal hδ.le
    let m : ℝ := ∫ x, h_cl x ∂π
    have hm_le : |m| ≤ δ := by
      have hm_eq : m = ⟪hh_lp.toLp h_cl - u, ergodicConstOne h⟫_ℝ := by
        rw [inner_sub_left, hu_orth, sub_zero, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hh_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxh hx1
        rw [hxh, hx1, RCLike.inner_apply, conj_trivial, one_mul]
      rw [hm_eq, ← Real.norm_eq_abs]
      calc ‖⟪hh_lp.toLp h_cl - u, ergodicConstOne h⟫_ℝ‖
          ≤ ‖hh_lp.toLp h_cl - u‖ * ‖ergodicConstOne h‖ := norm_inner_le_norm _ _
        _ = ‖u - hh_lp.toLp h_cl‖ := by rw [norm_ergodicConstOne h, mul_one, norm_sub_rev]
        _ ≤ δ := hh_norm
    let g' : ℝ → ℝ := fun x ↦ h_cl x - m
    have hg'_lp : MemLp g' 2 π := hh_lp.sub (memLp_const m)
    refine ⟨g', hh_cont.sub continuous_const, fun x ↦ ?_, ?_, hg'_lp, ?_⟩
    · calc |h_cl x - m| ≤ |h_cl x| + |m| := abs_sub _ _
        _ ≤ M + δ := add_le_add (hh_bdd x) hm_le
    · rw [integral_sub (hh_lp.integrable one_le_two) (integrable_const m), integral_const,
        probReal_univ, one_smul, sub_self]
    · have hsub_eq : u - hg'_lp.toLp g' = (u - hh_lp.toLp h_cl) + m • ergodicConstOne h := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub u (hg'_lp.toLp g'), hg'_lp.coeFn_toLp,
          Lp.coeFn_add (u - hh_lp.toLp h_cl) (m • ergodicConstOne h),
          Lp.coeFn_sub u (hh_lp.toLp h_cl), hh_lp.coeFn_toLp,
          Lp.coeFn_smul m (ergodicConstOne h), coeFn_ergodicConstOne h]
          with x h1 h2 h3 h4 h5 h6 h7
        rw [h1, Pi.sub_apply, h2, h3, Pi.add_apply, h4, Pi.sub_apply, h5, h6, Pi.smul_apply,
          smul_eq_mul, h7, mul_one]; dsimp [g']; ring
      rw [hsub_eq]
      calc ‖(u - hh_lp.toLp h_cl) + m • ergodicConstOne h‖
          ≤ ‖u - hh_lp.toLp h_cl‖ + ‖m • ergodicConstOne h‖ := norm_add_le _ _
        _ = ‖u - hh_lp.toLp h_cl‖ + |m| := by
            rw [norm_smul, Real.norm_eq_abs, norm_ergodicConstOne h, mul_one]
        _ ≤ 2 * δ := by linarith
  have hbound_of_δ (δ : ℝ) (hδ : 0 < δ) (hδ_small : C_P * (M + δ) * θ < 1) :
      ∫ ω, Real.exp (θ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)) ∂P_π ≤
        Real.exp (t * (ergodicAsympVarSqLp h u +
          2 * C_P * (2 * ‖u‖ + 2 * δ) * (2 * δ)) * θ ^ 2 /
          (2 * (1 - C_P * (M + δ) * θ))) +
          θ * Real.exp (θ * t * (M + δ)) * t * (2 * δ) := by
    obtain ⟨g', hg'_cont, hg'_bdd, hg'_mean, hg'_lp, hdist⟩ := happrox δ hδ
    have hcont_mgf := ergodicDiffusionPathLaw_mgf_le_continuous h hg'_cont hg'_bdd hg'_lp hg'_mean
      ht hθ hδ_small
    let u' : Lp ℝ 2 π := hg'_lp.toLp g'
    have hu'_orth : ⟪u', ergodicConstOne h⟫_ℝ = 0 := by
      rw [L2.inner_def]
      calc ∫ x, ⟪(u' : ℝ → ℝ) x, (ergodicConstOne h : ℝ → ℝ) x⟫_ℝ ∂π
          = ∫ x, g' x ∂π := by
            refine integral_congr_ae ?_
            filter_upwards [hg'_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxg hx1
            rw [hxg, hx1, RCLike.inner_apply, conj_trivial, one_mul]
        _ = 0 := hg'_mean
    have hσ_le : ergodicAsympVarSqLp h u' ≤
        ergodicAsympVarSqLp h u + 2 * C_P * (2 * ‖u‖ + 2 * δ) * (2 * δ) := by
      have hlip := abs_ergodicAsympVarSqLp_sub_le h hu'_orth hu_orth
      have hu'_norm : ‖u'‖ ≤ ‖u‖ + 2 * δ := by
        rw [show u' = u - (u - u') by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have h1 : 2 * C_P * (‖u'‖ + ‖u‖) * ‖u' - u‖ ≤ 2 * C_P * (2 * ‖u‖ + 2 * δ) * (2 * δ) := by
        rw [norm_sub_rev]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          hdist (norm_nonneg _) (by positivity)
      linarith [(abs_le.mp hlip).2]
    let μt := volume.restrict (Ioc (0 : ℝ) t)
    have hμt : μt.real univ = t := by
      simp [μt, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal ht.le]
    let S : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)
    let S' : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..t, g' (ω s.toNNReal)
    have hjoint (f : ℝ → ℝ) (hf : Measurable f) :
        Measurable (Function.uncurry fun (s : ℝ) (ω : C(ℝ≥0, ℝ)) ↦ f (ω s.toNNReal)) :=
      hf.comp ((continuous_eval.comp (continuous_snd.prodMk
        (continuous_real_toNNReal.comp continuous_fst))).measurable)
    have hS_meas : Measurable S := by
      have h1 : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s, g (ω s.toNNReal) ∂μt) :=
        (hjoint g hg_meas).stronglyMeasurable.integral_prod_left.measurable
      have hEq : S = fun ω : C(ℝ≥0, ℝ) ↦ ∫ s, g (ω s.toNNReal) ∂μt :=
        funext fun ω ↦ intervalIntegral.integral_of_le ht.le
      rwa [hEq]
    have hS'_meas : Measurable S' := by
      have h1 : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s, g' (ω s.toNNReal) ∂μt) :=
        (hjoint g' hg'_cont.measurable).stronglyMeasurable.integral_prod_left.measurable
      have hEq : S' = fun ω : C(ℝ≥0, ℝ) ↦ ∫ s, g' (ω s.toNNReal) ∂μt :=
        funext fun ω ↦ intervalIntegral.integral_of_le ht.le
      rwa [hEq]
    have hS_bdd (ω : C(ℝ≥0, ℝ)) : |S ω| ≤ t * (M + δ) := by
      rw [show S ω = ∫ s, g (ω s.toNNReal) ∂μt from
        intervalIntegral.integral_of_le ht.le, ← Real.norm_eq_abs]
      simpa only [hμt, mul_comm] using
        norm_integral_le_of_norm_le_const (μ := μt)
          (f := fun s ↦ g (ω s.toNNReal)) (C := M + δ)
          (.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le ((hg_bdd _).trans (by linarith)))
    have hS'_bdd (ω : C(ℝ≥0, ℝ)) : |S' ω| ≤ t * (M + δ) := by
      rw [show S' ω = ∫ s, g' (ω s.toNNReal) ∂μt from
        intervalIntegral.integral_of_le ht.le, ← Real.norm_eq_abs]
      simpa only [hμt, mul_comm] using
        norm_integral_le_of_norm_le_const (μ := μt)
          (f := fun s ↦ g' (ω s.toNNReal)) (C := M + δ)
          (.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hg'_bdd _))
    have hdiff_exp (ω : C(ℝ≥0, ℝ)) :
        Real.exp (θ * S ω) - Real.exp (θ * S' ω) ≤
          θ * Real.exp (θ * t * (M + δ)) * |S ω - S' ω| := by
      let a := θ * S ω
      let b' := θ * S' ω
      have ha : a ≤ θ * t * (M + δ) := by
        have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS_bdd ω)) hθ; linarith
      have hb' : b' ≤ θ * t * (M + δ) := by
        have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS'_bdd ω)) hθ; linarith
      rcases le_total a b' with hab | hba
      · linarith [Real.exp_le_exp.mpr hab,
          mul_nonneg (mul_nonneg hθ (Real.exp_pos (θ * t * (M + δ))).le)
            (abs_nonneg (S ω - S' ω))]
      · have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Icc b' a)
          (C := Real.exp (θ * t * (M + δ))) (fun _ _ ↦ Real.differentiableAt_exp)
          (fun x hx ↦ by
            rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (hx.2.trans ha))
          (convex_Icc b' a) (left_mem_Icc.mpr hba) (right_mem_Icc.mpr hba)
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
          show a - b' = θ * (S ω - S' ω) by ring, abs_mul, abs_of_nonneg hθ] at hmv
        linarith
    have hL1_diff : ∫ ω, |S ω - S' ω| ∂P_π ≤ t * (2 * δ) := by
      have hω_le (ω : C(ℝ≥0, ℝ)) : |S ω - S' ω| ≤
          ∫ s in Ioc (0 : ℝ) t, |g (ω s.toNNReal) - g' (ω s.toNNReal)| := by
        have hi1 : IntegrableOn (fun s ↦ g (ω s.toNNReal)) (Ioc (0 : ℝ) t) volume :=
          Integrable.of_bound
            ((hg_meas.comp (ω.continuous.comp continuous_real_toNNReal).measurable)
              |>.aestronglyMeasurable) (M + δ)
            (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le ((hg_bdd _).trans (by linarith)))
        have hi2 : IntegrableOn (fun s ↦ g' (ω s.toNNReal)) (Ioc (0 : ℝ) t) volume :=
          Integrable.of_bound
            ((hg'_cont.measurable.comp (ω.continuous.comp continuous_real_toNNReal).measurable)
              |>.aestronglyMeasurable) (M + δ)
            (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hg'_bdd _))
        rw [show S ω - S' ω = ∫ s in Ioc (0 : ℝ) t, (g (ω s.toNNReal) - g' (ω s.toNNReal)) by
          dsimp [S, S']
          rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
            ← integral_sub hi1 hi2]]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun s : ℝ ↦ g (ω s.toNNReal) - g' (ω s.toNNReal))
      have hprod_int : Integrable (Function.uncurry fun (s : ℝ) (ω : C(ℝ≥0, ℝ)) ↦
          |g (ω s.toNNReal) - g' (ω s.toNNReal)|) (μt.prod P_π) :=
        Integrable.of_bound
          ((continuous_abs.measurable.comp
            ((hjoint g hg_meas).sub (hjoint g' hg'_cont.measurable))).aestronglyMeasurable)
          (2 * (M + δ)) (.of_forall fun p ↦ by
            rw [Function.uncurry, Real.norm_eq_abs, abs_abs]
            calc |g (p.2 p.1.toNNReal) - g' (p.2 p.1.toNNReal)|
                ≤ |g (p.2 p.1.toNNReal)| + |g' (p.2 p.1.toNNReal)| := abs_sub _ _
              _ ≤ 2 * (M + δ) := by
                  linarith [hg_bdd (p.2 p.1.toNNReal), hg'_bdd (p.2 p.1.toNNReal)])
      have hSdiff_int : Integrable (fun ω ↦ |S ω - S' ω|) P_π :=
        Integrable.of_bound
          (continuous_abs.measurable.comp (hS_meas.sub hS'_meas)).aestronglyMeasurable
          (2 * (t * (M + δ)))
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (abs_sub _ _).trans (by linarith [hS_bdd ω, hS'_bdd ω]))
      calc ∫ ω, |S ω - S' ω| ∂P_π
          ≤ ∫ ω, (∫ s in Ioc (0 : ℝ) t, |g (ω s.toNNReal) - g' (ω s.toNNReal)|) ∂P_π :=
            integral_mono hSdiff_int hprod_int.integral_prod_right hω_le
        _ = ∫ s in Ioc (0 : ℝ) t, (∫ ω, |g (ω s.toNNReal) - g' (ω s.toNNReal)| ∂P_π) :=
            (integral_integral_swap hprod_int).symm
        _ = ∫ _ in Ioc (0 : ℝ) t, ∫ x, |g x - g' x| ∂π := by
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            have heval :=
              hrev.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure s.toNNReal
            dsimp only [π, P_π, P]
            rw [← heval]
            exact (integral_map (continuous_eval_const _).measurable.aemeasurable
              (f := fun x ↦ |g x - g' x|)
              (continuous_abs.measurable.comp
                (hg_meas.sub hg'_cont.measurable)).aestronglyMeasurable).symm
        _ = t * ∫ x, |g x - g' x| ∂π := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul]
        _ ≤ t * ‖u - u'‖ := by
            refine mul_le_mul_of_nonneg_left ?_ ht.le
            have hcs : ∫ x, |g x - g' x| ∂π ≤ ‖u - u'‖ := by
              have h1 : ∫ x, |g x - g' x| ∂π = ∫ x, |(u - u' : Lp ℝ 2 π) x| ∂π := by
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_sub u u', hg_lp.coeFn_toLp, hg'_lp.coeFn_toLp]
                  with x hs hxg hxg'
                rw [hs, Pi.sub_apply, hxg, hxg']
              rw [h1]
              have hmem2 : MemLp (fun x ↦ |(u - u' : Lp ℝ 2 π) x|) (ENNReal.ofReal 2) π := by
                simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using (Lp.memLp (u - u')).norm
              have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
                (Real.HolderConjugate.two_two)
                (.of_forall fun x ↦ abs_nonneg ((u - u' : Lp ℝ 2 π) x))
                (.of_forall fun _ ↦ zero_le_one)
                hmem2 (memLp_const (1 : ℝ))
              simp only [mul_one, integral_const, probReal_univ, smul_eq_mul,
                Real.one_rpow, mul_one] at hholder
              have hnorm_eq : (∫ x, |(u - u' : Lp ℝ 2 π) x| ^ (2 : ℝ) ∂π) ^ (1 / 2 : ℝ) =
                  ‖u - u'‖ := by
                have h2 : ∫ x, |(u - u' : Lp ℝ 2 π) x| ^ (2 : ℝ) ∂π = ‖u - u'‖ ^ 2 := by
                  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
                  refine integral_congr_ae (.of_forall fun x ↦ ?_)
                  dsimp only
                  rw [Real.rpow_two, sq_abs, RCLike.inner_apply, conj_trivial, sq]
                rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
              simpa only [Real.norm_eq_abs, hnorm_eq] using hholder
            exact hcs
        _ ≤ t * (2 * δ) := mul_le_mul_of_nonneg_left hdist ht.le
    have hint_S : Integrable (fun ω ↦ Real.exp (θ * S ω)) P_π :=
      Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.const_mul θ)
        |>.aestronglyMeasurable) (Real.exp (θ * t * (M + δ)))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS_bdd ω)) hθ; linarith))
    have hint_S' : Integrable (fun ω ↦ Real.exp (θ * S' ω)) P_π :=
      Integrable.of_bound (Real.continuous_exp.measurable.comp (hS'_meas.const_mul θ)
        |>.aestronglyMeasurable) (Real.exp (θ * t * (M + δ)))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS'_bdd ω)) hθ; linarith))
    have hSdiff_int : Integrable (fun ω ↦ |S ω - S' ω|) P_π :=
      Integrable.of_bound
        (continuous_abs.measurable.comp (hS_meas.sub hS'_meas)).aestronglyMeasurable
        (2 * (t * (M + δ)))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith [hS_bdd ω, hS'_bdd ω]))
    have hdiff_int : ∫ ω, Real.exp (θ * S ω) ∂P_π - ∫ ω, Real.exp (θ * S' ω) ∂P_π ≤
        θ * Real.exp (θ * t * (M + δ)) * t * (2 * δ) := by
      rw [← integral_sub hint_S hint_S']
      calc ∫ ω, (Real.exp (θ * S ω) - Real.exp (θ * S' ω)) ∂P_π
          ≤ ∫ ω, θ * Real.exp (θ * t * (M + δ)) * |S ω - S' ω| ∂P_π :=
            integral_mono (hint_S.sub hint_S') (hSdiff_int.const_mul _) hdiff_exp
        _ = θ * Real.exp (θ * t * (M + δ)) * ∫ ω, |S ω - S' ω| ∂P_π := integral_const_mul _ _
        _ ≤ θ * Real.exp (θ * t * (M + δ)) * (t * (2 * δ)) :=
            mul_le_mul_of_nonneg_left hL1_diff (by positivity)
        _ = θ * Real.exp (θ * t * (M + δ)) * t * (2 * δ) := by ring
    have hexp_mono : Real.exp (t * ergodicAsympVarSqLp h u' * θ ^ 2 /
          (2 * (1 - C_P * (M + δ) * θ))) ≤
        Real.exp (t * (ergodicAsympVarSqLp h u +
          2 * C_P * (2 * ‖u‖ + 2 * δ) * (2 * δ)) * θ ^ 2 /
          (2 * (1 - C_P * (M + δ) * θ))) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by linarith))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le ht.le) (sq_nonneg θ)
    linarith [hcont_mgf, hexp_mono, hdiff_int]
  have hlim_rhs : Tendsto (fun δ : ℝ ↦
      Real.exp (t * (ergodicAsympVarSqLp h u +
        2 * C_P * (2 * ‖u‖ + 2 * δ) * (2 * δ)) * θ ^ 2 /
        (2 * (1 - C_P * (M + δ) * θ))) +
        θ * Real.exp (θ * t * (M + δ)) * t * (2 * δ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (t * ergodicAsympVarSqLp h u * θ ^ 2 / (2 * (1 - C_P * M * θ))))) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦
        Real.exp (t * (ergodicAsympVarSqLp h u +
          2 * C_P * (2 * ‖u‖ + 2 * δ) * (2 * δ)) * θ ^ 2 /
          (2 * (1 - C_P * (M + δ) * θ))) +
          θ * Real.exp (θ * t * (M + δ)) * t * (2 * δ)) 0 := by
      have hden_ne : 2 * (1 - C_P * (M + 0) * θ) ≠ 0 := by linarith
      fun_prop (disch := assumption)
    simpa only [add_zero, mul_zero, zero_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim_rhs ?_
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ C_P * (M + δ) * θ < 1 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    have hcont : ContinuousAt (fun δ : ℝ ↦ C_P * (M + δ) * θ) 0 := by fun_prop
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by simpa using hθM))
  filter_upwards [hev] with δ ⟨hδ, hδ_small⟩
  exact hbound_of_δ δ hδ hδ_small

end MGFBound

end PaperLib.ProbabilityTheory
