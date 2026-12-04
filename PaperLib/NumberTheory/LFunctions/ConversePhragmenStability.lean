module

public import PaperLib.NumberTheory.LFunctions.Product
public import PaperLib.NumberTheory.LFunctions.TwistedConductorInequality
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder

/-!
# Phragmén–Lindelöf Vertical-Strip Boundedness and All-Rank Converse Stability

This module proves complex-analytic vertical-strip polynomial boundedness for completed twisted
$L$-functions $\Lambda(s, \pi \times \tau)$ across arbitrary ranks $n \ge 2$ and twist ranks
$1 \le k \le n - 1$, together with the analytic stability properties underlying the all-rank
$\mathrm{GL}_n$ converse and functorial-lift theorems:

1. **Phragmén–Lindelöf polynomial vertical-strip maximum principle**: using Gaussian vertical
   damping $F(w) = \Lambda(w)\exp((w - i t_0)^2)$ and `PhragmenLindelof.vertical_strip`, polynomial
   bounds $M(3 + \lvert t \rvert)^\kappa$ on $\mathrm{Re}(w) = a, b$ extend across the closed
   strip $a \le \mathrm{Re}(s) \le b$ under either sharp sub-double-exponential growth
   $c < \pi / (b - a)$ or arbitrary finite-order growth $\exp(B \lVert w \rVert^\rho)$.
2. **Uniform vertical-strip bounds for $S$-unramified $\mathrm{GL}_n \times \mathrm{GL}_k$ twists**:
   combining absolute Euler/Dirichlet convergence on $\mathrm{Re}(s) = 1 + \delta$
   ($\delta > 0$), the functional equation $\Lambda(s) = \varepsilon \widetilde{\Lambda}(1 - s)$
   with $\lVert \varepsilon \rVert = 1$, contragredient reflection symmetry, and the
   Bushnell–Henniart–Iwaniec–Sarnak conductor inequality yields uniform polynomial strip bounds
   across all twist ranks $1 \le k \le n - 1$.
3. **Analytic stability closures**: preservation of vertical-strip polynomial temperedness under
   finite-place local Euler polynomial modifications and nonvanishing local Euler factor divisions,
   isobaric direct-sum products $\tau_1 \boxplus \tau_2$ (including `AnalyticLFunctionData`
   products), vertical-line integrability against rapidly decaying test kernels, and uniform
   forward-Mellin strip bounds.
4. **Higher-rank ground realizations and sharpness counterexamples**: explicit self-dual rank-$2$
   and rank-$(3, 2)$ realizations, the critical-rate entire counterexample
   $g(s) = \exp(\exp(-i\pi(s - 1/2)))$ bounded by $1$ on $\mathrm{Re}(s) = 0, 1$ yet
   double-exponentially unbounded on $\mathrm{Re}(s) = 1/2$, and divergence of prime-to-$S$
   conductor-normalized twists when $S$-unramifiedness is dropped.

## References

* C. J. Bushnell and G. Henniart (1997), *An upper bound on conductors for pairs*,
  J. Number Theory **65**, 183–196.
* H. Iwaniec and P. Sarnak (2000), *Perspectives on the analytic theory of L-functions*,
  Geom. Funct. Anal. Special Vol. GAFA 2000, 705–741.
* J. W. Cogdell, H. H. Kim, and M. R. Murty (2004), *Lectures on Automorphic L-Functions*,
  Fields Inst. Monogr. **20**, Amer. Math. Soc.
-/

@[expose] public section

open Complex Set Filter Asymptotics Bornology MeasureTheory Finset BigOperators
open scoped Topology

namespace NumberTheory.LFunctions

private lemma diffContOnCl_mul {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f U) (hg : DiffContOnCl ℂ g U) :
    DiffContOnCl ℂ (fun z ↦ f z * g z) U :=
  ⟨hf.differentiableOn.mul hg.differentiableOn, hf.continuousOn.mul hg.continuousOn⟩

/-! ### Section 1: Phragmén–Lindelöf polynomial vertical-strip transfer -/

/-- Explicit Rademacher–Gaussian constant $\exp(\max(a^2, b^2)) \cdot 2^\kappa \lceil \kappa / 2
\rceil!$ governing polynomial vertical-strip Phragmén–Lindelöf transfer on $[a, b]$. -/
noncomputable def stripGaussianConstant (a b κ : ℝ) : ℝ :=
  Real.exp (max (a ^ 2) (b ^ 2)) * (2 ^ κ * (⌈κ / 2⌉₊.factorial : ℝ))

/-- Polynomial temperedness of a complex function $\Lambda : \mathbb{C} \to \mathbb{C}$ on the
vertical strip $a \le \mathrm{Re}(s) \le b$: `DiffContOnCl ℂ` on the open strip together with
a polynomial height bound $M (3 + \lvert \mathrm{Im}(s) \rvert)^A$ on the closed strip. -/
def IsTemperedOnStrip (Λ : ℂ → ℂ) (a b : ℝ) : Prop :=
  DiffContOnCl ℂ Λ (Complex.re ⁻¹' Set.Ioo a b) ∧
    ∃ M A : ℝ, 0 ≤ M ∧ 0 ≤ A ∧
      ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖Λ s‖ ≤ M * (3 + |s.im|) ^ A

/-- Strict positivity of `stripGaussianConstant` for all real arguments. -/
theorem stripGaussianConstant_pos (a b κ : ℝ) :
    0 < stripGaussianConstant a b κ := by
  unfold stripGaussianConstant
  have hfac : (0 : ℝ) < (⌈κ / 2⌉₊.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos ⌈κ / 2⌉₊
  have hpow : 0 < (2 : ℝ) ^ κ := Real.rpow_pos_of_pos zero_lt_two κ
  exact mul_pos (Real.exp_pos _) (mul_pos hpow hfac)

/-- For $\kappa \ge 0$, `stripGaussianConstant a b κ` is at least $1$. -/
theorem one_le_stripGaussianConstant {a b κ : ℝ} (hκ : 0 ≤ κ) :
    1 ≤ stripGaussianConstant a b κ := by
  unfold stripGaussianConstant
  have hexp : 1 ≤ Real.exp (max (a ^ 2) (b ^ 2)) := by
    rw [Real.one_le_exp_iff]
    exact le_trans (sq_nonneg a) (le_max_left (a ^ 2) (b ^ 2))
  have hpow : 1 ≤ (2 : ℝ) ^ κ := Real.one_le_rpow (by norm_num) hκ
  have hfac : (1 : ℝ) ≤ (⌈κ / 2⌉₊.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos ⌈κ / 2⌉₊
  exact one_le_mul_of_one_le_of_one_le hexp (one_le_mul_of_one_le_of_one_le hpow hfac)

/-- Elementary height-translation submultiplicativity
$3 + \lvert y \rvert \le (3 + \lvert t_0 \rvert)(1 + \lvert y - t_0 \rvert)$. -/
theorem three_add_abs_shift_le (y t₀ : ℝ) :
    3 + |y| ≤ (3 + |t₀|) * (1 + |y - t₀|) := by
  have htri : |y| ≤ |t₀| + |y - t₀| := by
    have heq : y = t₀ + (y - t₀) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le t₀ (y - t₀)
  have ht0 : 0 ≤ |t₀| := abs_nonneg t₀
  have hdiff : 0 ≤ |y - t₀| := abs_nonneg (y - t₀)
  nlinarith

/-- Uniform Gaussian decay bound $(1 + \lvert u \rvert)^\kappa e^{-u^2} \le 2^\kappa \lceil \kappa
/ 2 \rceil!$ for $\kappa \ge 0$ and all $u \in \mathbb{R}$. -/
theorem one_add_abs_rpow_mul_exp_neg_sq_le_factorial {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) :
    (1 + |u|) ^ κ * Real.exp (-u ^ 2) ≤ 2 ^ κ * (⌈κ / 2⌉₊.factorial : ℝ) := by
  let m : ℕ := ⌈κ / 2⌉₊
  have hm_fac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rcases le_total |u| 1 with hu | hu
  · have h1 : (1 + |u|) ^ κ ≤ 2 ^ κ := Real.rpow_le_rpow (by positivity) (by linarith) hκ
    have h2 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
    have h12 : (1 + |u|) ^ κ * Real.exp (-u ^ 2) ≤ 2 ^ κ * 1 :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have h2m : 2 ^ κ * 1 ≤ 2 ^ κ * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hm_fac (by positivity)
    exact le_trans h12 h2m
  · have h1 : (1 + |u|) ^ κ ≤ (2 * |u|) ^ κ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hκ
    have h3 : |u| ^ κ ≤ (u ^ 2) ^ m := by
      have hsq : |u| ^ κ = (u ^ 2) ^ (κ / 2) := by
        rw [← sq_abs u, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u)]
        congr 1
        ring
      rw [hsq, ← Real.rpow_natCast (u ^ 2) m]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_abs u]) (Nat.le_ceil _)
    have h4 : (u ^ 2) ^ m * Real.exp (-u ^ 2) ≤ (m.factorial : ℝ) := by
      have hpow := Real.pow_div_factorial_le_exp (u ^ 2) (sq_nonneg u) m
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      rw [div_le_iff₀ hfac_pos] at hpow
      calc (u ^ 2) ^ m * Real.exp (-u ^ 2)
          ≤ (Real.exp (u ^ 2) * (m.factorial : ℝ)) * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (m.factorial : ℝ) * (Real.exp (u ^ 2) * Real.exp (-u ^ 2)) := by ring
        _ = (m.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc (1 + |u|) ^ κ * Real.exp (-u ^ 2)
        ≤ (2 ^ κ * |u| ^ κ) * Real.exp (-u ^ 2) := by
          rw [← Real.mul_rpow zero_le_two (abs_nonneg u)]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 ^ κ * (|u| ^ κ * Real.exp (-u ^ 2)) := by ring
      _ ≤ 2 ^ κ * ((u ^ 2) ^ m * Real.exp (-u ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
            (by positivity)
      _ ≤ 2 ^ κ * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Phragmén–Lindelöf polynomial vertical-strip maximum principle (sub-double-exponential
growth)**: polynomial bounds $M(3 + \lvert t \rvert)^\kappa$ on $\mathrm{Re}(w) = a, b$
together with interior growth $A_{\mathrm{gr}}\exp(B_{\mathrm{gr}}\exp(c \lvert \mathrm{Im}
w \rvert))$ ($c < \pi / (b - a)$) imply
$\lVert \Lambda(s) \rVert \le K_{\mathrm{strip}}(a, b, \kappa) M (3 + \lvert \mathrm{Im} s
\rvert)^\kappa$ throughout $a \le \mathrm{Re}(s) \le b$. -/
theorem phragmen_lindelof_polynomial_vertical_strip {a b c A_gr B_gr M κ : ℝ} {Λ : ℂ → ℂ}
    (hab : a < b)
    (hΛ : DiffContOnCl ℂ Λ (Complex.re ⁻¹' Set.Ioo a b))
    (hc : c < Real.pi / (b - a))
    (hgrow : ∀ w : ℂ, w.re ∈ Set.Ioo a b →
      ‖Λ w‖ ≤ A_gr * Real.exp (B_gr * Real.exp (c * |w.im|)))
    (hκ : 0 ≤ κ)
    (hleft : ∀ t : ℝ, ‖Λ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (3 + |t|) ^ κ)
    (hright : ∀ t : ℝ, ‖Λ ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (3 + |t|) ^ κ)
    {s : ℂ} (hs : s.re ∈ Set.Icc a b) :
    ‖Λ s‖ ≤ stripGaussianConstant a b κ * M * (3 + |s.im|) ^ κ := by
  have hc_ba : c * (b - a) < Real.pi := (lt_div_iff₀ (sub_pos.mpr hab)).mp hc
  have hc' : c < Real.pi / (b - a) := (lt_div_iff₀ (sub_pos.mpr hab)).mpr hc_ba
  have hM : 0 ≤ M := by
    have h0 := hleft 0
    have hnn : 0 ≤ ‖Λ ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)‖ := norm_nonneg _
    have hp3 : 0 < (3 + |(0 : ℝ)|) ^ κ := Real.rpow_pos_of_pos (by norm_num) κ
    have hprod : 0 ≤ M * (3 + |(0 : ℝ)|) ^ κ := le_trans hnn h0
    exact nonneg_of_mul_nonneg_left hprod hp3
  let t₀ : ℝ := s.im
  let B₀ : ℝ := max (a ^ 2) (b ^ 2)
  let F : ℂ → ℂ := fun w ↦ Λ w * Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)
  let C_target : ℝ := stripGaussianConstant a b κ * M * (3 + |t₀|) ^ κ
  have hgauss_diff : Differentiable ℂ (fun w : ℂ ↦
      Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)) :=
    ((differentiable_id.sub_const _).pow 2).cexp
  have hF_diff : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo a b) :=
    diffContOnCl_mul hΛ hgauss_diff.diffContOnCl
  have hnorm_gauss : ∀ w : ℂ,
      ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ =
        Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) := fun w ↦ by
    rw [Complex.norm_exp]
    congr 1
    simp only [sq, mul_re, sub_re, sub_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]
    ring
  have hB : ∃ c' < Real.pi / (b - a), ∃ B',
      F =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
        fun w ↦ Real.exp (B' * Real.exp (c' * |w.im|)) := by
    refine ⟨c, hc', max B_gr 0, ?_⟩
    refine IsBigO.of_bound (max A_gr 0 * Real.exp B₀) ?_
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall (fun w hw ↦ ?_)
    have hw_cc : w.re ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hw
    have hre_sq : w.re ^ 2 ≤ B₀ := by
      rcases le_total w.re 0 with hneg | hpos
      · have hsq : w.re ^ 2 ≤ a ^ 2 := by nlinarith [hw_cc.1]
        exact le_trans hsq (le_max_left _ _)
      · have hsq : w.re ^ 2 ≤ b ^ 2 := by nlinarith [hw_cc.2]
        exact le_trans hsq (le_max_right _ _)
    have hg_le : ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ ≤ Real.exp B₀ := by
      rw [hnorm_gauss]
      exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
    have hΛ_le := hgrow w hw
    have hA_nn : 0 ≤ A_gr := by
      have hprod : 0 ≤ A_gr * Real.exp (B_gr * Real.exp (c * |w.im|)) :=
        le_trans (norm_nonneg _) hΛ_le
      exact nonneg_of_mul_nonneg_left hprod (Real.exp_pos _)
    have hexp_mono : Real.exp (B_gr * Real.exp (c * |w.im|)) ≤
        Real.exp (max B_gr 0 * Real.exp (c * |w.im|)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left B_gr 0) (Real.exp_pos _).le)
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    calc ‖Λ w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖
        ≤ (A_gr * Real.exp (B_gr * Real.exp (c * |w.im|))) * Real.exp B₀ :=
          mul_le_mul hΛ_le hg_le (norm_nonneg _)
            (mul_nonneg hA_nn (Real.exp_pos _).le)
      _ ≤ (max A_gr 0 * Real.exp (max B_gr 0 * Real.exp (c * |w.im|))) * Real.exp B₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left A_gr 0) hexp_mono (Real.exp_pos _).le (le_max_right A_gr 0))
            (Real.exp_pos _).le
      _ = max A_gr 0 * Real.exp B₀ * Real.exp (max B_gr 0 * Real.exp (c * |w.im|)) := by ring
  have hedge : ∀ (σ : ℝ), σ ^ 2 ≤ B₀ →
      (∀ t : ℝ, ‖Λ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (3 + |t|) ^ κ) →
      ∀ w : ℂ, w.re = σ → ‖F w‖ ≤ C_target := fun σ hσ_sq hbd w hw ↦ by
    have hw_eq : w = (σ : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hw]
      · simp
    have hΛw : ‖Λ w‖ ≤ M * (3 + |w.im|) ^ κ := by
      conv_lhs => rw [hw_eq]
      exact hbd w.im
    have hg_w : ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ ≤
        Real.exp B₀ * Real.exp (-(w.im - t₀) ^ 2) := by
      rw [hnorm_gauss, hw, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hshift_pow : (3 + |w.im|) ^ κ ≤ (3 + |t₀|) ^ κ * (1 + |w.im - t₀|) ^ κ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (three_add_abs_shift_le w.im t₀) hκ
    have hfac_bd := one_add_abs_rpow_mul_exp_neg_sq_le_factorial hκ (w.im - t₀)
    dsimp only [F, C_target, stripGaussianConstant]
    rw [norm_mul]
    calc ‖Λ w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖
        ≤ (M * (3 + |w.im|) ^ κ) * (Real.exp B₀ * Real.exp (-(w.im - t₀) ^ 2)) :=
          mul_le_mul hΛw hg_w (norm_nonneg _)
            (mul_nonneg hM (Real.rpow_nonneg (by positivity) κ))
      _ ≤ (M * ((3 + |t₀|) ^ κ * (1 + |w.im - t₀|) ^ κ)) *
            (Real.exp B₀ * Real.exp (-(w.im - t₀) ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift_pow hM) (by positivity)
      _ = Real.exp B₀ * ((1 + |w.im - t₀|) ^ κ * Real.exp (-(w.im - t₀) ^ 2)) *
            M * (3 + |t₀|) ^ κ := by ring
      _ ≤ Real.exp B₀ * (2 ^ κ * (⌈κ / 2⌉₊.factorial : ℝ)) * M * (3 + |t₀|) ^ κ := by
          have h1 := mul_le_mul_of_nonneg_left hfac_bd (Real.exp_pos B₀).le
          have h2 := mul_le_mul_of_nonneg_right h1 hM
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) κ)
  have hF_s : ‖F s‖ ≤ C_target :=
    PhragmenLindelof.vertical_strip hF_diff hB
      (hedge a (le_max_left _ _) hleft)
      (hedge b (le_max_right _ _) hright)
      hs.1 hs.2
  have hexp_s : 1 ≤ ‖Complex.exp ((s - (t₀ : ℂ) * Complex.I) ^ 2)‖ := by
    rw [hnorm_gauss]
    dsimp only [t₀]
    rw [sub_self, zero_pow two_ne_zero, sub_zero, Real.one_le_exp_iff]
    exact sq_nonneg s.re
  have hΛ_le_F : ‖Λ s‖ ≤ ‖F s‖ := by
    dsimp only [F]
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hexp_s
  exact le_trans hΛ_le_F hF_s

/-- **Phragmén–Lindelöf polynomial vertical-strip maximum principle (finite-order growth)**: any
finite-order growth bound $A_{\mathrm{gr}}\exp(B_{\mathrm{gr}}\lVert w \rVert^\rho)$ on $a <
\mathrm{Re}(w) < b$ ($a < b$) transfers polynomial boundary bounds across the entire closed
strip $a \le \mathrm{Re}(s) \le b$. -/
theorem phragmen_lindelof_finiteOrder_vertical_strip {a b A_gr B_gr ρ M κ : ℝ} {Λ : ℂ → ℂ}
    (hab : a < b)
    (hΛ : DiffContOnCl ℂ Λ (Complex.re ⁻¹' Set.Ioo a b))
    (hgrow : ∀ w : ℂ, w.re ∈ Set.Ioo a b → ‖Λ w‖ ≤ A_gr * Real.exp (B_gr * ‖w‖ ^ ρ))
    (hκ : 0 ≤ κ)
    (hleft : ∀ t : ℝ, ‖Λ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (3 + |t|) ^ κ)
    (hright : ∀ t : ℝ, ‖Λ ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (3 + |t|) ^ κ)
    {s : ℂ} (hs : s.re ∈ Set.Icc a b) :
    ‖Λ s‖ ≤ stripGaussianConstant a b κ * M * (3 + |s.im|) ^ κ := by
  have hπ : 0 < Real.pi / (b - a) := div_pos Real.pi_pos (sub_pos.mpr hab)
  let c : ℝ := Real.pi / (b - a) / 2
  have hc_pos : 0 < c := half_pos hπ
  have hc_lt : c < Real.pi / (b - a) := half_lt_self hπ
  have hbigO := TauCeti.PhragmenLindelof.isBigO_exp_rpow_exp_exp_vertical_strip a b ρ B_gr hc_pos
  obtain ⟨K₀, hK₀⟩ := isBigO_iff.mp hbigO
  rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hK₀
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hK₀
  let R : ℝ := max R₀ 1
  let box : Set ℂ := Set.Icc a b ×ℂ Set.Icc (-R) R
  have hbox_compact : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have hbox_sub : box ⊆ closure (Complex.re ⁻¹' Set.Ioo a b) := by
    intro w hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ₀ : ℝ := min (ε / 2) ((b - a) / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
    have hδ₀_eps : δ₀ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ₀_ba : δ₀ < b - a :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hab))
    rcases eq_or_lt_of_le hw.1.1 with hre_a | hre_gt_a
    · refine ⟨w + (δ₀ : ℂ), ?_, ?_⟩
      · simp only [Set.mem_preimage, add_re, ofReal_re, Set.mem_Ioo, ← hre_a]
        exact ⟨by linarith, by linarith⟩
      · have hsub1 : w - (w + (δ₀ : ℂ)) = -(δ₀ : ℂ) := by ring
        rw [dist_eq_norm, hsub1, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ₀_pos]
        exact hδ₀_eps
    · rcases lt_or_eq_of_le hw.1.2 with hre_lt_b | hre_b
      · exact ⟨w, ⟨hre_gt_a, hre_lt_b⟩, by simpa only [dist_self] using hε⟩
      · refine ⟨w - (δ₀ : ℂ), ?_, ?_⟩
        · simp only [Set.mem_preimage, sub_re, ofReal_re, Set.mem_Ioo, hre_b]
          exact ⟨by linarith, by linarith⟩
        · have hsub2 : w - (w - (δ₀ : ℂ)) = (δ₀ : ℂ) := by ring
          rw [dist_eq_norm, hsub2, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hδ₀_pos]
          exact hδ₀_eps
  obtain ⟨C_box, hC_box⟩ := hbox_compact.exists_bound_of_continuousOn
    (hΛ.continuousOn.mono hbox_sub)
  let A_eff : ℝ := max (max A_gr 0 * max K₀ 0) (max C_box 0) + 1
  have hdouble : ∀ w : ℂ, w.re ∈ Set.Ioo a b →
      ‖Λ w‖ ≤ A_eff * Real.exp (1 * Real.exp (c * |w.im|)) := fun w hw ↦ by
    have hexp_ge1 : 1 ≤ Real.exp (1 * Real.exp (c * |w.im|)) := by
      rw [Real.one_le_exp_iff]
      positivity
    by_cases him : |w.im| ≤ R
    · have hw_box : w ∈ box := ⟨Set.Ioo_subset_Icc_self hw, abs_le.mp him⟩
      have h1 : ‖Λ w‖ ≤ C_box := hC_box w hw_box
      have h2 : C_box ≤ A_eff := by
        dsimp only [A_eff]
        linarith [le_max_left C_box 0,
          le_max_right (max A_gr 0 * max K₀ 0) (max C_box 0)]
      have hA_pos : 0 ≤ A_eff := le_trans (norm_nonneg _) (le_trans h1 h2)
      exact le_trans (le_trans h1 h2) (le_mul_of_one_le_right hA_pos hexp_ge1)
    · push Not at him
      have hR₀_le : R₀ ≤ |w.im| := le_trans (le_max_left R₀ 1) him.le
      have htail := hR₀ |w.im| hR₀_le w rfl hw
      simp only [Real.norm_eq_abs, Real.abs_exp] at htail
      have hΛw := hgrow w hw
      have hA_nn : 0 ≤ A_gr :=
        nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hΛw) (Real.exp_pos _)
      have hK_nn : 0 ≤ K₀ :=
        nonneg_of_mul_nonneg_left (le_trans (Real.exp_pos _).le htail) (Real.exp_pos _)
      calc ‖Λ w‖
          ≤ A_gr * Real.exp (B_gr * ‖w‖ ^ ρ) := hΛw
        _ ≤ A_gr * (K₀ * Real.exp (Real.exp (c * |w.im|))) :=
            mul_le_mul_of_nonneg_left htail hA_nn
        _ = (A_gr * K₀) * Real.exp (1 * Real.exp (c * |w.im|)) := by rw [one_mul, mul_assoc]
        _ ≤ A_eff * Real.exp (1 * Real.exp (c * |w.im|)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hAK : A_gr * K₀ ≤ max A_gr 0 * max K₀ 0 :=
              mul_le_mul (le_max_left _ _) (le_max_left _ _) hK_nn (le_max_right _ _)
            dsimp only [A_eff]
            linarith [le_max_left (max A_gr 0 * max K₀ 0) (max C_box 0)]
  exact phragmen_lindelof_polynomial_vertical_strip hab hΛ hc_lt hdouble hκ hleft hright hs

/-- Finite-order growth plus polynomial boundary bounds on $\mathrm{Re}(w) = a, b$ ($a < b$)
yields `IsTemperedOnStrip Λ a b`. -/
theorem isTemperedOnStrip_of_finiteOrder_boundary {a b A_gr B_gr ρ M κ : ℝ} {Λ : ℂ → ℂ}
    (hab : a < b)
    (hΛ : DiffContOnCl ℂ Λ (Complex.re ⁻¹' Set.Ioo a b))
    (hgrow : ∀ w : ℂ, w.re ∈ Set.Ioo a b → ‖Λ w‖ ≤ A_gr * Real.exp (B_gr * ‖w‖ ^ ρ))
    (hκ : 0 ≤ κ)
    (hleft : ∀ t : ℝ, ‖Λ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (3 + |t|) ^ κ)
    (hright : ∀ t : ℝ, ‖Λ ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (3 + |t|) ^ κ) :
    IsTemperedOnStrip Λ a b := by
  have hM : 0 ≤ M := by
    have h0 := hleft 0
    have hp3 : 0 < (3 + |(0 : ℝ)|) ^ κ := Real.rpow_pos_of_pos (by norm_num) κ
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0) hp3
  refine ⟨hΛ, stripGaussianConstant a b κ * M, κ, ?_, hκ, fun s hs ↦ ?_⟩
  · exact mul_nonneg (stripGaussianConstant_pos a b κ).le hM
  · exact phragmen_lindelof_finiteOrder_vertical_strip hab hΛ hgrow hκ hleft hright hs

/-! ### Section 2: Uniform vertical-strip bounds for $S$-unramified $\mathrm{GL}_n \times
\mathrm{GL}_k$ twists -/

/-- Contragredient reflection invariance of the Rankin–Selberg archimedean conductor:
$C_\infty((-\mu_1) \otimes (-\mu_2), -t) = C_\infty(\mu_1 \otimes \mu_2, t)$. -/
theorem rankinSelbergArchConductor_neg_parameters {n k : ℕ} (μ₁ : Fin n → ℂ) (μ₂ : Fin k → ℂ)
    (t : ℝ) :
    rankinSelbergArchConductor (fun i ↦ -μ₁ i) (fun j ↦ -μ₂ j) (-t) =
      rankinSelbergArchConductor μ₁ μ₂ t := by
  rw [rankinSelbergArchConductor_def, rankinSelbergArchConductor_def]
  refine prod_congr rfl (fun i _ ↦ ?_)
  refine prod_congr rfl (fun j _ ↦ ?_)
  have hneg : ((-t : ℝ) : ℂ) + -μ₁ i + -μ₂ j = -((t : ℂ) + μ₁ i + μ₂ j) := by
    push_cast
    ring
  rw [hneg, norm_neg]

/-- Right-boundary factorization: along $\mathrm{Re}(s) = 1 + \delta$, combining
$\Lambda(s) = N_{12}^{s/2} \gamma(s) L(s)$, $\lVert L(s) \rVert \le D_0$, and Stirling bound
$\lVert \gamma(s) \rVert \le G_0 C_\infty(\mu_1 \otimes \mu_2, t)^{(1 + \delta)/2}$ yields an
analytic-conductor boundary bound with $\kappa = (1 + \delta)/2$. -/
theorem completed_right_line_conductor_bound {n k : ℕ} {N₁₂ D₀ G₀ δ : ℝ} {Λ γ L : ℂ → ℂ}
    (hN : 0 < N₁₂) (μ₁ : Fin n → ℂ) (μ₂ : Fin k → ℂ) (t : ℝ)
    (hfac : Λ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (N₁₂ : ℂ) ^ ((((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) / 2) *
        γ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        L (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    (hγ : ‖γ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      G₀ * rankinSelbergArchConductor μ₁ μ₂ t ^ ((1 + δ) / 2))
    (hL : ‖L (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D₀) :
    ‖Λ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      G₀ * D₀ * (N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t) ^ ((1 + δ) / 2) := by
  let s : ℂ := ((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_re : (s / 2).re = (1 + δ) / 2 := by
    dsimp only [s]
    have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [htwo, Complex.div_ofReal_re]
    simp
  have hN_norm : ‖(N₁₂ : ℂ) ^ (s / 2)‖ = N₁₂ ^ ((1 + δ) / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN, hs_re]
  have hC_pos : 0 < rankinSelbergArchConductor μ₁ μ₂ t :=
    lt_of_lt_of_le zero_lt_one (one_le_rankinSelbergArchConductor μ₁ μ₂ t)
  have hG_nn : 0 ≤ G₀ := by
    have hp : 0 < rankinSelbergArchConductor μ₁ μ₂ t ^ ((1 + δ) / 2) :=
      Real.rpow_pos_of_pos hC_pos _
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hγ) hp
  rw [hfac, norm_mul, norm_mul, hN_norm]
  have hmul1 : ‖γ s‖ * ‖L s‖ ≤
      (G₀ * rankinSelbergArchConductor μ₁ μ₂ t ^ ((1 + δ) / 2)) * D₀ :=
    mul_le_mul hγ hL (norm_nonneg _)
      (mul_nonneg hG_nn (Real.rpow_nonneg hC_pos.le _))
  calc N₁₂ ^ ((1 + δ) / 2) * ‖γ s‖ * ‖L s‖
      = N₁₂ ^ ((1 + δ) / 2) * (‖γ s‖ * ‖L s‖) := by ring
    _ ≤ N₁₂ ^ ((1 + δ) / 2) *
          ((G₀ * rankinSelbergArchConductor μ₁ μ₂ t ^ ((1 + δ) / 2)) * D₀) :=
        mul_le_mul_of_nonneg_left hmul1 (Real.rpow_nonneg hN.le _)
    _ = G₀ * D₀ * (N₁₂ ^ ((1 + δ) / 2) * rankinSelbergArchConductor μ₁ μ₂ t ^ ((1 + δ) / 2)) := by
        ring
    _ = G₀ * D₀ * (N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t) ^ ((1 + δ) / 2) := by
        rw [Real.mul_rpow hN.le hC_pos.le]

/-- Left-boundary functional-equation reflection: along $\mathrm{Re}(s) = -\delta$, the
functional equation $\Lambda(s) = \varepsilon \widetilde{\Lambda}(1 - s)$ ($\lVert \varepsilon
\rVert = 1$) transfers the contragredient right-line bound to $\mathrm{Re}(s) = -\delta$. -/
theorem completed_left_line_from_functional_equation {n k : ℕ} {N₁₂ B₀ δ κ : ℝ}
    {Λ ΛDual : ℂ → ℂ} {ε : ℂ} (μ₁ : Fin n → ℂ) (μ₂ : Fin k → ℂ)
    (hε : ‖ε‖ = 1)
    (hfe : ∀ s : ℂ, s.re = -δ → Λ s = ε * ΛDual (1 - s))
    (hdual : ∀ y : ℝ, ‖ΛDual (((1 + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      B₀ * (N₁₂ * rankinSelbergArchConductor (fun i ↦ -μ₁ i) (fun j ↦ -μ₂ j) y) ^ κ)
    (t : ℝ) :
    ‖Λ ((-δ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B₀ * (N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t) ^ κ := by
  let s : ℂ := (-δ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = -δ := by simp [s]
  have hone_sub : (1 : ℂ) - s = ((1 + δ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    dsimp only [s]
    push_cast
    ring
  rw [hfe s hs_re, norm_mul, hε, one_mul, hone_sub]
  have hd := hdual (-t)
  rw [rankinSelbergArchConductor_neg_parameters] at hd
  exact hd

/-- **Fixed-rank $(n, k)$ vertical-strip bound for twisted completed $L$-functions**: combining the
functional equation, boundary analytic-conductor bounds, finite-order strip growth, and the
Iwaniec–Sarnak conductor inequality yields polynomial strip boundedness across $[-\delta, 1 +
\delta]$. -/
theorem twisted_completed_vertical_strip_bound {n k : ℕ} {δ κ B₀ A_gr B_gr ρ N₁ N₂ N₁₂ : ℝ}
    {Λ ΛDual : ℂ → ℂ} {ε : ℂ} (μ₁ : Fin n → ℂ) (μ₂ : Fin k → ℂ)
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀)
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hN₁₂_nn : 0 ≤ N₁₂) (hN₁₂ : N₁₂ ≤ N₁ ^ k * N₂ ^ n)
    (hΛ : DiffContOnCl ℂ Λ (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)))
    (hgrow : ∀ w : ℂ, w.re ∈ Set.Ioo (-δ) (1 + δ) → ‖Λ w‖ ≤ A_gr * Real.exp (B_gr * ‖w‖ ^ ρ))
    (hε : ‖ε‖ = 1)
    (hfe : ∀ w : ℂ, w.re = -δ → Λ w = ε * ΛDual (1 - w))
    (hright : ∀ t : ℝ, ‖Λ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B₀ * (N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t) ^ κ)
    (hdual : ∀ t : ℝ, ‖ΛDual (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B₀ * (N₁₂ * rankinSelbergArchConductor (fun i ↦ -μ₁ i) (fun j ↦ -μ₂ j) t) ^ κ)
    {s : ℂ} (hs : s.re ∈ Set.Icc (-δ) (1 + δ)) :
    ‖Λ s‖ ≤
      stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * (k : ℝ)) * B₀ *
        globalAnalyticConductor N₁ μ₁ 0 ^ (κ * (k : ℝ)) *
        globalAnalyticConductor N₂ μ₂ 0 ^ (κ * (n : ℝ)) *
        (3 + |s.im|) ^ (κ * (n : ℝ) * (k : ℝ)) := by
  let C₁ : ℝ := globalAnalyticConductor N₁ μ₁ 0
  let C₂ : ℝ := globalAnalyticConductor N₂ μ₂ 0
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hN₁ (archimedeanConductor_pos μ₁ 0).le
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg hN₂ (archimedeanConductor_pos μ₂ 0).le
  let M_edge : ℝ := B₀ * C₁ ^ (κ * (k : ℝ)) * C₂ ^ (κ * (n : ℝ))
  have hcond_pow : ∀ t : ℝ,
      B₀ * (N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t) ^ κ ≤
        M_edge * (3 + |t|) ^ (κ * (n : ℝ) * (k : ℝ)) := fun t ↦ by
    have hIS := iwaniec_sarnak_global_conductor_le_height hN₁ hN₂ hN₁₂ μ₁ μ₂ t
    have h13 : (1 + |t|) ^ (n * k) ≤ (3 + |t|) ^ (n * k) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (n * k)
    have hbase_le : N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t ≤
        C₁ ^ k * C₂ ^ n * (3 + |t|) ^ (n * k) := by
      have hmul := mul_le_mul_of_nonneg_left h13
        (mul_nonneg (pow_nonneg hC₁_nn k) (pow_nonneg hC₂_nn n))
      exact le_trans hIS hmul
    have h_lhs_nn : 0 ≤ N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t :=
      mul_nonneg hN₁₂_nn (le_trans zero_le_one (one_le_rankinSelbergArchConductor μ₁ μ₂ t))
    have hpow := Real.rpow_le_rpow h_lhs_nn hbase_le hκ
    have hrw : (C₁ ^ k * C₂ ^ n * (3 + |t|) ^ (n * k)) ^ κ =
        C₁ ^ (κ * (k : ℝ)) * C₂ ^ (κ * (n : ℝ)) * (3 + |t|) ^ (κ * (n : ℝ) * (k : ℝ)) := by
      rw [Real.mul_rpow (mul_nonneg (pow_nonneg hC₁_nn k) (pow_nonneg hC₂_nn n)) (by positivity),
        Real.mul_rpow (pow_nonneg hC₁_nn k) (pow_nonneg hC₂_nn n),
        ← Real.rpow_natCast C₁ k, ← Real.rpow_mul hC₁_nn,
        ← Real.rpow_natCast C₂ n, ← Real.rpow_mul hC₂_nn,
        ← Real.rpow_natCast (3 + |t|) (n * k), ← Real.rpow_mul (by positivity)]
      push_cast
      ring_nf
    rw [hrw] at hpow
    have hB_pow := mul_le_mul_of_nonneg_left hpow hB₀
    dsimp only [M_edge]
    linarith
  have hleft_line : ∀ t : ℝ,
      ‖Λ (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M_edge * (3 + |t|) ^ (κ * (n : ℝ) * (k : ℝ)) := fun t ↦ by
    rw [Complex.ofReal_neg]
    exact le_trans (completed_left_line_from_functional_equation μ₁ μ₂ hε hfe hdual t) (hcond_pow t)
  have hright_line : ∀ t : ℝ,
      ‖Λ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M_edge * (3 + |t|) ^ (κ * (n : ℝ) * (k : ℝ)) := fun t ↦
    le_trans (hright t) (hcond_pow t)
  have hκnk : 0 ≤ κ * (n : ℝ) * (k : ℝ) := by positivity
  have hmain := phragmen_lindelof_finiteOrder_vertical_strip
    (by linarith : -δ < 1 + δ) hΛ hgrow hκnk hleft_line hright_line hs
  dsimp only [M_edge, C₁, C₂] at hmain
  linarith

/-- **All-rank converse uniformity across twist ranks $1 \le k \le n - 1$**: a single exponent
$A_{n, \kappa} = \kappa n (n - 1)$ and constant $K_{\mathrm{strip}}(-\delta, 1 + \delta, \kappa n
(n - 1)) B_0$ bound $\Lambda(s, \pi \times \tau)$ uniformly across all twist ranks $1 \le k \le n -
1$. -/
theorem converse_twist_family_uniform_vertical_strip_bound {n k : ℕ}
    {δ κ B₀ A_gr B_gr ρ N₁ N₂ N₁₂ : ℝ} {Λ ΛDual : ℂ → ℂ} {ε : ℂ}
    (μ₁ : Fin n → ℂ) (μ₂ : Fin k → ℂ)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ n - 1)
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀)
    (hN₁ : 1 ≤ N₁) (hN₂ : 0 ≤ N₂) (hN₁₂_nn : 0 ≤ N₁₂) (hN₁₂ : N₁₂ ≤ N₁ ^ k * N₂ ^ n)
    (hΛ : DiffContOnCl ℂ Λ (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)))
    (hgrow : ∀ w : ℂ, w.re ∈ Set.Ioo (-δ) (1 + δ) → ‖Λ w‖ ≤ A_gr * Real.exp (B_gr * ‖w‖ ^ ρ))
    (hε : ‖ε‖ = 1)
    (hfe : ∀ w : ℂ, w.re = -δ → Λ w = ε * ΛDual (1 - w))
    (hright : ∀ t : ℝ, ‖Λ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B₀ * (N₁₂ * rankinSelbergArchConductor μ₁ μ₂ t) ^ κ)
    (hdual : ∀ t : ℝ, ‖ΛDual (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B₀ * (N₁₂ * rankinSelbergArchConductor (fun i ↦ -μ₁ i) (fun j ↦ -μ₂ j) t) ^ κ)
    {s : ℂ} (hs : s.re ∈ Set.Icc (-δ) (1 + δ)) :
    ‖Λ s‖ ≤
      stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * ((n : ℝ) - 1)) * B₀ *
        globalAnalyticConductor N₁ μ₁ 0 ^ (κ * ((n : ℝ) - 1)) *
        globalAnalyticConductor N₂ μ₂ 0 ^ (κ * (n : ℝ)) *
        (3 + |s.im|) ^ (κ * (n : ℝ) * ((n : ℝ) - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hk_real : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk_hi
    rw [Nat.cast_sub hn1, Nat.cast_one] at hcast
    exact hcast
  have hN₁_nn : 0 ≤ N₁ := le_trans zero_le_one hN₁
  have hbase := twisted_completed_vertical_strip_bound μ₁ μ₂ hδ hκ hB₀ hN₁_nn hN₂ hN₁₂_nn hN₁₂
    hΛ hgrow hε hfe hright hdual hs
  have hexp1 : κ * (k : ℝ) ≤ κ * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_left hk_real hκ
  have hexp2 : κ * (n : ℝ) * (k : ℝ) ≤ κ * (n : ℝ) * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hk_real (by positivity)
  have hK_mono : stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * (k : ℝ)) ≤
      stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * ((n : ℝ) - 1)) := by
    unfold stripGaussianConstant
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hpow2 : (2 : ℝ) ^ (κ * (n : ℝ) * (k : ℝ)) ≤
        (2 : ℝ) ^ (κ * (n : ℝ) * ((n : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2
    have hceil : ⌈κ * (n : ℝ) * (k : ℝ) / 2⌉₊ ≤ ⌈κ * (n : ℝ) * ((n : ℝ) - 1) / 2⌉₊ :=
      Nat.ceil_mono (by linarith)
    have hfac : (⌈κ * (n : ℝ) * (k : ℝ) / 2⌉₊.factorial : ℝ) ≤
        (⌈κ * (n : ℝ) * ((n : ℝ) - 1) / 2⌉₊.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hceil
    exact mul_le_mul hpow2 hfac (by positivity) (by positivity)
  have hC₁_ge1 : 1 ≤ globalAnalyticConductor N₁ μ₁ 0 :=
    one_le_mul_of_one_le_of_one_le hN₁ (one_le_archimedeanConductor μ₁ 0)
  have hC₁_mono : globalAnalyticConductor N₁ μ₁ 0 ^ (κ * (k : ℝ)) ≤
      globalAnalyticConductor N₁ μ₁ 0 ^ (κ * ((n : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hC₁_ge1 hexp1
  have ht_ge1 : 1 ≤ 3 + |s.im| := by linarith [abs_nonneg s.im]
  have ht_mono : (3 + |s.im|) ^ (κ * (n : ℝ) * (k : ℝ)) ≤
      (3 + |s.im|) ^ (κ * (n : ℝ) * ((n : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp2
  have hC₂_nn : 0 ≤ globalAnalyticConductor N₂ μ₂ 0 ^ (κ * (n : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hN₂ (archimedeanConductor_pos μ₂ 0).le) _
  have hm1 : stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * (k : ℝ)) * B₀ ≤
      stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * ((n : ℝ) - 1)) * B₀ :=
    mul_le_mul_of_nonneg_right hK_mono hB₀
  have hK2_nn : 0 ≤ stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * ((n : ℝ) - 1)) * B₀ :=
    mul_nonneg (stripGaussianConstant_pos _ _ _).le hB₀
  have hC₁_nn2 : 0 ≤ globalAnalyticConductor N₁ μ₁ 0 ^ (κ * ((n : ℝ) - 1)) :=
    Real.rpow_nonneg (le_trans zero_le_one hC₁_ge1) _
  have hm2 := mul_le_mul hm1 hC₁_mono
    (Real.rpow_nonneg (le_trans zero_le_one hC₁_ge1) _) hK2_nn
  have hm3 := mul_le_mul_of_nonneg_right hm2 hC₂_nn
  have hm3_nn : 0 ≤ stripGaussianConstant (-δ) (1 + δ) (κ * (n : ℝ) * ((n : ℝ) - 1)) * B₀ *
      globalAnalyticConductor N₁ μ₁ 0 ^ (κ * ((n : ℝ) - 1)) *
      globalAnalyticConductor N₂ μ₂ 0 ^ (κ * (n : ℝ)) :=
    mul_nonneg (mul_nonneg hK2_nn hC₁_nn2) hC₂_nn
  have hm4 := mul_le_mul hm3 ht_mono (Real.rpow_nonneg (by positivity) _) hm3_nn
  exact le_trans hbase hm4

/-! ### Section 3: Stability under local Euler modifications, isobaric direct sums, and Mellin
transfer -/

/-- Degree-$d$ reciprocal local Euler polynomial factor
$P_{q, \alpha}(s) = \prod_{r=1}^d (1 - \alpha_r q^{-s})$. -/
noncomputable def localEulerFactor {d : ℕ} (q : ℝ) (α : Fin d → ℂ) (s : ℂ) : ℂ :=
  ∏ r : Fin d, (1 - α r * (q : ℂ) ^ (-s))

/-- For any base $q > 0$, `localEulerFactor q α` is entire on $\mathbb{C}$. -/
theorem differentiable_localEulerFactor {d : ℕ} {q : ℝ} (hq : 0 < q) (α : Fin d → ℂ) :
    Differentiable ℂ (localEulerFactor q α) := by
  unfold localEulerFactor
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hterm : ∀ r : Fin d, Differentiable ℂ (fun s : ℂ ↦ 1 - α r * (q : ℂ) ^ (-s)) := fun r ↦ by
    have hcpow : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) :=
      Differentiable.const_cpow differentiable_neg (Or.inl hq_ne)
    exact (differentiable_const 1).sub ((differentiable_const (α r)).mul hcpow)
  have hprod : ∀ S : Finset (Fin d),
      Differentiable ℂ (fun s : ℂ ↦ ∏ r ∈ S, (1 - α r * (q : ℂ) ^ (-s))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hemp : (fun s : ℂ ↦ ∏ r ∈ (∅ : Finset (Fin d)), (1 - α r * (q : ℂ) ^ (-s))) =
          fun _ ↦ 1 := by
        funext s
        exact Finset.prod_empty
      rw [hemp]
      exact differentiable_const 1
    | @insert r₀ S hr₀ ih =>
      have hins : (fun s : ℂ ↦ ∏ r ∈ insert r₀ S, (1 - α r * (q : ℂ) ^ (-s))) =
          fun s ↦ (1 - α r₀ * (q : ℂ) ^ (-s)) * ∏ r ∈ S, (1 - α r * (q : ℂ) ^ (-s)) := by
        funext s
        exact Finset.prod_insert hr₀
      rw [hins]
      exact (hterm r₀).mul ih
  exact hprod univ

/-- Uniform vertical-strip upper bound on `localEulerFactor q α` across $\mathrm{Re}(s) \ge
a$ ($q \ge 1$). -/
theorem norm_localEulerFactor_le_on_halfPlane {d : ℕ} {q a : ℝ} (hq : 1 ≤ q) (α : Fin d → ℂ)
    {s : ℂ} (hsa : a ≤ s.re) :
    ‖localEulerFactor q α s‖ ≤ ∏ r : Fin d, (1 + ‖α r‖ * q ^ (-a)) := by
  unfold localEulerFactor
  rw [norm_prod]
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun r _ ↦ ?_)
  have htri : ‖1 - α r * (q : ℂ) ^ (-s)‖ ≤ 1 + ‖α r‖ * ‖(q : ℂ) ^ (-s)‖ := by
    calc ‖1 - α r * (q : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖α r * (q : ℂ) ^ (-s)‖ := norm_sub_le 1 _
      _ = 1 + ‖α r‖ * ‖(q : ℂ) ^ (-s)‖ := by rw [norm_one, norm_mul]
  have hqpow : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-a) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hsa)
  exact le_trans htri (add_le_add_right (mul_le_mul_of_nonneg_left hqpow (norm_nonneg _)) 1)

/-- Nonvanishing and uniform inverse bound for `localEulerFactor q α` on $\mathrm{Re}(s) \ge
a$ when $\lVert \alpha_r \rVert q^{-a} < 1$ for all $r$. -/
theorem norm_inv_localEulerFactor_le_on_halfPlane {d : ℕ} {q a : ℝ} (hq : 1 ≤ q) {α : Fin d → ℂ}
    (hα : ∀ r, ‖α r‖ * q ^ (-a) < 1) {s : ℂ} (hsa : a ≤ s.re) :
    localEulerFactor q α s ≠ 0 ∧
      ‖(localEulerFactor q α s)⁻¹‖ ≤ ∏ r : Fin d, (1 - ‖α r‖ * q ^ (-a))⁻¹ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hlow : ∀ r : Fin d, 1 - ‖α r‖ * q ^ (-a) ≤ ‖1 - α r * (q : ℂ) ^ (-s)‖ := fun r ↦ by
    have hrev : 1 - ‖α r * (q : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ) - α r * (q : ℂ) ^ (-s)‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (α r * (q : ℂ) ^ (-s))
    have hqpow : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-a) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, neg_re]
      exact Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hsa)
    rw [norm_mul] at hrev
    have hm := mul_le_mul_of_nonneg_left hqpow (norm_nonneg (α r))
    linarith
  have hne : localEulerFactor q α s ≠ 0 := by
    unfold localEulerFactor
    rw [Finset.prod_ne_zero_iff]
    intro r _
    have hpos : 0 < 1 - ‖α r‖ * q ^ (-a) := sub_pos.mpr (hα r)
    have hnr : 0 < ‖1 - α r * (q : ℂ) ^ (-s)‖ := lt_of_lt_of_le hpos (hlow r)
    exact norm_pos_iff.mp hnr
  refine ⟨hne, ?_⟩
  unfold localEulerFactor
  rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) (fun r _ ↦ ?_)
  have hpos : 0 < 1 - ‖α r‖ * q ^ (-a) := sub_pos.mpr (hα r)
  exact inv_anti₀ hpos (hlow r)

/-- Multiplying by a local Euler polynomial factor ($q \ge 1$) preserves `IsTemperedOnStrip`. -/
theorem isTemperedOnStrip_mul_localEulerFactor {d : ℕ} {q a b : ℝ} {Λ : ℂ → ℂ} (hq : 1 ≤ q)
    (α : Fin d → ℂ) (hΛ : IsTemperedOnStrip Λ a b) :
    IsTemperedOnStrip (fun s ↦ localEulerFactor q α s * Λ s) a b := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨hdiff, M, A, hM, hA, hbd⟩ := hΛ
  let P_max : ℝ := ∏ r : Fin d, (1 + ‖α r‖ * q ^ (-a))
  have hP_nn : 0 ≤ P_max := Finset.prod_nonneg (fun _ _ ↦ by positivity)
  refine ⟨diffContOnCl_mul (differentiable_localEulerFactor hq0 α).diffContOnCl hdiff,
    P_max * M, A, mul_nonneg hP_nn hM, hA, fun s hs ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_localEulerFactor_le_on_halfPlane hq α hs.1) (hbd s hs)
    (norm_nonneg _) hP_nn

/-- Dividing out a nonvanishing local Euler factor ($\lVert \alpha_r \rVert q^{-a} < 1$, $q \ge 1$)
preserves `IsTemperedOnStrip`. -/
theorem isTemperedOnStrip_div_localEulerFactor {d : ℕ} {q a b : ℝ} {Λ : ℂ → ℂ} (hq : 1 ≤ q)
    {α : Fin d → ℂ} (hα : ∀ r, ‖α r‖ * q ^ (-a) < 1) (hΛ : IsTemperedOnStrip Λ a b) :
    IsTemperedOnStrip (fun s ↦ (localEulerFactor q α s)⁻¹ * Λ s) a b := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨hdiff, M, A, hM, hA, hbd⟩ := hΛ
  have hdiff_inv : DiffContOnCl ℂ (fun s ↦ (localEulerFactor q α s)⁻¹)
      (Complex.re ⁻¹' Set.Ioo a b) := by
    have hcl_sub : closure (Complex.re ⁻¹' Set.Ioo a b) ⊆ {s : ℂ | a ≤ s.re} := by
      have hclosed : IsClosed {s : ℂ | a ≤ s.re} :=
        isClosed_le continuous_const Complex.continuous_re
      exact closure_minimal (fun s hs ↦ hs.1.le) hclosed
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.inv (differentiable_localEulerFactor hq0 α).differentiableOn ?_
      intro s hs
      exact (norm_inv_localEulerFactor_le_on_halfPlane hq hα hs.1.le).1
    · refine ContinuousOn.inv₀ (differentiable_localEulerFactor hq0 α).continuous.continuousOn ?_
      intro s hs
      exact (norm_inv_localEulerFactor_le_on_halfPlane hq hα (hcl_sub hs)).1
  let Q_max : ℝ := ∏ r : Fin d, (1 - ‖α r‖ * q ^ (-a))⁻¹
  have hQ_nn : 0 ≤ Q_max := Finset.prod_nonneg (fun r _ ↦
    inv_nonneg.mpr (sub_pos.mpr (hα r)).le)
  refine ⟨diffContOnCl_mul hdiff_inv hdiff, Q_max * M, A, mul_nonneg hQ_nn hM, hA, fun s hs ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_inv_localEulerFactor_le_on_halfPlane hq hα hs.1).2 (hbd s hs)
    (norm_nonneg _) hQ_nn

/-! ### Isobaric direct-sum stability and Mellin transfer -/

/-- Every constant function is polynomially tempered on every vertical strip $[a, b]$. -/
theorem isTemperedOnStrip_const (c : ℂ) (a b : ℝ) :
    IsTemperedOnStrip (fun _ ↦ c) a b := by
  refine ⟨diffContOnCl_const, ‖c‖, 0, norm_nonneg c, le_rfl, fun s _ ↦ ?_⟩
  simp

/-- Pointwise product closure of `IsTemperedOnStrip` (isobaric direct sums $\tau_1 \boxplus
\tau_2$). -/
theorem isTemperedOnStrip_mul {a b : ℝ} {Λ₁ Λ₂ : ℂ → ℂ}
    (h₁ : IsTemperedOnStrip Λ₁ a b) (h₂ : IsTemperedOnStrip Λ₂ a b) :
    IsTemperedOnStrip (fun s ↦ Λ₁ s * Λ₂ s) a b := by
  obtain ⟨hd₁, M₁, A₁, hM₁, hA₁, hb₁⟩ := h₁
  obtain ⟨hd₂, M₂, A₂, hM₂, hA₂, hb₂⟩ := h₂
  refine ⟨diffContOnCl_mul hd₁ hd₂, M₁ * M₂, A₁ + A₂, mul_nonneg hM₁ hM₂,
    add_nonneg hA₁ hA₂, fun s hs ↦ ?_⟩
  rw [norm_mul, Real.rpow_add (by positivity : 0 < 3 + |s.im|)]
  calc ‖Λ₁ s‖ * ‖Λ₂ s‖
      ≤ (M₁ * (3 + |s.im|) ^ A₁) * (M₂ * (3 + |s.im|) ^ A₂) :=
        mul_le_mul (hb₁ s hs) (hb₂ s hs) (norm_nonneg _)
          (mul_nonneg hM₁ (Real.rpow_nonneg (by positivity) A₁))
    _ = M₁ * M₂ * ((3 + |s.im|) ^ A₁ * (3 + |s.im|) ^ A₂) := by ring

/-- Finite-family product closure of `IsTemperedOnStrip` (multi-summand isobaric decompositions
$\tau_1 \boxplus \dots \boxplus \tau_r$). -/
theorem isTemperedOnStrip_finset_prod {ι : Type*} (J : Finset ι) {a b : ℝ}
    {Λ : ι → ℂ → ℂ} (h : ∀ j ∈ J, IsTemperedOnStrip (Λ j) a b) :
    IsTemperedOnStrip (fun s ↦ ∏ j ∈ J, Λ j s) a b := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simpa using isTemperedOnStrip_const 1 a b
  | @insert j₀ S hj₀ ih =>
    have h_head : IsTemperedOnStrip (Λ j₀) a b := h j₀ (mem_insert_self j₀ S)
    have h_tail : IsTemperedOnStrip (fun s ↦ ∏ j ∈ S, Λ j s) a b :=
      ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    have hmul := isTemperedOnStrip_mul h_head h_tail
    simpa only [prod_insert hj₀] using hmul

/-- Quantitative vertical-strip bound for an isobaric product $\Lambda_1(s) \Lambda_2(s)$. -/
theorem isobaric_sum_vertical_strip_bound {a b M₁ M₂ C₁ C₂ A₁ A₂ : ℝ} {Λ₁ Λ₂ : ℂ → ℂ}
    (h₁ : ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖Λ₁ s‖ ≤ M₁ * C₁ * (3 + |s.im|) ^ A₁)
    (h₂ : ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖Λ₂ s‖ ≤ M₂ * C₂ * (3 + |s.im|) ^ A₂)
    {s : ℂ} (hs : s.re ∈ Set.Icc a b) :
    ‖Λ₁ s * Λ₂ s‖ ≤ (M₁ * M₂) * (C₁ * C₂) * (3 + |s.im|) ^ (A₁ + A₂) := by
  have hb₁ := h₁ s hs
  have hb₂ := h₂ s hs
  have hX₁_nn : 0 ≤ M₁ * C₁ * (3 + |s.im|) ^ A₁ := le_trans (norm_nonneg _) hb₁
  rw [norm_mul, Real.rpow_add (by positivity : 0 < 3 + |s.im|)]
  calc ‖Λ₁ s‖ * ‖Λ₂ s‖
      ≤ (M₁ * C₁ * (3 + |s.im|) ^ A₁) * (M₂ * C₂ * (3 + |s.im|) ^ A₂) :=
        mul_le_mul hb₁ hb₂ (norm_nonneg _) hX₁_nn
    _ = M₁ * M₂ * (C₁ * C₂) * ((3 + |s.im|) ^ A₁ * (3 + |s.im|) ^ A₂) := by ring

/-- Closure of `IsTemperedOnStrip` under the direct product `d₁ * d₂` of
`TauCeti.LFunctions.AnalyticLFunctionData` records. -/
theorem isTemperedOnStrip_completed_mul {a b : ℝ}
    {d₁ d₂ : TauCeti.LFunctions.AnalyticLFunctionData}
    (h₁ : IsTemperedOnStrip d₁.completed a b) (h₂ : IsTemperedOnStrip d₂.completed a b) :
    IsTemperedOnStrip (d₁ * d₂).completed a b :=
  isTemperedOnStrip_mul h₁ h₂

/-- Integrability of the quadratic height-decay majorant $t \mapsto (3 + \lvert t \rvert)^{-2}$
over $\mathbb{R}$. -/
theorem integrable_three_add_abs_rpow_neg_two :
    Integrable (fun t : ℝ ↦ (3 + |t|) ^ (-2 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (3 + |t|) ^ (-2 : ℝ)) volume := by
    have hcont : Continuous (fun t : ℝ ↦ (3 + |t|) ^ (-2 : ℝ)) :=
      (continuous_const.add continuous_abs).rpow_const
        (fun t ↦ Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 3 + |t|)))
    exact hcont.aestronglyMeasurable
  refine integrable_inv_one_add_sq.mono' hmeas (Filter.Eventually.of_forall (fun t ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hsq : (3 + |t|) ^ (-2 : ℝ) = ((3 + |t|) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [hsq]
  refine inv_anti₀ (by positivity) ?_
  have ht_abs : 0 ≤ |t| := abs_nonneg t
  have ht_sq : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

/-- **Inverse-Mellin vertical-line integrability**: pairing a polynomially tempered strip function
$\lVert \Lambda(s) \rVert \le M(3 + \lvert \mathrm{Im} s \rvert)^A$ against a rapidly
decaying test weight $\lVert W(s) \rVert \le K(3 + \lvert \mathrm{Im} s \rvert)^{-(A + 2)}$
yields `Complex.VerticalIntegrable` along $\mathrm{Re}(s) = \sigma$ for every $\sigma \in
[a, b]$. -/
theorem verticalIntegrable_of_strip_poly_decay {a b M A K : ℝ} {Λ W : ℂ → ℂ}
    (hΛ : ContinuousOn Λ (Complex.re ⁻¹' Set.Icc a b))
    (hW : ContinuousOn W (Complex.re ⁻¹' Set.Icc a b))
    (hbΛ : ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖Λ s‖ ≤ M * (3 + |s.im|) ^ A)
    (hbW : ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖W s‖ ≤ K * (3 + |s.im|) ^ (-(A + 2)))
    {σ : ℝ} (hσ : σ ∈ Set.Icc a b) :
    Complex.VerticalIntegrable (fun s ↦ Λ s * W s) σ := by
  unfold Complex.VerticalIntegrable
  let line : ℝ → ℂ := fun y ↦ (σ : ℂ) + (y : ℂ) * Complex.I
  have hmaps : MapsTo line Set.univ (Complex.re ⁻¹' Set.Icc a b) := fun y _ ↦ by
    simp [line, hσ]
  have hline_cont : Continuous line :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun y : ℝ ↦ Λ (line y) * W (line y)) :=
    (hΛ.comp_continuous hline_cont (fun y ↦ hmaps (mem_univ y))).mul
      (hW.comp_continuous hline_cont (fun y ↦ hmaps (mem_univ y)))
  have hMK_int : Integrable (fun y : ℝ ↦ |M| * |K| * (3 + |y|) ^ (-2 : ℝ)) :=
    integrable_three_add_abs_rpow_neg_two.const_mul (|M| * |K|)
  refine hMK_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun y ↦ ?_))
  have hre : (line y).re ∈ Set.Icc a b := by simp [line, hσ]
  have him : (line y).im = y := by simp [line]
  have h1 := hbΛ (line y) hre
  have h2 := hbW (line y) hre
  rw [him] at h1 h2
  have hM_nn : 0 ≤ M :=
    nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h1) (Real.rpow_pos_of_pos (by positivity) _)
  have hK_nn : 0 ≤ K :=
    nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h2) (Real.rpow_pos_of_pos (by positivity) _)
  rw [norm_mul, abs_of_nonneg hM_nn, abs_of_nonneg hK_nn]
  calc ‖Λ (line y)‖ * ‖W (line y)‖
      ≤ (M * (3 + |y|) ^ A) * (K * (3 + |y|) ^ (-(A + 2))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hM_nn (Real.rpow_nonneg (by positivity) _))
    _ = M * K * ((3 + |y|) ^ A * (3 + |y|) ^ (-(A + 2))) := by ring
    _ = M * K * (3 + |y|) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (by positivity : 0 < 3 + |y|)]
        congr 2
        ring

/-- **Forward-Mellin uniform vertical-strip bound**: endpoint Mellin integrability of
$\lVert \varphi(y) \rVert (y^{a - 1} + y^{b - 1})$ on $(0, \infty)$ implies Mellin convergence and
uniform boundedness across the entire closed vertical strip $a \le \mathrm{Re}(s) \le b$. -/
theorem mellin_strip_uniform_bound {a b : ℝ} {φ : ℝ → ℂ}
    (hφ : IntegrableOn (fun y : ℝ ↦ ‖φ y‖ * (y ^ (a - 1) + y ^ (b - 1))) (Set.Ioi 0))
    (hmeas : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    {s : ℂ} (hs : s.re ∈ Set.Icc a b) :
    MellinConvergent φ s ∧
      ‖mellin φ s‖ ≤ ∫ y in Set.Ioi 0, ‖φ y‖ * (y ^ (a - 1) + y ^ (b - 1)) := by
  have hpow_meas : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont_on : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) :=
      fun y hy ↦
        (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by
            rw [Complex.ofReal_re]
            exact hy))).continuousWithinAt
    exact hcont_on.aestronglyMeasurable measurableSet_Ioi
  have hint_meas : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • φ y)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hpow_meas.smul hmeas
  have hdom : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(y : ℂ) ^ (s - 1) • φ y‖ ≤ ‖φ y‖ * (y ^ (a - 1) + y ^ (b - 1)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun y hy ↦ ?_)
    have hy0 : 0 < y := hy
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, sub_re, one_re]
    have hy_le : y ^ (s.re - 1) ≤ y ^ (a - 1) + y ^ (b - 1) := by
      rcases le_total y 1 with hy1 | hy1
      · have hmono : y ^ (s.re - 1) ≤ y ^ (a - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith [hs.1])
        have hpos_b : 0 ≤ y ^ (b - 1) := Real.rpow_nonneg hy0.le _
        linarith
      · have hmono : y ^ (s.re - 1) ≤ y ^ (b - 1) :=
          Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hs.2])
        have hpos_a : 0 ≤ y ^ (a - 1) := Real.rpow_nonneg hy0.le _
        linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hy_le (norm_nonneg (φ y))
  have hconv : MellinConvergent φ s := hφ.mono' hint_meas hdom
  refine ⟨hconv, ?_⟩
  rw [mellin]
  exact le_trans (norm_integral_le_integral_norm _) (integral_mono_ae hconv.norm hφ hdom)

/-! ### Section 4: Higher-rank ground realizations and sharpness counterexamples -/

/-- Self-dual degree-$2$ completed factor $\Lambda_{\mathrm{GL}_2}(s) = s(1 - s)$ satisfying
$\Lambda(s) = \Lambda(1 - s)$. -/
def gl2SelfDualFactor (s : ℂ) : ℂ := s * (1 - s)

/-- Self-dual degree-$6$ $\mathrm{GL}_3 \times \mathrm{GL}_2$ completed factor
$\Lambda_{\mathrm{GL}_3 \times \mathrm{GL}_2}(s) = (1 + s(1 - s))^3$. -/
def gl3RankTwoSelfDualFactor (s : ℂ) : ℂ := (1 + s * (1 - s)) ^ 3

/-- `gl2SelfDualFactor` vanishes at $s = 0$. -/
@[scoped simp]
theorem gl2SelfDualFactor_zero :
    gl2SelfDualFactor 0 = 0 := by
  simp [gl2SelfDualFactor]

/-- `gl2SelfDualFactor` is polynomially tempered on every vertical strip $[a, b]$. -/
theorem isTemperedOnStrip_gl2SelfDualFactor (a b : ℝ) :
    IsTemperedOnStrip gl2SelfDualFactor a b := by
  let B : ℝ := max |a| |b| + 1
  have hdiff : Differentiable ℂ gl2SelfDualFactor :=
    differentiable_id.mul ((differentiable_const 1).sub differentiable_id)
  refine ⟨hdiff.diffContOnCl, B ^ 2, 2, sq_nonneg B, by norm_num, fun s hs ↦ ?_⟩
  have hre : |s.re| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨by linarith [hs.1, neg_abs_le a, le_max_left |a| |b|],
      le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  have hs_norm : ‖s‖ ≤ B * (3 + |s.im|) := by
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have ht : 0 ≤ |s.im| := abs_nonneg s.im
    have hB0 : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    dsimp only [B]
    nlinarith
  have h1s_norm : ‖(1 : ℂ) - s‖ ≤ B * (3 + |s.im|) := by
    have htri : ‖(1 : ℂ) - s‖ ≤ 1 + ‖s‖ := by
      simpa using norm_sub_le (1 : ℂ) s
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have ht : 0 ≤ |s.im| := abs_nonneg s.im
    have hB0 : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    dsimp only [B]
    nlinarith
  unfold gl2SelfDualFactor
  rw [norm_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hB_pos : 0 ≤ B * (3 + |s.im|) := by
    dsimp only [B]
    have h1 : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    have h2 : 0 ≤ |s.im| := abs_nonneg s.im
    positivity
  calc ‖s‖ * ‖(1 : ℂ) - s‖
      ≤ (B * (3 + |s.im|)) * (B * (3 + |s.im|)) :=
        mul_le_mul hs_norm h1s_norm (norm_nonneg _) hB_pos
    _ = B ^ 2 * (3 + |s.im|) ^ 2 := by ring

/-- `gl3RankTwoSelfDualFactor` is polynomially tempered on every vertical strip $[a, b]$. -/
theorem isTemperedOnStrip_gl3RankTwoSelfDualFactor (a b : ℝ) :
    IsTemperedOnStrip gl3RankTwoSelfDualFactor a b := by
  have h1 : IsTemperedOnStrip (fun s ↦ 1 + gl2SelfDualFactor s) a b := by
    obtain ⟨hd, M, A, hM, hA, hbd⟩ := isTemperedOnStrip_gl2SelfDualFactor a b
    refine ⟨diffContOnCl_const.add hd, 1 + M, A, by positivity, hA, fun s hs ↦ ?_⟩
    have htri : ‖(1 : ℂ) + gl2SelfDualFactor s‖ ≤ 1 + ‖gl2SelfDualFactor s‖ := by
      simpa using norm_add_le (1 : ℂ) (gl2SelfDualFactor s)
    have hpow1 : 1 ≤ (3 + |s.im|) ^ A :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) hA
    have hbd_s := hbd s hs
    calc ‖(1 : ℂ) + gl2SelfDualFactor s‖
        ≤ 1 + ‖gl2SelfDualFactor s‖ := htri
      _ ≤ 1 + M * (3 + |s.im|) ^ A := by linarith
      _ ≤ (3 + |s.im|) ^ A + M * (3 + |s.im|) ^ A := by linarith
      _ = (1 + M) * (3 + |s.im|) ^ A := by ring
  have h2 := isTemperedOnStrip_mul h1 h1
  have h3 := isTemperedOnStrip_mul h2 h1
  have heq : gl3RankTwoSelfDualFactor =
      fun s ↦ ((1 + gl2SelfDualFactor s) * (1 + gl2SelfDualFactor s)) *
        (1 + gl2SelfDualFactor s) := by
    funext s
    unfold gl3RankTwoSelfDualFactor gl2SelfDualFactor
    ring
  rw [heq]
  exact h3

/-- **Sharpness Counterexample (a)**: entire function
$g(s) = \exp(\exp(-i\pi(s - 1/2)))$ at the critical Phragmén–Lindelöf double-exponential growth
rate $c = \pi = \pi / (1 - 0)$ on $0 \le \mathrm{Re}(s) \le 1$. -/
noncomputable def criticalStripCounterexample (s : ℂ) : ℂ :=
  Complex.exp (Complex.exp (-Complex.I * (Real.pi : ℂ) * (s - 1 / 2)))

/-- `criticalStripCounterexample` is entire on $\mathbb{C}$. -/
theorem differentiable_criticalStripCounterexample :
    Differentiable ℂ criticalStripCounterexample := by
  unfold criticalStripCounterexample
  exact (((differentiable_const (-Complex.I * (Real.pi : ℂ))).mul
    (differentiable_id.sub_const (1 / 2))).cexp).cexp

private lemma inner_exp_re_eq (s : ℂ) :
    (Complex.exp (-Complex.I * (Real.pi : ℂ) * (s - 1 / 2))).re =
      Real.exp (Real.pi * s.im) * Real.cos (Real.pi * (s.re - 1 / 2)) := by
  let z : ℂ := -Complex.I * (Real.pi : ℂ) * (s - 1 / 2)
  have hz_re : z.re = Real.pi * s.im := by
    dsimp only [z]
    simp only [mul_re, neg_re, I_re, ofReal_re, neg_zero, zero_mul, neg_im, I_im, ofReal_im,
      mul_zero, sub_zero, sub_re, sub_im, one_div]
    norm_num
  have hz_im : z.im = -(Real.pi * (s.re - 1 / 2)) := by
    dsimp only [z]
    simp only [mul_im, neg_re, I_re, ofReal_re, neg_zero, neg_im, I_im, ofReal_im,
      mul_zero, sub_re, sub_im, one_div]
    norm_num
  change (Complex.exp z).re = _
  rw [Complex.exp_re, hz_re, hz_im, Real.cos_neg]

/-- Along the left boundary line $\mathrm{Re}(s) = 0$,
$\lVert g(s) \rVert = 1$ identically. -/
theorem norm_criticalStripCounterexample_re_zero (s : ℂ) (hs : s.re = 0) :
    ‖criticalStripCounterexample s‖ = 1 := by
  unfold criticalStripCounterexample
  rw [Complex.norm_exp, inner_exp_re_eq, hs]
  have harg : Real.pi * ((0 : ℝ) - 1 / 2) = -(Real.pi / 2) := by ring
  rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.exp_zero]

/-- Along the right boundary line $\mathrm{Re}(s) = 1$,
$\lVert g(s) \rVert = 1$ identically. -/
theorem norm_criticalStripCounterexample_re_one (s : ℂ) (hs : s.re = 1) :
    ‖criticalStripCounterexample s‖ = 1 := by
  unfold criticalStripCounterexample
  rw [Complex.norm_exp, inner_exp_re_eq, hs]
  have harg : Real.pi * ((1 : ℝ) - 1 / 2) = Real.pi / 2 := by ring
  rw [harg, Real.cos_pi_div_two, mul_zero, Real.exp_zero]

/-- For every $s \in \mathbb{C}$, `criticalStripCounterexample` satisfies the critical
double-exponential bound $\lVert g(s) \rVert \le \exp(\exp(\pi \lvert \mathrm{Im} s
\rvert))$ at $c = \pi$. -/
theorem norm_criticalStripCounterexample_le_critical_rate (s : ℂ) :
    ‖criticalStripCounterexample s‖ ≤ Real.exp (Real.exp (Real.pi * |s.im|)) := by
  unfold criticalStripCounterexample
  rw [Complex.norm_exp, inner_exp_re_eq, Real.exp_le_exp]
  have hcos : Real.cos (Real.pi * (s.re - 1 / 2)) ≤ 1 := Real.cos_le_one _
  have hexp_le : Real.exp (Real.pi * s.im) ≤ Real.exp (Real.pi * |s.im|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self s.im) Real.pi_pos.le)
  calc Real.exp (Real.pi * s.im) * Real.cos (Real.pi * (s.re - 1 / 2))
      ≤ Real.exp (Real.pi * s.im) * 1 :=
        mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
    _ = Real.exp (Real.pi * s.im) := mul_one _
    _ ≤ Real.exp (Real.pi * |s.im|) := hexp_le

/-- Along the central line $s = 1/2 + i t$, $\lVert g(1/2 + i t) \rVert = \exp(\exp(\pi t))$. -/
theorem norm_criticalStripCounterexample_half_add_I (t : ℝ) :
    ‖criticalStripCounterexample ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ =
      Real.exp (Real.exp (Real.pi * t)) := by
  unfold criticalStripCounterexample
  rw [Complex.norm_exp, inner_exp_re_eq]
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [hre, him, sub_self, mul_zero, Real.cos_zero, mul_one]

/-- Despite being entire and having $\lVert g(s) \rVert = 1$ on both boundary lines
$\mathrm{Re}(s) = 0, 1$, `criticalStripCounterexample` is **not** polynomially tempered on
$[0, 1]$, proving sharpness of $c < \pi / (b - a)$ in
`phragmen_lindelof_polynomial_vertical_strip`. -/
theorem not_isTemperedOnStrip_criticalStripCounterexample :
    ¬ IsTemperedOnStrip criticalStripCounterexample 0 1 := by
  rintro ⟨_, M, A, hM, _, hbd⟩
  let k : ℕ := ⌈A⌉₊ + 1
  let fac1 : ℝ := ((k + 1).factorial : ℝ)
  have hfac1_pos : 0 < fac1 := by
    dsimp only [fac1]
    exact_mod_cast Nat.factorial_pos (k + 1)
  let t : ℝ := max (M + 1) (fac1 + 3)
  have ht_pos : 3 ≤ t := by
    dsimp only [t]
    linarith [le_max_right (M + 1) (fac1 + 3)]
  have hs_mem : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re ∈ Set.Icc (0 : ℝ) 1 := by
    simp
    norm_num
  have hle := hbd ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) hs_mem
  rw [norm_criticalStripCounterexample_half_add_I] at hle
  have him : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [him, abs_of_nonneg (by linarith : 0 ≤ t)] at hle
  let X : ℝ := Real.exp (Real.pi * t)
  have hX_pos : 0 < X := Real.exp_pos (Real.pi * t)
  have hexp1 : 3 + t < X := by
    dsimp only [X]
    have hlin : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := Real.add_one_le_exp (Real.pi * t)
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hpow_le : (3 + t) ^ A ≤ X ^ (k - 1) := by
    have hA_le : A ≤ ((k - 1 : ℕ) : ℝ) := by
      dsimp only [k]
      simp [Nat.le_ceil]
    have h1 : (3 + t) ^ A ≤ (3 + t) ^ (k - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hA_le
    have h2 : (3 + t) ^ (k - 1) ≤ X ^ (k - 1) :=
      pow_le_pow_left₀ (by linarith) hexp1.le (k - 1)
    exact le_trans h1 h2
  have hX_gt_M : M < X := by
    dsimp only [X]
    have hlin : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := Real.add_one_le_exp (Real.pi * t)
    have htM : M + 1 ≤ t := le_max_left (M + 1) (fac1 + 3)
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hX_gt_fac1 : fac1 < X := by
    dsimp only [X]
    have hlin : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := Real.add_one_le_exp (Real.pi * t)
    have htf : fac1 + 3 ≤ t := le_max_right (M + 1) (fac1 + 3)
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hk_sub : k - 1 + 1 = k := by
    dsimp only [k]
    omega
  have hM_lt_Xk : M * (3 + t) ^ A < X ^ k := by
    calc M * (3 + t) ^ A
        ≤ M * X ^ (k - 1) := mul_le_mul_of_nonneg_left hpow_le hM
      _ < X * X ^ (k - 1) := mul_lt_mul_of_pos_right hX_gt_M (pow_pos hX_pos _)
      _ = X ^ k := by rw [← pow_succ', hk_sub]
  have hXk_lt_expX : X ^ k < Real.exp X := by
    have hseries := Real.pow_div_factorial_le_exp X hX_pos.le (k + 1)
    rw [div_le_iff₀ hfac1_pos] at hseries
    have hmul_lt : X ^ k * fac1 < Real.exp X * fac1 := by
      calc X ^ k * fac1
          < X ^ k * X := mul_lt_mul_of_pos_left hX_gt_fac1 (pow_pos hX_pos k)
        _ = X ^ (k + 1) := (pow_succ X k).symm
        _ ≤ Real.exp X * fac1 := hseries
    exact lt_of_mul_lt_mul_right hmul_lt hfac1_pos.le
  have hcontra : M * (3 + t) ^ A < Real.exp X := lt_trans hM_lt_Xk hXk_lt_expX
  dsimp only [X] at hcontra
  linarith

/-- **Sharpness Counterexample (b)**: boundary conductor factor $q^{n k r (1 + \delta)/2}$ of a
ramified-at-$S$ depth-$r$ twist $\tau_r$ whose prime-to-$S$ conductor is $1$. -/
noncomputable def ramifiedTwistBoundaryValue (q : ℝ) (n k r : ℕ) (δ : ℝ) : ℝ :=
  q ^ (((n * k * r : ℕ) : ℝ) * ((1 + δ) / 2))

/-- Dropping $S$-unramifiedness allows twists of prime-to-$S$ conductor $1$ whose completed
boundary factor `ramifiedTwistBoundaryValue q n k r δ` exceeds every bound $B \in \mathbb{R}$. -/
theorem unbounded_ramified_at_S_twists {q δ : ℝ} {n k : ℕ}
    (hq : 2 ≤ q) (hδ : 0 < δ) (hn : 2 ≤ n) (hk : 1 ≤ k) (B : ℝ) :
    ∃ r : ℕ, B < ramifiedTwistBoundaryValue q n k r δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  let r : ℕ := ⌈(|B| + 1) / (δ * Real.log 2)⌉₊ + 1
  refine ⟨r, ?_⟩
  unfold ramifiedTwistBoundaryValue
  have hnk : 2 ≤ n * k := by nlinarith
  have hnkr : (2 * r : ℝ) ≤ ((n * k * r : ℕ) : ℝ) := by
    have hnat : 2 * r ≤ n * k * r := Nat.mul_le_mul_right r hnk
    exact_mod_cast hnat
  have hexp_ge : (r : ℝ) * δ ≤ ((n * k * r : ℕ) : ℝ) * ((1 + δ) / 2) := by
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hq1 : 1 ≤ q := by linarith
  have hpow1 : 2 ^ ((r : ℝ) * δ) ≤ q ^ ((r : ℝ) * δ) :=
    Real.rpow_le_rpow (by norm_num) hq (mul_nonneg (Nat.cast_nonneg r) hδ.le)
  have hpow2 : q ^ ((r : ℝ) * δ) ≤ q ^ (((n * k * r : ℕ) : ℝ) * ((1 + δ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 hexp_ge
  have hexp_eq : (2 : ℝ) ^ ((r : ℝ) * δ) = Real.exp ((r : ℝ) * (δ * Real.log 2)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    congr 1
    ring
  have hlin : (r : ℝ) * (δ * Real.log 2) + 1 ≤ Real.exp ((r : ℝ) * (δ * Real.log 2)) :=
    Real.add_one_le_exp _
  have hr_gt : (|B| + 1) / (δ * Real.log 2) < (r : ℝ) := by
    dsimp only [r]
    push_cast
    linarith [Nat.le_ceil ((|B| + 1) / (δ * Real.log 2))]
  have hmul_gt : |B| + 1 < (r : ℝ) * (δ * Real.log 2) := (div_lt_iff₀ hrate).mp hr_gt
  have hB_le : B ≤ |B| := le_abs_self B
  linarith [le_trans hpow1 hpow2, hexp_eq]

/-- Local pair conductor exactness for deeply ramified twists at a place $v_0 \in S$: if every
coordinate break of $\tau_r$ equals $r > \max_i c_{1, i}$, then the ultrametric non-cancellation
law forces exact local pair conductor exponent $n k r$. -/
theorem ramified_at_S_conductor_blowup {n k : ℕ} {c₁ : Fin n → ℝ} {r : ℝ}
    {c₁₂ : Fin n × Fin k → ℝ} (hc₁ : ∀ i, c₁ i < r)
    (hultr : ∀ i j, c₁ i ≠ r → c₁₂ (i, j) = max (c₁ i) r) :
    (∑ p : Fin n × Fin k, c₁₂ p) = (n : ℝ) * (k : ℝ) * r := by
  have hdisj : ∀ i (j : Fin k), c₁ i ≠ (fun _ : Fin k ↦ r) j := fun i _ ↦ (hc₁ i).ne
  rw [bushnell_henniart_eq_of_disjoint_slopes (c₂ := fun _ : Fin k ↦ r) hdisj hultr,
    pairUpperConductorExponent_def]
  simp only [pairMaxSlope_apply]
  have hmax : ∀ i : Fin n, max (c₁ i) r = r := fun i ↦ max_eq_right (hc₁ i).le
  simp only [hmax, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end NumberTheory.LFunctions
