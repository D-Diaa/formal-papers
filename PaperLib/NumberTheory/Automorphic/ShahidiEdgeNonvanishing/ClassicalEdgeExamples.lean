module

public import PaperLib.NumberTheory.LanglandsTrace.CongruenceScattering
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Classical Global Realizations of Langlands–Shahidi Edge Non-Vanishing

This module formalizes concrete, unconditional global realizations of Langlands–Shahidi edge
non-vanishing, tempered unitarity, and self-dual origin dichotomies over $\mathbb{Q}$ under
standard Lean axioms:

1. **Global $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ Completed Scattering Ratio and Shifted
   Fourier–Whittaker Factor**:
   - `sl2CompletedScattering (s : ℂ) := completedRiemannZeta s / completedRiemannZeta (s + 1)`
     and `invCompletedZetaShift (s : ℂ) := (completedRiemannZeta (1 + s))⁻¹`.
   - Functional equation `sl2CompletedScattering s * sl2CompletedScattering (-s) = 1` away from
     zeros of $\Lambda$, conjugation symmetry, unconditional non-vanishing and unitarity
     `‖sl2CompletedScattering (I * t)‖ = 1` for every $t \in \mathbb{R} \setminus \{0\}$, the
     self-dual removable limit `Tendsto sl2CompletedScattering (𝓝[≠] 0) (𝓝 (-1))`, and the
     Fourier–Whittaker zero `Tendsto invCompletedZetaShift (𝓝[≠] 0) (𝓝 0)` versus non-vanishing
     for $t \neq 0$.

2. **Congruence Eisenstein Scattering Determinant in Shahidi Normalization**:
   - `congruenceShahidiScattering h Q s := AutomorphicForm.scatteringDet h Q ((1 + s) / 2)`.
   - Analyticity on $\{\mathrm{Re}(s) \ge 0\} \setminus \{1\}$, origin evaluation
     `congruenceShahidiScattering h Q 0 = -1`, tempered unitarity
     `‖congruenceShahidiScattering h Q (I * t)‖ = 1` for all $t \in \mathbb{R}$, vanishing
     meromorphic order `meromorphicOrderAt ... (I * t) = 0` (hence `0 ≤ meromorphicOrderAt`), and
     non-analyticity at the residual Eisenstein point $s = 1$.

3. **Isobaric Principal-Series Rankin–Selberg Edge Non-Vanishing on
   $\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$**:
   - `isobaricRankinSelbergL χ ψ w := ∏ a, ∏ b, DirichletCharacter.LFunction (χ a * (ψ b)⁻¹) w`.
   - Unconditional edge non-vanishing at $w = 1 + i t$ for all $t \neq 0$, and entireness plus
     full edge non-vanishing for all $t \in \mathbb{R}$ (including $t = 0$) whenever
     `∀ a b, χ a ≠ ψ b`.

4. **Two-Step $\mathrm{Sp}_4$ Siegel Parabolic ($m = 2$) Edge Non-Vanishing and $t = 0$
   Sharpness**:
   - `siegelStandardL`, `siegelExteriorL`, and `siegelTwoStepDenominator`.
   - Unconditional non-vanishing of both step factors at $s = i t$ for all $t \neq 0$, regular
     entire non-vanishing across all $t \in \mathbb{R}$ when $\chi_1 \neq 1$, $\chi_2 \neq 1$,
     and $\chi_1 \chi_2 \neq 1$ (instantiated on $(\chi_8, \chi_8') \bmod 8$), and the genuine
     $r_2 = \wedge^2 \mathrm{std}_2$ pole at $s = 0$ for non-trivial quadratic characters
     $\chi^2 = 1$ (instantiated on $\chi_4 \bmod 4$).

## References

* R. P. Langlands, *Euler Products*, Yale Mathematical Monographs 1, Yale University Press, 1971.
* R. P. Langlands, *On the Functional Equations Satisfied by Eisenstein Series*, Lecture Notes in
  Mathematics 544, Springer, 1976.
* F. Shahidi, *On certain $L$-functions*, Amer. J. Math. **103** (1981), 297–355.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), 499–558.
* S. Gelbart and F. Shahidi, *Analytic Properties of Automorphic $L$-Functions*, Academic Press,
  1988.
-/

@[expose] public section

namespace AutomorphicForm.LanglandsShahidi.EdgeExamples

open Complex ComplexConjugate Filter Set
open scoped Real Topology

/-! ### Punctured-Neighborhood Asymptotic Helpers -/

/-- If `s ↦ c * s * f s` converges on `𝓝[≠] 0` to a non-zero residue `L` with `c ≠ 0`, then
`‖f s‖` tends to `+∞` along `𝓝[≠] 0`. -/
private lemma tendsto_norm_atTop_of_linear_residue {f : ℂ → ℂ} {c L : ℂ}
    (hc : c ≠ 0) (hL : L ≠ 0)
    (hlim : Tendsto (fun s : ℂ ↦ c * s * f s) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun s : ℂ ↦ ‖f s‖) (𝓝[≠] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let M : ℝ := max B 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hBM : B ≤ M := le_max_left B 1
  have hev1 : ∀ᶠ s : ℂ in 𝓝[≠] 0, ‖L‖ / 2 < ‖c * s * f s‖ :=
    hlim.norm (Ioi_mem_nhds (half_lt_self hLpos))
  have hδpos : 0 < (‖L‖ / 2) / (‖c‖ * M) :=
    div_pos (half_pos hLpos) (mul_pos hcpos hMpos)
  have hs_zero : Tendsto (fun s : ℂ ↦ ‖s‖) (𝓝[≠] 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℂ ↦ s) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_id : Continuous (fun s : ℂ ↦ s)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [norm_zero] using hid.norm
  have hev2 : ∀ᶠ s : ℂ in 𝓝[≠] 0, ‖s‖ < (‖L‖ / 2) / (‖c‖ * M) :=
    hs_zero (Iio_mem_nhds hδpos)
  filter_upwards [self_mem_nhdsWithin, hev1, hev2] with s hs h1 h2
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [norm_mul, norm_mul] at h1
  have hcs_pos : 0 < ‖c‖ * ‖s‖ := mul_pos hcpos hspos
  have hlt_prod : (‖c‖ * ‖s‖) * M < ‖L‖ / 2 := by
    have hmul := mul_lt_mul_of_pos_right h2 (mul_pos hcpos hMpos)
    rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hcpos hMpos))] at hmul
    linarith
  have hM_le : M ≤ ‖f s‖ := by
    by_contra hlt
    have hlt' : ‖f s‖ < M := lt_of_not_ge hlt
    have hbad : ‖c‖ * ‖s‖ * ‖f s‖ < (‖c‖ * ‖s‖) * M :=
      mul_lt_mul_of_pos_left hlt' hcs_pos
    linarith
  exact le_trans hBM hM_le

/-- If `s ↦ c * s * f s` converges on `𝓝[≠] 0` to a non-zero limit `L`, then `f` cannot be
complex-analytic at `0`. -/
private lemma not_analyticAt_zero_of_linear_residue {f : ℂ → ℂ} {c L : ℂ}
    (hL : L ≠ 0)
    (hlim : Tendsto (fun s : ℂ ↦ c * s * f s) (𝓝[≠] 0) (𝓝 L)) :
    ¬ AnalyticAt ℂ f 0 := by
  intro han
  have hcont : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) :=
    han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcs : Tendsto (fun s : ℂ ↦ c * s) (𝓝[≠] 0) (𝓝 (c * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun s : ℂ ↦ c * s * f s) (𝓝[≠] 0) (𝓝 (c * 0 * f 0)) :=
    hcs.mul hcont
  rw [mul_zero, zero_mul] at hmul
  exact hL (tendsto_nhds_unique hlim hmul)

/-- For any non-zero real shift `t ≠ 0`, `1 + I * t ≠ 1`. -/
private lemma one_add_I_mul_ne_one {t : ℝ} (ht : t ≠ 0) :
    (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, one_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul,
    zero_add] at him
  exact ht him

/-! ### Global $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ Completed Scattering Ratio -/

/-- The global spherical principal-series intertwining ratio on
$\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ in Shahidi's normalization, defined by
$c_{\mathrm{SL}_2}(s) = \Lambda(s) / \Lambda(s + 1)$
(`\label{def:edge-sl2-completed-scattering}`). -/
noncomputable def sl2CompletedScattering (s : ℂ) : ℂ :=
  completedRiemannZeta s / completedRiemannZeta (s + 1)

/-- Defining formula for `sl2CompletedScattering`. -/
lemma sl2CompletedScattering_def (s : ℂ) :
    sl2CompletedScattering s = completedRiemannZeta s / completedRiemannZeta (s + 1) :=
  rfl

/-- The normalized Fourier–Whittaker reciprocal factor $W_0(s) = \Lambda(1 + s)^{-1}$ governing
non-constant Fourier modes of the spherical $\mathrm{SL}_2(\mathbb{Z})$-Eisenstein series along
$\mathrm{Re}(s) = 0$ (`\label{def:edge-sl2-completed-scattering}`). -/
noncomputable def invCompletedZetaShift (s : ℂ) : ℂ :=
  (completedRiemannZeta (1 + s))⁻¹

/-- Defining formula for `invCompletedZetaShift`. -/
lemma invCompletedZetaShift_def (s : ℂ) :
    invCompletedZetaShift s = (completedRiemannZeta (1 + s))⁻¹ :=
  rfl

/-- Factorization of `sl2CompletedScattering` into `completedRiemannZeta` times the normalized
Fourier–Whittaker factor `invCompletedZetaShift` (`\label{prop:edge-sl2-functional-conj}`). -/
theorem sl2CompletedScattering_eq_mul_invCompletedZetaShift (s : ℂ) :
    sl2CompletedScattering s = completedRiemannZeta s * invCompletedZetaShift s := by
  rw [sl2CompletedScattering_def, invCompletedZetaShift_def, add_comm (1 : ℂ) s, div_eq_mul_inv]

/-- Conjugation symmetry $c_{\mathrm{SL}_2}(\overline{s}) = \overline{c_{\mathrm{SL}_2}(s)}$
(`\label{prop:edge-sl2-functional-conj}`). -/
@[simp]
theorem sl2CompletedScattering_conj (s : ℂ) :
    sl2CompletedScattering (starRingEnd ℂ s) = starRingEnd ℂ (sl2CompletedScattering s) := by
  rw [sl2CompletedScattering_def, sl2CompletedScattering_def, map_div₀]
  have hshift : starRingEnd ℂ s + 1 = starRingEnd ℂ (s + 1) := by
    rw [map_add, map_one]
  rw [hshift, completedRiemannZeta_conj, completedRiemannZeta_conj]

/-- Conjugation symmetry $W_0(\overline{s}) = \overline{W_0(s)}$ of the shifted Fourier–Whittaker
reciprocal factor (`\label{prop:edge-sl2-functional-conj}`). -/
@[simp]
theorem invCompletedZetaShift_conj (s : ℂ) :
    invCompletedZetaShift (starRingEnd ℂ s) = starRingEnd ℂ (invCompletedZetaShift s) := by
  rw [invCompletedZetaShift_def, invCompletedZetaShift_def, map_inv₀]
  have hshift : (1 : ℂ) + starRingEnd ℂ s = starRingEnd ℂ (1 + s) := by
    rw [map_add, map_one]
  rw [hshift, completedRiemannZeta_conj]

/-- Reflected functional identity $\Lambda(-s) = \Lambda(s + 1)$ deduced from
`completedRiemannZeta_one_sub` at $s + 1$. -/
lemma completedRiemannZeta_neg_eq_add_one (s : ℂ) :
    completedRiemannZeta (-s) = completedRiemannZeta (s + 1) := by
  have hsub : (1 : ℂ) - (s + 1) = -s := by ring
  rw [← hsub]
  exact completedRiemannZeta_one_sub (s + 1)

/-- Functional equation $c_{\mathrm{SL}_2}(s)\, c_{\mathrm{SL}_2}(-s) = 1$ whenever
$\Lambda(s) \neq 0$ and $\Lambda(s + 1) \neq 0$ (`\label{prop:edge-sl2-functional-conj}`). -/
theorem sl2CompletedScattering_mul_neg {s : ℂ}
    (hs : completedRiemannZeta s ≠ 0)
    (hs1 : completedRiemannZeta (s + 1) ≠ 0) :
    sl2CompletedScattering s * sl2CompletedScattering (-s) = 1 := by
  rw [sl2CompletedScattering_def, sl2CompletedScattering_def]
  have hneg : completedRiemannZeta (-s) = completedRiemannZeta (s + 1) :=
    completedRiemannZeta_neg_eq_add_one s
  have hneg1 : completedRiemannZeta (-s + 1) = completedRiemannZeta s := by
    have h1 : -s + 1 = 1 - s := by ring
    rw [h1, completedRiemannZeta_one_sub]
  rw [hneg, hneg1, div_mul_div_comm, mul_comm (completedRiemannZeta s)]
  exact div_self (mul_ne_zero hs1 hs)

/-- Reflected formulation of the functional equation
$c_{\mathrm{SL}_2}(s)\, c_{\mathrm{SL}_2}(-s) = 1$ under $\Lambda(-s) \neq 0$ and
$\Lambda(1 - s) \neq 0$ (`\label{prop:edge-sl2-functional-conj}`). -/
theorem sl2CompletedScattering_mul_neg_of_one_sub {s : ℂ}
    (hneg : completedRiemannZeta (-s) ≠ 0)
    (hone : completedRiemannZeta (1 - s) ≠ 0) :
    sl2CompletedScattering s * sl2CompletedScattering (-s) = 1 := by
  have hs : completedRiemannZeta s ≠ 0 := by
    rwa [completedRiemannZeta_one_sub] at hone
  have hs1 : completedRiemannZeta (s + 1) ≠ 0 := by
    rwa [← completedRiemannZeta_neg_eq_add_one]
  exact sl2CompletedScattering_mul_neg hs hs1

/-- Exact necessary and sufficient characterization of
$c_{\mathrm{SL}_2}(s)\, c_{\mathrm{SL}_2}(-s) = 1$ (`\label{prop:edge-sl2-functional-conj}`). -/
theorem sl2CompletedScattering_mul_neg_eq_one_iff (s : ℂ) :
    sl2CompletedScattering s * sl2CompletedScattering (-s) = 1 ↔
      completedRiemannZeta s ≠ 0 ∧ completedRiemannZeta (s + 1) ≠ 0 := by
  constructor
  · intro hprod
    constructor
    · intro hs0
      rw [sl2CompletedScattering_def, hs0, zero_div, zero_mul] at hprod
      exact zero_ne_one hprod
    · intro hs10
      rw [sl2CompletedScattering_def, hs10, div_zero, zero_mul] at hprod
      exact zero_ne_one hprod
  · rintro ⟨hs, hs1⟩
    exact sl2CompletedScattering_mul_neg hs hs1

/-- Unconditional non-vanishing of the Riemann zeta function along $\mathrm{Re}(w) = 1$:
$\zeta(1 + i t) \neq 0$ for every $t \in \mathbb{R}$
(`\label{thm:edge-sl2-unitarity-imag-axis}`). -/
theorem riemannZeta_one_add_imagAxis_ne_zero (t : ℝ) :
    riemannZeta (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_le_re ?_
  simp

/-- Unconditional non-vanishing of the completed Riemann zeta function along the punctured edge
line $1 + i t$ ($t \neq 0$): $\Lambda(1 + i t) \neq 0$
(`\label{thm:edge-sl2-unitarity-imag-axis}`). -/
theorem completedRiemannZeta_one_add_imagAxis_ne_zero {t : ℝ} (ht : t ≠ 0) :
    completedRiemannZeta (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  let w : ℂ := 1 + Complex.I * (t : ℂ)
  have hw_ne1 : w ≠ 1 := one_add_I_mul_ne_one ht
  have hw_re : 0 < w.re := by simp [w]
  have hw_ne0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hw_re
    exact lt_irrefl 0 hw_re
  have hzeta : riemannZeta w ≠ 0 := by
    rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1)]
    exact DirichletCharacter.LFunction_ne_zero_of_re_eq_one 1 (by simp [w]) (.inr hw_ne1)
  have hdef : riemannZeta w = completedRiemannZeta w / Complex.Gammaℝ w :=
    riemannZeta_def_of_ne_zero hw_ne0
  intro hcomp0
  rw [hcomp0, zero_div] at hdef
  exact hzeta hdef

/-- Conjugation-functional bridge $\Lambda(i t) = \overline{\Lambda(1 + i t)}$ for all
$t \in \mathbb{R}$. -/
lemma completedRiemannZeta_imagAxis_eq_conj_one_add (t : ℝ) :
    completedRiemannZeta (Complex.I * (t : ℂ)) =
      starRingEnd ℂ (completedRiemannZeta (1 + Complex.I * (t : ℂ))) := by
  have hconj : (1 : ℂ) - Complex.I * (t : ℂ) = starRingEnd ℂ (1 + Complex.I * (t : ℂ)) := by
    simp [sub_eq_add_neg]
  rw [← completedRiemannZeta_one_sub (Complex.I * (t : ℂ)), hconj, completedRiemannZeta_conj]

/-- Unconditional non-vanishing $\Lambda(i t) \neq 0$ along the punctured imaginary axis
($t \neq 0$) (`\label{thm:edge-sl2-unitarity-imag-axis}`). -/
theorem completedRiemannZeta_imagAxis_ne_zero {t : ℝ} (ht : t ≠ 0) :
    completedRiemannZeta (Complex.I * (t : ℂ)) ≠ 0 := by
  rw [completedRiemannZeta_imagAxis_eq_conj_one_add]
  intro h0
  have h1 := congrArg (starRingEnd ℂ) h0
  rw [Complex.conj_conj, map_zero] at h1
  exact completedRiemannZeta_one_add_imagAxis_ne_zero ht h1

/-- Complex differentiability of `sl2CompletedScattering` at every non-zero point $i t$ ($t \neq 0$)
on the imaginary axis (`\label{thm:edge-sl2-unitarity-imag-axis}`). -/
theorem differentiableAt_sl2CompletedScattering_imagAxis {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ sl2CompletedScattering (Complex.I * (t : ℂ)) := by
  have hit0 : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hit1 : Complex.I * (t : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hshift0 : Complex.I * (t : ℂ) + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hshift1 : Complex.I * (t : ℂ) + 1 ≠ 1 := by
    rw [add_comm]
    exact one_add_I_mul_ne_one ht
  have hnum : DifferentiableAt ℂ completedRiemannZeta (Complex.I * (t : ℂ)) :=
    differentiableAt_completedZeta hit0 hit1
  have hden : DifferentiableAt ℂ (fun s : ℂ ↦ completedRiemannZeta (s + 1)) (Complex.I * (t : ℂ)) :=
    (differentiableAt_completedZeta hshift0 hshift1).comp (Complex.I * (t : ℂ))
      (differentiableAt_id.add (differentiableAt_const 1))
  have hden_ne : completedRiemannZeta (Complex.I * (t : ℂ) + 1) ≠ 0 := by
    rw [add_comm]
    exact completedRiemannZeta_one_add_imagAxis_ne_zero ht
  exact hnum.div hden hden_ne

/-- Unconditional functional equation $c_{\mathrm{SL}_2}(i t)\, c_{\mathrm{SL}_2}(-i t) = 1$ along
the punctured imaginary axis ($t \neq 0$) (`\label{thm:edge-sl2-unitarity-imag-axis}`). -/
theorem sl2CompletedScattering_mul_neg_imagAxis {t : ℝ} (ht : t ≠ 0) :
    sl2CompletedScattering (Complex.I * (t : ℂ)) *
      sl2CompletedScattering (-(Complex.I * (t : ℂ))) = 1 := by
  refine sl2CompletedScattering_mul_neg (completedRiemannZeta_imagAxis_ne_zero ht) ?_
  rw [add_comm]
  exact completedRiemannZeta_one_add_imagAxis_ne_zero ht

/-- Exact tempered unitarity `‖sl2CompletedScattering (I * t)‖ = 1` for every non-zero real
parameter $t \neq 0$ (`\label{thm:edge-sl2-unitarity-imag-axis}`). -/
theorem norm_sl2CompletedScattering_imagAxis {t : ℝ} (ht : t ≠ 0) :
    ‖sl2CompletedScattering (Complex.I * (t : ℂ))‖ = 1 := by
  rw [sl2CompletedScattering_def, norm_div, completedRiemannZeta_imagAxis_eq_conj_one_add,
    Complex.norm_conj, add_comm (Complex.I * (t : ℂ)) 1]
  exact div_self (norm_ne_zero_iff.mpr (completedRiemannZeta_one_add_imagAxis_ne_zero ht))

/-- Non-vanishing of `sl2CompletedScattering` along the punctured imaginary axis ($t \neq 0$). -/
theorem sl2CompletedScattering_imagAxis_ne_zero {t : ℝ} (ht : t ≠ 0) :
    sl2CompletedScattering (Complex.I * (t : ℂ)) ≠ 0 := by
  intro h0
  have hnorm := norm_sl2CompletedScattering_imagAxis ht
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-! ### Self-Dual Limit at $s = 0$ and Shifted Fourier–Whittaker Boundary Behavior -/

/-- Punctured-origin polar limit $\lim_{s \to 0, s \neq 0} s \Lambda(s) = -1$ proved from
`completedRiemannZeta_eq` (`\label{thm:edge-sl2-origin-limits}`). -/
theorem tendsto_mul_completedRiemannZeta_zero :
    Tendsto (fun s : ℂ ↦ s * completedRiemannZeta s) (𝓝[≠] 0) (𝓝 (-1)) := by
  let g : ℂ → ℂ := fun s ↦ s * completedRiemannZeta₀ s - 1 - s / (1 - s)
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun s : ℂ ↦ s * completedRiemannZeta₀ s) 0 :=
      continuousAt_id.mul differentiable_completedZeta₀.continuous.continuousAt
    have h2 : ContinuousAt (fun s : ℂ ↦ s / (1 - s)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact (h1.sub continuousAt_const).sub h2
  have hg0 : g 0 = -1 := by
    simp [g]
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 (-1)) := by
    rw [← hg0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [g, completedRiemannZeta_eq]
  rw [mul_sub, mul_sub, mul_one_div_cancel hs, mul_one_div]

/-- Punctured-origin polar limit $\lim_{s \to 0, s \neq 0} s \Lambda(s + 1) = 1$ proved from
`completedRiemannZeta_eq` (`\label{thm:edge-sl2-origin-limits}`). -/
theorem tendsto_mul_completedRiemannZeta_add_one_zero :
    Tendsto (fun s : ℂ ↦ s * completedRiemannZeta (s + 1)) (𝓝[≠] 0) (𝓝 1) := by
  let g : ℂ → ℂ := fun s ↦ s * completedRiemannZeta₀ (s + 1) - s / (s + 1) + 1
  have hg_cont : ContinuousAt g 0 := by
    have hcomp : ContinuousAt (fun s : ℂ ↦ completedRiemannZeta₀ (s + 1)) 0 :=
      differentiable_completedZeta₀.continuous.continuousAt.comp
        (continuousAt_id.add continuousAt_const)
    have h1 : ContinuousAt (fun s : ℂ ↦ s * completedRiemannZeta₀ (s + 1)) 0 :=
      continuousAt_id.mul hcomp
    have h2 : ContinuousAt (fun s : ℂ ↦ s / (s + 1)) 0 :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num)
    exact (h1.sub h2).add continuousAt_const
  have hg0 : g 0 = 1 := by
    simp [g]
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    rw [← hg0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mem_compl_singleton_iff] at hs
  simp only [g, completedRiemannZeta_eq (s + 1)]
  have h1s : (1 : ℂ) - (s + 1) = -s := by ring
  have hdiv : (1 : ℂ) / -s = -(1 / s) := div_neg (1 : ℂ)
  have hcancel : s * -(1 / s) = -1 := by
    rw [mul_neg, mul_one_div_cancel hs]
  rw [h1s, mul_sub, mul_sub, mul_one_div, hdiv, hcancel, sub_neg_eq_add]

/-- Exact self-dual limit $\lim_{s \to 0, s \neq 0} c_{\mathrm{SL}_2}(s) = -1$ at $s = 0$
(`\label{thm:edge-sl2-origin-limits}`). -/
theorem tendsto_sl2CompletedScattering_zero :
    Tendsto sl2CompletedScattering (𝓝[≠] 0) (𝓝 (-1)) := by
  have hquot : Tendsto
      (fun s : ℂ ↦ (s * completedRiemannZeta s) / (s * completedRiemannZeta (s + 1)))
      (𝓝[≠] 0) (𝓝 ((-1 : ℂ) / 1)) :=
    tendsto_mul_completedRiemannZeta_zero.div
      tendsto_mul_completedRiemannZeta_add_one_zero one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [sl2CompletedScattering_def, mul_div_mul_left _ _ hs]

/-- Vanishing of the normalized Fourier–Whittaker reciprocal factor at $s = 0$:
$\lim_{s \to 0, s \neq 0} \Lambda(1 + s)^{-1} = 0$ (`\label{thm:edge-sl2-origin-limits}`). -/
theorem tendsto_invCompletedZetaShift_zero :
    Tendsto invCompletedZetaShift (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun s : ℂ ↦ s) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id : Continuous (fun s : ℂ ↦ s)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto
      (fun s : ℂ ↦ s / (s * completedRiemannZeta (s + 1))) (𝓝[≠] 0) (𝓝 ((0 : ℂ) / 1)) :=
    hid.div tendsto_mul_completedRiemannZeta_add_one_zero one_ne_zero
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [invCompletedZetaShift_def, add_comm (1 : ℂ) s, div_mul_eq_div_div, div_self hs, one_div]

/-- Genuine polar blow-up $\lim_{s \to 0, s \neq 0} \|\Lambda(1 + s)\| = +\infty$ at $s = 0$
(`\label{thm:edge-sl2-origin-limits}`). -/
theorem tendsto_norm_completedRiemannZeta_one_add_zero :
    Tendsto (fun s : ℂ ↦ ‖completedRiemannZeta (1 + s)‖) (𝓝[≠] 0) atTop := by
  refine tendsto_norm_atTop_of_linear_residue one_ne_zero one_ne_zero ?_
  refine tendsto_mul_completedRiemannZeta_add_one_zero.congr' ?_
  filter_upwards with s
  rw [one_mul, add_comm s 1]

/-- Non-vanishing of the shifted Fourier–Whittaker reciprocal factor $W_0(i t) \neq 0$ at every
non-zero imaginary parameter $t \neq 0$ (`\label{thm:edge-sl2-origin-limits}`). -/
theorem invCompletedZetaShift_imagAxis_ne_zero {t : ℝ} (ht : t ≠ 0) :
    invCompletedZetaShift (Complex.I * (t : ℂ)) ≠ 0 := by
  rw [invCompletedZetaShift_def]
  exact inv_ne_zero (completedRiemannZeta_one_add_imagAxis_ne_zero ht)

/-- Complex differentiability of `invCompletedZetaShift` at every non-zero imaginary parameter
$i t$ ($t \neq 0$) (`\label{thm:edge-sl2-origin-limits}`). -/
theorem differentiableAt_invCompletedZetaShift_imagAxis {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ invCompletedZetaShift (Complex.I * (t : ℂ)) := by
  have hshift0 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hshift1 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 :=
    one_add_I_mul_ne_one ht
  have hcomp : DifferentiableAt ℂ (fun s : ℂ ↦ completedRiemannZeta (1 + s))
      (Complex.I * (t : ℂ)) :=
    (differentiableAt_completedZeta hshift0 hshift1).comp (Complex.I * (t : ℂ))
      ((differentiableAt_const 1).add differentiableAt_id)
  exact hcomp.inv (completedRiemannZeta_one_add_imagAxis_ne_zero ht)

/-! ### Congruence Scattering Determinant in Shahidi Normalization -/

/-- The congruence Eisenstein scattering determinant translated from Selberg's classical spectral
parameter $s_{\mathrm{cl}} = (1 + s) / 2$ to Shahidi's root-normalized parameter $s$
(`\label{def:edge-congruence-shahidi-scattering}`). -/
noncomputable def congruenceShahidiScattering (h Q : ℕ) (s : ℂ) : ℂ :=
  AutomorphicForm.scatteringDet h Q ((1 + s) / 2)

/-- Defining formula for `congruenceShahidiScattering`. -/
lemma congruenceShahidiScattering_def (h Q : ℕ) (s : ℂ) :
    congruenceShahidiScattering h Q s = AutomorphicForm.scatteringDet h Q ((1 + s) / 2) :=
  rfl

/-- At the self-dual origin $s = 0$, `congruenceShahidiScattering h Q 0 = -1`
(`\label{thm:edge-congruence-shahidi-unitarity}`). -/
@[simp]
theorem congruenceShahidiScattering_zero (h Q : ℕ) :
    congruenceShahidiScattering h Q 0 = -1 := by
  rw [congruenceShahidiScattering_def, add_zero]
  exact AutomorphicForm.scatteringDet_one_half h Q

/-- Conjugation symmetry of `congruenceShahidiScattering` for $h > 0$
(`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem congruenceShahidiScattering_conj {h Q : ℕ} (hh : 0 < h) (s : ℂ) :
    congruenceShahidiScattering h Q (starRingEnd ℂ s) =
      starRingEnd ℂ (congruenceShahidiScattering h Q s) := by
  rw [congruenceShahidiScattering_def, congruenceShahidiScattering_def]
  have harg : (1 + starRingEnd ℂ s) / 2 = starRingEnd ℂ ((1 + s) / 2) := by
    rw [map_div₀, map_add, map_one, map_ofNat]
  rw [harg]
  exact AutomorphicForm.scatteringDet_conj hh ((1 + s) / 2)

/-- Global meromorphy of `congruenceShahidiScattering h Q` on $\mathbb{C}$ for $h > 0$
(`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem meromorphic_congruenceShahidiScattering {h Q : ℕ} (hh : 0 < h) :
    Meromorphic (congruenceShahidiScattering h Q) := by
  intro s
  let φ : ℂ → ℂ := fun z ↦ (1 + z) / 2
  have hφ : AnalyticAt ℂ φ s :=
    (analyticAt_const.add analyticAt_id).div analyticAt_const two_ne_zero
  have hm : MeromorphicAt (AutomorphicForm.scatteringDet h Q) (φ s) :=
    AutomorphicForm.meromorphic_scatteringDet hh (φ s)
  exact hm.comp_analyticAt hφ

/-- Analyticity of `congruenceShahidiScattering h Q` on $\{\mathrm{Re}(s) \ge 0\} \setminus \{1\}$
(`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem analyticAt_congruenceShahidiScattering_of_re_nonneg {h Q : ℕ} (hh : 0 < h) {s : ℂ}
    (hre : 0 ≤ s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (congruenceShahidiScattering h Q) s := by
  let φ : ℂ → ℂ := fun z ↦ (1 + z) / 2
  have hhalf : 1 / 2 ≤ (φ s).re := by
    simp only [φ, div_ofNat_re, add_re, one_re]
    linarith
  have hne1 : φ s ≠ 1 := by
    intro h
    apply hs1
    simp only [φ] at h
    linear_combination 2 * h
  have hφ : AnalyticAt ℂ φ s :=
    (analyticAt_const.add analyticAt_id).div analyticAt_const two_ne_zero
  have han_det : AnalyticAt ℂ (AutomorphicForm.scatteringDet h Q) (φ s) :=
    AutomorphicForm.analyticAt_scatteringDet_of_half_le_re hh hhalf hne1
  exact han_det.comp hφ

/-- Analyticity of `congruenceShahidiScattering h Q` along the entire imaginary axis $s = i t$
($t \in \mathbb{R}$, including $t = 0$) (`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem analyticAt_congruenceShahidiScattering_imagAxis {h Q : ℕ} (hh : 0 < h) (t : ℝ) :
    AnalyticAt ℂ (congruenceShahidiScattering h Q) (Complex.I * (t : ℂ)) := by
  refine analyticAt_congruenceShahidiScattering_of_re_nonneg hh ?_ ?_
  · simp
  · intro h
    have hre := congrArg Complex.re h
    simp at hre

/-- Exact tempered unitarity `‖congruenceShahidiScattering h Q (I * t)‖ = 1` for all
$t \in \mathbb{R}$ and $h > 0$ (`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem norm_congruenceShahidiScattering_imagAxis {h Q : ℕ} (hh : 0 < h) (t : ℝ) :
    ‖congruenceShahidiScattering h Q (Complex.I * (t : ℂ))‖ = 1 := by
  rw [congruenceShahidiScattering_def]
  have harg : (1 + Complex.I * (t : ℂ)) / 2 =
      (1 / 2 : ℂ) + (((t / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact AutomorphicForm.norm_scatteringDet_criticalLine hh (t / 2)

/-- Non-vanishing of `congruenceShahidiScattering h Q` at every imaginary parameter $s = i t$
($t \in \mathbb{R}$). -/
theorem congruenceShahidiScattering_imagAxis_ne_zero {h Q : ℕ} (hh : 0 < h) (t : ℝ) :
    congruenceShahidiScattering h Q (Complex.I * (t : ℂ)) ≠ 0 := by
  intro h0
  have hnorm := norm_congruenceShahidiScattering_imagAxis (Q := Q) hh t
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Functional equation $\Phi_{h, Q}(i t)\, \Phi_{h, Q}(-i t) = 1$ along the entire imaginary axis
$s = i t$ ($t \in \mathbb{R}$) (`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem congruenceShahidiScattering_mul_neg_imagAxis {h Q : ℕ} (hh : 0 < h) (t : ℝ) :
    congruenceShahidiScattering h Q (Complex.I * (t : ℂ)) *
      congruenceShahidiScattering h Q (-(Complex.I * (t : ℂ))) = 1 := by
  have hneg : -(Complex.I * (t : ℂ)) = starRingEnd ℂ (Complex.I * (t : ℂ)) := by
    simp
  rw [hneg, congruenceShahidiScattering_conj hh, Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq, norm_congruenceShahidiScattering_imagAxis hh t, one_pow,
    Complex.ofReal_one]

/-- Exact vanishing meromorphic order
`meromorphicOrderAt (congruenceShahidiScattering h Q) (I * t) = 0` along the entire imaginary axis
(`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem meromorphicOrderAt_congruenceShahidiScattering_imagAxis {h Q : ℕ} (hh : 0 < h) (t : ℝ) :
    meromorphicOrderAt (congruenceShahidiScattering h Q) (Complex.I * (t : ℂ)) = 0 := by
  have han : AnalyticAt ℂ (congruenceShahidiScattering h Q) (Complex.I * (t : ℂ)) :=
    analyticAt_congruenceShahidiScattering_imagAxis hh t
  have hne : congruenceShahidiScattering h Q (Complex.I * (t : ℂ)) ≠ 0 :=
    congruenceShahidiScattering_imagAxis_ne_zero hh t
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]
  rfl

/-- Pole-freeness inequality `0 ≤ meromorphicOrderAt (congruenceShahidiScattering h Q) (I * t)`
along the entire imaginary axis (`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem meromorphicOrderAt_congruenceShahidiScattering_imagAxis_nonneg {h Q : ℕ} (hh : 0 < h)
    (t : ℝ) :
    0 ≤ meromorphicOrderAt (congruenceShahidiScattering h Q) (Complex.I * (t : ℂ)) := by
  rw [meromorphicOrderAt_congruenceShahidiScattering_imagAxis hh t]

/-- Sharpness off the imaginary axis: `congruenceShahidiScattering h Q` is not analytic at the
residual Eisenstein point $s = 1$ (`\label{thm:edge-congruence-shahidi-unitarity}`). -/
theorem not_analyticAt_congruenceShahidiScattering_one {h Q : ℕ} (hh : 0 < h) :
    ¬ AnalyticAt ℂ (congruenceShahidiScattering h Q) 1 := by
  intro han
  let ψ : ℂ → ℂ := fun w ↦ 2 * w - 1
  have hinv_eq : AutomorphicForm.scatteringDet h Q =
      (congruenceShahidiScattering h Q) ∘ ψ := by
    ext w
    simp only [Function.comp_apply, ψ, congruenceShahidiScattering_def]
    congr 1
    ring
  have hψ : AnalyticAt ℂ ψ 1 :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have han_det : AnalyticAt ℂ (AutomorphicForm.scatteringDet h Q) 1 := by
    rw [hinv_eq]
    have han1 : AnalyticAt ℂ (congruenceShahidiScattering h Q) (ψ 1) := by
      have h21 : ψ 1 = 1 := by
        simp only [ψ]
        norm_num
      rwa [h21]
    exact han1.comp hψ
  have hord_neg : meromorphicOrderAt (AutomorphicForm.scatteringDet h Q) 1 = (-1 : ℤ) :=
    AutomorphicForm.meromorphicOrderAt_scatteringDet_one hh
  rw [han_det.meromorphicOrderAt_eq] at hord_neg
  cases h_ao : analyticOrderAt (AutomorphicForm.scatteringDet h Q) 1 with
  | top =>
    rw [h_ao] at hord_neg
    exact nomatch hord_neg
  | coe n =>
    rw [h_ao] at hord_neg
    simp only [ENat.map_natCast, WithTop.coe_inj] at hord_neg
    omega

/-! ### Isobaric Principal Series on $\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$ -/

/-- The Rankin–Selberg $L$-function
$L^{\mathrm{RS}}(w; \chi, \psi) = \prod_a \prod_b L(w, \chi_a \psi_b^{-1})$ for tuples of
Dirichlet characters modulo $N$ inducing isobaric principal series on
$\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$ (`\label{def:edge-isobaric-rankin-selberg}`). -/
noncomputable def isobaricRankinSelbergL {N n₁ n₂ : ℕ} [NeZero N]
    (χ : Fin n₁ → DirichletCharacter ℂ N)
    (ψ : Fin n₂ → DirichletCharacter ℂ N) (w : ℂ) : ℂ :=
  ∏ a : Fin n₁, ∏ b : Fin n₂, DirichletCharacter.LFunction (χ a * (ψ b)⁻¹) w

/-- Defining formula for `isobaricRankinSelbergL`. -/
lemma isobaricRankinSelbergL_def {N n₁ n₂ : ℕ} [NeZero N]
    (χ : Fin n₁ → DirichletCharacter ℂ N)
    (ψ : Fin n₂ → DirichletCharacter ℂ N) (w : ℂ) :
    isobaricRankinSelbergL χ ψ w =
      ∏ a : Fin n₁, ∏ b : Fin n₂, DirichletCharacter.LFunction (χ a * (ψ b)⁻¹) w :=
  rfl

/-- Empty left rank base case `n₁ = 0` (`\label{thm:edge-isobaric-nonvanishing}`). -/
@[simp]
theorem isobaricRankinSelbergL_zero_left {N n₂ : ℕ} [NeZero N]
    (χ : Fin 0 → DirichletCharacter ℂ N)
    (ψ : Fin n₂ → DirichletCharacter ℂ N) (w : ℂ) :
    isobaricRankinSelbergL χ ψ w = 1 := by
  simp [isobaricRankinSelbergL]

/-- Empty right rank base case `n₂ = 0` (`\label{thm:edge-isobaric-nonvanishing}`). -/
@[simp]
theorem isobaricRankinSelbergL_zero_right {N n₁ : ℕ} [NeZero N]
    (χ : Fin n₁ → DirichletCharacter ℂ N)
    (ψ : Fin 0 → DirichletCharacter ℂ N) (w : ℂ) :
    isobaricRankinSelbergL χ ψ w = 1 := by
  simp [isobaricRankinSelbergL]

/-- Non-vanishing of `isobaricRankinSelbergL` on the absolute-convergence half-plane
$\mathrm{Re}(w) > 1$ (`\label{thm:edge-isobaric-nonvanishing}`). -/
theorem isobaricRankinSelbergL_ne_zero_of_one_lt_re {N n₁ n₂ : ℕ} [NeZero N]
    (χ : Fin n₁ → DirichletCharacter ℂ N)
    (ψ : Fin n₂ → DirichletCharacter ℂ N) {w : ℂ} (hw : 1 < w.re) :
    isobaricRankinSelbergL χ ψ w ≠ 0 := by
  rw [isobaricRankinSelbergL_def]
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, one_re] at hw
    exact lt_irrefl 1 hw
  refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ a * (ψ b)⁻¹) (.inr hw1) hw.le

/-- Complex differentiability of `isobaricRankinSelbergL` away from $w = 1$
(`\label{thm:edge-isobaric-nonvanishing}`). -/
theorem differentiableAt_isobaricRankinSelbergL_of_ne_one {N n₁ n₂ : ℕ} [NeZero N]
    (χ : Fin n₁ → DirichletCharacter ℂ N)
    (ψ : Fin n₂ → DirichletCharacter ℂ N) {w : ℂ} (hw : w ≠ 1) :
    DifferentiableAt ℂ (isobaricRankinSelbergL χ ψ) w := by
  have heq : isobaricRankinSelbergL χ ψ = fun z : ℂ ↦
      ∏ a : Fin n₁, ∏ b : Fin n₂, DirichletCharacter.LFunction (χ a * (ψ b)⁻¹) z :=
    funext (isobaricRankinSelbergL_def χ ψ)
  rw [heq]
  refine DifferentiableAt.fun_finsetProd fun a _ ↦ ?_
  refine DifferentiableAt.fun_finsetProd fun b _ ↦ ?_
  exact DirichletCharacter.differentiableAt_LFunction (χ a * (ψ b)⁻¹) w (.inl hw)

/-- Unconditional edge non-vanishing for isobaric principal series on
$\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$ at every non-zero imaginary shift $t \neq 0$:
`isobaricRankinSelbergL χ ψ (1 + I * t) ≠ 0` (`\label{thm:edge-isobaric-nonvanishing}`). -/
theorem isobaricRankinSelbergL_edge_ne_zero_of_ne_zero {N n₁ n₂ : ℕ} [NeZero N]
    (χ : Fin n₁ → DirichletCharacter ℂ N)
    (ψ : Fin n₂ → DirichletCharacter ℂ N) {t : ℝ} (ht : t ≠ 0) :
    isobaricRankinSelbergL χ ψ (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  rw [isobaricRankinSelbergL_def]
  have hre : ((1 : ℂ) + Complex.I * (t : ℂ)).re = 1 := by simp
  have hne1 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := one_add_I_mul_ne_one ht
  refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_
  exact DirichletCharacter.LFunction_ne_zero_of_re_eq_one (χ a * (ψ b)⁻¹) hre (.inr hne1)

/-- Entireness of `isobaricRankinSelbergL χ ψ` whenever the character multisets are disjoint
(`∀ a b, χ a ≠ ψ b`) (`\label{thm:edge-isobaric-nonvanishing}`). -/
theorem differentiable_isobaricRankinSelbergL_of_disjoint {N n₁ n₂ : ℕ} [NeZero N]
    {χ : Fin n₁ → DirichletCharacter ℂ N}
    {ψ : Fin n₂ → DirichletCharacter ℂ N}
    (hdisj : ∀ a b, χ a ≠ ψ b) :
    Differentiable ℂ (isobaricRankinSelbergL χ ψ) := by
  intro w
  have heq : isobaricRankinSelbergL χ ψ = fun z : ℂ ↦
      ∏ a : Fin n₁, ∏ b : Fin n₂, DirichletCharacter.LFunction (χ a * (ψ b)⁻¹) z :=
    funext (isobaricRankinSelbergL_def χ ψ)
  rw [heq]
  refine DifferentiableAt.fun_finsetProd fun a _ ↦ ?_
  refine DifferentiableAt.fun_finsetProd fun b _ ↦ ?_
  have hne : χ a * (ψ b)⁻¹ ≠ 1 := fun h ↦ hdisj a b (mul_inv_eq_one.mp h)
  exact (DirichletCharacter.differentiable_LFunction hne) w

/-- Non-vanishing of `isobaricRankinSelbergL χ ψ` on the entire closed half-plane
$\mathrm{Re}(w) \ge 1$ when `∀ a b, χ a ≠ ψ b` (`\label{thm:edge-isobaric-nonvanishing}`). -/
theorem isobaricRankinSelbergL_ne_zero_of_one_le_re_of_disjoint {N n₁ n₂ : ℕ} [NeZero N]
    {χ : Fin n₁ → DirichletCharacter ℂ N}
    {ψ : Fin n₂ → DirichletCharacter ℂ N}
    (hdisj : ∀ a b, χ a ≠ ψ b) {w : ℂ} (hw : 1 ≤ w.re) :
    isobaricRankinSelbergL χ ψ w ≠ 0 := by
  rw [isobaricRankinSelbergL_def]
  refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_
  have hne : χ a * (ψ b)⁻¹ ≠ 1 := fun h ↦ hdisj a b (mul_inv_eq_one.mp h)
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ a * (ψ b)⁻¹) (.inl hne) hw

/-- Full edge non-vanishing for disjoint character tuples (`∀ a b, χ a ≠ ψ b`):
`isobaricRankinSelbergL χ ψ (1 + I * t) ≠ 0` holds for ALL $t \in \mathbb{R}$, including $t = 0$
(`\label{thm:edge-isobaric-nonvanishing}`). -/
theorem isobaricRankinSelbergL_edge_ne_zero_of_disjoint {N n₁ n₂ : ℕ} [NeZero N]
    {χ : Fin n₁ → DirichletCharacter ℂ N}
    {ψ : Fin n₂ → DirichletCharacter ℂ N}
    (hdisj : ∀ a b, χ a ≠ ψ b) (t : ℝ) :
    isobaricRankinSelbergL χ ψ (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  refine isobaricRankinSelbergL_ne_zero_of_one_le_re_of_disjoint hdisj ?_
  simp

/-! ### Two-Step $\mathrm{Sp}_4$ Siegel Parabolic ($m = 2$) $L$-Factors and Sharpness -/

/-- The $j = 1$ standard Siegel $L$-factor
$L_{\mathrm{std}}(w; \chi_1, \chi_2) = L(w, \chi_1) L(w, \chi_2)$ attached to $r_1 = \mathrm{std}_2$
on ${}^L M_{\mathrm{Siegel}} = \mathrm{GL}_2(\mathbb{C})$ (`\label{def:edge-siegel-two-step}`). -/
noncomputable def siegelStandardL {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (w : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ₁ w * DirichletCharacter.LFunction χ₂ w

/-- Defining formula for `siegelStandardL`. -/
lemma siegelStandardL_def {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (w : ℂ) :
    siegelStandardL χ₁ χ₂ w =
      DirichletCharacter.LFunction χ₁ w * DirichletCharacter.LFunction χ₂ w :=
  rfl

/-- The $j = 2$ exterior-square Siegel $L$-factor
$L_{\wedge^2}(w; \chi_1, \chi_2) = L(w, \chi_1 \chi_2)$ attached to
$r_2 = \wedge^2 \mathrm{std}_2 = \det$ on the center of ${}^L N_{\mathrm{Siegel}}$
(`\label{def:edge-siegel-two-step}`). -/
noncomputable def siegelExteriorL {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (w : ℂ) : ℂ :=
  DirichletCharacter.LFunction (χ₁ * χ₂) w

/-- Defining formula for `siegelExteriorL`. -/
lemma siegelExteriorL_def {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (w : ℂ) :
    siegelExteriorL χ₁ χ₂ w = DirichletCharacter.LFunction (χ₁ * χ₂) w :=
  rfl

/-- The combined two-step ($m = 2$) Shahidi denominator
$D_{\mathrm{Siegel}}(s; \chi_1, \chi_2) =
  L_{\mathrm{std}}(1 + s; \chi_1, \chi_2)\, L_{\wedge^2}(1 + 2s; \chi_1, \chi_2)$
for the Siegel maximal parabolic of $\mathrm{Sp}_4$ (`\label{def:edge-siegel-two-step}`). -/
noncomputable def siegelTwoStepDenominator {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  siegelStandardL χ₁ χ₂ (1 + s) * siegelExteriorL χ₁ χ₂ (1 + 2 * s)

/-- Defining formula for `siegelTwoStepDenominator`. -/
lemma siegelTwoStepDenominator_def {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) :
    siegelTwoStepDenominator χ₁ χ₂ s =
      siegelStandardL χ₁ χ₂ (1 + s) * siegelExteriorL χ₁ χ₂ (1 + 2 * s) :=
  rfl

/-- Weyl symmetry of `siegelStandardL` in `(χ₁, χ₂)` (`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelStandardL_comm {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (w : ℂ) :
    siegelStandardL χ₁ χ₂ w = siegelStandardL χ₂ χ₁ w := by
  rw [siegelStandardL_def, siegelStandardL_def, mul_comm]

/-- Weyl symmetry of `siegelExteriorL` in `(χ₁, χ₂)` (`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelExteriorL_comm {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (w : ℂ) :
    siegelExteriorL χ₁ χ₂ w = siegelExteriorL χ₂ χ₁ w := by
  rw [siegelExteriorL_def, siegelExteriorL_def, mul_comm χ₁ χ₂]

/-- Weyl symmetry of `siegelTwoStepDenominator` in `(χ₁, χ₂)`
(`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelTwoStepDenominator_comm {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) :
    siegelTwoStepDenominator χ₁ χ₂ s = siegelTwoStepDenominator χ₂ χ₁ s := by
  rw [siegelTwoStepDenominator_def, siegelTwoStepDenominator_def,
    siegelStandardL_comm, siegelExteriorL_comm]

/-- Edge non-vanishing of the $j = 1$ standard Siegel factor at every non-zero imaginary shift
$t \neq 0$: `siegelStandardL χ₁ χ₂ (1 + I * t) ≠ 0` (`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelStandardL_edge_ne_zero_of_ne_zero {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) {t : ℝ} (ht : t ≠ 0) :
    siegelStandardL χ₁ χ₂ (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  rw [siegelStandardL_def]
  have hre : ((1 : ℂ) + Complex.I * (t : ℂ)).re = 1 := by simp
  have hne1 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := one_add_I_mul_ne_one ht
  exact mul_ne_zero
    (DirichletCharacter.LFunction_ne_zero_of_re_eq_one χ₁ hre (.inr hne1))
    (DirichletCharacter.LFunction_ne_zero_of_re_eq_one χ₂ hre (.inr hne1))

/-- Edge non-vanishing of the $j = 2$ exterior-square Siegel factor at every non-zero doubled
imaginary shift $t \neq 0$: `siegelExteriorL χ₁ χ₂ (1 + 2 * I * t) ≠ 0`
(`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelExteriorL_double_edge_ne_zero_of_ne_zero {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) {t : ℝ} (ht : t ≠ 0) :
    siegelExteriorL χ₁ χ₂ (1 + 2 * Complex.I * (t : ℂ)) ≠ 0 := by
  rw [siegelExteriorL_def]
  have h2t : (2 : ℝ) * t ≠ 0 := mul_ne_zero two_ne_zero ht
  have harg : (1 : ℂ) + 2 * Complex.I * (t : ℂ) = 1 + Complex.I * (((2 * t : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg]
  have hre : ((1 : ℂ) + Complex.I * (((2 * t : ℝ) : ℂ))).re = 1 := by simp
  have hne1 : (1 : ℂ) + Complex.I * (((2 * t : ℝ) : ℂ)) ≠ 1 := one_add_I_mul_ne_one h2t
  exact DirichletCharacter.LFunction_ne_zero_of_re_eq_one (χ₁ * χ₂) hre (.inr hne1)

/-- Non-vanishing of the explicit two-step product
`siegelStandardL χ₁ χ₂ (1 + I * t) * siegelExteriorL χ₁ χ₂ (1 + 2 * I * t) ≠ 0` for all $t \neq 0$
(`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelTwoStepDenominator_imagAxis_ne_zero_of_ne_zero {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) {t : ℝ} (ht : t ≠ 0) :
    siegelStandardL χ₁ χ₂ (1 + Complex.I * (t : ℂ)) *
      siegelExteriorL χ₁ χ₂ (1 + 2 * Complex.I * (t : ℂ)) ≠ 0 :=
  mul_ne_zero
    (siegelStandardL_edge_ne_zero_of_ne_zero χ₁ χ₂ ht)
    (siegelExteriorL_double_edge_ne_zero_of_ne_zero χ₁ χ₂ ht)

/-- Non-vanishing `siegelTwoStepDenominator χ₁ χ₂ (I * t) ≠ 0` along the punctured imaginary axis
($t \neq 0$) (`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelTwoStepDenominator_apply_imagAxis_ne_zero {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) {t : ℝ} (ht : t ≠ 0) :
    siegelTwoStepDenominator χ₁ χ₂ (Complex.I * (t : ℂ)) ≠ 0 := by
  rw [siegelTwoStepDenominator_def, ← mul_assoc (2 : ℂ) Complex.I (t : ℂ)]
  exact siegelTwoStepDenominator_imagAxis_ne_zero_of_ne_zero χ₁ χ₂ ht

/-- Complex differentiability of `siegelTwoStepDenominator χ₁ χ₂` at every non-zero point $i t$
($t \neq 0$) on the imaginary axis (`\label{thm:edge-siegel-nonvanishing}`). -/
theorem differentiableAt_siegelTwoStepDenominator_imagAxis {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ (siegelTwoStepDenominator χ₁ χ₂) (Complex.I * (t : ℂ)) := by
  have heq : siegelTwoStepDenominator χ₁ χ₂ = fun s : ℂ ↦
      (DirichletCharacter.LFunction χ₁ (1 + s) * DirichletCharacter.LFunction χ₂ (1 + s)) *
        DirichletCharacter.LFunction (χ₁ * χ₂) (1 + 2 * s) :=
    funext fun _ ↦ rfl
  rw [heq]
  have hne1 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := one_add_I_mul_ne_one ht
  have h2t : (2 : ℝ) * t ≠ 0 := mul_ne_zero two_ne_zero ht
  have hne2 : (1 : ℂ) + 2 * (Complex.I * (t : ℂ)) ≠ 1 := by
    have harg : (1 : ℂ) + 2 * (Complex.I * (t : ℂ)) = 1 + Complex.I * (((2 * t : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg]
    exact one_add_I_mul_ne_one h2t
  have haff1 : DifferentiableAt ℂ (fun s : ℂ ↦ 1 + s) (Complex.I * (t : ℂ)) :=
    (differentiableAt_const 1).add differentiableAt_id
  have haff2 : DifferentiableAt ℂ (fun s : ℂ ↦ 1 + 2 * s) (Complex.I * (t : ℂ)) :=
    (differentiableAt_const 1).add ((differentiableAt_const 2).mul differentiableAt_id)
  have hd1 : DifferentiableAt ℂ (fun s : ℂ ↦ DirichletCharacter.LFunction χ₁ (1 + s))
      (Complex.I * (t : ℂ)) :=
    (DirichletCharacter.differentiableAt_LFunction χ₁ _ (.inl hne1)).comp _ haff1
  have hd2 : DifferentiableAt ℂ (fun s : ℂ ↦ DirichletCharacter.LFunction χ₂ (1 + s))
      (Complex.I * (t : ℂ)) :=
    (DirichletCharacter.differentiableAt_LFunction χ₂ _ (.inl hne1)).comp _ haff1
  have hd12 : DifferentiableAt ℂ (fun s : ℂ ↦ DirichletCharacter.LFunction (χ₁ * χ₂) (1 + 2 * s))
      (Complex.I * (t : ℂ)) :=
    (DirichletCharacter.differentiableAt_LFunction (χ₁ * χ₂)
      (1 + 2 * (Complex.I * (t : ℂ))) (.inl hne2)).comp (Complex.I * (t : ℂ)) haff2
  exact (hd1.mul hd2).mul hd12

/-- When `χ₁ ≠ 1`, `χ₂ ≠ 1`, and `χ₁ * χ₂ ≠ 1`, `siegelTwoStepDenominator χ₁ χ₂` is entire on
$\mathbb{C}$ (`\label{thm:edge-siegel-nonvanishing}`). -/
theorem differentiable_siegelTwoStepDenominator_of_nontrivial {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (hχ₁₂ : χ₁ * χ₂ ≠ 1) :
    Differentiable ℂ (siegelTwoStepDenominator χ₁ χ₂) := by
  intro s
  have heq : siegelTwoStepDenominator χ₁ χ₂ = fun z : ℂ ↦
      (DirichletCharacter.LFunction χ₁ (1 + z) * DirichletCharacter.LFunction χ₂ (1 + z)) *
        DirichletCharacter.LFunction (χ₁ * χ₂) (1 + 2 * z) :=
    funext fun _ ↦ rfl
  rw [heq]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ DirichletCharacter.LFunction χ₁ (1 + z)) s :=
    ((DirichletCharacter.differentiable_LFunction hχ₁) (1 + s)).comp s
      ((differentiableAt_const 1).add differentiableAt_id)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ DirichletCharacter.LFunction χ₂ (1 + z)) s :=
    ((DirichletCharacter.differentiable_LFunction hχ₂) (1 + s)).comp s
      ((differentiableAt_const 1).add differentiableAt_id)
  have hd12 : DifferentiableAt ℂ
      (fun z : ℂ ↦ DirichletCharacter.LFunction (χ₁ * χ₂) (1 + 2 * z)) s := by
    change DifferentiableAt ℂ
      (DirichletCharacter.LFunction (χ₁ * χ₂) ∘ fun z : ℂ ↦ 1 + 2 * z) s
    exact ((DirichletCharacter.differentiable_LFunction hχ₁₂) (1 + 2 * s)).comp s
      ((differentiableAt_const 1).add ((differentiableAt_const 2).mul differentiableAt_id))
  exact (hd1.mul hd2).mul hd12

/-- Regular origin non-vanishing: when `χ₁ ≠ 1`, `χ₂ ≠ 1`, and `χ₁ * χ₂ ≠ 1`, the two-step
denominator is non-zero at $s = 0$ and along the entire imaginary axis $s = i t$
($t \in \mathbb{R}$) (`\label{thm:edge-siegel-nonvanishing}`). -/
theorem siegelTwoStepDenominator_eval_zero_ne_zero_of_nontrivial {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (hχ₁₂ : χ₁ * χ₂ ≠ 1) :
    siegelTwoStepDenominator χ₁ χ₂ 0 ≠ 0 ∧
      ∀ t : ℝ, siegelTwoStepDenominator χ₁ χ₂ (Complex.I * (t : ℂ)) ≠ 0 := by
  have hz : siegelTwoStepDenominator χ₁ χ₂ 0 ≠ 0 := by
    rw [siegelTwoStepDenominator_def, siegelStandardL_def, siegelExteriorL_def,
      add_zero, mul_zero, add_zero]
    exact mul_ne_zero
      (mul_ne_zero
        (DirichletCharacter.LFunction_apply_one_ne_zero hχ₁)
        (DirichletCharacter.LFunction_apply_one_ne_zero hχ₂))
      (DirichletCharacter.LFunction_apply_one_ne_zero hχ₁₂)
  refine ⟨hz, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hz
  · exact siegelTwoStepDenominator_apply_imagAxis_ne_zero χ₁ χ₂ ht

/-! ### Quadratic $r_2$-Pole Dichotomy at $s = 0$ and Modulo $4$ / Modulo $8$ Witnesses -/

/-- Diagonal standard factor identity $L_{\mathrm{std}}(1; \chi, \chi) = L(1, \chi)^2$. -/
lemma siegelStandardL_self_one_eq_sq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    siegelStandardL χ χ 1 = (DirichletCharacter.LFunction χ 1) ^ 2 := by
  rw [siegelStandardL_def, sq]

/-- For any non-trivial Dirichlet character `χ ≠ 1`, the $j = 1$ standard factor at $w = 1$ is
finite and strictly non-zero: `siegelStandardL χ χ 1 = (LFunction χ 1) ^ 2 ≠ 0`
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem siegelStandardL_self_one_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    siegelStandardL χ χ 1 ≠ 0 := by
  rw [siegelStandardL_self_one_eq_sq]
  exact pow_ne_zero 2 (DirichletCharacter.LFunction_apply_one_ne_zero hχ)

/-- When $\chi^2 = 1$, `siegelExteriorL χ χ` coincides identically with the trivial-character
Dirichlet $L$-function modulo $N$. -/
theorem siegelExteriorL_quadratic_eq_trivChar {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) (w : ℂ) :
    siegelExteriorL χ χ w = DirichletCharacter.LFunctionTrivChar N w := by
  rw [siegelExteriorL_def, ← sq, hsq]

/-- For a quadratic character $\chi^2 = 1$ modulo $N$ and every $s \neq 0$, the $j = 2$ factor
equals the Euler-depleted Riemann zeta function
$\prod_{p \mid N}(1 - p^{-(1 + 2s)})\, \zeta(1 + 2s)$
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem siegelExteriorL_quadratic_eq_mul_riemannZeta {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) {s : ℂ} (hs : s ≠ 0) :
    siegelExteriorL χ χ (1 + 2 * s) =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(1 + 2 * s)))) * riemannZeta (1 + 2 * s) := by
  have hw : (1 : ℂ) + 2 * s ≠ 1 := by
    intro h
    apply hs
    linear_combination h / 2
  rw [siegelExteriorL_quadratic_eq_trivChar hsq]
  exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw

/-- Punctured-origin residue limit of $2 s\, L_{\wedge^2}(1 + 2s; \chi, \chi)$ when $\chi^2 = 1$. -/
theorem tendsto_two_mul_siegelExteriorL_quadratic_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) :
    Tendsto (fun s : ℂ ↦ 2 * s * siegelExteriorL χ χ (1 + 2 * s)) (𝓝[≠] 0)
      (𝓝 (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹))) := by
  have hg : Tendsto (fun s : ℂ ↦ (1 : ℂ) + 2 * s) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun s : ℂ ↦ (1 : ℂ) + 2 * s) :=
        continuous_const.add (continuous_const.mul continuous_id)
      have h0 : (1 : ℂ) + 2 * (0 : ℂ) = 1 := by ring
      simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [mem_compl_singleton_iff] at hs ⊢
      intro h1
      apply hs
      linear_combination h1 / 2
  have hcomp := (DirichletCharacter.LFunctionTrivChar_residue_one (N := N)).comp hg
  refine hcomp.congr' ?_
  filter_upwards with s
  simp only [Function.comp_apply, siegelExteriorL_quadratic_eq_trivChar hsq]
  ring

/-- Non-vanishing of the Euler-factor residue $\prod_{p \mid N} (1 - p^{-1}) \neq 0$ for
$N \ge 1$. -/
private lemma euler_residue_ne_zero (N : ℕ) [NeZero N] :
    (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 := by
  simpa only [Function.update_self] using DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N

/-- Polar blow-up $\lim_{s \to 0, s \neq 0} \|L_{\wedge^2}(1 + 2s; \chi, \chi)\| = +\infty$ for any
quadratic character $\chi^2 = 1$ (`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem tendsto_norm_siegelExteriorL_quadratic_atTop {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) :
    Tendsto (fun s : ℂ ↦ ‖siegelExteriorL χ χ (1 + 2 * s)‖) (𝓝[≠] 0) atTop :=
  tendsto_norm_atTop_of_linear_residue two_ne_zero (euler_residue_ne_zero N)
    (tendsto_two_mul_siegelExteriorL_quadratic_zero hsq)

/-- Non-analyticity of $s \mapsto L_{\wedge^2}(1 + 2s; \chi, \chi)$ at $s = 0$ when $\chi^2 = 1$
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem not_analyticAt_siegelExteriorL_quadratic_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) :
    ¬ AnalyticAt ℂ (fun s : ℂ ↦ siegelExteriorL χ χ (1 + 2 * s)) 0 :=
  not_analyticAt_zero_of_linear_residue (euler_residue_ne_zero N)
    (tendsto_two_mul_siegelExteriorL_quadratic_zero hsq)

/-- Punctured-origin residue limit of $2 s\, D_{\mathrm{Siegel}}(s; \chi, \chi)$ for a non-trivial
quadratic character ($\chi \neq 1$, $\chi^2 = 1$). -/
private lemma tendsto_two_mul_siegelTwoStepDenominator_quadratic_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    Tendsto (fun s : ℂ ↦ 2 * s * siegelTwoStepDenominator χ χ s) (𝓝[≠] 0)
      (𝓝 (siegelStandardL χ χ 1 * ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹))) := by
  have hstd_cont : Continuous (fun s : ℂ ↦ siegelStandardL χ χ (1 + s)) := by
    have hL : Continuous (DirichletCharacter.LFunction χ) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous
    have hshift : Continuous (fun s : ℂ ↦ 1 + s) := continuous_const.add continuous_id
    exact (hL.comp hshift).mul (hL.comp hshift)
  have hstd_lim : Tendsto (fun s : ℂ ↦ siegelStandardL χ χ (1 + s)) (𝓝[≠] 0)
      (𝓝 (siegelStandardL χ χ 1)) := by
    simpa only [add_zero] using (hstd_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod := hstd_lim.mul (tendsto_two_mul_siegelExteriorL_quadratic_zero hsq)
  refine hprod.congr' ?_
  filter_upwards with s
  rw [siegelTwoStepDenominator_def]
  ring

/-- Polar blow-up $\lim_{s \to 0, s \neq 0} \|D_{\mathrm{Siegel}}(s; \chi, \chi)\| = +\infty$ for
every non-trivial quadratic character ($\chi \neq 1$, $\chi^2 = 1$)
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem tendsto_norm_siegelTwoStepDenominator_quadratic_atTop {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    Tendsto (fun s : ℂ ↦ ‖siegelTwoStepDenominator χ χ s‖) (𝓝[≠] 0) atTop :=
  tendsto_norm_atTop_of_linear_residue two_ne_zero
    (mul_ne_zero (siegelStandardL_self_one_ne_zero hχ) (euler_residue_ne_zero N))
    (tendsto_two_mul_siegelTwoStepDenominator_quadratic_zero hχ hsq)

/-- Non-analyticity of the full two-step denominator $D_{\mathrm{Siegel}}(\cdot; \chi, \chi)$ at
$s = 0$ for every non-trivial quadratic character ($\chi \neq 1$, $\chi^2 = 1$)
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem not_analyticAt_siegelTwoStepDenominator_quadratic_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    ¬ AnalyticAt ℂ (siegelTwoStepDenominator χ χ) 0 :=
  not_analyticAt_zero_of_linear_residue
    (mul_ne_zero (siegelStandardL_self_one_ne_zero hχ) (euler_residue_ne_zero N))
    (tendsto_two_mul_siegelTwoStepDenominator_quadratic_zero hχ hsq)

/-- The concrete non-trivial quadratic Dirichlet character
$\chi_4 : (\mathbb{Z}/4\mathbb{Z}) \to \mathbb{C}$ sending $1 \mapsto 1$, $3 \mapsto -1$, and even
residues to $0$ (`\label{thm:edge-siegel-quadratic-sharpness}`). -/
noncomputable def chi4Complex : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Value $\chi_4(1) = 1$. -/
@[simp]
theorem chi4Complex_one : chi4Complex 1 = 1 := by
  simp [chi4Complex]

/-- Value $\chi_4(2) = 0$. -/
@[simp]
theorem chi4Complex_two : chi4Complex 2 = 0 := by
  change ((ZMod.χ₄ 2 : ℤ) : ℂ) = 0
  have h2 : ZMod.χ₄ 2 = 0 := by decide
  rw [h2, Int.cast_zero]

/-- Value $\chi_4(3) = -1$. -/
@[simp]
theorem chi4Complex_three : chi4Complex 3 = -1 := by
  change ((ZMod.χ₄ 3 : ℤ) : ℂ) = -1
  have h3 : ZMod.χ₄ 3 = -1 := by decide
  rw [h3, Int.cast_neg, Int.cast_one]

/-- Non-triviality `chi4Complex ≠ 1` modulo $4$. -/
theorem chi4Complex_ne_one : chi4Complex ≠ 1 := by
  intro h
  have hval : chi4Complex 3 = (1 : DirichletCharacter ℂ 4) 3 := congrArg (fun ψ ↦ ψ 3) h
  have hu3 : IsUnit (3 : ZMod 4) := by decide
  rw [chi4Complex_three, MulChar.one_apply hu3] at hval
  norm_num at hval

/-- Quadratic identity `chi4Complex ^ 2 = 1`. -/
@[simp]
theorem chi4Complex_sq : chi4Complex ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

/-- Self-product identity `chi4Complex * chi4Complex = 1`. -/
@[simp]
theorem chi4Complex_mul_self : chi4Complex * chi4Complex = 1 := by
  rw [← sq, chi4Complex_sq]

/-- Explicit $2$-depleted zeta formula
$L_{\wedge^2}(1 + 2s; \chi_4, \chi_4) = (1 - 2^{-(1 + 2s)})\, \zeta(1 + 2s)$ for $s \neq 0$
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem siegelExteriorL_chi4Complex_eq_mul_riemannZeta {s : ℂ} (hs : s ≠ 0) :
    siegelExteriorL chi4Complex chi4Complex (1 + 2 * s) =
      (1 - (2 : ℂ) ^ (-(1 + 2 * s))) * riemannZeta (1 + 2 * s) := by
  rw [siegelExteriorL_quadratic_eq_mul_riemannZeta chi4Complex_sq hs]
  have hpf : (4 : ℕ).primeFactors = {2} := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hdvd)
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with rfl | rfl
      · exact False.elim (hp.ne_one rfl)
      · rfl
    · rintro rfl
      exact ⟨Nat.prime_two, by decide, by decide⟩
  rw [hpf, Finset.prod_singleton, Nat.cast_ofNat]

/-- Complete unconditional modulo-$4$ sharpness theorem for the two-step $\mathrm{Sp}_4$ Siegel
denominator on `chi4Complex`: non-vanishing on $i\mathbb{R} \setminus \{0\}$ and finite non-zero
$j = 1$ factor at $s = 0$, paired with genuine polar blow-up and non-analyticity of both the
$j = 2$ factor and full denominator at $s = 0$
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem chi4Complex_siegel_pole_sharpness :
    siegelStandardL chi4Complex chi4Complex 1 ≠ 0 ∧
      (∀ t : ℝ, t ≠ 0 →
        siegelTwoStepDenominator chi4Complex chi4Complex (Complex.I * (t : ℂ)) ≠ 0) ∧
      ¬ AnalyticAt ℂ (fun s : ℂ ↦ siegelExteriorL chi4Complex chi4Complex (1 + 2 * s)) 0 ∧
      Tendsto (fun s : ℂ ↦ ‖siegelExteriorL chi4Complex chi4Complex (1 + 2 * s)‖)
        (𝓝[≠] 0) atTop ∧
      ¬ AnalyticAt ℂ (siegelTwoStepDenominator chi4Complex chi4Complex) 0 ∧
      Tendsto (fun s : ℂ ↦ ‖siegelTwoStepDenominator chi4Complex chi4Complex s‖)
        (𝓝[≠] 0) atTop :=
  ⟨siegelStandardL_self_one_ne_zero chi4Complex_ne_one,
    fun _ ht ↦ siegelTwoStepDenominator_apply_imagAxis_ne_zero chi4Complex chi4Complex ht,
    not_analyticAt_siegelExteriorL_quadratic_zero chi4Complex_sq,
    tendsto_norm_siegelExteriorL_quadratic_atTop chi4Complex_sq,
    not_analyticAt_siegelTwoStepDenominator_quadratic_zero chi4Complex_ne_one chi4Complex_sq,
    tendsto_norm_siegelTwoStepDenominator_quadratic_atTop chi4Complex_ne_one chi4Complex_sq⟩

/-- The first primitive quadratic Dirichlet character
$\chi_8 : (\mathbb{Z}/8\mathbb{Z}) \to \mathbb{C}$ attached to $\mathbb{Q}(\sqrt{2})/\mathbb{Q}$
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
noncomputable def chi8Complex : DirichletCharacter ℂ 8 :=
  ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

/-- The second primitive quadratic Dirichlet character
$\chi_8' : (\mathbb{Z}/8\mathbb{Z}) \to \mathbb{C}$ attached to $\mathbb{Q}(\sqrt{-2})/\mathbb{Q}$
(`\label{thm:edge-siegel-quadratic-sharpness}`). -/
noncomputable def chi8PrimeComplex : DirichletCharacter ℂ 8 :=
  ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)

/-- Non-triviality `chi8Complex ≠ 1` modulo $8$. -/
theorem chi8Complex_ne_one : chi8Complex ≠ 1 := by
  intro h
  have hval : chi8Complex 3 = (1 : DirichletCharacter ℂ 8) 3 := congrArg (fun ψ ↦ ψ 3) h
  have hu3 : IsUnit (3 : ZMod 8) := by decide
  have h3 : chi8Complex 3 = -1 := by
    change ((ZMod.χ₈ 3 : ℤ) : ℂ) = -1
    have hz : ZMod.χ₈ 3 = -1 := by decide
    rw [hz, Int.cast_neg, Int.cast_one]
  rw [h3, MulChar.one_apply hu3] at hval
  norm_num at hval

/-- Non-triviality `chi8PrimeComplex ≠ 1` modulo $8$. -/
theorem chi8PrimeComplex_ne_one : chi8PrimeComplex ≠ 1 := by
  intro h
  have hval : chi8PrimeComplex 5 = (1 : DirichletCharacter ℂ 8) 5 := congrArg (fun ψ ↦ ψ 5) h
  have hu5 : IsUnit (5 : ZMod 8) := by decide
  have h5 : chi8PrimeComplex 5 = -1 := by
    change ((ZMod.χ₈' 5 : ℤ) : ℂ) = -1
    have hz : ZMod.χ₈' 5 = -1 := by decide
    rw [hz, Int.cast_neg, Int.cast_one]
  rw [h5, MulChar.one_apply hu5] at hval
  norm_num at hval

/-- Non-triviality of the exterior-square product `chi8Complex * chi8PrimeComplex ≠ 1`
modulo $8$. -/
theorem chi8Complex_mul_chi8PrimeComplex_ne_one :
    chi8Complex * chi8PrimeComplex ≠ 1 := by
  intro h
  have hval : (chi8Complex * chi8PrimeComplex) 7 = (1 : DirichletCharacter ℂ 8) 7 :=
    congrArg (fun ψ ↦ ψ 7) h
  have hu7 : IsUnit (7 : ZMod 8) := by decide
  have h7a : chi8Complex 7 = 1 := by
    change ((ZMod.χ₈ 7 : ℤ) : ℂ) = 1
    have hz : ZMod.χ₈ 7 = 1 := by decide
    rw [hz, Int.cast_one]
  have h7b : chi8PrimeComplex 7 = -1 := by
    change ((ZMod.χ₈' 7 : ℤ) : ℂ) = -1
    have hz : ZMod.χ₈' 7 = -1 := by decide
    rw [hz, Int.cast_neg, Int.cast_one]
  rw [MulChar.mul_apply, h7a, h7b, MulChar.one_apply hu7] at hval
  norm_num at hval

/-- Concrete modulo-$8$ regular two-step witness: for `(chi8Complex, chi8PrimeComplex)`, the
two-step Siegel denominator is entire on $\mathbb{C}$ and strictly non-zero along the entire
imaginary axis including $t = 0$ (`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem chi8_siegel_regular_nonvanishing_witness :
    Differentiable ℂ (siegelTwoStepDenominator chi8Complex chi8PrimeComplex) ∧
      siegelTwoStepDenominator chi8Complex chi8PrimeComplex 0 ≠ 0 ∧
      ∀ t : ℝ,
        siegelTwoStepDenominator chi8Complex chi8PrimeComplex (Complex.I * (t : ℂ)) ≠ 0 := by
  have horig := siegelTwoStepDenominator_eval_zero_ne_zero_of_nontrivial
    chi8Complex_ne_one chi8PrimeComplex_ne_one chi8Complex_mul_chi8PrimeComplex_ne_one
  exact ⟨differentiable_siegelTwoStepDenominator_of_nontrivial
      chi8Complex_ne_one chi8PrimeComplex_ne_one chi8Complex_mul_chi8PrimeComplex_ne_one,
    horig.1, horig.2⟩

/-- Joint unconditional non-vacuity witness inhabiting both full-line disjoint isobaric
Rankin–Selberg non-vanishing on $\mathrm{GL}_2 \times \mathrm{GL}_2$ and the sharp two-step Siegel
origin dichotomy modulo $4$ and modulo $8$ (`\label{thm:edge-siegel-quadratic-sharpness}`). -/
theorem exists_isobaric_and_siegel_edge_witness :
    ∃ (χ ψ : Fin 2 → DirichletCharacter ℂ 8),
      (∀ a b, χ a ≠ ψ b) ∧
      Differentiable ℂ (isobaricRankinSelbergL χ ψ) ∧
      (∀ t : ℝ, isobaricRankinSelbergL χ ψ (1 + Complex.I * (t : ℂ)) ≠ 0) ∧
      Differentiable ℂ (siegelTwoStepDenominator (χ 0) (ψ 0)) ∧
      (∀ t : ℝ, siegelTwoStepDenominator (χ 0) (ψ 0) (Complex.I * (t : ℂ)) ≠ 0) ∧
      ¬ AnalyticAt ℂ (siegelTwoStepDenominator (χ 0) (χ 0)) 0 := by
  have hdisj : ∀ _ _ : Fin 2, chi8Complex ≠ chi8PrimeComplex := by
    intro _ _ heq
    have hval : chi8Complex 7 = chi8PrimeComplex 7 := congrArg (fun η ↦ η 7) heq
    have h7a : chi8Complex 7 = 1 := by
      change ((ZMod.χ₈ 7 : ℤ) : ℂ) = 1
      have hz : ZMod.χ₈ 7 = 1 := by decide
      rw [hz, Int.cast_one]
    have h7b : chi8PrimeComplex 7 = -1 := by
      change ((ZMod.χ₈' 7 : ℤ) : ℂ) = -1
      have hz : ZMod.χ₈' 7 = -1 := by decide
      rw [hz, Int.cast_neg, Int.cast_one]
    rw [h7a, h7b] at hval
    norm_num at hval
  have hsq8 : chi8Complex ^ 2 = 1 :=
    (ZMod.isQuadratic_χ₈.comp (Int.castRingHom ℂ)).sq_eq_one
  exact ⟨fun _ ↦ chi8Complex, fun _ ↦ chi8PrimeComplex,
    hdisj,
    differentiable_isobaricRankinSelbergL_of_disjoint hdisj,
    isobaricRankinSelbergL_edge_ne_zero_of_disjoint hdisj,
    chi8_siegel_regular_nonvanishing_witness.1,
    chi8_siegel_regular_nonvanishing_witness.2.2,
    not_analyticAt_siegelTwoStepDenominator_quadratic_zero chi8Complex_ne_one hsq8⟩

end AutomorphicForm.LanglandsShahidi.EdgeExamples

end
