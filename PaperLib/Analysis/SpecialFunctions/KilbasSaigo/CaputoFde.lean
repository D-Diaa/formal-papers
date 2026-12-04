module

public import PaperLib.Analysis.SpecialFunctions.KilbasSaigo.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Caputo and Riemann–Liouville Fractional Equations for Kilbas–Saigo Functions

Develops differentiability, termwise series derivatives, and power-weighted Caputo fractional
differential and Volterra integral identities for the real three-parameter Kilbas–Saigo
generalized Mittag-Leffler function $E_{\alpha, m, l}(x)$: for $0 < \alpha < 1$, $\beta > 0$,
$c \in \mathbb{R}$, and $x \ge 0$, the power-weighted profile
$f(t) = E_{\alpha, 1 + \beta / \alpha, \beta / \alpha}(c t^{\alpha + \beta})$ satisfies
$$({}^C D_{0^+}^\alpha f)(x) = c x^\beta f(x),
\qquad
\bigl(I_{0^+}^\alpha (t \mapsto c t^\beta f(t))\bigr)(x) = f(x) - 1,$$
specializing at $\beta = 1$, $c = -(1 + \alpha)^{-1}$ to the self-similar subdiffusive profile
$\Phi(t) = E_{\alpha, 1 + 1 / \alpha, 1 / \alpha}(-t^{1 + \alpha} / (1 + \alpha))$.

## Main definitions

- None; builds on `PaperLib.Real.kilbasSaigo` and `PaperLib.Real.kilbasSaigoCoeff`.

## Main results

- `PaperLib.Real.differentiable_kilbasSaigo`, `PaperLib.Real.continuous_kilbasSaigo`,
  `PaperLib.Real.hasDerivAt_kilbasSaigo`: differentiability, continuity, and termwise Maclaurin
  derivative of $x \mapsto E_{\alpha, m, l}(x)$ for $\alpha > 0$, $m > 0$.
- `PaperLib.Real.kilbasSaigoCoeff_one_add_div`, `PaperLib.Real.kilbasSaigoCoeff_one_add_inv`:
  Gamma-product simplifications at $(m, l) = (1 + \beta / \alpha, \beta / \alpha)$ and
  $(1 + 1 / \alpha, 1 / \alpha)$.
- `PaperLib.Real.contDiffOn_one_kilbasSaigo_rpow`,
  `PaperLib.Real.riemannLiouvilleIntegrable_deriv_kilbasSaigo_rpow`,
  `PaperLib.Real.caputoDeriv_kilbasSaigo_rpow`,
  `PaperLib.Real.riemannLiouvilleIntegral_mul_rpow_kilbasSaigo`: half-line $C^1$ regularity,
  Riemann–Liouville $(1 - \alpha)$-integrability of the derivative, power-weighted Caputo FDE,
  and Volterra integral equation.
- `PaperLib.Real.caputoDeriv_kilbasSaigo_profile`,
  `PaperLib.Real.riemannLiouvilleIntegral_kilbasSaigo_profile`: self-similar profile
  specializations $\beta = 1$, $c = -(1 + \alpha)^{-1}$.
- `PaperLib.Real.kilbasSaigoCoeff_zero_m`, `PaperLib.Real.not_summable_kilbasSaigo_zero_m`,
  `PaperLib.Real.kilbasSaigo_one_one_neg_three_halves_one_lt_zero`: sharpness of $m > 0$ and
  $\alpha l + 1 > 0$.

## References

- A. A. Kilbas and M. Saigo, *On Mittag-Leffler type function, fractional calculus operators and
  solutions of integral equations*, Integral Transforms Spec. Funct. **4** (1996), no. 4, 355–370.
  DOI: `10.1080/10652469608819121`.
- A. A. Kilbas, M. Saigo, and R. K. Saxena, *Generalized Mittag-Leffler function and generalized
  fractional calculus operators*, Integral Transforms Spec. Funct. **15** (2003), no. 1, 31–49.
  DOI: `10.1080/10652460310001600717`.
- A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and Applications of Fractional
  Differential Equations*, Elsevier, Amsterdam, 2006. DOI: `10.1016/s0304-0208(06)x8001-5`.
- R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer-Verlag, Berlin, 2014. DOI: `10.1007/978-3-662-43930-2`.
- K. Diethelm, *The Analysis of Fractional Differential Equations*, Springer-Verlag, Berlin, 2010.
  DOI: `10.1007/978-3-642-14574-2`.

## Tags

Kilbas-Saigo function, Caputo fractional derivative, Riemann-Liouville fractional integral,
fractional differential equation, Volterra integral equation, special functions
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Real Topology

namespace PaperLib.Real

open _root_.Real

/-! ### Real Differentiability, Continuity, and Termwise Derivative -/

/-- Global real differentiability of `PaperLib.Real.kilbasSaigo α m l` for $\alpha > 0$ and
$m > 0$. -/
theorem differentiable_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    Differentiable ℝ (kilbasSaigo α m l) :=
  (contDiff_kilbasSaigo hα hm l).differentiable (by simp)

/-- Global continuity of `PaperLib.Real.kilbasSaigo α m l` for $\alpha > 0$ and $m > 0$. -/
theorem continuous_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    Continuous (kilbasSaigo α m l) :=
  (contDiff_kilbasSaigo hα hm l).continuous

/-- Termwise real derivative of `PaperLib.Real.kilbasSaigo` for $\alpha > 0$ and $m > 0$. -/
theorem hasDerivAt_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l x : ℝ) :
    HasDerivAt (kilbasSaigo α m l)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * kilbasSaigoCoeff α m l (n + 1) * x ^ n) x := by
  have hiter := hasSum_iteratedDeriv_kilbasSaigo hα hm l 1 x
  rw [iteratedDeriv_one] at hiter
  have hcongr : (fun k : ℕ ↦ (((k + 1).factorial : ℝ) / (k.factorial : ℝ)) *
      kilbasSaigoCoeff α m l (k + 1) * x ^ k) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * kilbasSaigoCoeff α m l (k + 1) * x ^ k := by
    ext k
    have hfac : ((k + 1).factorial : ℝ) / (k.factorial : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    rw [hfac]
  rw [hcongr] at hiter
  rw [hiter.tsum_eq]
  exact (differentiable_kilbasSaigo hα hm l x).hasDerivAt

/-! ### Specialized Coefficients and Power-Weighted Caputo / Volterra Equations -/

/-- Explicit Gamma-product formula for `PaperLib.Real.kilbasSaigoCoeff` at
$(m, l) = (1 + \beta / \alpha, \beta / \alpha)$ when $\alpha \ne 0$. -/
theorem kilbasSaigoCoeff_one_add_div {α : ℝ} (hα : α ≠ 0) (β : ℝ) (n : ℕ) :
    kilbasSaigoCoeff α (1 + β / α) (β / α) n = ∏ i ∈ Finset.range n,
      Gamma (α * (i : ℝ) + β * ((i : ℝ) + 1) + 1) /
        Gamma ((α + β) * ((i : ℝ) + 1) + 1) := by
  rw [kilbasSaigoCoeff_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2 <;> (field_simp [hα]; ring)

/-- Explicit Gamma-product formula for `PaperLib.Real.kilbasSaigoCoeff` at
$(m, l) = (1 + 1 / \alpha, 1 / \alpha)$ when $\alpha \ne 0$. -/
theorem kilbasSaigoCoeff_one_add_inv {α : ℝ} (hα : α ≠ 0) (n : ℕ) :
    kilbasSaigoCoeff α (1 + 1 / α) (1 / α) n = ∏ i ∈ Finset.range n,
      Gamma (α * (i : ℝ) + (i : ℝ) + 2) /
        Gamma (α * ((i : ℝ) + 1) + (i : ℝ) + 2) := by
  rw [kilbasSaigoCoeff_one_add_div hα 1 n]
  exact Finset.prod_congr rfl fun i _ ↦ by congr 2 <;> ring

/-- For $\alpha > 0$, $m > 0$, $l, c \in \mathbb{R}$, and $p \ge 1$,
$t \mapsto E_{\alpha, m, l}(c t^p)$ is $C^1$ on $[0, \infty)$. -/
theorem contDiffOn_one_kilbasSaigo_rpow {α m p : ℝ} (hα : 0 < α) (hm : 0 < m)
    (l c : ℝ) (hp : 1 ≤ p) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ kilbasSaigo α m l (c * t ^ p)) (Ici 0) := by
  have hrpow : ContDiff ℝ 1 (fun t : ℝ ↦ t ^ p) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_rpow_const (Or.inr hp)).differentiableAt, ?_⟩
    rw [show deriv (fun t : ℝ ↦ t ^ p) = fun t : ℝ ↦ p * t ^ (p - 1) from
      funext fun t ↦ (hasDerivAt_rpow_const (Or.inr hp)).deriv]
    exact continuous_const.mul (continuous_rpow_const (by linarith))
  exact ((contDiff_infty.mp (contDiff_kilbasSaigo hα hm l) 1).comp
    (contDiff_const.mul hrpow)).contDiffOn

private lemma integrableOn_rlKernel_mul_rpow {ν q x : ℝ} (hν : 0 < ν) (hq : -1 < q)
    (hx : 0 < x) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ((x - t) ^ (ν - 1) / Gamma ν) * (a * t ^ q)) (Ioo 0 x) := by
  have hI : IntervalIntegrable (fun t : ℝ ↦ |t - 0| ^ q * |t - x| ^ (ν - 1)) volume 0 x :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow hq (by linarith)
  have hIoo : IntegrableOn (fun t : ℝ ↦ (a / Gamma ν) * (|t - 0| ^ q * |t - x| ^ (ν - 1)))
      (Ioo 0 x) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp hI).const_mul (a / Gamma ν)
  refine hIoo.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only; rw [sub_zero, abs_of_pos ht.1, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]; ring

private lemma rlIntegral_rpow_term {ν q x : ℝ} (hν : 0 < ν) (hq : -1 < q) (hx : 0 < x) (a : ℝ) :
    (∫ t in Ioo 0 x, ((x - t) ^ (ν - 1) / Gamma ν) * (a * t ^ q)) =
      a * (Gamma (q + 1) / Gamma (ν + q + 1) * x ^ (ν + q)) := by
  have hpull : (∫ t in Ioo 0 x, ((x - t) ^ (ν - 1) / Gamma ν) * (a * t ^ q)) =
      a * MeasureTheory.riemannLiouvilleIntegral ν 0 (fun t ↦ (t - 0) ^ q) x := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [sub_zero, smul_eq_mul]; ring
  rw [hpull, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hν hq hx, sub_zero]

private lemma hasSum_rlIntegral_rpow_series {ν x : ℝ} {a : ℕ → ℝ} {q : ℕ → ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hx : 0 < x) (hq : ∀ n, -1 < q n) (hf_meas : Measurable f)
    (hf_eq : ∀ t ∈ Ioo 0 x, f t = ∑' n : ℕ, a n * t ^ q n)
    (hsum_abs : Summable fun n : ℕ ↦
      |a n| * (Gamma (q n + 1) / Gamma (ν + q n + 1) * x ^ (ν + q n))) :
    MeasureTheory.RiemannLiouvilleIntegrable ν 0 f x ∧
      HasSum (fun n : ℕ ↦ a n * (Gamma (q n + 1) / Gamma (ν + q n + 1) * x ^ (ν + q n)))
        (MeasureTheory.riemannLiouvilleIntegral ν 0 f x) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 x)
  let F : ℕ → ℝ → ℝ := fun n t ↦ ((x - t) ^ (ν - 1) / Gamma ν) * (a n * t ^ q n)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ :=
    fun n ↦ integrableOn_rlKernel_mul_rpow hν (hq n) hx (a n)
  have hG : 0 < Gamma ν := Gamma_pos_of_pos hν
  have hsum_norm : Summable fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ := hsum_abs.congr fun n ↦ by
    rw [← rlIntegral_rpow_term hν (hq n) hx |a n|]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [F]; symm
    rw [_root_.Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (rpow_pos_of_pos (sub_pos.mpr ht.2) _), abs_of_pos hG, abs_mul,
      abs_of_pos (rpow_pos_of_pos ht.1 _)]
  have hint : MeasureTheory.RiemannLiouvilleIntegrable ν 0 f x := by
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    refine ⟨((((measurable_const.sub measurable_id).pow_const _).div_const _).smul
      hf_meas).aestronglyMeasurable, ?_⟩
    have hae : (fun t : ℝ ↦ ‖((x - t) ^ (ν - 1) / Gamma ν) • f t‖ₑ) ≤ᵐ[μ]
        fun t : ℝ ↦ ∑' n : ℕ, ‖F n t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [F]; rw [smul_eq_mul, hf_eq t ht, ← tsum_mul_left]
      exact eNorm_tsum_le_tsum_eNorm (f := fun n ↦ F n t)
    refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
    rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
    have hl (n : ℕ) : ∫⁻ t, ‖F n t‖ₑ ∂μ = ‖∫ t, ‖F n t‖ ∂μ‖ₑ :=
      (eNorm_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
    simp_rw [hl]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top
  refine ⟨hint, ?_⟩
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have heq_int : MeasureTheory.riemannLiouvilleIntegral ν 0 f x = ∫ t, (∑' n : ℕ, F n t) ∂μ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      dsimp only [F]; rw [smul_eq_mul, hf_eq t ht, ← tsum_mul_left]
  rw [heq_int]; exact htsum.congr_fun fun n ↦ (rlIntegral_rpow_term hν (hq n) hx (a n)).symm

private lemma kilbasSaigo_caputoTerm_cancel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (α + β) * kilbasSaigoCoeff α (1 + β / α) (β / α) (n + 1) *
      (Gamma ((α + β) * ((n : ℝ) + 1)) / Gamma ((α + β) * (n : ℝ) + β + 1)) =
      kilbasSaigoCoeff α (1 + β / α) (β / α) n := by
  let u : ℝ := (α + β) * ((n : ℝ) + 1)
  let v : ℝ := (α + β) * (n : ℝ) + β + 1
  have hu : 0 < u := by dsimp only [u]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  rw [kilbasSaigoCoeff_succ]; set b := kilbasSaigoCoeff α (1 + β / α) (β / α) n
  have ha1 : α * ((n : ℝ) * (1 + β / α) + β / α) + 1 = v := by dsimp only [v]; field_simp [hα.ne']
  have ha2 : α * ((n : ℝ) * (1 + β / α) + β / α + 1) + 1 = u + 1 := by
    dsimp only [u]; field_simp [hα.ne']; ring
  change ((n + 1 : ℕ) : ℝ) * (α + β) *
    (b * (Gamma (α * ((n : ℝ) * (1 + β / α) + β / α) + 1) /
      Gamma (α * ((n : ℝ) * (1 + β / α) + β / α + 1) + 1))) *
    (Gamma u / Gamma v) = b
  rw [ha1, ha2, show ((n + 1 : ℕ) : ℝ) * (α + β) = u by dsimp only [u]; push_cast; ring,
    Gamma_add_one hu.ne']
  field_simp [hu.ne', (Gamma_pos_of_pos hu).ne', (Gamma_pos_of_pos hv).ne']

private lemma deriv_kilbasSaigo_rpow_eq_tsum {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    deriv (fun s : ℝ ↦ kilbasSaigo α (1 + β / α) (β / α) (c * s ^ (α + β))) t =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * (α + β) *
        kilbasSaigoCoeff α (1 + β / α) (β / α) (n + 1) * c ^ (n + 1)) *
        t ^ ((α + β) * ((n : ℝ) + 1) - 1) := by
  have hd := (hasDerivAt_kilbasSaigo hα (m := 1 + β / α) (by positivity) (β / α)
    (c * t ^ (α + β))).comp t ((hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul c)
  change deriv (kilbasSaigo α (1 + β / α) (β / α) ∘ fun s ↦ c * s ^ (α + β)) t = _
  rw [hd.deriv, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_
  rw [mul_pow, ← rpow_natCast (t ^ (α + β)), ← rpow_mul ht.le, pow_succ]
  have hpow : t ^ ((α + β) * (n : ℝ)) * t ^ (α + β - 1) = t ^ ((α + β) * ((n : ℝ) + 1) - 1) := by
    rw [← rpow_add ht]; congr 1; ring
  linear_combination ((n + 1 : ℕ) : ℝ) * (α + β) *
    kilbasSaigoCoeff α (1 + β / α) (β / α) (n + 1) * c ^ n * c * hpow

private lemma caputo_kilbasSaigo_rpow_aux {α β c x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hx : 0 < x) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0
        (deriv fun t : ℝ ↦ kilbasSaigo α (1 + β / α) (β / α) (c * t ^ (α + β))) x ∧
      HasSum (fun n : ℕ ↦ (c * x ^ β) *
          (kilbasSaigoCoeff α (1 + β / α) (β / α) n * (c * x ^ (α + β)) ^ n))
        (MeasureTheory.caputoDeriv α 0
          (fun t : ℝ ↦ kilbasSaigo α (1 + β / α) (β / α) (c * t ^ (α + β))) x) := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) * (α + β) * kilbasSaigoCoeff α (1 + β / α) (β / α) (n + 1) * c ^ (n + 1)
  let q : ℕ → ℝ := fun n ↦ (α + β) * ((n : ℝ) + 1) - 1
  have hm : 0 < 1 + β / α := by positivity
  have hl : 0 < α * (β / α) + 1 := by rw [mul_div_cancel₀ β hα0.ne']; positivity
  have hq : ∀ n, -1 < q n := fun n ↦ by
    have hpos : 0 < (α + β) * ((n : ℝ) + 1) := by positivity
    dsimp only [q]; linarith
  have hterm : ∀ (w : ℝ) (n : ℕ),
      (((n + 1 : ℕ) : ℝ) * (α + β) * kilbasSaigoCoeff α (1 + β / α) (β / α) (n + 1) *
        w ^ (n + 1)) * (Gamma (q n + 1) / Gamma (1 - α + q n + 1) *
        x ^ (1 - α + q n)) =
      (w * x ^ β) * (kilbasSaigoCoeff α (1 + β / α) (β / α) n * (w * x ^ (α + β)) ^ n) := by
    intro w n
    rw [show q n + 1 = (α + β) * ((n : ℝ) + 1) by dsimp only [q]; ring,
      show 1 - α + q n + 1 = (α + β) * (n : ℝ) + β + 1 by dsimp only [q]; ring,
      show 1 - α + q n = β + (α + β) * (n : ℝ) by dsimp only [q]; ring,
      rpow_add hx, rpow_mul hx.le, rpow_natCast, pow_succ, mul_pow]
    linear_combination (w * x ^ β * w ^ n * (x ^ (α + β)) ^ n) *
      kilbasSaigo_caputoTerm_cancel hα0 hβ n
  have hsum_abs : Summable fun n : ℕ ↦
      |a n| * (Gamma (q n + 1) / Gamma (1 - α + q n + 1) * x ^ (1 - α + q n)) :=
    ((hasSum_kilbasSaigo hα0 hm (β / α) (|c| * x ^ (α + β))).summable.mul_left
      (|c| * x ^ β)).congr fun n ↦ by
      rw [← hterm |c| n]; congr 1; dsimp only [a]
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : 0 < α + β),
        abs_of_pos (kilbasSaigoCoeff_pos hα0 hm.le hl (n + 1)), abs_pow]
  obtain ⟨hint, hhas⟩ := hasSum_rlIntegral_rpow_series (by linarith) hx hq (measurable_deriv _)
    (fun t ht ↦ deriv_kilbasSaigo_rpow_eq_tsum hα0 hβ ht.1) hsum_abs
  rw [← MeasureTheory.caputoDeriv_def] at hhas
  exact ⟨hint, hhas.congr_fun fun n ↦ (hterm c n).symm⟩

/-- Riemann–Liouville $(1 - \alpha)$-integrability of the derivative of
$t \mapsto E_{\alpha, 1 + \beta / \alpha, \beta / \alpha}(c t^{\alpha + \beta})$ for
$0 < \alpha < 1$, $\beta > 0$, $x \ge 0$. -/
theorem riemannLiouvilleIntegrable_deriv_kilbasSaigo_rpow {α β x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (c : ℝ) (hx : 0 ≤ x) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0
      (deriv fun t : ℝ ↦ kilbasSaigo α (1 + β / α) (β / α) (c * t ^ (α + β))) x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le le_rfl _
  · exact (caputo_kilbasSaigo_rpow_aux hα0 hα1 hβ hx_pos).1

/-- **Kilbas–Saigo Caputo fractional differential equation**: for $0 < \alpha < 1$, $\beta > 0$,
$c \in \mathbb{R}$, and $x \ge 0$, $f(t) = E_{\alpha, 1 + \beta / \alpha, \beta / \alpha}
(c t^{\alpha + \beta})$ satisfies $({}^C D_{0^+}^\alpha f)(x) = c x^\beta f(x)$. -/
theorem caputoDeriv_kilbasSaigo_rpow {α β x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (c : ℝ) (hx : 0 ≤ x) :
    MeasureTheory.caputoDeriv α 0
        (fun t : ℝ ↦ kilbasSaigo α (1 + β / α) (β / α) (c * t ^ (α + β))) x =
      c * x ^ β * kilbasSaigo α (1 + β / α) (β / α) (c * x ^ (α + β)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [MeasureTheory.caputoDeriv_def, zero_rpow hβ.ne']
  · exact (caputo_kilbasSaigo_rpow_aux hα0 hα1 hβ hx_pos).2.unique
      ((hasSum_kilbasSaigo hα0 (m := 1 + β / α) (by positivity) (β / α)
        (c * x ^ (α + β))).mul_left (c * x ^ β))

/-- **Kilbas–Saigo Volterra fractional integral equation**: for $\alpha > 0$, $\beta > 0$,
$c \in \mathbb{R}$, and $x \ge 0$, $f(t) = E_{\alpha, 1 + \beta / \alpha, \beta / \alpha}
(c t^{\alpha + \beta})$ satisfies $(I_{0^+}^\alpha (t \mapsto c t^\beta f(t)))(x) = f(x) - 1$. -/
theorem riemannLiouvilleIntegral_mul_rpow_kilbasSaigo {α β x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (c : ℝ) (hx : 0 ≤ x) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (fun t : ℝ ↦ c * t ^ β * kilbasSaigo α (1 + β / α) (β / α) (c * t ^ (α + β))) x =
      kilbasSaigo α (1 + β / α) (β / α) (c * x ^ (α + β)) - 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [zero_rpow (by positivity : α + β ≠ 0)]
  · let a : ℕ → ℝ := fun n ↦ kilbasSaigoCoeff α (1 + β / α) (β / α) n * c ^ (n + 1)
    let q : ℕ → ℝ := fun n ↦ (α + β) * (n : ℝ) + β
    have hm : 0 < 1 + β / α := by positivity
    have hl : 0 < α * (β / α) + 1 := by rw [mul_div_cancel₀ β hα.ne']; positivity
    have hq : ∀ n, -1 < q n := fun n ↦ by
      have hpos : 0 < q n := by dsimp only [q]; positivity
      linarith
    have hterm : ∀ (w : ℝ) (n : ℕ),
        (kilbasSaigoCoeff α (1 + β / α) (β / α) n * w ^ (n + 1)) *
          (Gamma (q n + 1) / Gamma (α + q n + 1) * x ^ (α + q n)) =
        kilbasSaigoCoeff α (1 + β / α) (β / α) (n + 1) * (w * x ^ (α + β)) ^ (n + 1) := by
      intro w n; rw [kilbasSaigoCoeff_succ]
      have ha1 : α * ((n : ℝ) * (1 + β / α) + β / α) + 1 = q n + 1 := by
        dsimp only [q]; field_simp [hα.ne']
      have ha2 : α * ((n : ℝ) * (1 + β / α) + β / α + 1) + 1 = α + q n + 1 := by
        dsimp only [q]; field_simp [hα.ne']; ring
      rw [ha1, ha2, show α + q n = (α + β) * ((n + 1 : ℕ) : ℝ) by dsimp only [q]; push_cast; ring,
        rpow_mul hx_pos.le, rpow_natCast, mul_pow]; ring
    have hf_eq : ∀ t ∈ Ioo 0 x,
        c * t ^ β * kilbasSaigo α (1 + β / α) (β / α) (c * t ^ (α + β)) =
          ∑' n : ℕ, a n * t ^ q n := fun t ht ↦ by
      rw [← (hasSum_kilbasSaigo hα hm (β / α) (c * t ^ (α + β))).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [a, q]
      rw [mul_pow, ← rpow_natCast (t ^ (α + β)), ← rpow_mul ht.1.le, pow_succ]
      have hpow : t ^ β * t ^ ((α + β) * (n : ℝ)) = t ^ ((α + β) * (n : ℝ) + β) := by
        rw [← rpow_add ht.1]; congr 1; ring
      linear_combination kilbasSaigoCoeff α (1 + β / α) (β / α) n * c ^ n * c * hpow
    have hmeas : Measurable
        (fun t : ℝ ↦ c * t ^ β * kilbasSaigo α (1 + β / α) (β / α) (c * t ^ (α + β))) :=
      (measurable_const.mul (measurable_id.pow_const _)).mul
        ((continuous_kilbasSaigo hα hm (β / α)).measurable.comp
          (measurable_const.mul (measurable_id.pow_const _)))
    have hsum_abs : Summable fun n : ℕ ↦
        |a n| * (Gamma (q n + 1) / Gamma (α + q n + 1) * x ^ (α + q n)) :=
      ((summable_nat_add_iff 1).mpr
        (hasSum_kilbasSaigo hα hm (β / α) (|c| * x ^ (α + β))).summable).congr fun n ↦ by
        rw [← hterm |c| n]; congr 1; dsimp only [a]
        rw [abs_mul, abs_of_pos (kilbasSaigoCoeff_pos hα hm.le hl n), abs_pow]
    obtain ⟨_, hhas⟩ := hasSum_rlIntegral_rpow_series hα hx_pos hq hmeas hf_eq hsum_abs
    have hrhs : HasSum (fun n : ℕ ↦
        kilbasSaigoCoeff α (1 + β / α) (β / α) (n + 1) * (c * x ^ (α + β)) ^ (n + 1))
        (kilbasSaigo α (1 + β / α) (β / α) (c * x ^ (α + β)) - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr (hasSum_kilbasSaigo hα hm (β / α) (c * x ^ (α + β)))
    exact (hhas.congr_fun fun n ↦ (hterm c n).symm).unique hrhs

/-- Self-similar profile Caputo FDE: for $0 < \alpha < 1$ and $x \ge 0$,
$\Phi(t) = E_{\alpha, 1 + 1 / \alpha, 1 / \alpha}(-t^{1 + \alpha} / (1 + \alpha))$ satisfies
$({}^C D_{0^+}^\alpha \Phi)(x) = -\frac{1}{1 + \alpha} x \Phi(x)$. -/
theorem caputoDeriv_kilbasSaigo_profile {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    MeasureTheory.caputoDeriv α 0
        (fun t : ℝ ↦ kilbasSaigo α (1 + 1 / α) (1 / α) (-(t ^ (1 + α)) / (1 + α))) x =
      -(1 / (1 + α)) * x *
        kilbasSaigo α (1 + 1 / α) (1 / α) (-(x ^ (1 + α)) / (1 + α)) := by
  have h := caputoDeriv_kilbasSaigo_rpow hα0 hα1 zero_lt_one (-(1 / (1 + α))) hx
  have harg : ∀ t : ℝ, -(1 / (1 + α)) * t ^ (α + 1) = -(t ^ (1 + α)) / (1 + α) := fun t ↦ by
    rw [add_comm α 1]; ring
  simp_rw [harg] at h; rw [h, rpow_one]

/-- Self-similar profile Volterra integral identity: for $\alpha > 0$ and $x \ge 0$,
$\Phi(t) = E_{\alpha, 1 + 1 / \alpha, 1 / \alpha}(-t^{1 + \alpha} / (1 + \alpha))$ satisfies
$(I_{0^+}^\alpha (t \mapsto -\frac{1}{1 + \alpha} t \Phi(t)))(x) = \Phi(x) - 1$. -/
theorem riemannLiouvilleIntegral_kilbasSaigo_profile {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (fun t : ℝ ↦ -(1 / (1 + α)) * t *
          kilbasSaigo α (1 + 1 / α) (1 / α) (-(t ^ (1 + α)) / (1 + α))) x =
      kilbasSaigo α (1 + 1 / α) (1 / α) (-(x ^ (1 + α)) / (1 + α)) - 1 := by
  have h := riemannLiouvilleIntegral_mul_rpow_kilbasSaigo hα zero_lt_one (-(1 / (1 + α))) hx
  have harg : ∀ t : ℝ, -(1 / (1 + α)) * t ^ (α + 1) = -(t ^ (1 + α)) / (1 + α) := fun t ↦ by
    rw [add_comm α 1]; ring
  simp_rw [harg, rpow_one] at h; exact h

/-! ### Hypothesis Sharpness and Boundary Divergence Witnesses -/

/-- At $m = 0$, `PaperLib.Real.kilbasSaigoCoeff α 0 l n` collapses to
$(\Gamma(\alpha l + 1) / \Gamma(\alpha(l + 1) + 1))^n$. -/
theorem kilbasSaigoCoeff_zero_m (α l : ℝ) (n : ℕ) :
    kilbasSaigoCoeff α 0 l n =
      (Gamma (α * l + 1) / Gamma (α * (l + 1) + 1)) ^ n := by
  simp [kilbasSaigoCoeff_def, div_pow]

/-- Sharpness of $m > 0$ for entireness: at $(\alpha, m, l) = (1, 0, 0)$ and $x = 1$, the
Kilbas–Saigo series diverges. -/
theorem not_summable_kilbasSaigo_zero_m :
    ¬ Summable fun n : ℕ ↦ kilbasSaigoCoeff 1 0 0 n * (1 : ℝ) ^ n := by
  intro hs
  have heq : ∀ n : ℕ, kilbasSaigoCoeff 1 0 0 n * (1 : ℝ) ^ n = 1 := fun n ↦ by
    rw [kilbasSaigoCoeff_zero_m, mul_zero, zero_add, mul_one, Gamma_one,
      show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two, div_one, one_pow, mul_one]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hs.tendsto_atTop_zero.congr heq))

/-- Sharpness of $\alpha l + 1 > 0$ for positivity on $[0, \infty)$:
$E_{1, 1, -3 / 2}(1) < 0$. -/
theorem kilbasSaigo_one_one_neg_three_halves_one_lt_zero :
    kilbasSaigo 1 1 (-3 / 2) 1 < 0 := by
  have hc1 : kilbasSaigoCoeff 1 1 (-3 / 2) 1 = -2 := by
    rw [kilbasSaigoCoeff_succ, kilbasSaigoCoeff_zero]
    have hG := Gamma_add_one (by norm_num : (-(1 / 2) : ℝ) ≠ 0)
    rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] at hG
    have hGpos : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2) by norm_num,
      show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, hG]
    have hGneg_ne : Gamma (-(1 / 2) : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hG; exact hGpos.ne' hG
    field_simp [hGneg_ne]
  have hneg : ∀ n : ℕ, kilbasSaigoCoeff 1 1 (-3 / 2) (n + 1) ≤ 0 := by
    intro n; induction n with
    | zero => rw [Nat.zero_add, hc1]; norm_num
    | succ n ih =>
      rw [kilbasSaigoCoeff_succ]
      have hpos1 : 0 < (1 : ℝ) * (((n + 1 : ℕ) : ℝ) * 1 + -3 / 2) + 1 := by push_cast; linarith
      have hpos2 : 0 < (1 : ℝ) * (((n + 1 : ℕ) : ℝ) * 1 + -3 / 2 + 1) + 1 := by
        push_cast; linarith
      exact mul_nonpos_of_nonpos_of_nonneg ih
        (div_nonneg (Gamma_pos_of_pos hpos1).le (Gamma_pos_of_pos hpos2).le)
  have hs := (summable_norm_kilbasSaigo_term zero_lt_one zero_lt_one (-3 / 2) 1).of_norm
  rw [← (hasSum_kilbasSaigo zero_lt_one zero_lt_one (-3 / 2) 1).tsum_eq, hs.tsum_eq_zero_add]
  have hs1 : Summable fun n : ℕ ↦ kilbasSaigoCoeff 1 1 (-3 / 2) (n + 1) * (1 : ℝ) ^ (n + 1) :=
    hs.comp_injective (add_left_injective 1)
  have htail_le : (∑' n : ℕ, kilbasSaigoCoeff 1 1 (-3 / 2) (n + 2) * (1 : ℝ) ^ (n + 2)) ≤ 0 :=
    tsum_nonpos fun n ↦ by simpa using hneg (n + 1)
  rw [hs1.tsum_eq_zero_add]
  simp only [kilbasSaigoCoeff_zero, pow_zero, mul_one, Nat.zero_add, pow_one, hc1]; linarith

end PaperLib.Real
