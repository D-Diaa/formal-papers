module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Distinguished Continuous Logarithm and Second-Difference Reconstruction

Develops the distinguished continuous logarithm $\mathrm{Ln}\,f : \mathbb{R} \to \mathbb{C}$ of a
nonvanishing normalized continuous function $f : \mathbb{R} \to \mathbb{C}$ with $f(0) = 1$, complex
principal-branch Taylor comparison bounds, the symmetric second finite-difference operator
$\Delta_h^2$, and Khartov's discrete second-difference reconstruction and error estimates:

1. **Distinguished continuous logarithm** (`PaperLib.ProbabilityTheory.distinguishedLog`):
   existence and uniqueness of the continuous lift $\psi : \mathbb{R} \to \mathbb{C}$ with
   $\psi(0) = 0$ and $e^{\psi(t)} = f(t)$ (`existsUnique_continuous_log_real`), functional equation
   under products, inverses, quotients, Hermitian symmetry, real-part modulus formula, compact
   uniform continuity, and principal-logarithm quadratic approximation
   (`norm_sub_exp_sub_one_le_sq`).
2. **Second finite differences and discrete reconstruction**
   (`PaperLib.ProbabilityTheory.secondDiff`, `PaperLib.ProbabilityTheory.khartovSum`,
   `PaperLib.ProbabilityTheory.khartovRecon`): algebraic linearity, exponential-ratio identity
   $\exp(\Delta_h^2 g(t)) = f(t-h)f(t+h)/f(t)^2$, discrete telescoping identity
   (`khartovSum_secondDiff`), imaginary-drift-eliminated reconstruction (`khartovRecon_secondDiff`),
   and weighted triangular error bounds (`norm_khartovSum_le`, `norm_khartovRecon_le`).

## Main declarations

* `PaperLib.ProbabilityTheory.existsUnique_continuous_log_real`,
  `PaperLib.ProbabilityTheory.distinguishedLog`,
  `PaperLib.ProbabilityTheory.distinguishedLog_def`,
  `PaperLib.ProbabilityTheory.exp_distinguishedLog`,
  `PaperLib.ProbabilityTheory.distinguishedLog_eq`,
  `PaperLib.ProbabilityTheory.distinguishedLog_exp`.
* `PaperLib.ProbabilityTheory.distinguishedLog_mul`,
  `PaperLib.ProbabilityTheory.distinguishedLog_inv`,
  `PaperLib.ProbabilityTheory.distinguishedLog_div`,
  `PaperLib.ProbabilityTheory.distinguishedLog_neg`,
  `PaperLib.ProbabilityTheory.distinguishedLog_charFun_neg`,
  `PaperLib.ProbabilityTheory.norm_sub_exp_sub_one_le_sq`.
* `PaperLib.ProbabilityTheory.secondDiff`, `PaperLib.ProbabilityTheory.exp_secondDiff`,
  `PaperLib.ProbabilityTheory.khartovSum`, `PaperLib.ProbabilityTheory.khartovSum_secondDiff`,
  `PaperLib.ProbabilityTheory.norm_khartovSum_le`, `PaperLib.ProbabilityTheory.khartovRecon`,
  `PaperLib.ProbabilityTheory.khartovRecon_secondDiff`,
  `PaperLib.ProbabilityTheory.norm_khartovRecon_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate

namespace PaperLib.ProbabilityTheory

/-! ### Distinguished continuous logarithm on $\mathbb{R}$ -/

section DistinguishedLog

private lemma eq_zero_of_exp_eq_one_real {φ : ℝ → ℂ} (hφc : Continuous φ) (hφ0 : φ 0 = 0)
    (hφexp : ∀ t : ℝ, Complex.exp (φ t) = 1) (t : ℝ) : φ t = 0 := by
  have hTeq : {s : ℝ | φ s = 0} = {s : ℝ | ‖φ s‖ < 1} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hφexp s)
    by_cases hk0 : k = 0
    · simp [hk, hk0]
    · exfalso
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at h
      nlinarith [Real.pi_gt_three]
  have hT_univ : {s : ℝ | φ s = 0} = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_eq hφc continuous_const,
      hTeq ▸ isOpen_lt hφc.norm continuous_const⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, hφ0⟩)
  change t ∈ {s : ℝ | φ s = 0}
  rw [hT_univ]
  trivial

/-- **Existence and uniqueness of the distinguished continuous logarithm**: every continuous
nonvanishing function $f : \mathbb{R} \to \mathbb{C}$ with $f(0) = 1$ admits a unique continuous
function $\psi : \mathbb{R} \to \mathbb{C}$ satisfying $\psi(0) = 0$ and $\exp(\psi(t)) = f(t)$ for
all $t \in \mathbb{R}$. -/
theorem existsUnique_continuous_log_real {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) :
    ∃! ψ : ℝ → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧ ∀ t : ℝ, Complex.exp (ψ t) = f t := by
  have hsimply : IsSimplyConnected (Set.univ : Set ℝ) :=
    (Homeomorph.Set.univ ℝ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g, hgc, hgexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsimply isOpen_univ
    hf.continuousOn (by rintro ⟨t, -, ht⟩; exact hfne t ht)
  have hgc' : Continuous g := continuousOn_univ.mp hgc
  have hg0 : Complex.exp (g 0) = 1 := by simpa [hf0] using hgexp (Set.mem_univ (0 : ℝ))
  refine ⟨fun t ↦ g t - g 0, ⟨hgc'.sub continuous_const, sub_self _, fun t ↦ ?_⟩, ?_⟩
  · rw [Complex.exp_sub, hg0, div_one]
    exact hgexp (Set.mem_univ t)
  · rintro ψ ⟨hψc, hψ0, hψexp⟩
    funext t
    exact sub_eq_zero.mp <| eq_zero_of_exp_eq_one_real (hψc.sub (hgc'.sub continuous_const))
      (by simp [hψ0])
      (fun s ↦ by
        simp only [Pi.sub_apply]
        rw [Complex.exp_sub, hψexp s, Complex.exp_sub, hg0, div_one,
          show Complex.exp (g s) = f s from hgexp (Set.mem_univ s), div_self (hfne s)]) t

/-- The distinguished continuous logarithm $\mathrm{Ln}\,f : \mathbb{R} \to \mathbb{C}$ of a
continuous nonvanishing function $f : \mathbb{R} \to \mathbb{C}$ with $f(0) = 1$ (defaulting to $0$
when the domain conditions are not met). -/
def distinguishedLog (f : ℝ → ℂ) : ℝ → ℂ :=
  @dite (ℝ → ℂ) (Continuous f ∧ f 0 = 1 ∧ ∀ t : ℝ, f t ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_continuous_log_real h.1 h.2.1 h.2.2).exists.choose)
    (fun _ ↦ 0)

/-- Defining equation for `PaperLib.ProbabilityTheory.distinguishedLog`. -/
theorem distinguishedLog_def (f : ℝ → ℂ) :
    distinguishedLog f =
      @dite (ℝ → ℂ) (Continuous f ∧ f 0 = 1 ∧ ∀ t : ℝ, f t ≠ 0) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_continuous_log_real h.1 h.2.1 h.2.2).exists.choose)
        (fun _ ↦ 0) := (rfl)

/-- Continuity of `PaperLib.ProbabilityTheory.distinguishedLog`. -/
@[fun_prop]
theorem continuous_distinguishedLog (f : ℝ → ℂ) : Continuous (distinguishedLog f) := by
  classical
  rw [distinguishedLog_def]
  split_ifs with h
  · exact (existsUnique_continuous_log_real h.1 h.2.1 h.2.2).exists.choose_spec.1
  · exact continuous_const

@[simp, grind =]
theorem distinguishedLog_zero (f : ℝ → ℂ) : distinguishedLog f 0 = 0 := by
  classical
  rw [distinguishedLog_def]
  split_ifs with h
  · exact (existsUnique_continuous_log_real h.1 h.2.1 h.2.2).exists.choose_spec.2.1
  · rfl

/-- Uniform continuity of `distinguishedLog f` on every compact interval $[a, b]$. -/
theorem uniformContinuousOn_distinguishedLog_Icc (f : ℝ → ℂ) (a b : ℝ) :
    UniformContinuousOn (distinguishedLog f) (Set.Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous (continuous_distinguishedLog f).continuousOn

/-- Exponential recovery $\exp((\mathrm{Ln}\,f)(t)) = f(t)$ for continuous nonvanishing $f$ with
$f(0) = 1$. -/
theorem exp_distinguishedLog {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) (t : ℝ) :
    Complex.exp (distinguishedLog f t) = f t := by
  have h : Continuous f ∧ f 0 = 1 ∧ ∀ s : ℝ, f s ≠ 0 := ⟨hf, hf0, hfne⟩
  rw [distinguishedLog_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_continuous_log_real hf hf0 hfne).exists.choose_spec.2.2 t

/-- Uniqueness characterization of `PaperLib.ProbabilityTheory.distinguishedLog`: if $\psi$ is
continuous with $\psi(0) = 0$ and $\exp(\psi(t)) = f(t)$ everywhere, then $\mathrm{Ln}\,f = \psi$.
-/
theorem distinguishedLog_eq {f ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 0)
    (hexp : ∀ t : ℝ, Complex.exp (ψ t) = f t) : distinguishedLog f = ψ := by
  have hf : Continuous f := by
    rw [show f = fun t ↦ Complex.exp (ψ t) from funext fun t ↦ (hexp t).symm]
    exact Complex.continuous_exp.comp hψ
  have hf0 : f 0 = 1 := by rw [← hexp 0, hψ0, Complex.exp_zero]
  have hfne : ∀ t : ℝ, f t ≠ 0 := fun t ↦ by rw [← hexp t]; exact Complex.exp_ne_zero _
  have h : Continuous f ∧ f 0 = 1 ∧ ∀ t : ℝ, f t ≠ 0 := ⟨hf, hf0, hfne⟩
  rw [distinguishedLog_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ((existsUnique_continuous_log_real hf hf0 hfne).unique ⟨hψ, hψ0, hexp⟩
    (existsUnique_continuous_log_real hf hf0 hfne).exists.choose_spec).symm

/-- Pointwise uniqueness characterization of `PaperLib.ProbabilityTheory.distinguishedLog`. -/
theorem distinguishedLog_apply_eq {f ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 0)
    (hexp : ∀ s : ℝ, Complex.exp (ψ s) = f s) (t : ℝ) : distinguishedLog f t = ψ t :=
  congrFun (distinguishedLog_eq hψ hψ0 hexp) t

@[simp, grind =]
theorem distinguishedLog_one : distinguishedLog 1 = 0 :=
  distinguishedLog_eq continuous_const rfl fun _ ↦ Complex.exp_zero

/-- Exact left-inverse property $\mathrm{Ln}(\exp \circ \psi) = \psi$ for continuous $\psi$ with
$\psi(0) = 0$. -/
@[simp]
theorem distinguishedLog_exp {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) :
    distinguishedLog (fun t ↦ Complex.exp (ψ t)) = ψ :=
  distinguishedLog_eq hψ hψ0 fun _ ↦ rfl

/-- Additivity of `distinguishedLog` on products of normalized continuous nonvanishing functions. -/
theorem distinguishedLog_mul {f g : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) (hg : Continuous g) (hg0 : g 0 = 1) (hgne : ∀ t : ℝ, g t ≠ 0) :
    distinguishedLog (f * g) = distinguishedLog f + distinguishedLog g :=
  distinguishedLog_eq ((continuous_distinguishedLog f).add (continuous_distinguishedLog g))
    (by simp) fun t ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [Complex.exp_add, exp_distinguishedLog hf hf0 hfne, exp_distinguishedLog hg hg0 hgne]

/-- Inversion law $\mathrm{Ln}(f^{-1}) = -\mathrm{Ln}\,f$. -/
theorem distinguishedLog_inv {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) :
    distinguishedLog f⁻¹ = -distinguishedLog f :=
  distinguishedLog_eq (continuous_distinguishedLog f).neg (by simp) fun t ↦ by
    simp only [Pi.neg_apply, Pi.inv_apply]
    rw [Complex.exp_neg, exp_distinguishedLog hf hf0 hfne]

/-- Quotient law $\mathrm{Ln}(f / g) = \mathrm{Ln}\,f - \mathrm{Ln}\,g$. -/
theorem distinguishedLog_div {f g : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) (hg : Continuous g) (hg0 : g 0 = 1) (hgne : ∀ t : ℝ, g t ≠ 0) :
    distinguishedLog (f / g) = distinguishedLog f - distinguishedLog g :=
  distinguishedLog_eq ((continuous_distinguishedLog f).sub (continuous_distinguishedLog g))
    (by simp) fun t ↦ by
      simp only [Pi.sub_apply, Pi.div_apply]
      rw [Complex.exp_sub, exp_distinguishedLog hf hf0 hfne, exp_distinguishedLog hg hg0 hgne]

/-- Real part formula $\mathrm{Re}((\mathrm{Ln}\,f)(t)) = \log \|f(t)\|$. -/
theorem re_distinguishedLog {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) (t : ℝ) :
    (distinguishedLog f t).re = Real.log ‖f t‖ := by
  have hnorm : Real.exp (distinguishedLog f t).re = ‖f t‖ := by
    rw [← Complex.norm_exp, exp_distinguishedLog hf hf0 hfne]
  rw [← hnorm, Real.log_exp]

/-- Hermitian symmetry $(\mathrm{Ln}\,f)(-t) = \overline{(\mathrm{Ln}\,f)(t)}$ whenever
$f(-t) = \overline{f(t)}$. -/
theorem distinguishedLog_neg {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) (hconj : ∀ t : ℝ, f (-t) = conj (f t)) (t : ℝ) :
    distinguishedLog f (-t) = conj (distinguishedLog f t) := by
  have heq : distinguishedLog f = fun s ↦ conj (distinguishedLog f (-s)) :=
    distinguishedLog_eq
      (Complex.continuous_conj.comp ((continuous_distinguishedLog f).comp continuous_neg))
      (by simp) fun s ↦ by
        rw [Complex.exp_conj, exp_distinguishedLog hf hf0 hfne, hconj s, Complex.conj_conj]
  simpa using congrFun heq (-t)

/-- Evenness of $\mathrm{Re}\,\mathrm{Ln}\,f$ under Hermitian symmetry. -/
theorem re_distinguishedLog_neg {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) (hconj : ∀ t : ℝ, f (-t) = conj (f t)) (t : ℝ) :
    (distinguishedLog f (-t)).re = (distinguishedLog f t).re := by
  rw [distinguishedLog_neg hf hf0 hfne hconj, Complex.conj_re]

/-- Oddness of $\mathrm{Im}\,\mathrm{Ln}\,f$ under Hermitian symmetry. -/
theorem im_distinguishedLog_neg {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hfne : ∀ t : ℝ, f t ≠ 0) (hconj : ∀ t : ℝ, f (-t) = conj (f t)) (t : ℝ) :
    (distinguishedLog f (-t)).im = -(distinguishedLog f t).im := by
  rw [distinguishedLog_neg hf hf0 hfne hconj, Complex.conj_im]

/-- Hermitian symmetry of the distinguished logarithm of any nonvanishing probability characteristic
function on $\mathbb{R}$. -/
theorem distinguishedLog_charFun_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, charFun μ t ≠ 0) (t : ℝ) :
    distinguishedLog (charFun μ) (-t) = conj (distinguishedLog (charFun μ) t) :=
  distinguishedLog_neg continuous_charFun (by simp) hμ (fun s ↦ charFun_neg s) t

/-- Whenever $\|w\| < \pi$, the principal complex logarithm inverts $\exp(w)$. -/
theorem log_exp_eq_of_norm_lt_pi {w : ℂ} (hw : ‖w‖ < Real.pi) :
    Complex.log (Complex.exp w) = w := by
  have him : |w.im| < Real.pi := (Complex.abs_im_le_norm w).trans_lt hw
  exact Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le

/-- Quadratic Taylor bound $\|\log(1 + z) - z\| \le \|z\|^2$ for $\|z\| \le 1/2$. -/
theorem norm_log_one_add_sub_self_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have hlt : ‖z‖ < 1 := by linarith
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 :=
      Complex.norm_log_one_add_sub_self_le hlt
    _ ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z‖ ^ 2 := by ring

/-- **Principal-branch exponential-increment bound**: if $\|w\| < \pi$ and
$\|\exp(w) - 1\| \le 1/2$, then $\|w - (\exp(w) - 1)\| \le \|\exp(w) - 1\|^2$. -/
theorem norm_sub_exp_sub_one_le_sq {w : ℂ} (hw : ‖w‖ < Real.pi)
    (hexp : ‖Complex.exp w - 1‖ ≤ 1 / 2) :
    ‖w - (Complex.exp w - 1)‖ ≤ ‖Complex.exp w - 1‖ ^ 2 := by
  have hlog : Complex.log (1 + (Complex.exp w - 1)) = w := by
    rw [add_sub_cancel, log_exp_eq_of_norm_lt_pi hw]
  simpa only [hlog] using norm_log_one_add_sub_self_le_sq hexp

end DistinguishedLog

/-! ### Second finite differences and Khartov's discrete reconstruction -/

section SecondDiff

/-- Symmetric second finite difference $(\Delta_h^2 g)(t) = g(t - h) + g(t + h) - 2 g(t)$. -/
def secondDiff (g : ℝ → ℂ) (h t : ℝ) : ℂ :=
  g (t - h) + g (t + h) - 2 * g t

/-- Defining equation for `PaperLib.ProbabilityTheory.secondDiff`. -/
theorem secondDiff_def (g : ℝ → ℂ) (h t : ℝ) :
    secondDiff g h t = g (t - h) + g (t + h) - 2 * g t := (rfl)

@[simp, grind =]
theorem secondDiff_zero_left (g : ℝ → ℂ) (t : ℝ) : secondDiff g 0 t = 0 := by
  simp [secondDiff_def]
  ring

@[simp, grind =]
theorem secondDiff_zero_fun (h t : ℝ) : secondDiff 0 h t = 0 := by
  simp [secondDiff_def]

@[simp]
theorem secondDiff_const (c : ℂ) (h t : ℝ) : secondDiff (fun _ ↦ c) h t = 0 := by
  simp [secondDiff_def]
  ring

@[simp]
theorem secondDiff_linear_left (c : ℂ) (h t : ℝ) :
    secondDiff (fun s : ℝ ↦ c * (s : ℂ)) h t = 0 := by
  simp [secondDiff_def]
  ring

@[simp]
theorem secondDiff_linear_right (c : ℂ) (h t : ℝ) :
    secondDiff (fun s : ℝ ↦ (s : ℂ) * c) h t = 0 := by
  simp [secondDiff_def]
  ring

/-- Additivity of `secondDiff`. -/
theorem secondDiff_add (g₁ g₂ : ℝ → ℂ) (h t : ℝ) :
    secondDiff (g₁ + g₂) h t = secondDiff g₁ h t + secondDiff g₂ h t := by
  simp only [secondDiff_def, Pi.add_apply]
  ring

/-- Subtractivity of `secondDiff`. -/
theorem secondDiff_sub (g₁ g₂ : ℝ → ℂ) (h t : ℝ) :
    secondDiff (g₁ - g₂) h t = secondDiff g₁ h t - secondDiff g₂ h t := by
  simp only [secondDiff_def, Pi.sub_apply]
  ring

/-- Negation commutes with `secondDiff`. -/
@[simp, grind =]
theorem secondDiff_neg (g : ℝ → ℂ) (h t : ℝ) :
    secondDiff (-g) h t = -secondDiff g h t := by
  simp only [secondDiff_def, Pi.neg_apply]
  ring

/-- Scalar homogeneity of `secondDiff`. -/
theorem secondDiff_const_mul (c : ℂ) (g : ℝ → ℂ) (h t : ℝ) :
    secondDiff (fun s ↦ c * g s) h t = c * secondDiff g h t := by
  simp only [secondDiff_def]
  ring

/-- Exponential of the second difference of a logarithm equals the second-order ratio
$f(t - h) f(t + h) / f(t)^2$. -/
theorem exp_secondDiff {f g : ℝ → ℂ} (hexp : ∀ s : ℝ, Complex.exp (g s) = f s) (h t : ℝ) :
    Complex.exp (secondDiff g h t) = f (t - h) * f (t + h) / f t ^ 2 := by
  rw [secondDiff_def, Complex.exp_sub, Complex.exp_add, hexp (t - h), hexp (t + h),
    show (2 : ℂ) * g t = (2 : ℕ) * g t by norm_num, Complex.exp_nat_mul, hexp t]

/-- Exponential-increment identity $\exp(\Delta_h^2 g(t)) - 1 =
(f(t - h) f(t + h) - f(t)^2) / f(t)^2$ whenever $f(t) \ne 0$. -/
theorem exp_secondDiff_sub_one {f g : ℝ → ℂ} (hexp : ∀ s : ℝ, Complex.exp (g s) = f s)
    {h t : ℝ} (hft : f t ≠ 0) :
    Complex.exp (secondDiff g h t) - 1 = (f (t - h) * f (t + h) - f t ^ 2) / f t ^ 2 := by
  rw [exp_secondDiff hexp, div_sub_one (pow_ne_zero 2 hft)]

/-- Khartov's iterated discrete summation operator
$\mathcal{S}_n(a) = \sum_{k=0}^{n-1}\bigl(\sum_{j=0}^{k-1} a_{j+1} + \frac{1}{2} a_0\bigr)$. -/
def khartovSum (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, ((∑ j ∈ Finset.range k, a (j + 1)) + (1 / 2 : ℂ) * a 0)

/-- Defining equation for `PaperLib.ProbabilityTheory.khartovSum`. -/
theorem khartovSum_def (a : ℕ → ℂ) (n : ℕ) :
    khartovSum a n =
      ∑ k ∈ Finset.range n, ((∑ j ∈ Finset.range k, a (j + 1)) + (1 / 2 : ℂ) * a 0) := (rfl)

@[simp, grind =]
theorem khartovSum_zero (a : ℕ → ℂ) : khartovSum a 0 = 0 := by
  simp [khartovSum_def]

/-- Step recursion for `khartovSum`. -/
theorem khartovSum_succ (a : ℕ → ℂ) (n : ℕ) :
    khartovSum a (n + 1) =
      khartovSum a n + ((∑ j ∈ Finset.range n, a (j + 1)) + (1 / 2 : ℂ) * a 0) :=
  Finset.sum_range_succ _ n

/-- Additivity of `khartovSum`. -/
theorem khartovSum_add (a b : ℕ → ℂ) (n : ℕ) :
    khartovSum (fun k ↦ a k + b k) n = khartovSum a n + khartovSum b n := by
  rw [khartovSum_def, khartovSum_def, khartovSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_add_distrib]
  ring

/-- Subtractivity of `khartovSum`. -/
theorem khartovSum_sub (a b : ℕ → ℂ) (n : ℕ) :
    khartovSum (fun k ↦ a k - b k) n = khartovSum a n - khartovSum b n := by
  rw [khartovSum_def, khartovSum_def, khartovSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_sub_distrib]
  ring

/-- Scalar homogeneity of `khartovSum`. -/
theorem khartovSum_const_mul (c : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    khartovSum (fun k ↦ c * a k) n = c * khartovSum a n := by
  rw [khartovSum_def, khartovSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- **Triangular norm bound for `khartovSum`**:
$\|\mathcal{S}_n(a)\| \le \sum_{k=0}^{n-1} (n - k)\,\|a_k\|$. -/
theorem norm_khartovSum_le (a : ℕ → ℂ) (n : ℕ) :
    ‖khartovSum a n‖ ≤ ∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) * ‖a k‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [khartovSum_succ]
    have hstep : ‖(∑ j ∈ Finset.range n, a (j + 1)) + (1 / 2 : ℂ) * a 0‖ ≤
        ∑ k ∈ Finset.range (n + 1), ‖a k‖ := by
      calc
        ‖(∑ j ∈ Finset.range n, a (j + 1)) + (1 / 2 : ℂ) * a 0‖
            ≤ ‖∑ j ∈ Finset.range n, a (j + 1)‖ + ‖(1 / 2 : ℂ) * a 0‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.range n, ‖a (j + 1)‖) + (1 / 2 : ℝ) * ‖a 0‖ := by
          refine add_le_add (norm_sum_le _ _) ?_
          rw [norm_mul]
          norm_num
        _ ≤ (∑ j ∈ Finset.range n, ‖a (j + 1)‖) + ‖a 0‖ := by linarith [norm_nonneg (a 0)]
        _ = ∑ k ∈ Finset.range (n + 1), ‖a k‖ := (Finset.sum_range_succ' (fun k ↦ ‖a k‖) n).symm
    have hcomb : (∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) * ‖a k‖) +
        (∑ k ∈ Finset.range (n + 1), ‖a k‖) =
        ∑ k ∈ Finset.range (n + 1), ((n + 1 - k : ℕ) : ℝ) * ‖a k‖ := by
      rw [Finset.sum_range_succ (fun k ↦ ‖a k‖) n,
        Finset.sum_range_succ (fun k ↦ ((n + 1 - k : ℕ) : ℝ) * ‖a k‖) n, ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < n := Finset.mem_range.mp hk
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        ring
      · simp
    exact ((norm_add_le _ _).trans (add_le_add ih hstep)).trans_eq hcomb

private lemma inner_sum_secondDiff {g : ℝ → ℂ} (hg0 : g 0 = 0)
    (hneg : ∀ t : ℝ, g (-t) = conj (g t)) (h : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, secondDiff g h (((j + 1 : ℕ) : ℝ) * h)) +
        (1 / 2 : ℂ) * secondDiff g h 0 =
      g (((k + 1 : ℕ) : ℝ) * h) - g ((k : ℝ) * h) - Complex.I * ((g h).im : ℂ) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul,
      Nat.cast_one, one_mul, secondDiff_def, zero_sub, hg0, mul_zero, sub_zero, hneg h]
    apply Complex.ext
    · simp; ring
    · simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, secondDiff_def]
    have h1 : (((k + 1 : ℕ) : ℝ) * h) - h = (k : ℝ) * h := by push_cast; ring
    have h2 : (((k + 1 : ℕ) : ℝ) * h) + h = ((k + 1 + 1 : ℕ) : ℝ) * h := by push_cast; ring
    rw [h1, h2]
    ring

/-- **Khartov's discrete telescoping identity**: for any $g : \mathbb{R} \to \mathbb{C}$ satisfying
$g(0) = 0$ and $g(-t) = \overline{g(t)}$,
$\mathcal{S}_n\bigl(k \mapsto \Delta_h^2 g(k h)\bigr) = g(n h) - i n\,\mathrm{Im}\,g(h)$. -/
theorem khartovSum_secondDiff {g : ℝ → ℂ} (hg0 : g 0 = 0)
    (hneg : ∀ t : ℝ, g (-t) = conj (g t)) (h : ℝ) (n : ℕ) :
    khartovSum (fun k ↦ secondDiff g h ((k : ℝ) * h)) n =
      g ((n : ℝ) * h) - (n : ℂ) * Complex.I * ((g h).im : ℂ) := by
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [khartovSum_succ, ih]
    simp only [Nat.cast_zero, zero_mul]
    rw [inner_sum_secondDiff hg0 hneg h n]
    push_cast
    ring

/-- Khartov's drift-eliminated reconstruction operator
$\mathcal{R}_{n, m}(a) = \mathcal{S}_n(a) - i\,\frac{n}{m}\,\mathrm{Im}\,\mathcal{S}_m(a)$. -/
def khartovRecon (a : ℕ → ℂ) (n m : ℕ) : ℂ :=
  khartovSum a n - Complex.I * ((((n : ℝ) / (m : ℝ)) * (khartovSum a m).im : ℝ) : ℂ)

/-- Defining equation for `PaperLib.ProbabilityTheory.khartovRecon`. -/
theorem khartovRecon_def (a : ℕ → ℂ) (n m : ℕ) :
    khartovRecon a n m =
      khartovSum a n - Complex.I * ((((n : ℝ) / (m : ℝ)) * (khartovSum a m).im : ℝ) : ℂ) := (rfl)

@[simp, grind =]
theorem khartovRecon_zero_left (a : ℕ → ℂ) (m : ℕ) : khartovRecon a 0 m = 0 := by
  simp [khartovRecon_def]

/-- Additivity of `khartovRecon` in the sequence $a$. -/
theorem khartovRecon_add (a b : ℕ → ℂ) (n m : ℕ) :
    khartovRecon (fun k ↦ a k + b k) n m = khartovRecon a n m + khartovRecon b n m := by
  simp only [khartovRecon_def, khartovSum_add, Complex.add_im, mul_add, Complex.ofReal_add]
  ring

/-- Subtractivity of `khartovRecon` in the sequence $a$. -/
theorem khartovRecon_sub (a b : ℕ → ℂ) (n m : ℕ) :
    khartovRecon (fun k ↦ a k - b k) n m = khartovRecon a n m - khartovRecon b n m := by
  simp only [khartovRecon_def, khartovSum_sub, Complex.sub_im, mul_sub, Complex.ofReal_sub]
  ring

/-- **Khartov's exact second-difference reconstruction identity**: for any $g : \mathbb{R} \to
\mathbb{C}$ with $g(0) = 0$ and $g(-t) = \overline{g(t)}$, and any $m \ne 0$,
$\mathcal{R}_{n, m}\bigl(k \mapsto \Delta_h^2 g(k h)\bigr) =
g(n h) - i\,\frac{n}{m}\,\mathrm{Im}\,g(m h)$. -/
theorem khartovRecon_secondDiff {g : ℝ → ℂ} (hg0 : g 0 = 0)
    (hneg : ∀ t : ℝ, g (-t) = conj (g t)) (h : ℝ) (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    khartovRecon (fun k ↦ secondDiff g h ((k : ℝ) * h)) n m =
      g ((n : ℝ) * h) - Complex.I * ((((n : ℝ) / (m : ℝ)) * (g ((m : ℝ) * h)).im : ℝ) : ℂ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [khartovRecon_def, khartovSum_secondDiff hg0 hneg h n, khartovSum_secondDiff hg0 hneg h m]
  have him : (g ((m : ℝ) * h) - (m : ℂ) * Complex.I * ((g h).im : ℂ)).im =
      (g ((m : ℝ) * h)).im - (m : ℝ) * (g h).im := by
    simp [mul_assoc]
  rw [him]
  have hmul : ((n : ℝ) / (m : ℝ)) * ((g ((m : ℝ) * h)).im - (m : ℝ) * (g h).im) =
      ((n : ℝ) / (m : ℝ)) * (g ((m : ℝ) * h)).im - (n : ℝ) * (g h).im := by
    field_simp [hmR]
  rw [hmul]
  push_cast
  ring

/-- **Error bound for `khartovRecon`**:
$\|\mathcal{R}_{n, m}(a)\| \le \sum_{k=0}^{n-1} (n - k)\|a_k\| +
\frac{n}{m}\sum_{k=0}^{m-1} (m - k)\|a_k\|$. -/
theorem norm_khartovRecon_le (a : ℕ → ℂ) (n m : ℕ) :
    ‖khartovRecon a n m‖ ≤
      (∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) * ‖a k‖) +
        ((n : ℝ) / (m : ℝ)) * (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * ‖a k‖) := by
  have hnm : 0 ≤ (n : ℝ) / (m : ℝ) := by positivity
  calc
    ‖khartovRecon a n m‖
        ≤ ‖khartovSum a n‖ +
            ‖Complex.I * ((((n : ℝ) / (m : ℝ)) * (khartovSum a m).im : ℝ) : ℂ)‖ :=
      norm_sub_le _ _
    _ = ‖khartovSum a n‖ + ((n : ℝ) / (m : ℝ)) * |(khartovSum a m).im| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hnm]
    _ ≤ ‖khartovSum a n‖ + ((n : ℝ) / (m : ℝ)) * ‖khartovSum a m‖ := by
      gcongr
      exact Complex.abs_im_le_norm _
    _ ≤ (∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) * ‖a k‖) +
          ((n : ℝ) / (m : ℝ)) * (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * ‖a k‖) := by
      gcongr
      · exact norm_khartovSum_le a n
      · exact norm_khartovSum_le a m

end SecondDiff

end PaperLib.ProbabilityTheory
