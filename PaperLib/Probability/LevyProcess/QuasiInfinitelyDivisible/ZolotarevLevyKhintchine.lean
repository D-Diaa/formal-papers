module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisible.DistinguishedLog
public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisible.SpectralFunction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One-Dimensional Zolotarev–Lévy–Khintchine Representation and Uniqueness

Develops the one-dimensional Zolotarev–Lévy–Khintchine characteristic exponent for general spectral
functions $G \in V$, its second-difference Fourier representation, Khartov's discrete lattice
approximation kernel, uniqueness on all of $V$, and exact equivalence with one-dimensional
infinitely divisible distributions on $\mathbb{R}$ when $G$ is monotone:

1. **Zolotarev kernel and discrete approximation kernel**
   (`PaperLib.ProbabilityTheory.zolotarevKernel`,
   `PaperLib.ProbabilityTheory.zolotarevApproxKernel`): global continuity in $x \in \mathbb{R}$,
   Hermitian symmetry in $t$, uniform quadratic bounds in $(t, s)$, and dominated convergence of
   spectral integrals as $(t_n, s_n) \to (t, 1)$.
2. **Second-difference trig factor and Fourier identity**
   (`PaperLib.ProbabilityTheory.zolotarevDiffFactor`,
   `PaperLib.ProbabilityTheory.zolotarevExponent`): `sinc`-squared factorization, nonpositivity and
   strict lower bound on $\{|h x| \le \pi\}$, $\Delta_h^2 \Psi_{\gamma, G}(t) =
   2 \int_{\mathbb{R}} e^{i t x}\,\kappa_h(x)\,\mathrm{d}G(x)$, and exact compatibility with
   `khartovRecon`.
3. **Equivalence with `LevyTriplet 1` and global uniqueness on $V$**:
   isomorphism `isInfinitelyDivisible_iff_map_fin_one` between `Measure ℝ` and
   `Measure (EuclideanSpace ℝ (Fin 1))`, global uniqueness `zolotarev_pair_unique` for arbitrary
   (possibly non-monotone) spectral functions $G_1, G_2 \in V$, and the monotone Zolotarev
   characterization `existsUnique_zolotarev_of_isInfinitelyDivisible`.

## Main declarations

* `PaperLib.ProbabilityTheory.zolotarevKernel`,
  `PaperLib.ProbabilityTheory.continuous_zolotarevKernel`,
  `PaperLib.ProbabilityTheory.norm_zolotarevKernel_le`,
  `PaperLib.ProbabilityTheory.zolotarevApproxKernel`,
  `PaperLib.ProbabilityTheory.tendsto_spectralIntegral_zolotarevApproxKernel`.
* `PaperLib.ProbabilityTheory.zolotarevDiffFactor`,
  `PaperLib.ProbabilityTheory.zolotarevDiffFactor_eq_sinc_sq`,
  `PaperLib.ProbabilityTheory.neg_zolotarevDiffFactor_ge`,
  `PaperLib.ProbabilityTheory.secondDiff_zolotarevKernel`.
* `PaperLib.ProbabilityTheory.zolotarevExponent`,
  `PaperLib.ProbabilityTheory.continuous_zolotarevExponent`,
  `PaperLib.ProbabilityTheory.secondDiff_zolotarevExponent`,
  `PaperLib.ProbabilityTheory.khartovRecon_spectralIntegral_zolotarevDiffFactor`.
* `PaperLib.ProbabilityTheory.zolotarev_pair_unique`,
  `PaperLib.ProbabilityTheory.exists_isInfinitelyDivisible_of_monotone_spectral`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_of_zolotarev_monotone`,
  `PaperLib.ProbabilityTheory.existsUnique_zolotarev_of_isInfinitelyDivisible`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace PaperLib.ProbabilityTheory

private abbrev Euc1 := EuclideanSpace ℝ (Fin 1)

/-! ### Analytic trigonometric helpers -/

section TrigHelpers

private lemma one_sub_cos_eq_two_sin_sq_real (y : ℝ) :
    1 - Real.cos y = 2 * Real.sin (y / 2) ^ 2 := by
  have h := Real.cos_two_mul' (y / 2)
  rw [show 2 * (y / 2) = y by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (y / 2)]

private lemma abs_cos_sub_one_le_half_sq (y : ℝ) : |Real.cos y - 1| ≤ y ^ 2 / 2 := by
  have hnonneg : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
  rw [abs_sub_comm, abs_of_nonneg hnonneg, one_sub_cos_eq_two_sin_sq_real]
  have hsin := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := y / 2)) 2
  rw [sq_abs, sq_abs] at hsin
  linarith

private lemma abs_sin_sub_self_le_half_sq (y : ℝ) : |Real.sin y - y| ≤ y ^ 2 / 2 := by
  by_cases hy : |y| ≤ 3
  · have h3 : |y - Real.sin y| ≤ |y| ^ 3 / 6 := Real.abs_sub_sin_le y
    rw [abs_sub_comm] at h3
    calc
      |Real.sin y - y| ≤ |y| ^ 3 / 6 := h3
      _ = (|y| / 6) * |y| ^ 2 := by ring
      _ ≤ (3 / 6) * |y| ^ 2 := by gcongr
      _ = y ^ 2 / 2 := by rw [sq_abs]; ring
  · push Not at hy
    have h1 : |Real.sin y - y| ≤ 1 + |y| :=
      (abs_sub _ _).trans (add_le_add_left (Real.abs_sin_le_one y) _)
    nlinarith [sq_abs y, sq_nonneg (|y| - 3)]

private lemma norm_exp_I_mul_sub_one_sub_le_sq (y : ℝ) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)‖ ≤ y ^ 2 := by
  have hsplit : Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ) =
      ((Real.cos y - 1 : ℝ) : ℂ) + Complex.I * ((Real.sin y - y : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hsplit]
  calc
    ‖((Real.cos y - 1 : ℝ) : ℂ) + Complex.I * ((Real.sin y - y : ℝ) : ℂ)‖
        ≤ ‖((Real.cos y - 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((Real.sin y - y : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = |Real.cos y - 1| + |Real.sin y - y| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ y ^ 2 / 2 + y ^ 2 / 2 :=
      add_le_add (abs_cos_sub_one_le_half_sq y) (abs_sin_sub_self_le_half_sq y)
    _ = y ^ 2 := by ring

private lemma cos_sub_one_div_sq_eq_sinc_sq (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (Real.cos (a * x) - 1) / x ^ 2 = -(a ^ 2 / 2) * Real.sinc (a * x / 2) ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hax : a * x / 2 ≠ 0 := by positivity
    have hcos : Real.cos (a * x) - 1 = -2 * Real.sin (a * x / 2) ^ 2 := by
      linarith [one_sub_cos_eq_two_sin_sq_real (a * x)]
    rw [hcos, Real.sinc_of_ne_zero hax]
    field_simp [ha, hx]

end TrigHelpers

/-! ### Zolotarev kernel and Khartov's discrete approximation kernel -/

section ZolotarevKernel

/-- One-dimensional Zolotarev jump-and-Gaussian kernel:
$K_Z(t, x) = (e^{i t x} - 1 - i t \sin x)\,\frac{1 + x^2}{x^2}$ for $x \ne 0$, extended continuously
by $K_Z(t, 0) = -t^2 / 2$. -/
def zolotarevKernel (t x : ℝ) : ℂ :=
  if x = 0 then (-(t : ℂ) ^ 2 / 2)
  else (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
    Complex.I * (t : ℂ) * (Real.sin x : ℂ)) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ)

/-- Defining equation for `PaperLib.ProbabilityTheory.zolotarevKernel`. -/
theorem zolotarevKernel_def (t x : ℝ) :
    zolotarevKernel t x =
      if x = 0 then (-(t : ℂ) ^ 2 / 2)
      else (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
        Complex.I * (t : ℂ) * (Real.sin x : ℂ)) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) := (rfl)

@[simp, grind =]
theorem zolotarevKernel_zero_left (x : ℝ) : zolotarevKernel 0 x = 0 := by
  by_cases hx : x = 0 <;> simp [zolotarevKernel_def, hx]

@[simp, grind =]
theorem zolotarevKernel_zero_right (t : ℝ) : zolotarevKernel t 0 = -(t : ℂ) ^ 2 / 2 := by
  simp [zolotarevKernel_def]

/-- Formula for `zolotarevKernel` away from $x = 0$. -/
theorem zolotarevKernel_of_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    zolotarevKernel t x =
      (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
        Complex.I * (t : ℂ) * (Real.sin x : ℂ)) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) := by
  simp [zolotarevKernel_def, hx]

/-- Hermitian symmetry $K_Z(-t, x) = \overline{K_Z(t, x)}$ in the frequency variable $t$. -/
theorem zolotarevKernel_neg_left (t x : ℝ) :
    zolotarevKernel (-t) x = conj (zolotarevKernel t x) := by
  by_cases hx : x = 0
  · subst hx
    have hc : (-(t : ℂ) ^ 2 / 2) = (((-(t ^ 2 / 2) : ℝ)) : ℂ) := by push_cast; ring
    rw [zolotarevKernel_zero_right, zolotarevKernel_zero_right, Complex.ofReal_neg, neg_sq, hc,
      Complex.conj_ofReal]
  · rw [zolotarevKernel_of_ne_zero (-t) hx, zolotarevKernel_of_ne_zero t hx, map_mul,
      Complex.conj_ofReal]
    congr 1
    rw [map_sub, map_sub, map_one, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf

/-- Khartov's two-parameter discrete-lattice approximation kernel:
$K_{Z,\mathrm{approx}}(t, s, x) = (e^{i t x} - 1 - i (t/s) \sin(s x))\,\frac{1 + x^2}{x^2}$ for
$x \ne 0$, and $-t^2 / 2$ at $x = 0$. -/
def zolotarevApproxKernel (t s x : ℝ) : ℂ :=
  if x = 0 then (-(t : ℂ) ^ 2 / 2)
  else (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
    Complex.I * ((t / s : ℝ) : ℂ) * (Real.sin (s * x) : ℂ)) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ)

/-- Defining equation for `PaperLib.ProbabilityTheory.zolotarevApproxKernel`. -/
theorem zolotarevApproxKernel_def (t s x : ℝ) :
    zolotarevApproxKernel t s x =
      if x = 0 then (-(t : ℂ) ^ 2 / 2)
      else (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
        Complex.I * ((t / s : ℝ) : ℂ) * (Real.sin (s * x) : ℂ)) *
          (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) := (rfl)

@[simp, grind =]
theorem zolotarevApproxKernel_zero_left (s x : ℝ) : zolotarevApproxKernel 0 s x = 0 := by
  by_cases hx : x = 0 <;> simp [zolotarevApproxKernel_def, hx]

@[simp, grind =]
theorem zolotarevApproxKernel_zero_right (t s : ℝ) :
    zolotarevApproxKernel t s 0 = -(t : ℂ) ^ 2 / 2 := by
  simp [zolotarevApproxKernel_def]

@[simp, grind =]
theorem zolotarevApproxKernel_one_right (t x : ℝ) :
    zolotarevApproxKernel t 1 x = zolotarevKernel t x := by
  by_cases hx : x = 0 <;> simp [zolotarevApproxKernel_def, zolotarevKernel_def, hx]

/-- Continuity of $x \mapsto K_{Z,\mathrm{approx}}(t, s, x)$ on $\mathbb{R}$ whenever $s \ne 0$. -/
@[fun_prop]
theorem continuous_zolotarevApproxKernel (t : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Continuous (zolotarevApproxKernel t s) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    let rePart : ℝ → ℝ := fun x ↦ -(t ^ 2 / 2) * Real.sinc (t * x / 2) ^ 2 * (1 + x ^ 2)
    let imPart : ℝ → ℝ := fun x ↦
      if x = 0 then 0
      else ((Real.sin (t * x) - t * x + (t / s) * (s * x - Real.sin (s * x))) / x ^ 2) *
        (1 + x ^ 2)
    have hdecomp : ∀ x : ℝ, zolotarevApproxKernel t s x =
        (rePart x : ℂ) + Complex.I * (imPart x : ℂ) := fun x ↦ by
      by_cases hx : x = 0
      · simp [zolotarevApproxKernel_def, rePart, imPart, hx]
        ring
      · have hexp : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) =
            (Real.cos (t * x) : ℂ) + Complex.I * (Real.sin (t * x) : ℂ) := by
          rw [mul_assoc, mul_comm Complex.I, ← Complex.ofReal_mul, Complex.exp_mul_I,
            Complex.ofReal_cos, Complex.ofReal_sin]
          ring
        have hre_eq : (Real.cos (t * x) - 1) * ((1 + x ^ 2) / x ^ 2) = rePart x := by
          rw [show (Real.cos (t * x) - 1) * ((1 + x ^ 2) / x ^ 2) =
            ((Real.cos (t * x) - 1) / x ^ 2) * (1 + x ^ 2) by ring,
            cos_sub_one_div_sq_eq_sinc_sq t hx]
        have him_eq : (Real.sin (t * x) - (t / s) * Real.sin (s * x)) *
            ((1 + x ^ 2) / x ^ 2) = imPart x := by
          simp only [imPart, hx, ↓reduceIte]
          have hcancel : -t * x + (t / s) * (s * x) = 0 := by field_simp [hs]; ring
          have hnum : Real.sin (t * x) - (t / s) * Real.sin (s * x) =
              Real.sin (t * x) - t * x + (t / s) * (s * x - Real.sin (s * x)) := by linarith
          rw [hnum]; ring
        simp only [zolotarevApproxKernel_def, hx, ↓reduceIte, hexp]
        rw [← hre_eq, ← him_eq]
        simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
    have hre_cont : ContinuousAt rePart 0 := by
      have hc : Continuous rePart := by
        unfold rePart
        have hsinc : Continuous (fun x : ℝ ↦ Real.sinc (t * x / 2)) :=
          Real.continuous_sinc.comp (by fun_prop)
        fun_prop
      exact hc.continuousAt
    have him_cont : ContinuousAt imPart 0 := by
      rw [ContinuousAt, show imPart 0 = 0 by simp [imPart]]
      refine squeeze_zero_norm (a := fun x : ℝ ↦
        ((|t| ^ 3 / 6 + |t| * s ^ 2 / 6) * |x|) * (1 + x ^ 2)) (fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        by_cases hx : x = 0
        · simp [imPart, hx]
        · simp only [imPart, hx, ↓reduceIte, abs_mul, abs_div,
            abs_of_pos (by positivity : 0 < 1 + x ^ 2), abs_of_pos (sq_pos_of_ne_zero hx)]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : |Real.sin (t * x) - t * x| ≤ |t| ^ 3 * |x| ^ 3 / 6 := by
            simpa [abs_sub_comm, abs_mul, mul_pow] using Real.abs_sub_sin_le (t * x)
          have h2 : |(t / s) * (s * x - Real.sin (s * x))| ≤ |t| * s ^ 2 * |x| ^ 3 / 6 := by
            rw [abs_mul, abs_div]
            calc
              (|t| / |s|) * |s * x - Real.sin (s * x)|
                  ≤ (|t| / |s|) * (|s * x| ^ 3 / 6) :=
                mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le (s * x)) (by positivity)
              _ = |t| * s ^ 2 * |x| ^ 3 / 6 := by
                have hsa : |s| ≠ 0 := abs_ne_zero.mpr hs
                rw [abs_mul, mul_pow]
                have hpow : |s| ^ 3 / |s| = s ^ 2 := by
                  rw [show |s| ^ 3 = |s| * |s| ^ 2 by ring, mul_div_cancel_left₀ _ hsa, sq_abs]
                calc
                  (|t| / |s|) * (|s| ^ 3 * |x| ^ 3 / 6)
                      = |t| * (|s| ^ 3 / |s|) * |x| ^ 3 / 6 := by ring
                  _ = |t| * s ^ 2 * |x| ^ 3 / 6 := by rw [hpow]
          have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          calc
            |Real.sin (t * x) - t * x + (t / s) * (s * x - Real.sin (s * x))| / x ^ 2
                ≤ (|Real.sin (t * x) - t * x| + |(t / s) * (s * x - Real.sin (s * x))|) / x ^ 2 :=
              div_le_div_of_nonneg_right (abs_add_le _ _) (sq_nonneg x)
            _ ≤ (|t| ^ 3 * |x| ^ 3 / 6 + |t| * s ^ 2 * |x| ^ 3 / 6) / |x| ^ 2 := by
              rw [hx2]; gcongr
            _ = (|t| ^ 3 / 6 + |t| * s ^ 2 / 6) * |x| := by
              have hxa : |x| ≠ 0 := abs_ne_zero.mpr hx
              field_simp [hxa]
      · have hc : Continuous (fun x : ℝ ↦
            ((|t| ^ 3 / 6 + |t| * s ^ 2 / 6) * |x|) * (1 + x ^ 2)) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto
    have hc : ContinuousAt (fun x ↦ (rePart x : ℂ) + Complex.I * (imPart x : ℂ)) 0 :=
      (Complex.continuous_ofReal.continuousAt.comp hre_cont).add
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp him_cont))
    exact hc.congr (Eventually.of_forall fun x ↦ (hdecomp x).symm)
  · have hcon : ContinuousOn (fun x : ℝ ↦
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Complex.I * ((t / s : ℝ) : ℂ) * (Real.sin (s * x) : ℂ)) *
            (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ)) {(0 : ℝ)}ᶜ := by
      refine ContinuousOn.mul (by fun_prop) (Complex.continuous_ofReal.comp_continuousOn ?_)
      exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
        fun x hx ↦ pow_ne_zero 2 hx
    exact (hcon.continuousAt (isOpen_compl_singleton.mem_nhds hx₀)).congr
      (Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hx₀) fun x hx ↦ by
        simp [zolotarevApproxKernel_def, Set.mem_compl_singleton_iff.mp hx])

/-- Continuity of $x \mapsto K_Z(t, x)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_zolotarevKernel (t : ℝ) : Continuous (zolotarevKernel t) := by
  rw [show zolotarevKernel t = zolotarevApproxKernel t 1 from
    funext fun x ↦ (zolotarevApproxKernel_one_right t x).symm]
  exact continuous_zolotarevApproxKernel t one_ne_zero

/-- Uniform norm bound $\|K_{Z,\mathrm{approx}}(t, s, x)\| \le
4 + |t|(s^2 + 2/|s|) + 2 t^2$ for all $x \in \mathbb{R}$ and $s \ne 0$. -/
theorem norm_zolotarevApproxKernel_le (t : ℝ) {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    ‖zolotarevApproxKernel t s x‖ ≤ 4 + |t| * (s ^ 2 + 2 / |s|) + 2 * t ^ 2 := by
  have hs_abs : 0 < |s| := abs_pos.mpr hs
  have hmid_nonneg : 0 ≤ |t| * (s ^ 2 + 2 / |s|) := by positivity
  by_cases hx0 : x = 0
  · rw [hx0, zolotarevApproxKernel_zero_right]
    have h0 : ‖-(t : ℂ) ^ 2 / 2‖ = t ^ 2 / 2 := by
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [h0]
    nlinarith [sq_nonneg t]
  · simp only [zolotarevApproxKernel_def, hx0, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by positivity) (sq_pos_of_ne_zero hx0))]
    by_cases hx1 : |x| ≤ 1
    · have hcancel : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Complex.I * ((t / s : ℝ) : ℂ) * (Real.sin (s * x) : ℂ) =
          (Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1 - Complex.I * ((t * x : ℝ) : ℂ)) +
            Complex.I * ((((t / s) * (s * x - Real.sin (s * x)) : ℝ)) : ℂ) := by
        have hts : t * x = (t / s) * (s * x) := by field_simp [hs]
        have hsub : ((((t / s) * (s * x - Real.sin (s * x)) : ℝ)) : ℂ) =
            ((t * x : ℝ) : ℂ) - ((t / s : ℝ) : ℂ) * (Real.sin (s * x) : ℂ) := by
          rw [mul_sub, ← hts, Complex.ofReal_sub, Complex.ofReal_mul (t / s)]
        rw [hsub, Complex.ofReal_mul t x, ← mul_assoc Complex.I]
        ring
      rw [hcancel]
      have hA := norm_exp_I_mul_sub_one_sub_le_sq (t * x)
      have hB : ‖Complex.I * ((((t / s) * (s * x - Real.sin (s * x)) : ℝ)) : ℂ)‖ ≤
          |t| * s ^ 2 * |x| ^ 3 / 6 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_div]
        calc
          (|t| / |s|) * |s * x - Real.sin (s * x)|
              ≤ (|t| / |s|) * (|s * x| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le (s * x)) (by positivity)
          _ = |t| * s ^ 2 * |x| ^ 3 / 6 := by
            rw [abs_mul, mul_pow]
            have hpow : |s| ^ 3 / |s| = s ^ 2 := by
              rw [show |s| ^ 3 = |s| * |s| ^ 2 by ring, mul_div_cancel_left₀ _ hs_abs.ne', sq_abs]
            calc
              (|t| / |s|) * (|s| ^ 3 * |x| ^ 3 / 6)
                  = |t| * (|s| ^ 3 / |s|) * |x| ^ 3 / 6 := by ring
              _ = |t| * s ^ 2 * |x| ^ 3 / 6 := by rw [hpow]
      have hx2_le : x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg x) hx1
      have h1x2 : 1 + x ^ 2 ≤ 2 := by linarith
      have hxa : |x| ≠ 0 := abs_ne_zero.mpr hx0
      calc
        ‖(Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1 - Complex.I * ((t * x : ℝ) : ℂ)) +
            Complex.I * ((((t / s) * (s * x - Real.sin (s * x)) : ℝ)) : ℂ)‖ *
              ((1 + x ^ 2) / x ^ 2)
            ≤ ((t * x) ^ 2 + |t| * s ^ 2 * |x| ^ 3 / 6) * ((1 + x ^ 2) / x ^ 2) :=
          mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hA hB)) (by positivity)
        _ ≤ ((t * x) ^ 2 + |t| * s ^ 2 * |x| ^ 3 / 6) * (2 / x ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1x2 (sq_nonneg x)) (by positivity)
        _ = 2 * t ^ 2 + (|t| * s ^ 2 / 3) * |x| := by
          rw [mul_pow, show x ^ 2 = |x| ^ 2 from (sq_abs x).symm]
          field_simp [hxa]
          ring
        _ ≤ 2 * t ^ 2 + (|t| * s ^ 2 / 3) * 1 := by gcongr
        _ ≤ 4 + |t| * (s ^ 2 + 2 / |s|) + 2 * t ^ 2 := by
          have hpos2 : 0 ≤ |t| * (2 / |s|) := by positivity
          nlinarith [abs_nonneg t, sq_nonneg s]
    · push Not at hx1
      have h1x2 : (1 + x ^ 2) / x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (sq_pos_of_ne_zero hx0)]
        have hx2_gt : 1 < x ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg x]
        linarith
      have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖ ≤ 2 := by
        have hn : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
          rw [mul_assoc, mul_comm Complex.I, ← Complex.ofReal_mul]
          exact Complex.norm_exp_ofReal_mul_I _
        calc
          ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖
              ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hn, norm_one]; norm_num
      have hsin : ‖Complex.I * ((t / s : ℝ) : ℂ) * (Real.sin (s * x) : ℂ)‖ ≤ |t| / |s| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      calc
        ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
            Complex.I * ((t / s : ℝ) : ℂ) * (Real.sin (s * x) : ℂ)‖ * ((1 + x ^ 2) / x ^ 2)
            ≤ (2 + |t| / |s|) * 2 :=
          mul_le_mul ((norm_sub_le _ _).trans (add_le_add hexp hsin)) h1x2
            (by positivity) (by positivity)
        _ = 4 + |t| * (2 / |s|) := by ring
        _ ≤ 4 + |t| * (s ^ 2 + 2 / |s|) + 2 * t ^ 2 := by
          nlinarith [abs_nonneg t, sq_nonneg s, sq_nonneg t]

/-- Uniform norm bound $\|K_Z(t, x)\| \le 4 + 3 |t| + 2 t^2$ for all $t, x \in \mathbb{R}$. -/
theorem norm_zolotarevKernel_le (t x : ℝ) :
    ‖zolotarevKernel t x‖ ≤ 4 + 3 * |t| + 2 * t ^ 2 := by
  have h := norm_zolotarevApproxKernel_le t one_ne_zero x
  rw [zolotarevApproxKernel_one_right, abs_one] at h
  linarith

/-- **Dominated convergence of `zolotarevApproxKernel` spectral integrals**: as $t_n \to t$ and
$s_n \to 1$, $\int_{\mathbb{R}} K_{Z,\mathrm{approx}}(t_n, s_n, x)\,\mathrm{d}G(x) \to
\int_{\mathbb{R}} K_Z(t, x)\,\mathrm{d}G(x)$ for every $G \in V$. -/
theorem tendsto_spectralIntegral_zolotarevApproxKernel {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    {tseq sseq : ℕ → ℝ} {t : ℝ} (ht : Tendsto tseq atTop (𝓝 t)) (hs : Tendsto sseq atTop (𝓝 1)) :
    Tendsto (fun n ↦ spectralIntegral hG (zolotarevApproxKernel (tseq n) (sseq n)))
      atTop (𝓝 (spectralIntegral hG (zolotarevKernel t))) := by
  have hev_s : ∀ᶠ n in atTop, 1 / 2 ≤ sseq n ∧ sseq n ≤ 2 :=
    hs.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  have hev_t : ∀ᶠ n in atTop, |tseq n| ≤ |t| + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    linarith [abs_sub_abs_le_abs_sub (tseq n) t]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_s.and hev_t)
  let F : ℕ → ℝ → ℂ := fun k ↦ zolotarevApproxKernel (tseq (k + N)) (sseq (k + N))
  set T : ℝ := |t| + 1
  set C : ℝ := 4 + 8 * T + 2 * T ^ 2
  have hF_cont : ∀ k, Continuous (F k) := fun k ↦
    continuous_zolotarevApproxKernel _ (by linarith [(hN (k + N) (Nat.le_add_left N k)).1.1])
  have hF_le : ∀ k x, ‖F k x‖ ≤ C := fun k x ↦ by
    obtain ⟨⟨hs1, hs2⟩, ht1⟩ := hN (k + N) (Nat.le_add_left N k)
    have hpos : 0 < sseq (k + N) := by linarith
    have hs_abs : |sseq (k + N)| = sseq (k + N) := abs_of_pos hpos
    have hinv : 2 / |sseq (k + N)| ≤ 4 := by rw [hs_abs, div_le_iff₀ hpos]; linarith
    have hsq : sseq (k + N) ^ 2 ≤ 4 := by nlinarith
    have hsqt : tseq (k + N) ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
    refine (norm_zolotarevApproxKernel_le (tseq (k + N)) hpos.ne' x).trans ?_
    have hmid : |tseq (k + N)| * (sseq (k + N) ^ 2 + 2 / |sseq (k + N)|) ≤ 8 * T :=
      (mul_le_mul ht1 (add_le_add hsq hinv) (by positivity) (by positivity)).trans_eq (by ring)
    linarith
  have hpt : ∀ x, Tendsto (fun k ↦ F k x) atTop (𝓝 (zolotarevKernel t x)) := fun x ↦ by
    have ht' : Tendsto (fun k ↦ tseq (k + N)) atTop (𝓝 t) := ht.comp (tendsto_add_atTop_nat N)
    have hs' : Tendsto (fun k ↦ sseq (k + N)) atTop (𝓝 1) := hs.comp (tendsto_add_atTop_nat N)
    by_cases hx : x = 0
    · subst hx
      simp only [F, zolotarevApproxKernel_zero_right, zolotarevKernel_zero_right]
      exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp ht').pow 2).neg).div_const 2
    · simp only [F, zolotarevApproxKernel_def, hx, ↓reduceIte, zolotarevKernel_of_ne_zero t hx]
      have h1 : Tendsto (fun k ↦ Complex.exp (Complex.I * (tseq (k + N) : ℂ) * (x : ℂ)))
          atTop (𝓝 (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))) :=
        Complex.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht')).mul
            tendsto_const_nhds)
      have hdiv : Tendsto (fun k ↦ tseq (k + N) / sseq (k + N)) atTop (𝓝 t) := by
        simpa only [Pi.div_def, div_one] using Tendsto.div ht' hs' one_ne_zero
      have hsin : Tendsto (fun k ↦ Real.sin (sseq (k + N) * x)) atTop (𝓝 (Real.sin x)) := by
        have hmul : Tendsto (fun k ↦ sseq (k + N) * x) atTop (𝓝 x) := by
          simpa only [one_mul] using hs'.mul tendsto_const_nhds
        exact (Real.continuous_sin.continuousAt (x := x)).tendsto.comp hmul
      have h2 : Tendsto (fun k ↦ Complex.I * ((tseq (k + N) / sseq (k + N) : ℝ) : ℂ) *
            (Real.sin (sseq (k + N) * x) : ℂ))
          atTop (𝓝 (Complex.I * (t : ℂ) * (Real.sin x : ℂ))) :=
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv)).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hsin)
      exact ((h1.sub tendsto_const_nhds).sub h2).mul tendsto_const_nhds
  exact (tendsto_add_atTop_iff_nat N).mp
    (tendsto_spectralIntegral_of_forall_norm_le hG hF_cont hF_le hpt)

end ZolotarevKernel

/-! ### Second-difference trigonometric factor and Zolotarev characteristic exponent -/

section ZolotarevExponent

/-- Trigonometric factor $\kappa_h(x) = (\cos(h x) - 1)\,\frac{1 + x^2}{x^2}$ ($x \ne 0$),
$\kappa_h(0) = -h^2 / 2$, governing the second finite difference of the Zolotarev kernel. -/
def zolotarevDiffFactor (h x : ℝ) : ℝ :=
  if x = 0 then -(h ^ 2 / 2) else (Real.cos (h * x) - 1) * ((1 + x ^ 2) / x ^ 2)

/-- Defining equation for `PaperLib.ProbabilityTheory.zolotarevDiffFactor`. -/
theorem zolotarevDiffFactor_def (h x : ℝ) :
    zolotarevDiffFactor h x =
      if x = 0 then -(h ^ 2 / 2) else (Real.cos (h * x) - 1) * ((1 + x ^ 2) / x ^ 2) := (rfl)

/-- Global `sinc`-squared factorization $\kappa_h(x) = -\frac{h^2}{2}\,\mathrm{sinc}(h x / 2)^2\,
(1 + x^2)$ valid for all $h, x \in \mathbb{R}$. -/
theorem zolotarevDiffFactor_eq_sinc_sq (h x : ℝ) :
    zolotarevDiffFactor h x = -(h ^ 2 / 2) * Real.sinc (h * x / 2) ^ 2 * (1 + x ^ 2) := by
  by_cases hx : x = 0
  · simp [zolotarevDiffFactor_def, hx]
  · simp only [zolotarevDiffFactor_def, hx, ↓reduceIte]
    rw [← cos_sub_one_div_sq_eq_sinc_sq h hx]
    ring

@[simp, grind =]
theorem zolotarevDiffFactor_zero_left (x : ℝ) : zolotarevDiffFactor 0 x = 0 := by
  simp [zolotarevDiffFactor_eq_sinc_sq]

@[simp, grind =]
theorem zolotarevDiffFactor_zero_right (h : ℝ) : zolotarevDiffFactor h 0 = -(h ^ 2 / 2) := by
  simp [zolotarevDiffFactor_def]

/-- Continuity of $x \mapsto \kappa_h(x)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_zolotarevDiffFactor (h : ℝ) : Continuous (zolotarevDiffFactor h) := by
  rw [show zolotarevDiffFactor h = fun x ↦ -(h ^ 2 / 2) * Real.sinc (h * x / 2) ^ 2 * (1 + x ^ 2)
    from funext (zolotarevDiffFactor_eq_sinc_sq h)]
  have hsinc : Continuous (fun x : ℝ ↦ Real.sinc (h * x / 2)) :=
    Real.continuous_sinc.comp (by fun_prop)
  fun_prop

/-- Nonpositivity $\kappa_h(x) \le 0$ for all $h, x \in \mathbb{R}$. -/
theorem zolotarevDiffFactor_nonpos (h x : ℝ) : zolotarevDiffFactor h x ≤ 0 := by
  rw [zolotarevDiffFactor_eq_sinc_sq]
  have h1 : 0 ≤ (h ^ 2 / 2) * Real.sinc (h * x / 2) ^ 2 * (1 + x ^ 2) := by positivity
  linarith

/-- Uniform bound $|\kappa_h(x)| \le 4 + h^2$ for all $h, x \in \mathbb{R}$. -/
theorem abs_zolotarevDiffFactor_le (h x : ℝ) : |zolotarevDiffFactor h x| ≤ 4 + h ^ 2 := by
  by_cases hx1 : |x| ≤ 1
  · rw [zolotarevDiffFactor_eq_sinc_sq, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 2),
      abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
    have hsinc : Real.sinc (h * x / 2) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hx2_le : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg x) hx1
    have hx2 : 1 + x ^ 2 ≤ 2 := by linarith
    calc
      (h ^ 2 / 2) * Real.sinc (h * x / 2) ^ 2 * (1 + x ^ 2)
          ≤ (h ^ 2 / 2) * 1 * 2 := by gcongr
      _ ≤ 4 + h ^ 2 := by linarith
  · push Not at hx1
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx1; linarith
    simp only [zolotarevDiffFactor_def, hx0, ↓reduceIte]
    rw [abs_mul, abs_of_pos (div_pos (by positivity) (sq_pos_of_ne_zero hx0))]
    have hcos : |Real.cos (h * x) - 1| ≤ 2 :=
      abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (h * x)], by linarith [Real.cos_le_one (h * x)]⟩
    have hrat : (1 + x ^ 2) / x ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero hx0)]
      have hx2_gt : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
    calc
      |Real.cos (h * x) - 1| * ((1 + x ^ 2) / x ^ 2) ≤ 2 * 2 :=
        mul_le_mul hcos hrat (by positivity) zero_le_two
      _ ≤ 4 + h ^ 2 := by nlinarith [sq_nonneg h]

/-- **Quantitative positivity of $-\kappa_h$ on $[- \pi / |h|, \pi / |h|]$**: whenever
$|h x| \le \pi$, $\frac{2}{\pi^2}\,h^2\,(1 + x^2) \le -\kappa_h(x)$. -/
theorem neg_zolotarevDiffFactor_ge {h x : ℝ} (hx : |h * x| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * h ^ 2 * (1 + x ^ 2) ≤ -zolotarevDiffFactor h x := by
  rw [zolotarevDiffFactor_eq_sinc_sq]
  have hrhs : -(-(h ^ 2 / 2) * Real.sinc (h * x / 2) ^ 2 * (1 + x ^ 2)) =
      (h ^ 2 / 2) * Real.sinc (h * x / 2) ^ 2 * (1 + x ^ 2) := by ring
  rw [hrhs]
  have hsinc_ge : 2 / Real.pi ≤ |Real.sinc (h * x / 2)| := by
    let u : ℝ := |h * x / 2|
    have hu_def : u = |h * x| / 2 := by simp [u, abs_div]
    have hu_le : u ≤ Real.pi / 2 := by linarith
    rcases (abs_nonneg (h * x / 2)).eq_or_lt with hu0 | hu_pos
    · have hz : h * x / 2 = 0 := abs_eq_zero.mp hu0.symm
      rw [hz, Real.sinc_zero, abs_one, div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    · have hsin_ge : (2 / Real.pi) * u ≤ Real.sin u := by
        have hm := Real.mul_le_sin hu_pos.le hu_le
        linarith [show 2 / Real.pi * u = 2 / Real.pi * u from rfl]
      have hsinc_u : |Real.sinc (h * x / 2)| = Real.sin u / u := by
        have hne : h * x / 2 ≠ 0 := abs_ne_zero.mp hu_pos.ne'
        have hsin_nonneg : 0 ≤ Real.sin u :=
          Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        rw [Real.sinc_of_ne_zero hne, abs_div]
        congr 1
        rcases le_or_gt 0 (h * x / 2) with hge | hlt
        · have hu_eq : u = h * x / 2 := abs_of_nonneg hge
          rw [← hu_eq, abs_of_nonneg hsin_nonneg]
        · have hu_eq : h * x / 2 = -u := by simp [u, abs_of_neg hlt]
          rw [hu_eq, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nonneg]
      rw [hsinc_u, le_div_iff₀ (show 0 < u from hu_pos)]
      exact hsin_ge
  have hsq : (2 / Real.pi) ^ 2 ≤ Real.sinc (h * x / 2) ^ 2 := by
    rw [← sq_abs (Real.sinc _)]
    exact pow_le_pow_left₀ (by positivity) hsinc_ge 2
  calc
    (2 / Real.pi ^ 2) * h ^ 2 * (1 + x ^ 2)
        = (h ^ 2 / 2) * (2 / Real.pi) ^ 2 * (1 + x ^ 2) := by ring
    _ ≤ (h ^ 2 / 2) * Real.sinc (h * x / 2) ^ 2 * (1 + x ^ 2) := by gcongr

/-- **Pointwise second finite difference of the Zolotarev kernel**:
$\Delta_h^2 (s \mapsto K_Z(s, x))(t) = 2 e^{i t x}\,\kappa_h(x)$. -/
theorem secondDiff_zolotarevKernel (h t x : ℝ) :
    secondDiff (fun s ↦ zolotarevKernel s x) h t =
      2 * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (zolotarevDiffFactor h x : ℂ) := by
  rw [secondDiff_def]
  by_cases hx : x = 0
  · subst hx
    simp only [zolotarevKernel_zero_right, zolotarevDiffFactor_zero_right, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
    push_cast
    ring
  · simp only [zolotarevKernel_of_ne_zero _ hx, zolotarevDiffFactor_def, hx, ↓reduceIte]
    have hm : Complex.exp (Complex.I * ((t - h : ℝ) : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          Complex.exp (-(((h * x : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hp : Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          Complex.exp (((h * x : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hcos : Complex.exp (-(((h * x : ℝ) : ℂ) * Complex.I)) +
        Complex.exp (((h * x : ℝ) : ℂ) * Complex.I) = 2 * (Real.cos (h * x) : ℂ) := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [Complex.ofReal_cos]
      ring
    rw [hm, hp, Complex.ofReal_sub (t : ℝ) h, Complex.ofReal_add (t : ℝ) h,
      Complex.ofReal_mul (Real.cos (h * x) - 1), Complex.ofReal_sub (Real.cos (h * x)) 1,
      Complex.ofReal_one]
    linear_combination Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
      (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) * hcos

/-- One-dimensional Zolotarev characteristic exponent
$\Psi_{\gamma, G}(t) = i t \gamma + \int_{\mathbb{R}} K_Z(t, x)\,\mathrm{d}G(x)$ associated with a
shift $\gamma \in \mathbb{R}$ and a spectral function $G \in V$. -/
def zolotarevExponent (γ : ℝ) {G : ℝ → ℝ} (hG : IsSpectralFunction G) (t : ℝ) : ℂ :=
  Complex.I * (t : ℂ) * (γ : ℂ) + spectralIntegral hG (zolotarevKernel t)

/-- Defining equation for `PaperLib.ProbabilityTheory.zolotarevExponent`. -/
theorem zolotarevExponent_def (γ : ℝ) {G : ℝ → ℝ} (hG : IsSpectralFunction G) (t : ℝ) :
    zolotarevExponent γ hG t =
      Complex.I * (t : ℂ) * (γ : ℂ) + spectralIntegral hG (zolotarevKernel t) := (rfl)

@[simp, grind =]
theorem zolotarevExponent_zero (γ : ℝ) {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    zolotarevExponent γ hG 0 = 0 := by
  rw [zolotarevExponent_def]
  have hz : zolotarevKernel 0 = 0 := funext zolotarevKernel_zero_left
  simp [hz]

/-- Hermitian symmetry $\Psi_{\gamma, G}(-t) = \overline{\Psi_{\gamma, G}(t)}$ for all
$t \in \mathbb{R}$. -/
theorem zolotarevExponent_neg (γ : ℝ) {G : ℝ → ℝ} (hG : IsSpectralFunction G) (t : ℝ) :
    zolotarevExponent γ hG (-t) = conj (zolotarevExponent γ hG t) := by
  rw [zolotarevExponent_def, zolotarevExponent_def, map_add, conj_spectralIntegral]
  have hk : zolotarevKernel (-t) = fun x ↦ conj (zolotarevKernel t x) :=
    funext (zolotarevKernel_neg_left t)
  rw [hk]
  congr 1
  simp

/-- Continuity of $t \mapsto \Psi_{\gamma, G}(t)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_zolotarevExponent (γ : ℝ) {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    Continuous (zolotarevExponent γ hG) := by
  rw [show zolotarevExponent γ hG =
    fun t : ℝ ↦ Complex.I * (t : ℂ) * (γ : ℂ) + spectralIntegral hG (zolotarevKernel t)
    from funext (zolotarevExponent_def γ hG)]
  refine Continuous.add (by fun_prop) (continuous_iff_continuousAt.mpr fun t ↦ ?_)
  rw [ContinuousAt]
  refine Filter.tendsto_iff_seq_tendsto.mpr fun tseq ht ↦ ?_
  exact tendsto_spectralIntegral_zolotarevApproxKernel hG ht
    (tendsto_const_nhds (x := (1 : ℝ))) |>.congr'
      (Eventually.of_forall fun n ↦ zolotarevApproxKernel_one_right (tseq n) |> funext |>
        congrArg (spectralIntegral hG))

/-- Additivity of `zolotarevExponent` in $(\gamma, G)$. -/
theorem zolotarevExponent_add (γ₁ γ₂ : ℝ) {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂) (t : ℝ) :
    zolotarevExponent (γ₁ + γ₂) (hG₁.add hG₂) t =
      zolotarevExponent γ₁ hG₁ t + zolotarevExponent γ₂ hG₂ t := by
  rw [zolotarevExponent_def, zolotarevExponent_def, zolotarevExponent_def,
    spectralIntegral_add_spectral hG₁ hG₂
      (hG₁.integrable_of_continuous_bounded (continuous_zolotarevKernel t)
        (norm_zolotarevKernel_le t))
      (hG₂.integrable_of_continuous_bounded (continuous_zolotarevKernel t)
        (norm_zolotarevKernel_le t))]
  push_cast
  ring

/-- Subtractivity of `zolotarevExponent` in $(\gamma, G)$. -/
theorem zolotarevExponent_sub (γ₁ γ₂ : ℝ) {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂) (t : ℝ) :
    zolotarevExponent (γ₁ - γ₂) (hG₁.sub hG₂) t =
      zolotarevExponent γ₁ hG₁ t - zolotarevExponent γ₂ hG₂ t := by
  rw [zolotarevExponent_def, zolotarevExponent_def, zolotarevExponent_def,
    spectralIntegral_sub_spectral hG₁ hG₂
      (hG₁.integrable_of_continuous_bounded (continuous_zolotarevKernel t)
        (norm_zolotarevKernel_le t))
      (hG₂.integrable_of_continuous_bounded (continuous_zolotarevKernel t)
        (norm_zolotarevKernel_le t))]
  push_cast
  ring

/-- **Second-difference Fourier identity for `zolotarevExponent`**:
$\Delta_h^2 \Psi_{\gamma, G}(t) = 2 \int_{\mathbb{R}} e^{i t x}\,\kappa_h(x)\,\mathrm{d}G(x)$. -/
theorem secondDiff_zolotarevExponent (γ : ℝ) {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (h t : ℝ) :
    secondDiff (zolotarevExponent γ hG) h t =
      2 * spectralIntegral hG
        (fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (zolotarevDiffFactor h x : ℂ)) := by
  have hint : ∀ s : ℝ, Integrable (zolotarevKernel s) hG.toSignedMeasure.variation := fun s ↦
    hG.integrable_of_continuous_bounded (continuous_zolotarevKernel s) (norm_zolotarevKernel_le s)
  rw [secondDiff_def, zolotarevExponent_def, zolotarevExponent_def, zolotarevExponent_def]
  have hlin : (Complex.I * ((t - h : ℝ) : ℂ) * (γ : ℂ) +
        spectralIntegral hG (zolotarevKernel (t - h))) +
      (Complex.I * ((t + h : ℝ) : ℂ) * (γ : ℂ) +
        spectralIntegral hG (zolotarevKernel (t + h))) -
      2 * (Complex.I * (t : ℂ) * (γ : ℂ) + spectralIntegral hG (zolotarevKernel t)) =
      (spectralIntegral hG (zolotarevKernel (t - h)) +
        spectralIntegral hG (zolotarevKernel (t + h))) -
        (2 : ℂ) * spectralIntegral hG (zolotarevKernel t) := by
    push_cast; ring
  have hsum_int : Integrable (fun x ↦ zolotarevKernel (t - h) x + zolotarevKernel (t + h) x)
      hG.toSignedMeasure.variation := (hint (t - h)).add (hint (t + h))
  have h2_int : Integrable (fun x ↦ (2 : ℂ) * zolotarevKernel t x)
      hG.toSignedMeasure.variation := (hint t).const_mul 2
  rw [hlin, ← spectralIntegral_add hG (hint (t - h)) (hint (t + h)),
    ← spectralIntegral_const_mul hG 2 (zolotarevKernel t),
    ← spectralIntegral_sub hG hsum_int h2_int, ← spectralIntegral_const_mul hG 2]
  refine spectralIntegral_congr_ae hG (ae_of_all _ fun x ↦ ?_)
  have hsd := secondDiff_zolotarevKernel h t x
  rw [secondDiff_def] at hsd
  simpa only [mul_assoc] using hsd

/-- **Khartov's exact integral identity for `khartovRecon`**: applying `khartovRecon` to the Fourier
transforms $k \mapsto 2 \int_{\mathbb{R}} e^{i k h x}\,\kappa_h(x)\,\mathrm{d}G(x)$ yields
$\int_{\mathbb{R}} K_{Z,\mathrm{approx}}(n h, m h, x)\,\mathrm{d}G(x)$ whenever $h \ne 0$ and
$m \ne 0$. -/
theorem khartovRecon_spectralIntegral_zolotarevDiffFactor {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    {h : ℝ} (hh : h ≠ 0) (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    khartovRecon (fun k ↦ 2 * spectralIntegral hG
      (fun x ↦ Complex.exp (Complex.I * ((k : ℝ) * h : ℂ) * (x : ℂ)) *
        (zolotarevDiffFactor h x : ℂ))) n m =
      spectralIntegral hG (zolotarevApproxKernel ((n : ℝ) * h) ((m : ℝ) * h)) := by
  have hseq : (fun k : ℕ ↦ 2 * spectralIntegral hG
      (fun x ↦ Complex.exp (Complex.I * ((k : ℝ) * h : ℂ) * (x : ℂ)) *
        (zolotarevDiffFactor h x : ℂ))) =
      fun k : ℕ ↦ secondDiff (zolotarevExponent 0 hG) h ((k : ℝ) * h) := by
    ext k
    simpa [Complex.ofReal_mul] using (secondDiff_zolotarevExponent 0 hG h ((k : ℝ) * h)).symm
  rw [hseq, khartovRecon_secondDiff (zolotarevExponent_zero 0 hG) (zolotarevExponent_neg 0 hG)
    h n hm, zolotarevExponent_def, zolotarevExponent_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_add]
  have hint_n : Integrable (zolotarevKernel ((n : ℝ) * h)) hG.toSignedMeasure.variation :=
    hG.integrable_of_continuous_bounded (continuous_zolotarevKernel _) (norm_zolotarevKernel_le _)
  have hint_m : Integrable (zolotarevKernel ((m : ℝ) * h)) hG.toSignedMeasure.variation :=
    hG.integrable_of_continuous_bounded (continuous_zolotarevKernel _) (norm_zolotarevKernel_le _)
  have him_m : (spectralIntegral hG (zolotarevKernel ((m : ℝ) * h))).im =
      spectralIntegral (𝕜 := ℝ) hG (fun x ↦ (zolotarevKernel ((m : ℝ) * h) x).im) :=
    im_spectralIntegral hG hint_m
  rw [him_m]
  have hterm2 : Complex.I * ((((n : ℝ) / (m : ℝ)) *
        spectralIntegral (𝕜 := ℝ) hG (fun x ↦ (zolotarevKernel ((m : ℝ) * h) x).im) : ℝ) : ℂ) =
      spectralIntegral hG (fun x ↦ Complex.I *
        ((((n : ℝ) / (m : ℝ)) * (zolotarevKernel ((m : ℝ) * h) x).im : ℝ) : ℂ)) := by
    have hof := spectralIntegral_ofReal (𝕜 := ℂ) hG
      (fun x ↦ (zolotarevKernel ((m : ℝ) * h) x).im)
    change spectralIntegral hG (fun x ↦ ((zolotarevKernel ((m : ℝ) * h) x).im : ℂ)) =
      ((spectralIntegral (𝕜 := ℝ) hG (fun x ↦ (zolotarevKernel ((m : ℝ) * h) x).im) : ℝ) : ℂ)
      at hof
    rw [Complex.ofReal_mul, ← hof, ← mul_assoc, ← spectralIntegral_const_mul]
    congr 1; ext x; rw [Complex.ofReal_mul]; ring
  have hint_2 : Integrable (fun x ↦ Complex.I *
      ((((n : ℝ) / (m : ℝ)) * (zolotarevKernel ((m : ℝ) * h) x).im : ℝ) : ℂ))
      hG.toSignedMeasure.variation :=
    ((Complex.imCLM.integrable_comp hint_m).const_mul ((n : ℝ) / (m : ℝ))).ofReal.const_mul
      Complex.I
  rw [hterm2, ← spectralIntegral_sub hG hint_n hint_2]
  refine spectralIntegral_congr_ae hG (ae_of_all _ fun x ↦ ?_)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  by_cases hx : x = 0
  · subst hx
    simp only [zolotarevKernel_zero_right, zolotarevApproxKernel_zero_right]
    have hz_im : ((-(↑((m : ℝ) * h) : ℂ) ^ 2 / 2)).im = 0 := by
      have hc : (-(↑((m : ℝ) * h) : ℂ) ^ 2 / 2) = (((-((m : ℝ) * h) ^ 2 / 2 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_im]
    rw [hz_im, mul_zero, Complex.ofReal_zero, mul_zero, sub_zero]
  · simp only [zolotarevKernel_of_ne_zero _ hx, zolotarevApproxKernel_def, hx, ↓reduceIte]
    have hdiv : ((n : ℝ) * h) / ((m : ℝ) * h) = (n : ℝ) / (m : ℝ) :=
      mul_div_mul_right (n : ℝ) (m : ℝ) hh
    rw [hdiv]
    have him_x : ((Complex.exp (Complex.I * (((m : ℝ) * h : ℝ) : ℂ) * (x : ℂ)) - 1 -
          Complex.I * (((m : ℝ) * h : ℝ) : ℂ) * (Real.sin x : ℂ)) *
          (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ)).im =
        (Real.sin (((m : ℝ) * h) * x) - ((m : ℝ) * h) * Real.sin x) * ((1 + x ^ 2) / x ^ 2) := by
      have hexp : Complex.exp (Complex.I * (((m : ℝ) * h : ℝ) : ℂ) * (x : ℂ)) =
          (Real.cos (((m : ℝ) * h) * x) : ℂ) +
            Complex.I * (Real.sin (((m : ℝ) * h) * x) : ℂ) := by
        rw [mul_assoc, mul_comm Complex.I, ← Complex.ofReal_mul, Complex.exp_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin]
        ring
      rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.one_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re]
      ring
    rw [him_x]
    have hcancel : ((n : ℝ) / (m : ℝ)) * ((m : ℝ) * h) = (n : ℝ) * h := by field_simp [hmR]
    have hreal : ((n : ℝ) / (m : ℝ)) *
        ((Real.sin (((m : ℝ) * h) * x) - ((m : ℝ) * h) * Real.sin x) * ((1 + x ^ 2) / x ^ 2)) =
        (((n : ℝ) / (m : ℝ)) * Real.sin (((m : ℝ) * h) * x) - ((n : ℝ) * h) * Real.sin x) *
          ((1 + x ^ 2) / x ^ 2) := by
      linear_combination -Real.sin x * ((1 + x ^ 2) / x ^ 2) * hcancel
    rw [hreal, Complex.ofReal_mul _ ((1 + x ^ 2) / x ^ 2), Complex.ofReal_sub,
      Complex.ofReal_mul ((n : ℝ) / (m : ℝ)), Complex.ofReal_mul ((n : ℝ) * h),
      Complex.ofReal_mul (n : ℝ) h, Complex.ofReal_natCast]
    ring

end ZolotarevExponent

/-! ### 1D Lévy–Khintchine bridge and uniqueness on $V$ -/

section LevyKhintchineBridge

private def toEuc1Linear : ℝ →ₗ[ℝ] Euc1 where
  toFun x := EuclideanSpace.single (0 : Fin 1) x
  map_add' x y := by ext i; fin_cases i; simp [EuclideanSpace.single]
  map_smul' c x := by ext i; fin_cases i; simp [EuclideanSpace.single]

private def fromEuc1Linear : Euc1 →ₗ[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fromEuc1_toEuc1 (x : ℝ) : fromEuc1Linear (toEuc1Linear x) = x := by
  change (EuclideanSpace.single (0 : Fin 1) x).ofLp 0 = x
  simp [EuclideanSpace.single]

private lemma toEuc1_fromEuc1 (v : Euc1) : toEuc1Linear (fromEuc1Linear v) = v := by
  ext i; fin_cases i
  change (EuclideanSpace.single (0 : Fin 1) (v.ofLp 0)).ofLp 0 = v.ofLp 0
  simp [EuclideanSpace.single]

private lemma continuous_toEuc1Linear : Continuous toEuc1Linear :=
  toEuc1Linear.continuous_of_finiteDimensional

private lemma continuous_fromEuc1Linear : Continuous fromEuc1Linear :=
  fromEuc1Linear.continuous_of_finiteDimensional

private lemma norm_toEuc1 (x : ℝ) : ‖toEuc1Linear x‖ = |x| := by
  simp [toEuc1Linear]

private lemma inner_toEuc1 (x t : ℝ) : ⟪toEuc1Linear x, toEuc1Linear t⟫ = x * t := by
  change ⟪EuclideanSpace.single (0 : Fin 1) x, EuclideanSpace.single (0 : Fin 1) t⟫ = x * t
  rw [EuclideanSpace.inner_single_right]
  simp [EuclideanSpace.single, mul_comm]

private lemma charFun_map_toEuc1 (μ : Measure ℝ) (t : ℝ) :
    charFun (μ.map toEuc1Linear) (toEuc1Linear t) = charFun μ t := by
  rw [charFun_apply, charFun_apply_real,
    integral_map continuous_toEuc1Linear.measurable.aemeasurable (by fun_prop)]
  congr 1; ext x
  rw [inner_toEuc1, Complex.ofReal_mul, mul_comm (x : ℂ) (t : ℂ)]

/-- Equivalence between infinite divisibility of $\mu$ on $\mathbb{R}$ and of its pushforward on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isInfinitelyDivisible_iff_map_fin_one (μ : Measure ℝ) :
    IsInfinitelyDivisible μ ↔
      IsInfinitelyDivisible (μ.map (EuclideanSpace.single (0 : Fin 1))) := by
  change IsInfinitelyDivisible μ ↔ IsInfinitelyDivisible (μ.map toEuc1Linear)
  refine ⟨fun h ↦ h.map toEuc1Linear.toAddMonoidHom continuous_toEuc1Linear.measurable, fun h ↦ ?_⟩
  have hback := h.map fromEuc1Linear.toAddMonoidHom continuous_fromEuc1Linear.measurable
  change IsInfinitelyDivisible ((μ.map toEuc1Linear).map fromEuc1Linear) at hback
  rwa [Measure.map_map continuous_fromEuc1Linear.measurable continuous_toEuc1Linear.measurable,
    show (fromEuc1Linear ∘ toEuc1Linear : ℝ → ℝ) = id from funext fromEuc1_toEuc1,
    Measure.map_id] at hback

private def driftShift (x : ℝ) : ℝ :=
  if x = 0 then 0 else (x - Real.sin x) / x ^ 2 - Real.sin x

private lemma continuous_driftShift : Continuous driftShift := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have h1 : Tendsto (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else (x - Real.sin x) / x ^ 2)
        (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x : ℝ ↦ |x| / 6) (fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        by_cases hx : x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte, abs_div, abs_of_pos (sq_pos_of_ne_zero hx)]
          calc
            |x - Real.sin x| / x ^ 2 ≤ (|x| ^ 3 / 6) / |x| ^ 2 := by
              rw [sq_abs]
              exact div_le_div_of_nonneg_right (Real.abs_sub_sin_le x) (sq_nonneg _)
            _ = |x| / 6 := by
              have hxa : |x| ≠ 0 := abs_ne_zero.mpr hx
              field_simp [hxa]
      · have hc : Continuous (fun x : ℝ ↦ |x| / 6) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto
    have h2 : Tendsto Real.sin (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_sin.continuousAt (x := 0)).tendsto
    have heq : driftShift = fun x : ℝ ↦
        (if x = 0 then (0 : ℝ) else (x - Real.sin x) / x ^ 2) - Real.sin x := by
      ext x; by_cases hx : x = 0 <;> simp [driftShift, hx]
    rw [ContinuousAt, show driftShift 0 = 0 by simp [driftShift], heq]
    simpa using h1.sub h2
  · have hcon : ContinuousOn (fun x : ℝ ↦ (x - Real.sin x) / x ^ 2 - Real.sin x) {(0 : ℝ)}ᶜ :=
      ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
        fun x hx ↦ pow_ne_zero 2 hx).sub (Continuous.continuousOn (by fun_prop))
    exact (hcon.continuousAt (isOpen_compl_singleton.mem_nhds hx₀)).congr
      (Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hx₀) fun x hx ↦ by
        simp [driftShift, Set.mem_compl_singleton_iff.mp hx])

private lemma abs_driftShift_le (x : ℝ) : |driftShift x| ≤ 3 := by
  by_cases hx0 : x = 0
  · simp [driftShift, hx0]
  · simp only [driftShift, hx0, ↓reduceIte]
    by_cases hx1 : |x| ≤ 1
    · have h1 : |(x - Real.sin x) / x ^ 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hx0), ← sq_abs]
        calc
          |x - Real.sin x| / |x| ^ 2 ≤ (|x| ^ 3 / 6) / |x| ^ 2 :=
            div_le_div_of_nonneg_right (Real.abs_sub_sin_le x) (sq_nonneg _)
          _ = |x| / 6 := by
            have hxa : |x| ≠ 0 := abs_ne_zero.mpr hx0
            field_simp [hxa]
          _ ≤ 1 := by linarith
      calc
        |(x - Real.sin x) / x ^ 2 - Real.sin x|
            ≤ |(x - Real.sin x) / x ^ 2| + |Real.sin x| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 (Real.abs_sin_le_one x)
        _ ≤ 3 := by norm_num
    · push Not at hx1
      have h1 : |(x - Real.sin x) / x ^ 2| ≤ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hx0), div_le_iff₀ (sq_pos_of_ne_zero hx0)]
        have hnum : |x - Real.sin x| ≤ |x| + 1 :=
          (abs_sub _ _).trans (add_le_add_right (Real.abs_sin_le_one x) |x|)
        have hx2_gt : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        nlinarith [sq_abs x]
      calc
        |(x - Real.sin x) / x ^ 2 - Real.sin x|
            ≤ |(x - Real.sin x) / x ^ 2| + |Real.sin x| := abs_sub _ _
        _ ≤ 2 + 1 := add_le_add h1 (Real.abs_sin_le_one x)
        _ = 3 := by norm_num

private lemma integrable_driftShift (M : Measure ℝ) [IsFiniteMeasure M] :
    Integrable driftShift M :=
  Integrable.of_bound continuous_driftShift.aestronglyMeasurable 3
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_driftShift_le x)

private def levyMeasureOfFinite (M : Measure ℝ) : Measure ℝ :=
  (M.restrict {(0 : ℝ)}ᶜ).withDensity fun x ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2)

private lemma isLevyMeasure_levyMeasureOfFinite (M : Measure ℝ) [IsFiniteMeasure M] :
    IsLevyMeasure (levyMeasureOfFinite M) := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2) := by measurability
  refine ⟨?_, ?_⟩
  · rw [levyMeasureOfFinite, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_restrict (measurableSet_singleton 0)]
    simp
  · rw [levyMeasureOfFinite, lintegral_withDensity_eq_lintegral_mul _ hm (by measurability)]
    refine (lintegral_mono (g := fun _ : ℝ ↦ ENNReal.ofReal 2) fun x ↦ ?_).trans_lt ?_
    · dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hx1 : x ^ 2 ≤ 1
        · rw [min_eq_left hx1]
          have hcancel : ((1 + x ^ 2) / x ^ 2) * x ^ 2 = 1 + x ^ 2 :=
            div_mul_cancel₀ _ (pow_ne_zero 2 hx0)
          linarith
        · rw [min_eq_right (le_of_not_ge hx1), mul_one, div_le_iff₀ (sq_pos_of_ne_zero hx0)]
          linarith
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma isLevyMeasure_map_toEuc1 {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyMeasure (ν.map toEuc1Linear) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply continuous_toEuc1Linear.measurable (measurableSet_singleton 0)]
    have hpre : toEuc1Linear ⁻¹' {(0 : Euc1)} = {(0 : ℝ)} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [Set.mem_singleton_iff.mp hx]⟩
      have h0 := congrArg fromEuc1Linear (Set.mem_singleton_iff.mp hx)
      rwa [fromEuc1_toEuc1, map_zero] at h0
    rw [hpre, hν.measure_singleton_zero]
  · rw [lintegral_map (by measurability) continuous_toEuc1Linear.measurable]
    simpa [norm_toEuc1] using hν.2

private def tripletOfFiniteMeasure (γ : ℝ) (M : Measure ℝ) [IsFiniteMeasure M] :
    LevyTriplet 1 where
  drift := toEuc1Linear (γ + ∫ x, driftShift x ∂M)
  cov := Matrix.of fun _ _ ↦ M.real {0}
  cov_posSemidef := by
    refine ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i; fin_cases j; simp, fun v ↦ ?_⟩
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one,
      Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
    simp only [Matrix.of_apply, star_trivial]
    have hmul : v 0 * M.real {(0 : ℝ)} * v 0 = M.real {(0 : ℝ)} * v 0 ^ 2 := by ring
    rw [hmul]
    exact mul_nonneg measureReal_nonneg (sq_nonneg _)
  levyMeasure := (levyMeasureOfFinite M).map toEuc1Linear
  isLevyMeasure := isLevyMeasure_map_toEuc1 (isLevyMeasure_levyMeasureOfFinite M)

private lemma integrable_zolotarevKernel_measure (M : Measure ℝ) [IsFiniteMeasure M] (t : ℝ) :
    Integrable (zolotarevKernel t) M :=
  Integrable.of_bound (continuous_zolotarevKernel t).aestronglyMeasurable
    (4 + 3 * |t| + 2 * t ^ 2) (ae_of_all _ (norm_zolotarevKernel_le t))

private lemma levyKhintchineExponent_tripletOfFiniteMeasure (γ : ℝ) (M : Measure ℝ)
    [IsFiniteMeasure M] (t : ℝ) :
    levyKhintchineExponent (tripletOfFiniteMeasure γ M) (toEuc1Linear t) =
      Complex.I * (t : ℂ) * (γ : ℂ) + ∫ x, zolotarevKernel t x ∂M := by
  have hlt_dens : ∀ᵐ x ∂M.restrict {(0 : ℝ)}ᶜ,
      ENNReal.ofReal ((1 + x ^ 2) / x ^ 2) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hcont_lk : Continuous (levyKhintchineKernel (toEuc1Linear t)) := by
    rw [show levyKhintchineKernel (toEuc1Linear t) = fun z : Euc1 ↦
      Complex.exp ((⟪z, toEuc1Linear t⟫ : ℂ) * Complex.I) - 1 -
        (((⟪z, toEuc1Linear t⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)
      from funext (levyKhintchineKernel_def _)]
    fun_prop (disch := intro z; exact (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')
  have hjump1 : (∫ z, levyKhintchineKernel (toEuc1Linear t) z
      ∂((levyMeasureOfFinite M).map toEuc1Linear)) =
      ∫ x, levyKhintchineKernel (toEuc1Linear t) (toEuc1Linear x) ∂(levyMeasureOfFinite M) :=
    integral_map continuous_toEuc1Linear.measurable.aemeasurable hcont_lk.aestronglyMeasurable
  have hjump2 : (∫ x, levyKhintchineKernel (toEuc1Linear t) (toEuc1Linear x)
      ∂(levyMeasureOfFinite M)) =
      ∫ x in {(0 : ℝ)}ᶜ, (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) *
        levyKhintchineKernel (toEuc1Linear t) (toEuc1Linear x) ∂M := by
    rw [levyMeasureOfFinite, integral_withDensity_eq_integral_toReal_smul
      (by measurability) hlt_dens]
    refine setIntegral_congr_ae (measurableSet_singleton (0 : ℝ)).compl (ae_of_all _ fun x _ ↦ ?_)
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have hpt : ∀ x ∈ ({(0 : ℝ)}ᶜ : Set ℝ),
      (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) *
        levyKhintchineKernel (toEuc1Linear t) (toEuc1Linear x) =
      zolotarevKernel t x - Complex.I * (t : ℂ) * (driftShift x : ℂ) := fun x hx ↦ by
    have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
    have h1x : 1 + x ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    have hnorm_sq : ‖toEuc1Linear x‖ ^ 2 = x ^ 2 := by rw [norm_toEuc1, sq_abs]
    rw [levyKhintchineKernel_def, inner_toEuc1, hnorm_sq, zolotarevKernel_of_ne_zero t hx0]
    simp only [driftShift, hx0, ↓reduceIte]
    have hexp_eq : Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
      congr 1; rw [Complex.ofReal_mul]; ring
    rw [hexp_eq]
    have hrat : ((1 + x ^ 2) / x ^ 2) * (x * t / (1 + x ^ 2)) =
        t * Real.sin x * ((1 + x ^ 2) / x ^ 2) +
          t * ((x - Real.sin x) / x ^ 2 - Real.sin x) := by
      field_simp [hx0, h1x]; ring
    have hratC : (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) * (((x * t / (1 + x ^ 2) : ℝ)) : ℂ) =
        (t : ℂ) * (Real.sin x : ℂ) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) +
          (t : ℂ) * ((((x - Real.sin x) / x ^ 2 - Real.sin x : ℝ)) : ℂ) := by
      exact_mod_cast hrat
    linear_combination -Complex.I * hratC
  have hzk_int := integrable_zolotarevKernel_measure M t
  have hds_int := integrable_driftShift M
  have hds_c_int : Integrable (fun x ↦ Complex.I * (t : ℂ) * (driftShift x : ℂ)) M :=
    hds_int.ofReal.const_mul (Complex.I * (t : ℂ))
  have hjump3 : (∫ x in {(0 : ℝ)}ᶜ, (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) *
      levyKhintchineKernel (toEuc1Linear t) (toEuc1Linear x) ∂M) =
      (∫ x in {(0 : ℝ)}ᶜ, zolotarevKernel t x ∂M) -
        Complex.I * (t : ℂ) * ((∫ x, driftShift x ∂M : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun (measurableSet_singleton (0 : ℝ)).compl hpt,
      integral_sub hzk_int.integrableOn hds_c_int.integrableOn]
    congr 1
    have hds0 : ∫ x in {(0 : ℝ)}, driftShift x ∂M = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]; simp [driftShift]
    have hsplit := integral_add_compl (measurableSet_singleton (0 : ℝ)) hds_int
    rw [hds0, zero_add] at hsplit
    rw [integral_const_mul, integral_complex_ofReal, hsplit]
  have hgauss : -(((1 / 2 : ℝ) *
      ((toEuc1Linear t).ofLp ⬝ᵥ
        (Matrix.of fun _ _ : Fin 1 ↦ M.real {(0 : ℝ)}).mulVec (toEuc1Linear t).ofLp) : ℝ) : ℂ) =
      ∫ x in {(0 : ℝ)}, zolotarevKernel t x ∂M := by
    have h0 : ∫ x in {(0 : ℝ)}, zolotarevKernel t x ∂M =
        ∫ _ in {(0 : ℝ)}, (-(t : ℂ) ^ 2 / 2) ∂M :=
      setIntegral_congr_fun (measurableSet_singleton 0) fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx, zolotarevKernel_zero_right]
    have ht0 : (toEuc1Linear t).ofLp 0 = t := fromEuc1_toEuc1 t
    rw [h0, setIntegral_const, Complex.real_smul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, ht0]
    push_cast
    ring
  have htot := integral_add_compl (measurableSet_singleton (0 : ℝ)) hzk_int
  have hdrift : (⟪(tripletOfFiniteMeasure γ M).drift, toEuc1Linear t⟫ : ℂ) * Complex.I =
      Complex.I * (t : ℂ) * (γ : ℂ) +
        Complex.I * (t : ℂ) * ((∫ x, driftShift x ∂M : ℝ) : ℂ) := by
    change (⟪toEuc1Linear (γ + ∫ x, driftShift x ∂M), toEuc1Linear t⟫ : ℂ) * Complex.I = _
    rw [inner_toEuc1]
    push_cast
    ring
  rw [levyKhintchineExponent_def, hdrift]
  change (Complex.I * (t : ℂ) * (γ : ℂ) +
      Complex.I * (t : ℂ) * ((∫ x, driftShift x ∂M : ℝ) : ℂ)) -
      (((1 / 2 : ℝ) *
        ((toEuc1Linear t).ofLp ⬝ᵥ
          (Matrix.of fun _ _ : Fin 1 ↦ M.real {(0 : ℝ)}).mulVec (toEuc1Linear t).ofLp) : ℝ) : ℂ) +
      (∫ z, levyKhintchineKernel (toEuc1Linear t) z
        ∂((levyMeasureOfFinite M).map toEuc1Linear)) = _
  rw [sub_eq_add_neg, hgauss, hjump1, hjump2, hjump3]
  linear_combination htot

private lemma tripletOfFiniteMeasure_injective {γ₁ γ₂ : ℝ} {M₁ M₂ : Measure ℝ}
    [IsFiniteMeasure M₁] [IsFiniteMeasure M₂]
    (h : tripletOfFiniteMeasure γ₁ M₁ = tripletOfFiniteMeasure γ₂ M₂) :
    γ₁ = γ₂ ∧ M₁ = M₂ := by
  have hcov : M₁.real {(0 : ℝ)} = M₂.real {(0 : ℝ)} :=
    congrArg (fun τ : LevyTriplet 1 ↦ τ.cov 0 0) h
  have hm0 : M₁ {(0 : ℝ)} = M₂ {(0 : ℝ)} := by
    rw [← ofReal_measureReal (μ := M₁), ← ofReal_measureReal (μ := M₂), hcov]
  have hrest0 : M₁.restrict {(0 : ℝ)} = M₂.restrict {(0 : ℝ)} := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · have hs0 : s ∩ {(0 : ℝ)} = {(0 : ℝ)} := by ext y; simp [h0]
      rw [hs0, hm0]
    · have hs0 : s ∩ {(0 : ℝ)} = ∅ := by ext y; simp [h0]
      simp [hs0]
  have hlevy_euc : (levyMeasureOfFinite M₁).map toEuc1Linear =
      (levyMeasureOfFinite M₂).map toEuc1Linear :=
    congrArg LevyTriplet.levyMeasure h
  have hlevy : levyMeasureOfFinite M₁ = levyMeasureOfFinite M₂ := by
    have hmap := congrArg (fun ν : Measure Euc1 ↦ ν.map fromEuc1Linear) hlevy_euc
    rwa [Measure.map_map continuous_fromEuc1Linear.measurable continuous_toEuc1Linear.measurable,
      Measure.map_map continuous_fromEuc1Linear.measurable continuous_toEuc1Linear.measurable,
      show (fromEuc1Linear ∘ toEuc1Linear : ℝ → ℝ) = id from funext fromEuc1_toEuc1,
      Measure.map_id, Measure.map_id] at hmap
  have hcancel : ∀ M : Measure ℝ,
      (levyMeasureOfFinite M).withDensity (fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) =
        M.restrict {(0 : ℝ)}ᶜ := fun M ↦ by
    have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2) := by measurability
    have hm2 : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2)) := by measurability
    rw [levyMeasureOfFinite, ← withDensity_mul _ hm1 hm2]
    have hae : ((fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2)) *
        fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) =ᵐ[M.restrict {(0 : ℝ)}ᶜ] 1 :=
      ae_restrict_of_forall_mem (measurableSet_singleton (0 : ℝ)).compl fun x hx ↦ by
        have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
        have h1x : 1 + x ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
        dsimp only [Pi.mul_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (by positivity),
          show ((1 + x ^ 2) / x ^ 2) * (x ^ 2 / (1 + x ^ 2)) = 1 by field_simp [hx0, h1x],
          ENNReal.ofReal_one]
    rw [withDensity_congr_ae hae, withDensity_one]
  have hrest_compl : M₁.restrict {(0 : ℝ)}ᶜ = M₂.restrict {(0 : ℝ)}ᶜ := by
    rw [← hcancel M₁, ← hcancel M₂, hlevy]
  have hM : M₁ = M₂ := by
    rw [← Measure.restrict_add_restrict_compl (μ := M₁) (measurableSet_singleton 0),
      ← Measure.restrict_add_restrict_compl (μ := M₂) (measurableSet_singleton 0),
      hrest0, hrest_compl]
  have hdrift : γ₁ + ∫ x, driftShift x ∂M₁ = γ₂ + ∫ x, driftShift x ∂M₂ := by
    have hd := congrArg (fun τ : LevyTriplet 1 ↦ fromEuc1Linear τ.drift) h
    simpa only [tripletOfFiniteMeasure, fromEuc1_toEuc1] using hd
  rw [hM] at hdrift
  exact ⟨by linarith, hM⟩

private lemma exists_tripletOfFiniteMeasure_eq (τ : LevyTriplet 1) :
    ∃ (γ : ℝ) (M : Measure ℝ), ∃ (_ : IsFiniteMeasure M),
      @tripletOfFiniteMeasure γ M ‹_› = τ := by
  let νR : Measure ℝ := τ.levyMeasure.map fromEuc1Linear
  have hνR0 : νR {(0 : ℝ)} = 0 := by
    rw [Measure.map_apply continuous_fromEuc1Linear.measurable (measurableSet_singleton 0)]
    have hpre : fromEuc1Linear ⁻¹' {(0 : ℝ)} = {(0 : Euc1)} := by
      ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [Set.mem_singleton_iff.mp hv]⟩
      ext i; fin_cases i; exact hv
    rw [hpre, τ.isLevyMeasure.measure_singleton_zero]
  let Mjump : Measure ℝ := νR.withDensity fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))
  have hMjump_fin : IsFiniteMeasure Mjump := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_map (by measurability) continuous_fromEuc1Linear.measurable]
    refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt τ.isLevyMeasure.2
    have hnorm : (fromEuc1Linear z) ^ 2 = ‖z‖ ^ 2 := by
      calc
        (fromEuc1Linear z) ^ 2 = ‖toEuc1Linear (fromEuc1Linear z)‖ ^ 2 := by
          rw [norm_toEuc1, sq_abs]
        _ = ‖z‖ ^ 2 := by rw [toEuc1_fromEuc1]
    rw [hnorm]
    exact le_min (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖z‖]))
      ((div_le_one (by positivity)).mpr (by linarith))
  have hcov_nonneg : 0 ≤ τ.cov 0 0 := τ.cov_posSemidef.diag_nonneg
  let Matom : Measure ℝ := ENNReal.ofReal (τ.cov 0 0) • Measure.dirac (0 : ℝ)
  have hMatom_fin : IsFiniteMeasure Matom :=
    ⟨by simp [Matom, ENNReal.ofReal_lt_top]⟩
  let M : Measure ℝ := Matom + Mjump
  have hM_fin : IsFiniteMeasure M := isFiniteMeasureAdd
  let γ : ℝ := fromEuc1Linear τ.drift - ∫ x, driftShift x ∂M
  refine ⟨γ, M, hM_fin, ?_⟩
  have hM0 : M.real {(0 : ℝ)} = τ.cov 0 0 := by
    have hj0 : Mjump {(0 : ℝ)} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.mpr hνR0, lintegral_zero_measure]
    rw [measureReal_def, add_apply, hj0, add_zero]
    simp [Matom, ENNReal.toReal_ofReal hcov_nonneg]
  have hlevyM : levyMeasureOfFinite M = νR := by
    have hatom_c : Matom.restrict {(0 : ℝ)}ᶜ = 0 := by
      ext s hs
      rw [Measure.restrict_apply hs]
      have hnot : (0 : ℝ) ∉ s ∩ {(0 : ℝ)}ᶜ := fun h ↦ h.2 rfl
      simp [Matom, Measure.dirac_apply' _ (hs.inter (measurableSet_singleton 0).compl), hnot]
    have hνR_c : νR.restrict {(0 : ℝ)}ᶜ = νR := by
      conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := νR) (measurableSet_singleton 0)]
      rw [Measure.restrict_eq_zero.mpr hνR0, zero_add]
    have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2)) := by measurability
    have hm2 : Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2) := by measurability
    rw [levyMeasureOfFinite, Measure.restrict_add, hatom_c, zero_add]
    change ((νR.withDensity fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))).restrict {(0 : ℝ)}ᶜ
      ).withDensity (fun x ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2)) = νR
    rw [restrict_withDensity (measurableSet_singleton (0 : ℝ)).compl, hνR_c,
      ← withDensity_mul _ hm1 hm2]
    have hae : ((fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) *
        fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2)) =ᵐ[νR] 1 := by
      rw [← hνR_c]
      exact ae_restrict_of_forall_mem (measurableSet_singleton (0 : ℝ)).compl fun x hx ↦ by
        have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
        have h1x : 1 + x ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
        dsimp only [Pi.mul_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (by positivity),
          show (x ^ 2 / (1 + x ^ 2)) * ((1 + x ^ 2) / x ^ 2) = 1 by field_simp [hx0, h1x],
          ENNReal.ofReal_one]
    rw [withDensity_congr_ae hae, withDensity_one]
  refine LevyTriplet.ext ?_ ?_ ?_
  · simp only [tripletOfFiniteMeasure, γ, sub_add_cancel, toEuc1_fromEuc1]
  · ext i j; fin_cases i; fin_cases j
    simp [tripletOfFiniteMeasure, hM0]
  · simp only [tripletOfFiniteMeasure, hlevyM, νR]
    rw [Measure.map_map continuous_toEuc1Linear.measurable continuous_fromEuc1Linear.measurable,
      show (toEuc1Linear ∘ fromEuc1Linear : Euc1 → Euc1) = id from funext toEuc1_fromEuc1,
      Measure.map_id]

/-- **Uniqueness of the Zolotarev representation on $V$**: if two pairs $(\gamma_1, G_1)$ and
$(\gamma_2, G_2)$ with $G_1, G_2 \in V$ satisfy
$\exp(\Psi_{\gamma_1, G_1}(t)) = \exp(\Psi_{\gamma_2, G_2}(t))$ for all $t \in \mathbb{R}$, then
$\gamma_1 = \gamma_2$ and $G_1 = G_2$. -/
theorem zolotarev_pair_unique {γ₁ γ₂ : ℝ} {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂)
    (hexp : ∀ t : ℝ, Complex.exp (zolotarevExponent γ₁ hG₁ t) =
      Complex.exp (zolotarevExponent γ₂ hG₂ t)) :
    γ₁ = γ₂ ∧ G₁ = G₂ := by
  have hψ : zolotarevExponent γ₁ hG₁ = zolotarevExponent γ₂ hG₂ := by
    rw [← distinguishedLog_exp (continuous_zolotarevExponent γ₁ hG₁)
        (zolotarevExponent_zero γ₁ hG₁),
      ← distinguishedLog_exp (continuous_zolotarevExponent γ₂ hG₂)
        (zolotarevExponent_zero γ₂ hG₂),
      funext hexp]
  set j₁ := hG₁.toSignedMeasure.toJordanDecomposition
  set j₂ := hG₂.toSignedMeasure.toJordanDecomposition
  have hexp_eq : levyKhintchineExponent (tripletOfFiniteMeasure γ₁ (j₁.posPart + j₂.negPart)) =
      levyKhintchineExponent (tripletOfFiniteMeasure γ₂ (j₂.posPart + j₁.negPart)) := by
    funext u
    rw [← toEuc1_fromEuc1 u]
    set t := fromEuc1Linear u
    rw [levyKhintchineExponent_tripletOfFiniteMeasure,
      levyKhintchineExponent_tripletOfFiniteMeasure,
      integral_add_measure (integrable_zolotarevKernel_measure _ t)
        (integrable_zolotarevKernel_measure _ t),
      integral_add_measure (integrable_zolotarevKernel_measure _ t)
        (integrable_zolotarevKernel_measure _ t)]
    have ht := congrFun hψ t
    rw [zolotarevExponent_def, zolotarevExponent_def,
      spectralIntegral_eq_integral_posPart_sub_negPart hG₁
        (hG₁.integrable_of_continuous_bounded (continuous_zolotarevKernel t)
          (norm_zolotarevKernel_le t)),
      spectralIntegral_eq_integral_posPart_sub_negPart hG₂
        (hG₂.integrable_of_continuous_bounded (continuous_zolotarevKernel t)
          (norm_zolotarevKernel_le t))] at ht
    linear_combination ht
  obtain ⟨hγ, hM⟩ := tripletOfFiniteMeasure_injective
    (levyTriplet_eq_of_levyKhintchineExponent_eq hexp_eq)
  refine ⟨hγ, hG₁.eq_of_toSignedMeasure_eq hG₂ ?_⟩
  ext s hs
  have hs' : (j₁.posPart + j₂.negPart).real s = (j₂.posPart + j₁.negPart).real s :=
    congrArg (fun ν : Measure ℝ ↦ ν.real s) hM
  rw [measureReal_add_apply, measureReal_add_apply] at hs'
  rw [hG₁.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs,
    hG₂.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs]
  linarith

/-- **Existence of an infinitely divisible law from a monotone spectral function**: for every
$\gamma \in \mathbb{R}$ and every monotone $G \in V$, there exists an infinitely divisible
probability measure $\mu$ on $\mathbb{R}$ with $\widehat{\mu}(t) = \exp(\Psi_{\gamma, G}(t))$ for
all $t \in \mathbb{R}$. -/
theorem exists_isInfinitelyDivisible_of_monotone_spectral (γ : ℝ) {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (hmono : Monotone G) :
    ∃ μ : Measure ℝ, IsInfinitelyDivisible μ ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t) := by
  let M : Measure ℝ := (hG.toStieltjesFunction hmono).measure
  have : IsFiniteMeasure M := hG.isFiniteMeasure_stieltjesMeasure hmono
  let τ : LevyTriplet 1 := tripletOfFiniteMeasure γ M
  let μ : Measure ℝ := (levyKhintchineSemigroup τ 1).map fromEuc1Linear
  have hμ_id : IsInfinitelyDivisible μ :=
    (isInfinitelyDivisible_levyKhintchineSemigroup τ 1).map
      fromEuc1Linear.toAddMonoidHom continuous_fromEuc1Linear.measurable
  refine ⟨μ, hμ_id, fun t ↦ ?_⟩
  have hmap : μ.map toEuc1Linear = levyKhintchineSemigroup τ 1 := by
    simp only [μ]
    rw [Measure.map_map continuous_toEuc1Linear.measurable continuous_fromEuc1Linear.measurable,
      show (toEuc1Linear ∘ fromEuc1Linear : Euc1 → Euc1) = id from funext toEuc1_fromEuc1,
      Measure.map_id]
  rw [← charFun_map_toEuc1 μ t, hmap, charFun_levyKhintchineSemigroup, NNReal.coe_one,
    Complex.ofReal_one, one_mul, levyKhintchineExponent_tripletOfFiniteMeasure,
    zolotarevExponent_def, spectralIntegral_eq_integral_of_monotone hG hmono]

/-- Any probability measure on $\mathbb{R}$ whose characteristic function has Zolotarev
representation with a monotone spectral function $G \in V$ is infinitely divisible. -/
theorem isInfinitelyDivisible_of_zolotarev_monotone {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {γ : ℝ} {G : ℝ → ℝ} (hG : IsSpectralFunction G) (hmono : Monotone G)
    (hchar : ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t)) :
    IsInfinitelyDivisible μ := by
  obtain ⟨ν, hν_id, hν_char⟩ := exists_isInfinitelyDivisible_of_monotone_spectral γ hG hmono
  have : IsProbabilityMeasure ν := hν_id.isProbabilityMeasure
  have heq : μ = ν := Measure.ext_of_charFun (funext fun t ↦ (hchar t).trans (hν_char t).symm)
  exact heq ▸ hν_id

/-- **One-dimensional Zolotarev–Lévy–Khintchine theorem**: every infinitely divisible probability
measure $\mu$ on $\mathbb{R}$ admits a unique pair $(\gamma, G)$ with $\gamma \in \mathbb{R}$ and
$G \in V$ monotone non-decreasing such that $\widehat{\mu}(t) = \exp(\Psi_{\gamma, G}(t))$ for all
$t \in \mathbb{R}$. -/
theorem existsUnique_zolotarev_of_isInfinitelyDivisible {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) :
    ∃! p : ℝ × {G : ℝ → ℝ // IsSpectralFunction G ∧ Monotone G},
      ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent p.1 p.2.2.1 t) := by
  have hμ₁ : IsInfinitelyDivisible (μ.map toEuc1Linear) :=
    (isInfinitelyDivisible_iff_map_fin_one μ).mp hμ
  let τ : LevyTriplet 1 := LevyTriplet.ofInfinitelyDivisible hμ₁
  obtain ⟨γ, M, hMfin, hτ⟩ := exists_tripletOfFiniteMeasure_eq τ
  let G : ℝ → ℝ := fun x ↦ M.real (Set.Iic x)
  have hG : IsSpectralFunction G := isSpectralFunction_measureReal_Iic M
  have hmono : Monotone G := fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)
  have hchar_G : ∀ t : ℝ, charFun μ t = Complex.exp (zolotarevExponent γ hG t) := fun t ↦ by
    have hsemi : μ.map toEuc1Linear = levyKhintchineSemigroup τ 1 :=
      (levyKhintchineSemigroup_ofInfinitelyDivisible hμ₁).symm
    rw [← charFun_map_toEuc1 μ t, hsemi, charFun_levyKhintchineSemigroup, NNReal.coe_one,
      Complex.ofReal_one, one_mul, ← hτ, levyKhintchineExponent_tripletOfFiniteMeasure,
      zolotarevExponent_def, spectralIntegral_measureReal_Iic]
  refine ⟨⟨γ, ⟨G, hG, hmono⟩⟩, hchar_G, ?_⟩
  rintro ⟨γ', ⟨G', hG', hmono'⟩⟩ hchar'
  have hexp : ∀ t : ℝ, Complex.exp (zolotarevExponent γ' hG' t) =
      Complex.exp (zolotarevExponent γ hG t) := fun t ↦ by
    rw [← hchar' t, hchar_G t]
  obtain ⟨rfl, hGG'⟩ := zolotarev_pair_unique hG' hG hexp
  exact Prod.ext rfl (Subtype.ext hGG')

end LevyKhintchineBridge

end PaperLib.ProbabilityTheory
