module

public import PaperLib.Analysis.RadonTransform.AbelBetaKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Abel–Funk Triangle Kernels and Polynomial Abel Inversion Identities

This module formalizes Helgason's iterated Abel–Funk integral transform and inversion identities on
$[0, 1]$, unified with `MeasureTheory.abelBetaKernel`:
1. **Scaled and shifted Euler Beta integrals and quadratic substitution**
   (`MeasureTheory.integral_rpow_mul_sub_rpow`, `MeasureTheory.integral_sub_rpow_mul_sub_rpow`,
   `MeasureTheory.integral_mul_sq_sub_rpow_mul_sub_sq_rpow`): scaled and shifted real Euler Beta
   integrals, $u = q^2$ change of variables on $(s, t)$, and evaluation and integrability of the
   square-substituted Beta kernel $q (q^2 - s^2)^{(n-4)/2} (t^2 - q^2)^{n/2 - 2}$.
2. **Abel–Funk triangle kernels and Tonelli–Fubini reduction**
   (`MeasureTheory.abelFunkTriangle`, `MeasureTheory.abelFunkKernel0`,
   `MeasureTheory.abelFunkKernel`, `MeasureTheory.integral_abel_funk_kernel_swap`,
   `MeasureTheory.abelFunkKernel0_three`): product integrability and Fubini swap on the open
   triangle $\{(q, \tau) \in \mathbb{R}^2 \mid 0 < \tau < q < t\}$, together with the $n = 3$
   factorization in terms of `MeasureTheory.abelBetaKernel`.
3. **Iterated square-variable differentiation and Legendre duplication**
   (`MeasureTheory.iteratedDerivWithin_integral_mul_sub_sq_pow`,
   `MeasureTheory.derivWithin_Icc_iteratedDerivWithin_integral_mul_sub_sq_pow`,
   `MeasureTheory.legendre_duplication_funk_prefactor`): binomial expansion and $m$-fold iterated
   differentiation within $(-\infty, 1]$ and $[0, 1]$ of the polynomial Abel convolution
   $s \mapsto \int_0^{\sqrt{s}} \psi(\tau)(s - \tau^2)^m\,d\tau$, and Legendre's duplication
   identity for the $n$-dimensional Funk inversion prefactor.

## Main declarations

- `MeasureTheory.integral_rpow_mul_sub_rpow`, `MeasureTheory.integral_sub_rpow_mul_sub_rpow`,
  `MeasureTheory.integral_mul_sq_sub_rpow_mul_sub_sq_rpow`: scaled and shifted Euler Beta integrals
  and $u = q^2$ Beta kernel evaluation.
- `MeasureTheory.abelFunkTriangle`, `MeasureTheory.abelFunkKernel0`,
  `MeasureTheory.abelFunkKernel`, `MeasureTheory.integral_abel_funk_kernel_swap`,
  `MeasureTheory.abelFunkKernel0_three`: Abel–Funk triangle kernels, Fubini swap, and $n = 3$
  `MeasureTheory.abelBetaKernel` factorization.
- `MeasureTheory.iteratedDerivWithin_integral_mul_sub_sq_pow`,
  `MeasureTheory.derivWithin_Icc_iteratedDerivWithin_integral_mul_sub_sq_pow`,
  `MeasureTheory.legendre_duplication_funk_prefactor`: polynomial Abel iterated derivatives and
  Legendre duplication prefactor.
-/

@[expose] public section

namespace MeasureTheory

section ShiftedEulerBetaAndSquareSub

open Filter Set

/-- Euler's Beta integral on $[0, t]$: for $u > 0$, $v > 0$, and $t > 0$,
$\int_0^t \tau^{u - 1} (t - \tau)^{v - 1}\,d\tau =
t^{u + v - 1} \frac{\Gamma(u)\Gamma(v)}{\Gamma(u + v)}$. -/
theorem integral_rpow_mul_sub_rpow {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, τ ^ (u - 1) * (t - τ) ^ (v - 1) =
      t ^ (u + v - 1) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)) := by
  have hu' : 0 < ((u : ℂ)).re := by simpa using hu
  have hv' : 0 < ((v : ℂ)).re := by simpa using hv
  have hbeta := Complex.betaIntegral_scaled (u : ℂ) (v : ℂ) ht
  rw [Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) hu' hv'] at hbeta
  have hcongr : (∫ x in (0 : ℝ)..t, (x : ℂ) ^ ((u : ℂ) - 1) * ((t : ℂ) - x) ^ ((v : ℂ) - 1)) =
      ((∫ τ in (0 : ℝ)..t, τ ^ (u - 1) * (t - τ) ^ (v - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
    rw [uIoo_of_le ht.le] at hτ
    have h1 : (τ : ℂ) ^ ((u : ℂ) - 1) = ((τ ^ (u - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hτ.1.le]
    have h2 : ((t : ℂ) - (τ : ℂ)) ^ ((v : ℂ) - 1) = (((t - τ) ^ (v - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_cpow (sub_nonneg.mpr hτ.2.le)]
    rw [h1, h2, Complex.ofReal_mul]
  rw [hcongr] at hbeta
  have hrhs : (t : ℂ) ^ ((u : ℂ) + (v : ℂ) - 1) *
      (Complex.Gamma u * Complex.Gamma v / Complex.Gamma ((u : ℂ) + v)) =
      ((t ^ (u + v - 1) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)) : ℝ) : ℂ) := by
    have ht1 : (t : ℂ) ^ ((u : ℂ) + (v : ℂ) - 1) = ((t ^ (u + v - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_cpow ht.le]
    rw [ht1, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hrhs] at hbeta
  exact Complex.ofReal_injective hbeta

/-- Shifted Euler Beta integral on $[t_0, t]$: for $\alpha > 0$, $\gamma > 0$, and $t_0 < t$,
$\int_{t_0}^t (t - s)^{\alpha - 1} (s - t_0)^{\gamma - 1}\,ds =
(t - t_0)^{\alpha + \gamma - 1} \frac{\Gamma(\alpha)\Gamma(\gamma)}{\Gamma(\alpha + \gamma)}$. -/
theorem integral_sub_rpow_mul_sub_rpow {α γ t₀ t : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (ht : t₀ < t) :
    ∫ s in t₀..t, (t - s) ^ (α - 1) * (s - t₀) ^ (γ - 1) =
      (t - t₀) ^ (α + γ - 1) * (Real.Gamma α * Real.Gamma γ / Real.Gamma (α + γ)) := by
  have hsub : (fun s ↦ (t - s) ^ (α - 1) * (s - t₀) ^ (γ - 1)) =
      fun s ↦ (s - t₀) ^ (γ - 1) * (t - t₀ - (s - t₀)) ^ (α - 1) := by
    ext s; ring_nf
  rw [hsub, intervalIntegral.integral_comp_sub_right
    (fun τ ↦ τ ^ (γ - 1) * (t - t₀ - τ) ^ (α - 1)) t₀, sub_self,
    integral_rpow_mul_sub_rpow hγ hα (sub_pos.mpr ht), add_comm γ α, mul_comm (Real.Gamma γ)]

/-- For $\alpha > 0$, $\gamma > 0$, and $t_0 < t$, the shifted Euler Beta integrand
$s \mapsto (t - s)^{\alpha - 1} (s - t_0)^{\gamma - 1}$ is Lebesgue integrable on $(t_0, t)$. -/
theorem integrableOn_Ioo_sub_rpow_mul_sub_rpow {α γ t₀ t : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (ht : t₀ < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * (s - t₀) ^ (γ - 1)) (Ioo t₀ t) volume := by
  have hi : IntervalIntegrable
      (fun s : ℝ ↦ |s - t₀| ^ (γ - 1) * |s - t| ^ (α - 1)) volume t₀ t :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hi).congr_fun (fun s hs ↦ ?_)
    measurableSet_Ioo
  dsimp only
  rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_neg (sub_neg.mpr hs.2), neg_sub, mul_comm]

/-- For $0 \le s$ and $0 \le t$, the squaring map $q \mapsto q^2$ maps $(s, t)$ onto
$(s^2, t^2)$. -/
theorem image_sq_Ioo {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (fun q : ℝ ↦ q ^ 2) '' Ioo s t = Ioo (s ^ 2) (t ^ 2) := by
  ext u
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hu1, hu2⟩
    have hu0 : 0 ≤ u := le_trans (sq_nonneg s) hu1.le
    refine ⟨Real.sqrt u, ⟨?_, ?_⟩, Real.sq_sqrt hu0⟩
    · rw [← Real.sqrt_sq hs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) hu1
    · rw [← Real.sqrt_sq ht]
      exact Real.sqrt_lt_sqrt hu0 hu2

/-- For $0 \le s$, the squaring map $q \mapsto q^2$ is injective on $(s, t)$. -/
theorem injOn_sq_Ioo {s t : ℝ} (hs : 0 ≤ s) :
    InjOn (fun q : ℝ ↦ q ^ 2) (Ioo s t) :=
  fun _ hq₁ _ hq₂ hsq ↦ (sq_eq_sq₀ (le_trans hs hq₁.1.le) (le_trans hs hq₂.1.le)).mp hsq

/-- One-dimensional change of variables $u = q^2$ on $(s, t)$ for $0 \le s$, $0 \le t$, and any
function $G : \mathbb{R} \to \mathbb{R}$ integrable on $(s^2, t^2)$:
$\int_{u \in (s^2, t^2)} G(u)\,du = 2 \int_{q \in (s, t)} q\,G(q^2)\,dq$. -/
theorem integral_Ioo_sq_eq_two_mul_integral_Ioo {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {G : ℝ → ℝ} (hG : IntegrableOn G (Ioo (s ^ 2) (t ^ 2)) volume) :
    (∫ u in Ioo (s ^ 2) (t ^ 2), G u) =
      2 * ∫ q in Ioo s t, q * G (q ^ 2) := by
  have hd : ∀ q ∈ Ioo s t, HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * q) (Ioo s t) q :=
    fun q _ ↦ by simpa using (hasDerivAt_pow 2 q).hasDerivWithinAt
  have h1 : IntegrableOn (fun q ↦ 2 * (q * G (q ^ 2))) (Ioo s t) volume :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hd (injOn_sq_Ioo hs) G).mp (image_sq_Ioo hs ht ▸ hG)).congr_fun
      (fun q hq ↦ by
        dsimp only
        rw [abs_of_nonneg (by linarith [hs, hq.1]), smul_eq_mul, mul_assoc])
      measurableSet_Ioo
  have hGq : Integrable (fun q ↦ q * G (q ^ 2)) (volume.restrict (Ioo s t)) := by
    simpa using Integrable.const_mul h1 (1 / 2 : ℝ)
  rw [← image_sq_Ioo hs ht,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (injOn_sq_Ioo hs) G]
  have hcongr : (∫ q in Ioo s t, |2 * q| • G (q ^ 2)) =
      ∫ q in Ioo s t, (ContinuousLinearMap.lsmul ℝ ℝ (2 : ℝ)) (q * G (q ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ by
      have hq0 : 0 ≤ 2 * q := by linarith [hs, hq.1]
      simp [abs_of_nonneg hq0, mul_assoc]
  rw [hcongr, (ContinuousLinearMap.lsmul ℝ ℝ (2 : ℝ)).integral_comp_comm hGq]
  rfl

/-- Square-substituted Euler Beta integral on $(s, t)$ for $n \ge 3$ and $0 \le s < t$:
$\int_{q \in (s, t)} q (q^2 - s^2)^{(n-4)/2} (t^2 - q^2)^{n/2 - 2}\,dq =
\frac{\Gamma((n-2)/2)^2}{2\,\Gamma(n-2)}\,(t^2 - s^2)^{n-3}$. -/
theorem integral_Ioo_mul_sq_sub_rpow_mul_sub_sq_rpow {n : ℕ} (hn : 3 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    (∫ q in Ioo s t, q * (q ^ 2 - s ^ 2) ^ (((n : ℝ) - 4) / 2) *
        (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2)) =
      Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
        (2 * Real.Gamma ((n : ℝ) - 2)) * (t ^ 2 - s ^ 2) ^ (n - 3) := by
  have hα : 0 < ((n : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hsq : s ^ 2 < t ^ 2 := by nlinarith
  have hbeta := integral_sub_rpow_mul_sub_rpow hα hα hsq
  rw [intervalIntegral.integral_of_le hsq.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_sq_eq_two_mul_integral_Ioo hs (le_trans hs hst.le)
      (integrableOn_Ioo_sub_rpow_mul_sub_rpow hα hα hsq)] at hbeta
  have hcongr : (∫ q in Ioo s t, q * ((t ^ 2 - q ^ 2) ^ ((((n : ℝ) - 2) / 2) - 1) *
        (q ^ 2 - s ^ 2) ^ ((((n : ℝ) - 2) / 2) - 1))) =
      ∫ q in Ioo s t, q * (q ^ 2 - s ^ 2) ^ (((n : ℝ) - 4) / 2) *
        (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun q _ ↦ ?_
    have he1 : ((n : ℝ) - 2) / 2 - 1 = ((n : ℝ) - 4) / 2 := by ring
    have he2 : ((n : ℝ) - 4) / 2 = (n : ℝ) / 2 - 2 := by ring
    rw [he1, ← he2]; ring
  rw [hcongr] at hbeta
  have hexp1 : ((n : ℝ) - 2) / 2 + ((n : ℝ) - 2) / 2 - 1 = ((n - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hexp2 : ((n : ℝ) - 2) / 2 + ((n : ℝ) - 2) / 2 = (n : ℝ) - 2 := by ring
  rw [hexp1, Real.rpow_natCast, hexp2] at hbeta
  linear_combination (1 / 2 : ℝ) * hbeta

/-- Square-substituted Euler Beta interval integral on $[s, t]$ for $n \ge 3$ and $0 \le s < t$:
$\int_s^t q (q^2 - s^2)^{(n-4)/2} (t^2 - q^2)^{n/2 - 2}\,dq =
\frac{\Gamma((n-2)/2)^2}{2\,\Gamma(n-2)}\,(t^2 - s^2)^{n-3}$. -/
theorem integral_mul_sq_sub_rpow_mul_sub_sq_rpow {n : ℕ} (hn : 3 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    (∫ q in s..t, q * (q ^ 2 - s ^ 2) ^ (((n : ℝ) - 4) / 2) *
        (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2)) =
      Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
        (2 * Real.Gamma ((n : ℝ) - 2)) * (t ^ 2 - s ^ 2) ^ (n - 3) := by
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_mul_sq_sub_rpow_mul_sub_sq_rpow hn hs hst]

/-- The square-substituted Beta kernel $q \mapsto q (q^2 - s^2)^{(n-4)/2} (t^2 - q^2)^{n/2 - 2}$
is Lebesgue integrable on $(s, t)$ for $n \ge 3$ and $0 \le s < t$. -/
theorem integrableOn_mul_sq_sub_rpow_mul_sub_sq_rpow {n : ℕ} (hn : 3 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    IntegrableOn
      (fun q : ℝ ↦ q * (q ^ 2 - s ^ 2) ^ (((n : ℝ) - 4) / 2) *
        (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2))
      (Ioo s t) volume := by
  have hα : 0 < ((n : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hd : ∀ q ∈ Ioo s t, HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * q) (Ioo s t) q :=
    fun q _ ↦ by simpa using (hasDerivAt_pow 2 q).hasDerivWithinAt
  let G : ℝ → ℝ := fun u ↦
    (t ^ 2 - u) ^ (((n : ℝ) - 2) / 2 - 1) * (u - s ^ 2) ^ (((n : ℝ) - 2) / 2 - 1)
  have hG : IntegrableOn G ((fun q : ℝ ↦ q ^ 2) '' Ioo s t) volume := by
    rw [image_sq_Ioo hs (le_trans hs hst.le)]
    exact integrableOn_Ioo_sub_rpow_mul_sub_rpow hα hα (by nlinarith)
  have hpull : IntegrableOn (fun q ↦ |2 * q| • G (q ^ 2)) (Ioo s t) volume :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hd (injOn_sq_Ioo hs) G).mp hG
  refine IntegrableOn.congr_fun (hpull.const_mul (1 / 2 : ℝ)) (fun q hq ↦ ?_) measurableSet_Ioo
  have hq0 : 0 ≤ 2 * q := by linarith [hs, hq.1]
  have he1 : ((n : ℝ) - 2) / 2 - 1 = ((n : ℝ) - 4) / 2 := by ring
  have he2 : ((n : ℝ) - 2) / 2 - 1 = (n : ℝ) / 2 - 2 := by ring
  dsimp only [G]
  rw [abs_of_nonneg hq0, smul_eq_mul, he1, ← he2, he1]; ring

end ShiftedEulerBetaAndSquareSub

section AbelFunkTriangleAndFubini

open Filter Set

/-- Open triangle $\Delta_t = \{(q, \tau) \in \mathbb{R}^2 \mid 0 < \tau < q < t\}$ for the
iterated Abel–Funk integral. -/
def abelFunkTriangle (t : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t}

/-- Unapplied definitional unfolding of `MeasureTheory.abelFunkTriangle`. -/
lemma abelFunkTriangle_def (t : ℝ) :
    abelFunkTriangle t = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t} :=
  rfl

/-- Membership characterization for `MeasureTheory.abelFunkTriangle`. -/
@[simp, grind =]
lemma mem_abelFunkTriangle_iff {t : ℝ} {p : ℝ × ℝ} :
    p ∈ abelFunkTriangle t ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t :=
  Iff.rfl

/-- For every $t > 0$, the open triangle $\Delta_t$ (`MeasureTheory.abelFunkTriangle`) is
nonempty. -/
lemma abelFunkTriangle_nonempty {t : ℝ} (ht : 0 < t) :
    (abelFunkTriangle t).Nonempty :=
  ⟨(t / 2, t / 4), by
    simp only [mem_abelFunkTriangle_iff]
    exact ⟨by linarith, by linarith, by linarith⟩⟩

/-- When $t \le 0$, the open triangle $\Delta_t$ (`MeasureTheory.abelFunkTriangle`) is empty. -/
lemma abelFunkTriangle_eq_empty_of_le {t : ℝ} (ht : t ≤ 0) :
    abelFunkTriangle t = ∅ := by
  ext p
  simp only [mem_abelFunkTriangle_iff, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, h3⟩
  linarith

/-- $\Delta_t$ (`MeasureTheory.abelFunkTriangle`) is an open subset of
$\mathbb{R} \times \mathbb{R}$. -/
lemma isOpen_abelFunkTriangle (t : ℝ) : IsOpen (abelFunkTriangle t) :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

/-- Unweighted Abel–Funk kernel
$\mathbf{1}_{\Delta_t}(q, \tau)\, q (q^2 - \tau^2)^{(n-4)/2} (t^2 - q^2)^{n/2 - 2}$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def abelFunkKernel0 (n : ℕ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (abelFunkTriangle t).indicator
    (fun p ↦ p.1 * (p.1 ^ 2 - p.2 ^ 2) ^ (((n : ℝ) - 4) / 2) *
      (t ^ 2 - p.1 ^ 2) ^ ((n : ℝ) / 2 - 2)) p

/-- Unapplied definitional unfolding of `MeasureTheory.abelFunkKernel0`. -/
lemma abelFunkKernel0_def (n : ℕ) (t : ℝ) :
    abelFunkKernel0 n t = (abelFunkTriangle t).indicator
      (fun p ↦ p.1 * (p.1 ^ 2 - p.2 ^ 2) ^ (((n : ℝ) - 4) / 2) *
        (t ^ 2 - p.1 ^ 2) ^ ((n : ℝ) / 2 - 2)) :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.abelFunkKernel0`. -/
@[simp, grind =]
lemma abelFunkKernel0_apply (n : ℕ) (t : ℝ) (p : ℝ × ℝ) :
    abelFunkKernel0 n t p =
      (abelFunkTriangle t).indicator
        (fun p ↦ p.1 * (p.1 ^ 2 - p.2 ^ 2) ^ (((n : ℝ) - 4) / 2) *
          (t ^ 2 - p.1 ^ 2) ^ ((n : ℝ) / 2 - 2)) p :=
  rfl

/-- $k_{0, n, t}$ (`MeasureTheory.abelFunkKernel0`) is Borel measurable on
$\mathbb{R} \times \mathbb{R}$. -/
lemma measurable_abelFunkKernel0 (n : ℕ) (t : ℝ) : Measurable (abelFunkKernel0 n t) := by
  refine Measurable.indicator ((measurable_fst.mul ?_).mul ?_)
    (isOpen_abelFunkTriangle t).measurableSet
  · exact ((measurable_fst.pow_const 2).sub (measurable_snd.pow_const 2)).pow_const _
  · exact (measurable_const.sub (measurable_fst.pow_const 2)).pow_const _

/-- Nonnegativity of $k_{0, n, t}$ (`MeasureTheory.abelFunkKernel0`) on
$\mathbb{R} \times \mathbb{R}$. -/
lemma abelFunkKernel0_nonneg (n : ℕ) (t : ℝ) (p : ℝ × ℝ) :
    0 ≤ abelFunkKernel0 n t p := by
  rw [abelFunkKernel0_apply]
  by_cases hp : p ∈ abelFunkTriangle t
  · rw [Set.indicator_of_mem hp]
    rcases hp with ⟨h1, h2, h3⟩
    have hq : 0 ≤ p.1 := by linarith
    have hsq1 : 0 ≤ p.1 ^ 2 - p.2 ^ 2 := by nlinarith
    have hsq2 : 0 ≤ t ^ 2 - p.1 ^ 2 := by nlinarith
    positivity
  · rw [Set.indicator_of_notMem hp]

/-- Vertical slice representation of $k_{0, n, t}$ (`MeasureTheory.abelFunkKernel0`) for fixed
$\tau \in \mathbb{R}$. -/
lemma abelFunkKernel0_slice (n : ℕ) (t τ : ℝ) :
    (fun q ↦ abelFunkKernel0 n t (q, τ)) = (Ioo τ t).indicator fun q ↦
      if 0 < τ then
        q * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2) * (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2)
      else 0 := by
  ext q
  by_cases hτ : 0 < τ
  · by_cases hq : q ∈ Ioo τ t
    · have hp : (q, τ) ∈ abelFunkTriangle t := ⟨hτ, hq.1, hq.2⟩
      simp [abelFunkKernel0_apply, hp, hq, hτ]
    · have hp : (q, τ) ∉ abelFunkTriangle t := fun h ↦ hq ⟨h.2.1, h.2.2⟩
      simp [abelFunkKernel0_apply, hp, hq]
  · have hp : (q, τ) ∉ abelFunkTriangle t := fun h ↦ hτ h.1
    by_cases hq : q ∈ Ioo τ t <;> simp [abelFunkKernel0_apply, hp, hq, hτ]

/-- Product integrability of $k_{0, n, t}$ (`MeasureTheory.abelFunkKernel0`) on
$\mathbb{R} \times \mathbb{R}$ for $n \ge 3$. -/
theorem integrable_abelFunkKernel0 {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    Integrable (abelFunkKernel0 n t) (volume.prod volume) := by
  rw [integrable_prod_iff' (measurable_abelFunkKernel0 n t).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun τ ↦ ?_, ?_⟩
  · rw [abelFunkKernel0_slice n t τ, integrable_indicator_iff measurableSet_Ioo]
    by_cases hτ : 0 < τ
    · simp only [hτ, ↓reduceIte]
      by_cases hτt : τ < t
      · exact integrableOn_mul_sq_sub_rpow_mul_sub_sq_rpow hn hτ.le hτt
      · rw [Ioo_eq_empty hτt]; exact integrableOn_empty
    · simp [hτ]
  · let c := Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
      (2 * Real.Gamma ((n : ℝ) - 2))
    have hnorm : (fun τ ↦ ∫ q, ‖abelFunkKernel0 n t (q, τ)‖) =
        (Ioo 0 t).indicator (fun τ ↦ c * (t ^ 2 - τ ^ 2) ^ (n - 3)) := by
      ext τ
      have habs : (fun q ↦ ‖abelFunkKernel0 n t (q, τ)‖) = fun q ↦ abelFunkKernel0 n t (q, τ) :=
        funext fun q ↦ Real.norm_of_nonneg (abelFunkKernel0_nonneg n t (q, τ))
      rw [habs, abelFunkKernel0_slice n t τ, integral_indicator measurableSet_Ioo]
      by_cases hτ : τ ∈ Ioo 0 t
      · rw [indicator_of_mem hτ]; simp only [hτ.1, ↓reduceIte]
        exact integral_Ioo_mul_sq_sub_rpow_mul_sub_sq_rpow hn hτ.1.le hτ.2
      · rw [indicator_of_notMem hτ]
        by_cases hτ0 : 0 < τ
        · rw [Ioo_eq_empty (fun h ↦ hτ ⟨hτ0, h⟩), setIntegral_empty]
        · simp [hτ0]
    rw [hnorm, integrable_indicator_iff measurableSet_Ioo]
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

/-- Weighted Abel–Funk kernel $\psi(\tau)\,k_{0, n, t}(q, \tau)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def abelFunkKernel (n : ℕ) (t : ℝ) (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ψ p.2 * abelFunkKernel0 n t p

/-- Unapplied definitional unfolding of `MeasureTheory.abelFunkKernel`. -/
lemma abelFunkKernel_def (n : ℕ) (t : ℝ) (ψ : ℝ → ℝ) :
    abelFunkKernel n t ψ = fun p ↦ ψ p.2 * abelFunkKernel0 n t p :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.abelFunkKernel` as an indicator over
`MeasureTheory.abelFunkTriangle`. -/
@[simp, grind =]
lemma abelFunkKernel_apply (n : ℕ) (t : ℝ) (ψ : ℝ → ℝ) (p : ℝ × ℝ) :
    abelFunkKernel n t ψ p =
      (abelFunkTriangle t).indicator
        (fun p ↦ ψ p.2 * (p.1 * (p.1 ^ 2 - p.2 ^ 2) ^ (((n : ℝ) - 4) / 2) *
          (t ^ 2 - p.1 ^ 2) ^ ((n : ℝ) / 2 - 2))) p := by
  by_cases hp : p ∈ abelFunkTriangle t <;> simp [abelFunkKernel, abelFunkKernel0, hp]

/-- Product integrability of $K_{n, t, \psi}$ (`MeasureTheory.abelFunkKernel`) for $n \ge 3$ and
continuous $\psi$. -/
theorem integrable_abelFunkKernel {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (abelFunkKernel n t ψ) (volume.prod volume) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hψ.continuousOn
  have hmeas := (hψ.measurable.comp measurable_snd).mul (measurable_abelFunkKernel0 n t)
  refine ((integrable_abelFunkKernel0 hn t).const_mul B).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ abelFunkTriangle t
  · have hk0 : 0 ≤ abelFunkKernel0 n t p := abelFunkKernel0_nonneg n t p
    simp only [abelFunkKernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right (hB p.2 ⟨hp.1.le, (hp.2.1.trans hp.2.2).le⟩) hk0
  · simp [abelFunkKernel, abelFunkKernel0_apply, hp]

/-- For $n \ge 3$, $t > 0$, and continuous $\psi : \mathbb{R} \to \mathbb{R}$, integrating
$K_{n, t, \psi}(q, \tau)$ (`MeasureTheory.abelFunkKernel`) with respect to $\tau$ first and then
$q$ gives
$\int_0^t (\int_0^q \psi(\tau)(q^2 - \tau^2)^{(n-4)/2}\,d\tau)\,q(t^2 - q^2)^{n/2 - 2}\,dq$. -/
theorem integral_abelFunkKernel_fst {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht_pos : 0 < t)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ q, ∫ τ, abelFunkKernel n t ψ (q, τ)) =
      ∫ q in (0 : ℝ)..t,
        (∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2)) *
          q * (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2) := by
  have hα : 0 < ((n : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have h1 : (fun q ↦ ∫ τ, abelFunkKernel n t ψ (q, τ)) =
      (Ioo 0 t).indicator (fun q ↦
        (∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2)) *
          q * (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2)) := by
    ext q
    by_cases hq : q ∈ Ioo 0 t
    · let cq := q * (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2)
      have hexp : ((n : ℝ) - 2) / 2 - 1 = ((n : ℝ) - 4) / 2 := by ring
      have hk_int : IntegrableOn (fun τ : ℝ ↦ (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2))
          (Ioo (-q) q) volume :=
        (integrableOn_Ioo_sub_rpow_mul_sub_rpow hα hα (by linarith [hq.1])).congr_fun
          (fun τ hτ ↦ by
            dsimp only
            rw [hexp, ← Real.mul_rpow (by linarith [hτ.2]) (by linarith [hτ.1])]
            congr 1; ring) measurableSet_Ioo
      have hψ_int : Integrable (fun τ : ℝ ↦ ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2))
          (volume.restrict (Ioo 0 q)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hq.1.le).mp
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le hq.1.le).mpr
            (hk_int.mono_set (Ioo_subset_Ioo_left (by linarith [hq.1])))).continuousOn_mul
            hψ.continuousOn)
      have hslice : (fun τ ↦ abelFunkKernel n t ψ (q, τ)) =
          (Ioo 0 q).indicator (fun τ ↦ (ContinuousLinearMap.lsmul ℝ ℝ cq)
            (ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2))) := by
        ext τ
        by_cases hτ : τ ∈ Ioo 0 q
        · have hp : (q, τ) ∈ abelFunkTriangle t := ⟨hτ.1, hτ.2, hq.2⟩
          simp only [abelFunkKernel_apply, hp, hτ, indicator_of_mem,
            ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          dsimp only [cq]; ring
        · have hp : (q, τ) ∉ abelFunkTriangle t := fun h ↦ hτ ⟨h.1, h.2.1⟩
          simp [hp, hτ]
      rw [indicator_of_mem hq, hslice, integral_indicator measurableSet_Ioo,
        (ContinuousLinearMap.lsmul ℝ ℝ cq).integral_comp_comm hψ_int,
        intervalIntegral.integral_of_le hq.1.le, integral_Ioc_eq_integral_Ioo]
      dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, cq]; ring
    · have hslice : (fun τ ↦ abelFunkKernel n t ψ (q, τ)) = fun _ ↦ 0 := by
        ext τ
        have hp : (q, τ) ∉ abelFunkTriangle t := fun h ↦ hq ⟨lt_trans h.1 h.2.1, h.2.2⟩
        simp [hp]
      rw [indicator_of_notMem hq, hslice, integral_zero]
  rw [h1, integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]

/-- For $n \ge 3$, $t > 0$, and continuous $\psi : \mathbb{R} \to \mathbb{R}$, integrating
$K_{n, t, \psi}(q, \tau)$ (`MeasureTheory.abelFunkKernel`) with respect to $q$ first and then
$\tau$ gives
$\frac{\Gamma((n - 2)/2)^2}{2\,\Gamma(n - 2)} \int_0^t \psi(\tau)(t^2 - \tau^2)^{n - 3}\,d\tau$. -/
theorem integral_abelFunkKernel_snd {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht_pos : 0 < t)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ τ, ∫ q, abelFunkKernel n t ψ (q, τ)) =
      Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
        (2 * Real.Gamma ((n : ℝ) - 2)) *
        ∫ τ in (0 : ℝ)..t, ψ τ * (t ^ 2 - τ ^ 2) ^ (n - 3) := by
  let c := Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
    (2 * Real.Gamma ((n : ℝ) - 2))
  have h2 : (fun τ ↦ ∫ q, abelFunkKernel n t ψ (q, τ)) =
      (Ioo 0 t).indicator (fun τ ↦ (ContinuousLinearMap.lsmul ℝ ℝ c)
        (ψ τ * (t ^ 2 - τ ^ 2) ^ (n - 3))) := by
    ext τ
    by_cases hτ : τ ∈ Ioo 0 t
    · have hslice : (fun q ↦ abelFunkKernel n t ψ (q, τ)) =
          (Ioo τ t).indicator (fun q ↦
            ψ τ * (q * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2) *
              (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2))) := by
        ext q
        by_cases hq : q ∈ Ioo τ t
        · have hp : (q, τ) ∈ abelFunkTriangle t := ⟨hτ.1, hq.1, hq.2⟩
          simp only [abelFunkKernel_apply, hp, hq, indicator_of_mem]
        · have hp : (q, τ) ∉ abelFunkTriangle t := fun h ↦ hq ⟨h.2.1, h.2.2⟩
          simp [hp, hq]
      rw [indicator_of_mem hτ, hslice, integral_indicator measurableSet_Ioo,
        integral_const_mul, integral_Ioo_mul_sq_sub_rpow_mul_sub_sq_rpow hn hτ.1.le hτ.2]
      dsimp only [c, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring
    · have hslice : (fun q ↦ abelFunkKernel n t ψ (q, τ)) = fun _ ↦ 0 := by
        ext q
        have hp : (q, τ) ∉ abelFunkTriangle t := fun h ↦ hτ ⟨h.1, lt_trans h.2.1 h.2.2⟩
        simp [hp]
      rw [indicator_of_notMem hτ, hslice, integral_zero]
  have hint_out : Integrable (fun τ : ℝ ↦ ψ τ * (t ^ 2 - τ ^ 2) ^ (n - 3))
      (volume.restrict (Ioo 0 t)) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [h2, integral_indicator measurableSet_Ioo,
    (ContinuousLinearMap.lsmul ℝ ℝ c).integral_comp_comm hint_out,
    intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
  rfl

/-- Fubini reduction of the iterated Abel–Funk kernel on $0 \le \tau \le q \le t$: for $n \ge 3$,
$0 \le t$, and any continuous $\psi : \mathbb{R} \to \mathbb{R}$,
$\int_0^t (\int_0^q \psi(\tau)\,(q^2 - \tau^2)^{(n-4)/2}\,d\tau)\,q (t^2 - q^2)^{n/2 - 2}\,dq =
\frac{\Gamma((n-2)/2)^2}{2\,\Gamma(n-2)} \int_0^t \psi(\tau)\,(t^2 - \tau^2)^{n-3}\,d\tau$. -/
theorem integral_abel_funk_kernel_swap {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ q in (0 : ℝ)..t,
        (∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2)) *
          q * (t ^ 2 - q ^ 2) ^ ((n : ℝ) / 2 - 2)) =
      Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
        (2 * Real.Gamma ((n : ℝ) - 2)) *
        ∫ τ in (0 : ℝ)..t, ψ τ * (t ^ 2 - τ ^ 2) ^ (n - 3) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hK_int := integrable_abelFunkKernel hn t hψ
  rw [← integral_abelFunkKernel_fst hn ht_pos hψ, ← integral_prod _ hK_int,
    integral_prod_symm _ hK_int, integral_abelFunkKernel_snd hn ht_pos hψ]

end AbelFunkTriangleAndFubini

section PolynomialAbelIteratedDeriv

open Filter Set

/-- Binomial derivative identity for $(s + a)^{m + 1}$: for $m \in \mathbb{N}$ and
$s, a \in \mathbb{R}$,
$\sum_{j=0}^{m + 1} \binom{m + 1}{j} (\frac{d}{dx}(x^j)|_{x = s})\,a^{m + 1 - j} =
(m + 1)(s + a)^m$. -/
theorem sum_choose_deriv_pow_mul_pow (m : ℕ) (s a : ℝ) :
    (∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * deriv (fun x : ℝ ↦ x ^ j) s * a ^ (m + 1 - j)) =
      ((m + 1 : ℕ) : ℝ) * (s + a) ^ m := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ (x + a) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (s + a) ^ m) s := by
    simpa using ((hasDerivAt_id s).add_const a).fun_pow (m + 1)
  have heq : (fun x : ℝ ↦ (x + a) ^ (m + 1)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * x ^ j * a ^ (m + 1 - j) := by
    ext x
    rw [add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hd2 : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * x ^ j * a ^ (m + 1 - j))
      (∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * deriv (fun x : ℝ ↦ x ^ j) s * a ^ (m + 1 - j)) s := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hdj : HasDerivAt (fun x : ℝ ↦ x ^ j) (deriv (fun x : ℝ ↦ x ^ j) s) s :=
      (differentiableAt_pow j).hasDerivAt
    exact (hdj.const_mul (Nat.choose (m + 1) j : ℝ)).mul_const (a ^ (m + 1 - j))
  rw [heq] at hd1
  exact hd2.unique hd1

/-- Binomial decomposition of the polynomial-kernel integral
$\int_0^u \psi(\tau)(u^2 - \tau^2)^m\,d\tau$ for continuous $\psi : \mathbb{R} \to \mathbb{R}$ and
$u \in \mathbb{R}$. -/
theorem integral_mul_sq_sub_sq_pow_eq_sum (m : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (u : ℝ) :
    (∫ τ in (0 : ℝ)..u, ψ τ * (u ^ 2 - τ ^ 2) ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * (u ^ 2) ^ j) *
          ∫ τ in (0 : ℝ)..u, ψ τ * (-τ ^ 2) ^ (m - j) := by
  have hcongr : (fun τ : ℝ ↦ ψ τ * (u ^ 2 - τ ^ 2) ^ m) =
      fun τ : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * (u ^ 2) ^ j) * (ψ τ * (-τ ^ 2) ^ (m - j)) := by
    ext τ
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  · exact fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 u

/-- Binomial expansion of the square-variable polynomial convolution
$\int_0^{\sqrt{x}} \psi(\tau)(x - \tau^2)^m\,d\tau$ for $x \ge 0$ and continuous
$\psi : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_mul_sub_sq_pow_eq_sum (m : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (x - τ ^ 2) ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * x ^ j) *
          ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (-τ ^ 2) ^ (m - j) := by
  simpa [Real.sq_sqrt hx] using integral_mul_sq_sub_sq_pow_eq_sum m hψ (Real.sqrt x)

/-- For $m, j \in \mathbb{N}$ with $j \le m + 1$, continuous $\psi : \mathbb{R} \to \mathbb{R}$,
and $s > 0$, the summand
$x \mapsto \binom{m + 1}{j} x^j \int_0^{\sqrt{x}} \psi(\tau)(-\tau^2)^{m + 1 - j}\,d\tau$ has
explicit product-rule derivative at $s$. -/
theorem hasDerivAt_choose_mul_pow_integral (m : ℕ) {j : ℕ} (hj : j ≤ m + 1) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun x : ℝ ↦ ((Nat.choose (m + 1) j : ℝ) * x ^ j) *
        ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (-τ ^ 2) ^ ((m : ℤ) + 1 - j))
      (((Nat.choose (m + 1) j : ℝ) * deriv (fun x : ℝ ↦ x ^ j) s) *
        (∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (-τ ^ 2) ^ ((m : ℤ) + 1 - j)) +
        ((Nat.choose (m + 1) j : ℝ) * s ^ j) *
          (ψ (Real.sqrt s) * (-Real.sqrt s ^ 2) ^ ((m : ℤ) + 1 - j) *
            (1 / (2 * Real.sqrt s)))) s := by
  have hexp : (m : ℤ) + 1 - j = ((m + 1 - j : ℕ) : ℤ) := by omega
  simp_rw [hexp, zpow_natCast]
  have hcont : Continuous (fun τ : ℝ ↦ ψ τ * (-τ ^ 2) ^ (m + 1 - j)) := by fun_prop
  have hd_int : HasDerivAt
      (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, ψ τ * (-τ ^ 2) ^ (m + 1 - j))
      (ψ (Real.sqrt s) * (-Real.sqrt s ^ 2) ^ (m + 1 - j)) (Real.sqrt s) :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hcont.intervalIntegrable 0 (Real.sqrt s))
      (hcont.stronglyMeasurableAtFilter volume (nhds (Real.sqrt s)))
      hcont.continuousAt).hasDerivAt
  have hd_comp := hd_int.comp s (Real.hasDerivAt_sqrt hs.ne')
  have hdj : HasDerivAt (fun x : ℝ ↦ x ^ j) (deriv (fun x : ℝ ↦ x ^ j) s) s :=
    (differentiableAt_pow j).hasDerivAt
  exact (hdj.const_mul (Nat.choose (m + 1) j : ℝ)).mul hd_comp

/-- For $m \in \mathbb{N}$, continuous $\psi : \mathbb{R} \to \mathbb{R}$, and $s > 0$, the
square-variable polynomial convolution
$x \mapsto \int_0^{\sqrt{x}} \psi(\tau)(x - \tau^2)^{m + 1}\,d\tau$ has derivative
$(m + 1) \int_0^{\sqrt{s}} \psi(\tau)(s - \tau^2)^m\,d\tau$ at $s$. -/
theorem hasDerivAt_integral_mul_sub_sq_pow (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (x - τ ^ 2) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ m) s := by
  have hev : (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (x - τ ^ 2) ^ (m + 1)) =ᶠ[nhds s]
      fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 2), ((Nat.choose (m + 1) j : ℝ) * x ^ j) *
        ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (-τ ^ 2) ^ (m + 1 - j) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    exact integral_mul_sub_sq_pow_eq_sum (m + 1) hψ hx.le
  have hd_sum := HasDerivAt.fun_sum fun j (hj : j ∈ Finset.range (m + 2)) ↦ by
    have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : (m : ℤ) + 1 - j = ((m + 1 - j : ℕ) : ℤ) := by omega
    simpa only [hexp, zpow_natCast] using hasDerivAt_choose_mul_pow_integral m hj_le hψ hs
  refine (hd_sum.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hbdry : (∑ j ∈ Finset.range (m + 2),
      ((Nat.choose (m + 1) j : ℝ) * s ^ j) *
        (ψ (Real.sqrt s) * (-Real.sqrt s ^ 2) ^ (m + 1 - j) * (1 / (2 * Real.sqrt s)))) = 0 := by
    rw [Real.sq_sqrt hs.le]
    have hfac : (∑ j ∈ Finset.range (m + 2),
        ((Nat.choose (m + 1) j : ℝ) * s ^ j) *
          (ψ (Real.sqrt s) * (-s) ^ (m + 1 - j) * (1 / (2 * Real.sqrt s)))) =
        (ψ (Real.sqrt s) * (1 / (2 * Real.sqrt s))) *
          ∑ j ∈ Finset.range (m + 2), s ^ j * (-s) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac, ← add_pow, add_neg_cancel, zero_pow (Nat.succ_ne_zero m), mul_zero]
  rw [hbdry, add_zero, ← intervalIntegral.integral_const_mul]
  have hsum_int : (∑ j ∈ Finset.range (m + 2),
      ((Nat.choose (m + 1) j : ℝ) * deriv (fun x : ℝ ↦ x ^ j) s) *
        (∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (-τ ^ 2) ^ (m + 1 - j))) =
      ∫ τ in (0 : ℝ)..Real.sqrt s, ∑ j ∈ Finset.range (m + 2),
        ((Nat.choose (m + 1) j : ℝ) * deriv (fun x : ℝ ↦ x ^ j) s) *
          (ψ τ * (-τ ^ 2) ^ (m + 1 - j)) := by
    rw [intervalIntegral.integral_finsetSum
      (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (Real.sqrt s))]
    exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  rw [hsum_int]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have halg : (∑ j ∈ Finset.range (m + 2),
      ((Nat.choose (m + 1) j : ℝ) * deriv (fun x : ℝ ↦ x ^ j) s) *
        (ψ τ * (-τ ^ 2) ^ (m + 1 - j))) =
      ψ τ * ∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * deriv (fun x : ℝ ↦ x ^ j) s * (-τ ^ 2) ^ (m + 1 - j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [halg, sum_choose_deriv_pow_mul_pow m s (-τ ^ 2), ← sub_eq_add_neg]; ring

/-- For $m \in \mathbb{N}$, continuous $\psi : \mathbb{R} \to \mathbb{R}$, and $s \in (0, 1]$, the
$m$-fold iterated derivative within $(-\infty, 1]$ of
$x \mapsto \int_0^{\sqrt{x}} \psi(\tau)(x - \tau^2)^m\,d\tau$ at $s$ equals
$m! \int_0^{\sqrt{s}} \psi(\tau)\,d\tau$. -/
theorem iteratedDerivWithin_integral_mul_sub_sq_pow (m : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    iteratedDerivWithin m
      (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (x - τ ^ 2) ^ m)
      (Iic 1) s =
      (Nat.factorial m : ℝ) * ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ := by
  induction m generalizing s with
  | zero => simp
  | succ m IH =>
    rw [iteratedDerivWithin_succ']
    have hev : derivWithin
        (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (x - τ ^ 2) ^ (m + 1)) (Iic 1) =ᶠ[
          nhdsWithin s (Iic 1)]
        fun x : ℝ ↦ ((m + 1 : ℕ) : ℝ) *
          ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (x - τ ^ 2) ^ m := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs.1), self_mem_nhdsWithin]
        with x hx_pos hx_le
      exact (hasDerivAt_integral_mul_sub_sq_pow m hψ hx_pos).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Iic 1 x hx_le)
    rw [(hev.iteratedDerivWithin m).self_of_nhdsWithin hs.2,
      iteratedDerivWithin_const_mul_field, IH hs, Nat.factorial_succ]
    push_cast; ring

/-- For $m \in \mathbb{N}$, continuous $\psi : \mathbb{R} \to \mathbb{R}$, and $u \in (0, 1]$,
evaluating the $m$-fold iterated derivative within $(-\infty, 1]$ of
$s \mapsto \int_0^{\sqrt{s}} \psi(\tau)(s - \tau^2)^m\,d\tau$ at $s = u^2$ gives
$m! \int_0^u \psi(\tau)\,d\tau$. -/
theorem iteratedDerivWithin_integral_mul_sub_sq_pow_sq (m : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    iteratedDerivWithin m
      (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt x, ψ τ * (x - τ ^ 2) ^ m)
      (Iic 1) (u ^ 2) =
      (Nat.factorial m : ℝ) * ∫ τ in (0 : ℝ)..u, ψ τ := by
  have hu_sq : u ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hu.1 2, by nlinarith [hu.1, hu.2]⟩
  rw [iteratedDerivWithin_integral_mul_sub_sq_pow m hψ hu_sq, Real.sqrt_sq hu.1.le]

private lemma hasDerivAt_factorial_integral_mul_sub_sq_pow (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    HasDerivAt (fun u : ℝ ↦ (Nat.factorial m : ℝ) * ∫ τ in (0 : ℝ)..u, ψ τ)
      ((Nat.factorial m : ℝ) * ψ 1) 1 :=
  (intervalIntegral.integral_hasStrictDerivAt_right
    (hψ.intervalIntegrable 0 1)
    (hψ.stronglyMeasurableAtFilter volume (nhds 1))
    hψ.continuousAt).hasDerivAt.const_mul (Nat.factorial m : ℝ)

/-- Outer derivative at $u = 1$ within $(-\infty, 1]$ of the $m$-fold square-variable derivative
evaluated at $s = u^2$: for continuous $\psi : \mathbb{R} \to \mathbb{R}$, it equals
$m!\,\psi(1)$. -/
theorem derivWithin_iteratedDerivWithin_integral_mul_sub_sq_pow (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    derivWithin
      (fun u : ℝ ↦ iteratedDerivWithin m
        (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ m)
        (Iic 1) (u ^ 2))
      (Iic 1) 1 = (Nat.factorial m : ℝ) * ψ 1 := by
  have hev : (fun u : ℝ ↦ iteratedDerivWithin m
        (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ m)
        (Iic 1) (u ^ 2)) =ᶠ[nhdsWithin 1 (Iic 1)]
      fun u : ℝ ↦ (Nat.factorial m : ℝ) * ∫ τ in (0 : ℝ)..u, ψ τ := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with u hu_pos hu_le
    exact iteratedDerivWithin_integral_mul_sub_sq_pow_sq m hψ ⟨hu_pos, hu_le⟩
  have hd_within : HasDerivWithinAt
      (fun u : ℝ ↦ iteratedDerivWithin m
        (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ m)
        (Iic 1) (u ^ 2))
      ((Nat.factorial m : ℝ) * ψ 1) (Iic 1) 1 :=
    (hasDerivAt_factorial_integral_mul_sub_sq_pow m hψ).hasDerivWithinAt.congr_of_eventuallyEq
      hev (hev.self_of_nhdsWithin self_mem_Iic)
  exact hd_within.derivWithin (uniqueDiffOn_Iic 1 1 self_mem_Iic)

/-- Outer derivative at $u = 1$ within $[0, 1]$ of the $m$-fold square-variable derivative
evaluated at $s = u^2$: for continuous $\psi : \mathbb{R} \to \mathbb{R}$, it equals
$m!\,\psi(1)$. -/
theorem derivWithin_Icc_iteratedDerivWithin_integral_mul_sub_sq_pow (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    derivWithin
      (fun u : ℝ ↦ iteratedDerivWithin m
        (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ m)
        (Iic 1) (u ^ 2))
      (Icc 0 1) 1 = (Nat.factorial m : ℝ) * ψ 1 := by
  have hev : (fun u : ℝ ↦ iteratedDerivWithin m
        (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ m)
        (Iic 1) (u ^ 2)) =ᶠ[nhdsWithin 1 (Icc 0 1)]
      fun u : ℝ ↦ (Nat.factorial m : ℝ) * ∫ τ in (0 : ℝ)..u, ψ τ := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with u hu_pos hu_mem
    exact iteratedDerivWithin_integral_mul_sub_sq_pow_sq m hψ ⟨hu_pos, hu_mem.2⟩
  have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd_within : HasDerivWithinAt
      (fun u : ℝ ↦ iteratedDerivWithin m
        (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ m)
        (Iic 1) (u ^ 2))
      ((Nat.factorial m : ℝ) * ψ 1) (Icc 0 1) 1 :=
    (hasDerivAt_factorial_integral_mul_sub_sq_pow m hψ).hasDerivWithinAt.congr_of_eventuallyEq
      hev (hev.self_of_nhdsWithin hmem)
  exact hd_within.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 hmem)

/-- Legendre duplication identity for the spherical Funk Beta prefactor: for $n \ge 3$,
$\frac{2\pi^{(n-2)/2}}{\Gamma((n-2)/2)} \cdot \frac{\Gamma((n-2)/2)^2}{2\,\Gamma(n-2)} =
\frac{2\pi^{(n-1)/2}}{\Gamma((n-1)/2)} \cdot \frac{1}{2^{n-2}}$. -/
theorem legendre_duplication_funk_prefactor {n : ℕ} (hn : 3 ≤ n) :
    (2 * Real.pi ^ (((n : ℝ) - 2) / 2) / Real.Gamma (((n : ℝ) - 2) / 2)) *
      (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
        (2 * Real.Gamma ((n : ℝ) - 2))) =
      (2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) - 1) / 2)) /
        (2 : ℝ) ^ (n - 2) := by
  have hn3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hdup := Real.Gamma_mul_Gamma_add_half (((n : ℝ) - 2) / 2)
  have h1 : ((n : ℝ) - 2) / 2 + 1 / 2 = ((n : ℝ) - 1) / 2 := by ring
  have h2 : 2 * (((n : ℝ) - 2) / 2) = (n : ℝ) - 2 := by ring
  have h3 : 1 - ((n : ℝ) - 2) = -(((n - 3 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [h1, h2, h3, Real.rpow_neg two_pos.le, Real.rpow_natCast] at hdup
  have hγ1 : Real.Gamma (((n : ℝ) - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hγ2 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hγ3 : Real.Gamma ((n : ℝ) - 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.pi ^ (((n : ℝ) - 1) / 2) =
      Real.pi ^ (((n : ℝ) - 2) / 2) * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have hpow2 : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
    have hsub : n - 2 = (n - 3) + 1 := by omega
    rw [hsub, pow_succ']
  rw [hpi, hpow2]
  have hpow_ne : (2 : ℝ) ^ (n - 3) ≠ 0 := by positivity
  field_simp [hγ1, hγ2, hγ3, hpow_ne]
  have hdup' : Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) *
      (2 : ℝ) ^ (n - 3) = Real.Gamma ((n : ℝ) - 2) * Real.sqrt Real.pi := by
    calc Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (n - 3) =
        (Real.Gamma ((n : ℝ) - 2) * ((2 : ℝ) ^ (n - 3))⁻¹ * Real.sqrt Real.pi) *
          (2 : ℝ) ^ (n - 3) := by rw [hdup]
      _ = Real.Gamma ((n : ℝ) - 2) * Real.sqrt Real.pi := by field_simp [hpow_ne]
  linear_combination hdup'

/-- At dimension $n = 3$, the unweighted Abel–Funk kernel $k_{0, 3, t}(q, \tau)$
(`MeasureTheory.abelFunkKernel0`) factors as
$\mathbf{1}_{\Delta_t}(q, \tau)\, q\, K_{\mathrm{AB}}(q, \tau)\, K_{\mathrm{AB}}(t, q)$ in terms of
`MeasureTheory.abelFunkTriangle` and `MeasureTheory.abelBetaKernel`. -/
theorem abelFunkKernel0_three (t : ℝ) (p : ℝ × ℝ) :
    abelFunkKernel0 3 t p =
      (abelFunkTriangle t).indicator
        (fun p ↦ p.1 * abelBetaKernel p.1 p.2 * abelBetaKernel t p.1) p := by
  rw [abelFunkKernel0_apply]
  congr 1 with q
  rw [abelBetaKernel_apply, abelBetaKernel_apply]; norm_num

end PolynomialAbelIteratedDeriv

end MeasureTheory
