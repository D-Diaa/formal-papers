module

public import PaperLib.AlgebraicGeometry.Arakelov.ThetaRiemannRoch

import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Minkowski
import Mathlib.Data.ZMod.Basic

/-!
# Tensor-Power Euler Characteristic, Arithmetic Volume, and Hilbert–Samuel Asymptotics

On the compactified arithmetic curve $\overline{\mathrm{Spec}(\mathcal{O}_K)}$ of a number field
$K$ with arithmetic genus $g_K = \frac{1}{2}\log \lvert \Delta_K \rvert$, a rank-one metrized line
bundle corresponds to $D \in \mathrm{Div}_{\mathrm{Ar}}(K)$ and its $m$-th tensor power to
$m \bullet D$. Following Gillet and Soulé (1991), Bost (1996), and van der Geer and Schoof (2000),
this module establishes the exact formula $\widehat{\chi}(m \bullet D) = m\,\widehat{\deg}(D) -
g_K$, positive homogeneity and Lipschitz continuity of $\widehat{\mathrm{vol}}(D) =
\max(\widehat{\deg}(D), 0)$, Kodaira's arithmetic bigness criterion, uniform Gaussian lattice-shell
bounds comparing $h^0_{\mathrm{Ar}}(D)$ and $\log \lvert H^0_{\mathrm{Ar}}(D) \rvert$, analytic
Serre vanishing above degree $2 g_K$, the Hilbert–Samuel limit
$\lim_{m \to \infty} m^{-1}\log \lvert H^0_{\mathrm{Ar}}(m \bullet D) \rvert =
\widehat{\mathrm{vol}}(D)$, and $\mathbb{Q}$ sharpness witnesses.

## Main declarations

- `NumberField.ArakelovDivisor.arakelovEulerChi`, `NumberField.ArakelovDivisor.arakelovEulerChi_eq`,
  `NumberField.ArakelovDivisor.arakelovEulerChi_nsmul`,
  `NumberField.ArakelovDivisor.arakelovEulerChi_zsmul`,
  `NumberField.ArakelovDivisor.tendsto_arakelovEulerChi_nsmul_div`: analytic theta Euler
  characteristic, exact tensor-power formulas, and slope limits.
- `NumberField.ArakelovDivisor.arakelovVol`, `NumberField.ArakelovDivisor.IsArakelovBig`,
  `NumberField.ArakelovDivisor.arakelovVol_nsmul`,
  `NumberField.ArakelovDivisor.arakelovVol_lipschitz_degree`,
  `NumberField.ArakelovDivisor.isArakelovBig_iff_degree_pos`,
  `NumberField.ArakelovDivisor.isArakelovBig_iff_forall_exists_unit_mem_globalSections_nsmul_sub`:
  arithmetic volume, positive homogeneity, Lipschitz continuity, and Kodaira bigness criterion.
- `NumberField.ArakelovDivisor.arakelovEulerShellFactor`,
  `NumberField.ArakelovDivisor.arakelovEulerShellConst`,
  `NumberField.ArakelovDivisor.arakelovEuler_h0_le_log_natCard_add_shellConst`,
  `NumberField.ArakelovDivisor.arakelovEuler_abs_log_natCard_sub_h0_le`,
  `NumberField.ArakelovDivisor.arakelovEuler_h1_le_shellConst_of_two_mul_genus_lt_degree`:
  Gaussian shell constants, discrete-to-theta comparison, and analytic Serre vanishing.
- `NumberField.ArakelovDivisor.tendsto_arakelovVol_h0_nsmul_div`,
  `NumberField.ArakelovDivisor.tendsto_log_natCard_globalSections_nsmul_div`,
  `NumberField.ArakelovDivisor.isArakelovBig_iff_exists_pos_eventually_le_log_natCard_nsmul`,
  `NumberField.ArakelovDivisor.arakelovVol_exists_nonzero_globalSection_not_isArakelovBig_rat`:
  analytic and discrete Hilbert–Samuel volume limits and $\mathbb{Q}$ sharpness witnesses.
-/

@[expose] public section

open Filter IsDedekindDomain NumberField
open scoped Topology nonZeroDivisors

namespace NumberField

namespace ArakelovDivisor

section ArakelovEulerChi

variable {K : Type*} [Field K] [NumberField K]

/-- The analytic Arakelov Euler characteristic $\widehat{\chi}(D) := h^0_{\mathrm{Ar}}(D) -
h^1_{\mathrm{Ar}}(D)$ of $D \in \mathrm{Div}_{\mathrm{Ar}}(K)$. -/
noncomputable def arakelovEulerChi (D : ArakelovDivisor K) : ℝ := D.h0 - D.h1

/-- Definitional unfolding of `D.arakelovEulerChi` as `D.h0 - D.h1`. -/
lemma arakelovEulerChi_def (D : ArakelovDivisor K) : D.arakelovEulerChi = D.h0 - D.h1 := rfl

/-- **Arithmetic Riemann–Roch Formula**: $\widehat{\chi}(D) = \widehat{\deg}(D) - g_K$. -/
theorem arakelovEulerChi_eq (D : ArakelovDivisor K) :
    D.arakelovEulerChi = D.degree - arakelovGenus K :=
  (arakelovEulerChi_def D).trans (h0_sub_h1 D)

/-- Discriminant form $\widehat{\chi}(D) = \widehat{\deg}(D) - \frac{1}{2}\log \lvert \Delta_K
\rvert$. -/
theorem arakelovEulerChi_eq_degree_sub_half_log_discr (D : ArakelovDivisor K) :
    D.arakelovEulerChi = D.degree - (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| :=
  (arakelovEulerChi_def D).trans (h0_sub_h1_eq_degree_sub_half_log_discr D)

/-- At the zero divisor, $\widehat{\chi}(0) = -g_K$. -/
@[simp, grind =] theorem arakelovEulerChi_zero :
    (0 : ArakelovDivisor K).arakelovEulerChi = -arakelovGenus K := by
  rw [arakelovEulerChi_eq, map_zero, zero_sub]

/-- At the canonical divisor, $\widehat{\chi}(K_{\mathrm{Ar}}) = g_K$. -/
@[simp, grind =] theorem arakelovEulerChi_canonicalDivisor :
    (canonicalDivisor K).arakelovEulerChi = arakelovGenus K := by
  rw [arakelovEulerChi_eq, degree_canonicalDivisor_eq_two_mul_arakelovGenus]
  ring

/-- Serre antisymmetry $\widehat{\chi}(K_{\mathrm{Ar}} - D) = -\widehat{\chi}(D)$. -/
@[simp, grind =] theorem arakelovEulerChi_canonicalDivisor_sub (D : ArakelovDivisor K) :
    (canonicalDivisor K - D).arakelovEulerChi = -D.arakelovEulerChi := by
  rw [arakelovEulerChi_def, arakelovEulerChi_def, h1_canonicalDivisor_sub, ← h1_def]
  ring

/-- Symmetric sum identity $\widehat{\chi}(D) + \widehat{\chi}(-D) = -2 g_K$. -/
theorem arakelovEulerChi_add_neg (D : ArakelovDivisor K) :
    D.arakelovEulerChi + (-D).arakelovEulerChi = -2 * arakelovGenus K := by
  rw [arakelovEulerChi_eq, arakelovEulerChi_eq, map_neg]
  ring

/-- Genus cancellation $\widehat{\chi}(D) - \widehat{\chi}(E) = \widehat{\deg}(D) -
\widehat{\deg}(E)$. -/
theorem arakelovEulerChi_sub_arakelovEulerChi (D E : ArakelovDivisor K) :
    D.arakelovEulerChi - E.arakelovEulerChi = D.degree - E.degree := by
  rw [arakelovEulerChi_eq, arakelovEulerChi_eq]
  ring

/-- Monotonicity $D \le E \implies \widehat{\chi}(D) \le \widehat{\chi}(E)$. -/
theorem arakelovEulerChi_mono {D E : ArakelovDivisor K} (h : D ≤ E) :
    D.arakelovEulerChi ≤ E.arakelovEulerChi := by
  rw [arakelovEulerChi_eq, arakelovEulerChi_eq]
  exact sub_le_sub_right (degree_mono h) (arakelovGenus K)

/-- Every principal Arakelov divisor has Euler characteristic $-g_K$. -/
@[simp, grind =] theorem arakelovEulerChi_principalDivisor (g : Kˣ) :
    (principalDivisor g).arakelovEulerChi = -arakelovGenus K := by
  rw [arakelovEulerChi_eq, degree_principalDivisor, zero_sub]

/-- Invariance of $\widehat{\chi}$ under adding a principal Arakelov divisor. -/
@[simp, grind =] theorem arakelovEulerChi_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).arakelovEulerChi = D.arakelovEulerChi := by
  rw [arakelovEulerChi_def, arakelovEulerChi_def, h0_add_principalDivisor, h1_add_principalDivisor]

/-- Invariance of $\widehat{\chi}$ under subtracting a principal Arakelov divisor. -/
@[simp, grind =] theorem arakelovEulerChi_sub_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D - principalDivisor g).arakelovEulerChi = D.arakelovEulerChi := by
  rw [arakelovEulerChi_def, arakelovEulerChi_def, h0_sub_principalDivisor, h1_sub_principalDivisor]

/-- Linearly equivalent Arakelov divisors have equal Euler characteristic. -/
theorem arakelovEulerChi_eq_of_linearlyEquivalent {D E : ArakelovDivisor K}
    (h : D.LinearlyEquivalent E) : D.arakelovEulerChi = E.arakelovEulerChi := by
  rw [arakelovEulerChi_eq, arakelovEulerChi_eq, h.degree_eq]

/-- Strict inequality $\widehat{\chi}(D) < h^0_{\mathrm{Ar}}(D)$ from $h^1_{\mathrm{Ar}}(D) > 0$. -/
theorem arakelovEulerChi_lt_h0 (D : ArakelovDivisor K) : D.arakelovEulerChi < D.h0 := by
  rw [arakelovEulerChi_def]
  linarith [h1_pos D]

/-- Exact $\mathbb{N}$-tensor-power formula $\widehat{\chi}(m \bullet D) = m\,\widehat{\deg}(D) -
g_K$. -/
theorem arakelovEulerChi_nsmul (m : ℕ) (D : ArakelovDivisor K) :
    (m • D).arakelovEulerChi = (m : ℝ) * D.degree - arakelovGenus K := by
  rw [arakelovEulerChi_eq, map_nsmul, nsmul_eq_mul]

/-- Exact $\mathbb{Z}$-tensor-power formula $\widehat{\chi}(m \bullet D) = m\,\widehat{\deg}(D) -
g_K$. -/
theorem arakelovEulerChi_zsmul (m : ℤ) (D : ArakelovDivisor K) :
    (m • D).arakelovEulerChi = (m : ℝ) * D.degree - arakelovGenus K := by
  rw [arakelovEulerChi_eq, map_zsmul, zsmul_eq_mul]

private lemma tendsto_const_div_natCast_atTop (c : ℝ) :
    Tendsto (fun m : ℕ ↦ c / (m : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c

private lemma tendsto_const_div_intCast_atTop (c : ℝ) :
    Tendsto (fun m : ℤ ↦ c / (m : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (tendsto_intCast_atTop_atTop (R := ℝ))).const_mul c

/-- Asymptotic $\mathbb{N}$-tensor-power slope limit $\lim_{m \to \infty} \widehat{\chi}(m \bullet
D) / m = \widehat{\deg}(D)$. -/
theorem tendsto_arakelovEulerChi_nsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ (m • D).arakelovEulerChi / (m : ℝ)) atTop (𝓝 D.degree) := by
  have hlim : Tendsto (fun m : ℕ ↦ D.degree - arakelovGenus K / (m : ℝ)) atTop (𝓝 D.degree) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_natCast_atTop (arakelovGenus K))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  rw [arakelovEulerChi_nsmul, sub_div, mul_div_cancel_left₀ _ hm0]

/-- Asymptotic $\mathbb{Z}$-tensor-power slope limit $\lim_{m \to +\infty} \widehat{\chi}(m \bullet
D) / m = \widehat{\deg}(D)$. -/
theorem tendsto_arakelovEulerChi_zsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℤ ↦ (m • D).arakelovEulerChi / (m : ℝ)) atTop (𝓝 D.degree) := by
  have hlim : Tendsto (fun m : ℤ ↦ D.degree - arakelovGenus K / (m : ℝ)) atTop (𝓝 D.degree) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_intCast_atTop (arakelovGenus K))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℤ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  rw [arakelovEulerChi_zsmul, sub_div, mul_div_cancel_left₀ _ hm0]

end ArakelovEulerChi

section ArakelovVolumeAndBigness

variable {K : Type*} [Field K] [NumberField K]

/-- The arithmetic volume $\widehat{\mathrm{vol}}(D) := \max(\widehat{\deg}(D), 0)$ of $D \in
\mathrm{Div}_{\mathrm{Ar}}(K)$. -/
noncomputable def arakelovVol (D : ArakelovDivisor K) : ℝ := max D.degree 0

/-- Definitional unfolding of `D.arakelovVol` as `max D.degree 0`. -/
lemma arakelovVol_def (D : ArakelovDivisor K) : D.arakelovVol = max D.degree 0 := rfl

/-- An Arakelov divisor $D$ is *Arakelov-big* if $\widehat{\mathrm{vol}}(D) > 0$. -/
def IsArakelovBig (D : ArakelovDivisor K) : Prop := 0 < D.arakelovVol

/-- Definitional unfolding of `D.IsArakelovBig` as `0 < D.arakelovVol`. -/
lemma isArakelovBig_def (D : ArakelovDivisor K) : D.IsArakelovBig = (0 < D.arakelovVol) := rfl

/-- Nonnegativity $\widehat{\mathrm{vol}}(D) \ge 0$. -/
theorem arakelovVol_nonneg (D : ArakelovDivisor K) : 0 ≤ D.arakelovVol := le_max_right D.degree 0

/-- Majorization $\widehat{\deg}(D) \le \widehat{\mathrm{vol}}(D)$. -/
theorem arakelovVol_ge_degree (D : ArakelovDivisor K) : D.degree ≤ D.arakelovVol :=
  le_max_left D.degree 0

/-- The arithmetic volume of $0$ vanishes. -/
@[simp, grind =] theorem arakelovVol_zero : (0 : ArakelovDivisor K).arakelovVol = 0 := by
  rw [arakelovVol_def, map_zero, max_self]

/-- When $\widehat{\deg}(D) \ge 0$, $\widehat{\mathrm{vol}}(D) = \widehat{\deg}(D)$. -/
theorem arakelovVol_eq_degree_of_nonneg {D : ArakelovDivisor K} (h : 0 ≤ D.degree) :
    D.arakelovVol = D.degree := max_eq_left h

/-- Vanishing criterion $\widehat{\mathrm{vol}}(D) = 0 \iff \widehat{\deg}(D) \le 0$. -/
theorem arakelovVol_eq_zero_iff (D : ArakelovDivisor K) : D.arakelovVol = 0 ↔ D.degree ≤ 0 :=
  max_eq_right_iff

/-- Every effective Arakelov divisor satisfies $\widehat{\mathrm{vol}}(D) = \widehat{\deg}(D)$. -/
theorem arakelovVol_of_isEffective {D : ArakelovDivisor K} (h : D.IsEffective) :
    D.arakelovVol = D.degree := by
  refine arakelovVol_eq_degree_of_nonneg ?_
  simpa only [map_zero] using degree_mono ((isEffective_iff_nonneg D).mp h)

/-- Jordan decomposition $\widehat{\mathrm{vol}}(D) - \widehat{\mathrm{vol}}(-D) =
\widehat{\deg}(D)$. -/
theorem arakelovVol_sub_arakelovVol_neg (D : ArakelovDivisor K) :
    D.arakelovVol - (-D).arakelovVol = D.degree := by
  rw [arakelovVol_def, arakelovVol_def, map_neg]
  rcases le_total 0 D.degree with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Modulus decomposition $\widehat{\mathrm{vol}}(D) + \widehat{\mathrm{vol}}(-D) =
\lvert \widehat{\deg}(D) \rvert$. -/
theorem arakelovVol_add_arakelovVol_neg (D : ArakelovDivisor K) :
    D.arakelovVol + (-D).arakelovVol = |D.degree| := by
  rw [arakelovVol_def, arakelovVol_def, map_neg]
  rcases le_total 0 D.degree with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- Monotonicity $D \le E \implies \widehat{\mathrm{vol}}(D) \le \widehat{\mathrm{vol}}(E)$. -/
theorem arakelovVol_mono {D E : ArakelovDivisor K} (h : D ≤ E) : D.arakelovVol ≤ E.arakelovVol :=
  max_le_max_right 0 (degree_mono h)

/-- Subadditivity $\widehat{\mathrm{vol}}(D + E) \le \widehat{\mathrm{vol}}(D) +
\widehat{\mathrm{vol}}(E)$ on rank-one Arakelov divisors. -/
theorem arakelovVol_add_le (D E : ArakelovDivisor K) :
    (D + E).arakelovVol ≤ D.arakelovVol + E.arakelovVol := by
  rw [arakelovVol_def, map_add]
  exact max_le (add_le_add (arakelovVol_ge_degree D) (arakelovVol_ge_degree E))
    (add_nonneg (arakelovVol_nonneg D) (arakelovVol_nonneg E))

/-- Exact $\mathbb{N}$-homogeneity $\widehat{\mathrm{vol}}(m \bullet D) =
m\,\widehat{\mathrm{vol}}(D)$. -/
theorem arakelovVol_nsmul (m : ℕ) (D : ArakelovDivisor K) :
    (m • D).arakelovVol = (m : ℝ) * D.arakelovVol := by
  rw [arakelovVol_def, arakelovVol_def, map_nsmul, nsmul_eq_mul,
    mul_max_of_nonneg D.degree 0 (Nat.cast_nonneg m), mul_zero]

/-- Exact nonnegative $\mathbb{Z}$-homogeneity $\widehat{\mathrm{vol}}(m \bullet D) =
m\,\widehat{\mathrm{vol}}(D)$ for $m \ge 0$. -/
theorem arakelovVol_zsmul_of_nonneg {m : ℤ} (hm : 0 ≤ m) (D : ArakelovDivisor K) :
    (m • D).arakelovVol = (m : ℝ) * D.arakelovVol := by
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [arakelovVol_def, arakelovVol_def, map_zsmul, zsmul_eq_mul,
    mul_max_of_nonneg D.degree 0 hmR, mul_zero]

/-- Positive real homogeneity along archimedean weight scalings ($c \ge 0$). -/
theorem arakelovVol_ofInfinite_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (φ : InfinitePlace K → ℝ) :
    (ofInfinite fun w ↦ c * φ w).arakelovVol = c * (ofInfinite φ).arakelovVol := by
  have hdeg : (ofInfinite fun w ↦ c * φ w).degree = c * (ofInfinite φ).degree := by
    rw [degree_ofInfinite, degree_ofInfinite, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [arakelovVol_def, arakelovVol_def, hdeg, mul_max_of_nonneg _ 0 hc, mul_zero]

/-- $1$-Lipschitz continuity $\lvert \widehat{\mathrm{vol}}(D) - \widehat{\mathrm{vol}}(E) \rvert
\le \lvert \widehat{\deg}(D) - \widehat{\deg}(E) \rvert$. -/
theorem arakelovVol_lipschitz_degree (D E : ArakelovDivisor K) :
    |D.arakelovVol - E.arakelovVol| ≤ |D.degree - E.degree| := by
  rw [arakelovVol_def, arakelovVol_def, abs_le]
  have ha : max D.degree 0 ≤ max E.degree 0 + |D.degree - E.degree| :=
    max_le (by linarith [le_max_left E.degree 0, le_abs_self (D.degree - E.degree)])
      (add_nonneg (le_max_right _ _) (abs_nonneg _))
  have hb : max E.degree 0 ≤ max D.degree 0 + |D.degree - E.degree| :=
    max_le (by linarith [le_max_left D.degree 0, neg_le_abs (D.degree - E.degree)])
      (add_nonneg (le_max_right _ _) (abs_nonneg _))
  exact ⟨by linarith, by linarith⟩

/-- Continuity of $\widehat{\mathrm{vol}} : \mathrm{Div}_{\mathrm{Ar}}(K) \to \mathbb{R}$. -/
theorem arakelovVol_continuous : Continuous (arakelovVol (K := K)) := by
  rw [show (arakelovVol (K := K) : ArakelovDivisor K → ℝ) = fun D ↦ max D.degree 0 from rfl]
  exact continuous_degree.max continuous_const

/-- Every principal Arakelov divisor has arithmetic volume zero. -/
@[simp, grind =] theorem arakelovVol_principalDivisor (g : Kˣ) :
    (principalDivisor g).arakelovVol = 0 := by
  rw [arakelovVol_def, degree_principalDivisor, max_self]

/-- Invariance of $\widehat{\mathrm{vol}}$ under adding a principal Arakelov divisor. -/
@[simp, grind =] theorem arakelovVol_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).arakelovVol = D.arakelovVol := by
  rw [arakelovVol_def, arakelovVol_def, map_add, degree_principalDivisor, add_zero]

/-- Invariance of $\widehat{\mathrm{vol}}$ under subtracting a principal Arakelov divisor. -/
@[simp, grind =] theorem arakelovVol_sub_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D - principalDivisor g).arakelovVol = D.arakelovVol := by
  rw [arakelovVol_def, arakelovVol_def, map_sub, degree_principalDivisor, sub_zero]

/-- Linearly equivalent Arakelov divisors have equal arithmetic volume. -/
theorem arakelovVol_eq_of_linearlyEquivalent {D E : ArakelovDivisor K}
    (h : D.LinearlyEquivalent E) : D.arakelovVol = E.arakelovVol :=
  congrArg (fun t ↦ max t 0) h.degree_eq

/-- Canonical arithmetic volume $\widehat{\mathrm{vol}}(K_{\mathrm{Ar}}) = 2 g_K$. -/
theorem arakelovVol_canonicalDivisor : (canonicalDivisor K).arakelovVol = 2 * arakelovGenus K :=
  (arakelovVol_of_isEffective isEffective_canonicalDivisor).trans
    degree_canonicalDivisor_eq_two_mul_arakelovGenus

/-- Degree criterion: $D$ is Arakelov-big iff $\widehat{\deg}(D) > 0$. -/
theorem isArakelovBig_iff_degree_pos (D : ArakelovDivisor K) : D.IsArakelovBig ↔ 0 < D.degree := by
  rw [isArakelovBig_def, arakelovVol_def, lt_max_iff]
  exact ⟨fun h ↦ h.resolve_right (lt_irrefl 0), Or.inl⟩

/-- The zero Arakelov divisor is not Arakelov-big. -/
@[simp] theorem not_isArakelovBig_zero : ¬ (0 : ArakelovDivisor K).IsArakelovBig :=
  fun h ↦ lt_irrefl (0 : ℝ) (map_zero (degree (K := K)) ▸ (isArakelovBig_iff_degree_pos 0).mp h)

/-- No principal Arakelov divisor is Arakelov-big. -/
@[simp] theorem not_isArakelovBig_principalDivisor (g : Kˣ) :
    ¬ (principalDivisor g).IsArakelovBig :=
  fun h ↦ lt_irrefl (0 : ℝ)
    (degree_principalDivisor g ▸ (isArakelovBig_iff_degree_pos (principalDivisor g)).mp h)

/-- Invariance of `IsArakelovBig` under adding a principal Arakelov divisor. -/
@[simp] theorem isArakelovBig_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).IsArakelovBig ↔ D.IsArakelovBig :=
  Iff.of_eq (congrArg (0 < ·) (arakelovVol_add_principalDivisor D g))

/-- Invariance of `IsArakelovBig` under subtracting a principal Arakelov divisor. -/
@[simp] theorem isArakelovBig_sub_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D - principalDivisor g).IsArakelovBig ↔ D.IsArakelovBig :=
  Iff.of_eq (congrArg (0 < ·) (arakelovVol_sub_principalDivisor D g))

/-- Linearly equivalent Arakelov divisors are simultaneously Arakelov-big or not. -/
theorem isArakelovBig_iff_of_linearlyEquivalent {D E : ArakelovDivisor K}
    (h : D.LinearlyEquivalent E) : D.IsArakelovBig ↔ E.IsArakelovBig :=
  Iff.of_eq (congrArg (0 < ·) (arakelovVol_eq_of_linearlyEquivalent h))

/-- Positive $\mathbb{N}$-scaling invariance of `IsArakelovBig` ($m \ne 0$). -/
theorem isArakelovBig_nsmul_iff {m : ℕ} (hm : m ≠ 0) (D : ArakelovDivisor K) :
    (m • D).IsArakelovBig ↔ D.IsArakelovBig := by
  rw [isArakelovBig_def, isArakelovBig_def, arakelovVol_nsmul]
  exact mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))

/-- Monotonicity of `IsArakelovBig` along the divisor order. -/
theorem isArakelovBig_mono {D E : ArakelovDivisor K} (h : D ≤ E) (hD : D.IsArakelovBig) :
    E.IsArakelovBig :=
  lt_of_lt_of_le hD (arakelovVol_mono h)

/-- Constant positive archimedean divisors $(0, w \mapsto c)$ ($c > 0$) are Arakelov-big. -/
theorem isArakelovBig_ofInfinite_of_pos {c : ℝ} (hc : 0 < c) :
    (ofInfinite (fun _ : InfinitePlace K ↦ c)).IsArakelovBig := by
  rw [isArakelovBig_iff_degree_pos, degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq]
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) hc

/-- For $[K : \mathbb{Q}] > 1$, the canonical Arakelov divisor $K_{\mathrm{Ar}}$ is Arakelov-big. -/
theorem isArakelovBig_canonicalDivisor_of_one_lt_finrank (h : 1 < Module.finrank ℚ K) :
    (canonicalDivisor K).IsArakelovBig := by
  rw [isArakelovBig_def, arakelovVol_canonicalDivisor]
  exact mul_pos zero_lt_two (arakelovGenus_pos_of_one_lt_finrank h)

/-- Eventual linear-equivalence effectivity of tensor powers of an Arakelov-big divisor. -/
theorem isArakelovBig_eventually_exists_isEffective_nsmul_add_principalDivisor
    {D : ArakelovDivisor K} (hD : D.IsArakelovBig) :
    ∀ᶠ m : ℕ in atTop, ∃ f : Kˣ, (m • D + principalDivisor f).IsEffective := by
  have hdeg : 0 < D.degree := (isArakelovBig_iff_degree_pos D).mp hD
  set M : ℝ := (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
    (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi)
  let N : ℕ := ⌊max 0 (M / D.degree)⌋₊ + 1
  filter_upwards [eventually_ge_atTop N] with m hm
  have hlt : M / D.degree < (m : ℝ) := by
    have hfl : max 0 (M / D.degree) < (N : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max 0 (M / D.degree))
    exact ((le_max_right 0 (M / D.degree)).trans_lt hfl).trans_le (Nat.cast_le.mpr hm)
  have hM_le : M ≤ (m • D).degree := by
    rw [map_nsmul, nsmul_eq_mul]
    exact ((div_lt_iff₀ hdeg).mp hlt).le
  obtain ⟨f, hf⟩ := exists_isEffective_principalDivisor_add_of_le_degree hM_le
  exact ⟨f, by rwa [add_comm]⟩

/-- **Kodaira's Arithmetic Bigness Criterion**: $D$ is Arakelov-big iff for every perturbation $A$,
some positive multiple $m \bullet D$ ($m \ge 1$) admits $f \in K^\times$ in
$H^0_{\mathrm{Ar}}(m \bullet D - A)$. -/
theorem isArakelovBig_iff_forall_exists_unit_mem_globalSections_nsmul_sub (D : ArakelovDivisor K) :
    D.IsArakelovBig ↔
      ∀ A : ArakelovDivisor K, ∃ m : ℕ, 1 ≤ m ∧ ∃ f : Kˣ, (f : K) ∈ (m • D - A).globalSections := by
  rw [isArakelovBig_iff_degree_pos]
  constructor
  · intro hdeg A
    set B : ℝ := (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) + A.degree with hB_def
    let m : ℕ := ⌊max 0 (B / D.degree)⌋₊ + 1
    have hB_lt : B / D.degree < (m : ℝ) := by
      have hfl : max 0 (B / D.degree) < (m : ℝ) := by
        simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max 0 (B / D.degree))
      exact (le_max_right 0 (B / D.degree)).trans_lt hfl
    have hmul : B ≤ (m : ℝ) * D.degree := ((div_lt_iff₀ hdeg).mp hB_lt).le
    have hthresh : (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
        (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ (m • D - A).degree := by
      rw [map_sub, map_nsmul, nsmul_eq_mul]
      linarith [hB_def]
    exact ⟨m, Nat.le_add_left 1 _, exists_unit_mem_globalSections_of_le_degree hthresh⟩
  · intro h
    let A : ArakelovDivisor K := ofInfinite fun _ ↦ 1
    obtain ⟨m, hm1, f, hf⟩ := h A
    have hdeg_nn : 0 ≤ (principalDivisor f + (m • D - A)).degree := by
      simpa only [map_zero] using degree_mono ((coe_mem_globalSections_iff (m • D - A) f).mp hf)
    have hA_deg : A.degree = (Module.finrank ℚ K : ℝ) := by
      rw [degree_ofInfinite]
      simp only [mul_one, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    rw [map_add, degree_principalDivisor, zero_add, map_sub, map_nsmul, nsmul_eq_mul,
      hA_deg] at hdeg_nn
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hm1)).mp (by linarith)

end ArakelovVolumeAndBigness

section ShellConstants

private lemma summable_shellTerm (d : ℕ) :
    Summable fun k : ℕ ↦ ((2 * (k + 1) : ℕ) : ℝ) ^ d * Real.exp (-Real.pi * (k : ℝ)) := by
  have hr_norm : ‖Real.exp (-Real.pi)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr Real.pi_pos
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ d * (Real.exp (-Real.pi)) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one d hr_norm
  have hshift := (summable_nat_add_iff
    (f := fun n : ℕ ↦ (n : ℝ) ^ d * (Real.exp (-Real.pi)) ^ n) 1).mpr hgeom
  refine (hshift.mul_left ((2 : ℝ) ^ d * Real.exp Real.pi)).congr fun k ↦ ?_
  have hexp : Real.exp Real.pi * (Real.exp (-Real.pi)) ^ (k + 1) =
      Real.exp (-Real.pi * (k : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hbase : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) := by norm_cast
  calc (2 : ℝ) ^ d * Real.exp Real.pi * (((k + 1 : ℕ) : ℝ) ^ d * (Real.exp (-Real.pi)) ^ (k + 1))
      = ((2 : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ d) *
          (Real.exp Real.pi * (Real.exp (-Real.pi)) ^ (k + 1)) := by ring
    _ = ((2 * (k + 1) : ℕ) : ℝ) ^ d * Real.exp (-Real.pi * (k : ℝ)) := by
        rw [← mul_pow, hbase, hexp]

variable (K : Type*) [Field K] [NumberField K]

/-- Dimension-dependent Gaussian lattice-shell series
$S_K := \sum_{k=0}^\infty \bigl(2(k + 1)\bigr)^{[K : \mathbb{Q}]} \exp(-\pi k) > 1$. -/
noncomputable def arakelovEulerShellFactor : ℝ :=
  ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * Real.exp (-Real.pi * (k : ℝ))

/-- Definitional series formula for `arakelovEulerShellFactor K`. -/
lemma arakelovEulerShellFactor_def :
    arakelovEulerShellFactor K =
      ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * Real.exp (-Real.pi * (k : ℝ)) :=
  rfl

/-- Dimension-dependent logarithmic shell constant $C_K := \log S_K > 0$. -/
noncomputable def arakelovEulerShellConst : ℝ := Real.log (arakelovEulerShellFactor K)

/-- Definitional formula `arakelovEulerShellConst K = Real.log (arakelovEulerShellFactor K)`. -/
lemma arakelovEulerShellConst_def :
    arakelovEulerShellConst K = Real.log (arakelovEulerShellFactor K) := rfl

/-- Strict lower bound $1 < S_K$. -/
theorem arakelovEulerShellFactor_gt_one : 1 < arakelovEulerShellFactor K := by
  have hle := (summable_shellTerm (Module.finrank ℚ K)).sum_le_tsum ({0} : Finset ℕ)
    fun _ _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)
  rw [Finset.sum_singleton] at hle
  simp only [zero_add, mul_one, Nat.cast_ofNat, CharP.cast_eq_zero, mul_zero,
    Real.exp_zero] at hle
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Module.finrank_pos (R := ℚ) (M := K))
  linarith [arakelovEulerShellFactor_def K]

/-- Strict positivity $0 < S_K$. -/
theorem arakelovEulerShellFactor_pos : 0 < arakelovEulerShellFactor K :=
  zero_lt_one.trans (arakelovEulerShellFactor_gt_one K)

/-- Strict positivity $0 < C_K$. -/
theorem arakelovEulerShellConst_pos : 0 < arakelovEulerShellConst K :=
  Real.log_pos (arakelovEulerShellFactor_gt_one K)

end ShellConstants

section GaussianLatticeShellComparison

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def maxArchNorm (D : ArakelovDivisor K) (f : K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ D.archNormAt w f

private noncomputable def shellIndex (D : ArakelovDivisor K) (f : K) : ℕ :=
  ⌊maxArchNorm D f⌋₊

private lemma shellIndex_le_globalNormSq (D : ArakelovDivisor K) (f : K) :
    (shellIndex D f : ℝ) ≤ D.globalNormSq f := by
  obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun w : InfinitePlace K ↦ D.archNormAt w f
  have hfl : (shellIndex D f : ℝ) ≤ D.archNormAt w₀ f := by
    rw [shellIndex, show maxArchNorm D f = D.archNormAt w₀ f from hw₀]
    exact Nat.floor_le (archNormAt_nonneg D w₀ f)
  have hsq : (shellIndex D f : ℝ) ^ 2 ≤ D.archNormAt w₀ f ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
  have hmult : (1 : ℝ) ≤ (w₀.mult : ℝ) := by exact_mod_cast InfinitePlace.mult_pos (w := w₀)
  have hsingle : (w₀.mult : ℝ) * D.archNormAt w₀ f ^ 2 ≤ D.globalNormSq f := by
    rw [globalNormSq_def]
    exact Finset.single_le_sum
      (f := fun w : InfinitePlace K ↦ (w.mult : ℝ) * D.archNormAt w f ^ 2)
      (fun w _ ↦ mul_nonneg (Nat.cast_nonneg w.mult) (sq_nonneg _)) (Finset.mem_univ w₀)
  have hk_sq : (shellIndex D f : ℝ) ≤ (shellIndex D f : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.le_mul_self (shellIndex D f)
  calc (shellIndex D f : ℝ) ≤ (shellIndex D f : ℝ) ^ 2 := hk_sq
    _ ≤ 1 * D.archNormAt w₀ f ^ 2 := by
        rw [one_mul]
        exact hsq
    _ ≤ (w₀.mult : ℝ) * D.archNormAt w₀ f ^ 2 := mul_le_mul_of_nonneg_right hmult (sq_nonneg _)
    _ ≤ D.globalNormSq f := hsingle

private lemma archNormAt_le_of_shellIndex_eq (D : ArakelovDivisor K) {f : K} {k : ℕ}
    (hk : shellIndex D f = k) (w : InfinitePlace K) :
    D.archNormAt w f ≤ (k : ℝ) + 1 := by
  have hsup : D.archNormAt w f ≤ maxArchNorm D f :=
    Finset.le_sup' (fun v : InfinitePlace K ↦ D.archNormAt v f) (Finset.mem_univ w)
  have hlt : maxArchNorm D f < (k : ℝ) + 1 := by
    rw [← hk]
    exact Nat.lt_floor_add_one (maxArchNorm D f)
  exact hsup.trans hlt.le

private lemma card_filter_shellIndex_le (D : ArakelovDivisor K)
    (s : Finset (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)) (k : ℕ) :
    (s.filter fun x ↦ shellIndex D x.1 = k).card ≤
      (2 * (k + 1)) ^ Module.finrank ℚ K * Nat.card D.globalSections := by
  classical
  let I : FractionalIdeal (𝓞 K)⁰ K := (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)
  let M : Submodule (𝓞 K) K := (I : Submodule (𝓞 K) K)
  let toM : I → M := fun x ↦ ⟨x.1, x.2⟩
  let φ : M →ₗ[ℤ] K := M.subtype.restrictScalars ℤ
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℤ I) ℤ M :=
    NumberField.fractionalIdealBasis K I
  let ι := Module.Free.ChooseBasisIndex ℤ I
  have hcard_ι : Fintype.card ι = Module.finrank ℚ K :=
    (Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal K D.fractionalIdeal)).symm
  set a : ℕ := 2 * (k + 1)
  have ha_pos : 0 < a := by omega
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have ha_K : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  let res : I → (ι → ZMod a) := fun x i ↦ (b.repr (toM x) i : ZMod a)
  let sk : Finset I := s.filter fun x ↦ shellIndex D x.1 = k
  let sG : Finset K := D.finite_globalSections.toFinset
  have hfiber : ∀ r ∈ sk.image res, (sk.filter fun x ↦ res x = r).card ≤ sG.card := by
    intro r _
    rcases (sk.filter fun x ↦ res x = r).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    obtain ⟨hx₀_sk, hx₀_r⟩ := Finset.mem_filter.mp hx₀
    have hx₀_k : shellIndex D x₀.1 = k := (Finset.mem_filter.mp hx₀_sk).2
    refine Finset.card_le_card_of_injOn (fun x : I ↦ (a : K)⁻¹ * (x.1 - x₀.1))
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h12 ↦ ?_)
    · obtain ⟨hx_sk, hx_r⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hx_k : shellIndex D x.1 = k := (Finset.mem_filter.mp hx_sk).2
      have hdvd : ∀ i : ι, (a : ℤ) ∣ b.repr (toM x - toM x₀) i := fun i ↦ by
        have hmod : ((b.repr (toM x) i : ℤ) : ZMod a) = ((b.repr (toM x₀) i : ℤ) : ZMod a) :=
          congrFun (hx_r.trans hx₀_r.symm) i
        rw [ZMod.intCast_eq_intCast_iff] at hmod
        simpa only [map_sub, Finsupp.coe_sub, Pi.sub_apply] using hmod.symm.dvd
      choose q hq using hdvd
      let z : M := b.repr.symm (Finsupp.equivFunOnFinite.symm q)
      have haz : (a : ℤ) • z = toM x - toM x₀ := by
        apply b.repr.injective
        ext i
        rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          LinearEquiv.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm]
        exact (hq i).symm
      have hazK : (a : K) * z.1 = x.1 - x₀.1 := by
        have hval : φ ((a : ℤ) • z) = φ (toM x - toM x₀) := congrArg φ haz
        simpa only [φ, toM, map_zsmul, map_sub, LinearMap.coe_restrictScalars,
          Submodule.coe_subtype, zsmul_eq_mul, Int.cast_natCast] using hval
      have hz_eq : (a : K)⁻¹ * (x.1 - x₀.1) = z.1 := by
        rw [← hazK, inv_mul_cancel_left₀ ha_K]
      dsimp only
      rw [Finset.mem_coe, D.finite_globalSections.mem_toFinset, hz_eq, mem_globalSections]
      refine ⟨z.2, fun w ↦ ?_⟩
      have hwa : w (a : K) = (a : ℝ) := by
        rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have htri : w (x.1 - x₀.1) ≤ w x.1 + w x₀.1 := by
        simpa only [← InfinitePlace.norm_embedding_eq, map_sub] using
          norm_sub_le (w.embedding x.1) (w.embedding x₀.1)
      have hmul_arch : (a : ℝ) * D.archNormAt w z.1 ≤
          D.archNormAt w x.1 + D.archNormAt w x₀.1 := by
        calc (a : ℝ) * D.archNormAt w z.1
            = (w (a : K) * w z.1) * Real.exp (-D.infPart w) := by
                rw [archNormAt_def, hwa, mul_assoc]
          _ = w (x.1 - x₀.1) * Real.exp (-D.infPart w) := by rw [← map_mul, hazK]
          _ ≤ (w x.1 + w x₀.1) * Real.exp (-D.infPart w) :=
                mul_le_mul_of_nonneg_right htri (Real.exp_nonneg _)
          _ = D.archNormAt w x.1 + D.archNormAt w x₀.1 := by
                rw [add_mul, archNormAt_def, archNormAt_def]
      have hsum_le : D.archNormAt w x.1 + D.archNormAt w x₀.1 ≤ (a : ℝ) := by
        have ha_eq : (a : ℝ) = 2 * ((k : ℝ) + 1) := by
          simp only [a, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        linarith [archNormAt_le_of_shellIndex_eq D hx_k w,
          archNormAt_le_of_shellIndex_eq D hx₀_k w, ha_eq]
      exact le_of_mul_le_mul_left ((hmul_arch.trans hsum_le).trans_eq (mul_one (a : ℝ)).symm)
        ha_real
    · have hmul_eq : x₁.1 - x₀.1 = x₂.1 - x₀.1 :=
        mul_left_cancel₀ (inv_ne_zero ha_K) h12
      exact Subtype.ext (sub_left_inj.mp hmul_eq)
  have himg_le : (sk.image res).card ≤ a ^ Module.finrank ℚ K := by
    have : NeZero a := ⟨ha_pos.ne'⟩
    calc (sk.image res).card ≤ Fintype.card (ι → ZMod a) := Finset.card_le_univ _
      _ = a ^ Fintype.card ι := by simp [ZMod.card]
      _ = a ^ Module.finrank ℚ K := by rw [hcard_ι]
  rw [natCard_globalSections_eq_card_toFinset]
  calc sk.card ≤ sG.card * (sk.image res).card := Finset.card_le_mul_card_image sk sG.card hfiber
    _ ≤ sG.card * a ^ Module.finrank ℚ K := Nat.mul_le_mul_left _ himg_le
    _ = a ^ Module.finrank ℚ K * sG.card := Nat.mul_comm _ _

/-- **Gaussian Lattice-Shell Upper Bound**: $k^0(D) \le S_K \cdot \lvert H^0_{\mathrm{Ar}}(D)
\rvert$. -/
theorem arakelovEuler_thetaCount_le_shellFactor_mul_natCard (D : ArakelovDivisor K) :
    D.thetaCount ≤ arakelovEulerShellFactor K * (Nat.card D.globalSections : ℝ) := by
  classical
  rw [thetaCount_def]
  refine (summable_exp_neg_pi_globalNormSq D).tsum_le_of_sum_le fun s ↦ ?_
  let idx (x : (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)) : ℕ := shellIndex D x.1
  let t : Finset ℕ := s.image idx
  have hmaps : ∀ x ∈ s, idx x ∈ t := fun _ hx ↦ Finset.mem_image_of_mem idx hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ t,
      (∑ x ∈ s with idx x = k, Real.exp (-Real.pi * D.globalNormSq (x : K))) ≤
        (((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * Real.exp (-Real.pi * (k : ℝ))) *
          (Nat.card D.globalSections : ℝ) := by
    intro k _
    have hterm : ∀ x ∈ s.filter (fun x ↦ idx x = k),
        Real.exp (-Real.pi * D.globalNormSq (x : K)) ≤ Real.exp (-Real.pi * (k : ℝ)) := by
      intro x hx
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr Real.pi_pos.le))
      rw [← (Finset.mem_filter.mp hx).2]
      exact shellIndex_le_globalNormSq D x.1
    have hcard : ((s.filter fun x ↦ idx x = k).card : ℝ) ≤
        ((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * (Nat.card D.globalSections : ℝ) := by
      exact_mod_cast card_filter_shellIndex_le D s k
    calc (∑ x ∈ s with idx x = k, Real.exp (-Real.pi * D.globalNormSq (x : K)))
        ≤ ∑ _x ∈ s.filter (fun x ↦ idx x = k), Real.exp (-Real.pi * (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((s.filter fun x ↦ idx x = k).card : ℝ) * Real.exp (-Real.pi * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * (Nat.card D.globalSections : ℝ)) *
            Real.exp (-Real.pi * (k : ℝ)) := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = (((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * Real.exp (-Real.pi * (k : ℝ))) *
            (Nat.card D.globalSections : ℝ) := by ring
  calc (∑ k ∈ t,
          ∑ x ∈ s with idx x = k, Real.exp (-Real.pi * D.globalNormSq (x : K)))
      ≤ ∑ k ∈ t,
          (((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * Real.exp (-Real.pi * (k : ℝ))) *
            (Nat.card D.globalSections : ℝ) := Finset.sum_le_sum hfiber
    _ = (∑ k ∈ t,
          ((2 * (k + 1) : ℕ) : ℝ) ^ Module.finrank ℚ K * Real.exp (-Real.pi * (k : ℝ))) *
          (Nat.card D.globalSections : ℝ) := by rw [← Finset.sum_mul]
    _ ≤ arakelovEulerShellFactor K * (Nat.card D.globalSections : ℝ) :=
        mul_le_mul_of_nonneg_right
          ((summable_shellTerm (Module.finrank ℚ K)).sum_le_tsum t
            fun _ _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _))
          (Nat.cast_nonneg _)

/-- **Logarithmic Discrete Section Lower Bound**: $h^0_{\mathrm{Ar}}(D) \le
\log \lvert H^0_{\mathrm{Ar}}(D) \rvert + C_K$. -/
theorem arakelovEuler_h0_le_log_natCard_add_shellConst (D : ArakelovDivisor K) :
    D.h0 ≤ Real.log (Nat.card D.globalSections) + arakelovEulerShellConst K := by
  have hS_pos : 0 < arakelovEulerShellFactor K := arakelovEulerShellFactor_pos K
  have hcard_pos : (0 : ℝ) < (Nat.card D.globalSections : ℝ) := by
    exact_mod_cast one_le_natCard_globalSections D
  have hlog := Real.log_le_log (thetaCount_pos D)
    (arakelovEuler_thetaCount_le_shellFactor_mul_natCard D)
  rw [← h0_def, Real.log_mul hS_pos.ne' hcard_pos.ne', ← arakelovEulerShellConst_def,
    add_comm] at hlog
  exact hlog

/-- **Uniform Analytic–Discrete Global Section Comparison**:
$\bigl\lvert \log \lvert H^0_{\mathrm{Ar}}(D) \rvert - h^0_{\mathrm{Ar}}(D) \bigr\rvert \le
\max(C_K, \pi [K : \mathbb{Q}])$. -/
theorem arakelovEuler_abs_log_natCard_sub_h0_le (D : ArakelovDivisor K) :
    |Real.log (Nat.card D.globalSections) - D.h0| ≤
      max (arakelovEulerShellConst K) (Real.pi * (Module.finrank ℚ K : ℝ)) := by
  rw [abs_le]
  have hmaxL := le_max_left (arakelovEulerShellConst K) (Real.pi * (Module.finrank ℚ K : ℝ))
  have hmaxR := le_max_right (arakelovEulerShellConst K) (Real.pi * (Module.finrank ℚ K : ℝ))
  exact ⟨by linarith [arakelovEuler_h0_le_log_natCard_add_shellConst D],
    by linarith [log_natCard_globalSections_sub_pi_finrank_le_h0 D]⟩

/-- **Analytic Serre Vanishing Bound**: $\widehat{\deg}(D) > 2 g_K \implies
h^1_{\mathrm{Ar}}(D) \le C_K$. -/
theorem arakelovEuler_h1_le_shellConst_of_two_mul_genus_lt_degree {D : ArakelovDivisor K}
    (hdeg : 2 * arakelovGenus K < D.degree) : D.h1 ≤ arakelovEulerShellConst K := by
  have hneg : (canonicalDivisor K - D).degree < 0 := by
    rw [map_sub, degree_canonicalDivisor_eq_two_mul_arakelovGenus]
    linarith
  have hcard : Nat.card (canonicalDivisor K - D).globalSections = 1 := by
    rw [globalSections_eq_singleton_zero_of_degree_neg hneg, Nat.card_coe_set_eq,
      Set.ncard_singleton]
  have hbound := arakelovEuler_h0_le_log_natCard_add_shellConst (canonicalDivisor K - D)
  rwa [← h1_def, hcard, Nat.cast_one, Real.log_one, zero_add] at hbound

/-- Above canonical degree $2 g_K$, $\lvert h^0_{\mathrm{Ar}}(D) - \widehat{\chi}(D) \rvert \le
C_K$. -/
theorem arakelovEuler_abs_h0_sub_chi_le_of_two_mul_genus_lt_degree {D : ArakelovDivisor K}
    (hdeg : 2 * arakelovGenus K < D.degree) :
    |D.h0 - D.arakelovEulerChi| ≤ arakelovEulerShellConst K := by
  rw [show D.h0 - D.arakelovEulerChi = D.h1 by linarith [arakelovEulerChi_def D],
    abs_of_pos (h1_pos D)]
  exact arakelovEuler_h1_le_shellConst_of_two_mul_genus_lt_degree hdeg

end GaussianLatticeShellComparison

section HilbertSamuelAsymptotic

variable {K : Type*} [Field K] [NumberField K]

/-- For $u \in K^\times$, $u \in H^0_{\mathrm{Ar}}(0) \iff u$ has finite multiplicative order. -/
theorem arakelovVol_mem_globalSections_zero_iff_isOfFinOrder (u : Kˣ) :
    (u : K) ∈ (0 : ArakelovDivisor K).globalSections ↔ IsOfFinOrder u := by
  rw [coe_mem_globalSections_iff, add_zero, ← principalDivisor_eq_zero_iff]
  exact ⟨fun h ↦ eq_zero_of_isEffective_of_degree_eq_zero h (degree_principalDivisor u),
    fun h ↦ h ▸ le_rfl⟩

/-- **Degree-Zero Global Section Rigidity Bound**: if $\widehat{\deg}(E) = 0$, then
$\lvert H^0_{\mathrm{Ar}}(E) \rvert \le \lvert H^0_{\mathrm{Ar}}(0) \rvert$. -/
theorem arakelovVol_natCard_globalSections_le_zero_of_degree_eq_zero {E : ArakelovDivisor K}
    (hE : E.degree = 0) :
    Nat.card E.globalSections ≤ Nat.card (0 : ArakelovDivisor K).globalSections := by
  by_cases hex : ∃ f ∈ E.globalSections, f ≠ 0
  · obtain ⟨f, hfE, hf0⟩ := hex
    let u : Kˣ := Units.mk0 f hf0
    have hE_eq : E = -principalDivisor u := eq_neg_principalDivisor_of_degree_eq_zero hE hfE
    have hu_inv : ((u⁻¹ : Kˣ) : K) ∈ (-E).globalSections := by
      rw [hE_eq, neg_neg, coe_mem_globalSections_iff, principalDivisor_inv, neg_add_cancel]
    have himg : (fun g : K ↦ g * ((u⁻¹ : Kˣ) : K)) '' E.globalSections ⊆
        (0 : ArakelovDivisor K).globalSections := by
      rintro _ ⟨g, hg, rfl⟩
      have hprod := mul_mem_globalSections hg hu_inv
      rwa [add_neg_cancel] at hprod
    have hinj : Function.Injective (fun g : K ↦ g * ((u⁻¹ : Kˣ) : K)) :=
      mul_left_injective₀ (Units.ne_zero u⁻¹)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hinj.injOn.ncard_image]
    exact Set.ncard_le_ncard himg (finite_globalSections 0)
  · push Not at hex
    have hsub : E.globalSections ⊆ ({0} : Set K) := fun f hf ↦ Set.mem_singleton_iff.mpr (hex f hf)
    have hle1 : Nat.card E.globalSections ≤ 1 := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans_eq
        (Set.ncard_singleton (0 : K))
    exact hle1.trans (one_le_natCard_globalSections 0)

/-- Truncated Euler characteristic limit $\lim_{m \to \infty} \max(\widehat{\chi}(m \bullet D), 0)
/ m = \widehat{\mathrm{vol}}(D)$. -/
theorem tendsto_arakelovEulerChi_max_zero_nsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ max (m • D).arakelovEulerChi 0 / (m : ℝ)) atTop (𝓝 D.arakelovVol) := by
  have hmax : Tendsto (fun m : ℕ ↦ max ((m • D).arakelovEulerChi / (m : ℝ)) 0) atTop
      (𝓝 D.arakelovVol) := by
    rw [arakelovVol_def]
    exact (continuous_id.max continuous_const).continuousAt.tendsto.comp
      (tendsto_arakelovEulerChi_nsmul_div D)
  refine hmax.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  rcases le_total 0 (m • D).arakelovEulerChi with hchi | hchi
  · rw [max_eq_left (div_nonneg hchi (Nat.cast_nonneg m)), max_eq_left hchi]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hchi (Nat.cast_nonneg m)),
      max_eq_right hchi, zero_div]

/-- **Analytic Tensor-Power $h^0_{\mathrm{Ar}}$ Volume Limit**:
$\lim_{m \to \infty} h^0_{\mathrm{Ar}}(m \bullet D) / m = \widehat{\mathrm{vol}}(D)$. -/
theorem tendsto_arakelovVol_h0_nsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ (m • D).h0 / (m : ℝ)) atTop (𝓝 D.arakelovVol) := by
  rcases lt_trichotomy D.degree 0 with hneg | hzero | hpos
  · rw [show D.arakelovVol = 0 from max_eq_right hneg.le]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_natCast_atTop (arakelovEulerShellConst K)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      exact div_nonneg (h0_pos (m • D)).le (Nat.cast_nonneg m)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hm_deg : (m • D).degree < 0 :=
        (map_nsmul degree m D).trans (nsmul_eq_mul m D.degree) ▸ mul_neg_of_pos_of_neg hm_pos hneg
      have hcard : Nat.card (m • D).globalSections = 1 := by
        rw [globalSections_eq_singleton_zero_of_degree_neg hm_deg, Nat.card_coe_set_eq,
          Set.ncard_singleton]
      have hh := arakelovEuler_h0_le_log_natCard_add_shellConst (m • D)
      rw [hcard, Nat.cast_one, Real.log_one, zero_add] at hh
      exact div_le_div_of_nonneg_right hh hm_pos.le
  · rw [show D.arakelovVol = 0 by rw [arakelovVol_def, hzero, max_self]]
    let B : ℝ := Real.log (Nat.card (0 : ArakelovDivisor K).globalSections) +
      arakelovEulerShellConst K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_natCast_atTop B) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      exact div_nonneg (h0_pos (m • D)).le (Nat.cast_nonneg m)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      have hm_deg : (m • D).degree = 0 := by rw [map_nsmul, nsmul_eq_mul, hzero, mul_zero]
      have hcard_le : (Nat.card (m • D).globalSections : ℝ) ≤
          (Nat.card (0 : ArakelovDivisor K).globalSections : ℝ) := by
        exact_mod_cast arakelovVol_natCard_globalSections_le_zero_of_degree_eq_zero hm_deg
      have hcard_pos : (0 : ℝ) < (Nat.card (m • D).globalSections : ℝ) := by
        exact_mod_cast one_le_natCard_globalSections (m • D)
      have hh : (m • D).h0 ≤ B := by
        dsimp only [B]
        linarith [arakelovEuler_h0_le_log_natCard_add_shellConst (m • D),
          Real.log_le_log hcard_pos hcard_le]
      exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg m)
  · rw [show D.arakelovVol = D.degree from max_eq_left hpos.le]
    have hlow_lim := tendsto_arakelovEulerChi_nsmul_div D
    have hhigh_lim : Tendsto
        (fun m : ℕ ↦ (m • D).arakelovEulerChi / (m : ℝ) + arakelovEulerShellConst K / (m : ℝ))
        atTop (𝓝 D.degree) := by
      simpa only [add_zero] using
        hlow_lim.add (tendsto_const_div_natCast_atTop (arakelovEulerShellConst K))
    let M : ℕ := ⌊2 * arakelovGenus K / D.degree⌋₊ + 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      exact div_le_div_of_nonneg_right (arakelovEulerChi_lt_h0 (m • D)).le (Nat.cast_nonneg m)
    · filter_upwards [eventually_ge_atTop M] with m hm
      have hfl : 2 * arakelovGenus K / D.degree < (M : ℝ) := by
        simpa only [M, Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one (2 * arakelovGenus K / D.degree)
      have hm_deg : 2 * arakelovGenus K < (m • D).degree := by
        rw [map_nsmul, nsmul_eq_mul]
        exact (div_lt_iff₀ hpos).mp (hfl.trans_le (Nat.cast_le.mpr hm))
      have hh1 := arakelovEuler_h1_le_shellConst_of_two_mul_genus_lt_degree hm_deg
      have hh : (m • D).h0 ≤ (m • D).arakelovEulerChi + arakelovEulerShellConst K := by
        rw [arakelovEulerChi_def]
        linarith
      rw [← add_div]
      exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg m)

/-- **Analytic Tensor-Power $h^1_{\mathrm{Ar}}$ Volume Limit**:
$\lim_{m \to \infty} h^1_{\mathrm{Ar}}(m \bullet D) / m = \widehat{\mathrm{vol}}(-D)$. -/
theorem tendsto_arakelovVol_h1_nsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ (m • D).h1 / (m : ℝ)) atTop (𝓝 (-D).arakelovVol) := by
  rw [← show D.arakelovVol - D.degree = (-D).arakelovVol by
    linarith [arakelovVol_sub_arakelovVol_neg D]]
  refine ((tendsto_arakelovVol_h0_nsmul_div D).sub (tendsto_arakelovEulerChi_nsmul_div D)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
  rw [← sub_div, arakelovEulerChi_def, sub_sub_cancel]

/-- **Arithmetic Hilbert–Samuel Discrete Global Section Asymptotic**:
$\lim_{m \to \infty} \log \lvert H^0_{\mathrm{Ar}}(m \bullet D) \rvert / m =
\widehat{\mathrm{vol}}(D)$. -/
theorem tendsto_log_natCard_globalSections_nsmul_div (D : ArakelovDivisor K) :
    Tendsto (fun m : ℕ ↦ Real.log (Nat.card (m • D).globalSections) / (m : ℝ))
      atTop (𝓝 D.arakelovVol) := by
  have hlow : Tendsto (fun m : ℕ ↦ (m • D).h0 / (m : ℝ) - arakelovEulerShellConst K / (m : ℝ))
      atTop (𝓝 D.arakelovVol) := by
    simpa only [sub_zero] using (tendsto_arakelovVol_h0_nsmul_div D).sub
      (tendsto_const_div_natCast_atTop (arakelovEulerShellConst K))
  have hhigh : Tendsto
      (fun m : ℕ ↦ (m • D).h0 / (m : ℝ) + (Real.pi * (Module.finrank ℚ K : ℝ)) / (m : ℝ))
      atTop (𝓝 D.arakelovVol) := by
    simpa only [add_zero] using (tendsto_arakelovVol_h0_nsmul_div D).add
      (tendsto_const_div_natCast_atTop (Real.pi * (Module.finrank ℚ K : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    linarith [arakelovEuler_h0_le_log_natCard_add_shellConst (m • D)]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    linarith [log_natCard_globalSections_sub_pi_finrank_le_h0 (m • D)]

/-- **Asymptotic Section-Growth Characterization of Arithmetic Bigness**: $D$ is Arakelov-big iff
$\log \lvert H^0_{\mathrm{Ar}}(m \bullet D) \rvert$ grows at least linearly in $m$. -/
theorem isArakelovBig_iff_exists_pos_eventually_le_log_natCard_nsmul (D : ArakelovDivisor K) :
    D.IsArakelovBig ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
        c * (m : ℝ) ≤ Real.log (Nat.card (m • D).globalSections) := by
  rw [isArakelovBig_def]
  constructor
  · intro hpos
    refine ⟨D.arakelovVol / 2, half_pos hpos, ?_⟩
    have hev := (tendsto_log_natCard_globalSections_nsmul_div D).eventually
      (Ioi_mem_nhds (half_lt_self hpos))
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with m hm hm1
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hm1)).mp hm).le
  · rintro ⟨c, hc, hev⟩
    have hdiv : ∀ᶠ m : ℕ in atTop,
        c ≤ Real.log (Nat.card (m • D).globalSections) / (m : ℝ) := by
      filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with m hm hm1
      exact (le_div_iff₀ (Nat.cast_pos.mpr hm1)).mpr hm
    exact hc.trans_le (ge_of_tendsto (tendsto_log_natCard_globalSections_nsmul_div D) hdiv)

end HilbertSamuelAsymptotic

section RationalWitnesses

private lemma degree_ofInfinite_const_rat (c : ℝ) :
    (ofInfinite (fun _ : InfinitePlace ℚ ↦ c)).degree = c := by
  rw [degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    Module.finrank_self, Nat.cast_one, one_mul]

/-- Over $\mathbb{Q}$, $(0, w \mapsto 1)$ has arithmetic volume $1$. -/
@[simp, grind =] theorem arakelovVol_ofInfinite_one_rat :
    (ofInfinite (fun _ : InfinitePlace ℚ ↦ (1 : ℝ))).arakelovVol = 1 :=
  (congrArg (fun t ↦ max t 0) (degree_ofInfinite_const_rat 1)).trans (max_eq_left zero_le_one)

/-- Over $\mathbb{Q}$, $(0, w \mapsto 1)$ has Arakelov Euler characteristic $1$. -/
@[simp, grind =] theorem arakelovEulerChi_ofInfinite_one_rat :
    (ofInfinite (fun _ : InfinitePlace ℚ ↦ (1 : ℝ))).arakelovEulerChi = 1 := by
  rw [arakelovEulerChi_eq, degree_ofInfinite_const_rat, arakelovGenus_rat, sub_zero]

/-- Concrete Arakelov-big witness over $\mathbb{Q}$: $(0, w \mapsto 1)$ is Arakelov-big. -/
theorem isArakelovBig_ofInfinite_one_rat :
    (ofInfinite (fun _ : InfinitePlace ℚ ↦ (1 : ℝ))).IsArakelovBig := by
  rw [isArakelovBig_def, arakelovVol_ofInfinite_one_rat]
  exact zero_lt_one

/-- Over $\mathbb{Q}$, $(0, w \mapsto -1)$ has arithmetic volume $0$. -/
@[simp, grind =] theorem arakelovVol_ofInfinite_neg_one_rat :
    (ofInfinite (fun _ : InfinitePlace ℚ ↦ (-1 : ℝ))).arakelovVol = 0 :=
  (congrArg (fun t ↦ max t 0) (degree_ofInfinite_const_rat (-1))).trans (max_eq_right (by norm_num))

/-- Over $\mathbb{Q}$, $(0, w \mapsto -1)$ is not Arakelov-big. -/
theorem not_isArakelovBig_ofInfinite_neg_one_rat :
    ¬ (ofInfinite (fun _ : InfinitePlace ℚ ↦ (-1 : ℝ))).IsArakelovBig := by
  rw [isArakelovBig_def, arakelovVol_ofInfinite_neg_one_rat]
  exact lt_irrefl 0

/-- Sharpness of $[K : \mathbb{Q}] > 1$: $K_{\mathrm{Ar}} = 0$ over $\mathbb{Q}$ is not big. -/
theorem not_isArakelovBig_canonicalDivisor_rat : ¬ (canonicalDivisor ℚ).IsArakelovBig := by
  rw [canonicalDivisor_rat]
  exact not_isArakelovBig_zero

/-- Explicit global section set $H^0_{\mathrm{Ar}}(0) = \{-1, 0, 1\}$ over $\mathbb{Q}$. -/
theorem arakelovVol_globalSections_zero_rat :
    (0 : ArakelovDivisor ℚ).globalSections = ({-1, 0, 1} : Set ℚ) := by
  ext q
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hq : q = 0
  · subst hq
    exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ zero_mem_globalSections 0⟩
  · let u : ℚˣ := Units.mk0 q hq
    have hu_coe : (u : ℚ) = q := rfl
    rw [← hu_coe, arakelovVol_mem_globalSections_zero_iff_isOfFinOrder]
    refine ⟨fun hfin ↦ ?_, ?_⟩
    · obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      have hqn : q ^ n = 1 := by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu_coe] using congrArg Units.val hun
      have habs_eq : |q| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg q) hn.ne').mp
        (by rw [← abs_pow, hqn, abs_one])
      exact (abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp habs_eq).elim (Or.inr ∘ Or.inr) Or.inl
    · rintro (hm1 | hzero | hp1)
      · have hqm1 : q = -1 := hm1
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, zero_lt_two, Units.ext ?_⟩
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        simpa only [u, Units.val_mk0, hqm1] using (by norm_num : (-1 : ℚ) ^ 2 = 1)
      · exact absurd hzero hq
      · have hqp1 : q = 1 := hp1
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨1, zero_lt_one, Units.ext ?_⟩
        rw [pow_one, Units.val_one]
        simpa only [u, Units.val_mk0] using hqp1

/-- For every $m \in \mathbb{N}$, $\lvert H^0_{\mathrm{Ar}}(m \bullet 0) \rvert = 3$ over
$\mathbb{Q}$. -/
theorem arakelovVol_natCard_globalSections_nsmul_zero_rat (m : ℕ) :
    Nat.card (m • (0 : ArakelovDivisor ℚ)).globalSections = 3 := by
  rw [smul_zero, arakelovVol_globalSections_zero_rat, Nat.card_coe_set_eq]
  rw [show ({-1, 0, 1} : Set ℚ) = ↑({-1, 0, 1} : Finset ℚ) by simp, Set.ncard_coe_finset]
  decide

/-- Combined witness on $0 \in \mathrm{Div}_{\mathrm{Ar}}(\mathbb{Q})$. -/
theorem arakelovVol_zero_rat_not_isArakelovBig_and_natCard :
    (0 : ArakelovDivisor ℚ).arakelovVol = 0 ∧
      ¬ (0 : ArakelovDivisor ℚ).IsArakelovBig ∧
      ∀ m : ℕ, Nat.card (m • (0 : ArakelovDivisor ℚ)).globalSections = 3 :=
  ⟨arakelovVol_zero, not_isArakelovBig_zero, arakelovVol_natCard_globalSections_nsmul_zero_rat⟩

/-- **Sharpness of Arithmetic Bigness vs.\ Nonzero Global Sections** over $\mathbb{Q}$. -/
theorem arakelovVol_exists_nonzero_globalSection_not_isArakelovBig_rat :
    ∃ D : ArakelovDivisor ℚ,
      (∀ m : ℕ, ∃ f : ℚ, f ≠ 0 ∧ f ∈ (m • D).globalSections) ∧ ¬ D.IsArakelovBig :=
  ⟨0, fun m ↦ ⟨1, one_ne_zero, by simp [arakelovVol_globalSections_zero_rat]⟩,
    not_isArakelovBig_zero⟩

end RationalWitnesses

end ArakelovDivisor

end NumberField
