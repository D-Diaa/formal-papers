module

public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import PaperLib.NumberTheory.MulChar.GaloisTrace

import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# The Davenport--Heilbronn Function

Develops the classical Davenport--Heilbronn function $D(s)$, its completed symmetric form
$\xi_{DH}(s)$, its non-multiplicative real Dirichlet coefficients, its archimedean core $D_0(s)$,
its phase function $\theta_{DH}(t)$, its real Hardy-type function $Z_{DH}(t)$, and its Gram points:

1. **The odd primitive quartic character $\chi_5$ modulo $5$** (reusing the canonical Layer 3
   character `MulChar.zmodFiveQuarticChar` from `PaperLib.NumberTheory.MulChar.GaloisTrace`):
   pointwise evaluation on `ZMod 5`, parity and primitivity, inverse/conjugation characterization,
   exact evaluation of the Gauss sum
   $\tau(\chi_5) = -2\sin(4\pi/5) + 2i\sin(2\pi/5)$ via `Real.cos_pi_div_five`, and the root-number
   coupling identity $\frac{1 - i\kappa}{2}\varepsilon(\chi_5) = \frac{1 + i\kappa}{2}$.
2. **The Davenport--Heilbronn constant $\kappa$** (`DavenportHeilbronn.kappa`):
   exact definition $\kappa = (\sqrt{10 - 2\sqrt{5}} - 2)/(\sqrt{5} - 1)$, sharp rational enclosure
   $1/4 < \kappa < 1/3$ (in particular $0 < \kappa < 1$), and exact trigonometric/radical identities
   governing the coupling of $\chi_5$ and $\chi_5^{-1}$.
3. **The Davenport--Heilbronn function and completion** (`DavenportHeilbronn.davenportHeilbronn`,
   `DavenportHeilbronn.completedDavenportHeilbronn`, `DavenportHeilbronn.coeff`):
   entirety of $D(s)$ and $\xi_{DH}(s)$, exact classical formula
   $\xi_{DH}(s) = (\pi/5)^{-s/2}\Gamma((1 + s)/2) D(s)$ off Gamma poles (in particular on
   $\mathrm{Re}(s) > 0$), global symmetric functional equation $\xi_{DH}(1 - s) = \xi_{DH}(s)$,
   Schwarz reflection for both $D$ and $\xi_{DH}$, reality and evenness on the critical line,
   Dirichlet series representation $D(s) = \sum_{n \ge 1} a(n) n^{-s}$ on $\mathrm{Re}(s) > 1$,
   and failure of coprime multiplicativity ($a(2 \cdot 3) = 1 \neq -\kappa^2 = a(2)a(3)$), ruling
   out an Euler product.
4. **Core, phase, Hardy-type function, and Gram points**
   (`DavenportHeilbronn.coreDavenportHeilbronn`, `DavenportHeilbronn.theta`,
   `DavenportHeilbronn.hardyZ`, `DavenportHeilbronn.coreZ`, `DavenportHeilbronn.IsGramPoint`):
   functional equation, Schwarz reflection, and critical-line reality of $D_0(s)$;
   differentiability, oddness, vertical divergence, and polar factorization
   $e^{i\theta_{DH}(t)} D(1/2 + it) = Z_{DH}(t)$; evenness, smoothness, zero equivalence, and
   modulus identity for $Z_{DH}$; exact core identity $Z_0^{DH}(t) = \cos(\theta_{DH}(t))$; and
   Gram-point zero detection with positive and negative witnesses.

## Main declarations

- `DavenportHeilbronn.zmodFiveQuarticChar_odd`,
  `DavenportHeilbronn.zmodFiveQuarticChar_isPrimitive`,
  `DavenportHeilbronn.gaussSum_zmodFiveQuarticChar`, `DavenportHeilbronn.kappa`,
  `DavenportHeilbronn.coupling_mul_rootNumber_zmodFiveQuarticChar`.
- `DavenportHeilbronn.davenportHeilbronn`, `DavenportHeilbronn.completedDavenportHeilbronn`,
  `DavenportHeilbronn.completedDavenportHeilbronn_eq_cpow_mul_Gamma_mul`,
  `DavenportHeilbronn.completedDavenportHeilbronn_one_sub`,
  `DavenportHeilbronn.completedDavenportHeilbronn_conj`,
  `DavenportHeilbronn.davenportHeilbronn_conj`,
  `DavenportHeilbronn.coeff`, `DavenportHeilbronn.davenportHeilbronn_eq_LSeries`,
  `DavenportHeilbronn.coeff_two_mul_three_ne`,
  `DavenportHeilbronn.not_isMultiplicative_coeffArithmeticFunction`.
- `DavenportHeilbronn.coreDavenportHeilbronn`, `DavenportHeilbronn.theta`,
  `DavenportHeilbronn.hardyZ`, `DavenportHeilbronn.exp_I_theta_mul_davenportHeilbronn`,
  `DavenportHeilbronn.coreZ`, `DavenportHeilbronn.coreZ_eq_cos_theta`,
  `DavenportHeilbronn.IsGramPoint`,
  `DavenportHeilbronn.exists_davenportHeilbronn_zero_Ioo_of_isGramPoint`.
-/

public section

open Complex ComplexConjugate Filter Topology

namespace DavenportHeilbronn

/-! ### Internal helpers -/

private lemma cpow_pi_div_five_conj (z : ℂ) :
    conj (((Real.pi : ℂ) / 5) ^ z) = ((Real.pi : ℂ) / 5) ^ (conj z) := by
  have hpos : (0 : ℝ) ≤ Real.pi / 5 := by positivity
  simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using
    (TauCeti.ofReal_cpow_conj hpos z).symm

private lemma archFactor_div_norm (t : ℝ) :
    (((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
        Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)) /
      (‖((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
        Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)‖ : ℂ) =
      Complex.exp (I * (((TauCeti.logGamma ((3 / 4 : ℂ) + (t / 2 : ℂ) * I)).im -
        (t / 2) * Real.log (Real.pi / 5) : ℝ) : ℂ)) := by
  set a : ℝ := Real.pi / 5
  have ha : 0 < a := by positivity
  have haC : ((a : ℝ) : ℂ) = (Real.pi : ℂ) / 5 := by simp [a]
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  set w : ℂ := (3 / 4 : ℂ) + (t / 2 : ℂ) * I
  have hw_eq : (1 + s) / 2 = w := by simp only [s, w]; ring
  have hw_slit : w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w]))
  have hpow_norm : ‖((a : ℝ) : ℂ) ^ (-s / 2)‖ = a ^ (-(1 / 4 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
    congr 1; simp [s]; ring
  have hpow_eq : ((a : ℝ) : ℂ) ^ (-s / 2) =
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (I * (-(t / 2 * Real.log a) : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'),
      ← Complex.ofReal_log ha.le, Real.rpow_def_of_pos ha, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [s, ofReal_neg, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]; ring
  have hΓ_phase : Complex.Gamma w / (‖Complex.Gamma w‖ : ℂ) =
      Complex.exp (I * (TauCeti.logGamma w).im) := by
    have hΓ0 : Complex.Gamma w ≠ 0 := by
      rw [← TauCeti.exp_logGamma hw_slit]; exact Complex.exp_ne_zero _
    have hnp : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr hΓ0
    have hsplit : TauCeti.logGamma w =
        ((TauCeti.logGamma w).re : ℂ) + I * (TauCeti.logGamma w).im := by
      simpa [mul_comm] using (Complex.re_add_im (TauCeti.logGamma w)).symm
    have hΓ : Complex.Gamma w =
        (‖Complex.Gamma w‖ : ℂ) * Complex.exp (I * (TauCeti.logGamma w).im) :=
      (TauCeti.exp_logGamma hw_slit).symm.trans <| (congrArg Complex.exp hsplit).trans <| by
        rw [Complex.exp_add, ← Complex.ofReal_exp, TauCeti.logGamma_re hw_slit, Real.exp_log hnp]
    exact (div_eq_iff (ofReal_ne_zero.mpr hnp.ne')).mpr (by rw [mul_comm, ← hΓ])
  rw [← haC, hw_eq, norm_mul, Complex.ofReal_mul, hpow_norm, hpow_eq, mul_div_mul_comm,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'),
    hΓ_phase, ← Complex.exp_add]
  congr 1; simp only [a]; push_cast; ring

/-! ### Properties of the canonical odd primitive quartic character modulo $5$ and $\kappa$ -/

private lemma zmodFiveQuarticChar_apply_zero : MulChar.zmodFiveQuarticChar (0 : ZMod 5) = 0 :=
  MulChar.map_nonunit _ (fun ⟨u, hu⟩ ↦ by
    have h1 := u.val_inv
    rw [hu, zero_mul] at h1
    exact absurd h1 (by decide))

@[simp, grind =]
theorem zmodFiveQuarticChar_apply_three : MulChar.zmodFiveQuarticChar (3 : ZMod 5) = -I := by
  have h3 : (3 : ZMod 5) = (-1 : ZMod 5) * 2 := by decide
  rw [h3, map_mul, MulChar.zmodFiveQuarticChar_apply_neg_one,
    MulChar.zmodFiveQuarticChar_apply_two]
  ring

@[simp, grind =]
theorem zmodFiveQuarticChar_apply_four : MulChar.zmodFiveQuarticChar (4 : ZMod 5) = -1 := by
  have h4 : (4 : ZMod 5) = -1 := by decide
  rw [h4, MulChar.zmodFiveQuarticChar_apply_neg_one]

/-- The canonical quartic character `MulChar.zmodFiveQuarticChar` modulo `5` is odd. -/
theorem zmodFiveQuarticChar_odd :
    DirichletCharacter.Odd MulChar.zmodFiveQuarticChar :=
  MulChar.zmodFiveQuarticChar_apply_neg_one

@[simp, grind =]
theorem zmodFiveQuarticChar_parity :
    DirichletCharacter.parity MulChar.zmodFiveQuarticChar = 1 :=
  DirichletCharacter.parity_of_odd _ zmodFiveQuarticChar_odd

/-- The canonical quartic character `MulChar.zmodFiveQuarticChar` is nonprincipal. -/
theorem zmodFiveQuarticChar_ne_one :
    (MulChar.zmodFiveQuarticChar : DirichletCharacter ℂ 5) ≠ 1 := fun h ↦ by
  have h2 := DFunLike.congr_fun h (2 : ZMod 5)
  have hu : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, rfl, rfl⟩, rfl⟩
  rw [MulChar.zmodFiveQuarticChar_apply_two, MulChar.one_apply hu] at h2
  have him := congrArg Complex.im h2
  norm_num at him

/-- The canonical quartic character `MulChar.zmodFiveQuarticChar` modulo `5` is primitive. -/
theorem zmodFiveQuarticChar_isPrimitive :
    DirichletCharacter.IsPrimitive MulChar.zmodFiveQuarticChar := by
  rw [DirichletCharacter.isPrimitive_def]
  have h := DirichletCharacter.conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply
    (p := 5) (k := 1) (by decide) (MulChar.zmodFiveQuarticChar : DirichletCharacter ℂ 5)
    (a := (1 : ℤ)) (b := (4 : ℤ))
    isCoprime_one_left ⟨-1, 1, by norm_num⟩ (by norm_num) (by
      change MulChar.zmodFiveQuarticChar 1 ≠ MulChar.zmodFiveQuarticChar 4
      rw [map_one, zmodFiveQuarticChar_apply_four]; norm_num)
  simpa using h

/-- Pointwise evaluation of `MulChar.zmodFiveQuarticChar⁻¹` as the complex conjugate. -/
@[simp, grind =]
theorem zmodFiveQuarticChar_inv_apply (a : ZMod 5) :
    MulChar.zmodFiveQuarticChar⁻¹ a = conj (MulChar.zmodFiveQuarticChar a) :=
  (MulChar.star_apply' MulChar.zmodFiveQuarticChar a).symm

/-- The conjugate quartic character `MulChar.zmodFiveQuarticChar⁻¹` is odd. -/
theorem zmodFiveQuarticChar_inv_odd :
    DirichletCharacter.Odd MulChar.zmodFiveQuarticChar⁻¹ := by
  change MulChar.zmodFiveQuarticChar⁻¹ (-1) = -1
  rw [zmodFiveQuarticChar_inv_apply, MulChar.zmodFiveQuarticChar_apply_neg_one, map_neg, map_one]

/-- The parity of `MulChar.zmodFiveQuarticChar⁻¹` is `1`. -/
theorem zmodFiveQuarticChar_inv_parity :
    DirichletCharacter.parity MulChar.zmodFiveQuarticChar⁻¹ = 1 :=
  DirichletCharacter.parity_of_odd _ zmodFiveQuarticChar_inv_odd

/-- The conjugate quartic character `MulChar.zmodFiveQuarticChar⁻¹` is nonprincipal. -/
theorem zmodFiveQuarticChar_inv_ne_one :
    (MulChar.zmodFiveQuarticChar⁻¹ : DirichletCharacter ℂ 5) ≠ 1 :=
  inv_ne_one.mpr zmodFiveQuarticChar_ne_one

/-- The conjugate quartic character `MulChar.zmodFiveQuarticChar⁻¹` modulo `5` is primitive. -/
theorem zmodFiveQuarticChar_inv_isPrimitive :
    DirichletCharacter.IsPrimitive MulChar.zmodFiveQuarticChar⁻¹ := by
  have h := DirichletCharacter.conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply
    (p := 5) (k := 1) (by decide) (MulChar.zmodFiveQuarticChar⁻¹ : DirichletCharacter ℂ 5)
    (a := (1 : ℤ)) (b := (4 : ℤ)) isCoprime_one_left ⟨-1, 1, by norm_num⟩ (by norm_num) (by
      change MulChar.zmodFiveQuarticChar⁻¹ 1 ≠ MulChar.zmodFiveQuarticChar⁻¹ 4
      rw [zmodFiveQuarticChar_inv_apply, zmodFiveQuarticChar_inv_apply, map_one,
        zmodFiveQuarticChar_apply_four]; norm_num)
  simpa [DirichletCharacter.isPrimitive_def] using h

/-- The canonical quartic character modulo `5` is non-real. -/
theorem zmodFiveQuarticChar_inv_ne_self :
    MulChar.zmodFiveQuarticChar⁻¹ ≠ MulChar.zmodFiveQuarticChar := fun h ↦ by
  have h2 := DFunLike.congr_fun h (2 : ZMod 5)
  rw [zmodFiveQuarticChar_inv_apply, MulChar.zmodFiveQuarticChar_apply_two, conj_I] at h2
  exact mul_ne_zero two_ne_zero I_ne_zero (by linear_combination -h2)

/-- The **Davenport--Heilbronn constant**
$\kappa := \frac{\sqrt{10 - 2\sqrt{5}} - 2}{\sqrt{5} - 1}$. -/
noncomputable def kappa : ℝ := (Real.sqrt (10 - 2 * Real.sqrt 5) - 2) / (Real.sqrt 5 - 1)

theorem kappa_def : kappa = (Real.sqrt (10 - 2 * Real.sqrt 5) - 2) / (Real.sqrt 5 - 1) := (rfl)

private lemma sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_five_sub_one_pos : 0 < Real.sqrt 5 - 1 := by
  have : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma ten_sub_two_sqrt_five_pos : 0 < 10 - 2 * Real.sqrt 5 := by
  have : Real.sqrt 5 < 5 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma ten_add_two_sqrt_five_pos : 0 < 10 + 2 * Real.sqrt 5 := by linarith [sqrt_five_pos]

/-- Exact radical value $\sin(2\pi/5) = \frac{\sqrt{10 + 2\sqrt{5}}}{4}$. -/
theorem sin_two_mul_pi_div_five :
    Real.sin (2 * Real.pi / 5) = Real.sqrt (10 + 2 * Real.sqrt 5) / 4 := by
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsq : Real.sin (2 * Real.pi / 5) ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [hcos] at h1
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (2 * Real.pi / 5) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
  rw [← Real.sqrt_sq hsin_nn, hsq, Real.sqrt_div ten_add_two_sqrt_five_pos.le,
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact radical value $\sin(4\pi/5) = \frac{\sqrt{10 - 2\sqrt{5}}}{4}$. -/
theorem sin_four_mul_pi_div_five :
    Real.sin (4 * Real.pi / 5) = Real.sqrt (10 - 2 * Real.sqrt 5) / 4 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have hsq : Real.sin (Real.pi / 5) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [Real.cos_pi_div_five] at h1
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 5) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
  rw [← Real.sqrt_sq hsin_nn, hsq, Real.sqrt_div ten_sub_two_sqrt_five_pos.le,
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Sharp rational enclosure `1 / 4 < kappa ∧ kappa < 1 / 3`. -/
theorem kappa_bounds : 1 / 4 < kappa ∧ kappa < 1 / 3 := by
  rw [kappa_def]
  have hden : 0 < Real.sqrt 5 - 1 := sqrt_five_sub_one_pos
  have hs5_lo : (223 / 100 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < 224 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 224 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrad_lo : (234 / 100 : ℝ) < Real.sqrt (10 - 2 * Real.sqrt 5) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 234 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hrad_hi : Real.sqrt (10 - 2 * Real.sqrt 5) < 236 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 236 / 100)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith

/-- Positivity of the Davenport--Heilbronn constant: `0 < kappa`. -/
theorem kappa_pos : 0 < kappa := by linarith [kappa_bounds.1]

/-- Upper bound `kappa < 1`. -/
theorem kappa_lt_one : kappa < 1 := by linarith [kappa_bounds.2]

/-- Exact trigonometric-radical coupling identities for `kappa`:
`2 sin(2π/5) + 2 κ sin(4π/5) = √5` and `2 sin(4π/5) - 2 κ sin(2π/5) = κ √5`. -/
theorem kappa_sin_identities :
    2 * Real.sin (2 * Real.pi / 5) + 2 * kappa * Real.sin (4 * Real.pi / 5) = Real.sqrt 5 ∧
    2 * Real.sin (4 * Real.pi / 5) - 2 * kappa * Real.sin (2 * Real.pi / 5) =
      kappa * Real.sqrt 5 := by
  have hden : Real.sqrt 5 - 1 ≠ 0 := sqrt_five_sub_one_pos.ne'
  rw [sin_two_mul_pi_div_five, sin_four_mul_pi_div_five, kappa_def]
  set r : ℝ := Real.sqrt (10 - 2 * Real.sqrt 5)
  set s : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5)
  set w : ℝ := Real.sqrt 5
  have hw2 : w ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 = 10 - 2 * w := Real.sq_sqrt ten_sub_two_sqrt_five_pos.le
  have hs2 : s ^ 2 = 10 + 2 * w := Real.sq_sqrt ten_add_two_sqrt_five_pos.le
  have hs_eq : s * (w - 1) = 2 * r := by
    have h1 : (s * (w - 1)) ^ 2 = (2 * r) ^ 2 := by nlinarith
    have hnn1 : 0 ≤ s * (w - 1) := mul_nonneg (Real.sqrt_nonneg _) sqrt_five_sub_one_pos.le
    have hnn2 : 0 ≤ 2 * r := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    nlinarith
  have hrs : r * s = 4 * w := by
    have h1 : (r * s) ^ 2 = (4 * w) ^ 2 := by nlinarith
    have hnn1 : 0 ≤ r * s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ 4 * w := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    nlinarith
  constructor
  · field_simp [hden]
    nlinarith
  · field_simp [hden]
    have hrw : (w - 1) * (r * (w - 1) - (r - 2) * s - 2 * (r - 2) * w) = 0 := by
      have h1 : (w - 1) * (r * (w - 1)) = r * (6 - 2 * w) := by
        calc (w - 1) * (r * (w - 1)) = r * (w ^ 2 - 2 * w + 1) := by ring
          _ = r * (6 - 2 * w) := by rw [hw2]; ring
      have h2 : (w - 1) * ((r - 2) * s) = 2 * r * (r - 2) := by
        calc (w - 1) * ((r - 2) * s) = (r - 2) * (s * (w - 1)) := by ring
          _ = (r - 2) * (2 * r) := by rw [hs_eq]
          _ = 2 * r * (r - 2) := by ring
      have h3 : (w - 1) * (2 * (r - 2) * w) = 2 * (r - 2) * (5 - w) := by
        calc (w - 1) * (2 * (r - 2) * w) = 2 * (r - 2) * (w ^ 2 - w) := by ring
          _ = 2 * (r - 2) * (5 - w) := by rw [hw2]
      calc (w - 1) * (r * (w - 1) - (r - 2) * s - 2 * (r - 2) * w)
          = (w - 1) * (r * (w - 1)) - (w - 1) * ((r - 2) * s) -
              (w - 1) * (2 * (r - 2) * w) := by ring
        _ = r * (6 - 2 * w) - 2 * r * (r - 2) - 2 * (r - 2) * (5 - w) := by rw [h1, h2, h3]
        _ = -2 * r ^ 2 + 20 - 4 * w := by ring
        _ = -2 * (10 - 2 * w) + 20 - 4 * w := by rw [hr2]
        _ = 0 := by ring
    have hrw0 : r * (w - 1) - (r - 2) * s - 2 * (r - 2) * w = 0 :=
      (mul_eq_zero.mp hrw).resolve_left hden
    linarith

/-- Exact Gauss sum of `MulChar.zmodFiveQuarticChar`:
`gaussSum MulChar.zmodFiveQuarticChar ZMod.stdAddChar = -2 sin(4π/5) + 2i sin(2π/5)`. -/
theorem gaussSum_zmodFiveQuarticChar :
    gaussSum MulChar.zmodFiveQuarticChar ZMod.stdAddChar =
      ((-2 * Real.sin (4 * Real.pi / 5) : ℝ) : ℂ) +
        ((2 * Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) * I := by
  rw [gaussSum]
  have hsum : ∑ x : ZMod 5, MulChar.zmodFiveQuarticChar x * ZMod.stdAddChar x =
      MulChar.zmodFiveQuarticChar 0 * ZMod.stdAddChar (0 : ZMod 5) +
      MulChar.zmodFiveQuarticChar 1 * ZMod.stdAddChar (1 : ZMod 5) +
      MulChar.zmodFiveQuarticChar 2 * ZMod.stdAddChar (2 : ZMod 5) +
      MulChar.zmodFiveQuarticChar 3 * ZMod.stdAddChar (3 : ZMod 5) +
      MulChar.zmodFiveQuarticChar 4 * ZMod.stdAddChar (4 : ZMod 5) := by
    have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum, zmodFiveQuarticChar_apply_zero, map_one, MulChar.zmodFiveQuarticChar_apply_two,
    zmodFiveQuarticChar_apply_three, zmodFiveQuarticChar_apply_four, zero_mul, zero_add, one_mul]
  have hstd (j : ℤ) : ZMod.stdAddChar (j : ZMod 5) =
      Complex.exp (2 * Real.pi * I * j / 5) := ZMod.stdAddChar_coe j
  have h1 : ZMod.stdAddChar (1 : ZMod 5) = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    simpa [Int.cast_one] using (hstd 1).trans (by congr 1; push_cast; ring)
  have h2 : ZMod.stdAddChar (2 : ZMod 5) = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    simpa using (hstd 2).trans (by congr 1; push_cast; ring)
  have h3 : ZMod.stdAddChar (3 : ZMod 5) = Complex.exp (((-(4 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    have h3eq : (3 : ZMod 5) = ((-2 : ℤ) : ZMod 5) := by decide
    rw [h3eq, hstd (-2)]; congr 1; push_cast; ring
  have h4 : ZMod.stdAddChar (4 : ZMod 5) = Complex.exp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    have h4eq : (4 : ZMod 5) = ((-1 : ℤ) : ZMod 5) := by decide
    rw [h4eq, hstd (-1)]; congr 1; push_cast; ring
  rw [h1, h2, h3, h4, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cos]
  apply Complex.ext <;> simp <;> ring

/-- Exact root number of `MulChar.zmodFiveQuarticChar`:
`ε(χ_5) = (2 sin(2π/5) + 2i sin(4π/5)) / √5`. -/
theorem rootNumber_zmodFiveQuarticChar :
    DirichletCharacter.rootNumber MulChar.zmodFiveQuarticChar =
      (((2 * Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) +
        ((2 * Real.sin (4 * Real.pi / 5) : ℝ) : ℂ) * I) / (Real.sqrt 5 : ℂ) := by
  have h5 : ((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 5 : ℂ) := by
    rw [Nat.cast_ofNat, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; norm_num
  rw [DirichletCharacter.rootNumber, ite_eq_right zmodFiveQuarticChar_odd.not_even, pow_one,
    gaussSum_zmodFiveQuarticChar, h5, div_I]
  congr 1; apply Complex.ext <;> simp; ring

/-- **Root-number coupling identity for `MulChar.zmodFiveQuarticChar`**:
`((1 - iκ)/2) * ε(χ_5) = (1 + iκ)/2`. -/
theorem coupling_mul_rootNumber_zmodFiveQuarticChar :
    ((1 - I * (kappa : ℂ)) / 2) *
        DirichletCharacter.rootNumber MulChar.zmodFiveQuarticChar =
      (1 + I * (kappa : ℂ)) / 2 := by
  rw [rootNumber_zmodFiveQuarticChar]
  have h5ne : (Real.sqrt 5 : ℂ) ≠ 0 := ofReal_ne_zero.mpr sqrt_five_pos.ne'
  obtain ⟨hre, him⟩ := kappa_sin_identities
  rw [mul_div_assoc', div_eq_iff h5ne]
  have hL : (1 - I * (kappa : ℂ)) / 2 *
      (((2 * Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) +
        ((2 * Real.sin (4 * Real.pi / 5) : ℝ) : ℂ) * I) =
      (((2 * Real.sin (2 * Real.pi / 5) + 2 * kappa * Real.sin (4 * Real.pi / 5)) / 2 : ℝ) : ℂ) +
      (((2 * Real.sin (4 * Real.pi / 5) - 2 * kappa * Real.sin (2 * Real.pi / 5)) / 2 : ℝ) : ℂ) *
        I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hre, him]
  push_cast; ring

/-- **Conjugate root-number coupling identity for `MulChar.zmodFiveQuarticChar⁻¹`**:
`((1 + iκ)/2) * ε(χ_5⁻¹) = (1 - iκ)/2`. -/
theorem coupling_conj_mul_rootNumber_zmodFiveQuarticChar_inv :
    ((1 + I * (kappa : ℂ)) / 2) *
        DirichletCharacter.rootNumber MulChar.zmodFiveQuarticChar⁻¹ =
      (1 - I * (kappa : ℂ)) / 2 := by
  have h := congrArg conj coupling_mul_rootNumber_zmodFiveQuarticChar
  rw [map_mul, ← DirichletCharacter.rootNumber_inv] at h
  simpa [map_div₀, map_sub, map_add, map_mul, map_one, map_ofNat, conj_I, conj_ofReal,
    sub_eq_add_neg, neg_mul] using h

/-! ### The Davenport--Heilbronn function, completion, and Dirichlet coefficients -/

/-- The **Davenport--Heilbronn function**:
$D(s) := \frac{1 - i\kappa}{2} L(s, \chi_5) + \frac{1 + i\kappa}{2} L(s, \chi_5^{-1})$. -/
noncomputable def davenportHeilbronn (s : ℂ) : ℂ :=
  ((1 - I * (kappa : ℂ)) / 2) *
      DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar s +
    ((1 + I * (kappa : ℂ)) / 2) *
      DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar⁻¹ s

theorem davenportHeilbronn_def (s : ℂ) :
    davenportHeilbronn s =
      ((1 - I * (kappa : ℂ)) / 2) *
          DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar s +
        ((1 + I * (kappa : ℂ)) / 2) *
          DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar⁻¹ s := (rfl)

/-- The **completed Davenport--Heilbronn function**:
$\xi_{DH}(s) := (\pi/5)^{1/2} \left(\frac{1 - i\kappa}{2}\xi(s, \chi_5) +
\frac{1 + i\kappa}{2}\xi(s, \chi_5^{-1})\right)$, matching
$(\pi/5)^{-s/2}\Gamma((1 + s)/2) D(s)$ off Gamma poles and satisfying
$\xi_{DH}(1 - s) = \xi_{DH}(s)$ globally on $\mathbb{C}$. -/
noncomputable def completedDavenportHeilbronn (s : ℂ) : ℂ :=
  ((Real.pi : ℂ) / 5) ^ (1 / 2 : ℂ) *
    (((1 - I * (kappa : ℂ)) / 2) *
        DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar s +
      ((1 + I * (kappa : ℂ)) / 2) *
        DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar⁻¹ s)

theorem completedDavenportHeilbronn_def (s : ℂ) :
    completedDavenportHeilbronn s =
      ((Real.pi : ℂ) / 5) ^ (1 / 2 : ℂ) *
        (((1 - I * (kappa : ℂ)) / 2) *
            DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar s +
          ((1 + I * (kappa : ℂ)) / 2) *
            DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar⁻¹ s) := (rfl)

/-- The Davenport--Heilbronn function `davenportHeilbronn` is entire. -/
theorem differentiable_davenportHeilbronn : Differentiable ℂ davenportHeilbronn :=
  ((DirichletCharacter.differentiable_LFunction zmodFiveQuarticChar_ne_one).const_mul _).add
    ((DirichletCharacter.differentiable_LFunction zmodFiveQuarticChar_inv_ne_one).const_mul _)

/-- The completed Davenport--Heilbronn function `completedDavenportHeilbronn` is entire. -/
theorem differentiable_completedDavenportHeilbronn :
    Differentiable ℂ completedDavenportHeilbronn :=
  (((DirichletCharacter.differentiable_completedXi zmodFiveQuarticChar_ne_one).const_mul _).add
    ((DirichletCharacter.differentiable_completedXi
      zmodFiveQuarticChar_inv_ne_one).const_mul _)).const_mul _

private lemma pi_div_five_cpow_mul_five_div_pi_cpow (s : ℂ) :
    ((Real.pi : ℂ) / 5) ^ (1 / 2 : ℂ) * ((5 : ℂ) / Real.pi) ^ ((s + 1) / 2) =
      ((Real.pi : ℂ) / 5) ^ (-s / 2) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (0 : ℝ) < Real.pi / 5 := by positivity
  have h2 : (0 : ℝ) < 5 / Real.pi := by positivity
  have hinv : ((5 : ℂ) / Real.pi) ^ ((s + 1) / 2) = ((Real.pi : ℂ) / 5) ^ (-((s + 1) / 2)) := by
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero (by norm_num) (ofReal_ne_zero.mpr hπ.ne')),
      Complex.cpow_def_of_ne_zero (div_ne_zero (ofReal_ne_zero.mpr hπ.ne') (by norm_num)),
      show (5 : ℂ) / Real.pi = ((5 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (Real.pi : ℂ) / 5 = ((Real.pi / 5 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2.le, ← Complex.ofReal_log h1.le,
      show (5 / Real.pi : ℝ) = (Real.pi / 5)⁻¹ by field_simp, Real.log_inv]
    congr 1; push_cast; ring
  rw [hinv, ← Complex.cpow_add _ _ (div_ne_zero (ofReal_ne_zero.mpr hπ.ne') (by norm_num))]
  congr 1; ring

/-- **Classical completion formula** off Gamma poles:
whenever `Gamma ((1 + s) / 2) ≠ 0`,
$\xi_{DH}(s) = (\pi/5)^{-s/2}\,\Gamma((1 + s)/2)\,D(s)$. -/
theorem completedDavenportHeilbronn_eq_cpow_mul_Gamma_mul {s : ℂ}
    (hΓ : Complex.Gamma ((1 + s) / 2) ≠ 0) :
    completedDavenportHeilbronn s =
      ((Real.pi : ℂ) / 5) ^ (-s / 2) * Complex.Gamma ((1 + s) / 2) * davenportHeilbronn s := by
  have h1 := DirichletCharacter.completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction
    MulChar.zmodFiveQuarticChar (s := s) (by
      rw [zmodFiveQuarticChar_parity, Nat.cast_one, add_comm]; exact hΓ)
  have h2 := DirichletCharacter.completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction
    MulChar.zmodFiveQuarticChar⁻¹ (s := s) (by
      rw [zmodFiveQuarticChar_inv_parity, Nat.cast_one, add_comm]; exact hΓ)
  rw [zmodFiveQuarticChar_parity, Nat.cast_one] at h1
  rw [zmodFiveQuarticChar_inv_parity, Nat.cast_one] at h2
  rw [completedDavenportHeilbronn_def, davenportHeilbronn_def, h1, h2,
    show (1 + s) / 2 = (s + 1) / 2 by ring, ← pi_div_five_cpow_mul_five_div_pi_cpow s]
  simp only [Nat.cast_ofNat]
  ring

/-- On the positive half-plane `0 < s.re`, the classical completion formula holds
unconditionally. -/
theorem completedDavenportHeilbronn_eq_cpow_mul_Gamma_mul_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    completedDavenportHeilbronn s =
      ((Real.pi : ℂ) / 5) ^ (-s / 2) * Complex.Gamma ((1 + s) / 2) * davenportHeilbronn s :=
  completedDavenportHeilbronn_eq_cpow_mul_Gamma_mul <|
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)

/-- **Global symmetric functional equation** of the completed Davenport--Heilbronn function:
$\xi_{DH}(1 - s) = \xi_{DH}(s)$ for all $s \in \mathbb{C}$. -/
theorem completedDavenportHeilbronn_one_sub (s : ℂ) :
    completedDavenportHeilbronn (1 - s) = completedDavenportHeilbronn s := by
  rw [completedDavenportHeilbronn_def, completedDavenportHeilbronn_def,
    DirichletCharacter.completedXi_one_sub zmodFiveQuarticChar_isPrimitive s,
    DirichletCharacter.completedXi_one_sub zmodFiveQuarticChar_inv_isPrimitive s, inv_inv]
  congr 1
  rw [← mul_assoc, ← mul_assoc, coupling_mul_rootNumber_zmodFiveQuarticChar,
    coupling_conj_mul_rootNumber_zmodFiveQuarticChar_inv, add_comm]

/-- **Schwarz reflection** for `completedDavenportHeilbronn`. -/
theorem completedDavenportHeilbronn_conj (s : ℂ) :
    conj (completedDavenportHeilbronn (conj s)) = completedDavenportHeilbronn s := by
  rw [completedDavenportHeilbronn_def, completedDavenportHeilbronn_def, map_mul, map_add, map_mul,
    map_mul]
  have hpow : conj (((Real.pi : ℂ) / 5) ^ (1 / 2 : ℂ)) = ((Real.pi : ℂ) / 5) ^ (1 / 2 : ℂ) := by
    rw [cpow_pi_div_five_conj]; simp [map_ofNat]
  have h1 : conj (DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar (conj s)) =
      DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar⁻¹ s :=
    (DirichletCharacter.completedXi_inv_conj MulChar.zmodFiveQuarticChar (.inr (by decide))
      (.inr zmodFiveQuarticChar_ne_one)).symm
  have h2 : conj (DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar⁻¹ (conj s)) =
      DirichletCharacter.completedXi MulChar.zmodFiveQuarticChar s := by
    simpa [inv_inv] using
      (DirichletCharacter.completedXi_inv_conj MulChar.zmodFiveQuarticChar⁻¹ (.inr (by decide))
        (.inr zmodFiveQuarticChar_inv_ne_one)).symm
  rw [hpow, h1, h2]
  simp only [map_div₀, map_sub, map_add, map_mul, map_one, map_ofNat, conj_I, conj_ofReal]
  ring

/-- **Schwarz reflection** for `davenportHeilbronn`. -/
theorem davenportHeilbronn_conj (s : ℂ) :
    conj (davenportHeilbronn (conj s)) = davenportHeilbronn s := by
  rw [davenportHeilbronn_def, davenportHeilbronn_def, map_add, map_mul, map_mul]
  have h1 : conj (DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar (conj s)) =
      DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar⁻¹ s := by
    simpa [Complex.conj_conj] using
      (DirichletCharacter.LFunction_inv_conj MulChar.zmodFiveQuarticChar (s := conj s)
        (.inr zmodFiveQuarticChar_ne_one)).symm
  have h2 : conj (DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar⁻¹ (conj s)) =
      DirichletCharacter.LFunction MulChar.zmodFiveQuarticChar s := by
    simpa [inv_inv, Complex.conj_conj] using
      (DirichletCharacter.LFunction_inv_conj MulChar.zmodFiveQuarticChar⁻¹ (s := conj s)
        (.inr zmodFiveQuarticChar_inv_ne_one)).symm
  rw [h1, h2]
  simp only [map_div₀, map_sub, map_add, map_mul, map_one, map_ofNat, conj_I, conj_ofReal]
  ring

/-- The completed Davenport--Heilbronn function is real-valued on the critical line
`Re(s) = 1/2`. -/
theorem im_completedDavenportHeilbronn_criticalLine (t : ℝ) :
    (completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).im = 0 := by
  have hconj : conj (1 / 2 + (t : ℂ) * I) = 1 - (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext <;> simp; ring
  have hself : conj (completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I)) =
      completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I) := by
    calc conj (completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I))
        = conj (completedDavenportHeilbronn (1 - (1 / 2 + (t : ℂ) * I))) := by
          rw [completedDavenportHeilbronn_one_sub]
      _ = conj (completedDavenportHeilbronn (conj (1 / 2 + (t : ℂ) * I))) := by rw [hconj]
      _ = completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I) := completedDavenportHeilbronn_conj _
  exact Complex.conj_eq_iff_im.mp hself

/-- On the critical line, `completedDavenportHeilbronn` is an even function of `t`. -/
theorem completedDavenportHeilbronn_criticalLine_neg (t : ℝ) :
    completedDavenportHeilbronn (1 / 2 + ((-t : ℝ) : ℂ) * I) =
      completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I) := by
  have h : 1 / 2 + ((-t : ℝ) : ℂ) * I = 1 - (1 / 2 + (t : ℂ) * I) := by
    push_cast; ring
  rw [h, completedDavenportHeilbronn_one_sub]

/-- The real periodic **Dirichlet coefficients** of the Davenport--Heilbronn function:
`1` for `n ≡ 1 (mod 5)`, `κ` for `n ≡ 2 (mod 5)`, `-κ` for `n ≡ 3 (mod 5)`,
`-1` for `n ≡ 4 (mod 5)`, and `0` for `5 ∣ n`. -/
noncomputable def coeff (n : ℕ) : ℝ :=
  match n % 5 with
  | 1 => 1
  | 2 => kappa
  | 3 => -kappa
  | 4 => -1
  | _ => 0

theorem coeff_def (n : ℕ) :
    coeff n = match n % 5 with | 1 => 1 | 2 => kappa | 3 => -kappa | 4 => -1 | _ => 0 := (rfl)

@[simp, grind =] theorem coeff_zero : coeff 0 = 0 := (rfl)

@[simp, grind =] theorem coeff_one : coeff 1 = 1 := (rfl)

@[simp, grind =] theorem coeff_two : coeff 2 = kappa := (rfl)

@[simp, grind =] theorem coeff_three : coeff 3 = -kappa := (rfl)

@[simp, grind =] theorem coeff_four : coeff 4 = -1 := (rfl)

@[simp]
theorem coeff_mod_five (n : ℕ) : coeff (n % 5) = coeff n := by
  rw [coeff_def, coeff_def, Nat.mod_mod]

private lemma ofReal_coeff_eq_linear_comb (n : ℕ) :
    (coeff n : ℂ) =
      ((1 - I * (kappa : ℂ)) / 2) * MulChar.zmodFiveQuarticChar (n : ZMod 5) +
        ((1 + I * (kappa : ℂ)) / 2) * MulChar.zmodFiveQuarticChar⁻¹ (n : ZMod 5) := by
  rw [zmodFiveQuarticChar_inv_apply, coeff_def]
  have hmod : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := by rw [ZMod.natCast_mod]
  rw [hmod]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  interval_cases h : n % 5 <;>
    simp [zmodFiveQuarticChar_apply_zero, MulChar.zmodFiveQuarticChar_apply_two,
      zmodFiveQuarticChar_apply_three, zmodFiveQuarticChar_apply_four, conj_I] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- **Dirichlet series representation** of the Davenport--Heilbronn function for `1 < s.re`:
$D(s) = \sum_{n=1}^{\infty} \frac{a(n)}{n^s}$. -/
theorem davenportHeilbronn_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    davenportHeilbronn s = LSeries (fun n ↦ (coeff n : ℂ)) s := by
  rw [davenportHeilbronn_def,
    DirichletCharacter.LFunction_eq_LSeries MulChar.zmodFiveQuarticChar hs,
    DirichletCharacter.LFunction_eq_LSeries MulChar.zmodFiveQuarticChar⁻¹ hs,
    ← LSeries_smul, ← LSeries_smul,
    ← LSeries_add
      ((DirichletCharacter.LSeriesSummable_of_one_lt_re MulChar.zmodFiveQuarticChar hs).smul _)
      ((DirichletCharacter.LSeriesSummable_of_one_lt_re MulChar.zmodFiveQuarticChar⁻¹ hs).smul _)]
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (ofReal_coeff_eq_linear_comb n).symm

/-- Failure of coprime multiplicativity at `(2, 3)`: `coeff (2 * 3) ≠ coeff 2 * coeff 3`,
showing that the Davenport--Heilbronn Dirichlet series admits no Euler product. -/
theorem coeff_two_mul_three_ne : coeff (2 * 3) ≠ coeff 2 * coeff 3 := by
  have h6 : coeff (2 * 3) = 1 := (rfl)
  rw [h6, coeff_two, coeff_three]
  nlinarith [kappa_pos]

/-- Bundled arithmetic-function view of `coeff` (since `coeff 0 = 0`). -/
noncomputable def coeffArithmeticFunction : ArithmeticFunction ℝ where
  toFun := coeff
  map_zero' := coeff_zero

@[simp, grind =]
theorem coeffArithmeticFunction_apply (n : ℕ) : coeffArithmeticFunction n = coeff n := (rfl)

/-- The Davenport--Heilbronn Dirichlet coefficient function is **not multiplicative**
(`¬ ArithmeticFunction.IsMultiplicative coeffArithmeticFunction`). -/
theorem not_isMultiplicative_coeffArithmeticFunction :
    ¬ coeffArithmeticFunction.IsMultiplicative := fun h ↦
  coeff_two_mul_three_ne (by simpa using h.map_mul_of_coprime (by decide : Nat.Coprime 2 3))

/-! ### Core function, phase $\theta_{DH}$, Hardy-type $Z_{DH}$, and Gram points -/

/-- The **Davenport--Heilbronn archimedean core**:
$D_0(s) := \frac{1}{2}\left((\pi/5)^{-s/2}\Gamma\!\left(\frac{1+s}{2}\right) +
(\pi/5)^{(s-1)/2}\Gamma\!\left(\frac{2-s}{2}\right)\right)$. -/
noncomputable def coreDavenportHeilbronn (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (((Real.pi : ℂ) / 5) ^ (-s / 2) * Complex.Gamma ((1 + s) / 2) +
    ((Real.pi : ℂ) / 5) ^ ((s - 1) / 2) * Complex.Gamma ((2 - s) / 2))

theorem coreDavenportHeilbronn_def (s : ℂ) :
    coreDavenportHeilbronn s =
      (1 / 2 : ℂ) * (((Real.pi : ℂ) / 5) ^ (-s / 2) * Complex.Gamma ((1 + s) / 2) +
        ((Real.pi : ℂ) / 5) ^ ((s - 1) / 2) * Complex.Gamma ((2 - s) / 2)) := (rfl)

/-- Functional equation of the core: $D_0(1 - s) = D_0(s)$. -/
theorem coreDavenportHeilbronn_one_sub (s : ℂ) :
    coreDavenportHeilbronn (1 - s) = coreDavenportHeilbronn s := by
  rw [coreDavenportHeilbronn_def, coreDavenportHeilbronn_def]
  congr 1
  rw [show -(1 - s) / 2 = (s - 1) / 2 by ring,
    show (1 + (1 - s)) / 2 = (2 - s) / 2 by ring,
    show (1 - s - 1) / 2 = -s / 2 by ring,
    show (2 - (1 - s)) / 2 = (1 + s) / 2 by ring, add_comm]

/-- Schwarz reflection for the core: $\overline{D_0(\overline{s})} = D_0(s)$. -/
theorem coreDavenportHeilbronn_conj (s : ℂ) :
    conj (coreDavenportHeilbronn (conj s)) = coreDavenportHeilbronn s := by
  rw [coreDavenportHeilbronn_def, coreDavenportHeilbronn_def, map_mul, map_add, map_mul, map_mul,
    cpow_pi_div_five_conj, cpow_pi_div_five_conj, ← Complex.Gamma_conj, ← Complex.Gamma_conj]
  simp only [map_div₀, map_neg, map_add, map_sub, map_one, map_ofNat, Complex.conj_conj]

/-- Reality of the archimedean core on the critical line `s = 1/2 + it`. -/
theorem im_coreDavenportHeilbronn_criticalLine (t : ℝ) :
    (coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).im = 0 := by
  have hconj : conj (1 / 2 + (t : ℂ) * I) = 1 - (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext <;> simp; ring
  have hself : conj (coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I)) =
      coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I) := by
    calc conj (coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I))
        = conj (coreDavenportHeilbronn (1 - (1 / 2 + (t : ℂ) * I))) := by
          rw [coreDavenportHeilbronn_one_sub]
      _ = conj (coreDavenportHeilbronn (conj (1 / 2 + (t : ℂ) * I))) := by rw [hconj]
      _ = coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I) := coreDavenportHeilbronn_conj _
  exact Complex.conj_eq_iff_im.mp hself

/-- The **Davenport--Heilbronn phase function**:
$\theta_{DH}(t) := \mathrm{Im}\bigl(\mathrm{logGamma}(3/4 + it/2)\bigr) -
\frac{t}{2}\log(\pi/5)$. -/
noncomputable def theta (t : ℝ) : ℝ :=
  (TauCeti.logGamma ((3 / 4 : ℂ) + (t / 2 : ℂ) * I)).im - (t / 2) * Real.log (Real.pi / 5)

theorem theta_def (t : ℝ) :
    theta t =
      (TauCeti.logGamma ((3 / 4 : ℂ) + (t / 2 : ℂ) * I)).im -
        (t / 2) * Real.log (Real.pi / 5) := (rfl)

private lemma theta_eq_riemannSiegelTheta_add (t : ℝ) :
    theta t =
      DirichletCharacter.riemannSiegelTheta MulChar.zmodFiveQuarticChar t +
        (1 / 2) * Complex.arg (DirichletCharacter.rootNumber MulChar.zmodFiveQuarticChar) := by
  rw [theta_def, DirichletCharacter.riemannSiegelTheta_def, zmodFiveQuarticChar_parity]
  have harg : (1 / 4 : ℂ) + ((1 : ℕ) : ℂ) / 2 + (t / 2 : ℂ) * I =
      (3 / 4 : ℂ) + (t / 2 : ℂ) * I := by push_cast; ring
  rw [harg]; norm_num

@[simp]
theorem theta_zero : theta 0 = 0 := by
  rw [theta_def, show (3 / 4 : ℂ) + ((0 : ℝ) / 2 : ℂ) * I = ((3 / 4 : ℝ) : ℂ) by
    push_cast; ring, TauCeti.logGamma_ofReal (by norm_num), ofReal_im]
  ring

@[simp]
theorem theta_neg (t : ℝ) : theta (-t) = -theta t := by
  rw [theta_eq_riemannSiegelTheta_add (-t), theta_eq_riemannSiegelTheta_add t,
    DirichletCharacter.riemannSiegelTheta_neg]
  ring

/-- `DavenportHeilbronn.theta` is everywhere real-differentiable. -/
theorem differentiable_theta : Differentiable ℝ theta := by
  rw [show theta = fun t ↦
      DirichletCharacter.riemannSiegelTheta MulChar.zmodFiveQuarticChar t +
        (1 / 2) * Complex.arg (DirichletCharacter.rootNumber MulChar.zmodFiveQuarticChar) from
    funext theta_eq_riemannSiegelTheta_add]
  exact (DirichletCharacter.differentiable_riemannSiegelTheta
    MulChar.zmodFiveQuarticChar).add_const _

/-- `DavenportHeilbronn.theta` is everywhere continuous. -/
theorem continuous_theta : Continuous theta := differentiable_theta.continuous

/-- `DavenportHeilbronn.theta t → +∞` as `t → +∞`. -/
theorem tendsto_theta_atTop : Tendsto theta atTop atTop :=
  ((DirichletCharacter.tendsto_riemannSiegelTheta_atTop
    MulChar.zmodFiveQuarticChar).atTop_add tendsto_const_nhds).congr
    fun t ↦ (theta_eq_riemannSiegelTheta_add t).symm

/-- The **Hardy-type real function** $Z_{DH}(t)$ attached to the Davenport--Heilbronn function:
$Z_{DH}(t) := \frac{\mathrm{Re}(\xi_{DH}(1/2 + it))}{\lvert (\pi/5)^{-(1/2 + it)/2}
\Gamma((3/2 + it)/2) \rvert}$. -/
noncomputable def hardyZ (t : ℝ) : ℝ :=
  (completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).re /
    ‖((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
      Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)‖

theorem hardyZ_def (t : ℝ) :
    hardyZ t =
      (completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).re /
        ‖((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
          Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)‖ := (rfl)

/-- **Polar factorization on the critical line**:
$e^{i\theta_{DH}(t)} D(1/2 + it) = Z_{DH}(t)$. -/
theorem exp_I_theta_mul_davenportHeilbronn (t : ℝ) :
    Complex.exp (I * (theta t : ℂ)) * davenportHeilbronn (1 / 2 + (t : ℂ) * I) =
      (hardyZ t : ℂ) := by
  set F : ℂ := ((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
    Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)
  have hcomp : completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I) =
      F * davenportHeilbronn (1 / 2 + (t : ℂ) * I) :=
    completedDavenportHeilbronn_eq_cpow_mul_Gamma_mul_of_re_pos (by simp)
  have hreal : ((completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).re : ℂ) =
      completedDavenportHeilbronn (1 / 2 + (t : ℂ) * I) :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
      (im_completedDavenportHeilbronn_criticalLine t))
  rw [hardyZ_def, Complex.ofReal_div, hreal, hcomp, ← div_mul_eq_mul_div, theta_def,
    ← archFactor_div_norm t]

/-- Modulus identity: `|hardyZ t| = ‖davenportHeilbronn (1 / 2 + t * I)‖`. -/
theorem abs_hardyZ (t : ℝ) : |hardyZ t| = ‖davenportHeilbronn (1 / 2 + (t : ℂ) * I)‖ := by
  have h := congrArg (‖·‖) (exp_I_theta_mul_davenportHeilbronn t)
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.symm

/-- Zero characterization on the critical line:
`hardyZ t = 0 ↔ davenportHeilbronn (1 / 2 + t * I) = 0`. -/
theorem hardyZ_eq_zero_iff (t : ℝ) :
    hardyZ t = 0 ↔ davenportHeilbronn (1 / 2 + (t : ℂ) * I) = 0 := by
  rw [← abs_eq_zero, abs_hardyZ, norm_eq_zero]

/-- Evenness of `hardyZ`: `hardyZ (-t) = hardyZ t`. -/
@[simp]
theorem hardyZ_neg (t : ℝ) : hardyZ (-t) = hardyZ t := by
  have h1 := exp_I_theta_mul_davenportHeilbronn (-t)
  have h2 := congrArg conj (exp_I_theta_mul_davenportHeilbronn t)
  rw [map_mul, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal, conj_ofReal] at h2
  have harg : conj (1 / 2 + ((-t : ℝ) : ℂ) * I) = 1 / 2 + (t : ℂ) * I := by
    simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
    push_cast; ring
  have hD : conj (davenportHeilbronn (1 / 2 + (t : ℂ) * I)) =
      davenportHeilbronn (1 / 2 + ((-t : ℝ) : ℂ) * I) := by
    rw [← harg]
    exact davenportHeilbronn_conj (1 / 2 + ((-t : ℝ) : ℂ) * I)
  rw [hD] at h2
  have hexp : Complex.exp (I * (theta (-t) : ℂ)) = Complex.exp (-I * (theta t : ℂ)) := by
    rw [theta_neg]; congr 1; push_cast; ring
  rw [hexp, h2] at h1
  exact Complex.ofReal_injective h1.symm

/-- `DavenportHeilbronn.hardyZ` is everywhere real-differentiable. -/
theorem differentiable_hardyZ : Differentiable ℝ hardyZ := by
  have hcomp : Differentiable ℝ (fun t : ℝ ↦ (hardyZ t : ℂ)) := by
    have heq : (fun t : ℝ ↦ (hardyZ t : ℂ)) =
        fun t : ℝ ↦ Complex.exp (I * (theta t : ℂ)) * davenportHeilbronn (1 / 2 + (t : ℂ) * I) :=
      funext fun t ↦ (exp_I_theta_mul_davenportHeilbronn t).symm
    rw [heq]
    have hθ : Differentiable ℝ (fun t : ℝ ↦ Complex.exp (I * (theta t : ℂ))) := fun t ↦ by
      have hexp : DifferentiableAt ℝ Complex.exp (I * (theta t : ℂ)) :=
        (Complex.differentiable_exp (𝕜 := ℂ) (I * (theta t : ℂ))).restrictScalars ℝ
      have harg : DifferentiableAt ℝ (fun u : ℝ ↦ I * (theta u : ℂ)) t :=
        (Complex.ofRealCLM.differentiableAt.comp t (differentiable_theta t)).const_mul I
      exact hexp.comp t harg
    have hD : Differentiable ℝ (fun t : ℝ ↦ davenportHeilbronn (1 / 2 + (t : ℂ) * I)) := fun t ↦ by
      have hd : DifferentiableAt ℝ davenportHeilbronn (1 / 2 + (t : ℂ) * I) :=
        (differentiable_davenportHeilbronn (1 / 2 + (t : ℂ) * I)).restrictScalars ℝ
      have harg : DifferentiableAt ℝ (fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I) t :=
        (differentiableAt_const (1 / 2 : ℂ)).add (Complex.ofRealCLM.differentiableAt.mul_const I)
      exact hd.comp t harg
    exact hθ.mul hD
  have hre : hardyZ = fun t : ℝ ↦ ((hardyZ t : ℂ)).re := funext fun t ↦ (ofReal_re _).symm
  rw [hre]
  exact fun t ↦ (Complex.reCLM.differentiableAt (x := (hardyZ t : ℂ))).comp t (hcomp t)

/-- `DavenportHeilbronn.hardyZ` is everywhere continuous. -/
theorem continuous_hardyZ : Continuous hardyZ := differentiable_hardyZ.continuous

/-- The normalized **Davenport--Heilbronn core function** $Z_0^{DH}(t)$ on the critical line. -/
noncomputable def coreZ (t : ℝ) : ℝ :=
  (coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).re /
    ‖((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
      Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)‖

theorem coreZ_def (t : ℝ) :
    coreZ t =
      (coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).re /
        ‖((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
          Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)‖ := (rfl)

/-- Exact cosine formula for the normalized core: $Z_0^{DH}(t) = \cos(\theta_{DH}(t))$. -/
theorem coreZ_eq_cos_theta (t : ℝ) : coreZ t = Real.cos (theta t) := by
  set F : ℂ := ((Real.pi : ℂ) / 5) ^ (-(1 / 2 + (t : ℂ) * I) / 2) *
    Complex.Gamma ((1 + (1 / 2 + (t : ℂ) * I)) / 2)
  have hFconj : ((Real.pi : ℂ) / 5) ^ (((1 / 2 + (t : ℂ) * I) - 1) / 2) *
      Complex.Gamma ((2 - (1 / 2 + (t : ℂ) * I)) / 2) = conj F := by
    have h1 : (((1 / 2 + (t : ℂ) * I) - 1) / 2) = conj (-(1 / 2 + (t : ℂ) * I) / 2) := by
      simp only [map_div₀, map_neg, map_add, map_mul, map_one, map_ofNat, conj_ofReal, conj_I]
      ring
    have h2 : ((2 - (1 / 2 + (t : ℂ) * I)) / 2) = conj ((1 + (1 / 2 + (t : ℂ) * I)) / 2) := by
      simp only [map_div₀, map_add, map_mul, map_one, map_ofNat, conj_ofReal, conj_I]
      ring
    rw [h1, h2, ← cpow_pi_div_five_conj, Complex.Gamma_conj, ← map_mul]
  have hcore : (coreDavenportHeilbronn (1 / 2 + (t : ℂ) * I)).re = F.re := by
    rw [coreDavenportHeilbronn_def, hFconj]
    change ((1 / 2 : ℂ) * (F + conj F)).re = F.re
    rw [Complex.add_conj, show (1 / 2 : ℂ) * ((2 * F.re : ℝ) : ℂ) = (F.re : ℂ) by
      push_cast; ring, ofReal_re]
  have hphase := congrArg Complex.re (archFactor_div_norm t)
  rw [mul_comm I, Complex.exp_mul_I, add_re, ← Complex.ofReal_cos, ofReal_re,
    ← Complex.ofReal_sin, mul_I_re, ofReal_im, neg_zero, add_zero] at hphase
  have hdiv_re : (F / (‖F‖ : ℂ)).re = F.re / ‖F‖ := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      div_eq_mul_inv]
  rw [coreZ_def, hcore, ← hdiv_re, theta_def]
  exact hphase

/-- A real height `g` is a **Davenport--Heilbronn Gram point of index `m : ℤ`** if
`theta g = m * π`. -/
def IsGramPoint (m : ℤ) (g : ℝ) : Prop := theta g = (m : ℝ) * Real.pi

theorem isGramPoint_def (m : ℤ) (g : ℝ) :
    IsGramPoint m g = (theta g = (m : ℝ) * Real.pi) := (rfl)

@[simp, grind =]
theorem isGramPoint_iff (m : ℤ) (g : ℝ) :
    IsGramPoint m g ↔ theta g = (m : ℝ) * Real.pi := Iff.rfl

/-- At a Davenport--Heilbronn Gram point of index `m`, `exp (I * theta g) = (-1)^m`. -/
theorem exp_I_theta_of_isGramPoint {m : ℤ} {g : ℝ} (hg : IsGramPoint m g) :
    Complex.exp (I * (theta g : ℂ)) = (-1 : ℂ) ^ m := by
  rw [(isGramPoint_iff m g).mp hg,
    show I * (((m : ℝ) * Real.pi : ℝ) : ℂ) = (m : ℂ) * ((Real.pi : ℂ) * I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- At a Davenport--Heilbronn Gram point of index `m`,
`D(1/2 + ig) = (-1)^m * Z_{DH}(g)`. -/
theorem davenportHeilbronn_of_isGramPoint {m : ℤ} {g : ℝ} (hg : IsGramPoint m g) :
    davenportHeilbronn (1 / 2 + (g : ℂ) * I) = (((-1 : ℝ) ^ m * hardyZ g : ℝ) : ℂ) := by
  have h := exp_I_theta_mul_davenportHeilbronn g
  rw [exp_I_theta_of_isGramPoint hg] at h
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show m + m = 2 * m by ring, zpow_mul]; norm_num
  calc davenportHeilbronn (1 / 2 + (g : ℂ) * I)
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * davenportHeilbronn (1 / 2 + (g : ℂ) * I) := by
        rw [hsq, one_mul]
    _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * davenportHeilbronn (1 / 2 + (g : ℂ) * I)) := by ring
    _ = (-1 : ℂ) ^ m * (hardyZ g : ℂ) := by rw [h]
    _ = (((-1 : ℝ) ^ m * hardyZ g : ℝ) : ℂ) := by push_cast; rfl

/-- At a Davenport--Heilbronn Gram point of index `m`,
`Re(D(1/2 + ig)) = (-1)^m * Z_{DH}(g)`. -/
theorem re_davenportHeilbronn_of_isGramPoint {m : ℤ} {g : ℝ} (hg : IsGramPoint m g) :
    (davenportHeilbronn (1 / 2 + (g : ℂ) * I)).re = (-1 : ℝ) ^ m * hardyZ g := by
  rw [davenportHeilbronn_of_isGramPoint hg, ofReal_re]

/-- **Gram's law sign-change detection** for the Davenport--Heilbronn function:
consecutive Gram points with the same strict sign of `Re(D(1/2 + ig))` enclose a critical-line
zero of `D`. -/
theorem exists_davenportHeilbronn_zero_Ioo_of_isGramPoint {m : ℤ} {g₁ g₂ : ℝ} (hlt : g₁ < g₂)
    (hg₁ : IsGramPoint m g₁) (hg₂ : IsGramPoint (m + 1) g₂)
    (hsign : 0 < (davenportHeilbronn (1 / 2 + (g₁ : ℂ) * I)).re *
      (davenportHeilbronn (1 / 2 + (g₂ : ℂ) * I)).re) :
    ∃ t ∈ Set.Ioo g₁ g₂, davenportHeilbronn (1 / 2 + (t : ℂ) * I) = 0 := by
  rw [re_davenportHeilbronn_of_isGramPoint hg₁, re_davenportHeilbronn_of_isGramPoint hg₂] at hsign
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, ← mul_assoc, ← zpow_add₀ (by norm_num),
      show m + m = 2 * m by ring, zpow_mul]; norm_num
  have hneg : hardyZ g₁ * hardyZ g₂ < 0 := by
    have : ((-1 : ℝ) ^ m * hardyZ g₁) * ((-1 : ℝ) ^ (m + 1) * hardyZ g₂) =
        -(hardyZ g₁ * hardyZ g₂) := by
      calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) * (hardyZ g₁ * hardyZ g₂) := by ring
        _ = -(hardyZ g₁ * hardyZ g₂) := by rw [hsq, neg_one_mul]
    linarith
  have hne : hardyZ g₁ ≠ 0 ∧ hardyZ g₂ ≠ 0 :=
    ⟨fun h ↦ by simp [h] at hneg, fun h ↦ by simp [h] at hneg⟩
  rcases lt_or_gt_of_ne hne.1 with ha | ha
  · have hb : 0 < hardyZ g₂ := by nlinarith
    obtain ⟨t, ht, hz⟩ :=
      intermediate_value_Icc hlt.le continuous_hardyZ.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact ha.ne hz),
      lt_of_le_of_ne ht.2 (by rintro rfl; exact hb.ne' hz)⟩, (hardyZ_eq_zero_iff t).mp hz⟩
  · have hb : hardyZ g₂ < 0 := by nlinarith
    obtain ⟨t, ht, hz⟩ :=
      intermediate_value_Icc' hlt.le continuous_hardyZ.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact ha.ne' hz),
      lt_of_le_of_ne ht.2 (by rintro rfl; exact hb.ne hz)⟩, (hardyZ_eq_zero_iff t).mp hz⟩

/-- Positive witness: `g = 0` is a Davenport--Heilbronn Gram point of index `0`. -/
theorem isGramPoint_zero_zero : IsGramPoint 0 0 := by simp [isGramPoint_iff]

/-- Negative witness: `g = 0` is not a Davenport--Heilbronn Gram point of index `1`. -/
theorem not_isGramPoint_one_zero : ¬ IsGramPoint 1 0 := by
  simp [isGramPoint_iff, Real.pi_ne_zero.symm]

end DavenportHeilbronn
