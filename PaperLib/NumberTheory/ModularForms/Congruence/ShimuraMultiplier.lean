module

public import PaperLib.NumberTheory.GaussSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shimura Half-Integral Weight Theta Multiplier, Slash Operator, and Coset Theta Modularity

infrastructure for Shimura's weight-$1/2$ theta multiplier $\nu(\gamma)$, the
half-integral weight slash operator
$(f \mid_{k/2} \gamma)(\tau) = (c\tau + d)^{-k/2} f(\gamma\tau)$, and Shimura's weight-$1/2$
modularity functional equation for coset theta series:

1. **Odd fourth-root sign and extended Jacobi symbol**: `ModularForm.epsilonOdd`,
   `ModularForm.shimuraJacobi`, congruence invariance modulo $4$, bridges to
   `GaussSum.oddGaussSign` and `TauCeti.kroneckerSym`, and Shimura reciprocity invariance
   `ModularForm.shimuraJacobi_eq_of_modEq_four_mul`.
2. **Shimura theta multiplier**: `ModularForm.thetaMultiplier`, fourth-root membership on
   $\Gamma_0(4)$ (`ModularForm.thetaMultiplier_mem_fourth_roots`), fourth-power, cube-self, and
   conjugate laws (`ModularForm.thetaMultiplier_pow_four_eq_one`,
   `ModularForm.thetaMultiplier_cube_mul_self`, `ModularForm.thetaMultiplier_cube_eq_star`), and
   negation invariance of $\nu(\gamma)(c\tau + d)^{1/2}$
   (`ModularForm.thetaMultiplier_neg_mul_denom_cpow`).
3. **Half-integral weight slash operator and theta-splitting functional equation**:
   `ModularForm.halfWeightSLSlash`, linearity, half-weight multiplicativity, compatibility with
   the integral slash `f ∣[k] γ` at even half-weights (`ModularForm.halfWeightSLSlash_two_mul`,
   `ModularForm.halfWeightSLSlash_three_mul_one`), and the Poisson/Jacobi splitting identity for
   $\theta_{a, \beta}(\gamma \cdot \tau)$ (`ModularForm.cosetTheta`,
   `ModularForm.cosetTheta_split_functional_eq`).

## Main declarations

- `ModularForm.epsilonOdd`, `ModularForm.shimuraJacobi`, `ModularForm.thetaMultiplier`,
  `ModularForm.halfWeightSLSlash`.
- `ModularForm.thetaMultiplier_mem_fourth_roots`, `ModularForm.thetaMultiplier_pow_four_eq_one`,
  `ModularForm.thetaMultiplier_cube_mul_self`, `ModularForm.thetaMultiplier_cube_eq_star`,
  `ModularForm.thetaMultiplier_neg`, `ModularForm.thetaMultiplier_neg_mul_denom_cpow`,
  `ModularForm.shimuraJacobi_eq_of_modEq_four_mul`.
- `ModularForm.halfWeightSLSlash_mul`, `ModularForm.halfWeightSLSlash_two_mul`,
  `ModularForm.halfWeightSLSlash_three_mul_one`.
- `ModularForm.cosetTheta`, `ModularForm.cosetTheta_def`, `ModularForm.thetaSeriesOne`,
  `ModularForm.thetaSeriesOne_def`, `ModularForm.summable_cosetTheta`,
  `ModularForm.cosetTheta_split_functional_eq`, `ModularForm.shimura_inner_gauss_sum`,
  `ModularForm.cosetTheta_smul_eq_thetaMultiplier`,
  `ModularForm.thetaSeriesOne_smul_eq_thetaMultiplier`.
- Shared $\mathrm{SL}_2(\mathbb{Z})$ and exponential helpers: `ModularForm.sl_det_eq`,
  `ModularForm.sl_denom_eq`, `ModularForm.sl_denom_neg`, `ModularForm.sl_coe_smul`,
  `ModularForm.sl_neg_smul`, `ModularForm.gamma0_four_dvd_c`, `ModularForm.gamma0_odd_diag`,
  `ModularForm.sl_gcd_c_d`, `ModularForm.gamma0_four_of_four_mul_sq`,
  `ModularForm.ofReal_mul_cpow`, `ModularForm.neg_cpow_half_of_im_pos`,
  `ModularForm.neg_cpow_half_of_im_neg`, `ModularForm.cexp_add_int_mul_two_pi_I`,
  `ModularForm.cpow_half_neg_I_mul_div_of_im_pos`.
-/

public noncomputable section

open Complex Filter Topology Asymptotics
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm CongruenceSubgroup

namespace ModularForm

/-! ### Auxiliary $\mathrm{SL}_2(\mathbb{Z})$, $\Gamma_0(4)$, and Half-Exponent Helpers -/

/-- Determinant identity $a d - b c = 1$ for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem sl_det_eq (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using γ.det_coe

/-- Explicit formula `c * τ + d` for `denom γ τ` on $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem sl_denom_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

/-- Negating $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ negates `denom γ τ`. -/
theorem sl_denom_neg (γ : SL(2, ℤ)) (τ : ℍ) :
    denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -denom (γ : GL (Fin 2) ℝ) τ := by
  rw [sl_denom_eq, sl_denom_eq]; simp; ring

/-- Complex coercion of the fractional linear action `γ • τ` for
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem sl_coe_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / denom (γ : GL (Fin 2) ℝ) τ := by
  rw [UpperHalfPlane.specialLinearGroup_apply, UpperHalfPlane.coe_mk]; simp [UpperHalfPlane.denom]

/-- Negating $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ leaves `γ • τ` unchanged on $\mathbb{H}$. -/
theorem sl_neg_smul (γ : SL(2, ℤ)) (τ : ℍ) : (-γ) • τ = γ • τ := by
  ext; rw [sl_coe_smul, sl_coe_smul, sl_denom_neg]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
  field_simp [denom_ne_zero (γ : GL (Fin 2) ℝ) τ]; ring

/-- For $\gamma \in \Gamma_0(4)$, $4 \mid \gamma_{1, 0}$. -/
theorem gamma0_four_dvd_c {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    (4 : ℤ) ∣ γ 1 0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp hγ

/-- For $\gamma \in \Gamma_0(4)$, both diagonal entries $\gamma_{0, 0}$ and $\gamma_{1, 1}$
are odd. -/
theorem gamma0_odd_diag {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    Odd (γ 0 0) ∧ Odd (γ 1 1) := by
  obtain ⟨k, hk⟩ := gamma0_four_dvd_c hγ; have hdet := sl_det_eq γ; rw [hk] at hdet
  refine ⟨?_, ?_⟩ <;> (by_contra h; obtain ⟨m, hm⟩ := Int.not_odd_iff_even.mp h; rw [hm] at hdet)
  · have : (1 : ℤ) = 2 * (m * γ 1 1 - γ 0 1 * (2 * k)) := by linarith
    omega
  · have : (1 : ℤ) = 2 * (γ 0 0 * m - γ 0 1 * (2 * k)) := by linarith
    omega

/-- Bottom-row entries of any $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ are coprime. -/
theorem sl_gcd_c_d (γ : SL(2, ℤ)) : Int.gcd (γ 1 0) (γ 1 1) = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp ⟨-(γ 0 1), γ 0 0, by linarith [sl_det_eq γ]⟩

/-- Inclusion $\Gamma_0(4 a^2) \subseteq \Gamma_0(4)$ for every $a \in \mathbb{N}$. -/
theorem gamma0_four_of_four_mul_sq {a : ℕ} {σ : SL(2, ℤ)}
    (hσ : σ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2)) : σ ∈ CongruenceSubgroup.Gamma0 4 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hσ ⊢
  exact dvd_trans ⟨(a : ℤ) ^ 2, by push_cast; ring⟩ hσ

/-- Positive real scalars factor out of principal complex powers `(r * z) ^ s`. -/
theorem ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le, add_mul, Complex.exp_add]

/-- Principal square root of `-z` in the upper half-plane: `(-z)^(1/2) = -i * z^(1/2)`. -/
theorem neg_cpow_half_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    (-z) ^ ((1 : ℂ) / 2) = -I * z ^ ((1 : ℂ) / 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hlog : Complex.log (-z) = Complex.log z - π * I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
    push_cast; ring
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr hz0), cpow_def_of_ne_zero hz0, hlog, sub_mul,
    Complex.exp_sub, show π * I * ((1 : ℂ) / 2) = (π / 2 : ℂ) * I by ring,
    Complex.exp_pi_div_two_mul_I]
  field_simp [I_ne_zero]; rw [I_sq]; ring

/-- Principal square root of `-z` in the lower half-plane: `(-z)^(1/2) = i * z^(1/2)`. -/
theorem neg_cpow_half_of_im_neg {z : ℂ} (hz : z.im < 0) :
    (-z) ^ ((1 : ℂ) / 2) = I * z ^ ((1 : ℂ) / 2) := by
  have h := congrArg (I * ·) (neg_cpow_half_of_im_pos (z := -z) (by simpa using hz))
  rw [neg_neg, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at h; exact h.symm

private lemma neg_one_cpow_half : (-1 : ℂ) ^ ((1 : ℂ) / 2) = I := by
  rw [cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log, norm_neg, norm_one,
    Real.log_one, ofReal_zero, zero_add, Complex.arg_neg_one,
    show (π : ℂ) * I * ((1 : ℂ) / 2) = (π / 2 : ℂ) * I by ring, Complex.exp_pi_div_two_mul_I]

/-- Periodicity of `Complex.exp` under integer multiples of $2\pi i$. -/
theorem cexp_add_int_mul_two_pi_I (x : ℂ) (m : ℤ) :
    cexp (x + (m : ℂ) * (2 * π * I)) = cexp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Principal square root evaluation `(-i * (-2 r^2 / z))^(1/2) = (1 + i) r (z^(1/2))⁻¹`
for $r > 0$ and $\mathrm{Im}(z) > 0$. -/
theorem cpow_half_neg_I_mul_div_of_im_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.im) :
    (-I * (-(2 * (r : ℂ) ^ 2) / z)) ^ ((1 : ℂ) / 2) =
      (1 + I) * (r : ℂ) * (z ^ ((1 : ℂ) / 2))⁻¹ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  set s : ℂ := Complex.sqrt z with hs
  have hsre : 0 < s.re := (Complex.sqrt_re_pos_iff z).2 (mem_slitPlane_iff.mpr (Or.inr hz.ne'))
  have hsim : 0 ≤ s.im := Complex.sqrt_im_nonneg hz.le
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsre
  rw [show z ^ ((1 : ℂ) / 2) = s by rw [hs, Complex.sqrt, one_div], one_div,
    ← (show ((1 + I) * (r : ℂ) * s⁻¹) ^ (2 : ℕ) = -I * (-(2 * (r : ℂ) ^ 2) / z) by
      rw [mul_pow, mul_pow, inv_pow, Complex.sq_sqrt]; field_simp [hz0]; ring_nf; rw [I_sq]; ring)]
  refine sq_cpow_two_inv ?_
  rw [show (1 + I) * (r : ℂ) * s⁻¹ = (r : ℂ) * ((1 + I) * s⁻¹) by ring, re_ofReal_mul]
  refine mul_pos hr ?_
  rw [show ((1 + I) * s⁻¹).re = (s.re + s.im) / normSq s by
    simp only [mul_re, add_re, add_im, one_re, one_im, Complex.I_re, Complex.I_im, inv_re, inv_im]
    ring]
  exact div_pos (by linarith) (normSq_pos.mpr hs0)

/-! ### 1. Half-Integral Weight Slash Operator and Shimura Theta Multiplier -/

section MultiplierAndSlash

/-- Shimura's fourth-root sign $\varepsilon_d$: $1$ when $d \equiv 1 \pmod 4$, else $i$. -/
def epsilonOdd (d : ℤ) : ℂ := if d % 4 = 1 then 1 else I

/-- Defining formula for `ModularForm.epsilonOdd`. -/
theorem epsilonOdd_def (d : ℤ) : epsilonOdd d = if d % 4 = 1 then 1 else I := by rfl

@[simp, grind =]
theorem epsilonOdd_of_emod_four_eq_one {d : ℤ} (hd : d % 4 = 1) : epsilonOdd d = 1 :=
  ite_eq_left hd

@[simp, grind =]
theorem epsilonOdd_of_emod_four_eq_three {d : ℤ} (hd : d % 4 = 3) : epsilonOdd d = I :=
  ite_eq_right (by omega)

@[simp, grind =]
theorem epsilonOdd_add_four_mul (d q : ℤ) : epsilonOdd (d + 4 * q) = epsilonOdd d := by
  simp [epsilonOdd_def, show (d + 4 * q) % 4 = d % 4 by omega]

/-- Congruence invariance of `ModularForm.epsilonOdd` modulo $4$. -/
theorem epsilonOdd_congr {d₁ d₂ : ℤ} (h : d₁ ≡ d₂ [ZMOD 4]) : epsilonOdd d₁ = epsilonOdd d₂ := by
  have hmod : d₁ % 4 = d₂ % 4 := h; simp [epsilonOdd_def, hmod]

/-- On odd integers, `ModularForm.epsilonOdd` agrees with `GaussSum.oddGaussSign`. -/
theorem epsilonOdd_eq_oddGaussSign {d : ℤ} (hd : Odd d) :
    epsilonOdd d = GaussSum.oddGaussSign d := by
  obtain ⟨k, rfl⟩ := hd; rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (2 * (r + r) + 1) % 4 = 1 := by omega
    rw [epsilonOdd_of_emod_four_eq_one h1, GaussSum.oddGaussSign_of_emod_four_eq_one h1]
  · have h3 : (2 * (2 * r + 1) + 1) % 4 = 3 := by omega
    rw [epsilonOdd_of_emod_four_eq_three h3, GaussSum.oddGaussSign_of_emod_four_eq_three h3]

private lemma epsilonOdd_neg_and_chi4 {d : ℤ} (hd : Odd d) :
    (epsilonOdd (-d))⁻¹ = -I * (ZMod.χ₄ d : ℂ) * (epsilonOdd d)⁻¹ ∧
      ((ZMod.χ₄ d : ℤ) : ℂ) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := hd; rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (2 * (r + r) + 1) % 4 = 1 := by omega
    have h3 : (-(2 * (r + r) + 1)) % 4 = 3 := by omega
    have hχ : ZMod.χ₄ ((2 * (r + r) + 1 : ℤ) : ZMod 4) = 1 := by
      rw [ZMod.χ₄_int_eq_if_mod_four]; simp [h1]
    rw [hχ, epsilonOdd_of_emod_four_eq_one h1, epsilonOdd_of_emod_four_eq_three h3]; simp
  · have h3 : (2 * (2 * r + 1) + 1) % 4 = 3 := by omega
    have h1 : (-(2 * (2 * r + 1) + 1)) % 4 = 1 := by omega
    have hχ : ZMod.χ₄ ((2 * (2 * r + 1) + 1 : ℤ) : ZMod 4) = -1 := by
      rw [ZMod.χ₄_int_eq_if_mod_four]; simp [h3]
    rw [hχ, epsilonOdd_of_emod_four_eq_three h3, epsilonOdd_of_emod_four_eq_one h1]; simp

/-- `epsilonOdd d` is always nonzero. -/
theorem epsilonOdd_ne_zero (d : ℤ) : epsilonOdd d ≠ 0 := by rw [epsilonOdd_def]; split_ifs <;> simp

@[simp, grind =]
theorem norm_epsilonOdd (d : ℤ) : ‖epsilonOdd d‖ = 1 := by rw [epsilonOdd_def]; split_ifs <;> simp

@[simp, grind =]
theorem epsilonOdd_pow_four (d : ℤ) : epsilonOdd d ^ 4 = 1 := by
  rw [epsilonOdd_def]; split_ifs; · norm_num
  · exact I_pow_four

/-- Shimura's extended Jacobi symbol $\left(\frac{c}{d}\right)$ for signed integer denominators. -/
def shimuraJacobi (c d : ℤ) : ℤ :=
  if 0 < d then jacobiSym c d.toNat
  else if c = 0 then 1
  else if c < 0 then -jacobiSym c (-d).toNat
  else jacobiSym c (-d).toNat

/-- Defining formula for `ModularForm.shimuraJacobi`. -/
theorem shimuraJacobi_def (c d : ℤ) :
    shimuraJacobi c d =
      if 0 < d then jacobiSym c d.toNat
      else if c = 0 then 1
      else if c < 0 then -jacobiSym c (-d).toNat
      else jacobiSym c (-d).toNat := by rfl

@[simp, grind =]
theorem shimuraJacobi_one_right (c : ℤ) : shimuraJacobi c 1 = 1 := by simp [shimuraJacobi_def]

@[simp, grind =]
theorem shimuraJacobi_neg_one_right (c : ℤ) :
    shimuraJacobi c (-1) = if c < 0 then -1 else 1 := by
  rw [shimuraJacobi_def]; by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hcn : c < 0 <;> simp [hc0, hcn]

/-- For odd $d$ with $c \neq 0$ or $d = \pm 1$, `shimuraJacobi c d` equals
`TauCeti.kroneckerSym c d`. -/
theorem shimuraJacobi_eq_kroneckerSym {c d : ℤ} (hd : Odd d) (hcd : c ≠ 0 ∨ d = 1 ∨ d = -1) :
    shimuraJacobi c d = TauCeti.kroneckerSym c d := by
  rw [TauCeti.kroneckerSym_of_odd c hd, shimuraJacobi_def]
  have hd0 : d ≠ 0 := by rintro rfl; exact Int.not_odd_zero hd
  by_cases hpos : 0 < d
  · rw [ite_eq_left hpos, ite_eq_right (by omega), one_mul, show d.toNat = d.natAbs by omega]
  · have hneg : d < 0 := by omega
    rw [ite_eq_right hpos]; by_cases hc0 : c = 0
    · subst hc0; rcases hcd with hne | rfl | rfl
      · exact absurd rfl hne
      · omega
      · simp
    · rw [ite_eq_right hc0, show (-d).toNat = d.natAbs by omega]
      by_cases hcn : c < 0 <;> simp [hcn, hneg]

/-- **Shimura reciprocity invariance**: if $a > 0$, $c = 4 a^2 c'$, and $d_1, d_2$ are odd integers
coprime to $c$ with $4 a c' \mid (d_1 - d_2)$ and $4 \mid (d_1 - d_2)$, then
`epsilonOdd d₁ = epsilonOdd d₂` and `shimuraJacobi c d₁ = shimuraJacobi c d₂`. -/
theorem shimuraJacobi_eq_of_modEq_four_mul {a : ℕ} (ha : 0 < a) (c' : ℤ) {c d₁ d₂ : ℤ}
    (hc : c = 4 * (a : ℤ) ^ 2 * c') (hd₁ : Odd d₁) (hd₂ : Odd d₂)
    (hcop₁ : Int.gcd c d₁ = 1) (hcop₂ : Int.gcd c d₂ = 1)
    (hdvd : 4 * (a : ℤ) * c' ∣ d₁ - d₂) (hdvd4 : (4 : ℤ) ∣ d₁ - d₂) :
    epsilonOdd d₁ = epsilonOdd d₂ ∧ shimuraJacobi c d₁ = shimuraJacobi c d₂ := by
  refine ⟨epsilonOdd_congr (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd4)), ?_⟩
  rcases eq_or_ne c' 0 with rfl | hc'
  · have hc0 : c = 0 := by simpa using hc
    rw [hc0] at hcop₁ hcop₂
    have h1 : d₁.natAbs = 1 := by simpa using hcop₁
    have h2 : d₂.natAbs = 1 := by simpa using hcop₂
    obtain ⟨q, hq⟩ := hdvd4; rw [show d₁ = d₂ by omega]
  · have hc0 : c ≠ 0 := by
      rw [hc]
      exact mul_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr ha.ne'))) hc'
    rw [shimuraJacobi_eq_kroneckerSym hd₁ (Or.inl hc0),
      shimuraJacobi_eq_kroneckerSym hd₂ (Or.inl hc0)]
    have h2a : (2 * (a : ℤ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr ha.ne')
    have hgcd (d : ℤ) (hcop : Int.gcd c d = 1) : (2 * (a : ℤ)).gcd d = 1 := by
      have hdiv : (2 * (a : ℤ)).gcd d ∣ Int.gcd c d :=
        Int.dvd_gcd ((Int.gcd_dvd_left _ _).trans ⟨2 * (a : ℤ) * c', by rw [hc]; ring⟩)
          (Int.gcd_dvd_right _ _)
      rw [hcop] at hdiv; exact Nat.eq_one_of_dvd_one hdiv
    rw [show c = c' * (2 * (a : ℤ)) ^ 2 by rw [hc]; ring,
      TauCeti.kroneckerSym_mul_sq h2a (hgcd d₁ hcop₁),
      TauCeti.kroneckerSym_mul_sq h2a (hgcd d₂ hcop₂)]
    have h4c' : 4 * c' ∣ d₁ - d₂ := dvd_trans ⟨(a : ℤ), by ring⟩ hdvd
    exact TauCeti.kroneckerSym_congr_right_of_odd c' hd₁ (Int.modEq_iff_dvd.mpr h4c').symm

/-- Shimura's weight-$1/2$ multiplier $\nu(\gamma) = \varepsilon_d^{-1}\left(\frac{c}{d}\right)$
for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
def thetaMultiplier (γ : SL(2, ℤ)) : ℂ :=
  (epsilonOdd (γ 1 1))⁻¹ * (shimuraJacobi (γ 1 0) (γ 1 1) : ℂ)

/-- Defining formula for `ModularForm.thetaMultiplier`. -/
theorem thetaMultiplier_def (γ : SL(2, ℤ)) :
    thetaMultiplier γ = (epsilonOdd (γ 1 1))⁻¹ * (shimuraJacobi (γ 1 0) (γ 1 1) : ℂ) := by rfl

@[simp, grind =]
theorem thetaMultiplier_one : thetaMultiplier 1 = 1 := by simp [thetaMultiplier_def]

@[simp, grind =]
theorem thetaMultiplier_T : thetaMultiplier ModularGroup.T = 1 := by
  have h10 : ModularGroup.T 1 0 = 0 := rfl; have h11 : ModularGroup.T 1 1 = 1 := rfl
  simp [thetaMultiplier_def, h10, h11]

@[simp, grind =]
theorem thetaMultiplier_T_zpow (n : ℤ) : thetaMultiplier (ModularGroup.T ^ n) = 1 := by
  simp [thetaMultiplier_def, ModularGroup.coe_T_zpow]

@[simp, grind =]
theorem thetaMultiplier_neg_one : thetaMultiplier (-1) = -I := by
  rw [thetaMultiplier_def, show ((-1 : SL(2, ℤ)) 1 0) = 0 by simp,
    show ((-1 : SL(2, ℤ)) 1 1) = -1 by simp, shimuraJacobi_neg_one_right, ite_eq_right (by omega),
    epsilonOdd_of_emod_four_eq_three (by omega)]; simp

/-- For $\gamma \in \Gamma_0(4)$, `thetaMultiplier γ` lies in $\{1, -1, i, -i\}$. -/
theorem thetaMultiplier_mem_fourth_roots {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaMultiplier γ ∈ ({1, -1, I, -I} : Set ℂ) := by
  have hd : Odd (γ 1 1) := (gamma0_odd_diag hγ).2
  have hgcd : Int.gcd (γ 1 0) (γ 1 1) = 1 := sl_gcd_c_d γ
  have hcd : γ 1 0 ≠ 0 ∨ γ 1 1 = 1 ∨ γ 1 1 = -1 := by
    by_cases hc0 : γ 1 0 = 0
    · rw [hc0, Int.gcd_zero_left] at hgcd; omega
    · exact Or.inl hc0
  have hj_pm : shimuraJacobi (γ 1 0) (γ 1 1) = 1 ∨ shimuraJacobi (γ 1 0) (γ 1 1) = -1 := by
    rw [shimuraJacobi_eq_kroneckerSym hd hcd]
    rcases TauCeti.kroneckerSym_trichotomy (γ 1 0) (γ 1 1) with h0 | h1 | hm1
    · exact absurd h0 (mt TauCeti.kroneckerSym_eq_zero_iff.mp (not_not.mpr hgcd))
    · exact Or.inl h1
    · exact Or.inr hm1
  have heps : epsilonOdd (γ 1 1) = 1 ∨ epsilonOdd (γ 1 1) = I := by
    rw [epsilonOdd_def]; split_ifs <;> simp
  rw [thetaMultiplier_def]; rcases heps with he | he <;> rcases hj_pm with hj | hj <;> simp [he, hj]

/-- For $\gamma \in \Gamma_0(4)$, `thetaMultiplier γ ^ 4 = 1`. -/
theorem thetaMultiplier_pow_four_eq_one {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaMultiplier γ ^ 4 = 1 := by
  rcases thetaMultiplier_mem_fourth_roots hγ with h | h | h | h <;> rw [h]
  · norm_num
  · norm_num
  · exact I_pow_four
  · ring_nf; exact I_pow_four

/-- For $\gamma \in \Gamma_0(4)$, `thetaMultiplier γ ^ 3 * thetaMultiplier γ = 1`. -/
theorem thetaMultiplier_cube_mul_self {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaMultiplier γ ^ 3 * thetaMultiplier γ = 1 := by
  rw [← pow_succ, thetaMultiplier_pow_four_eq_one hγ]

/-- For $\gamma \in \Gamma_0(4)$, `thetaMultiplier γ ^ 3 = star (thetaMultiplier γ)`. -/
theorem thetaMultiplier_cube_eq_star {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaMultiplier γ ^ 3 = star (thetaMultiplier γ) := by
  rcases thetaMultiplier_mem_fourth_roots hγ with h | h | h | h <;> rw [h]
  · norm_num
  · norm_num
  · rw [I_pow_three]; simp
  · simp [pow_succ]

/-- For $\gamma \in \Gamma_0(4)$, `‖thetaMultiplier γ‖ = 1`. -/
theorem norm_thetaMultiplier {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    ‖thetaMultiplier γ‖ = 1 := by
  rcases thetaMultiplier_mem_fourth_roots hγ with h | h | h | h <;> rw [h] <;> simp

/-- For $\gamma \in \Gamma_0(4)$, `thetaMultiplier γ ≠ 0`. -/
theorem thetaMultiplier_ne_zero {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaMultiplier γ ≠ 0 := fun h ↦ by have := norm_thetaMultiplier hγ; simp [h] at this

/-- Negation law for `ModularForm.thetaMultiplier` on $\Gamma_0(4)$. -/
theorem thetaMultiplier_neg {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaMultiplier (-γ) =
      (if 0 < γ 1 0 then I else if γ 1 0 < 0 then -I else -I * (γ 1 1 : ℂ)) *
        thetaMultiplier γ := by
  have hd : Odd (γ 1 1) := (gamma0_odd_diag hγ).2
  have hgcd : Int.gcd (γ 1 0) (γ 1 1) = 1 := sl_gcd_c_d γ
  rw [thetaMultiplier_def, thetaMultiplier_def, show (-γ) 1 0 = -(γ 1 0) by simp,
    show (-γ) 1 1 = -(γ 1 1) by simp]
  by_cases hc0 : γ 1 0 = 0
  · rw [hc0, Int.gcd_zero_left] at hgcd
    rw [hc0, ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]
    rcases (by omega : γ 1 1 = 1 ∨ γ 1 1 = -1) with h | h <;> rw [h] <;> simp
  · have hd_ne : γ 1 1 ≠ 0 := by rintro h; rw [h] at hd; exact Int.not_odd_zero hd
    obtain ⟨heps, hχ2⟩ := epsilonOdd_neg_and_chi4 hd
    rw [heps, shimuraJacobi_eq_kroneckerSym hd.neg (Or.inl (neg_ne_zero.mpr hc0)),
      shimuraJacobi_eq_kroneckerSym hd (Or.inl hc0),
      show -(γ 1 0) = -1 * (γ 1 0) by ring, TauCeti.kroneckerSym_mul_left (by norm_num) hc0 _,
      TauCeti.kroneckerSym_neg_one_left_of_odd hd.neg, Int.cast_neg,
      (show ∀ a : ZMod 4, ZMod.χ₄ (-a) = -ZMod.χ₄ a by decide),
      show -(γ 1 1) = -1 * (γ 1 1) by ring, TauCeti.kroneckerSym_mul_right _ (by norm_num) hd_ne,
      TauCeti.kroneckerSym_neg_one_right]
    by_cases hcpos : 0 < γ 1 0
    · rw [ite_eq_left hcpos, ite_eq_right (by omega : ¬ γ 1 0 < 0)]; push_cast
      linear_combination I * (epsilonOdd (γ 1 1))⁻¹ *
        (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * hχ2
    · have hcneg : γ 1 0 < 0 := by omega
      rw [ite_eq_right hcpos, ite_eq_left hcneg, ite_eq_left hcneg]; push_cast
      linear_combination -I * (epsilonOdd (γ 1 1))⁻¹ *
        (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * hχ2

/-- On $\Gamma_0(4)$, $\nu(\gamma)(c\tau + d)^{1/2}$ is invariant under $\gamma \mapsto -\gamma$. -/
theorem thetaMultiplier_neg_mul_denom_cpow {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    thetaMultiplier (-γ) * (denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) =
      thetaMultiplier γ * (denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) := by
  rw [thetaMultiplier_neg hγ, sl_denom_neg]
  have him : (denom (γ : GL (Fin 2) ℝ) τ).im = (γ 1 0 : ℝ) * τ.im := by
    rw [sl_denom_eq]; simp [Complex.mul_im]
  by_cases hcpos : 0 < γ 1 0
  · rw [ite_eq_left hcpos, neg_cpow_half_of_im_pos
      (by rw [him]; exact mul_pos (Int.cast_pos.mpr hcpos) τ.im_pos)]
    linear_combination thetaMultiplier γ * (denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
      (by rw [mul_neg, I_mul_I, neg_neg] : I * (-I) = 1)
  · by_cases hcneg : γ 1 0 < 0
    · rw [ite_eq_right hcpos, ite_eq_left hcneg, neg_cpow_half_of_im_neg
        (by rw [him]; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hcneg) τ.im_pos)]
      linear_combination thetaMultiplier γ * (denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
        (by rw [neg_mul, I_mul_I, neg_neg] : (-I) * I = 1)
    · have hc0 : γ 1 0 = 0 := by omega
      have hgcd := sl_gcd_c_d γ; rw [hc0, Int.gcd_zero_left] at hgcd
      rw [ite_eq_right hcpos, ite_eq_right hcneg]
      rcases (by omega : γ 1 1 = 1 ∨ γ 1 1 = -1) with hd1 | hdm1
      · rw [hd1, show denom (γ : GL (Fin 2) ℝ) τ = 1 by simp [sl_denom_eq, hc0, hd1],
          neg_one_cpow_half, one_cpow]; ring_nf; rw [I_sq]; ring
      · rw [hdm1, show denom (γ : GL (Fin 2) ℝ) τ = -1 by simp [sl_denom_eq, hc0, hdm1],
          neg_neg, one_cpow, neg_one_cpow_half]; ring

/-- The weight-$k/2$ slash operator:
$(f \mid_{k/2} \gamma)(\tau) = (c\tau + d)^{-k/2} f(\gamma\tau)$. -/
def halfWeightSLSlash (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ * f (γ • τ)

/-- Defining formula for `ModularForm.halfWeightSLSlash`. -/
theorem halfWeightSLSlash_def (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash k γ f τ = ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ * f (γ • τ) :=
  by rfl

@[simp, grind =]
theorem halfWeightSLSlash_one (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash k 1 f τ = f τ := by simp [halfWeightSLSlash_def]

@[simp, grind =]
theorem halfWeightSLSlash_zero (k : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    halfWeightSLSlash k γ 0 τ = 0 := by simp [halfWeightSLSlash_def]

@[simp, grind =]
theorem halfWeightSLSlash_add (k : ℤ) (γ : SL(2, ℤ)) (f g : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash k γ (f + g) τ = halfWeightSLSlash k γ f τ + halfWeightSLSlash k γ g τ := by
  simp [halfWeightSLSlash_def, mul_add]

@[simp, grind =]
theorem halfWeightSLSlash_smul (k : ℤ) (γ : SL(2, ℤ)) (c : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash k γ (c • f) τ = c * halfWeightSLSlash k γ f τ := by
  simp only [halfWeightSLSlash_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem halfWeightSLSlash_neg (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash k γ (-f) τ = -halfWeightSLSlash k γ f τ := by simp [halfWeightSLSlash_def]

@[simp, grind =]
theorem halfWeightSLSlash_sub (k : ℤ) (γ : SL(2, ℤ)) (f g : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash k γ (f - g) τ = halfWeightSLSlash k γ f τ - halfWeightSLSlash k γ g τ := by
  simp [halfWeightSLSlash_def, mul_sub]

/-- Multiplicativity of `halfWeightSLSlash` in the half-weight index. -/
theorem halfWeightSLSlash_mul (k₁ k₂ : ℤ) (γ : SL(2, ℤ)) (f g : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash k₁ γ f τ * halfWeightSLSlash k₂ γ g τ =
      halfWeightSLSlash (k₁ + k₂) γ (f * g) τ := by
  simp only [halfWeightSLSlash_def, Pi.mul_apply]
  have hcp : (denom (γ : GL (Fin 2) ℝ) τ) ^ ((k₁ : ℂ) / 2) *
      (denom (γ : GL (Fin 2) ℝ) τ) ^ ((k₂ : ℂ) / 2) =
      (denom (γ : GL (Fin 2) ℝ) τ) ^ ((((k₁ + k₂ : ℤ) : ℂ)) / 2) := by
    rw [← Complex.cpow_add _ _ (denom_ne_zero (γ : GL (Fin 2) ℝ) τ)]; congr 1; push_cast; ring
  rw [show ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k₁ : ℂ) / 2))⁻¹ * f (γ • τ) *
      (((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k₂ : ℂ) / 2))⁻¹ * g (γ • τ)) =
      ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k₁ : ℂ) / 2) *
        (denom (γ : GL (Fin 2) ℝ) τ) ^ ((k₂ : ℂ) / 2))⁻¹ * (f (γ • τ) * g (γ • τ)) by
    rw [mul_inv]; ring, hcp]

/-- At even half-weight $2 k$, `halfWeightSLSlash (2 * k)` agrees with `f ∣[k] γ`. -/
theorem halfWeightSLSlash_two_mul (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash (2 * k) γ f τ = (f ∣[k] γ) τ := by
  rw [halfWeightSLSlash_def, SL_slash_apply, show (((2 * k : ℤ) : ℂ) / 2) = (k : ℂ) by
    push_cast; ring, Complex.cpow_intCast, zpow_neg, mul_comm]

/-- Product of weight-$3/2$ and weight-$1/2$ slashes equals the weight-$2$ integral slash. -/
theorem halfWeightSLSlash_three_mul_one (γ : SL(2, ℤ)) (f g : ℍ → ℂ) (τ : ℍ) :
    halfWeightSLSlash 3 γ f τ * halfWeightSLSlash 1 γ g τ = ((f * g) ∣[(2 : ℤ)] γ) τ := by
  rw [halfWeightSLSlash_mul, show (3 : ℤ) + 1 = 2 * 2 by norm_num, halfWeightSLSlash_two_mul]

end MultiplierAndSlash

/-! ### 2. Coset Theta Definition and Splitting Functional Equation -/

section ThetaSplitting

/-- The coset theta series
$\theta_{a, \beta}(\tau) = \sum_{k \in \mathbb{Z}} q^{(a k + \beta)^2}$. -/
def cosetTheta (a : ℕ) (β : ℤ) (τ : ℍ) : ℂ :=
  ∑' k : ℤ, cexp (2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 * (τ : ℂ))

/-- Defining series formula for `ModularForm.cosetTheta`. -/
theorem cosetTheta_def (a : ℕ) (β : ℤ) (τ : ℍ) :
    cosetTheta a β τ = ∑' k : ℤ, cexp (2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 * (τ : ℂ)) :=
  by rfl

private lemma cosetTheta_term_eq_jacobiTheta₂_term (a : ℕ) (β : ℤ) (τ : ℍ) (k : ℤ) :
    cexp (2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 * (τ : ℂ)) =
      cexp (2 * π * I * (β : ℂ) ^ 2 * (τ : ℂ)) *
        jacobiTheta₂_term k (2 * (a : ℂ) * (β : ℂ) * (τ : ℂ)) (2 * (a : ℂ) ^ 2 * (τ : ℂ)) := by
  rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma im_two_mul_sq_mul_pos {a : ℕ} (ha : 0 < a) (τ : ℍ) :
    0 < (2 * (a : ℂ) ^ 2 * (τ : ℂ)).im := by
  rw [show 2 * (a : ℂ) ^ 2 * (τ : ℂ) = ((2 * (a : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring,
    im_ofReal_mul]
  exact mul_pos (by positivity) τ.im_pos

/-- For $a > 0$, the series defining `cosetTheta a β τ` is summable at every
$\tau \in \mathbb{H}$. -/
theorem summable_cosetTheta {a : ℕ} (ha : 0 < a) (β : ℤ) (τ : ℍ) :
    Summable (fun k : ℤ ↦ cexp (2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 * (τ : ℂ))) := by
  simp_rw [cosetTheta_term_eq_jacobiTheta₂_term]
  exact ((summable_jacobiTheta₂_term_iff _ _).mpr (im_two_mul_sq_mul_pos ha τ)).mul_left _

/-- Functional equation splitting `cosetTheta a β (γ • τ)` over residue classes modulo `N`
when `γ 1 0 = cN > 0` divides `2 * a * N` and `a^2 * N^2`. -/
theorem cosetTheta_split_functional_eq {a N cN : ℕ} (ha : 0 < a) (hN : 0 < N)
    (hcN : 0 < cN) (β : ℤ) {γ : SL(2, ℤ)} (hc : γ 1 0 = (cN : ℤ))
    (hdvd1 : cN ∣ 2 * a * N) (hdvd2 : cN ∣ a ^ 2 * N ^ 2) (τ : ℍ) :
    cosetTheta a β (γ • τ) =
      ((Real.sqrt cN : ℂ) / ((1 + I) * (a : ℂ) * (N : ℂ))) *
        (denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
        ∑ r : Fin N,
          cexp (2 * π * I * (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ)) *
          jacobiTheta₂ (((((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ)) / ((a : ℂ) * (N : ℂ)))
            ((cN : ℂ) * denom (γ : GL (Fin 2) ℝ) τ / (2 * (a : ℂ) ^ 2 * (N : ℂ) ^ 2)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc0 : (cN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcN.ne'
  have hz0 : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero (γ : GL (Fin 2) ℝ) τ
  have hzim : 0 < (denom (γ : GL (Fin 2) ℝ) τ).im := by
    rw [sl_denom_eq, hc, Int.cast_natCast, add_im, ← ofReal_natCast, im_ofReal_mul,
      Complex.intCast_im, add_zero, UpperHalfPlane.coe_im]
    exact mul_pos (Nat.cast_pos.mpr hcN) τ.im_pos
  have hγ_split : ((γ • τ : ℍ) : ℂ) =
      (γ 0 0 : ℂ) / (cN : ℂ) - 1 / ((cN : ℂ) * denom (γ : GL (Fin 2) ℝ) τ) := by
    rw [sl_coe_smul, eq_sub_iff_add_eq]
    have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (cN : ℂ) = 1 := by
      have := sl_det_eq γ; rw [hc] at this; exact_mod_cast this
    field_simp [hc0, hz0]
    rw [show denom (γ : GL (Fin 2) ℝ) τ = (cN : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) by
      rw [sl_denom_eq, hc, Int.cast_natCast]]
    linear_combination -hdet
  set T : ℂ :=
    -(2 * (a : ℂ) ^ 2 * (N : ℂ) ^ 2) / ((cN : ℂ) * denom (γ : GL (Fin 2) ℝ) τ) with hT_def
  have hT0 : T ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha0)) (pow_ne_zero 2 hN0)))
    (mul_ne_zero hc0 hz0)
  have hT_inv :
      -1 / T = (cN : ℂ) * denom (γ : GL (Fin 2) ℝ) τ / (2 * (a : ℂ) ^ 2 * (N : ℂ) ^ 2) := by
    rw [hT_def]; field_simp [hc0, hz0, ha0, hN0]
  have hsqrt : (-I * T) ^ ((1 : ℂ) / 2) =
      (1 + I) * ((a : ℂ) * (N : ℂ) / (Real.sqrt cN : ℂ)) *
        ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2))⁻¹ := by
    set R : ℝ := (a : ℝ) * (N : ℝ) / Real.sqrt cN with hR
    have hRpos : 0 < R := div_pos (mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hN))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hcN))
    have hTeq : T = -(2 * (R : ℂ) ^ 2) / denom (γ : GL (Fin 2) ℝ) τ := by
      have hRsq : (R : ℂ) ^ 2 = (a : ℂ) ^ 2 * (N : ℂ) ^ 2 / (cN : ℂ) := by
        rw [hR]; push_cast
        rw [div_pow, mul_pow, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg cN), ofReal_natCast]
      rw [hT_def, hRsq]; field_simp [hc0, hz0]
    rw [hTeq, cpow_half_neg_I_mul_div_of_im_pos hRpos hzim, hR]; push_cast; rfl
  obtain ⟨m1, hm1⟩ := hdvd1; obtain ⟨m2, hm2⟩ := hdvd2
  rw [cosetTheta_def, TauCeti.tsum_int_eq_sum_fin_tsum (summable_cosetTheta ha β (γ • τ)) N]
  have hinner (r : Fin N) :
      ∑' q : ℤ, cexp (2 * π * I * (((a : ℤ) * (q * (N : ℤ) + (r : ℕ)) + β : ℤ) : ℂ) ^ 2 *
          ((γ • τ : ℍ) : ℂ)) =
        (1 / (-I * T) ^ ((1 : ℂ) / 2)) *
          cexp (2 * π * I * (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ)) *
          jacobiTheta₂ (((((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ)) / ((a : ℂ) * (N : ℂ))) (-1 / T) := by
    set ξ : ℂ := (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) / ((a : ℂ) * (N : ℂ)) with hξ
    have hterm (q : ℤ) :
        cexp (2 * π * I * (((a : ℤ) * (q * (N : ℤ) + (r : ℕ)) + β : ℤ) : ℂ) ^ 2 *
            ((γ • τ : ℍ) : ℂ)) =
          cexp (2 * π * I * (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ)) *
            cexp (π * I * T * ξ ^ 2) * jacobiTheta₂_term q (T * ξ) T := by
      have hm1Z : (2 * (a : ℤ) * (N : ℤ)) = (cN : ℤ) * (m1 : ℤ) := by exact_mod_cast hm1
      have hm2Z : ((a : ℤ) ^ 2 * (N : ℤ) ^ 2) = (cN : ℤ) * (m2 : ℤ) := by exact_mod_cast hm2
      let Mq : ℤ := (m2 : ℤ) * q ^ 2 + (m1 : ℤ) * q * ((a : ℤ) * (r : ℕ) + β)
      have hsqZ : ((a : ℤ) * (q * (N : ℤ) + (r : ℕ)) + β) ^ 2 =
          ((a : ℤ) * (r : ℕ) + β) ^ 2 + (cN : ℤ) * Mq := by
        dsimp only [Mq]; linear_combination q ^ 2 * hm2Z + q * ((a : ℤ) * (r : ℕ) + β) * hm1Z
      have hsqC : (((a : ℤ) * (q * (N : ℤ) + (r : ℕ)) + β : ℤ) : ℂ) ^ 2 =
          (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 + (cN : ℂ) * (Mq : ℂ) := by exact_mod_cast hsqZ
      have hphase : cexp (2 * π * I * (((a : ℤ) * (q * (N : ℤ) + (r : ℕ)) + β : ℤ) : ℂ) ^ 2 *
          ((γ 0 0 : ℂ) / (cN : ℂ))) =
          cexp (2 * π * I * (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ)) := by
        rw [hsqC, show 2 * π * I * ((((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 + (cN : ℂ) * (Mq : ℂ)) *
            ((γ 0 0 : ℂ) / (cN : ℂ)) =
            2 * π * I * (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ) +
              ((γ 0 0 * Mq : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp [hc0],
          cexp_add_int_mul_two_pi_I]
      rw [hγ_split, mul_sub, sub_eq_add_neg, Complex.exp_add, hphase, jacobiTheta₂_term,
        mul_assoc (cexp _)]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      have hsq' : (((a : ℤ) * (q * (N : ℤ) + (r : ℕ)) + β : ℤ) : ℂ) =
          (a : ℂ) * (N : ℂ) * ((q : ℂ) + ξ) := by
        rw [hξ]; push_cast; field_simp [ha0, hN0]; ring
      rw [hsq', mul_pow, hT_def]
      field_simp [hc0, hz0, ha0, hN0]; ring
    rw [tsum_congr hterm, tsum_mul_left, ← jacobiTheta₂, jacobiTheta₂_functional_equation,
      mul_div_cancel_left₀ _ hT0]
    have hcancel : cexp (π * I * T * ξ ^ 2) * cexp (-π * I * (T * ξ) ^ 2 / T) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; field_simp [hT0]; ring
    linear_combination
      (1 / (-I * T) ^ ((1 : ℂ) / 2) *
        cexp (2 * π * I * (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ)) *
        jacobiTheta₂ ξ (-1 / T)) * hcancel
  simp_rw [hinner, hT_inv, mul_assoc, ← Finset.mul_sum, ← mul_assoc]
  congr 1; rw [hsqrt]
  have h1I : (1 + I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hsqc : (Real.sqrt cN : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hcN)).ne'
  have hdz : (denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  field_simp [h1I, ha0, hN0, hsqc, hdz]

/-- Inner quadratic Gauss sum evaluation appearing in Shimura's coset theta transformation law. -/
theorem shimura_inner_gauss_sum {a c₀ : ℕ} (ha : 0 < a) (hc₀ : 0 < c₀) (α y : ℤ)
    (hcop : Nat.Coprime α.natAbs (4 * a ^ 2 * c₀)) :
    ∑ r : Fin (2 * a * c₀),
        cexp (2 * π * I * (α : ℂ) * (((a : ℤ) * (r : ℕ) + y : ℤ) : ℂ) ^ 2 /
          ((4 * a ^ 2 * c₀ : ℕ) : ℂ)) =
      if (a : ℤ) ∣ y then
        (1 + I) / 2 * (Real.sqrt (4 * a ^ 2 * c₀ : ℕ) : ℂ) *
          (GaussSum.oddGaussSign α)⁻¹ * (TauCeti.kroneckerSym ((4 * c₀ : ℕ) : ℤ) α : ℂ)
      else 0 := by
  set N := 2 * a * c₀; have hN : 0 < N := by positivity
  have : NeZero N := ⟨hN.ne'⟩
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hc₀0 : (c₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₀.ne'
  let term : ℤ → ℂ := fun r ↦
    cexp (2 * π * I * (α : ℂ) * (((a : ℤ) * r + y : ℤ) : ℂ) ^ 2 / ((4 * a ^ 2 * c₀ : ℕ) : ℂ))
  have hperN (r q : ℤ) : term (r + q * (N : ℤ)) = term r := by
    dsimp only [term]
    rw [← cexp_add_int_mul_two_pi_I _
      (-(α * (q * ((a : ℤ) * r + y) + (a : ℤ) ^ 2 * (c₀ : ℤ) * q ^ 2)))]
    congr 1; dsimp only [N]; push_cast; field_simp [ha0, hc₀0]; ring
  have hshift (s : ℤ) : ∑ r : Fin N, term (r : ℕ) = ∑ r : Fin N, term ((r : ℕ) + s) := by
    have hbij (g : ℤ → ℂ) : ∑ r : Fin N, g (r : ℕ) = ∑ x : ZMod N, g (x.val : ℤ) :=
      Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun r ↦ by
        simp [ZMod.finEquiv_apply, ZMod.val_natCast_of_lt r.isLt]
    rw [hbij term, hbij (fun z ↦ term (z + s)), ← Equiv.sum_comp (Equiv.addRight (s : ZMod N))]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    obtain ⟨q, hq⟩ := ((ZMod.intCast_eq_intCast_iff _ _ N).mp (by simp) :
      ((x + (s : ZMod N)).val : ℤ) ≡ (x.val : ℤ) + s [ZMOD N]).symm.dvd
    simp only [Equiv.coe_addRight]
    rw [show ((x + (s : ZMod N)).val : ℤ) = ((x.val : ℤ) + s) + q * (N : ℤ) by linarith]
    exact hperN _ q
  change ∑ r : Fin N, term (r : ℕ) = _
  split_ifs with hdvd
  · obtain ⟨y₀, rfl⟩ := hdvd; rw [hshift (-y₀)]
    let g : ℕ → ℂ := fun r ↦ cexp (2 * π * I * (α : ℂ) * ((r : ℂ) ^ 2) / ((4 * c₀ : ℕ) : ℂ))
    have hg_per (r k : ℕ) : g (2 * c₀ * k + r) = g r := by
      dsimp only [g]
      rw [← cexp_add_int_mul_two_pi_I _ (-(α * ((c₀ : ℤ) * (k : ℤ) ^ 2 + (k : ℤ) * (r : ℤ))))]
      congr 1; push_cast; field_simp [hc₀0]; ring
    have hsum_N : ∑ r : Fin N, term ((r : ℕ) + -y₀) = ∑ r ∈ Finset.range N, g r := by
      rw [show ∑ r : Fin N, term ((r : ℕ) + -y₀) = ∑ r : Fin N, g r from
        Finset.sum_congr rfl fun r _ ↦ by
          dsimp only [term, g]; congr 1; push_cast; field_simp [ha0, hc₀0]; ring,
        Fin.sum_univ_eq_sum_range]
    have hdouble : 2 * ∑ r ∈ Finset.range N, g r = ∑ r ∈ Finset.range (4 * c₀ * a), g r := by
      rw [show 4 * c₀ * a = N + N by dsimp [N]; ring, Finset.sum_range_add,
        show ∑ r ∈ Finset.range N, g (N + r) = ∑ r ∈ Finset.range N, g r from
          Finset.sum_congr rfl fun r _ ↦ by
            rw [show N + r = 2 * c₀ * a + r by dsimp [N]; ring, hg_per]]; ring
    have hfold : ∑ r ∈ Finset.range (4 * c₀ * a), g r =
        (a : ℂ) * GaussSum.genQuadGaussSum α 0 ((4 * c₀ : ℕ) : ℤ) := by
      rw [Finset.sum_range_mul_eq_sum_sum, GaussSum.genQuadGaussSum_def, Int.natAbs_natCast,
        Int.cast_natCast]
      have h4 (k r : ℕ) : g (4 * c₀ * k + r) = g r := by
        rw [show 4 * c₀ * k + r = 2 * c₀ * (2 * k) + r by ring, hg_per]
      simp_rw [h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by dsimp [g]; congr 1; push_cast; ring
    have hgauss := GaussSum.genQuadGaussSum_zero_linear_of_mod_four_eq_zero
      (by positivity : 0 < 4 * c₀) (by omega) (hcop.coprime_dvd_right ⟨a ^ 2, by ring⟩)
    have hsqrt_eq : (Real.sqrt (4 * a ^ 2 * c₀ : ℕ) : ℂ) =
        (a : ℂ) * (Real.sqrt (4 * c₀ : ℕ) : ℂ) := by
      rw [show ((4 * a ^ 2 * c₀ : ℕ) : ℝ) = ((a : ℝ) ^ 2) * ((4 * c₀ : ℕ) : ℝ) by push_cast; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg a), ofReal_mul, ofReal_natCast]
    rw [hsum_N, show ∑ r ∈ Finset.range N, g r =
      (1 / 2 : ℂ) * (2 * ∑ r ∈ Finset.range N, g r) by ring, hdouble, hfold, hgauss, hsqrt_eq]
    ring
  · have hshift2 := hshift (2 * (c₀ : ℤ))
    have hmul_term (r : Fin N) : term ((r : ℕ) + 2 * (c₀ : ℤ)) =
        cexp (2 * π * I * (α : ℂ) * (y : ℂ) / (a : ℂ)) * term (r : ℕ) := by
      dsimp only [term]
      rw [← Complex.exp_add, ← cexp_add_int_mul_two_pi_I _ (-(α * ((r : ℤ) + (c₀ : ℤ))))]
      congr 1; push_cast; field_simp [ha0, hc₀0]; ring
    simp_rw [hmul_term, ← Finset.mul_sum] at hshift2
    have hζ_ne : cexp (2 * π * I * (α : ℂ) * (y : ℂ) / (a : ℂ)) ≠ 1 := by
      intro h1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hdiv : ((α * y : ℤ) : ℂ) = ((k * (a : ℤ) : ℤ) : ℂ) := by
        have hk' : 2 * π * I * (((α : ℂ) * (y : ℂ)) / (a : ℂ)) = 2 * π * I * (k : ℂ) := by
          linear_combination hk
        push_cast; exact (div_eq_iff ha0).mp (mul_left_cancel₀ h2piI hk')
      have hdivZ : (a : ℤ) ∣ α * y := ⟨k, by
        have : α * y = k * (a : ℤ) := by exact_mod_cast hdiv
        linarith⟩
      have hcop_a : IsCoprime (a : ℤ) α := Int.isCoprime_iff_gcd_eq_one.mpr <| by
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm]
        exact (hcop.coprime_dvd_right ⟨4 * a * c₀, by ring⟩).gcd_eq_one
      exact hdvd (hcop_a.dvd_of_dvd_mul_left hdivZ)
    have hzero : (1 - cexp (2 * π * I * (α : ℂ) * (y : ℂ) / (a : ℂ))) *
        ∑ r : Fin N, term (r : ℕ) = 0 := by linear_combination hshift2
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ_ne.symm)

private lemma cosetTheta_vadd_int' (a : ℕ) (β : ℤ) (m : ℤ) (τ : ℍ) :
    cosetTheta a β ((m : ℝ) +ᵥ τ) = cosetTheta a β τ := by
  rw [cosetTheta_def, cosetTheta_def]
  exact tsum_congr fun k ↦ by
    rw [UpperHalfPlane.coe_vadd, show 2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 *
        (((m : ℝ) : ℂ) + (τ : ℂ)) =
        2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 * (τ : ℂ) +
          ((((a : ℤ) * k + β) ^ 2 * m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      cexp_add_int_mul_two_pi_I]

private lemma cosetTheta_neg' (a : ℕ) (β : ℤ) (τ : ℍ) :
    cosetTheta a (-β) τ = cosetTheta a β τ := by
  rw [cosetTheta_def, cosetTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k ↦ by congr 1; simp only [Equiv.neg_apply]; push_cast; ring

/-- The unary weight-$1/2$ theta series $\theta(\tau) = \sum_{k \in \mathbb{Z}} q^{k^2}$. -/
def thetaSeriesOne (τ : ℍ) : ℂ := cosetTheta 1 0 τ

/-- Defining formula for `ModularForm.thetaSeriesOne`. -/
theorem thetaSeriesOne_def (τ : ℍ) : thetaSeriesOne τ = cosetTheta 1 0 τ := by rfl

private lemma cosetTheta_smul_pos_c {a : ℕ} (ha : 0 < a) (β : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2)) (hγc : 0 < γ 1 0) (τ : ℍ) :
    cosetTheta a β (γ • τ) =
      thetaMultiplier γ * (denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
        cosetTheta a (γ 0 0 * β) τ := by
  have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := gamma0_four_of_four_mul_sq hγ
  obtain ⟨c₀Z, hc₀Z⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (4 * a ^ 2)).mp hγ
  have hc₀_pos : 0 < c₀Z := by
    have : (0 : ℤ) < (4 * a ^ 2 : ℕ) := by positivity
    nlinarith
  lift c₀Z to ℕ using hc₀_pos.le with c₀; have hc₀ : 0 < c₀ := by exact_mod_cast hc₀_pos
  set cN := 4 * a ^ 2 * c₀; set N := 2 * a * c₀
  have hc_eq : γ 1 0 = (cN : ℤ) := by dsimp [cN]; push_cast at hc₀Z ⊢; linarith
  have hcN_pos : 0 < cN := by positivity
  have hN_pos : 0 < N := by positivity
  have hsplit := cosetTheta_split_functional_eq ha hN_pos hcN_pos β hc_eq
    ⟨1, by dsimp [cN, N]; ring⟩ ⟨a ^ 2 * c₀, by dsimp [cN, N]; ring⟩ τ
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hc₀0 : (c₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₀.ne'
  have hc0 : (cN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcN_pos.ne'
  have hτ' : (cN : ℂ) * denom (γ : GL (Fin 2) ℝ) τ / (2 * (a : ℂ) ^ 2 * (N : ℂ) ^ 2) =
      2 * (τ : ℂ) + 2 * (γ 1 1 : ℂ) / (cN : ℂ) := by
    rw [sl_denom_eq, hc_eq]; dsimp only [cN, N]; push_cast; field_simp [ha0, hc₀0]; ring
  have hτ'_im : 0 < (2 * (τ : ℂ) + 2 * (γ 1 1 : ℂ) / (cN : ℂ)).im := by
    have : (2 * (γ 1 1 : ℂ) / (cN : ℂ)).im = 0 := by
      rw [show 2 * (γ 1 1 : ℂ) / (cN : ℂ) = (((2 * (γ 1 1 : ℝ) / (cN : ℝ) : ℝ)) : ℂ) by
        push_cast; ring, ofReal_im]
    simp [this, τ.im_pos]
  have hswap :
      ∑ r : Fin N,
        cexp (2 * π * I * (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ)) *
        jacobiTheta₂ (((((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ)) / ((a : ℂ) * (N : ℂ)))
          (2 * (τ : ℂ) + 2 * (γ 1 1 : ℂ) / (cN : ℂ)) =
      ∑' m : ℤ,
        (∑ r : Fin N, cexp (2 * π * I * (γ 0 0 : ℂ) *
          (((a : ℤ) * (r : ℕ) + (β + γ 1 1 * m) : ℤ) : ℂ) ^ 2 / (cN : ℂ))) *
        cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) := by
    simp_rw [jacobiTheta₂, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun r _ ↦
      ((summable_jacobiTheta₂_term_iff _ _).mpr hτ'_im).mul_left _]
    refine tsum_congr fun m ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdet : γ 0 0 * γ 1 1 - 1 = γ 0 1 * (cN : ℤ) := by
      have := sl_det_eq γ; rw [hc_eq] at this; linarith
    let K : ℤ := γ 0 1 * (2 * m * ((a : ℤ) * (r : ℕ) + β) + γ 1 1 * m ^ 2)
    have hquadZ : γ 0 0 * ((a : ℤ) * (r : ℕ) + (β + γ 1 1 * m)) ^ 2 =
        γ 0 0 * ((a : ℤ) * (r : ℕ) + β) ^ 2 + 2 * m * ((a : ℤ) * (r : ℕ) + β) + γ 1 1 * m ^ 2 +
          (cN : ℤ) * K := by
      dsimp only [K]
      linear_combination (2 * m * ((a : ℤ) * (r : ℕ) + β) + γ 1 1 * m ^ 2) * hdet
    have hquadC : (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + (β + γ 1 1 * m) : ℤ) : ℂ) ^ 2 =
        (γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 +
          2 * (m : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) + (γ 1 1 : ℂ) * (m : ℂ) ^ 2 +
          (cN : ℂ) * (K : ℂ) := by exact_mod_cast hquadZ
    have hrhs : cexp (2 * π * I * (γ 0 0 : ℂ) *
          (((a : ℤ) * (r : ℕ) + (β + γ 1 1 * m) : ℤ) : ℂ) ^ 2 / (cN : ℂ)) =
        cexp (2 * π * I * ((γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 +
          2 * (m : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) + (γ 1 1 : ℂ) * (m : ℂ) ^ 2) /
          (cN : ℂ)) := by
      rw [mul_assoc (2 * π * I), hquadC,
        show 2 * π * I * ((γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 +
            2 * (m : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) + (γ 1 1 : ℂ) * (m : ℂ) ^ 2 +
            (cN : ℂ) * (K : ℂ)) / (cN : ℂ) =
          2 * π * I * ((γ 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 +
            2 * (m : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) + (γ 1 1 : ℂ) * (m : ℂ) ^ 2) /
            (cN : ℂ) + (K : ℂ) * (2 * π * I) by field_simp [hc0],
        cexp_add_int_mul_two_pi_I]
    rw [hrhs, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [cN, N]; push_cast; field_simp [ha0, hc₀0]; ring
  have hcop_a : Nat.Coprime (γ 0 0).natAbs cN := by
    have hcopZ : IsCoprime (γ 0 0) cN :=
      ⟨γ 1 1, -(γ 0 1), by have := sl_det_eq γ; rw [hc_eq] at this; linarith⟩
    have h := Int.isCoprime_iff_gcd_eq_one.mp hcopZ
    rw [Nat.coprime_iff_gcd_eq_one]; rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at h
  set C : ℂ := (1 + I) / 2 * (Real.sqrt cN : ℂ) *
    (GaussSum.oddGaussSign (γ 0 0))⁻¹ * (TauCeti.kroneckerSym ((4 * c₀ : ℕ) : ℤ) (γ 0 0) : ℂ)
  have hgauss_m (m : ℤ) : ∑ r : Fin N, cexp (2 * π * I * (γ 0 0 : ℂ) *
      (((a : ℤ) * (r : ℕ) + (β + γ 1 1 * m) : ℤ) : ℂ) ^ 2 / (cN : ℂ)) =
      if (a : ℤ) ∣ β + γ 1 1 * m then C else 0 :=
    shimura_inner_gauss_sum ha hc₀ (γ 0 0) (β + γ 1 1 * m) hcop_a
  rw [hτ', hswap] at hsplit; simp_rw [hgauss_m] at hsplit
  rw [show ∑' m : ℤ, (if (a : ℤ) ∣ β + γ 1 1 * m then C else 0) *
      cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) =
      C * ∑' m : ℤ, if (a : ℤ) ∣ β + γ 1 1 * m then
        cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) else 0 by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by split_ifs <;> ring] at hsplit
  have harith : ((Real.sqrt cN : ℂ) / ((1 + I) * (a : ℂ) * (N : ℂ))) * C = thetaMultiplier γ := by
    have hpref : ((Real.sqrt cN : ℂ) / ((1 + I) * (a : ℂ) * (N : ℂ))) *
        ((1 + I) / 2 * (Real.sqrt cN : ℂ)) = 1 := by
      have h1I : (1 + I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [h1I, ha0, hN0]
      rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg cN), ofReal_natCast,
        show (cN : ℂ) = 2 * (a : ℂ) * (N : ℂ) by dsimp [cN, N]; push_cast; ring]; ring
    obtain ⟨hα_odd, hδ_odd⟩ := gamma0_odd_diag hγ4
    have heps_eq : GaussSum.oddGaussSign (γ 0 0) = epsilonOdd (γ 1 1) := by
      rw [← epsilonOdd_eq_oddGaussSign hα_odd]
      obtain ⟨k, hk⟩ := gamma0_four_dvd_c hγ4
      have hdet := sl_det_eq γ; rw [hk] at hdet
      have hmod4 : γ 0 0 * γ 1 1 ≡ 1 [ZMOD 4] :=
        (Int.modEq_iff_dvd.mpr ⟨γ 0 1 * k, by linear_combination hdet⟩).symm
      obtain ⟨r₁, hr₁⟩ := hα_odd; obtain ⟨r₂, hr₂⟩ := hδ_odd
      rcases Int.even_or_odd r₁ with ⟨s₁, hs₁⟩ | ⟨s₁, hs₁⟩ <;>
        rcases Int.even_or_odd r₂ with ⟨s₂, hs₂⟩ | ⟨s₂, hs₂⟩
      · exact epsilonOdd_congr (Int.modEq_iff_dvd.mpr ⟨s₂ - s₁, by omega⟩)
      · exfalso
        have h1 : (γ 0 0 * γ 1 1) % 4 = 3 := by
          rw [hr₁, hr₂, hs₁, hs₂, show (2 * (s₁ + s₁) + 1) * (2 * (2 * s₂ + 1) + 1) =
            4 * (4 * s₁ * s₂ + 2 * s₁ + s₁ + s₂) + 3 by ring]
          omega
        have h2 : (γ 0 0 * γ 1 1) % 4 = 1 := hmod4
        omega
      · exfalso
        have h1 : (γ 0 0 * γ 1 1) % 4 = 3 := by
          rw [hr₁, hr₂, hs₁, hs₂, show (2 * (2 * s₁ + 1) + 1) * (2 * (s₂ + s₂) + 1) =
            4 * (4 * s₁ * s₂ + s₁ + 2 * s₂ + s₂) + 3 by ring]
          omega
        have h2 : (γ 0 0 * γ 1 1) % 4 = 1 := hmod4
        omega
      · exact epsilonOdd_congr (Int.modEq_iff_dvd.mpr ⟨s₂ - s₁, by omega⟩)
    have hkron_eq : TauCeti.kroneckerSym ((4 * c₀ : ℕ) : ℤ) (γ 0 0) =
        shimuraJacobi (γ 1 0) (γ 1 1) := by
      rw [shimuraJacobi_eq_kroneckerSym hδ_odd (Or.inl hγc.ne'), hc_eq]
      have hgcd_a : (a : ℤ).gcd (γ 0 0) = 1 := by
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm]
        exact (hcop_a.coprime_dvd_right ⟨4 * a * c₀, by dsimp [cN]; ring⟩).gcd_eq_one
      rw [← (by rw [show (cN : ℤ) = ((4 * c₀ : ℕ) : ℤ) * (a : ℤ) ^ 2 by dsimp [cN]; ring,
        TauCeti.kroneckerSym_mul_sq (Nat.cast_ne_zero.mpr ha.ne') hgcd_a] :
        TauCeti.kroneckerSym (cN : ℤ) (γ 0 0) = TauCeti.kroneckerSym ((4 * c₀ : ℕ) : ℤ) (γ 0 0))]
      have hα0 : γ 0 0 ≠ 0 := by rintro h; rw [h] at hα_odd; exact Int.not_odd_zero hα_odd
      have hδ0 : γ 1 1 ≠ 0 := by rintro h; rw [h] at hδ_odd; exact Int.not_odd_zero hδ_odd
      have hmod1 : γ 0 0 * γ 1 1 ≡ 1 [ZMOD (cN : ℤ)] := by
        refine (Int.modEq_iff_dvd.mpr ⟨γ 0 1, ?_⟩).symm
        have hdet := sl_det_eq γ; rw [hc_eq] at hdet; linear_combination hdet
      have hprod : TauCeti.kroneckerSym (cN : ℤ) (γ 0 0) *
          TauCeti.kroneckerSym (cN : ℤ) (γ 1 1) = 1 := by
        rw [← TauCeti.kroneckerSym_mul_right (cN : ℤ) hα0 hδ0,
          TauCeti.kroneckerSym_mod_right'
            (Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨(a ^ 2 * c₀ : ℕ), by dsimp [cN]; ring⟩))
            hmod1, TauCeti.kroneckerSym_one_right]
      rcases TauCeti.kroneckerSym_trichotomy (cN : ℤ) (γ 0 0) with h0 | h1 | hm1
      · simp [h0] at hprod
      · rw [h1, one_mul] at hprod; rw [h1, hprod]
      · rw [hm1] at hprod; omega
    rw [thetaMultiplier_def, ← heps_eq, ← hkron_eq]; dsimp only [C]
    linear_combination (GaussSum.oddGaussSign (γ 0 0))⁻¹ *
      (TauCeti.kroneckerSym ((4 * c₀ : ℕ) : ℤ) (γ 0 0) : ℂ) * hpref
  have htsum_eq : ∑' m : ℤ,
      (if (a : ℤ) ∣ β + γ 1 1 * m then cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) else 0) =
      cosetTheta a (γ 0 0 * β) τ := by
    rw [← cosetTheta_neg' a (γ 0 0 * β) τ, cosetTheta_def]
    let φ : ℤ → ℤ := fun k ↦ (a : ℤ) * k + -(γ 0 0 * β)
    have hφ : Function.Injective φ := fun k₁ k₂ h ↦ by
      rcases mul_eq_zero.mp (by dsimp [φ] at h; linarith : (a : ℤ) * (k₁ - k₂) = 0) with h1 | h2
      · exact absurd (Nat.cast_eq_zero.mp h1) ha.ne'
      · linarith
    have hrange (m : ℤ) : m ∈ Set.range φ ↔ (a : ℤ) ∣ β + γ 1 1 * m := by
      obtain ⟨q', hq'⟩ : (a : ℤ) ∣ γ 0 0 * γ 1 1 - 1 := ⟨γ 0 1 * (4 * (a : ℤ) * (c₀ : ℤ)), by
        have hdet := sl_det_eq γ; rw [hc_eq] at hdet; dsimp [cN] at hdet
        linear_combination hdet⟩
      refine ⟨fun ⟨k, hk⟩ ↦
          ⟨γ 1 1 * k - q' * β, by rw [← hk]; dsimp [φ]; linear_combination -β * hq'⟩,
        fun ⟨q, hq⟩ ↦ ⟨γ 0 0 * q - q' * m, by dsimp [φ]; linear_combination m * hq' - γ 0 0 * hq⟩⟩
    have hsumm_m : Summable (fun m : ℤ ↦
        if (a : ℤ) ∣ β + γ 1 1 * m then cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) else 0) :=
      (summable_cosetTheta one_pos 0 τ).norm.of_norm_bounded fun m ↦ by split_ifs <;> simp
    have hcomp :=
      (hφ.hasSum_iff (fun m hm ↦ ite_eq_right ((hrange m).not.mp hm))).mpr hsumm_m.hasSum
    rw [← hcomp.tsum_eq]
    exact tsum_congr fun k ↦ by
      simp only [Function.comp_apply, ite_eq_left ((hrange (φ k)).mp ⟨k, rfl⟩), φ]
  rw [htsum_eq] at hsplit; rw [hsplit]
  linear_combination (denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
    cosetTheta a (γ 0 0 * β) τ * harith

/-- **Shimura's weight-$1/2$ modularity theorem for coset theta series**: for every $a > 0$,
$\beta \in \mathbb{Z}$, $\sigma \in \Gamma_0(4 a^2)$, and $\tau \in \mathbb{H}$,
$$\theta_{a, \beta}(\sigma \cdot \tau) = \nu(\sigma)\,(c\tau + d)^{1/2}\,
\theta_{a, \sigma_{0,0}\beta}(\tau).$$ -/
theorem cosetTheta_smul_eq_thetaMultiplier {a : ℕ} (ha : 0 < a) (β : ℤ)
    {σ : SL(2, ℤ)} (hσ : σ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2)) (τ : ℍ) :
    cosetTheta a β (σ • τ) =
      thetaMultiplier σ * (denom (σ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
        cosetTheta a (σ 0 0 * β) τ := by
  have hσ4 : σ ∈ CongruenceSubgroup.Gamma0 4 := gamma0_four_of_four_mul_sq hσ
  rcases lt_trichotomy (σ 1 0) 0 with hcneg | hc0 | hcpos
  · have hneg_mem : -σ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2) := by
      simpa [CongruenceSubgroup.Gamma0_mem] using hσ
    have h := cosetTheta_smul_pos_c ha β hneg_mem (by simp [hcneg]) τ
    rw [sl_neg_smul, thetaMultiplier_neg_mul_denom_cpow hσ4 τ] at h
    rwa [show (-σ) 0 0 * β = -(σ 0 0 * β) by simp, cosetTheta_neg'] at h
  · rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc0 with hT | hT
    · have hden : denom (σ : GL (Fin 2) ℝ) τ = 1 := by
        rw [hT, sl_denom_eq]; simp [ModularGroup.coe_T_zpow]
      rw [hden, show σ 0 0 = 1 by rw [hT]; simp [ModularGroup.coe_T_zpow], one_cpow, one_mul, hT,
        UpperHalfPlane.modular_T_zpow_smul, cosetTheta_vadd_int', thetaMultiplier_T_zpow, one_mul,
        one_mul]
    · set b := σ 0 1; have hσ_neg : -σ = ModularGroup.T ^ (-b) := by rw [hT, neg_neg]
      have hmd : thetaMultiplier σ * (denom (σ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) = 1 := by
        rw [← thetaMultiplier_neg_mul_denom_cpow hσ4 τ,
          show denom ((-σ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = 1 by
            rw [hσ_neg, sl_denom_eq]; simp [ModularGroup.coe_T_zpow],
          hσ_neg, thetaMultiplier_T_zpow, one_cpow, one_mul]
      rw [hmd, one_mul, show σ 0 0 = -1 by rw [hT]; simp [ModularGroup.coe_T_zpow], neg_one_mul,
        cosetTheta_neg', hT, sl_neg_smul, UpperHalfPlane.modular_T_zpow_smul, cosetTheta_vadd_int']
  · exact cosetTheta_smul_pos_c ha β hσ hcpos τ

/-- **Shimura's weight-$1/2$ modularity theorem for `thetaSeriesOne`** on $\Gamma_0(4)$. -/
theorem thetaSeriesOne_smul_eq_thetaMultiplier {σ : SL(2, ℤ)}
    (hσ : σ ∈ CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    thetaSeriesOne (σ • τ) =
      thetaMultiplier σ * (denom (σ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) * thetaSeriesOne τ := by
  have hσ' : σ ∈ CongruenceSubgroup.Gamma0 (4 * 1 ^ 2) := by simpa using hσ
  simpa [thetaSeriesOne_def] using cosetTheta_smul_eq_thetaMultiplier one_pos 0 hσ' τ

end ThetaSplitting

end ModularForm
