module

public import PaperLib.NumberTheory.LocalField.LocalFourier
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Non-Archimedean Local Tate Zeta Integrals, Functional Equation, and Vertical Strip Bounds

For a nonarchimedean local field $K$ with residue cardinality $q = |\kappa_K| > 1$ and a continuous
unitary character $\chi \in \widehat{K^\times}$ (`PontryaginDual Kˣ`), this module develops:

* **Local Euler factors:** `IsUnramifiedLocalChar`, `unramifiedFrobVal`, `nonArchEulerFactor`
  $L_v(\chi, s)$, holomorphicity of $L_v(\chi, s)^{-1}$, analyticity on $\mathrm{Re}(s) > 0$,
  and uniform vertical-strip bounds on all iterated derivatives.
* **Local Tate zeta integrals:** `nonArchZetaIntegral` $Z_v(f, \chi, s)$ on $C_c^\infty(K)$,
  shell decomposition via character orthogonality, the entire quotient `nonArchZetaDivEuler` of
  $Z_v(f, \chi, s) / L_v(\chi, s)$, strip derivative bounds, and $\mathbf{1}_{\mathcal{O}_K}$.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise WithZero

namespace IdelicZeta

/-! ### Part 1: Unramified Characters and Non-Archimedean Local Euler Factors -/

section CharactersAndEulerFactor
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A unitary character $\chi \in \widehat{K^\times}$ is unramified if it is trivial on $U_K^{(0)}$.
-/
@[expose] def IsUnramifiedLocalChar (χ : PontryaginDual Kˣ) : Prop :=
  ∀ u ∈ unitFiltration K 0, χ u = 1

/-- Definitional equivalence for `IsUnramifiedLocalChar`. -/
theorem isUnramifiedLocalChar_iff {χ : PontryaginDual Kˣ} :
    IsUnramifiedLocalChar χ ↔ ∀ u ∈ unitFiltration K 0, χ u = 1 := Iff.rfl

/-- The trivial character on $K^\times$ is unramified. -/
theorem isUnramifiedLocalChar_one : IsUnramifiedLocalChar (1 : PontryaginDual Kˣ) := fun _ _ ↦ rfl

/-- A character is unramified iff its inverse is unramified. -/
@[simp] theorem isUnramifiedLocalChar_inv_iff {χ : PontryaginDual Kˣ} :
    IsUnramifiedLocalChar χ⁻¹ ↔ IsUnramifiedLocalChar χ := by
  simp only [isUnramifiedLocalChar_iff, PontryaginDual.inv_apply, inv_eq_one]

/-- Every unramified character evaluates to $1$ at $-1 \in K^\times$. -/
theorem IsUnramifiedLocalChar.apply_neg_one {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) : χ (-1) = 1 :=
  hχ (-1) (by rw [← ker_normalizedValuation, MonoidHom.mem_ker, normalizedValuation_neg, map_one])

/-- Value $\chi(\varpi) \in \mathbb{C}$ at a fixed uniformizer $\varpi$ of $K$. -/
@[expose] noncomputable def unramifiedFrobVal (χ : PontryaginDual Kˣ) : ℂ :=
  ((χ (Classical.choose (exists_isUniformizer K))) : ℂ)

/-- Defining formula for `unramifiedFrobVal`. -/
theorem unramifiedFrobVal_def (χ : PontryaginDual Kˣ) :
    unramifiedFrobVal χ = ((χ (Classical.choose (exists_isUniformizer K))) : ℂ) := rfl

/-- The Frobenius value `unramifiedFrobVal χ` has norm $1$. -/
@[simp] theorem norm_unramifiedFrobVal (χ : PontryaginDual Kˣ) : ‖unramifiedFrobVal χ‖ = 1 :=
  Circle.norm_coe _

/-- The Frobenius value `unramifiedFrobVal χ` is nonzero. -/
theorem unramifiedFrobVal_ne_zero (χ : PontryaginDual Kˣ) : unramifiedFrobVal χ ≠ 0 :=
  Circle.coe_ne_zero _

/-- For unramified $\chi$, `unramifiedFrobVal χ` equals $\chi(\pi)$ for any uniformizer $\pi$. -/
theorem unramifiedFrobVal_eq_apply_uniformizer {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) {π : Kˣ} (hπ : IsUniformizer K π) :
    unramifiedFrobVal χ = (χ π : ℂ) := by
  have h1 : χ (Classical.choose (exists_isUniformizer K)) * (χ π)⁻¹ = 1 := by
    rw [← map_inv, ← map_mul]
    exact hχ _ (mul_inv_mem_unitFiltration_zero
      ((isUniformizer_def _).mp (Classical.choose_spec (exists_isUniformizer K)))
      ((isUniformizer_def _).mp hπ))
  exact congrArg (fun z : Circle ↦ (z : ℂ)) (mul_inv_eq_one.mp h1)

/-- The Frobenius value of the trivial character is $1$. -/
@[simp] theorem unramifiedFrobVal_one : unramifiedFrobVal (1 : PontryaginDual Kˣ) = 1 := by
  simp [unramifiedFrobVal]

/-- The Frobenius value of $\chi^{-1}$ is the inverse of that of $\chi$. -/
@[simp] theorem unramifiedFrobVal_inv (χ : PontryaginDual Kˣ) :
    unramifiedFrobVal χ⁻¹ = (unramifiedFrobVal χ)⁻¹ := by simp [unramifiedFrobVal]

/-- Complex conjugation of `unramifiedFrobVal χ` gives `unramifiedFrobVal χ⁻¹`. -/
theorem conj_unramifiedFrobVal (χ : PontryaginDual Kˣ) :
    starRingEnd ℂ (unramifiedFrobVal χ) = unramifiedFrobVal χ⁻¹ := by
  rw [unramifiedFrobVal_def, unramifiedFrobVal_def, PontryaginDual.inv_apply,
    Circle.coe_inv_eq_conj]

/-- An unramified character satisfies $\chi(u) = \mathrm{unramifiedFrobVal}(\chi)^{v_K(u)}$. -/
theorem apply_eq_unramifiedFrobVal_zpow {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) (u : Kˣ) :
    (χ u : ℂ) = unramifiedFrobVal χ ^ (normalizedValuation K u).toAdd := by
  set π₀ : Kˣ := Classical.choose (exists_isUniformizer K)
  set n : ℤ := (normalizedValuation K u).toAdd
  have hu : u = π₀ ^ n * (u * π₀ ^ (-n)) := by
    rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  conv_lhs =>
    rw [hu, map_mul, hχ _ (mul_zpow_neg_mem_unitFiltration_zero
      ((isUniformizer_def _).mp (Classical.choose_spec (exists_isUniformizer K))) u),
      mul_one, map_zpow]
  exact Circle.coe_zpow _ _

/-- The non-archimedean local Euler factor $L_v(\chi, s)$. -/
@[expose] noncomputable def nonArchEulerFactor (χ : PontryaginDual Kˣ) (s : ℂ) : ℂ := by
  classical
  exact if IsUnramifiedLocalChar χ then
    (1 - unramifiedFrobVal χ * (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ else 1

/-- Value of `nonArchEulerFactor` for an unramified character. -/
theorem nonArchEulerFactor_of_isUnramified {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) (s : ℂ) :
    nonArchEulerFactor χ s = (1 - unramifiedFrobVal χ * (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by
  classical simp only [nonArchEulerFactor, hχ, ↓reduceIte]

/-- Value of `nonArchEulerFactor` for a ramified character. -/
theorem nonArchEulerFactor_of_not_isUnramified {χ : PontryaginDual Kˣ}
    (hχ : ¬ IsUnramifiedLocalChar χ) (s : ℂ) : nonArchEulerFactor χ s = 1 := by
  classical simp only [nonArchEulerFactor, hχ, ↓reduceIte]

/-- For the trivial character, `nonArchEulerFactor` agrees with `localEulerFactor`. -/
@[simp] theorem nonArchEulerFactor_one (s : ℂ) :
    nonArchEulerFactor (K := K) 1 s = localEulerFactor K s := by
  rw [nonArchEulerFactor_of_isUnramified isUnramifiedLocalChar_one, unramifiedFrobVal_one,
    one_mul, localEulerFactor_def]

private lemma residueCard_pos_real : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos

/-- The residue field cardinality of `K` is strictly greater than `1` as a real number. -/
theorem one_lt_residueCard_real : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma residueCard_ne_zero_complex : (Nat.card 𝓀[K] : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma natCast_cpow_eq_exp (n : ℤ) (s : ℂ) :
    ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n =
      Complex.exp ((-(n : ℂ) * Complex.log (Nat.card 𝓀[K] : ℂ)) * s) := by
  rw [Complex.cpow_def_of_ne_zero (residueCard_ne_zero_complex (K := K)), ← Complex.exp_int_mul]
  congr 1; ring

/-- Power rule for `((Nat.card 𝓀[K] : ℂ) ^ z) ^ n`. -/
theorem natCast_cpow_zpow (w : ℂ) (n : ℤ) :
    ((Nat.card 𝓀[K] : ℂ) ^ w) ^ n = (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * w) := by
  have hq0 := residueCard_ne_zero_complex (K := K)
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_int_mul]
  congr 1; ring

/-- Holomorphicity of `s ↦ (q ^ (-s)) ^ n`. -/
theorem differentiable_q_neg_zpow (n : ℤ) :
    Differentiable ℂ (fun s : ℂ ↦ ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) :=
  (funext (natCast_cpow_eq_exp (K := K) n)).symm ▸
    Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)

private lemma norm_frob_mul_q_neg (χ : PontryaginDual Kˣ) (s : ℂ) :
    ‖unramifiedFrobVal χ * (Nat.card 𝓀[K] : ℂ) ^ (-s)‖ = (Nat.card 𝓀[K] : ℝ) ^ (-s.re) := by
  rw [norm_mul, norm_unramifiedFrobVal, one_mul,
    Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re]

private lemma analyticOnNhd_re_pos_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)

private lemma contDiffAt_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) (s : ℂ) :
    ContDiffAt ℂ k f s :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ s (mem_univ s)).contDiffAt.of_le le_top

/-- The reciprocal $s \mapsto L_v(\chi, s)^{-1}$ is entire on $\mathbb{C}$. -/
theorem differentiable_inv_nonArchEulerFactor (χ : PontryaginDual Kˣ) :
    Differentiable ℂ (fun s ↦ (nonArchEulerFactor χ s)⁻¹) := by
  by_cases hχ : IsUnramifiedLocalChar χ
  · exact (funext fun s ↦ by rw [nonArchEulerFactor_of_isUnramified hχ, inv_inv, zpow_one] :
      (fun s ↦ (nonArchEulerFactor χ s)⁻¹) =
        fun s ↦ 1 - unramifiedFrobVal χ * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (1 : ℤ)) ▸
      (differentiable_const _).sub ((differentiable_q_neg_zpow (K := K) 1).const_mul _)
  · exact (funext fun s ↦ by rw [nonArchEulerFactor_of_not_isUnramified hχ, inv_one] :
      (fun s ↦ (nonArchEulerFactor χ s)⁻¹) = fun _ ↦ 1) ▸ differentiable_const _

/-- For $\mathrm{Re}(s) > 0$, the local Euler factor $L_v(\chi, s)$ is nonzero. -/
theorem nonArchEulerFactor_ne_zero_of_re_pos (χ : PontryaginDual Kˣ) {s : ℂ} (hs : 0 < s.re) :
    nonArchEulerFactor χ s ≠ 0 := by
  by_cases hχ : IsUnramifiedLocalChar χ
  · rw [nonArchEulerFactor_of_isUnramified hχ]
    refine inv_ne_zero (sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) ?_)
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard_real (K := K))
      (neg_lt_zero.mpr hs)
    rwa [← norm_frob_mul_q_neg χ s, ← h, norm_one] at hlt
  · rw [nonArchEulerFactor_of_not_isUnramified hχ]; exact one_ne_zero

/-- The local Euler factor $L_v(\chi, s)$ is analytic on $\{s \mid \mathrm{Re}(s) > 0\}$. -/
theorem analyticOnNhd_nonArchEulerFactor_re_pos (χ : PontryaginDual Kˣ) :
    AnalyticOnNhd ℂ (nonArchEulerFactor χ) {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hdiff := (differentiable_inv_nonArchEulerFactor χ s).inv
    (inv_ne_zero (nonArchEulerFactor_ne_zero_of_re_pos χ hs))
  rw [show (fun z ↦ (nonArchEulerFactor χ z)⁻¹)⁻¹ = nonArchEulerFactor χ from
    funext fun _ ↦ inv_inv _] at hdiff
  exact hdiff.differentiableWithinAt

/-- Complex conjugation identity: $\overline{L_v(\chi, s)} = L_v(\chi^{-1}, \bar{s})$. -/
theorem conj_nonArchEulerFactor (χ : PontryaginDual Kˣ) (s : ℂ) :
    starRingEnd ℂ (nonArchEulerFactor χ s) = nonArchEulerFactor χ⁻¹ (starRingEnd ℂ s) := by
  by_cases hχ : IsUnramifiedLocalChar χ
  · rw [nonArchEulerFactor_of_isUnramified hχ,
      nonArchEulerFactor_of_isUnramified (isUnramifiedLocalChar_inv_iff.mpr hχ), map_inv₀, map_sub,
      map_one, map_mul, conj_unramifiedFrobVal,
      Complex.cpow_def_of_ne_zero (residueCard_ne_zero_complex (K := K)),
      Complex.cpow_def_of_ne_zero (residueCard_ne_zero_complex (K := K)),
      ← Complex.exp_conj, map_mul, map_neg]
    congr 3; rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _),
      Complex.conj_ofReal]
  · rw [nonArchEulerFactor_of_not_isUnramified hχ,
      nonArchEulerFactor_of_not_isUnramified (mt isUnramifiedLocalChar_inv_iff.mp hχ), map_one]

/-- Uniform bound on $\|L_v(\chi, s)^{-1}\|$ on $\mathrm{Re}(s) \ge a$. -/
theorem norm_inv_nonArchEulerFactor_le (χ : PontryaginDual Kˣ) {a : ℝ} {s : ℂ} (hs : a ≤ s.re) :
    ‖(nonArchEulerFactor χ s)⁻¹‖ ≤ 1 + (Nat.card 𝓀[K] : ℝ) ^ (-a) := by
  by_cases hχ : IsUnramifiedLocalChar χ
  · rw [nonArchEulerFactor_of_isUnramified hχ, inv_inv]
    refine (norm_sub_le _ _).trans ?_; rw [norm_one, norm_frob_mul_q_neg]
    exact add_le_add_right
      (Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard_real (K := K)).le (neg_le_neg hs)) _
  · rw [nonArchEulerFactor_of_not_isUnramified hχ, inv_one, norm_one]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (Nat.card 𝓀[K])) (-a)]

/-- Uniform bound on $\|L_v(\chi, s)\|$ on $\mathrm{Re}(s) \ge \varepsilon > 0$. -/
theorem norm_nonArchEulerFactor_le (χ : PontryaginDual Kˣ) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : ε ≤ s.re) : ‖nonArchEulerFactor χ s‖ ≤ (1 - (Nat.card 𝓀[K] : ℝ) ^ (-ε))⁻¹ := by
  have hq1 := one_lt_residueCard_real (K := K)
  have hpos : 0 < 1 - (Nat.card 𝓀[K] : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hε))
  by_cases hχ : IsUnramifiedLocalChar χ
  · rw [nonArchEulerFactor_of_isUnramified hχ, norm_inv]; refine inv_anti₀ hpos ?_
    have hle := Real.rpow_le_rpow_of_exponent_le hq1.le (neg_le_neg hs)
    have hrev := norm_sub_norm_le (1 : ℂ) (unramifiedFrobVal χ * (Nat.card 𝓀[K] : ℂ) ^ (-s))
    rw [norm_one, norm_frob_mul_q_neg] at hrev; linarith
  · rw [nonArchEulerFactor_of_not_isUnramified hχ, norm_one]
    exact (one_le_inv₀ hpos).mpr
      (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (Nat.card 𝓀[K])) (-ε)])

/-- Leibniz rule transfer of uniform vertical-strip iterated-derivative bounds to products. -/
theorem exists_strip_iteratedDeriv_mul_bound {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℝ}
    (hU : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∈ U)
    (hfA : AnalyticOnNhd ℂ f U) (hgA : AnalyticOnNhd ℂ g U)
    (hfB : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖iteratedDeriv j f s‖ ≤ C)
    (hgB : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖iteratedDeriv j g s‖ ≤ C)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k (fun z ↦ f z * g z) s‖ ≤ C := by
  choose C₁ hC₁_nn hC₁ using hfB; choose C₂ hC₂_nn hC₂ using hgB
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C₁ j * C₂ (k - j),
    Finset.sum_nonneg fun j _ ↦ by have := hC₁_nn j; have := hC₂_nn (k - j); positivity,
    fun s hsa hsb ↦ ?_⟩
  have hsU := hU s hsa hsb; change ‖iteratedDeriv k (f * g) s‖ ≤ _
  rw [iteratedDeriv_mul ((hfA s hsU).contDiffAt.of_le le_top) ((hgA s hsU).contDiffAt.of_le le_top)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hC₁ j s hsa hsb) (hC₂ (k - j) s hsa hsb)
    (norm_nonneg _) (hC₁_nn j)) (Nat.cast_nonneg _)

/-- Uniform vertical-strip iterated-derivative bound for finite `q^(-s)` Laurent sums. -/
theorem exists_strip_iteratedDeriv_bound_of_laurent_sum (S : Finset ℤ) (c : ℤ → ℂ)
    (a b : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k (fun z ↦ ∑ m ∈ S, c m * ((Nat.card 𝓀[K] : ℂ) ^ (-z)) ^ m) s‖ ≤ C := by
  let R : ℝ := max |a| |b|
  refine ⟨∑ m ∈ S, ‖c m‖ * ‖(-(m : ℂ) * Complex.log (Nat.card 𝓀[K] : ℂ))‖ ^ k *
      Real.exp (|(m : ℝ) * Real.log (Nat.card 𝓀[K] : ℝ)| * R),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun s hsa hsb ↦ ?_⟩
  rw [iteratedDeriv_fun_sum fun m _ ↦
    contDiffAt_of_diff ((differentiable_q_neg_zpow (K := K) m).const_mul (c m)) k s]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [show (fun z : ℂ ↦ c m * ((Nat.card 𝓀[K] : ℂ) ^ (-z)) ^ m) =
      fun z ↦ c m * Complex.exp ((-(m : ℂ) * Complex.log (Nat.card 𝓀[K] : ℂ)) * z) from
      funext fun z ↦ by rw [natCast_cpow_eq_exp],
    iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_exp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hlog : Complex.log (Nat.card 𝓀[K] : ℂ) = ((Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  rw [hlog, show (-(m : ℂ) * ((Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ)) =
      ((-(m : ℝ) * Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, neg_mul]
  exact (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩) (abs_nonneg _)

/-- Uniform vertical-strip bound on all iterated derivatives of $s \mapsto L_v(\chi, s)^{-1}$. -/
theorem exists_vertical_iteratedDeriv_inv_nonArchEulerFactor_bound
    (χ : PontryaginDual Kˣ) {a b : ℝ} (_hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k (fun z ↦ (nonArchEulerFactor χ z)⁻¹) s‖ ≤ C := by
  by_cases hχ : IsUnramifiedLocalChar χ
  · classical
    rw [show (fun z ↦ (nonArchEulerFactor χ z)⁻¹) = fun z ↦ ∑ m ∈ ({0, 1} : Finset ℤ),
        (if m = 0 then (1 : ℂ) else -unramifiedFrobVal χ) * ((Nat.card 𝓀[K] : ℂ) ^ (-z)) ^ m from
      funext fun z ↦ by
        rw [nonArchEulerFactor_of_isUnramified hχ, inv_inv,
          Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; simp [sub_eq_add_neg]]
    exact exists_strip_iteratedDeriv_bound_of_laurent_sum {0, 1} _ a b k
  · refine ⟨1, zero_le_one, fun s _ _ ↦ ?_⟩
    rw [show (fun z ↦ (nonArchEulerFactor χ z)⁻¹) = fun _ ↦ 1 from
      funext fun z ↦ by rw [nonArchEulerFactor_of_not_isUnramified hχ, inv_one],
      iteratedDeriv_const]; split_ifs <;> simp

/-- Uniform half-plane bound on all iterated derivatives of $s \mapsto L_v(\chi, s)$ on
$\mathrm{Re}(s) \ge a > 0$. -/
theorem exists_vertical_iteratedDeriv_nonArchEulerFactor_bound
    (χ : PontryaginDual Kˣ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → ‖iteratedDeriv k (nonArchEulerFactor χ) s‖ ≤ C := by
  by_cases hχ : IsUnramifiedLocalChar χ
  · set L : ℂ := -Complex.log (Nat.card 𝓀[K] : ℂ); set α : ℂ := unramifiedFrobVal χ
    have hderiv (s : ℂ) (hs : 0 < s.re) : HasDerivAt (nonArchEulerFactor χ)
        (L * (nonArchEulerFactor χ s ^ 2 - nonArchEulerFactor χ s)) s := by
      have hg_eq (z : ℂ) : 1 - α * Complex.exp (L * z) = (nonArchEulerFactor χ z)⁻¹ := by
        rw [nonArchEulerFactor_of_isUnramified hχ, inv_inv,
          Complex.cpow_def_of_ne_zero (residueCard_ne_zero_complex (K := K))]
        dsimp only [L]; rw [mul_neg, neg_mul]
      have hinv : HasDerivAt (nonArchEulerFactor χ)
          (-(-(α * (Complex.exp (L * s) * L))) / (1 - α * Complex.exp (L * s)) ^ 2) s :=
        (funext fun z ↦ by rw [hg_eq z, inv_inv] :
          (fun z ↦ (1 - α * Complex.exp (L * z))⁻¹) = nonArchEulerFactor χ) ▸
        (((hasDerivAt_const s (1 : ℂ)).sub
          ((((hasDerivAt_id s).const_mul L).congr_deriv (mul_one L)).cexp.const_mul α)).congr_deriv
          (by dsimp only [id]; ring)).inv
          (show 1 - α * Complex.exp (L * s) ≠ 0 by
            rw [hg_eq s]; exact inv_ne_zero (nonArchEulerFactor_ne_zero_of_re_pos χ hs))
      refine hinv.congr_deriv ?_
      have hf_mul : (1 - α * Complex.exp (L * s)) * nonArchEulerFactor χ s = 1 := by
        rw [hg_eq s, inv_mul_cancel₀ (nonArchEulerFactor_ne_zero_of_re_pos χ hs)]
      rw [neg_neg, div_eq_mul_inv, ← inv_pow, hg_eq s, inv_inv]
      linear_combination -L * nonArchEulerFactor χ s * hf_mul
    have hpoly : ∀ n : ℕ, ∃ P : Polynomial ℂ, ∀ s : ℂ, 0 < s.re →
        iteratedDeriv n (nonArchEulerFactor χ) s = P.eval (nonArchEulerFactor χ s) := by
      intro n; induction n with
      | zero => exact ⟨Polynomial.X, fun _ _ ↦ by simp⟩
      | succ n ih =>
        obtain ⟨P, hP⟩ := ih
        refine ⟨P.derivative * (Polynomial.C L * (Polynomial.X ^ 2 - Polynomial.X)), fun s hs ↦ ?_⟩
        have hev : iteratedDeriv n (nonArchEulerFactor χ) =ᶠ[𝓝 s]
            fun z ↦ P.eval (nonArchEulerFactor χ z) := eventuallyEq_iff_exists_mem.mpr
          ⟨{z : ℂ | 0 < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, hP⟩
        have hcomp : HasDerivAt (fun z ↦ P.eval (nonArchEulerFactor χ z))
            (P.derivative.eval (nonArchEulerFactor χ s) *
              (L * (nonArchEulerFactor χ s ^ 2 - nonArchEulerFactor χ s))) s :=
          (P.hasDerivAt (nonArchEulerFactor χ s)).comp s (hderiv s hs)
        rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv]
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow]
    obtain ⟨P, hP⟩ := hpoly k; let M : ℝ := (1 - (Nat.card 𝓀[K] : ℝ) ^ (-a))⁻¹
    have hM_nn : 0 ≤ M := inv_nonneg.mpr (sub_nonneg.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard_real (K := K))
        (neg_lt_zero.mpr ha)).le)
    refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * M ^ i,
      Finset.sum_nonneg fun _ _ ↦ by positivity, fun s hs ↦ ?_⟩
    rw [hP s (ha.trans_le hs), Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_nonArchEulerFactor_le χ ha hs) i) (norm_nonneg _)
  · refine ⟨1, zero_le_one, fun s _ ↦ ?_⟩
    rw [show nonArchEulerFactor χ = fun _ ↦ 1 from
      funext (nonArchEulerFactor_of_not_isUnramified hχ), iteratedDeriv_const]; split_ifs <;> simp
end CharactersAndEulerFactor

/-! ### Part 2: Non-Archimedean Local Tate Zeta Integrals and Entire Quotients -/

section LocalTateZeta
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Every continuous unitary character on $K^\times$ is trivial on some $U_K^{(n)}$. -/
theorem exists_unitFiltration_le_ker (χ : PontryaginDual Kˣ) :
    ∃ n : ℕ, ∀ u ∈ unitFiltration K n, χ u = 1 := by
  have h1_mem : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]; simp [Real.pi_pos]
  have hnhds : χ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Kˣ) :=
    ((Circle.isOpen_centeredArc (Real.pi / 2)).preimage χ.continuous).mem_nhds
      (by simpa [map_one] using h1_mem)
  obtain ⟨n, -, hn⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hnhds
  refine ⟨n, fun u hu ↦ Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ ↦ ?_⟩
  simpa [map_pow] using hn ((unitFiltration K n).pow_mem hu k)

/-- Every valuation ball `valuationBall K n` is open in `K`. -/
theorem isOpen_valuationBall' (n : ℤ) : IsOpen (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸ Valuation.isOpen_integer.smul₀ (ϖ ^ n : Kˣ).ne_zero

/-- Every valuation ball `valuationBall K n` is compact in `K`. -/
theorem isCompact_valuationBall' (n : ℤ) : IsCompact (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

/-- Monotonicity of valuation balls `valuationBall K n` in the integer radius `n`. -/
theorem valuationBall_antitone' : Antitone (valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

/-- Membership of a unit in `valuationBall K n` via `normalizedValuation`. -/
theorem coe_mem_valuationBall_iff (u : Kˣ) (n : ℤ) :
    (u : K) ∈ valuationBall K n ↔ n ≤ (normalizedValuation K u).toAdd := by
  rw [mem_valuationBall_iff, normalizedValuationWithZero_coe,
    ← ofAdd_toAdd (normalizedValuation K u), ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_le_exp]
  exact ⟨fun h ↦ h.resolve_left u.ne_zero, Or.inr⟩

private lemma exists_shell_bounds {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    ∃ p : ℤ × ℤ, p.1 ≤ p.2 ∧
      (∀ u : Kˣ, (normalizedValuation K u).toAdd < p.1 → f (u : K) = 0) ∧
      (∀ x ∈ valuationBall K p.2, f x = f 0) := by
  rcases mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
  obtain ⟨S, hS⟩ := hf_supp.isCompact.elim_finite_subcover (valuationBall K)
    isOpen_valuationBall' fun x _ ↦ by
      rw [mem_iUnion]; rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, zero_mem_valuationBall 0⟩
      · refine ⟨(normalizedValuation K (Units.mk0 x hx0)).toAdd, ?_⟩
        have hmem := (coe_mem_valuationBall_iff (Units.mk0 x hx0)
          (normalizedValuation K (Units.mk0 x hx0)).toAdd).mpr le_rfl
        simpa [Units.val_mk0] using hmem
  let M : ℤ := (insert (0 : ℤ) S).inf' (Finset.insert_nonempty 0 S) id
  have hsupp_sub : tsupport f ⊆ valuationBall K M := fun x hx ↦ by
    obtain ⟨m, hmS, hxm⟩ := mem_iUnion₂.mp (hS hx)
    exact valuationBall_antitone' (Finset.inf'_le id (Finset.mem_insert_of_mem hmS)) hxm
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp (hf_lc.eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation K) hϖ) γ
  refine ⟨(M, max M k), le_max_left M k, fun u hu ↦ by_contra fun hfu ↦
      not_le_of_gt hu ((coe_mem_valuationBall_iff u M).mp (hsupp_sub (subset_tsupport f hfu))),
    fun x hx ↦ ?_⟩
  have hx' : x ∈ Subtype.val '' ((IsLocalRing.maximalIdeal 𝒪[K] ^ k : Ideal 𝒪[K]) : Set 𝒪[K]) := by
    rw [image_maximalIdeal_pow_eq_valuationBall (K := K) k]
    exact valuationBall_antitone' (le_max_right M k) hx
  rcases hx' with ⟨y, hy, rfl⟩
  exact hγ (((hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) k).le hy).trans_lt hk)

/-- Each valuation shell `{u : Kˣ | (normalizedValuation K u).toAdd = n}` is open. -/
theorem isOpen_shell (n : ℤ) : IsOpen {u : Kˣ | (normalizedValuation K u).toAdd = n} := by
  have hpre : {u : Kˣ | (normalizedValuation K u).toAdd = n} =
      (normalizedValuation K) ⁻¹' {Multiplicative.ofAdd n} := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
      fun h ↦ by rw [h, toAdd_ofAdd]⟩
  exact hpre ▸ (isOpen_discrete _).preimage (continuous_normalizedValuation K)

private lemma isCompact_shell (n : ℤ) :
    IsCompact {u : Kˣ | (normalizedValuation K u).toAdd = n} := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hcoset : {u : Kˣ | (normalizedValuation K u).toAdd = n} =
      (ϖ ^ n) • (unitFiltration K 0 : Set Kˣ) := by
    ext u; simp only [mem_ofPred_eq, mem_smul_set, SetLike.mem_coe, ← ker_normalizedValuation,
      MonoidHom.mem_ker]
    refine ⟨fun hu ↦ ⟨(ϖ ^ n)⁻¹ * u, ?_, by simp [smul_eq_mul]⟩, fun ⟨v, hv, hvu⟩ ↦ by
      subst hvu; rw [smul_eq_mul, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, hv,
        mul_one, toAdd_ofAdd]⟩
    rw [map_mul, map_inv, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ← ofAdd_neg,
      ← ofAdd_toAdd (normalizedValuation K u), hu, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
  exact hcoset ▸ (isCompact_unitFiltration 0).image (continuous_const.mul continuous_id)

private lemma cpow_normalizedAbsoluteValue_of_toAdd_eq {n : ℤ} {u : Kˣ}
    (hu : (normalizedValuation K u).toAdd = n) (s : ℂ) :
    ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s = ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n := by
  have hpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) ^ (-n) := zpow_pos (residueCard_pos_real (K := K)) (-n)
  rw [show (normalizedAbsoluteValue K u : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-n) by
      rw [normalizedAbsoluteValue_coe, hu, NNRat.cast_zpow, NNRat.cast_natCast],
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_zpow, natCast_cpow_eq_exp,
    show Complex.log (Nat.card 𝓀[K] : ℂ) = ((Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]]
  congr 1; push_cast; ring

private lemma shell_iUnion_indicator_eq {f : K → ℂ} {M : ℤ}
    (hM : ∀ u : Kˣ, (normalizedValuation K u).toAdd < M → f (u : K) = 0)
    (χ : PontryaginDual Kˣ) (s : ℂ) :
    (⋃ k : ℕ, {u : Kˣ | (normalizedValuation K u).toAdd = M + (k : ℤ)}).indicator
      (fun u : Kˣ ↦ f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) =
      fun u : Kˣ ↦ f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s := by
  ext u; by_cases hu : u ∈ ⋃ k : ℕ, {u : Kˣ | (normalizedValuation K u).toAdd = M + (k : ℤ)}
  · rw [indicator_of_mem hu]
  · have hlt : (normalizedValuation K u).toAdd < M := by_contra fun hge ↦ hu <|
      mem_iUnion.mpr ⟨((normalizedValuation K u).toAdd - M).toNat, by
        simp only [mem_ofPred_eq]; omega⟩
    rw [indicator_of_notMem hu, hM u hlt, zero_mul, zero_mul]

variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- Non-archimedean local Tate zeta integral
$Z_v(f, \chi, s) = \int_{K^\times} f(u)\,\chi(u)\,|u|_K^s\,d\mu_K^\times(u)$. -/
@[expose] noncomputable def nonArchZetaIntegral (f : K → ℂ) (χ : PontryaginDual Kˣ) (s : ℂ) : ℂ :=
  ∫ u : Kˣ, f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s ∂(localMulHaar K)

/-- Defining formula for `nonArchZetaIntegral`. -/
theorem nonArchZetaIntegral_def (f : K → ℂ) (χ : PontryaginDual Kˣ) (s : ℂ) :
    nonArchZetaIntegral f χ s =
      ∫ u : Kˣ, f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s
        ∂(localMulHaar K) := rfl

private lemma integrable_nonArchZetaIntegrand_on_shells {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {M : ℤ} {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun u : Kˣ ↦ f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s)
      (⋃ k : ℕ, {u : Kˣ | (normalizedValuation K u).toAdd = M + (k : ℤ)}) (localMulHaar K) := by
  let g : Kˣ → ℂ := fun u ↦ f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s
  have hg_cont : Continuous g := ((hf.1.continuous.comp Units.continuous_val).mul
    (continuous_subtype_val.comp χ.continuous)).mul
    ((funext fun u : Kˣ ↦ by simp :
      (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) =
      (fun m : Multiplicative ℤ ↦ ((((Nat.card 𝓀[K] : ℚ≥0) ^ (-m.toAdd) : ℚ≥0) : ℝ) : ℂ) ^ s) ∘
        normalizedValuation K) ▸
      continuous_of_discreteTopology.comp (continuous_normalizedValuation K))
  obtain ⟨B, hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun k ↦ hg_cont.continuousOn.integrableOn_compact (isCompact_shell _))
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard_real (K := K))
          (neg_lt_zero.mpr hs))).mul_left (B * (Nat.card 𝓀[K] : ℝ) ^ (-(M : ℝ) * s.re))))
  refine (setIntegral_mono_on (hg_cont.norm.continuousOn.integrableOn_compact (isCompact_shell _))
    (integrableOn_const (by rw [localMulHaar_setOf_toAdd_eq]; exact ENNReal.one_ne_top)
      (C := B * (Nat.card 𝓀[K] : ℝ) ^ (-(M : ℝ) * s.re) * ((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ k))
    (isOpen_shell _).measurableSet fun u hu ↦ ?_).trans_eq <| by
      rw [setIntegral_const, Measure.real, localMulHaar_setOf_toAdd_eq, ENNReal.toReal_one,
        one_smul]
  dsimp only [g]
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, cpow_normalizedAbsoluteValue_of_toAdd_eq hu s,
    norm_zpow, Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re, ← Real.rpow_intCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_add (residueCard_pos_real (K := K)),
    show -s.re * ((M + (k : ℤ) : ℤ) : ℝ) = -(M : ℝ) * s.re + -s.re * (k : ℝ) by push_cast; ring]
  exact mul_le_mul_of_nonneg_right (hB (u : K)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For $f \in C_c^\infty(K)$ and $\mathrm{Re}(s) > 0$, the local Tate zeta integrand is integrable
with respect to `localMulHaar K`. -/
theorem integrable_nonArchZetaIntegrand_of_re_pos {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {s : ℂ} (hs : 0 < s.re) :
    Integrable
      (fun u : Kˣ ↦ f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s)
      (localMulHaar K) := by
  obtain ⟨⟨M, _⟩, _, hM, _⟩ := exists_shell_bounds hf
  exact (shell_iUnion_indicator_eq hM χ s) ▸
    (integrable_nonArchZetaIntegrand_on_shells hf χ (M := M) hs).integrable_indicator
      (MeasurableSet.iUnion fun _ ↦ (isOpen_shell _).measurableSet)

private lemma setIntegral_char_shell_of_not_isUnramified {χ : PontryaginDual Kˣ}
    (hχ : ¬ IsUnramifiedLocalChar χ) (n : ℤ) :
    ∫ u in {u : Kˣ | (normalizedValuation K u).toAdd = n}, (χ u : ℂ) ∂(localMulHaar K) = 0 := by
  rw [isUnramifiedLocalChar_iff] at hχ; push Not at hχ; obtain ⟨u₀, hu₀, hχu₀⟩ := hχ
  set V : Set Kˣ := {u : Kˣ | (normalizedValuation K u).toAdd = n}
  have hu₀_val : normalizedValuation K u₀ = 1 := (ker_normalizedValuation K).ge hu₀
  have hshift : (χ u₀ : ℂ) * (∫ u in V, (χ u : ℂ) ∂(localMulHaar K)) =
      ∫ u in V, (χ u : ℂ) ∂(localMulHaar K) := by
    rw [← integral_indicator (isOpen_shell n).measurableSet, ← integral_const_mul]
    have hfun : (fun u : Kˣ ↦ (χ u₀ : ℂ) * V.indicator (fun v : Kˣ ↦ (χ v : ℂ)) u) =
        fun u : Kˣ ↦ V.indicator (fun v : Kˣ ↦ (χ v : ℂ)) (u₀ * u) := funext fun u ↦ by
      have hmem : u ∈ V ↔ u₀ * u ∈ V := by simp only [V, mem_ofPred_eq, map_mul, hu₀_val, one_mul]
      by_cases hu : u ∈ V
      · rw [indicator_of_mem hu, indicator_of_mem (hmem.mp hu), map_mul, Circle.coe_mul]
      · rw [indicator_of_notMem hu, indicator_of_notMem (mt hmem.mpr hu), mul_zero]
    rw [hfun]
    exact integral_mul_left_eq_self (V.indicator fun v : Kˣ ↦ (χ v : ℂ)) u₀
  exact (mul_eq_zero.mp (show ((χ u₀ : ℂ) - 1) * _ = 0 by linear_combination hshift)).resolve_left
    (sub_ne_zero.mpr (mt Circle.coe_eq_one.mp hχu₀))

private lemma nonArchZetaIntegral_eq_shell_sum_add_tail {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {M N : ℤ} (hMN : M ≤ N)
    (hM : ∀ u : Kˣ, (normalizedValuation K u).toAdd < M → f (u : K) = 0)
    (hN : ∀ x ∈ valuationBall K N, f x = f 0) {s : ℂ} (hs : 0 < s.re) :
    nonArchZetaIntegral f χ s =
      (∑ n ∈ Finset.Ico M N,
        (∫ u in {u : Kˣ | (normalizedValuation K u).toAdd = n}, f (u : K) * (χ u : ℂ)
          ∂(localMulHaar K)) * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) +
      (∑' k : ℕ, f 0 *
        (∫ u in {u : Kˣ | (normalizedValuation K u).toAdd = N + (k : ℤ)}, (χ u : ℂ)
          ∂(localMulHaar K)) * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (N + (k : ℤ))) := by
  let V : ℕ → Set Kˣ := fun k ↦ {u : Kˣ | (normalizedValuation K u).toAdd = M + (k : ℤ)}
  let g : Kˣ → ℂ := fun u ↦ f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s
  have hdisj : Pairwise (Function.onFun Disjoint V) := fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦
    hmn (by have h : M + (_ : ℤ) = M + (_ : ℤ) := hm.symm.trans hn; omega)
  have h_on := integrable_nonArchZetaIntegrand_on_shells hf χ (M := M) hs
  have hmeas : ∀ k, MeasurableSet (V k) := fun _ ↦ (isOpen_shell _).measurableSet
  change ∫ u : Kˣ, g u ∂(localMulHaar K) = _
  rw [← shell_iUnion_indicator_eq hM χ s, integral_indicator (MeasurableSet.iUnion hmeas),
    integral_iUnion hmeas hdisj h_on]
  have hshell (k : ℕ) : ∫ u in V k, g u ∂(localMulHaar K) =
      (∫ u in V k, f (u : K) * (χ u : ℂ) ∂(localMulHaar K)) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (M + (k : ℤ)) := by
    dsimp only [g]
    rw [setIntegral_congr_fun (hmeas k) fun u hu ↦ by
      rw [cpow_normalizedAbsoluteValue_of_toAdd_eq hu s], integral_mul_const]
  set d : ℕ := (N - M).toNat
  rw [← ((hasSum_integral_iUnion hmeas hdisj h_on).summable).sum_add_tsum_nat_add d]
  congr 1
  · refine Finset.sum_nbij (fun k : ℕ ↦ M + (k : ℤ))
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun n hn ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hn
        exact ⟨(n - M).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
          by dsimp only; omega⟩) (fun k _ ↦ hshell k)
  · refine tsum_congr fun k ↦ ?_; rw [hshell (k + d)]
    have hidx : M + ((k + d : ℕ) : ℤ) = N + (k : ℤ) := by push_cast; omega
    simp only [V, hidx]; congr 1
    rw [setIntegral_congr_fun (isOpen_shell _).measurableSet fun u hu ↦ by
        rw [hN (u : K) ((coe_mem_valuationBall_iff u N).mpr (by
          have : (normalizedValuation K u).toAdd = N + (k : ℤ) := hu; omega))],
      integral_const_mul]

private lemma nonArchZetaIntegral_eq_shell_formula_of_isUnramified {f : K → ℂ}
    (hf : f ∈ localSchwartz K) {χ : PontryaginDual Kˣ} (hχ : IsUnramifiedLocalChar χ)
    {M N : ℤ} (hMN : M ≤ N)
    (hM : ∀ u : Kˣ, (normalizedValuation K u).toAdd < M → f (u : K) = 0)
    (hN : ∀ x ∈ valuationBall K N, f x = f 0) {s : ℂ} (hs : 0 < s.re) :
    nonArchZetaIntegral f χ s =
      (∑ n ∈ Finset.Ico M N,
        (∫ u in {u : Kˣ | (normalizedValuation K u).toAdd = n}, f (u : K) * (χ u : ℂ)
          ∂(localMulHaar K)) * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) +
      f 0 * (unramifiedFrobVal χ) ^ N * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ N *
        nonArchEulerFactor χ s := by
  rw [nonArchZetaIntegral_eq_shell_sum_add_tail hf χ hMN hM hN hs]; congr 1
  simp_rw [show ∀ n : ℤ, ∫ u in {u : Kˣ | (normalizedValuation K u).toAdd = n},
      (χ u : ℂ) ∂(localMulHaar K) = unramifiedFrobVal χ ^ n from fun n ↦ by
    rw [setIntegral_congr_fun (isOpen_shell n).measurableSet fun u hu ↦ by
        rw [apply_eq_unramifiedFrobVal_zpow hχ u, hu],
      setIntegral_const, Measure.real, localMulHaar_setOf_toAdd_eq, ENNReal.toReal_one, one_smul]]
  have hgeom : HasSum (fun k : ℕ ↦ (unramifiedFrobVal χ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k)
      (nonArchEulerFactor χ s) := by
    rw [nonArchEulerFactor_of_isUnramified hχ]; refine hasSum_geometric_of_norm_lt_one ?_
    rw [norm_frob_mul_q_neg]
    exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard_real (K := K)) (neg_lt_zero.mpr hs)
  have hq_ne : (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (residueCard_ne_zero_complex (K := K))]
    exact Complex.exp_ne_zero _
  refine ((hgeom.mul_left (f 0 * (unramifiedFrobVal χ) ^ N *
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ N)).congr_fun fun k ↦ ?_).tsum_eq
  rw [zpow_add₀ (unramifiedFrobVal_ne_zero χ), zpow_add₀ hq_ne, zpow_natCast, zpow_natCast, mul_pow]
  ring

/-- Canonical entire continuation of $Z_v(f, \chi, s) / L_v(\chi, s)$ for $f \in C_c^\infty(K)$. -/
noncomputable def nonArchZetaDivEuler (f : K → ℂ) (χ : PontryaginDual Kˣ) (s : ℂ) : ℂ := by
  classical
  exact if hf : f ∈ localSchwartz K then
    let p := Classical.choose (exists_shell_bounds hf)
    (nonArchEulerFactor χ s)⁻¹ *
      (∑ n ∈ Finset.Ico p.1 p.2,
        (∫ u in {u : Kˣ | (normalizedValuation K u).toAdd = n}, f (u : K) * (χ u : ℂ)
          ∂(localMulHaar K)) * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) +
    if IsUnramifiedLocalChar χ then
      f 0 * (unramifiedFrobVal χ) ^ p.2 * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ p.2 else 0
  else 0

private lemma nonArchZetaDivEuler_eq_decomp {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) :
    ∃ (S : Finset ℤ) (a : ℤ → ℂ) (c : ℂ) (N : ℤ),
      nonArchZetaDivEuler f χ = fun s ↦
        (nonArchEulerFactor χ s)⁻¹ * (∑ n ∈ S, a n * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) +
          c * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ N := by
  classical
  set p := Classical.choose (exists_shell_bounds hf)
  refine ⟨Finset.Ico p.1 p.2, fun n ↦ ∫ u in {u : Kˣ | (normalizedValuation K u).toAdd = n},
      f (u : K) * (χ u : ℂ) ∂(localMulHaar K),
    if IsUnramifiedLocalChar χ then f 0 * (unramifiedFrobVal χ) ^ p.2 else 0, p.2,
    funext fun s ↦ ?_⟩
  simp only [nonArchZetaDivEuler, hf, ↓reduceDIte]
  by_cases hχ : IsUnramifiedLocalChar χ <;> simp only [hχ, ↓reduceIte, zero_mul] <;> rfl

/-- For every $f \in C_c^\infty(K)$, `nonArchZetaDivEuler f χ` is entire on $\mathbb{C}$. -/
theorem differentiable_nonArchZetaDivEuler {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) : Differentiable ℂ (nonArchZetaDivEuler f χ) := by
  obtain ⟨S, a, c, N, hfun⟩ := nonArchZetaDivEuler_eq_decomp hf χ
  rw [hfun]
  exact ((differentiable_inv_nonArchEulerFactor χ).mul
      (Differentiable.fun_sum fun n _ ↦ (differentiable_q_neg_zpow (K := K) n).const_mul _)).add
    ((differentiable_q_neg_zpow (K := K) N).const_mul c)

/-- On $\mathrm{Re}(s) > 0$, `nonArchZetaDivEuler f χ s = Z_v(f, χ, s) / L_v(χ, s)`. -/
theorem nonArchZetaDivEuler_eq_div_of_re_pos {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {s : ℂ} (hs : 0 < s.re) :
    nonArchZetaDivEuler f χ s = nonArchZetaIntegral f χ s / nonArchEulerFactor χ s := by
  classical
  obtain ⟨hMN, hM, hN⟩ := Classical.choose_spec (exists_shell_bounds hf)
  simp only [nonArchZetaDivEuler, hf, ↓reduceDIte]
  by_cases hχ : IsUnramifiedLocalChar χ
  · simp only [hχ, ↓reduceIte]
    rw [nonArchZetaIntegral_eq_shell_formula_of_isUnramified hf hχ hMN hM hN hs,
      add_div, mul_div_cancel_right₀ _ (nonArchEulerFactor_ne_zero_of_re_pos χ hs), div_eq_inv_mul]
  · simp only [hχ, ↓reduceIte, add_zero]
    rw [nonArchZetaIntegral_eq_shell_sum_add_tail hf χ hMN hM hN hs, div_eq_inv_mul]
    simp [setIntegral_char_shell_of_not_isUnramified hχ]

/-- Uniqueness by analytic continuation for `nonArchZetaDivEuler`. -/
theorem nonArchZetaDivEuler_eq_of_entire {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (heq : ∀ s : ℂ, 0 < s.re → F s = nonArchZetaIntegral f χ s / nonArchEulerFactor χ s) (s : ℂ) :
    nonArchZetaDivEuler f χ s = F s :=
  ((differentiable_nonArchZetaDivEuler hf χ).differentiableOn.analyticOnNhd isOpen_univ
    ).eqOn_of_preconnected_of_eventuallyEq (hF.differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (mem_univ (1 : ℂ)) (eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 0 < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp),
        fun z hz ↦ (nonArchZetaDivEuler_eq_div_of_re_pos hf χ hz).trans (heq z hz).symm⟩)
    (mem_univ s)

/-- Uniform vertical-strip bound on all iterated derivatives of `nonArchZetaDivEuler f χ`. -/
theorem exists_strip_iteratedDeriv_nonArchZetaDivEuler_bound {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k (nonArchZetaDivEuler f χ) s‖ ≤ C := by
  obtain ⟨S, coeff, c, N, hfun⟩ := nonArchZetaDivEuler_eq_decomp hf χ
  have hg₂_diff : Differentiable ℂ
      (fun s : ℂ ↦ ∑ n ∈ S, coeff n * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) :=
    Differentiable.fun_sum fun n _ ↦ (differentiable_q_neg_zpow (K := K) n).const_mul _
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_strip_iteratedDeriv_mul_bound (U := univ)
    (fun _ _ _ ↦ mem_univ _)
    ((differentiable_inv_nonArchEulerFactor χ).differentiableOn.analyticOnNhd isOpen_univ)
    (hg₂_diff.differentiableOn.analyticOnNhd isOpen_univ)
    (fun j ↦ exists_vertical_iteratedDeriv_inv_nonArchEulerFactor_bound χ hab j)
    (fun j ↦ exists_strip_iteratedDeriv_bound_of_laurent_sum S coeff a b j) k
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_strip_iteratedDeriv_bound_of_laurent_sum (K := K) {N}
    (fun _ ↦ c) a b k
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun s hsa hsb ↦ ?_⟩
  have hc1 : ContDiffAt ℂ k
      (fun z ↦ (nonArchEulerFactor χ z)⁻¹ *
        ∑ n ∈ S, coeff n * ((Nat.card 𝓀[K] : ℂ) ^ (-z)) ^ n) s :=
    contDiffAt_of_diff ((differentiable_inv_nonArchEulerFactor χ).mul hg₂_diff) k s
  have hc2 : ContDiffAt ℂ k (fun z ↦ c * ((Nat.card 𝓀[K] : ℂ) ^ (-z)) ^ N) s :=
    contDiffAt_of_diff ((differentiable_q_neg_zpow (K := K) N).const_mul c) k s
  rw [hfun, iteratedDeriv_fun_add hc1 hc2]
  exact (norm_add_le _ _).trans (add_le_add (hC₁ s hsa hsb)
    (by simpa only [Finset.sum_singleton] using hC₂ s hsa hsb))

/-- Uniform vertical-strip bound on all iterated derivatives of `nonArchZetaIntegral f χ` on
$0 < a \le \mathrm{Re}(s) \le b$. -/
theorem exists_strip_iteratedDeriv_nonArchZetaIntegral_bound {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (χ : PontryaginDual Kˣ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k (nonArchZetaIntegral f χ) s‖ ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := exists_strip_iteratedDeriv_mul_bound
    (U := {z : ℂ | 0 < z.re}) (fun _ hsa _ ↦ ha.trans_le hsa)
    (analyticOnNhd_re_pos_of_diff (differentiable_nonArchZetaDivEuler hf χ))
    (analyticOnNhd_nonArchEulerFactor_re_pos χ)
    (fun j ↦ exists_strip_iteratedDeriv_nonArchZetaDivEuler_bound hf χ hab j)
    (fun j ↦ by
      obtain ⟨B, hB_nn, hB⟩ := exists_vertical_iteratedDeriv_nonArchEulerFactor_bound χ ha j
      exact ⟨B, hB_nn, fun s hsa _ ↦ hB s hsa⟩) k
  refine ⟨C, hC_nn, fun s hsa hsb ↦ ?_⟩
  have hev : nonArchZetaIntegral f χ =ᶠ[𝓝 s]
      fun z ↦ nonArchZetaDivEuler f χ z * nonArchEulerFactor χ z :=
    eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (ha.trans_le hsa), fun z hz ↦ by
        dsimp only; rw [nonArchZetaDivEuler_eq_div_of_re_pos hf χ hz,
          div_mul_cancel₀ _ (nonArchEulerFactor_ne_zero_of_re_pos χ hz)]⟩
  rw [hev.iteratedDeriv_eq]; exact hC s hsa hsb

private lemma nonArchZetaIntegral_valuationBall_of_isUnramified {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) (n : ℤ) {s : ℂ} (hs : 0 < s.re) :
    nonArchZetaIntegral ((valuationBall K n).indicator 1) χ s =
      (unramifiedFrobVal χ) ^ n * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n * nonArchEulerFactor χ s := by
  have hf : ((valuationBall K n).indicator (1 : K → ℂ)) ∈ localSchwartz K :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall' (K := K) n)
      (isOpen_valuationBall' n) (1 : ℂ)
  rw [nonArchZetaIntegral_eq_shell_formula_of_isUnramified hf hχ le_rfl
      (fun u hu ↦ indicator_of_notMem (mt (coe_mem_valuationBall_iff u n).mp (not_le_of_gt hu)) _)
      (fun x hx ↦ by rw [indicator_of_mem hx, indicator_of_mem (zero_mem_valuationBall n)]; rfl) hs,
    Finset.Ico_self, Finset.sum_empty, zero_add, indicator_of_mem (zero_mem_valuationBall n),
    Pi.one_apply, one_mul]

/-- Entire normalized local zeta quotient for the indicator of `valuationBall K n` and
unramified `χ`. -/
theorem nonArchZetaDivEuler_valuationBall_of_isUnramified {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) (n : ℤ) (s : ℂ) :
    nonArchZetaDivEuler ((valuationBall K n).indicator 1) χ s =
      (unramifiedFrobVal χ) ^ n * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n :=
  nonArchZetaDivEuler_eq_of_entire
    (localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall' n)
      (isOpen_valuationBall' n) (1 : ℂ)) χ ((differentiable_q_neg_zpow (K := K) n).const_mul _)
    (fun z hz ↦ by
      change _ = nonArchZetaIntegral ((valuationBall K n).indicator 1) χ z / nonArchEulerFactor χ z
      rw [nonArchZetaIntegral_valuationBall_of_isUnramified hχ n hz,
        mul_div_cancel_right₀ _ (nonArchEulerFactor_ne_zero_of_re_pos χ hz)]) s

/-- For unramified $\chi$ and $\mathrm{Re}(s) > 0$,
$Z_v(\mathbf{1}_{\mathcal{O}_K}, \chi, s) = L_v(\chi, s)$. -/
theorem nonArchZetaIntegral_indicator_integer_of_isUnramified {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) {s : ℂ} (hs : 0 < s.re) :
    nonArchZetaIntegral ((𝒪[K] : Set K).indicator 1) χ s = nonArchEulerFactor χ s := by
  simpa [valuationBall_zero] using nonArchZetaIntegral_valuationBall_of_isUnramified hχ 0 hs

/-- For unramified $\chi$, `nonArchZetaDivEuler ((𝒪[K] : Set K).indicator 1) χ s = 1` for all $s$.
-/
theorem nonArchZetaDivEuler_indicator_integer_of_isUnramified {χ : PontryaginDual Kˣ}
    (hχ : IsUnramifiedLocalChar χ) (s : ℂ) :
    nonArchZetaDivEuler ((𝒪[K] : Set K).indicator 1) χ s = 1 := by
  simpa [valuationBall_zero] using nonArchZetaDivEuler_valuationBall_of_isUnramified hχ 0 s
end LocalTateZeta


end IdelicZeta
