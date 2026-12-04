/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicCharacterLift
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Weyl Integration, Character Orthonormality, and Endoscopic Plancherel Theory on $\mathrm{U}(n)$

On the maximal diagonal torus $T = (S^1)^n \subset \mathrm{U}(n)$ parameterized by angles
$\theta \in [0, 2\pi]^n$, normalized Lebesgue integration
$I_n(f) = (2\pi)^{-n} \int_{[0, 2\pi]^n} f(\theta)\,d\theta$ yields the $S_n$-invariant Haar
functional with exact Fourier orthogonality and Parseval–Plancherel identities. Weighting by the
Harish-Chandra Jacobian $|D_n(\theta)|^2 = \prod_{i < j} 4 \sin^2((\theta_i - \theta_j)/2)$ and
dividing by $n!$ defines $\langle f, g \rangle_{\mathrm{Weyl}}$, giving exact Schur–Weyl character
orthonormality, Plancherel norms, Littlewood–Richardson tensor multiplicities, and endoscopic
Weyl–Plancherel transfer identities on $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ (Weyl 1925;
Weyl 1939, Ch. VII; Knapp 2002, Ch. V; Bump 2013, Ch. 17–22; Labesse 2011, §1.5 & §5).

## Main definitions

- `torusIntegral`, `torusFourierChar`, `torusTrigPoly`: normalized $n$-torus Haar integral,
  integer Fourier character, and finite exponential polynomial.
- `weylIntegrationWeight`, `weylInner`, `tensorProductMult`, `weylProductInner`: Harish-Chandra
  Jacobian $|D_n(\theta)|^2$, Weyl inner product on $\mathrm{U}(n)$, Littlewood–Richardson
  multiplicity, and product-group Weyl inner product on $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$.

## Main results

- `torusIntegral_comp_perm`, `torusIntegral_fubini`, `torusIntegral_torusFourierChar`,
  `torusIntegral_star_torusTrigPoly_mul`, `linearIndependent_torusFourierChar`.
- `weylIntegrationWeight_eq_prod_four_sin_sq`, `weylIntegrationWeight_eq_zero_iff`,
  `dense_weylRegularAngles`, `weylIntegrationWeight_comp_perm`, `weylVolume_normalization`.
- `weylInner_compactWeylCharacter`, `weylInner_compactWeylCharacter_sum`,
  `weylInner_characterSum_self`, `linearIndependent_compactWeylCharacter`,
  `compactWeylCharacter_mul_eq_sum_lrTableau`,
  `weylInner_compactWeylCharacter_mul_eq_tensorProductMult`.
- `endoscopicCharacterTransfer_eq_sum_shuffle`,
  `weylProductInner_endoscopicCharacterTransfer_of_shuffle`,
  `weylProductInner_endoscopicCharacterTransfer_eq_zero_of_not_mem`,
  `weylProductInner_endoscopicCharacterTransfer_self`,
  `weylProductInner_endoscopicCharacterTransfer_orthogonality`.

## References

- H. Weyl, *Theorie der Darstellung kontinuierlicher halb-einfacher Gruppen durch lineare
  Transformationen. I–III*, Math. Z. **23** (1925), 271–309; **24** (1926), 328–395.
- H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University Press
  (1939), ISBN 978-0-691-05756-9, Ch. VII.
- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics **140**,
  Birkhäuser, Boston (2002), ISBN 978-0-8176-4259-4, Ch. V.
- D. Bump, *Lie Groups*, 2nd ed., Graduate Texts in Mathematics **225**, Springer, New York
  (2013), ISBN 978-1-4614-8023-5, Ch. 17–22.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011),
  ISBN 978-2-85629-304-1, §1.5 & §5.

## Tags

Weyl integration formula, Harish-Chandra Jacobian, Schur orthogonality, Plancherel theorem,
Littlewood-Richardson rule, Clebsch-Gordan decomposition, endoscopic character transfer
-/

public noncomputable section

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Normalized Torus Integration and Fourier Character Orthogonality on $[0, 2\pi]^n$ -/

section NormalizedTorusIntegration

private lemma two_pi_pos_twi : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos

private lemma two_pi_ne_zero_complex (n : ℕ) : ((2 * Real.pi : ℂ) ^ n) ≠ 0 :=
  pow_ne_zero n (by exact_mod_cast two_pi_pos_twi.ne')

private lemma factorial_ne_zero_complex (n : ℕ) : ((Nat.factorial n : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos n).ne'

private abbrev torusCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)

private lemma volume_restrict_torusCube_eq_pi (n : ℕ) :
    (MeasureTheory.volume : Measure (Fin n → ℝ)).restrict (torusCube n) =
      Measure.pi (fun _ : Fin n ↦
        MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
  rw [show torusCube n = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) by
    ext θ; simp [torusCube, Set.mem_Icc, Pi.le_def]]
  exact Measure.restrict_pi_pi (fun _ : Fin n ↦ MeasureTheory.volume) _

private lemma continuous_finset_sum_twi {X A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] {ι : Type*} (s : Finset ι)
    {f : ι → X → A} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_twi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_t : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
      revert ht; clear a hat ih hf; induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert b u hbu ihu =>
        intro ht; simp_rw [Finset.sum_insert hbu]
        exact (ht b (Finset.mem_insert_self b u)).add
          (ihu fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hat]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t)) hint_t, ih ht]

private lemma integrable_torusCube_prod_of_continuous {n₁ n₂ : ℕ}
    {f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ} (hf : Continuous (Function.uncurry f)) :
    Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (torusCube n₁)).prod
        (MeasureTheory.volume.restrict (torusCube n₂))) := by
  have hint := hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (torusCube n₁ ×ˢ torusCube n₂))
    (μ := MeasureTheory.volume.prod MeasureTheory.volume)
  rwa [IntegrableOn, ← Measure.prod_restrict] at hint

/-- Normalized Haar Lebesgue integral on the maximal torus $[0, 2\pi]^n$ of $\mathrm{U}(n)$:
$I_n(f) \coloneqq (2\pi)^{-n} \int_{[0, 2\pi]^n} f(\theta)\,d\theta$. -/
def torusIntegral {n : ℕ} (f : (Fin n → ℝ) → ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ n)⁻¹ *
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), f θ

/-- The normalized torus integral over $[0, 2\pi]^n$ agrees with that over $(0, 2\pi]^n$. -/
theorem torusIntegral_eq_Ioc {n : ℕ} (f : (Fin n → ℝ) → ℂ) :
    torusIntegral f =
      ((2 * Real.pi : ℂ) ^ n)⁻¹ *
        ∫ θ in Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), f θ := by
  unfold torusIntegral; congr 1
  have hmeas_ioc : (MeasureTheory.volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))) =
      Measure.pi (fun _ : Fin n ↦ MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ MeasureTheory.volume) _
  change ∫ θ, f θ ∂(MeasureTheory.volume.restrict (torusCube n)) = _
  rw [volume_restrict_torusCube_eq_pi, hmeas_ioc]
  simp_rw [Measure.restrict_congr_set (MeasureTheory.Ioc_ae_eq_Icc (μ := MeasureTheory.volume))]

/-- Normalization of `torusIntegral`: every constant `c` integrates to `c`. -/
@[simp]
theorem torusIntegral_const {n : ℕ} (c : ℂ) :
    torusIntegral (fun _ : Fin n → ℝ ↦ c) = c := by
  unfold torusIntegral
  have h1 : (∫ _ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), (1 : ℂ)) =
      (2 * Real.pi : ℂ) ^ n := by
    simpa using integral_torusCube_prod_exp_int (n := n) 0
  rw [show (fun _ : Fin n → ℝ ↦ c) = fun _ ↦ c * (1 : ℂ) from funext fun _ ↦ (mul_one c).symm,
    MeasureTheory.integral_const_mul, h1, mul_left_comm,
    inv_mul_cancel₀ (two_pi_ne_zero_complex n), mul_one]

theorem torusIntegral_const_mul {n : ℕ} (c : ℂ) (f : (Fin n → ℝ) → ℂ) :
    torusIntegral (fun θ ↦ c * f θ) = c * torusIntegral f := by
  unfold torusIntegral; rw [MeasureTheory.integral_const_mul]; ring

theorem torusIntegral_add {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : IntegrableOn f (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) MeasureTheory.volume)
    (hg : IntegrableOn g (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) MeasureTheory.volume) :
    torusIntegral (fun θ ↦ f θ + g θ) = torusIntegral f + torusIntegral g := by
  unfold torusIntegral; rw [MeasureTheory.integral_add hf hg, mul_add]

theorem torusIntegral_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℂ}
    (hf : ∀ i ∈ s, IntegrableOn (f i)
      (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) MeasureTheory.volume) :
    torusIntegral (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, torusIntegral (f i) := by
  unfold torusIntegral; rw [integral_finset_sum_twi s hf, Finset.mul_sum]

/-- Complex conjugation commutes unconditionally with `torusIntegral`. -/
theorem torusIntegral_star {n : ℕ} (f : (Fin n → ℝ) → ℂ) :
    torusIntegral (fun θ ↦ star (f θ)) = star (torusIntegral f) := by
  unfold torusIntegral
  have hconj : (∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), star (f θ)) =
      star (∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), f θ) :=
    Complex.conjCLE.integral_comp_comm
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi))) f
  have hreal : star (((2 * Real.pi : ℂ) ^ n)⁻¹) = ((2 * Real.pi : ℂ) ^ n)⁻¹ := by
    rw [show ((2 * Real.pi : ℂ) ^ n)⁻¹ = ((((2 * Real.pi : ℝ) ^ n)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.star_def, Complex.conj_ofReal]
  rw [hconj, star_mul', hreal, mul_comm]

/-- **$S_n$-permutation invariance of normalized torus integration**. -/
theorem torusIntegral_comp_perm {n : ℕ} (w : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℂ) :
    torusIntegral (fun θ ↦ f (θ ∘ w)) = torusIntegral f := by
  unfold torusIntegral; congr 1
  change ∫ θ, f (θ ∘ w) ∂(MeasureTheory.volume.restrict (torusCube n)) =
    ∫ θ, f θ ∂(MeasureTheory.volume.restrict (torusCube n))
  rw [volume_restrict_torusCube_eq_pi]
  let μ₀ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  have hcomp : ∀ θ : Fin n → ℝ,
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) w.symm θ = θ ∘ w := fun θ ↦
    funext fun i ↦ by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simpa only [hcomp] using
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ₀) w.symm).integral_comp' f

/-- **Fubini theorem for iterated torus integrals** of continuous functions. -/
theorem torusIntegral_fubini {n₁ n₂ : ℕ} {f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ}
    (hf : Continuous (Function.uncurry f)) :
    torusIntegral (fun θ₁ ↦ torusIntegral (fun θ₂ ↦ f θ₁ θ₂)) =
      torusIntegral (fun θ₂ ↦ torusIntegral (fun θ₁ ↦ f θ₁ θ₂)) := by
  unfold torusIntegral; simp_rw [MeasureTheory.integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, mul_comm ((2 * Real.pi : ℂ) ^ n₁)⁻¹ ((2 * Real.pi : ℂ) ^ n₂)⁻¹]
  congr 1; exact MeasureTheory.integral_integral_swap (integrable_torusCube_prod_of_continuous hf)

/-- Multiplicativity of iterated torus integration on separated products `f₁ θ₁ * f₂ θ₂`. -/
theorem torusIntegral_mul_sep {n₁ n₂ : ℕ} (f₁ : (Fin n₁ → ℝ) → ℂ) (f₂ : (Fin n₂ → ℝ) → ℂ) :
    torusIntegral (fun θ₁ ↦ torusIntegral (fun θ₂ ↦ f₁ θ₁ * f₂ θ₂)) =
      torusIntegral f₁ * torusIntegral f₂ := by
  simp_rw [torusIntegral_const_mul, mul_comm _ (torusIntegral f₂), torusIntegral_const_mul]

/-- Integer Fourier character $e_\mu(\theta) = \exp(i \sum_{k = 0}^{n - 1} \mu_k \theta_k)$. -/
def torusFourierChar {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ k : Fin n, (μ k : ℂ) * (θ k : ℂ))

/-- Product factorization $\exp(i \sum_k \mu_k \theta_k) = \prod_k \exp(i \mu_k \theta_k)$. -/
theorem torusFourierChar_eq_prod {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    torusFourierChar μ θ =
      ∏ k : Fin n, Complex.exp (Complex.I * (μ k : ℂ) * (θ k : ℂ)) := by
  unfold torusFourierChar; rw [Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf

@[fun_prop]
theorem continuous_torusFourierChar {n : ℕ} (μ : Fin n → ℤ) : Continuous (torusFourierChar μ) := by
  unfold torusFourierChar
  exact Complex.continuous_exp.comp (continuous_const.mul <|
    continuous_finset_sum_twi Finset.univ fun k _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))

theorem torusFourierChar_add {n : ℕ} (μ ν : Fin n → ℤ) (θ : Fin n → ℝ) :
    torusFourierChar (μ + ν) θ = torusFourierChar μ θ * torusFourierChar ν θ := by
  unfold torusFourierChar; rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring

theorem star_torusFourierChar {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    star (torusFourierChar μ θ) = torusFourierChar (-μ) θ := by
  unfold torusFourierChar
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_sum,
    show -Complex.I * ∑ x : Fin n, (starRingEnd ℂ) ((μ x : ℂ) * (θ x : ℂ)) =
      Complex.I * ∑ x : Fin n, -((starRingEnd ℂ) ((μ x : ℂ) * (θ x : ℂ))) by
      rw [Finset.sum_neg_distrib]; ring]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- **Fundamental Fourier character orthogonality on $[0, 2\pi]^n$**:
$I_n(\exp(i \sum_k \mu_k \theta_k)) = 1$ if $\mu = 0$ and $0$ if $\mu \neq 0$. -/
theorem torusIntegral_torusFourierChar {n : ℕ} (μ : Fin n → ℤ) :
    torusIntegral (torusFourierChar μ) = if μ = 0 then 1 else 0 := by
  unfold torusIntegral; simp_rw [torusFourierChar_eq_prod]; rw [integral_torusCube_prod_exp_int μ]
  by_cases hμ : μ = 0
  · rw [ite_eq_left hμ, ite_eq_left hμ, inv_mul_cancel₀ (two_pi_ne_zero_complex n)]
  · rw [ite_eq_right hμ, ite_eq_right hμ, mul_zero]

/-- **Pairwise Fourier character orthonormality**:
$I_n(\overline{e_\mu}\,e_\nu) = \delta_{\mu, \nu}$. -/
theorem torusIntegral_star_mul_torusFourierChar {n : ℕ} (μ ν : Fin n → ℤ) :
    torusIntegral (fun θ ↦ star (torusFourierChar μ θ) * torusFourierChar ν θ) =
      if μ = ν then 1 else 0 := by
  rw [show (fun θ : Fin n → ℝ ↦ star (torusFourierChar μ θ) * torusFourierChar ν θ) =
      torusFourierChar (ν - μ) from funext fun θ ↦ by
        rw [star_torusFourierChar, ← torusFourierChar_add, sub_eq_neg_add],
    torusIntegral_torusFourierChar]
  by_cases h : μ = ν
  · subst h; simp
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm h)), ite_eq_right h]

/-- Finite exponential polynomial $P(\theta) = \sum_{\mu \in S} c_\mu e_\mu(\theta)$. -/
def torusTrigPoly {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (θ : Fin n → ℝ) : ℂ :=
  ∑ μ ∈ S, c μ * torusFourierChar μ θ

@[fun_prop]
theorem continuous_torusTrigPoly {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    Continuous (torusTrigPoly S c) :=
  continuous_finset_sum_twi S fun μ _ ↦ continuous_const.mul (continuous_torusFourierChar μ)

/-- **Fourier coefficient extraction** for finite exponential polynomials on $[0, 2\pi]^n$. -/
theorem torusIntegral_star_torusFourierChar_mul_torusTrigPoly {n : ℕ}
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) :
    torusIntegral (fun θ ↦ star (torusFourierChar μ θ) * torusTrigPoly S c θ) =
      if μ ∈ S then c μ else 0 := by
  rw [show (fun θ : Fin n → ℝ ↦ star (torusFourierChar μ θ) * torusTrigPoly S c θ) =
      fun θ ↦ ∑ ν ∈ S, c ν * (star (torusFourierChar μ θ) * torusFourierChar ν θ) from
        funext fun θ ↦ by unfold torusTrigPoly; rw [Finset.mul_sum]; exact
          Finset.sum_congr rfl fun _ _ ↦ by ring,
    torusIntegral_finset_sum S (f := fun ν θ ↦ c ν * (star (torusFourierChar μ θ) *
      torusFourierChar ν θ)) fun ν _ ↦ (continuous_const.mul
      ((continuous_star.comp (continuous_torusFourierChar μ)).mul
        (continuous_torusFourierChar ν))).integrableOn_Icc]
  simp_rw [torusIntegral_const_mul, torusIntegral_star_mul_torusFourierChar]
  by_cases hμ : μ ∈ S
  · rw [ite_eq_left hμ, Finset.sum_eq_single μ
      (fun _ _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero]) (fun hnot ↦ absurd hμ hnot)]; simp
  · rw [ite_eq_right hμ]
    exact Finset.sum_eq_zero fun ν hν ↦ by rw [ite_eq_right (fun h : μ = ν ↦ hμ (h ▸ hν)), mul_zero]

/-- **Exact Parseval–Plancherel inner product for finite exponential polynomials**. -/
theorem torusIntegral_star_torusTrigPoly_mul {n : ℕ}
    (S₁ S₂ : Finset (Fin n → ℤ)) (c₁ c₂ : (Fin n → ℤ) → ℂ) :
    torusIntegral (fun θ ↦ star (torusTrigPoly S₁ c₁ θ) * torusTrigPoly S₂ c₂ θ) =
      ∑ μ ∈ S₁ ∩ S₂, star (c₁ μ) * c₂ μ := by
  rw [show (fun θ : Fin n → ℝ ↦ star (torusTrigPoly S₁ c₁ θ) * torusTrigPoly S₂ c₂ θ) =
      fun θ ↦ ∑ μ ∈ S₁, star (c₁ μ) * (star (torusFourierChar μ θ) * torusTrigPoly S₂ c₂ θ) from
        funext fun θ ↦ by
          unfold torusTrigPoly; rw [star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul']; ring,
    torusIntegral_finset_sum S₁ (f := fun μ θ ↦ star (c₁ μ) * (star (torusFourierChar μ θ) *
      torusTrigPoly S₂ c₂ θ)) fun μ _ ↦ (continuous_const.mul
      ((continuous_star.comp (continuous_torusFourierChar μ)).mul
        (continuous_torusTrigPoly S₂ c₂))).integrableOn_Icc]
  simp_rw [torusIntegral_const_mul, torusIntegral_star_torusFourierChar_mul_torusTrigPoly,
    mul_ite, mul_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext x; simp [Finset.mem_inter, Finset.mem_filter]) fun _ _ ↦ rfl

/-- **Exact Parseval $L^2$-norm identity** $I_n(|P|^2) = \sum_{\mu \in S} \|c_\mu\|^2$. -/
theorem torusIntegral_norm_sq_torusTrigPoly {n : ℕ}
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    torusIntegral (fun θ ↦ star (torusTrigPoly S c θ) * torusTrigPoly S c θ) =
      ∑ μ ∈ S, ((‖c μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [torusIntegral_star_torusTrigPoly_mul, Finset.inter_self]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Uniqueness of Fourier coefficients on $[0, 2\pi]^n$. -/
theorem eq_zero_of_torusTrigPoly_eq_zero {n : ℕ}
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (hzero : ∀ θ ∈ Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), torusTrigPoly S c θ = 0) :
    ∀ μ ∈ S, c μ = 0 := fun μ hμ ↦ by
  have hval := torusIntegral_star_torusFourierChar_mul_torusTrigPoly S c μ
  rw [ite_eq_left hμ] at hval
  have hint0 : torusIntegral (fun θ ↦ star (torusFourierChar μ θ) * torusTrigPoly S c θ) = 0 := by
    unfold torusIntegral
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      (fun θ hθ ↦ by rw [hzero θ hθ, mul_zero]), mul_zero]
  exact hval.symm.trans hint0

/-- Linear independence of the family of Fourier characters `{torusFourierChar μ}` over `ℂ`. -/
theorem linearIndependent_torusFourierChar (n : ℕ) :
    LinearIndependent ℂ (torusFourierChar (n := n)) := by
  rw [linearIndependent_iff']
  intro s g hg μ hμ
  refine eq_zero_of_torusTrigPoly_eq_zero s g (fun θ _ ↦ ?_) μ hμ
  simpa [torusTrigPoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg θ

end NormalizedTorusIntegration

/-! ### 2. Harish-Chandra Jacobian $|D_n(\theta)|^2$, Regular Density, and Weyl Normalization -/

section HarishChandraJacobian

/-- Weyl–Harish-Chandra integration weight $|D_n(\theta)|^2 = \|A_\rho(\theta)\|^2 \ge 0$ on
$\mathrm{U}(n)$ (Weyl 1925; Bump 2013, Ch. 17; Knapp 2002, Ch. V). -/
@[expose]
def weylIntegrationWeight (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  ‖compactWeylNumerator (compactWeylShift n) θ‖ ^ 2

theorem weylIntegrationWeight_nonneg (n : ℕ) (θ : Fin n → ℝ) :
    0 ≤ weylIntegrationWeight n θ := sq_nonneg _

@[fun_prop]
theorem continuous_weylIntegrationWeight (n : ℕ) : Continuous (weylIntegrationWeight n) :=
  (continuous_compactWeylNumerator (compactWeylShift n)).norm.pow 2

/-- Complex-cast factorization $|D_n(\theta)|^2 = \overline{A_\rho(\theta)}\,A_\rho(\theta)$. -/
theorem ofReal_weylIntegrationWeight (n : ℕ) (θ : Fin n → ℝ) :
    (weylIntegrationWeight n θ : ℂ) =
      star (compactWeylNumerator (compactWeylShift n) θ) *
        compactWeylNumerator (compactWeylShift n) θ := by
  unfold weylIntegrationWeight
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Bridge to `compactWeylMeasureWeight`: $w_n(\theta) = |D_n(\theta)|^2 / (n!\,(2\pi)^n)$. -/
theorem compactWeylMeasureWeight_eq_weylIntegrationWeight_div (n : ℕ) (θ : Fin n → ℝ) :
    compactWeylMeasureWeight n θ =
      weylIntegrationWeight n θ / ((Nat.factorial n : ℝ) * (2 * Real.pi) ^ n) := rfl

private lemma norm_sq_exp_sub_exp (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  have he : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := fun t ↦ by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [← Complex.normSq_eq_norm_sq, he a, he b, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero,
    mul_one, sub_self, add_zero, zero_add]
  have h1 : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    conv_lhs => rw [show a - b = 2 * ((a - b) / 2) by ring]
    rw [Real.cos_two_mul']; nlinarith [Real.cos_sq_add_sin_sq ((a - b) / 2)]
  rw [Real.cos_sub] at h1; nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

/-- **Harish-Chandra trigonometric sine-squared product formula**:
$|D_n(\theta)|^2 = \prod_{0 \le i < j < n} 4 \sin^2((\theta_i - \theta_j)/2)$. -/
theorem weylIntegrationWeight_eq_prod_four_sin_sq (n : ℕ) (θ : Fin n → ℝ) :
    weylIntegrationWeight n θ =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, 4 * Real.sin ((θ i - θ j) / 2) ^ 2 := by
  unfold weylIntegrationWeight
  rw [compactWeylNumerator_compactWeylShift_eq_vandermondeProd, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ norm_sq_exp_sub_exp (θ i) (θ j)

/-- **Exact vanishing locus of the Weyl Jacobian**: $|D_n(\theta)|^2 = 0$ iff
$e^{i \theta_i} = e^{i \theta_j}$ for some $i \neq j$. -/
theorem weylIntegrationWeight_eq_zero_iff {n : ℕ} (θ : Fin n → ℝ) :
    weylIntegrationWeight n θ = 0 ↔
      ∃ i j : Fin n, i ≠ j ∧
        Complex.exp (Complex.I * (θ i : ℂ)) = Complex.exp (Complex.I * (θ j : ℂ)) := by
  unfold weylIntegrationWeight
  rw [sq_eq_zero_iff, norm_eq_zero, compactWeylNumerator_compactWeylShift_eq_vandermondeProd,
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    obtain ⟨j, hj, hd⟩ := Finset.prod_eq_zero_iff.mp hi
    exact ⟨i, j, (Finset.mem_Ioi.mp hj).ne, sub_eq_zero.mp hd⟩
  · rintro ⟨i, j, hij, heq⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, Finset.mem_univ _,
        Finset.prod_eq_zero_iff.mpr ⟨j, Finset.mem_Ioi.mpr hlt, sub_eq_zero.mpr heq⟩⟩
    · exact ⟨j, Finset.mem_univ _,
        Finset.prod_eq_zero_iff.mpr ⟨i, Finset.mem_Ioi.mpr hgt, sub_eq_zero.mpr heq.symm⟩⟩

/-- **$S_n$-permutation invariance of the Harish-Chandra Jacobian**. -/
theorem weylIntegrationWeight_comp_perm (n : ℕ) (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    weylIntegrationWeight n (θ ∘ w) = weylIntegrationWeight n θ := by
  unfold weylIntegrationWeight
  rw [compactWeylNumerator_comp_perm_right, Units.smul_def, zsmul_eq_mul, norm_mul]
  have hsign : ‖((Equiv.Perm.sign w : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [h]
  rw [hsign, one_mul]

private lemma exists_mem_Ioo_notMem_finset {δ : ℝ} (hδ : 0 < δ) (S : Finset ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ t ∉ S := by
  let g : Fin (S.card + 1) → ℝ := fun k ↦ δ * (((k.1 : ℝ) + 1) / ((S.card : ℝ) + 2))
  have hg_inj : Function.Injective g := fun a b hab ↦ Fin.ext <| Nat.cast_injective (R := ℝ) <| by
    have hden : ((S.card : ℝ) + 2) ≠ 0 := by positivity
    have := (div_left_inj₀ hden).mp (mul_left_cancel₀ hδ.ne' hab); linarith
  have hcard : (Finset.univ.image g).card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨t, ht_img, ht_not⟩ := Finset.not_subset.mp fun hsub ↦ by
    have hle : (Finset.univ.image g).card ≤ S.card := Finset.card_le_card hsub; omega
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht_img
  have hfrac : (((k.1 : ℝ) + 1) / ((S.card : ℝ) + 2)) < 1 := (div_lt_one (by positivity)).mpr <| by
    have := k.2; exact_mod_cast (by omega : k.1 + 1 < S.card + 2)
  exact ⟨g k, by dsimp only [g]; positivity, by dsimp only [g]; nlinarith, ht_not⟩

/-- **Density of regular torus angles**: $\{A_\rho(\theta) \neq 0\}$ is dense in $\mathbb{R}^n$. -/
theorem dense_weylRegularAngles (n : ℕ) :
    Dense {θ : Fin n → ℝ | compactWeylNumerator (compactWeylShift n) θ ≠ 0} := by
  rw [Metric.dense_iff]; intro θ ε hε
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ : ℝ := min (ε / (2 * ((n : ℝ) + 1))) (Real.pi / ((n : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (div_pos hε (mul_pos zero_lt_two hden)) (div_pos Real.pi_pos hden)
  let badFun : Fin n × Fin n → ℝ := fun p ↦
    ((θ p.1 - θ p.2) - (⌊(θ p.1 - θ p.2) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) /
      ((p.2.1 : ℝ) - (p.1.1 : ℝ))
  obtain ⟨t, ht_pos, ht_lt, ht_not⟩ :=
    exists_mem_Ioo_notMem_finset hδ_pos ((Finset.univ : Finset (Fin n × Fin n)).image badFun)
  let θ' : Fin n → ℝ := fun k ↦ θ k + t * (k.1 : ℝ)
  refine ⟨θ', ?_, fun hzero ↦ ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro k
    rw [Real.dist_eq, show θ' k - θ k = t * (k.1 : ℝ) by dsimp only [θ']; ring,
      abs_of_nonneg (mul_nonneg ht_pos.le (Nat.cast_nonneg k.1))]
    have hk_le : (k.1 : ℝ) ≤ (n : ℝ) + 1 := by
      have := k.2; exact_mod_cast (by omega : k.1 ≤ n + 1)
    have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le ht_lt (min_le_left _ _)) hden
    have hsimp : ε / (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ε / 2 := by field_simp [hden.ne']
    linarith [mul_le_mul_of_nonneg_left hk_le ht_pos.le]
  · obtain ⟨i, j, hij, hexp⟩ := (weylIntegrationWeight_eq_zero_iff θ').mp (by
      unfold weylIntegrationWeight; rw [hzero, norm_zero, zero_pow two_ne_zero])
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hexp.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hk
    rw [show (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; rfl] at him
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, add_zero,
      zero_add, mul_zero] at him
    have hd_pos : (0 : ℝ) < (j.1 : ℝ) - (i.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
    have hd_lt : (j.1 : ℝ) - (i.1 : ℝ) < (n : ℝ) + 1 := by
      have hj : (j.1 : ℝ) < (n : ℝ) := by exact_mod_cast j.2
      linarith [Nat.cast_nonneg (α := ℝ) i.1]
    have hgap : (θ i - θ j) - (k : ℝ) * (2 * Real.pi) = t * ((j.1 : ℝ) - (i.1 : ℝ)) := by
      dsimp only [θ'] at him; linarith
    have ht_pi : t * ((j.1 : ℝ) - (i.1 : ℝ)) < Real.pi := by
      have h1 := mul_lt_mul_of_pos_right (lt_of_lt_of_le ht_lt (min_le_right _ _)) hden
      rw [div_mul_cancel₀ _ hden.ne'] at h1; exact (mul_lt_mul_of_pos_left hd_lt ht_pos).trans h1
    have hfl : ⌊(θ i - θ j) / (2 * Real.pi)⌋ = k :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ two_pi_pos_twi).mpr (by nlinarith [mul_pos ht_pos hd_pos]),
        (div_lt_iff₀ two_pi_pos_twi).mpr (by linarith [Real.pi_pos])⟩
    exact ht_not (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by
      dsimp only [badFun]; rw [hfl, hgap, mul_div_cancel_right₀ _ hd_pos.ne']⟩)

/-- General Fourier expansion of the torus pairing of two Weyl alternating sums. -/
theorem torusIntegral_star_mul_compactWeylNumerator_eq_sum {n : ℕ} (μ₁ μ₂ : Fin n → ℤ) :
    torusIntegral (fun θ ↦ star (compactWeylNumerator μ₁ θ) * compactWeylNumerator μ₂ θ) =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        if μ₁ ∘ σ₁ = μ₂ ∘ σ₂ then
          ((Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ : ℤˣ) : ℂ) else 0 := by
  have hexp : ∀ (μ : Fin n → ℤ) (θ : Fin n → ℝ), compactWeylNumerator μ θ =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * torusFourierChar (μ ∘ σ) θ :=
    fun μ θ ↦ by
      rw [compactWeylNumerator_eq_det, Matrix.det_apply']
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Matrix.of_apply, torusFourierChar_eq_prod]; rfl
  let term (σ₁ σ₂ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ) : ℂ :=
    ((Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ : ℤˣ) : ℂ) *
      (star (torusFourierChar (μ₁ ∘ σ₁) θ) * torusFourierChar (μ₂ ∘ σ₂) θ)
  have hcont : ∀ σ₁ σ₂, Continuous (term σ₁ σ₂) := fun σ₁ σ₂ ↦ continuous_const.mul
    ((continuous_star.comp (continuous_torusFourierChar (μ₁ ∘ σ₁))).mul
      (continuous_torusFourierChar (μ₂ ∘ σ₂)))
  rw [show (fun θ ↦ star (compactWeylNumerator μ₁ θ) * compactWeylNumerator μ₂ θ) =
      fun θ ↦ ∑ σ₁, ∑ σ₂, term σ₁ σ₂ θ from funext fun θ ↦ by
        rw [hexp μ₁ θ, hexp μ₂ θ, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ₂ _ ↦ by
          dsimp only [term]; rw [star_mul', star_intCast]; push_cast; ring,
    torusIntegral_finset_sum Finset.univ fun σ₁ _ ↦
      (continuous_finset_sum_twi Finset.univ fun σ₂ _ ↦ hcont σ₁ σ₂).integrableOn_Icc]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [torusIntegral_finset_sum Finset.univ fun σ₂ _ ↦ (hcont σ₁ σ₂).integrableOn_Icc]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  dsimp only [term]; rw [torusIntegral_const_mul, torusIntegral_star_mul_torusFourierChar, mul_ite,
    mul_one, mul_zero]

/-- For any injective integer weight `μ`, $I_n(\|A_\mu\|^2) = n!$. -/
theorem torusIntegral_norm_sq_compactWeylNumerator_of_injective {n : ℕ}
    {μ : Fin n → ℤ} (hμ : Function.Injective μ) :
    torusIntegral (fun θ ↦ ((‖compactWeylNumerator μ θ‖ ^ 2 : ℝ) : ℂ)) =
      ((Nat.factorial n : ℝ) : ℂ) := by
  rw [show (fun θ : Fin n → ℝ ↦ ((‖compactWeylNumerator μ θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ ↦ star (compactWeylNumerator μ θ) * compactWeylNumerator μ θ from funext fun θ ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq],
    torusIntegral_star_mul_compactWeylNumerator_eq_sum]
  have hinner : ∀ σ₁ : Equiv.Perm (Fin n),
      (∑ σ₂ : Equiv.Perm (Fin n), if μ ∘ σ₁ = μ ∘ σ₂ then
          ((Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ : ℤˣ) : ℂ) else 0) = 1 := fun σ₁ ↦ by
    rw [Finset.sum_eq_single σ₁]
    · rw [ite_eq_left rfl, Int.units_mul_self, Units.val_one, Int.cast_one]
    · exact fun σ₂ _ hne ↦ ite_eq_right fun h ↦ hne (Equiv.ext fun k ↦ hμ (congrFun h k)).symm
    · exact fun hnot ↦ absurd (Finset.mem_univ σ₁) hnot
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  norm_cast

/-- Normalized torus orthogonality of `compactWeylNumerator` on strictly decreasing tuples:
$I_n(\overline{A_{\mu_1}}\,A_{\mu_2}) = n!\,\delta_{\mu_1, \mu_2}$. -/
theorem torusIntegral_star_mul_compactWeylNumerator {n : ℕ}
    {μ₁ μ₂ : Fin n → ℤ} (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂) :
    torusIntegral (fun θ ↦ star (compactWeylNumerator μ₁ θ) * compactWeylNumerator μ₂ θ) =
      if μ₁ = μ₂ then ((Nat.factorial n : ℝ) : ℂ) else 0 := by
  rw [show (fun θ : Fin n → ℝ ↦ star (compactWeylNumerator μ₁ θ) * compactWeylNumerator μ₂ θ) =
      fun θ ↦ compactWeylNumerator μ₂ θ * star (compactWeylNumerator μ₁ θ) from
        funext fun _ ↦ mul_comm _ _]
  unfold torusIntegral; rw [integral_torusCube_compactWeylNumerator_mul_star hμ₂ hμ₁]
  by_cases h : μ₁ = μ₂
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_left_comm,
      inv_mul_cancel₀ (two_pi_ne_zero_complex n), mul_one]; norm_cast
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

/-- **Exact Weyl volume normalization** on $\mathrm{U}(n)$:
$(n!\,(2\pi)^n)^{-1} \int_{[0, 2\pi]^n} |D_n(\theta)|^2\,d\theta = 1$. -/
theorem weylVolume_normalization (n : ℕ) :
    ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
      torusIntegral (fun θ ↦ (weylIntegrationWeight n θ : ℂ)) = 1 := by
  unfold weylIntegrationWeight
  rw [torusIntegral_norm_sq_compactWeylNumerator_of_injective
      (strictAnti_compactWeylShift n).injective, inv_mul_cancel₀ (factorial_ne_zero_complex n)]

end HarishChandraJacobian

/-! ### 3. Weyl Integration Inner Product, Schur–Weyl Orthonormality, and Tensor Multiplicity -/

section WeylInnerAndSchurOrthonormality

/-- Weyl integration inner product on the maximal torus of $\mathrm{U}(n)$:
$\langle f, g \rangle_{\mathrm{Weyl}} \coloneqq (n!)^{-1} I_n(\overline{f}\,g\,|D_n|^2)$
(Weyl 1925; Knapp 2002, Ch. V; Bump 2013, Ch. 17–22). -/
def weylInner {n : ℕ} (f g : (Fin n → ℝ) → ℂ) : ℂ :=
  ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
    torusIntegral (fun θ ↦ star (f θ) * g θ * (weylIntegrationWeight n θ : ℂ))

/-- Bridge between `weylInner` and integration against `compactWeylMeasureWeight`. -/
theorem weylInner_eq_compactWeylMeasureWeight_integral {n : ℕ} (f g : (Fin n → ℝ) → ℂ) :
    weylInner f g =
      ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
        (compactWeylMeasureWeight n θ : ℂ) * (star (f θ) * g θ) := by
  unfold weylInner torusIntegral; rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  rw [compactWeylMeasureWeight_eq_weylIntegrationWeight_div, Complex.ofReal_div]; push_cast; ring

@[simp]
theorem weylInner_one_one (n : ℕ) :
    weylInner (fun _ : Fin n → ℝ ↦ (1 : ℂ)) (fun _ ↦ 1) = 1 := by
  unfold weylInner; simpa using weylVolume_normalization n

theorem weylInner_const_mul_right {n : ℕ} (c : ℂ) (f g : (Fin n → ℝ) → ℂ) :
    weylInner f (fun θ ↦ c * g θ) = c * weylInner f g := by
  unfold weylInner
  rw [show (fun θ : Fin n → ℝ ↦ star (f θ) * (c * g θ) * (weylIntegrationWeight n θ : ℂ)) =
      fun θ ↦ c * (star (f θ) * g θ * (weylIntegrationWeight n θ : ℂ)) from funext fun _ ↦ by ring,
    torusIntegral_const_mul]; ring

theorem weylInner_finset_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : (Fin n → ℝ) → ℂ} {g : ι → (Fin n → ℝ) → ℂ}
    (hf : Continuous f) (hg : ∀ i ∈ s, Continuous (g i)) :
    weylInner f (fun θ ↦ ∑ i ∈ s, g i θ) = ∑ i ∈ s, weylInner f (g i) := by
  unfold weylInner
  rw [show (fun θ : Fin n → ℝ ↦ star (f θ) * (∑ i ∈ s, g i θ) * (weylIntegrationWeight n θ : ℂ)) =
      fun θ ↦ ∑ i ∈ s, star (f θ) * g i θ * (weylIntegrationWeight n θ : ℂ) from
        funext fun θ ↦ by rw [Finset.mul_sum, Finset.sum_mul],
    torusIntegral_finset_sum s, Finset.mul_sum]
  exact fun i hi ↦ (((continuous_star.comp hf).mul (hg i hi)).mul
    (Complex.continuous_ofReal.comp (continuous_weylIntegrationWeight n))).integrableOn_Icc

/-- Conjugate symmetry (Hermitian property) of `weylInner`. -/
theorem weylInner_conj_symm {n : ℕ} (f g : (Fin n → ℝ) → ℂ) :
    weylInner g f = star (weylInner f g) := by
  unfold weylInner
  have hreal : star (((Nat.factorial n : ℝ) : ℂ)⁻¹) = ((Nat.factorial n : ℝ) : ℂ)⁻¹ := by
    rw [show ((Nat.factorial n : ℝ) : ℂ)⁻¹ = (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
  rw [star_mul', hreal, ← torusIntegral_star]; congr 1; congr 1; funext θ
  rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]; ring

theorem weylInner_const_mul_left {n : ℕ} (c : ℂ) (f g : (Fin n → ℝ) → ℂ) :
    weylInner (fun θ ↦ c * f θ) g = star c * weylInner f g := by
  rw [← star_star (weylInner (fun θ ↦ c * f θ) g), ← weylInner_conj_symm,
    weylInner_const_mul_right, star_mul', weylInner_conj_symm, star_star, mul_comm]

theorem weylInner_finset_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℂ} {g : (Fin n → ℝ) → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (hg : Continuous g) :
    weylInner (fun θ ↦ ∑ i ∈ s, f i θ) g = ∑ i ∈ s, weylInner (f i) g := by
  rw [← star_star (weylInner (fun θ ↦ ∑ i ∈ s, f i θ) g), ← weylInner_conj_symm,
    weylInner_finset_sum_right s hg hf, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [weylInner_conj_symm, star_star]

/-- Positive semidefiniteness of `weylInner` on continuous functions. -/
theorem weylInner_self_re_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Continuous f) :
    0 ≤ (weylInner f f).re := by
  have hre := Complex.ofRealCLM.integral_comp_comm
    (((continuous_compactWeylMeasureWeight n).mul (hf.norm.pow 2)).integrableOn_Icc
      (a := (0 : Fin n → ℝ)) (b := fun _ ↦ 2 * Real.pi) (μ := MeasureTheory.volume))
  dsimp only [Complex.ofRealCLM_apply, Pi.mul_apply, Pi.pow_apply] at hre
  rw [weylInner_eq_compactWeylMeasureWeight_integral,
    show (fun θ ↦ (compactWeylMeasureWeight n θ : ℂ) * (star (f θ) * f θ)) =
      fun θ ↦ ((compactWeylMeasureWeight n θ * ‖f θ‖ ^ 2 : ℝ) : ℂ) from funext fun θ ↦ by
        rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_mul], hre, Complex.ofReal_re]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun θ _ ↦
    mul_nonneg (compactWeylMeasureWeight_nonneg n θ) (sq_nonneg _)

/-- **$S_n$-permutation invariance of `weylInner`**. -/
theorem weylInner_comp_perm {n : ℕ} (w : Equiv.Perm (Fin n)) (f g : (Fin n → ℝ) → ℂ) :
    weylInner (fun θ ↦ f (θ ∘ w)) (fun θ ↦ g (θ ∘ w)) = weylInner f g := by
  unfold weylInner; congr 1
  rw [show (fun θ : Fin n → ℝ ↦ star (f (θ ∘ w)) * g (θ ∘ w) * (weylIntegrationWeight n θ : ℂ)) =
      fun θ ↦ star (f (θ ∘ w)) * g (θ ∘ w) * (weylIntegrationWeight n (θ ∘ w) : ℂ) from
        funext fun θ ↦ by rw [weylIntegrationWeight_comp_perm]]
  exact torusIntegral_comp_perm w (fun θ ↦ star (f θ) * g θ * (weylIntegrationWeight n θ : ℂ))

/-- **MAIN THEOREM (Exact Schur–Weyl Character Orthonormality on $\mathrm{U}(n)$)**: for all
dominant weights $d_1, d_2 \in \mathrm{TauCeti.DominantWeight}\,n$,
$\langle \chi_{d_1}, \chi_{d_2} \rangle_{\mathrm{Weyl}} = \delta_{d_1, d_2}$. -/
theorem weylInner_compactWeylCharacter {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n) :
    weylInner (compactWeylCharacter d₁) (compactWeylCharacter d₂) =
      if d₁ = d₂ then 1 else 0 := by
  unfold weylInner
  rw [show (fun θ : Fin n → ℝ ↦ star (compactWeylCharacter d₁ θ) * compactWeylCharacter d₂ θ *
        (weylIntegrationWeight n θ : ℂ)) =
      fun θ ↦ star (compactWeylNumerator (fun k ↦ d₁.1 k + compactWeylShift n k) θ) *
        compactWeylNumerator (fun k ↦ d₂.1 k + compactWeylShift n k) θ from funext fun θ ↦ by
        rw [ofReal_weylIntegrationWeight, ← compactWeylCharacter_mul_denom d₁ θ,
          ← compactWeylCharacter_mul_denom d₂ θ, star_mul']; ring,
    torusIntegral_star_mul_compactWeylNumerator
      (strictAnti_add_compactWeylShift d₁.antitone) (strictAnti_add_compactWeylShift d₂.antitone)]
  by_cases hd : d₁ = d₂
  · subst hd; rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ (factorial_ne_zero_complex n)]
  · rw [ite_eq_right (fun h ↦ hd (Subtype.ext (funext fun k ↦ add_right_cancel (congrFun h k)))),
      ite_eq_right hd, mul_zero]

/-- **Multiplicity extraction for finite character combinations**:
$\langle \chi_{d_0}, \sum_{d \in S} c_d \chi_d \rangle_{\mathrm{Weyl}} = c_{d_0}$ if $d_0 \in S$
and $0$ otherwise. -/
theorem weylInner_compactWeylCharacter_sum {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ)
    (d₀ : TauCeti.DominantWeight n) :
    weylInner (compactWeylCharacter d₀) (fun θ ↦ ∑ d ∈ S, c d * compactWeylCharacter d θ) =
      if d₀ ∈ S then c d₀ else 0 := by
  rw [weylInner_finset_sum_right S (g := fun d θ ↦ c d * compactWeylCharacter d θ)
    (continuous_compactWeylCharacter d₀)
    (fun d _ ↦ continuous_const.mul (continuous_compactWeylCharacter d))]
  simp_rw [weylInner_const_mul_right, weylInner_compactWeylCharacter]
  by_cases hmem : d₀ ∈ S
  · rw [ite_eq_left hmem, Finset.sum_eq_single d₀
      (fun _ _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero]) (fun hnot ↦ absurd hmem hnot)]; simp
  · rw [ite_eq_right hmem]
    exact Finset.sum_eq_zero fun d hd ↦ by
      rw [ite_eq_right (fun h : d₀ = d ↦ hmem (h ▸ hd)), mul_zero]

/-- **Weyl–Plancherel inner product formula** for finite character combinations. -/
theorem weylInner_characterSum_characterSum {n : ℕ}
    (S₁ S₂ : Finset (TauCeti.DominantWeight n)) (c₁ c₂ : TauCeti.DominantWeight n → ℂ) :
    weylInner (fun θ ↦ ∑ d ∈ S₁, c₁ d * compactWeylCharacter d θ)
      (fun θ ↦ ∑ d ∈ S₂, c₂ d * compactWeylCharacter d θ) =
      ∑ d ∈ S₁ ∩ S₂, star (c₁ d) * c₂ d := by
  rw [weylInner_finset_sum_left S₁ (f := fun d θ ↦ c₁ d * compactWeylCharacter d θ)
    (g := fun θ ↦ ∑ d ∈ S₂, c₂ d * compactWeylCharacter d θ)
    (fun d _ ↦ continuous_const.mul (continuous_compactWeylCharacter d))
    (continuous_finset_sum_twi S₂ fun d _ ↦
      continuous_const.mul (continuous_compactWeylCharacter d))]
  simp_rw [weylInner_const_mul_left, weylInner_compactWeylCharacter_sum, mul_ite, mul_zero,
    ← Finset.sum_filter]
  exact Finset.sum_congr (by ext x; simp [Finset.mem_inter, Finset.mem_filter]) fun _ _ ↦ rfl

/-- **Weyl–Plancherel $L^2$-norm theorem**:
$\langle \sum_{d \in S} c_d \chi_d, \sum_{d \in S} c_d \chi_d \rangle_{\mathrm{Weyl}} =
\sum_{d \in S} \|c_d\|^2$. -/
theorem weylInner_characterSum_self {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ) :
    weylInner (fun θ ↦ ∑ d ∈ S, c d * compactWeylCharacter d θ)
      (fun θ ↦ ∑ d ∈ S, c d * compactWeylCharacter d θ) =
      ∑ d ∈ S, ((‖c d‖ ^ 2 : ℝ) : ℂ) := by
  rw [weylInner_characterSum_characterSum, Finset.inter_self]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Uniqueness of irreducible character expansions on $[0, 2\pi]^n$. -/
theorem eq_zero_of_compactWeylCharacter_sum_eq_zero {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ)
    (hzero : ∀ θ ∈ Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
      (∑ d ∈ S, c d * compactWeylCharacter d θ) = 0) :
    ∀ d ∈ S, c d = 0 := fun d hd ↦ by
  have hval := weylInner_compactWeylCharacter_sum S c d
  rw [ite_eq_left hd] at hval
  have hint0 : weylInner (compactWeylCharacter d)
      (fun θ ↦ ∑ d' ∈ S, c d' * compactWeylCharacter d' θ) = 0 := by
    unfold weylInner torusIntegral
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      (fun θ hθ ↦ by dsimp only; rw [hzero θ hθ, mul_zero, zero_mul]), mul_zero, mul_zero]
  exact hval.symm.trans hint0

/-- **Linear independence of irreducible $\mathrm{U}(n)$ Weyl characters** over $\mathbb{C}$. -/
theorem linearIndependent_compactWeylCharacter (n : ℕ) :
    LinearIndependent ℂ (compactWeylCharacter (n := n)) := by
  rw [linearIndependent_iff']
  intro s g hg d hd
  refine eq_zero_of_compactWeylCharacter_sum_eq_zero s g (fun θ _ ↦ ?_) d hd
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg θ

private lemma eval_alternant_exp_eq_compactWeylNumerator {n : ℕ} (β : Fin n → ℕ) (θ : Fin n → ℝ) :
    MvPolynomial.eval (fun k : Fin n ↦ Complex.exp (Complex.I * (θ k : ℂ)))
        (TauCeti.alternant (Fin n) ℂ β) =
      compactWeylNumerator (fun k ↦ (β k : ℤ)) θ := by
  rw [TauCeti.alternant_eq_sum, map_sum, compactWeylNumerator_eq_det, Matrix.det_apply',
    ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change MvPolynomial.eval (fun k : Fin n ↦ Complex.exp (Complex.I * (θ k : ℂ)))
      (Equiv.Perm.sign σ⁻¹ • ∏ i : Fin n, MvPolynomial.X (σ⁻¹ i) ^ β i) = _
  rw [Equiv.Perm.sign_inv, Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  simp only [Matrix.of_apply]; congr 1; rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hinv : σ⁻¹ (σ k) = k := by change (σ⁻¹ * σ) k = k; rw [inv_mul_cancel, Equiv.Perm.one_apply]
  simp only [hinv, map_pow, MvPolynomial.eval_X, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma mul_detPow_compactWeylNumerator {n : ℕ} (m : ℤ) (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    (∏ k : Fin n, Complex.exp (Complex.I * (m : ℂ) * (θ k : ℂ))) * compactWeylNumerator μ θ =
      compactWeylNumerator (fun k ↦ μ k + m) θ := by
  rw [compactWeylNumerator_eq_det, compactWeylNumerator_eq_det, Matrix.det_apply',
    Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply]; rw [mul_left_comm, ← Finset.prod_mul_distrib]; congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **Littlewood–Richardson tensor-product multiplicity** $c^{d_3}_{d_1, d_2} \in \mathbb{N}$ for
dominant weights $d_1, d_2, d_3 \in \mathrm{TauCeti.DominantWeight}\,n$. -/
def tensorProductMult {n : ℕ} (d₁ d₂ d₃ : TauCeti.DominantWeight n) : ℕ :=
  if 0 ≤ (d₃.shift (-(d₁.detShift + d₂.detShift))).detShift ∧
      (d₃.shift (-(d₁.detShift + d₂.detShift))).shape.card =
        d₁.detShiftShape.card + d₂.detShiftShape.card then
    Nat.card (TauCeti.LRTableau d₁.detShiftShape
      (d₃.shift (-(d₁.detShift + d₂.detShift))).shape d₂.detShiftShape)
  else 0

/-- **Exact Littlewood–Richardson / Clebsch–Gordan product identity for $\mathrm{U}(n)$ Weyl
characters**. -/
theorem compactWeylCharacter_mul_eq_sum_lrTableau {n : ℕ}
    (d₁ d₂ : TauCeti.DominantWeight n) (θ : Fin n → ℝ) :
    compactWeylCharacter d₁ θ * compactWeylCharacter d₂ θ =
      ∑ ν : (d₁.detShiftShape.card + d₂.detShiftShape.card).Partition with
          (YoungDiagram.ofPartition ν).colLen 0 ≤ n,
        (Nat.card (TauCeti.LRTableau d₁.detShiftShape (YoungDiagram.ofPartition ν)
            d₂.detShiftShape) : ℂ) *
          compactWeylCharacter
            ((TauCeti.weightOfShape n (YoungDiagram.ofPartition ν)).shift
              (d₁.detShift + d₂.detShift)) θ := by
  let S := Finset.univ.filter fun ν : (d₁.detShiftShape.card + d₂.detShiftShape.card).Partition ↦
    (YoungDiagram.ofPartition ν).colLen 0 ≤ n
  let cLR : (d₁.detShiftShape.card + d₂.detShiftShape.card).Partition → ℕ := fun ν ↦
    Nat.card (TauCeti.LRTableau d₁.detShiftShape (YoungDiagram.ofPartition ν) d₂.detShiftShape)
  let R : (Fin n → ℝ) → ℂ := fun φ ↦ ∑ ν ∈ S, (cLR ν : ℂ) * compactWeylCharacter
    ((TauCeti.weightOfShape n (YoungDiagram.ofPartition ν)).shift (d₁.detShift + d₂.detShift)) φ
  exact congrFun (Continuous.ext_on (dense_weylRegularAngles n)
    ((continuous_compactWeylCharacter d₁).mul (continuous_compactWeylCharacter d₂))
    (continuous_finset_sum_twi S fun _ _ ↦ continuous_const.mul (continuous_compactWeylCharacter _))
    fun φ hφ ↦ mul_right_cancel₀ (pow_ne_zero 2 hφ) <| by
      let ev := MvPolynomial.eval (fun k : Fin n ↦ Complex.exp (Complex.I * (φ k : ℂ)))
      let D : ℂ := compactWeylNumerator (compactWeylShift n) φ
      let P : ℤ → ℂ := fun m ↦ ∏ k : Fin n, Complex.exp (Complex.I * (m : ℂ) * (φ k : ℂ))
      have hsh : (fun k : Fin n ↦ ((n - 1 - k.1 : ℕ) : ℤ)) = compactWeylShift n := funext fun k ↦
        by have := k.2; exact (Int.ofNat_sub (by omega : k.1 ≤ n - 1)).trans (by
          rw [Int.ofNat_sub (by omega : 1 ≤ n)]; rfl)
      have hdn : ∀ (Y : YoungDiagram) (m : ℤ), Y.colLen 0 ≤ n →
          P m * (ev (TauCeti.diagramSchurPoly n ℂ Y) * D) =
            compactWeylCharacter ((TauCeti.weightOfShape n Y).shift m) φ * D := fun Y m hY ↦ by
        have h1 := congrArg ev (TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) n Y hY)
        rw [map_mul, eval_alternant_exp_eq_compactWeylNumerator,
          eval_alternant_exp_eq_compactWeylNumerator, hsh] at h1
        dsimp only [P, D]; rw [h1, mul_detPow_compactWeylNumerator, compactWeylCharacter_mul_denom]
        congr 1; funext k; rw [YoungDiagram.betaNumber_def]; have := congrFun hsh k
        simp only [TauCeti.DominantWeight.shift_apply, TauCeti.weightOfShape_apply]
        push_cast; linarith
      have hLf : ∀ d : TauCeti.DominantWeight n, compactWeylCharacter d φ * D =
          P d.detShift * (ev (TauCeti.diagramSchurPoly n ℂ d.detShiftShape) * D) := fun d ↦ by
        rw [hdn d.detShiftShape d.detShift d.colLen_zero_detShiftShape_le,
          TauCeti.DominantWeight.shift_weightOfShape_detShiftShape]
      have hdm : P d₁.detShift * P d₂.detShift = P (d₁.detShift + d₂.detShift) := by
        dsimp only [P]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hlr := congrArg ev
        (TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau (R := ℂ) (N := n)
          d₁.detShiftShape d₂.detShiftShape)
      rw [map_mul, map_sum] at hlr
      change compactWeylCharacter d₁ φ * compactWeylCharacter d₂ φ * D ^ 2 = R φ * D ^ 2
      rw [show compactWeylCharacter d₁ φ * compactWeylCharacter d₂ φ * D ^ 2 =
            P (d₁.detShift + d₂.detShift) * (ev (TauCeti.diagramSchurPoly n ℂ d₁.detShiftShape) *
              ev (TauCeti.diagramSchurPoly n ℂ d₂.detShiftShape)) * D ^ 2 by
          calc _ = (compactWeylCharacter d₁ φ * D) * (compactWeylCharacter d₂ φ * D) := by ring
            _ = _ := by rw [hLf d₁, hLf d₂, ← hdm]; ring,
        hlr, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ν : (d₁.detShiftShape.card + d₂.detShiftShape.card).Partition ↦
            (YoungDiagram.ofPartition ν).colLen 0 ≤ n)]
      have htail : ∑ ν ∈ Finset.univ.filter
          (fun ν : (d₁.detShiftShape.card + d₂.detShiftShape.card).Partition ↦
            ¬ (YoungDiagram.ofPartition ν).colLen 0 ≤ n),
          P (d₁.detShift + d₂.detShift) *
            ev (cLR ν • TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition ν)) * D ^ 2 = 0 :=
        Finset.sum_eq_zero fun ν hν ↦ by
          rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen
            (Nat.lt_of_not_le (Finset.mem_filter.mp hν).2), smul_zero, map_zero, mul_zero, zero_mul]
      rw [htail, add_zero]; dsimp only [R]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_; rw [map_nsmul, nsmul_eq_mul]
      have ht := hdn (YoungDiagram.ofPartition ν) (d₁.detShift + d₂.detShift)
        (Finset.mem_filter.mp hν).2
      calc _ = (cLR ν : ℂ) * (P (d₁.detShift + d₂.detShift) *
                (ev (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition ν)) * D)) * D := by ring
        _ = _ := by rw [ht]; ring) θ

/-- **Exact Littlewood–Richardson / Clebsch–Gordan multiplicity extraction via Weyl integration**:
$\langle \chi_{d_3}, \chi_{d_1} \cdot \chi_{d_2} \rangle_{\mathrm{Weyl}} = c^{d_3}_{d_1, d_2}$. -/
theorem weylInner_compactWeylCharacter_mul_eq_tensorProductMult {n : ℕ}
    (d₁ d₂ d₃ : TauCeti.DominantWeight n) :
    weylInner (compactWeylCharacter d₃)
        (fun θ ↦ compactWeylCharacter d₁ θ * compactWeylCharacter d₂ θ) =
      (tensorProductMult d₁ d₂ d₃ : ℂ) := by
  let S := Finset.univ.filter fun ν : (d₁.detShiftShape.card + d₂.detShiftShape.card).Partition ↦
    (YoungDiagram.ofPartition ν).colLen 0 ≤ n
  rw [funext (compactWeylCharacter_mul_eq_sum_lrTableau d₁ d₂), weylInner_finset_sum_right S
    (g := fun ν θ ↦ (Nat.card (TauCeti.LRTableau d₁.detShiftShape (YoungDiagram.ofPartition ν)
        d₂.detShiftShape) : ℂ) * compactWeylCharacter
      ((TauCeti.weightOfShape n (YoungDiagram.ofPartition ν)).shift (d₁.detShift + d₂.detShift)) θ)
    (continuous_compactWeylCharacter d₃)
    (fun _ _ ↦ continuous_const.mul (continuous_compactWeylCharacter _))]
  simp_rw [weylInner_const_mul_right, weylInner_compactWeylCharacter]
  set m : ℤ := d₁.detShift + d₂.detShift
  set w₃ : TauCeti.DominantWeight n := d₃.shift (-m)
  have hshift_eq : ∀ {ν : (d₁.detShiftShape.card + d₂.detShiftShape.card).Partition},
      d₃ = (TauCeti.weightOfShape n (YoungDiagram.ofPartition ν)).shift m →
        w₃ = TauCeti.weightOfShape n (YoungDiagram.ofPartition ν) := fun heq ↦ by
    dsimp only [w₃]
    rw [heq, TauCeti.DominantWeight.shift_shift, add_neg_cancel, TauCeti.DominantWeight.shift_zero]
  unfold tensorProductMult
  by_cases hcond : 0 ≤ w₃.detShift ∧ w₃.shape.card = d₁.detShiftShape.card + d₂.detShiftShape.card
  · rw [ite_eq_left hcond]
    let ν₀ := w₃.shape.toPartition hcond.2
    have hν₀_of : YoungDiagram.ofPartition ν₀ = w₃.shape :=
      YoungDiagram.ofPartition_toPartition hcond.2
    have hν₀_wt : (TauCeti.weightOfShape n (YoungDiagram.ofPartition ν₀)).shift m = d₃ := by
      rw [hν₀_of, TauCeti.weightOfShape_shape
        ((TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift w₃).mpr hcond.1)]
      dsimp only [w₃]
      rw [TauCeti.DominantWeight.shift_shift, neg_add_cancel, TauCeti.DominantWeight.shift_zero]
    rw [Finset.sum_eq_single ν₀]
    · rw [hν₀_wt, ite_eq_left rfl, mul_one, hν₀_of]
    · exact fun ν hν hne ↦ by
        rw [ite_eq_right (fun heq ↦ hne <| YoungDiagram.ofPartition_injective <| by
          rw [hν₀_of, hshift_eq heq, TauCeti.shape_weightOfShape (Finset.mem_filter.mp hν).2]),
          mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν₀_of ▸ TauCeti.DominantWeight.colLen_zero_shape_le w₃⟩) hnot
  · rw [ite_eq_right hcond, Nat.cast_zero]
    exact Finset.sum_eq_zero fun ν hν ↦ by
      rw [ite_eq_right (fun heq ↦ by
        have hw := hshift_eq heq
        exact hcond ⟨(TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift w₃).mp
            (hw ▸ TauCeti.isPolynomial_weightOfShape _ _),
          by rw [hw, TauCeti.shape_weightOfShape (Finset.mem_filter.mp hν).2,
            YoungDiagram.card_ofPartition]⟩), mul_zero]

/-- General multiplicity extraction from any explicit tensor-product decomposition. -/
theorem weylInner_compactWeylCharacter_mul_of_decomp {n : ℕ}
    (d₁ d₂ d₃ : TauCeti.DominantWeight n)
    (S : Finset (TauCeti.DominantWeight n)) (m : TauCeti.DominantWeight n → ℂ)
    (hdecomp : ∀ θ : Fin n → ℝ,
      compactWeylCharacter d₁ θ * compactWeylCharacter d₂ θ =
        ∑ d ∈ S, m d * compactWeylCharacter d θ) :
    weylInner (compactWeylCharacter d₃)
        (fun θ ↦ compactWeylCharacter d₁ θ * compactWeylCharacter d₂ θ) =
      if d₃ ∈ S then m d₃ else 0 := by
  rw [funext hdecomp, weylInner_compactWeylCharacter_sum]

/-- Symmetry of tensor-product multiplicities: $c^{d_3}_{d_1, d_2} = c^{d_3}_{d_2, d_1}$. -/
theorem tensorProductMult_comm {n : ℕ} (d₁ d₂ d₃ : TauCeti.DominantWeight n) :
    tensorProductMult d₁ d₂ d₃ = tensorProductMult d₂ d₁ d₃ := by
  have h1 := weylInner_compactWeylCharacter_mul_eq_tensorProductMult d₁ d₂ d₃
  have h2 := weylInner_compactWeylCharacter_mul_eq_tensorProductMult d₂ d₁ d₃
  rw [show (fun θ : Fin n → ℝ ↦ compactWeylCharacter d₁ θ * compactWeylCharacter d₂ θ) =
      fun θ ↦ compactWeylCharacter d₂ θ * compactWeylCharacter d₁ θ from
    funext fun _ ↦ mul_comm _ _] at h1
  exact Nat.cast_injective (R := ℂ) (h1.symm.trans h2)

/-- **Frobenius reciprocity / dual-character invariance** for $\mathrm{U}(n)$ tensor-product
multiplicities. -/
theorem weylInner_compactWeylCharacter_mul_dual {n : ℕ}
    (d₁ d₂ d₃ : TauCeti.DominantWeight n) :
    weylInner (compactWeylCharacter d₃)
        (fun θ ↦ compactWeylCharacter d₁ θ * compactWeylCharacter d₂ θ) =
      weylInner (compactWeylCharacter d₁.dual)
        (fun θ ↦ compactWeylCharacter d₂ θ * compactWeylCharacter d₃.dual θ) := by
  unfold weylInner; congr 1; congr 1; funext θ; dsimp only
  rw [compactWeylCharacter_dual d₁ θ, compactWeylCharacter_dual d₃ θ, star_star]; ring

end WeylInnerAndSchurOrthonormality

/-! ### 4. Endoscopic Transfer Weyl–Plancherel Theory on $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ -/

section EndoscopicWeylPlancherel

/-- Product-group Weyl integration inner product on $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$
(Labesse 2011, §1.5 & §5). -/
def weylProductInner {n₁ n₂ : ℕ} (f g : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ) : ℂ :=
  ((Nat.factorial n₁ : ℝ) * (Nat.factorial n₂ : ℝ) : ℂ)⁻¹ *
    torusIntegral (fun θ₁ ↦ torusIntegral (fun θ₂ ↦
      star (f θ₁ θ₂) * g θ₁ θ₂ *
        ((weylIntegrationWeight n₁ θ₁ : ℂ) * (weylIntegrationWeight n₂ θ₂ : ℂ))))

/-- Bridge between `weylProductInner` and iterated `compactWeylMeasureWeight` integration. -/
theorem weylProductInner_eq_compactWeylMeasureWeight_integral {n₁ n₂ : ℕ}
    (f g : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ) :
    weylProductInner f g =
      ∫ θ₁ in Set.Icc (0 : Fin n₁ → ℝ) (fun _ ↦ 2 * Real.pi),
        ∫ θ₂ in Set.Icc (0 : Fin n₂ → ℝ) (fun _ ↦ 2 * Real.pi),
          (compactWeylMeasureWeight n₁ θ₁ : ℂ) * (compactWeylMeasureWeight n₂ θ₂ : ℂ) *
            (star (f θ₁ θ₂) * g θ₁ θ₂) := by
  unfold weylProductInner torusIntegral; simp_rw [MeasureTheory.integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun θ₁ _ ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun θ₂ _ ↦ ?_
  simp only [compactWeylMeasureWeight_eq_weylIntegrationWeight_div, Complex.ofReal_div]
  push_cast; ring

theorem weylProductInner_const_mul_right {n₁ n₂ : ℕ} (c : ℂ)
    (f g : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ) :
    weylProductInner f (fun θ₁ θ₂ ↦ c * g θ₁ θ₂) = c * weylProductInner f g := by
  unfold weylProductInner
  simp_rw [show ∀ θ₁, (fun θ₂ ↦ star (f θ₁ θ₂) * (c * g θ₁ θ₂) *
      ((weylIntegrationWeight n₁ θ₁ : ℂ) * (weylIntegrationWeight n₂ θ₂ : ℂ))) =
    fun θ₂ ↦ c * (star (f θ₁ θ₂) * g θ₁ θ₂ *
      ((weylIntegrationWeight n₁ θ₁ : ℂ) * (weylIntegrationWeight n₂ θ₂ : ℂ))) from
    fun _ ↦ funext fun _ ↦ by ring, torusIntegral_const_mul]; ring

theorem weylProductInner_finset_sum_right {n₁ n₂ : ℕ} {ι : Type*} (s : Finset ι)
    {f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ} {g : ι → (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ}
    (hf : Continuous (Function.uncurry f))
    (hg : ∀ i ∈ s, Continuous (Function.uncurry (g i))) :
    weylProductInner f (fun θ₁ θ₂ ↦ ∑ i ∈ s, g i θ₁ θ₂) = ∑ i ∈ s, weylProductInner f (g i) := by
  unfold weylProductInner
  let F (i : ι) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : ℂ := star (f θ₁ θ₂) * g i θ₁ θ₂ *
    ((weylIntegrationWeight n₁ θ₁ : ℂ) * (weylIntegrationWeight n₂ θ₂ : ℂ))
  have hcont : ∀ i ∈ s, Continuous (Function.uncurry (F i)) := fun i hi ↦
    ((continuous_star.comp hf).mul (hg i hi)).mul
      (((Complex.continuous_ofReal.comp (continuous_weylIntegrationWeight n₁)).comp
          continuous_fst).mul
        ((Complex.continuous_ofReal.comp (continuous_weylIntegrationWeight n₂)).comp
          continuous_snd))
  simp_rw [show ∀ θ₁, torusIntegral (fun θ₂ ↦ star (f θ₁ θ₂) * (∑ i ∈ s, g i θ₁ θ₂) *
        ((weylIntegrationWeight n₁ θ₁ : ℂ) * (weylIntegrationWeight n₂ θ₂ : ℂ))) =
      ∑ i ∈ s, torusIntegral (fun θ₂ ↦ F i θ₁ θ₂) from fun θ₁ ↦ by
        rw [show (fun θ₂ ↦ star (f θ₁ θ₂) * (∑ i ∈ s, g i θ₁ θ₂) *
            ((weylIntegrationWeight n₁ θ₁ : ℂ) * (weylIntegrationWeight n₂ θ₂ : ℂ))) =
            fun θ₂ ↦ ∑ i ∈ s, F i θ₁ θ₂ from funext fun θ₂ ↦ by
              dsimp only [F]; rw [Finset.mul_sum, Finset.sum_mul]]
        exact torusIntegral_finset_sum s fun i hi ↦
          ((hcont i hi).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc]
  rw [torusIntegral_finset_sum s, Finset.mul_sum]
  exact fun i hi ↦
    ((integrable_torusCube_prod_of_continuous (hcont i hi)).integral_prod_left).const_mul _

/-- Separation of variables for `weylProductInner` on outer products `f₁ ⊠ f₂` and `g₁ ⊠ g₂`. -/
theorem weylProductInner_mul_sep {n₁ n₂ : ℕ}
    (f₁ g₁ : (Fin n₁ → ℝ) → ℂ) (f₂ g₂ : (Fin n₂ → ℝ) → ℂ) :
    weylProductInner (fun θ₁ θ₂ ↦ f₁ θ₁ * f₂ θ₂) (fun θ₁ θ₂ ↦ g₁ θ₁ * g₂ θ₂) =
      weylInner f₁ g₁ * weylInner f₂ g₂ := by
  unfold weylProductInner weylInner
  simp_rw [show ∀ θ₁, (fun θ₂ ↦ star (f₁ θ₁ * f₂ θ₂) * (g₁ θ₁ * g₂ θ₂) *
      ((weylIntegrationWeight n₁ θ₁ : ℂ) * (weylIntegrationWeight n₂ θ₂ : ℂ))) =
    fun θ₂ ↦ (star (f₁ θ₁) * g₁ θ₁ * (weylIntegrationWeight n₁ θ₁ : ℂ)) *
      (star (f₂ θ₂) * g₂ θ₂ * (weylIntegrationWeight n₂ θ₂ : ℂ)) from
    fun _ ↦ funext fun _ ↦ by rw [star_mul']; ring, torusIntegral_mul_sep]
  rw [mul_inv]; ring

/-- Orthonormality of outer-product Weyl characters $\chi_{d_1} \boxtimes \chi_{d_2}$. -/
theorem weylProductInner_outerChar {n₁ n₂ : ℕ}
    (d₁ d₁' : TauCeti.DominantWeight n₁) (d₂ d₂' : TauCeti.DominantWeight n₂) :
    weylProductInner
      (fun θ₁ θ₂ ↦ compactWeylCharacter d₁ θ₁ * compactWeylCharacter d₂ θ₂)
      (fun θ₁ θ₂ ↦ compactWeylCharacter d₁' θ₁ * compactWeylCharacter d₂' θ₂) =
      if d₁ = d₁' ∧ d₂ = d₂' then 1 else 0 := by
  rw [weylProductInner_mul_sep, weylInner_compactWeylCharacter, weylInner_compactWeylCharacter]
  by_cases h1 : d₁ = d₁' <;> by_cases h2 : d₂ = d₂' <;> simp [h1, h2]

/-- **Exact pointwise shuffle expansion of `endoscopicCharacterTransfer`** on
$\mathbb{R}^{n_1} \times \mathbb{R}^{n_2}$. -/
theorem endoscopicCharacterTransfer_eq_sum_shuffle {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    endoscopicCharacterTransfer d θ₁ θ₂ =
      ∑ w ∈ (shufflePermFinset n₁ n₂).attach,
        ((Equiv.Perm.sign w.1 : ℤ) : ℂ) *
          (compactWeylCharacter
              (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2)) θ₁ *
            compactWeylCharacter
              (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2)) θ₂) := by
  let dL (w : {w // w ∈ shufflePermFinset n₁ n₂}) :=
    endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2)
  let dR (w : {w // w ∈ shufflePermFinset n₁ n₂}) :=
    endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2)
  let R (φ₁ : Fin n₁ → ℝ) (φ₂ : Fin n₂ → ℝ) : ℂ := ∑ w ∈ (shufflePermFinset n₁ n₂).attach,
    ((Equiv.Perm.sign w.1 : ℤ) : ℂ) *
      (compactWeylCharacter (dL w) φ₁ * compactWeylCharacter (dR w) φ₂)
  have hL_cont := continuous_endoscopicCharacterTransfer d
  have hR_cont : Continuous (Function.uncurry R) :=
    continuous_finset_sum_twi _ fun _ _ ↦ continuous_const.mul
      (((continuous_compactWeylCharacter _).comp continuous_fst).mul
        ((continuous_compactWeylCharacter _).comp continuous_snd))
  have hreg : ∀ (φ₁ : Fin n₁ → ℝ) (φ₂ : Fin n₂ → ℝ),
      compactWeylNumerator (compactWeylShift n₁) φ₁ ≠ 0 →
      compactWeylNumerator (compactWeylShift n₂) φ₂ ≠ 0 →
      endoscopicCharacterTransfer d φ₁ φ₂ = R φ₁ φ₂ := fun φ₁ φ₂ h₁ h₂ ↦
    mul_left_cancel₀ (mul_ne_zero h₁ h₂) <| by
      rw [endoscopicCharacterTransfer_mul_denom, mul_comm, compactWeylCharacter_mul_denom,
        compactWeylNumerator_eq_det, Matrix.det_apply']
      let eSub : {w // w ∈ shufflePermFinset n₁ n₂} ≃ {w // IsShufflePerm n₁ n₂ w} :=
        Equiv.subtypeEquivRight fun w ↦ mem_shufflePermFinset w
      let eCoset := (Equiv.prodCongr eSub
        (Equiv.refl (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).trans
          (parabolicCosetEquiv n₁ n₂).symm
      rw [← Equiv.sum_comp eCoset, Fintype.sum_prod_type, Finset.univ_eq_attach]
      dsimp only [R]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fintype.sum_prod_type]
      have hsh := endoscopicWeight_shifted_append d w.1 ((mem_shufflePermFinset w.1).mp w.2)
      have hterm : ∀ (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)),
          ((Equiv.Perm.sign (eCoset (w, σ₁, σ₂)) : ℤ) : ℂ) *
              ∏ k : Fin (n₁ + n₂), (Matrix.of fun r c ↦ Complex.exp (Complex.I *
                  ((d.1 r + compactWeylShift (n₁ + n₂) r : ℤ) : ℂ) *
                  ((Fin.append φ₁ φ₂ c : ℝ) : ℂ))) (eCoset (w, σ₁, σ₂) k) k =
          ((Equiv.Perm.sign w.1 : ℤ) : ℂ) *
            ((((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ∏ i : Fin n₁, Complex.exp (Complex.I *
                (((dL w).1 (σ₁ i) + compactWeylShift n₁ (σ₁ i) : ℤ) : ℂ) * (φ₁ i : ℂ))) *
             (((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * ∏ j : Fin n₂, Complex.exp (Complex.I *
                (((dR w).1 (σ₂ j) + compactWeylShift n₂ (σ₂ j) : ℤ) : ℂ) * (φ₂ j : ℂ)))) := by
        intro σ₁ σ₂
        rw [show eCoset (w, σ₁, σ₂) = w.1 * parabolicBlockPermHom n₁ n₂ (σ₁, σ₂) from
          parabolicCosetEquiv_symm_apply (eSub w) (σ₁, σ₂), map_mul, sign_parabolicBlockPermHom,
          Fin.prod_univ_add]
        simp only [Matrix.of_apply, Equiv.Perm.mul_apply, parabolicBlockPermHom_castAdd,
          parabolicBlockPermHom_natAdd]
        simp_rw [Fin.append_left φ₁ φ₂, Fin.append_right φ₁ φ₂,
          show ∀ i : Fin n₁, d.1 (w.1 (Fin.castAdd n₂ (σ₁ i))) +
              compactWeylShift (n₁ + n₂) (w.1 (Fin.castAdd n₂ (σ₁ i))) =
              (dL w).1 (σ₁ i) + compactWeylShift n₁ (σ₁ i) from fun i ↦ by
            simpa only [Fin.append_left, Function.comp_apply] using
              (congrFun hsh (Fin.castAdd n₂ (σ₁ i))).symm,
          show ∀ j : Fin n₂, d.1 (w.1 (Fin.natAdd n₁ (σ₂ j))) +
              compactWeylShift (n₁ + n₂) (w.1 (Fin.natAdd n₁ (σ₂ j))) =
              (dR w).1 (σ₂ j) + compactWeylShift n₂ (σ₂ j) from fun j ↦ by
            simpa only [Fin.append_right, Function.comp_apply] using
              (congrFun hsh (Fin.natAdd n₁ (σ₂ j))).symm]
        push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hnum : ∀ {m : ℕ} (dw : TauCeti.DominantWeight m) (φ : Fin m → ℝ),
          (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, Complex.exp
            (Complex.I * ((dw.1 (σ i) + compactWeylShift m (σ i) : ℤ) : ℂ) * (φ i : ℂ))) =
            compactWeylCharacter dw φ * compactWeylNumerator (compactWeylShift m) φ := fun dw φ ↦ by
        rw [compactWeylCharacter_mul_denom, compactWeylNumerator_eq_det, Matrix.det_apply']
        simp only [Matrix.of_apply]
      rw [hnum (dL w) φ₁, hnum (dR w) φ₂]; ring
  exact congrFun (Continuous.ext_on (dense_weylRegularAngles n₁)
    (hL_cont.comp (continuous_id.prodMk continuous_const))
    (hR_cont.comp (continuous_id.prodMk continuous_const))
    fun φ₁ h₁ ↦ congrFun (Continuous.ext_on (dense_weylRegularAngles n₂)
      (hL_cont.comp (continuous_const.prodMk continuous_id))
      (hR_cont.comp (continuous_const.prodMk continuous_id))
      fun φ₂ h₂ ↦ hreg φ₁ φ₂ h₁ h₂) θ₂) θ₁

private lemma weylProductInner_outerChar_transfer_eq_sum {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂) :
    weylProductInner (fun θ₁ θ₂ ↦ compactWeylCharacter d₁ θ₁ * compactWeylCharacter d₂ θ₂)
      (endoscopicCharacterTransfer d) =
      ∑ u ∈ (shufflePermFinset n₁ n₂).attach,
        if d₁ = endoscopicWeightLeft d u.1 ((mem_shufflePermFinset u.1).mp u.2) ∧
            d₂ = endoscopicWeightRight d u.1 ((mem_shufflePermFinset u.1).mp u.2) then
          ((Equiv.Perm.sign u.1 : ℤ) : ℂ) else 0 := by
  let g (u : {u // u ∈ shufflePermFinset n₁ n₂}) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : ℂ :=
    ((Equiv.Perm.sign u.1 : ℤ) : ℂ) *
      (compactWeylCharacter (endoscopicWeightLeft d u.1 ((mem_shufflePermFinset u.1).mp u.2)) θ₁ *
        compactWeylCharacter (endoscopicWeightRight d u.1 ((mem_shufflePermFinset u.1).mp u.2)) θ₂)
  have htr : endoscopicCharacterTransfer d = fun θ₁ θ₂ ↦
      ∑ u ∈ (shufflePermFinset n₁ n₂).attach, g u θ₁ θ₂ :=
    funext fun θ₁ ↦ funext fun θ₂ ↦ endoscopicCharacterTransfer_eq_sum_shuffle d θ₁ θ₂
  rw [htr, weylProductInner_finset_sum_right (shufflePermFinset n₁ n₂).attach
    (((continuous_compactWeylCharacter _).comp continuous_fst).mul
      ((continuous_compactWeylCharacter _).comp continuous_snd))
    (fun _ _ ↦ continuous_const.mul
      (((continuous_compactWeylCharacter _).comp continuous_fst).mul
        ((continuous_compactWeylCharacter _).comp continuous_snd)))]
  simp_rw [g, weylProductInner_const_mul_right, weylProductInner_outerChar, mul_ite, mul_one,
    mul_zero]

/-- **Endoscopic transfer component projection (matching shuffle weight)**: pairing
$\chi_{d_1} \boxtimes \chi_{d_2}$ against `endoscopicCharacterTransfer d` at a shuffle pair
$(d_1, d_2) = (\mathrm{left}(d, w), \mathrm{right}(d, w))$ yields $\mathrm{sgn}(w)$. -/
theorem weylProductInner_endoscopicCharacterTransfer_of_shuffle {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) :
    weylProductInner
      (fun θ₁ θ₂ ↦ compactWeylCharacter (endoscopicWeightLeft d w hw) θ₁ *
        compactWeylCharacter (endoscopicWeightRight d w hw) θ₂)
      (endoscopicCharacterTransfer d) = ((Equiv.Perm.sign w : ℤ) : ℂ) := by
  rw [weylProductInner_outerChar_transfer_eq_sum]
  let w₀ : {u // u ∈ shufflePermFinset n₁ n₂} := ⟨w, (mem_shufflePermFinset w).mpr hw⟩
  rw [Finset.sum_eq_single w₀]
  · simp [w₀]
  · exact fun u _ hne ↦ ite_eq_right fun ⟨hl, hr⟩ ↦
      hne (Subtype.ext (endoscopicWeight_injective_pair hw _ hl hr).2.symm)
  · exact fun hnot ↦ absurd (Finset.mem_attach _ w₀) hnot

/-- **Endoscopic transfer component projection (non-matching weight)**: whenever $(d_1, d_2)$ does
not arise from any $(n_1, n_2)$-shuffle of $d$, its Weyl inner product vanishes. -/
theorem weylProductInner_endoscopicCharacterTransfer_eq_zero_of_not_mem {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂)
    (hnot : ∀ (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w),
      ¬ (d₁ = endoscopicWeightLeft d w hw ∧ d₂ = endoscopicWeightRight d w hw)) :
    weylProductInner
      (fun θ₁ θ₂ ↦ compactWeylCharacter d₁ θ₁ * compactWeylCharacter d₂ θ₂)
      (endoscopicCharacterTransfer d) = 0 := by
  rw [weylProductInner_outerChar_transfer_eq_sum]
  exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right (hnot u.1 ((mem_shufflePermFinset u.1).mp u.2))

/-- **Orthogonality and exact $L^2$-norm of endoscopic character transfers**:
$\langle \mathrm{Transfer}(d), \mathrm{Transfer}(d') \rangle_{\mathrm{U}(n_1) \times
\mathrm{U}(n_2)} = \binom{n_1 + n_2}{n_1}\,\delta_{d, d'}$. -/
theorem weylProductInner_endoscopicCharacterTransfer_orthogonality {n₁ n₂ : ℕ}
    (d d' : TauCeti.DominantWeight (n₁ + n₂)) :
    weylProductInner (endoscopicCharacterTransfer d) (endoscopicCharacterTransfer d') =
      if d = d' then ((Nat.choose (n₁ + n₂) n₁ : ℕ) : ℂ) else 0 := by
  rw [weylProductInner_eq_compactWeylMeasureWeight_integral]
  simp_rw [mul_comm (star (endoscopicCharacterTransfer d _ _))]
  rw [integral_endoscopicCharacterTransfer_orthogonality d' d]; simp [eq_comm]

/-- **Exact Endoscopic Transfer $L^2$-Norm Identity**:
$\langle \mathrm{Transfer}(d), \mathrm{Transfer}(d) \rangle_{\mathrm{U}(n_1) \times
\mathrm{U}(n_2)} = \binom{n_1 + n_2}{n_1}$. -/
theorem weylProductInner_endoscopicCharacterTransfer_self {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) :
    weylProductInner (endoscopicCharacterTransfer d) (endoscopicCharacterTransfer d) =
      ((Nat.choose (n₁ + n₂) n₁ : ℕ) : ℂ) := by
  rw [weylProductInner_endoscopicCharacterTransfer_orthogonality, ite_eq_left rfl]

end EndoscopicWeylPlancherel

/-! ### 5. Concrete Low-Rank Realizations ($n = 1, 2, 3$) and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

/-- Explicit rank-$1$ Weyl Jacobian weight: $|D_1(\theta)|^2 = 1$. -/
theorem weylIntegrationWeight_one (θ : Fin 1 → ℝ) : weylIntegrationWeight 1 θ = 1 := by
  unfold weylIntegrationWeight; rw [compactWeylNumerator_shift_one, norm_one, one_pow]

/-- Explicit rank-$2$ Harish-Chandra Jacobian weight:
$|D_2(\theta_0, \theta_1)|^2 = 4 \sin^2((\theta_0 - \theta_1)/2)$. -/
theorem weylIntegrationWeight_two (θ : Fin 2 → ℝ) :
    weylIntegrationWeight 2 θ = 4 * Real.sin ((θ 0 - θ 1) / 2) ^ 2 := by
  rw [weylIntegrationWeight_eq_prod_four_sin_sq, Fin.prod_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by ext j; fin_cases j <;> simp,
    show Finset.Ioi (1 : Fin 2) = ∅ by ext j; fin_cases j <;> simp,
    Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Explicit rank-$3$ Harish-Chandra Jacobian weight on $\mathrm{U}(3)$. -/
theorem weylIntegrationWeight_three (θ : Fin 3 → ℝ) :
    weylIntegrationWeight 3 θ =
      64 * Real.sin ((θ 0 - θ 1) / 2) ^ 2 * Real.sin ((θ 0 - θ 2) / 2) ^ 2 *
        Real.sin ((θ 1 - θ 2) / 2) ^ 2 := by
  rw [weylIntegrationWeight_eq_prod_four_sin_sq, Fin.prod_univ_three,
    show Finset.Ioi (0 : Fin 3) = {1, 2} by ext j; fin_cases j <;> simp,
    show Finset.Ioi (1 : Fin 3) = {2} by ext j; fin_cases j <;> simp,
    show Finset.Ioi (2 : Fin 3) = ∅ by ext j; fin_cases j <;> simp,
    Finset.prod_insert (by simp : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_empty, mul_one]; ring

private lemma compactWeylNumerator_fin2 (μ : Fin 2 → ℤ) (θ : Fin 2 → ℝ) :
    compactWeylNumerator μ θ =
      Complex.exp (Complex.I * (μ 0 : ℂ) * (θ 0 : ℂ)) *
        Complex.exp (Complex.I * (μ 1 : ℂ) * (θ 1 : ℂ)) -
      Complex.exp (Complex.I * (μ 0 : ℂ) * (θ 1 : ℂ)) *
        Complex.exp (Complex.I * (μ 1 : ℂ) * (θ 0 : ℂ)) := by
  rw [compactWeylNumerator_eq_det, Matrix.det_fin_two]; simp

/-- Explicit standard character of $\mathrm{U}(2)$: $\chi_{(1, 0)}(\theta) = e^{i \theta_0} +
e^{i \theta_1}$. -/
theorem compactWeylCharacter_std_fin2 (θ : Fin 2 → ℝ) :
    let d₁₀ : TauCeti.DominantWeight 2 :=
      ⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    compactWeylCharacter d₁₀ θ =
      Complex.exp (Complex.I * (θ 0 : ℂ)) + Complex.exp (Complex.I * (θ 1 : ℂ)) := by
  intro d₁₀
  have hEq : compactWeylCharacter d₁₀ = fun φ : Fin 2 → ℝ ↦
      Complex.exp (Complex.I * (φ 0 : ℂ)) + Complex.exp (Complex.I * (φ 1 : ℂ)) :=
    Continuous.ext_on (dense_weylRegularAngles 2) (continuous_compactWeylCharacter d₁₀)
      ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_apply 0)))).add
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_apply 1)))))
      fun φ hφ ↦ mul_right_cancel₀ hφ <| by
        rw [compactWeylCharacter_mul_denom, compactWeylNumerator_shift_two,
          compactWeylNumerator_fin2]
        have h0 : d₁₀.1 0 + compactWeylShift 2 0 = 2 := rfl
        have h1 : d₁₀.1 1 + compactWeylShift 2 1 = 0 := rfl
        simp only [h0, h1, Int.cast_ofNat, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
          mul_one]
        have hsq : ∀ t : ℝ, Complex.exp (Complex.I * 2 * (t : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ)) ^ 2 := fun t ↦ by
          rw [sq, ← Complex.exp_add]; congr 1; ring
        rw [hsq (φ 0), hsq (φ 1)]; ring
  exact congrFun hEq θ

/-- **Concrete $\mathrm{U}(2)$ Clebsch–Gordan decomposition** $\chi_{(1,0)}^2 = \chi_{(2,0)} +
\chi_{(1,1)}$ verified pointwise and via exact Weyl inner products. -/
theorem clebschGordan_std_fin2 :
    let d₁₀ : TauCeti.DominantWeight 2 :=
      ⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    let d₂₀ : TauCeti.DominantWeight 2 :=
      ⟨![2, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    let d₁₁ : TauCeti.DominantWeight 2 :=
      ⟨![1, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    let d₀₀ : TauCeti.DominantWeight 2 :=
      ⟨![0, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    (∀ θ : Fin 2 → ℝ, compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ =
        compactWeylCharacter d₂₀ θ + compactWeylCharacter d₁₁ θ) ∧
      weylInner (compactWeylCharacter d₁₀) (compactWeylCharacter d₁₀) = 1 ∧
      weylInner (compactWeylCharacter d₂₀)
        (fun θ ↦ compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ) = 1 ∧
      weylInner (compactWeylCharacter d₁₁)
        (fun θ ↦ compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ) = 1 ∧
      weylInner (compactWeylCharacter d₀₀)
        (fun θ ↦ compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ) = 0 ∧
      weylInner (fun θ ↦ compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ)
        (fun θ ↦ compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ) = 2 := by
  intro d₁₀ d₂₀ d₁₁ d₀₀
  have hpt : ∀ θ : Fin 2 → ℝ, compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ =
      compactWeylCharacter d₂₀ θ + compactWeylCharacter d₁₁ θ := fun θ ↦ congrFun (
    Continuous.ext_on (dense_weylRegularAngles 2)
      ((continuous_compactWeylCharacter d₁₀).mul (continuous_compactWeylCharacter d₁₀))
      ((continuous_compactWeylCharacter d₂₀).add (continuous_compactWeylCharacter d₁₁))
      fun φ hφ ↦ mul_right_cancel₀ hφ <| by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        rw [add_mul, compactWeylCharacter_mul_denom d₂₀, compactWeylCharacter_mul_denom d₁₁,
          compactWeylCharacter_std_fin2 φ, compactWeylNumerator_shift_two,
          compactWeylNumerator_fin2, compactWeylNumerator_fin2]
        have hpow : ∀ (k : ℕ) (t : ℝ), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ)) ^ k := fun k t ↦ by
          rw [← Complex.exp_nat_mul]; congr 1; ring
        simp only [show d₂₀.1 0 + compactWeylShift 2 0 = 3 from rfl,
          show d₂₀.1 1 + compactWeylShift 2 1 = 0 from rfl,
          show d₁₁.1 0 + compactWeylShift 2 0 = 2 from rfl,
          show d₁₁.1 1 + compactWeylShift 2 1 = 1 from rfl, Int.cast_ofNat, Int.cast_zero,
          Int.cast_one, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) from rfl, show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl,
          hpow 2 (φ 0), hpow 2 (φ 1), hpow 3 (φ 0), hpow 3 (φ 1)]; ring) θ
  have hne : ∀ a b : TauCeti.DominantWeight 2, a.1 0 ≠ b.1 0 → a ≠ b :=
    fun _ _ h heq ↦ h (congrFun (congrArg Subtype.val heq) 0)
  have hne₂₁ : d₂₀ ≠ d₁₁ := hne d₂₀ d₁₁ (by norm_num [d₂₀, d₁₁])
  have hne₀₂ : d₀₀ ≠ d₂₀ := hne d₀₀ d₂₀ (by norm_num [d₀₀, d₂₀])
  have hne₀₁ : d₀₀ ≠ d₁₁ := hne d₀₀ d₁₁ (by norm_num [d₀₀, d₁₁])
  have hsum : ∀ θ : Fin 2 → ℝ, compactWeylCharacter d₁₀ θ * compactWeylCharacter d₁₀ θ =
      ∑ d ∈ ({d₂₀, d₁₁} : Finset (TauCeti.DominantWeight 2)),
        (1 : ℂ) * compactWeylCharacter d θ := fun θ ↦ by
    rw [hpt θ, Finset.sum_pair hne₂₁, one_mul, one_mul]
  refine ⟨hpt, by rw [weylInner_compactWeylCharacter, ite_eq_left rfl],
    by rw [weylInner_compactWeylCharacter_mul_of_decomp d₁₀ d₁₀ d₂₀ _ _ hsum]; simp,
    by rw [weylInner_compactWeylCharacter_mul_of_decomp d₁₀ d₁₀ d₁₁ _ _ hsum]; simp,
    by rw [weylInner_compactWeylCharacter_mul_of_decomp d₁₀ d₁₀ d₀₀ _ _ hsum]; simp [hne₀₂, hne₀₁],
    by rw [funext hsum, weylInner_characterSum_self, Finset.sum_pair hne₂₁]; norm_num⟩

/-- **Concrete endoscopic norm $\mathrm{U}(3) \to \mathrm{U}(2) \times \mathrm{U}(1)$**: for every
dominant weight $d$ of $\mathrm{U}(3)$,
$\langle \mathrm{Transfer}(d), \mathrm{Transfer}(d) \rangle_{\mathrm{U}(2) \times \mathrm{U}(1)}
= \binom{3}{2} = 3$. -/
theorem weylProductInner_endoscopicCharacterTransfer_two_one (d : TauCeti.DominantWeight 3) :
    weylProductInner (endoscopicCharacterTransfer (n₁ := 2) (n₂ := 1) d)
      (endoscopicCharacterTransfer (n₁ := 2) (n₂ := 1) d) = 3 := by
  rw [weylProductInner_endoscopicCharacterTransfer_self]; norm_num

/-- **Sharpness counterexample (strict necessity of the Harish-Chandra Jacobian $|D_n|^2 / n!$)**:
on $\mathrm{U}(2)$ with $d = (1, 0)$, dropping the Weyl Jacobian gives unweighted torus $L^2$-norm
squared $2 \neq 1$, whereas $\langle \chi_{(1, 0)}, \chi_{(1, 0)} \rangle_{\mathrm{Weyl}} = 1$. -/
theorem exists_unweighted_torusIntegral_char_ne_one :
    ∃ d : TauCeti.DominantWeight 2,
      torusIntegral (fun θ ↦ star (compactWeylCharacter d θ) * compactWeylCharacter d θ) = 2 ∧
      torusIntegral (fun θ ↦ star (compactWeylCharacter d θ) * compactWeylCharacter d θ) ≠ 1 ∧
      weylInner (compactWeylCharacter d) (compactWeylCharacter d) = 1 := by
  let d₁₀ : TauCeti.DominantWeight 2 :=
    ⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  let e₀ : Fin 2 → ℤ := ![1, 0]
  let e₁ : Fin 2 → ℤ := ![0, 1]
  have hne : e₀ ≠ e₁ := fun h ↦ by have := congrFun h 0; norm_num [e₀, e₁] at this
  have hpoly : compactWeylCharacter d₁₀ = torusTrigPoly {e₀, e₁} (fun _ ↦ 1) := funext fun θ ↦ by
    rw [compactWeylCharacter_std_fin2 θ]; unfold torusTrigPoly
    rw [Finset.sum_pair hne, one_mul, one_mul, torusFourierChar_eq_prod, torusFourierChar_eq_prod,
      Fin.prod_univ_two, Fin.prod_univ_two]; simp [e₀, e₁]
  have hnorm : torusIntegral (fun θ ↦ star (compactWeylCharacter d₁₀ θ) *
      compactWeylCharacter d₁₀ θ) = 2 := by
    rw [hpoly, torusIntegral_norm_sq_torusTrigPoly, Finset.sum_pair hne]; norm_num
  exact ⟨d₁₀, hnorm, by rw [hnorm]; norm_num,
    by rw [weylInner_compactWeylCharacter, ite_eq_left rfl]⟩

/-- **Sharpness counterexample (strict necessity of dividing by $|W| = n!$)**: at $n = 2$,
$I_2(|D_2|^2) = 2 \neq 1$, whereas $\langle 1, 1 \rangle_{\mathrm{Weyl}} = 1$. -/
theorem exists_unnormalized_weylWeight_torusIntegral_ne_one :
    torusIntegral (fun θ ↦ (weylIntegrationWeight 2 θ : ℂ)) = 2 ∧
      torusIntegral (fun θ ↦ (weylIntegrationWeight 2 θ : ℂ)) ≠ 1 ∧
      weylInner (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) (fun _ ↦ 1) = 1 := by
  have h2 : torusIntegral (fun θ ↦ (weylIntegrationWeight 2 θ : ℂ)) = 2 := by
    simpa [weylIntegrationWeight] using
      torusIntegral_norm_sq_compactWeylNumerator_of_injective
        (strictAnti_compactWeylShift 2).injective
  exact ⟨h2, by rw [h2]; norm_num, weylInner_one_one 2⟩

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
