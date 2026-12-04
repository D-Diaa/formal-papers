module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Conic Bundles, Grothendieck Pushforwards, Fubini–Study Integrals, and Toroidal Quotients

Three facets of projective conic bundles inside rank-three Grothendieck projective bundles:
1. **Rank-three Grothendieck conic pushforwards & rank-two flat vanishing**:
   $P_c(X) = X^3 - c_0 X^2 + c_1 X - c_2$, cubic relation, top-degree pushforwards,
   `conicDivisorClass`, `conicDiscriminantClass`, $\pi_*(\xi_c^2 [X]) = c_0 - K_S = -4 K_S -
   c_1(\Delta)$, $3\pi_*(\xi_c^2 [X]) = 4 c_0 + c_1(\Delta)$, and rank-two flat vanishing.
2. **Smooth conic Fubini–Study curvature integral**: integrability, total area $2$, and coordinate
   curvature integral $\frac{2}{3}\delta_{ij}$ on `standardConicParam` with
   `conicFubiniStudyWeight`.
3. **Toroidal $\mathbb{Q}$-conic bundle quotient**: `toroidalConicAction` of $\mathrm{ZMod}\, m$ on
   $\mathbb{P}^1(\mathbb{C}) \times \mathbb{C}^2$ over `baseCyclicAction`, $A_{m-1}$ invariants,
   isolated fixed points $([0:1], 0), ([1:0], 0)$ for $m \ge 2, \gcd(m, |b|) = 1$, triviality iff
   $m = 1$, and concrete witnesses.

## Main declarations

* `grothendieckChernPoly_fin_three`, `tautologicalClass_cube_fin_three`,
  `relPushforward_one_fin_three`, `relPushforward_tautologicalClass_fin_three`,
  `relPushforward_tautologicalClass_sq_fin_three`,
  `relPushforward_tautologicalClass_cube_fin_three`, `conicDivisorClass`,
  `conicDiscriminantClass`, `relPushforward_conicCanonical_sq`,
  `relPushforward_conicCanonical_sq_eq_discriminant`, `three_mul_relPushforward_conicCanonical_sq`,
  `relPushforward_conicCanonical_sq_eq_div_three`, `tautologicalClass_sq_eq_zero_of_chern_zero`,
  `neg_two_mul_tautologicalClass_sq_eq_zero`.
* `standardConicParam`, `standardConicParam_sq_sum_eq_zero`, `standardConicParam_normSq_sum`,
  `conicFubiniStudyWeight`, `integrable_conicFubiniStudyWeight`, `conicFubiniStudy_totalArea`,
  `integrable_conicFubiniStudy_coordKernel`, `conicFubiniStudy_coordIntegral_eq_two_thirds`.
* `toroidalRootOfUnity`, `baseCyclicAction`, `baseCyclicAction_fst_pow`,
  `baseCyclicAction_snd_pow`, `baseCyclicAction_mul`, `toroidalConicAction`,
  `toroidalConicAction_zero`, `toroidalConicAction_add`, `toroidalConicAction_fixed_mk_iff`,
  `toroidalConicAction_fixed_iff`, `toroidalConicAction_eq_id_iff`.
-/

@[expose] public section

namespace AlgebraicGeometry.ProjectiveBundle

section RankThreeConic

open Polynomial

variable {R : Type*} [CommRing R]

/-- Rank-three Chern polynomial $P_{(c_0, c_1, c_2)}(X) = X^3 - c_0 X^2 + c_1 X - c_2$. -/
theorem grothendieckChernPoly_fin_three (c : Fin 3 → R) :
    grothendieckChernPoly c = X ^ 3 - C (c 0) * X ^ 2 + C (c 1) * X - C (c 2) := by
  ext n; rcases n with _ | _ | _ | _ | m
  · have h := coeff_grothendieckChernPoly_lt c (by decide : 0 < 3)
    rw [Fin.rev] at h; norm_num at h; simpa [coeff_C, sub_eq_add_neg] using h
  · have h := coeff_grothendieckChernPoly_lt c (by decide : 1 < 3)
    rw [Fin.rev] at h; simpa [coeff_C, coeff_X] using h
  · have h := coeff_grothendieckChernPoly_lt c (by decide : 2 < 3)
    rw [Fin.rev] at h; norm_num at h; simpa [coeff_C, sub_eq_add_neg] using h
  · rw [coeff_grothendieckChernPoly_self]; simp [coeff_X_pow]
  · rw [coeff_grothendieckChernPoly_of_gt c (by omega)]; simp [coeff_X_pow]

/-- Rank-three cubic relation $\xi_c^3 = c_0 \xi_c^2 - c_1 \xi_c + c_2$ in `AdjoinRoot P_c`. -/
theorem tautologicalClass_cube_fin_three (c : Fin 3 → R) :
    tautologicalClass c ^ 3 =
      AdjoinRoot.of (grothendieckChernPoly c) (c 0) * tautologicalClass c ^ 2 -
        AdjoinRoot.of (grothendieckChernPoly c) (c 1) * tautologicalClass c +
        AdjoinRoot.of (grothendieckChernPoly c) (c 2) := by
  have hmk : AdjoinRoot.mk (grothendieckChernPoly c) (grothendieckChernPoly c) = 0 :=
    AdjoinRoot.mk_self
  conv at hmk => lhs; arg 2; rw [grothendieckChernPoly_fin_three]
  simp only [map_add, map_sub, map_pow, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← tautologicalClass_def] at hmk
  rw [← sub_eq_zero]; convert hmk using 1; ring

/-- Rank-three relative pushforward $\pi_*(1) = 0$. -/
@[simp, grind =] theorem relPushforward_one_fin_three (c : Fin 3 → R) : relPushforward c 1 = 0 := by
  simpa using relPushforward_tautologicalClass_pow_of_lt c (i := 0) (by decide)

/-- Rank-three relative pushforward $\pi_*(\xi_c) = 0$. -/
@[simp, grind =] theorem relPushforward_tautologicalClass_fin_three (c : Fin 3 → R) :
    relPushforward c (tautologicalClass c) = 0 := by
  simpa using relPushforward_tautologicalClass_pow_of_lt c (i := 1) (by decide)

/-- Rank-three relative pushforward $\pi_*(\xi_c^2) = 1$. -/
@[simp, grind =] theorem relPushforward_tautologicalClass_sq_fin_three (c : Fin 3 → R) :
    relPushforward c (tautologicalClass c ^ 2) = 1 := by
  simpa using relPushforward_tautologicalClass_pow_pred c

/-- Rank-three relative pushforward $\pi_*(\xi_c^3) = c_0$. -/
@[simp, grind =] theorem relPushforward_tautologicalClass_cube_fin_three (c : Fin 3 → R) :
    relPushforward c (tautologicalClass c ^ 3) = c 0 := by
  have h := relPushforward_pow_eq_signed_segreClass c 1
  rw [show 3 - 1 + 1 = 3 from rfl, pow_one, segreClass_one] at h; simpa using h

/-- Conic hypersurface divisor class $[X] = 2 \xi_c - (c_0 + K_S)$ in `AdjoinRoot P_c`. -/
noncomputable def conicDivisorClass (c : Fin 3 → R) (K_S : R) :
    AdjoinRoot (grothendieckChernPoly c) :=
  2 * tautologicalClass c - AdjoinRoot.of (grothendieckChernPoly c) (c 0 + K_S)

/-- Unfolding lemma for `conicDivisorClass c K_S`. -/
lemma conicDivisorClass_def (c : Fin 3 → R) (K_S : R) : conicDivisorClass c K_S =
    2 * tautologicalClass c - AdjoinRoot.of (grothendieckChernPoly c) (c 0 + K_S) := rfl

private lemma relPushforward_of_mul {r : ℕ} [NeZero r] (c : Fin r → R) (a : R)
    (z : AdjoinRoot (grothendieckChernPoly c)) :
    relPushforward c (AdjoinRoot.of (grothendieckChernPoly c) a * z) = a * relPushforward c z := by
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Relative pushforward of the conic divisor class vanishes: $\pi_*([X]) = 0$. -/
@[simp, grind =] theorem relPushforward_conicDivisorClass (c : Fin 3 → R) (K_S : R) :
    relPushforward c (conicDivisorClass c K_S) = 0 := by
  rw [conicDivisorClass_def, map_sub, ← mul_one (AdjoinRoot.of (grothendieckChernPoly c) _),
    relPushforward_of_mul, relPushforward_one_fin_three, mul_zero, sub_zero,
    show (2 : AdjoinRoot (grothendieckChernPoly c)) * tautologicalClass c =
      (2 : R) • tautologicalClass c from by rw [Algebra.smul_def, map_ofNat],
    map_smul, relPushforward_tautologicalClass_fin_three, smul_zero]

/-- Fibre degree of the conic hypersurface: $\pi_*(\xi_c [X]) = 2$. -/
@[simp, grind =] theorem relPushforward_tautologicalClass_mul_conicDivisorClass
    (c : Fin 3 → R) (K_S : R) :
    relPushforward c (tautologicalClass c * conicDivisorClass c K_S) = 2 := by
  rw [conicDivisorClass_def, mul_sub, map_sub, mul_comm (tautologicalClass c) (AdjoinRoot.of _ _),
    relPushforward_of_mul, relPushforward_tautologicalClass_fin_three, mul_zero, sub_zero,
    show tautologicalClass c * (2 * tautologicalClass c) =
      (2 : R) • tautologicalClass c ^ 2 from by rw [Algebra.smul_def, map_ofNat]; ring,
    map_smul, relPushforward_tautologicalClass_sq_fin_three, smul_eq_mul, mul_one]

/-- Sarkisov discriminant first Chern class $c_1(\Delta) = -c_0 - 3 K_S$. -/
def conicDiscriminantClass (c : Fin 3 → R) (K_S : R) : R := -c 0 - 3 * K_S

/-- Unfolding lemma for `conicDiscriminantClass c K_S`. -/
lemma conicDiscriminantClass_def (c : Fin 3 → R) (K_S : R) :
    conicDiscriminantClass c K_S = -c 0 - 3 * K_S := rfl

/-- Evaluation of `conicDiscriminantClass` at zero Chern classes. -/
@[simp, grind =] lemma conicDiscriminantClass_zero (K_S : R) :
    conicDiscriminantClass (0 : Fin 3 → R) K_S = -3 * K_S := by simp [conicDiscriminantClass_def]

/-- Negation compatibility for `conicDiscriminantClass`. -/
@[simp, grind =] lemma conicDiscriminantClass_neg (c : Fin 3 → R) (K_S : R) :
    conicDiscriminantClass (-c) (-K_S) = -conicDiscriminantClass c K_S := by
  simp only [conicDiscriminantClass_def, Pi.neg_apply]; ring

/-- Additivity of `conicDiscriminantClass`. -/
@[simp, grind =] lemma conicDiscriminantClass_add (c₁ c₂ : Fin 3 → R) (K₁ K₂ : R) :
    conicDiscriminantClass (c₁ + c₂) (K₁ + K₂) =
      conicDiscriminantClass c₁ K₁ + conicDiscriminantClass c₂ K₂ := by
  simp only [conicDiscriminantClass_def, Pi.add_apply]; ring

/-- Sarkisov conic anticanonical pushforward identity $\pi_*(\xi_c^2 [X]) = c_0 - K_S$. -/
@[simp, grind =] theorem relPushforward_conicCanonical_sq (c : Fin 3 → R) (K_S : R) :
    relPushforward c (tautologicalClass c ^ 2 * conicDivisorClass c K_S) = c 0 - K_S := by
  rw [conicDivisorClass_def, mul_sub, map_sub,
    mul_comm (tautologicalClass c ^ 2) (AdjoinRoot.of _ _),
    relPushforward_of_mul, relPushforward_tautologicalClass_sq_fin_three, mul_one,
    show tautologicalClass c ^ 2 * (2 * tautologicalClass c) =
      (2 : R) • tautologicalClass c ^ 3 from by rw [Algebra.smul_def, map_ofNat]; ring,
    map_smul, relPushforward_tautologicalClass_cube_fin_three, smul_eq_mul]; ring

/-- Discriminant form $\pi_*(\xi_c^2 [X]) = -4 K_S - c_1(\Delta)$. -/
theorem relPushforward_conicCanonical_sq_eq_discriminant (c : Fin 3 → R) (K_S : R) :
    relPushforward c (tautologicalClass c ^ 2 * conicDivisorClass c K_S) =
      -4 * K_S - conicDiscriminantClass c K_S := by
  rw [relPushforward_conicCanonical_sq, conicDiscriminantClass_def]; ring

/-- Integral Sarkisov relation $3 \pi_*(\xi_c^2 [X]) = 4 c_0 + c_1(\Delta)$. -/
theorem three_mul_relPushforward_conicCanonical_sq (c : Fin 3 → R) (K_S : R) :
    3 * relPushforward c (tautologicalClass c ^ 2 * conicDivisorClass c K_S) =
      4 * c 0 + conicDiscriminantClass c K_S := by
  rw [relPushforward_conicCanonical_sq, conicDiscriminantClass_def]; ring

/-- Field form $\pi_*(\xi_c^2 [X]) = \frac{4}{3} c_0 + \frac{1}{3} c_1(\Delta)$ ($3 \ne 0$). -/
theorem relPushforward_conicCanonical_sq_eq_div_three {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (c : Fin 3 → K) (K_S : K) :
    relPushforward c (tautologicalClass c ^ 2 * conicDivisorClass c K_S) =
      (4 / 3 : K) * c 0 + (1 / 3 : K) * conicDiscriminantClass c K_S := by
  apply mul_left_cancel₀ h3; rw [three_mul_relPushforward_conicCanonical_sq]; field_simp

/-- Rank-two numerically flat vanishing: if $c_0 = 0$ and $c_1 = 0$, then $\xi_c^2 = 0$. -/
theorem tautologicalClass_sq_eq_zero_of_chern_zero (c : Fin 2 → R) (h0 : c 0 = 0) (h1 : c 1 = 0) :
    tautologicalClass c ^ 2 = 0 := by
  rw [tautologicalClass_sq_fin_two, h0, h1, map_zero, zero_mul, sub_self]

/-- Rank-two flat canonical square vanishing: $(-2 \xi_c)^2 = 0$ if $c_0 = c_1 = 0$. -/
theorem neg_two_mul_tautologicalClass_sq_eq_zero (c : Fin 2 → R) (h0 : c 0 = 0) (h1 : c 1 = 0) :
    (-2 * tautologicalClass c) ^ 2 = 0 := by
  rw [mul_pow, tautologicalClass_sq_eq_zero_of_chern_zero c h0 h1, mul_zero]

end RankThreeConic

section ConicFubiniStudy

open MeasureTheory Real Set Filter
open scoped Topology

/-- Standard rational parameterization $z \mapsto (z^2 - 1, 2z, i(z^2 + 1))$ of the smooth conic
$x_0^2 + x_1^2 + x_2^2 = 0$. -/
def standardConicParam (z : ℂ) : Fin 3 → ℂ := ![z ^ 2 - 1, 2 * z, Complex.I * (z ^ 2 + 1)]

/-- Unfolding lemma for `standardConicParam z`. -/
lemma standardConicParam_def (z : ℂ) :
    standardConicParam z = ![z ^ 2 - 1, 2 * z, Complex.I * (z ^ 2 + 1)] := rfl

/-- Zeroth coordinate of `standardConicParam z`. -/
@[simp, grind =] lemma standardConicParam_zero (z : ℂ) : standardConicParam z 0 = z ^ 2 - 1 := rfl

/-- First coordinate of `standardConicParam z`. -/
@[simp, grind =] lemma standardConicParam_one (z : ℂ) : standardConicParam z 1 = 2 * z := rfl

/-- Second coordinate of `standardConicParam z`. -/
@[simp, grind =] lemma standardConicParam_two (z : ℂ) :
    standardConicParam z 2 = Complex.I * (z ^ 2 + 1) := rfl

/-- Continuity of each coordinate of `standardConicParam`. -/
@[fun_prop] lemma continuous_standardConicParam (i : Fin 3) :
    Continuous (fun z : ℂ ↦ standardConicParam z i) := by
  fin_cases i
  · exact (continuous_pow 2).sub continuous_const
  · exact continuous_const.mul continuous_id
  · exact continuous_const.mul ((continuous_pow 2).add continuous_const)

/-- The parameterized image lies on $x_0^2 + x_1^2 + x_2^2 = 0$. -/
theorem standardConicParam_sq_sum_eq_zero (z : ℂ) :
    ∑ i : Fin 3, standardConicParam z i ^ 2 = 0 := by
  rw [Fin.sum_univ_three]
  simp only [standardConicParam_zero, standardConicParam_one, standardConicParam_two, mul_pow,
    Complex.I_sq]; ring

/-- Exact squared norm sum $\sum_{i=0}^2 |x_i(z)|^2 = 2(|z|^2 + 1)^2$. -/
theorem standardConicParam_normSq_sum (z : ℂ) :
    ∑ i : Fin 3, Complex.normSq (standardConicParam z i) = 2 * (Complex.normSq z + 1) ^ 2 := by
  apply Complex.ofReal_injective; push_cast; rw [Fin.sum_univ_three]
  simp only [standardConicParam_zero, standardConicParam_one, standardConicParam_two,
    Complex.normSq_eq_conj_mul_self]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-- Strict positivity of $\sum_{i=0}^2 |x_i(z)|^2$ for every $z \in \mathbb{C}$. -/
theorem standardConicParam_normSq_sum_pos (z : ℂ) :
    0 < ∑ i : Fin 3, Complex.normSq (standardConicParam z i) := by
  rw [standardConicParam_normSq_sum]; have := Complex.normSq_nonneg z; positivity

/-- Nowhere-vanishing of `standardConicParam z` in $\mathbb{C}^3$. -/
theorem standardConicParam_ne_zero (z : ℂ) : standardConicParam z ≠ 0 := fun hz ↦ by
  have h := standardConicParam_normSq_sum_pos z; simp [hz] at h

/-- Fubini–Study area density weight $w(z) = \frac{2}{\pi (|z|^2 + 1)^2}$ on $\mathbb{C}$. -/
noncomputable def conicFubiniStudyWeight (z : ℂ) : ℝ :=
  2 / (Real.pi * (Complex.normSq z + 1) ^ 2)

/-- Unfolding lemma for `conicFubiniStudyWeight z`. -/
lemma conicFubiniStudyWeight_def (z : ℂ) :
    conicFubiniStudyWeight z = 2 / (Real.pi * (Complex.normSq z + 1) ^ 2) := rfl

/-- Strict positivity of `conicFubiniStudyWeight z` for every $z \in \mathbb{C}$. -/
theorem conicFubiniStudyWeight_pos (z : ℂ) : 0 < conicFubiniStudyWeight z := by
  rw [conicFubiniStudyWeight_def]; have := Real.pi_pos; have := Complex.normSq_nonneg z; positivity

/-- Continuity of `conicFubiniStudyWeight` on $\mathbb{C}$. -/
@[fun_prop] lemma continuous_conicFubiniStudyWeight : Continuous conicFubiniStudyWeight := by
  refine Continuous.div continuous_const (by fun_prop) fun z ↦ ?_
  have := Real.pi_pos; have := Complex.normSq_nonneg z; positivity

private lemma normSq_polarCoord_symm (r θ : ℝ) :
    Complex.normSq (Complex.polarCoord.symm (r, θ)) = r ^ 2 := by
  rw [Complex.polarCoord_symm_apply, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq, mul_one, sq]

/-- Evaluation of `conicFubiniStudyWeight` in polar coordinates `(r, θ)`. -/
lemma conicFubiniStudyWeight_polarCoord (r θ : ℝ) :
    conicFubiniStudyWeight (Complex.polarCoord.symm (r, θ)) =
      2 / (Real.pi * (r ^ 2 + 1) ^ 2) := by
  rw [conicFubiniStudyWeight_def, normSq_polarCoord_symm]

private lemma hasDerivAt_inv_sq_add_one_pow (k : ℕ) (hk : 2 ≤ k) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -((k : ℝ) - 1)⁻¹ * ((x ^ 2 + 1) ^ (k - 1))⁻¹)
      ((2 * r) / (r ^ 2 + 1) ^ k) r := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
  have hpos : r ^ 2 + 1 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) ^ (k - 1))
      (((k - 1 : ℕ) : ℝ) * (r ^ 2 + 1) ^ (k - 1 - 1) * (2 * r)) r := hinner.pow (k - 1)
  convert (hpow.inv (pow_ne_zero _ hpos)).const_mul (-((k : ℝ) - 1)⁻¹) using 1
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpoweq :
      ((r ^ 2 + 1) ^ (k - 1)) ^ 2 = (r ^ 2 + 1) ^ (k - 1 - 1) * (r ^ 2 + 1) ^ k := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hkcast, hpoweq]; field_simp [hk1, hpos]

private lemma tendsto_inv_sq_add_one_pow (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦ -((k : ℝ) - 1)⁻¹ * ((x ^ 2 + 1) ^ (k - 1))⁻¹)
      atTop (𝓝 (-((k : ℝ) - 1)⁻¹ * 0)) :=
  tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega)).comp
    (tendsto_atTop_add_const_right _ 1 (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)))))

private lemma integrable_and_setIntegral_Ioi_radial (k : ℕ) (hk : 2 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ (2 * r) / (r ^ 2 + 1) ^ k) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), (2 * r) / (r ^ 2 + 1) ^ k = (1 : ℝ) / ((k : ℝ) - 1) :=
  ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_inv_sq_add_one_pow k hk r)
      (fun r hr ↦ by have : 0 < r := hr; positivity) (tendsto_inv_sq_add_one_pow k hk),
    by rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hasDerivAt_inv_sq_add_one_pow k hk r)
      (fun r hr ↦ by have : 0 < r := hr; positivity) (tendsto_inv_sq_add_one_pow k hk)]
       simp [one_div]⟩

/-- Integrability of the Fubini–Study area weight `conicFubiniStudyWeight` over $\mathbb{C}$. -/
theorem integrable_conicFubiniStudyWeight : Integrable conicFubiniStudyWeight := by
  refine ⟨continuous_conicFubiniStudyWeight.aestronglyMeasurable, ?_⟩
  have hpi := Real.pi_pos
  have heq : (fun z : ℂ ↦ ‖conicFubiniStudyWeight z‖ₑ) =
      fun z : ℂ ↦ ENNReal.ofReal (conicFubiniStudyWeight z) := by
    ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (conicFubiniStudyWeight_pos z)]
  have hrad := (integrable_and_setIntegral_Ioi_radial 2 le_rfl).1.const_mul (1 / Real.pi)
  have hang : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ ((1 / Real.pi) * ((2 * p.1) / (p.1 ^ 2 + 1) ^ 2)) *
      (1 : ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    simpa [IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_restrict] using hrad.mul_prod hang
  rw [HasFiniteIntegral, heq, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  refine lt_of_le_of_lt (lintegral_mono_ae (ae_of_all _ fun p ↦ ?_)) hprod.hasFiniteIntegral
  dsimp only; rw [smul_eq_mul, conicFubiniStudyWeight_polarCoord, mul_one, Real.eNorm_eq_ofReal_abs]
  by_cases hp : 0 ≤ p.1
  · rw [← ENNReal.ofReal_mul hp, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _),
      show p.1 * (2 / (Real.pi * (p.1 ^ 2 + 1) ^ 2)) =
        (1 / Real.pi) * ((2 * p.1) / (p.1 ^ 2 + 1) ^ 2) from by field_simp [hpi.ne']]
    exact le_abs_self _
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hp), zero_mul]; exact bot_le

/-- Total Fubini–Study area of the smooth plane conic equals $2$. -/
theorem conicFubiniStudy_totalArea : ∫ z : ℂ, conicFubiniStudyWeight z = 2 := by
  have hpi := Real.pi_ne_zero
  calc ∫ z : ℂ, conicFubiniStudyWeight z
      = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((1 / Real.pi) * ((2 * p.1) / (p.1 ^ 2 + 1) ^ 2)) * (1 : ℝ) := by
        rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
        rw [smul_eq_mul, conicFubiniStudyWeight_polarCoord]; field_simp [hpi]
    _ = (∫ r in Set.Ioi (0 : ℝ), (1 / Real.pi) * ((2 * r) / (r ^ 2 + 1) ^ 2)) *
          ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
        rw [← setIntegral_prod_mul, MeasureTheory.Measure.volume_eq_prod]
    _ = 2 := by
        rw [integral_const_mul, (integrable_and_setIntegral_Ioi_radial 2 le_rfl).2,
          setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
        norm_num; field_simp [hpi]; ring

private lemma setIntegral_Ioo_trig_zero (n : ℕ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, (Real.cos ((n + 1 : ℕ) * θ) : ℂ) = 0 ∧
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, (Real.sin ((n + 1 : ℕ) * θ) : ℂ) = 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsin1 : Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi) = 0 := by
    simpa [mul_comm] using Real.sin_nat_mul_pi (n + 1)
  refine ⟨by rw [integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) hne, integral_cos,
      mul_neg, Real.sin_neg, hsin1, neg_zero, sub_self, smul_zero, Complex.ofReal_zero],
    by rw [integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t) hne, integral_sin,
      mul_neg, Real.cos_neg, sub_self, smul_zero, Complex.ofReal_zero]⟩

private lemma setIntegral_polar_prod_sum {f₁ f₂ f₃ f₄ f₅ : ℝ → ℂ}
    (hf₁ : IntegrableOn f₁ (Set.Ioi 0)) (hf₂ : IntegrableOn f₂ (Set.Ioi 0))
    (hf₃ : IntegrableOn f₃ (Set.Ioi 0)) (hf₄ : IntegrableOn f₄ (Set.Ioi 0))
    (hf₅ : IntegrableOn f₅ (Set.Ioi 0)) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (f₁ p.1 * (1 : ℂ) + f₂ p.1 * (Real.cos p.2 : ℂ) + f₃ p.1 * (Real.sin p.2 : ℂ) +
        f₄ p.1 * (Real.cos (2 * p.2) : ℂ) + f₅ p.1 * (Real.sin (2 * p.2) : ℂ)) =
      (∫ r in Set.Ioi (0 : ℝ), f₁ r) * (2 * Real.pi : ℂ) := by
  have hprod : ∀ {f g : ℝ → ℂ}, IntegrableOn f (Set.Ioi 0) →
      IntegrableOn g (Set.Ioo (-Real.pi) Real.pi) → IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := fun hf hgi ↦ by
    simpa [IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_restrict] using hf.mul_prod hgi
  have hadd0 : ∀ {F : ℝ × ℝ → ℂ} {f g : ℝ → ℂ},
      IntegrableOn F (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) →
      IntegrableOn f (Set.Ioi 0) → IntegrableOn g (Set.Ioo (-Real.pi) Real.pi) →
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ) = 0 → IntegrableOn (fun p ↦ F p + f p.1 * g p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∧
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, (F p + f p.1 * g p.2) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, F p := fun hF hf hg h0 ↦
    ⟨hF.add (hprod hf hg), by rw [integral_add hF (hprod hf hg),
      MeasureTheory.Measure.volume_eq_prod, setIntegral_prod_mul _ _, h0, mul_zero, add_zero]⟩
  have hI : ∀ {g : ℝ → ℂ}, Continuous g → IntegrableOn g (Set.Ioo (-Real.pi) Real.pi) :=
    fun hc ↦ hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h1 := hprod hf₁ (hI (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ)))
  obtain ⟨h12, e12⟩ := hadd0 h1 hf₂ (hI (by fun_prop : Continuous fun θ : ℝ ↦ (Real.cos θ : ℂ)))
    (by simpa using (setIntegral_Ioo_trig_zero 0).1)
  obtain ⟨h123, e123⟩ := hadd0 h12 hf₃ (hI (by fun_prop : Continuous fun θ : ℝ ↦ (Real.sin θ : ℂ)))
    (by simpa using (setIntegral_Ioo_trig_zero 0).2)
  obtain ⟨h1234, e1234⟩ := hadd0 h123 hf₄
    (hI (by fun_prop : Continuous fun θ : ℝ ↦ (Real.cos (2 * θ) : ℂ)))
    (by simpa using (setIntegral_Ioo_trig_zero 1).1)
  obtain ⟨_, e12345⟩ := hadd0 h1234 hf₅
    (hI (by fun_prop : Continuous fun θ : ℝ ↦ (Real.sin (2 * θ) : ℂ)))
    (by simpa using (setIntegral_Ioo_trig_zero 1).2)
  rw [e12345, e1234, e123, e12, MeasureTheory.Measure.volume_eq_prod,
    setIntegral_prod_mul f₁ (fun _ : ℝ ↦ (1 : ℂ)), setIntegral_const, Complex.real_smul,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; push_cast; ring

/-- Integrability of the Fubini–Study curvature coordinate integrand over $\mathbb{C}$. -/
theorem integrable_conicFubiniStudy_coordKernel (i j : Fin 3) :
    Integrable (fun z : ℂ ↦ (standardConicParam z i * starRingEnd ℂ (standardConicParam z j) /
      (∑ k : Fin 3, (Complex.normSq (standardConicParam z k) : ℂ))) *
      (conicFubiniStudyWeight z : ℂ)) := by
  have hcont : Continuous (fun z : ℂ ↦ (standardConicParam z i *
      starRingEnd ℂ (standardConicParam z j) /
      (∑ k : Fin 3, (Complex.normSq (standardConicParam z k) : ℂ))) *
      (conicFubiniStudyWeight z : ℂ)) := by
    refine Continuous.mul (Continuous.div ((continuous_standardConicParam i).mul
      (Complex.continuous_conj.comp (continuous_standardConicParam j))) (by fun_prop) fun z ↦ ?_)
      (by fun_prop)
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (standardConicParam_normSq_sum_pos z).ne'
  refine integrable_conicFubiniStudyWeight.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hsum_pos := standardConicParam_normSq_sum_pos z
  have hle : ∀ m : Fin 3, ‖standardConicParam z m‖ ≤
      √(∑ k : Fin 3, Complex.normSq (standardConicParam z k)) := fun m ↦ by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; exact Real.sqrt_le_sqrt (by
      simpa [Complex.normSq_apply, sq] using Finset.single_le_sum
        (f := fun k ↦ Complex.normSq (standardConicParam z k))
        (fun k _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ m))
  have hmul := (mul_le_mul (hle i) (hle j) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hsum_pos.le)
  have hns : ‖∑ k : Fin 3, (Complex.normSq (standardConicParam z k) : ℂ)‖ =
      ∑ k : Fin 3, Complex.normSq (standardConicParam z k) := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le]
  rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, hns, Complex.norm_real,
    Real.norm_of_nonneg (conicFubiniStudyWeight_pos z).le]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hsum_pos).mpr hmul)
    (conicFubiniStudyWeight_pos z).le).trans_eq (one_mul _)

private lemma polar_phase_identities (θ : ℝ) :
    let e1 : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
    let e1c : ℂ := (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I
    let e2 : ℂ := (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I
    let e2c : ℂ := (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I
    e1 * e1c = 1 ∧ e2 * e2c = 1 ∧ e1 ^ 2 = e2 ∧ e1c ^ 2 = e2c ∧
      e2 * e1c = e1 ∧ e1 * e2c = e1c := by
  intro e1 e1c e2 e2c
  have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have h2 : (Real.cos (2 * θ) : ℂ) ^ 2 + (Real.sin (2 * θ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * θ)
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.cos_two_mul θ, Real.cos_sq_add_sin_sq θ] :
      Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2)
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have he1c : e1 * e1c = 1 := by
    dsimp [e1, e1c]; linear_combination h1 - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have he1_sq : e1 ^ 2 = e2 := by
    dsimp [e1, e2]; rw [hcos, hsin]; linear_combination (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have he1c_sq : e1c ^ 2 = e2c := by
    dsimp [e1c, e2c]; rw [hcos, hsin]; linear_combination (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  refine ⟨he1c, ?_, he1_sq, he1c_sq, by rw [← he1_sq]; linear_combination e1 * he1c,
    by rw [← he1c_sq]; linear_combination e1c * he1c⟩
  dsimp [e2, e2c]; linear_combination h2 - (Real.sin (2 * θ) : ℂ) ^ 2 * Complex.I_sq

private lemma standardConicParam_polar (r θ : ℝ) :
    let e1 : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
    let e1c : ℂ := (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I
    let e2 : ℂ := (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I
    let e2c : ℂ := (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I
    (standardConicParam (Complex.polarCoord.symm (r, θ)) 0 = (r : ℂ) ^ 2 * e2 - 1 ∧
      standardConicParam (Complex.polarCoord.symm (r, θ)) 1 = 2 * (r : ℂ) * e1 ∧
      standardConicParam (Complex.polarCoord.symm (r, θ)) 2 =
        Complex.I * ((r : ℂ) ^ 2 * e2 + 1)) ∧
    (starRingEnd ℂ (standardConicParam (Complex.polarCoord.symm (r, θ)) 0) =
        (r : ℂ) ^ 2 * e2c - 1 ∧
      starRingEnd ℂ (standardConicParam (Complex.polarCoord.symm (r, θ)) 1) =
        2 * (r : ℂ) * e1c ∧
      starRingEnd ℂ (standardConicParam (Complex.polarCoord.symm (r, θ)) 2) =
        -Complex.I * ((r : ℂ) ^ 2 * e2c + 1)) := by
  have hsq := (polar_phase_identities θ).2.2.1
  have h0 : standardConicParam (Complex.polarCoord.symm (r, θ)) 0 =
      (r : ℂ) ^ 2 * ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) - 1 := by
    simp only [standardConicParam_zero, Complex.polarCoord_symm_apply, mul_pow]; rw [hsq]
  have h1 : standardConicParam (Complex.polarCoord.symm (r, θ)) 1 =
      2 * (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    simp only [standardConicParam_one, Complex.polarCoord_symm_apply]; ring
  have h2 : standardConicParam (Complex.polarCoord.symm (r, θ)) 2 = Complex.I *
      ((r : ℂ) ^ 2 * ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) + 1) := by
    simp only [standardConicParam_two, Complex.polarCoord_symm_apply, mul_pow]; rw [hsq]
  refine ⟨⟨h0, h1, h2⟩, ?_⟩
  rw [h0, h1, h2]; simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]; exact ⟨by ring, by ring, by ring⟩

private lemma integrableOn_Ioi_even_r_pow_div_sq_add_one_pow_four (a : ℕ) (ha : a = 2 ∨ a = 4) :
    IntegrableOn (fun r : ℝ ↦ ((r ^ a / (r ^ 2 + 1) ^ 4 : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ ↦ (2 * r) / (r ^ 2 + 1) ^ 2 + (2 * r) / (r ^ 2 + 1) ^ 3 +
      (2 * r) / (r ^ 2 + 1) ^ 4) (Set.Ioi 0) :=
    ((integrable_and_setIntegral_Ioi_radial 2 le_rfl).1.add
      (integrable_and_setIntegral_Ioi_radial 3 (by decide)).1).add
      (integrable_and_setIntegral_Ioi_radial 4 (by decide)).1
  refine hdom.mono' (Complex.continuous_ofReal.comp ((continuous_pow a).div (by fun_prop)
    fun r ↦ by positivity)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrpos : 0 < r := hr; have hp : 0 < (r ^ 2 + 1) ^ 4 := by positivity
  have hnum : r ^ a ≤ 2 * r * (r ^ 2 + 1) ^ 2 + 2 * r * (r ^ 2 + 1) + 2 * r := by
    rcases ha with rfl | rfl <;> nlinarith [sq_nonneg r, sq_nonneg (r - 1)]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right hnum hp.le).trans_eq (by
    have hpos : r ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hpos])

private lemma setIntegral_polar_poly_basis (a₀ a₂ a₄ b₁ b₃ c₁ c₃ d₂ e₂ res : ℂ)
    (hres : a₀ / 3 + a₂ / 6 + a₄ / 3 = res) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (p.1 : ℂ) * ((a₀ + a₂ * (p.1 : ℂ) ^ 2 + a₄ * (p.1 : ℂ) ^ 4) +
        (b₁ * (p.1 : ℂ) + b₃ * (p.1 : ℂ) ^ 3) * (Real.cos p.2 : ℂ) +
        (c₁ * (p.1 : ℂ) + c₃ * (p.1 : ℂ) ^ 3) * (Real.sin p.2 : ℂ) +
        (d₂ * (p.1 : ℂ) ^ 2) * (Real.cos (2 * p.2) : ℂ) +
        (e₂ * (p.1 : ℂ) ^ 2) * (Real.sin (2 * p.2) : ℂ)) /
        ((Real.pi : ℂ) * ((p.1 : ℂ) ^ 2 + 1) ^ 4) = res := by
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let c₀ : ℂ := ((1 / Real.pi : ℝ) : ℂ)
  let R := fun k : ℕ ↦ fun r : ℝ ↦ ((2 * r / (r ^ 2 + 1) ^ k : ℝ) : ℂ)
  let E := fun k : ℕ ↦ fun r : ℝ ↦ ((r ^ k / (r ^ 2 + 1) ^ 4 : ℝ) : ℂ)
  let f₁ : ℝ → ℂ := fun r ↦
    (c₀ / 2) * (a₄ * R 2 r + (a₂ - 2 * a₄) * R 3 r + (a₀ - a₂ + a₄) * R 4 r)
  let f₂ : ℝ → ℂ := fun r ↦ c₀ * (b₁ * E 2 r + b₃ * E 4 r)
  let f₃ : ℝ → ℂ := fun r ↦ c₀ * (c₁ * E 2 r + c₃ * E 4 r)
  let f₄ : ℝ → ℂ := fun r ↦ (c₀ / 2) * (d₂ * (R 3 r - R 4 r))
  let f₅ : ℝ → ℂ := fun r ↦ (c₀ / 2) * (e₂ * (R 3 r - R 4 r))
  have hI2 : IntegrableOn (R 2) (Set.Ioi 0) :=
    (integrable_and_setIntegral_Ioi_radial 2 le_rfl).1.ofReal (𝕜 := ℂ)
  have hI3 : IntegrableOn (R 3) (Set.Ioi 0) :=
    (integrable_and_setIntegral_Ioi_radial 3 (by decide)).1.ofReal (𝕜 := ℂ)
  have hI4 : IntegrableOn (R 4) (Set.Ioi 0) :=
    (integrable_and_setIntegral_Ioi_radial 4 (by decide)).1.ofReal (𝕜 := ℂ)
  have hE2 := integrableOn_Ioi_even_r_pow_div_sq_add_one_pow_four 2 (Or.inl rfl)
  have hE4 := integrableOn_Ioi_even_r_pow_div_sq_add_one_pow_four 4 (Or.inr rfl)
  refine (setIntegral_congr_fun (g := fun p : ℝ × ℝ ↦ f₁ p.1 * 1 + f₂ p.1 * (Real.cos p.2 : ℂ) +
      f₃ p.1 * (Real.sin p.2 : ℂ) + f₄ p.1 * (Real.cos (2 * p.2) : ℂ) +
      f₅ p.1 * (Real.sin (2 * p.2) : ℂ)) (measurableSet_Ioi.prod measurableSet_Ioo)
      fun ⟨r, θ⟩ _ ↦ by
      have hp : ((r : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : r ^ 2 + 1 ≠ 0)
      simp only [f₁, f₂, f₃, f₄, f₅, c₀, R, E, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_add]
      field_simp [hpiC, hp]; ring).trans ?_
  have hf1 : IntegrableOn f₁ (Set.Ioi 0) :=
    (((hI2.const_mul _).add (hI3.const_mul _)).add (hI4.const_mul _)).const_mul _
  have hf2 : IntegrableOn f₂ (Set.Ioi 0) := ((hE2.const_mul _).add (hE4.const_mul _)).const_mul _
  have hf3 : IntegrableOn f₃ (Set.Ioi 0) := ((hE2.const_mul _).add (hE4.const_mul _)).const_mul _
  have hf4 : IntegrableOn f₄ (Set.Ioi 0) := ((hI3.sub hI4).const_mul _).const_mul _
  have hf5 : IntegrableOn f₅ (Set.Ioi 0) := ((hI3.sub hI4).const_mul _).const_mul _
  have hRint (k : ℕ) (hk : 2 ≤ k) (v : ℂ) (hv : ((1 / ((k : ℝ) - 1) : ℝ) : ℂ) = v) :
      ∫ r in Set.Ioi (0 : ℝ), R k r = v := by
    rw [show R k = fun r ↦ ((2 * r / (r ^ 2 + 1) ^ k : ℝ) : ℂ) from rfl,
      integral_complex_ofReal, (integrable_and_setIntegral_Ioi_radial k hk).2, hv]
  have hf1_int : ∫ r in Set.Ioi (0 : ℝ), f₁ r =
      (c₀ / 2) * (a₄ * 1 + (a₂ - 2 * a₄) * (1 / 2) + (a₀ - a₂ + a₄) * (1 / 3)) := by
    have h12 : IntegrableOn (fun r ↦ a₄ * R 2 r + (a₂ - 2 * a₄) * R 3 r) (Set.Ioi 0) :=
      (hI2.const_mul _).add (hI3.const_mul _)
    simp only [f₁, integral_const_mul]
    rw [integral_add h12 (hI4.const_mul _),
      integral_add (hI2.const_mul _) (hI3.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hRint 2 le_rfl 1 (by norm_num),
      hRint 3 (by decide) (1 / 2) (by norm_num), hRint 4 (by decide) (1 / 3) (by norm_num)]
  rw [setIntegral_polar_prod_sum hf1 hf2 hf3 hf4 hf5, hf1_int, ← hres]
  simp only [c₀, Complex.ofReal_div, Complex.ofReal_one]; field_simp [hpiC]; ring

/-- Exact Fubini–Study curvature coordinate integral on the smooth conic:
for $i, j \in \mathrm{Fin}\, 3$,
$\int_{\mathbb{C}} \frac{x_i(z)\overline{x_j(z)}}{\sum_k |x_k(z)|^2} w(z)\,dz =
\frac{2}{3}\delta_{ij}$. -/
theorem conicFubiniStudy_coordIntegral_eq_two_thirds (i j : Fin 3) :
    ∫ z : ℂ, (standardConicParam z i * starRingEnd ℂ (standardConicParam z j) /
      (∑ k : Fin 3, (Complex.normSq (standardConicParam z k) : ℂ))) *
      (conicFubiniStudyWeight z : ℂ) = if i = j then (2 / 3 : ℂ) else 0 := by
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpolar : ∫ z : ℂ, (standardConicParam z i * starRingEnd ℂ (standardConicParam z j) /
      (∑ k : Fin 3, (Complex.normSq (standardConicParam z k) : ℂ))) *
      (conicFubiniStudyWeight z : ℂ) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 : ℂ) * (standardConicParam (Complex.polarCoord.symm p) i *
          starRingEnd ℂ (standardConicParam (Complex.polarCoord.symm p) j)) /
          ((Real.pi : ℂ) * ((p.1 : ℂ) ^ 2 + 1) ^ 4) := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
    rw [Complex.real_smul, conicFubiniStudyWeight_polarCoord]
    have hnorm : (∑ k : Fin 3,
        (Complex.normSq (standardConicParam (Complex.polarCoord.symm p) k) : ℂ)) =
        2 * ((p.1 : ℂ) ^ 2 + 1) ^ 2 := by
      rw [← Complex.ofReal_sum, standardConicParam_normSq_sum, normSq_polarCoord_symm]
      push_cast; ring
    have hpos : ((p.1 : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : p.1 ^ 2 + 1 ≠ 0)
    rw [hnorm]; push_cast; field_simp [hpiC, hpos]
  rw [hpolar]
  have hstep : ∀ (i₀ j₀ : Fin 3) (a₀ a₂ a₄ b₁ b₃ c₁ c₃ d₂ e₂ res : ℂ),
      a₀ / 3 + a₂ / 6 + a₄ / 3 = res →
      (∀ r θ : ℝ, standardConicParam (Complex.polarCoord.symm (r, θ)) i₀ *
          starRingEnd ℂ (standardConicParam (Complex.polarCoord.symm (r, θ)) j₀) =
        (a₀ + a₂ * (r : ℂ) ^ 2 + a₄ * (r : ℂ) ^ 4) +
          (b₁ * (r : ℂ) + b₃ * (r : ℂ) ^ 3) * (Real.cos θ : ℂ) +
          (c₁ * (r : ℂ) + c₃ * (r : ℂ) ^ 3) * (Real.sin θ : ℂ) +
          (d₂ * (r : ℂ) ^ 2) * (Real.cos (2 * θ) : ℂ) +
          (e₂ * (r : ℂ) ^ 2) * (Real.sin (2 * θ) : ℂ)) →
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 : ℂ) * (standardConicParam (Complex.polarCoord.symm p) i₀ *
          starRingEnd ℂ (standardConicParam (Complex.polarCoord.symm p) j₀)) /
          ((Real.pi : ℂ) * ((p.1 : ℂ) ^ 2 + 1) ^ 4) = res :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hr he ↦
      (setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ _ ↦ by
        rw [he r θ]).trans (setIntegral_polar_poly_basis _ _ _ _ _ _ _ _ _ _ hr)
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
  · refine hstep 0 0 1 0 1 0 0 0 0 (-2) 0 (2 / 3) (by norm_num) fun r θ ↦ ?_
    obtain ⟨⟨hx0, _⟩, ⟨hxc0, _⟩⟩ := standardConicParam_polar r θ
    rw [hxc0, hx0]; linear_combination (r : ℂ) ^ 4 * (polar_phase_identities θ).2.1
  · refine hstep 0 1 0 0 0 (-2) 2 (2 * Complex.I) (2 * Complex.I) 0 0 0 (by ring) fun r θ ↦ ?_
    obtain ⟨⟨hx0, _⟩, ⟨_, hxc1, _⟩⟩ := standardConicParam_polar r θ
    rw [hxc1, hx0]; linear_combination 2 * (r : ℂ) ^ 3 * (polar_phase_identities θ).2.2.2.2.1
  · refine hstep 0 2 Complex.I 0 (-Complex.I) 0 0 0 0 0 2 0 (by ring) fun r θ ↦ ?_
    obtain ⟨⟨hx0, _⟩, ⟨_, _, hxc2⟩⟩ := standardConicParam_polar r θ; rw [hxc2, hx0]
    linear_combination -(Complex.I * (r : ℂ) ^ 4 * (polar_phase_identities θ).2.1) -
      2 * (r : ℂ) ^ 2 * (Real.sin (2 * θ) : ℂ) * Complex.I_sq
  · refine hstep 1 0 0 0 0 (-2) 2 (-2 * Complex.I) (-2 * Complex.I) 0 0 0 (by ring) fun r θ ↦ ?_
    obtain ⟨⟨_, hx1, _⟩, ⟨hxc0, _⟩⟩ := standardConicParam_polar r θ
    rw [hxc0, hx1]; linear_combination 2 * (r : ℂ) ^ 3 * (polar_phase_identities θ).2.2.2.2.2
  · refine hstep 1 1 0 4 0 0 0 0 0 0 0 (2 / 3) (by norm_num) fun r θ ↦ ?_
    obtain ⟨⟨_, hx1, _⟩, ⟨_, hxc1, _⟩⟩ := standardConicParam_polar r θ
    rw [hxc1, hx1]; linear_combination 4 * (r : ℂ) ^ 2 * (polar_phase_identities θ).1
  · refine hstep 1 2 0 0 0 (-2 * Complex.I) (-2 * Complex.I) 2 (-2) 0 0 0 (by ring) fun r θ ↦ ?_
    obtain ⟨⟨_, hx1, _⟩, ⟨_, _, hxc2⟩⟩ := standardConicParam_polar r θ; rw [hxc2, hx1]
    linear_combination -(2 * Complex.I * (r : ℂ) ^ 3 * (polar_phase_identities θ).2.2.2.2.2) -
      2 * (r : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq +
      2 * (r : ℂ) ^ 3 * (Real.sin θ : ℂ) * Complex.I_sq
  · refine hstep 2 0 (-Complex.I) 0 Complex.I 0 0 0 0 0 2 0 (by ring) fun r θ ↦ ?_
    obtain ⟨⟨_, _, hx2⟩, ⟨hxc0, _⟩⟩ := standardConicParam_polar r θ; rw [hxc0, hx2]
    linear_combination Complex.I * (r : ℂ) ^ 4 * (polar_phase_identities θ).2.1 -
      2 * (r : ℂ) ^ 2 * (Real.sin (2 * θ) : ℂ) * Complex.I_sq
  · refine hstep 2 1 0 0 0 (2 * Complex.I) (2 * Complex.I) 2 (-2) 0 0 0 (by ring) fun r θ ↦ ?_
    obtain ⟨⟨_, _, hx2⟩, ⟨_, hxc1, _⟩⟩ := standardConicParam_polar r θ; rw [hxc1, hx2]
    linear_combination 2 * Complex.I * (r : ℂ) ^ 3 * (polar_phase_identities θ).2.2.2.2.1 -
      2 * (r : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq +
      2 * (r : ℂ) ^ 3 * (Real.sin θ : ℂ) * Complex.I_sq
  · refine hstep 2 2 1 0 1 0 0 0 0 2 0 (2 / 3) (by norm_num) fun r θ ↦ ?_
    obtain ⟨⟨_, _, hx2⟩, ⟨_, _, hxc2⟩⟩ := standardConicParam_polar r θ; rw [hxc2, hx2]
    linear_combination (r : ℂ) ^ 4 * (polar_phase_identities θ).2.1 -
      ((r : ℂ) ^ 2 * ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) + 1) *
        ((r : ℂ) ^ 2 * ((Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I) + 1) *
        Complex.I_sq

end ConicFubiniStudy

section ToroidalConicAction

open scoped LinearAlgebra.Projectivization

/-- Primitive $m$-th root of unity $\zeta_m = \exp(2\pi i / m) \in \mathbb{C}$. -/
noncomputable def toroidalRootOfUnity (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

/-- Unfolding lemma for `toroidalRootOfUnity m`. -/
lemma toroidalRootOfUnity_def (m : ℕ) :
    toroidalRootOfUnity m = Complex.exp (2 * Real.pi * Complex.I / m) := rfl

/-- Nonvanishing of `toroidalRootOfUnity m` in $\mathbb{C}$. -/
@[simp] lemma toroidalRootOfUnity_ne_zero (m : ℕ) : toroidalRootOfUnity m ≠ 0 := by
  rw [toroidalRootOfUnity_def]; exact Complex.exp_ne_zero _

/-- Defining root-of-unity relation $\zeta_m^m = 1$ for $m \ge 1$. -/
@[simp, grind =] theorem toroidalRootOfUnity_pow (m : ℕ) [NeZero m] :
    toroidalRootOfUnity m ^ m = 1 := by
  rw [toroidalRootOfUnity_def, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m)), Complex.exp_two_pi_mul_I]

/-- Primitivity of $\zeta_m$: $\zeta_m^j = 1 \iff m \mid j$ for $j \in \mathbb{Z}$ ($m \ge 1$). -/
theorem toroidalRootOfUnity_zpow_eq_one_iff (m : ℕ) [NeZero m] (j : ℤ) :
    toroidalRootOfUnity m ^ j = 1 ↔ (m : ℤ) ∣ j := by
  rw [toroidalRootOfUnity_def, ← Complex.exp_int_mul, Complex.exp_eq_one_iff]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, (Int.cast_inj (α := ℂ)).mp ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, mul_comm (m : ℂ)]
    exact (div_eq_iff hm).mp (mul_right_cancel₀ hpi
      ((by ring : (j : ℂ) / m * (2 * Real.pi * Complex.I) =
        (j : ℂ) * (2 * Real.pi * Complex.I / m)).trans hn))
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; field_simp [hm]⟩

private lemma toroidalRootOfUnity_zpow_zmod_add (m : ℕ) [NeZero m] (b : ℤ) (k₁ k₂ : ZMod m) :
    toroidalRootOfUnity m ^ (b * ((k₁ + k₂).val : ℤ)) =
      toroidalRootOfUnity m ^ (b * (k₁.val : ℤ)) *
        toroidalRootOfUnity m ^ (b * (k₂.val : ℤ)) := by
  have hdiv : ((k₁.val : ℤ) + (k₂.val : ℤ)) =
      (m : ℤ) * (((k₁.val + k₂.val) / m : ℕ) : ℤ) + ((k₁ + k₂).val : ℤ) := by
    rw [ZMod.val_add]; exact_mod_cast (Nat.div_add_mod (k₁.val + k₂.val) m).symm
  have hm1 :
      toroidalRootOfUnity m ^ ((b * (((k₁.val + k₂.val) / m : ℕ) : ℤ)) * (m : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast (toroidalRootOfUnity m) m,
      toroidalRootOfUnity_pow, one_zpow]
  rw [← zpow_add₀ (toroidalRootOfUnity_ne_zero m),
    show b * (k₁.val : ℤ) + b * (k₂.val : ℤ) =
      b * ((k₁ + k₂).val : ℤ) + (b * (((k₁.val + k₂.val) / m : ℕ) : ℤ)) * (m : ℤ) from by
      rw [← mul_add, hdiv]; ring,
    zpow_add₀ (toroidalRootOfUnity_ne_zero m), hm1, mul_one]

/-- Symplectic cyclic $A_{m-1}$-action $(z_1, z_2) \mapsto (\zeta_m^k z_1, \zeta_m^{-k} z_2)$. -/
noncomputable def baseCyclicAction (m : ℕ) (k : ZMod m) (z : Fin 2 → ℂ) :
    Fin 2 → ℂ :=
  ![toroidalRootOfUnity m ^ (k.val : ℤ) * z 0, toroidalRootOfUnity m ^ (-(k.val : ℤ)) * z 1]

/-- Unfolding lemma for `baseCyclicAction m k z`. -/
lemma baseCyclicAction_def (m : ℕ) (k : ZMod m) (z : Fin 2 → ℂ) :
    baseCyclicAction m k z = ![toroidalRootOfUnity m ^ (k.val : ℤ) * z 0,
      toroidalRootOfUnity m ^ (-(k.val : ℤ)) * z 1] := rfl

/-- Zeroth coordinate of `baseCyclicAction m k z`. -/
@[simp, grind =] lemma baseCyclicAction_apply_zero (m : ℕ) (k : ZMod m)
    (z : Fin 2 → ℂ) :
    baseCyclicAction m k z 0 = toroidalRootOfUnity m ^ (k.val : ℤ) * z 0 := rfl

/-- First coordinate of `baseCyclicAction m k z`. -/
@[simp, grind =] lemma baseCyclicAction_apply_one (m : ℕ) (k : ZMod m)
    (z : Fin 2 → ℂ) :
    baseCyclicAction m k z 1 = toroidalRootOfUnity m ^ (-(k.val : ℤ)) * z 1 := rfl

/-- Identity law for `baseCyclicAction` at $0 \in \mathrm{ZMod}\, m$. -/
@[simp, grind =] theorem baseCyclicAction_zero (m : ℕ) (z : Fin 2 → ℂ) :
    baseCyclicAction m 0 z = z := by ext i; fin_cases i <;> simp

/-- Group-action composition law for `baseCyclicAction`. -/
theorem baseCyclicAction_add (m : ℕ) [NeZero m] (k₁ k₂ : ZMod m) (z : Fin 2 → ℂ) :
    baseCyclicAction m (k₁ + k₂) z = baseCyclicAction m k₁ (baseCyclicAction m k₂ z) := by
  ext i; fin_cases i
  · simpa [baseCyclicAction_apply_zero, one_mul, mul_assoc] using
      congr_arg (· * z 0) (toroidalRootOfUnity_zpow_zmod_add m 1 k₁ k₂)
  · simpa [baseCyclicAction_apply_one, neg_mul, mul_assoc] using
      congr_arg (· * z 1) (toroidalRootOfUnity_zpow_zmod_add m (-1) k₁ k₂)

/-- First $A_{m-1}$ invariant $x = z_1^m$ under `baseCyclicAction`. -/
theorem baseCyclicAction_fst_pow (m : ℕ) [NeZero m] (k : ZMod m) (z : Fin 2 → ℂ) :
    baseCyclicAction m k z 0 ^ m = z 0 ^ m := by
  rw [baseCyclicAction_apply_zero, mul_pow, ← zpow_natCast _ m, ← zpow_mul,
    mul_comm (k.val : ℤ) (m : ℤ), zpow_mul, zpow_natCast (toroidalRootOfUnity m) m,
    toroidalRootOfUnity_pow, one_zpow, one_mul]

/-- Second $A_{m-1}$ invariant $y = z_2^m$ under `baseCyclicAction`. -/
theorem baseCyclicAction_snd_pow (m : ℕ) [NeZero m] (k : ZMod m) (z : Fin 2 → ℂ) :
    baseCyclicAction m k z 1 ^ m = z 1 ^ m := by
  rw [baseCyclicAction_apply_one, mul_pow, ← zpow_natCast _ m, ← zpow_mul,
    mul_comm (-(k.val : ℤ)) (m : ℤ), zpow_mul, zpow_natCast (toroidalRootOfUnity m) m,
    toroidalRootOfUnity_pow, one_zpow, one_mul]

/-- Third $A_{m-1}$ invariant $w = z_1 z_2$ under `baseCyclicAction`. -/
theorem baseCyclicAction_mul (m : ℕ) (k : ZMod m) (z : Fin 2 → ℂ) :
    baseCyclicAction m k z 0 * baseCyclicAction m k z 1 = z 0 * z 1 := by
  rw [baseCyclicAction_apply_zero, baseCyclicAction_apply_one, mul_mul_mul_comm,
    ← zpow_add₀ (toroidalRootOfUnity_ne_zero m), add_neg_cancel, zpow_zero, one_mul]

/-- The $A_{m-1}$ quotient relation $x y = w^m$ for the `baseCyclicAction` invariants. -/
theorem baseCyclicAction_invariant_relation (m : ℕ) (k : ZMod m) (z : Fin 2 → ℂ) :
    baseCyclicAction m k z 0 ^ m * baseCyclicAction m k z 1 ^ m =
      (baseCyclicAction m k z 0 * baseCyclicAction m k z 1) ^ m ∧
    z 0 ^ m * z 1 ^ m = (z 0 * z 1) ^ m := ⟨(mul_pow _ _ _).symm, (mul_pow _ _ _).symm⟩

/-- Fibrewise diagonal linear automorphism `(u, v) ↦ (ζ_m^{bk} u, v)`. -/
noncomputable def fibreCyclicLinearMap (m : ℕ) [NeZero m] (b : ℤ) (k : ZMod m) :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![toroidalRootOfUnity m ^ (b * (k.val : ℤ)) * v 0, v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' a v := by ext i; fin_cases i <;> simp [smul_eq_mul]; ring

/-- Injectivity of `fibreCyclicLinearMap m b k`. -/
lemma fibreCyclicLinearMap_injective (m : ℕ) [NeZero m] (b : ℤ) (k : ZMod m) :
    Function.Injective (fibreCyclicLinearMap m b k) := by
  intro u v h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
  simp only [fibreCyclicLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext i; fin_cases i
  · exact mul_left_cancel₀ (zpow_ne_zero _ (toroidalRootOfUnity_ne_zero m)) h0
  · exact h1

/-- Toroidal $\mathbb{Q}$-conic bundle cyclic quotient action of $\mathrm{ZMod}\, m$ on
$\mathbb{P}^1(\mathbb{C}) \times \mathbb{C}^2$, sending
$([u : v], (z_1, z_2)) \mapsto ([\zeta_m^{bk} u : v], (\zeta_m^k z_1, \zeta_m^{-k} z_2))$. -/
noncomputable def toroidalConicAction (m : ℕ) [NeZero m] (b : ℤ) (k : ZMod m)
    (p : Projectivization ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    Projectivization ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (Projectivization.map (fibreCyclicLinearMap m b k)
    (fibreCyclicLinearMap_injective m b k) p.1, baseCyclicAction m k p.2)

/-- Unfolding lemma for `toroidalConicAction m b k p`. -/
lemma toroidalConicAction_def (m : ℕ) [NeZero m] (b : ℤ) (k : ZMod m)
    (p : Projectivization ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) : toroidalConicAction m b k p =
      (Projectivization.map (fibreCyclicLinearMap m b k)
        (fibreCyclicLinearMap_injective m b k) p.1, baseCyclicAction m k p.2) := rfl

/-- Projection equivariance: `(toroidalConicAction m b k p).2 = baseCyclicAction m k p.2`. -/
@[simp, grind =] theorem snd_toroidalConicAction (m : ℕ) [NeZero m] (b : ℤ) (k : ZMod m)
    (p : Projectivization ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    (toroidalConicAction m b k p).2 = baseCyclicAction m k p.2 := rfl

/-- Nonvanishing of the fibre representative under `fibreCyclicLinearMap`. -/
lemma toroidalConicAction_mk_ne_zero (m : ℕ) [NeZero m] (b : ℤ) (k : ZMod m)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ![toroidalRootOfUnity m ^ (b * (k.val : ℤ)) * v 0, v 1] ≠ 0 :=
  fun h ↦ hv ((fibreCyclicLinearMap_injective m b k) (by simpa [fibreCyclicLinearMap] using h))

/-- Explicit evaluation of `toroidalConicAction` on homogeneous coordinates `([v 0 : v 1], z)`. -/
@[simp, grind =] lemma toroidalConicAction_mk (m : ℕ) [NeZero m] (b : ℤ) (k : ZMod m)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (z : Fin 2 → ℂ) :
    toroidalConicAction m b k (Projectivization.mk ℂ v hv, z) =
      (Projectivization.mk ℂ ![toroidalRootOfUnity m ^ (b * (k.val : ℤ)) * v 0, v 1]
        (toroidalConicAction_mk_ne_zero m b k hv), baseCyclicAction m k z) := rfl

/-- Identity law for `toroidalConicAction` at $0 \in \mathrm{ZMod}\, m$. -/
@[simp, grind =] theorem toroidalConicAction_zero (m : ℕ) [NeZero m] (b : ℤ)
    (p : Projectivization ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) : toroidalConicAction m b 0 p = p := by
  rcases p with ⟨P, z⟩; induction P using Projectivization.ind with | h v hv =>
  rw [toroidalConicAction_mk, baseCyclicAction_zero]; congr 1
  rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by ext i; fin_cases i <;> simp⟩

/-- Group-action composition law for `toroidalConicAction` under addition in $\mathrm{ZMod}\, m$. -/
theorem toroidalConicAction_add (m : ℕ) [NeZero m] (b : ℤ) (k₁ k₂ : ZMod m)
    (p : Projectivization ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    toroidalConicAction m b (k₁ + k₂) p =
      toroidalConicAction m b k₁ (toroidalConicAction m b k₂ p) := by
  rcases p with ⟨P, z⟩; induction P using Projectivization.ind with | h v hv =>
  rw [toroidalConicAction_mk, toroidalConicAction_mk, toroidalConicAction_mk, baseCyclicAction_add]
  congr 1; rw [Projectivization.mk_eq_mk_iff']; refine ⟨1, ?_⟩
  ext i; fin_cases i <;> dsimp
  · rw [one_mul, toroidalRootOfUnity_zpow_zmod_add, mul_assoc]
  · rw [one_mul]

/-- Exact nontrivial-stabilizer classification on homogeneous coordinates: when $m \ge 2$ and
$\gcd(m, |b|) = 1$, $([u : v], (z_1, z_2))$ has a nontrivial stabilizer iff
$z_1 = z_2 = 0$ and $u = 0 \vee v = 0$. -/
theorem toroidalConicAction_fixed_mk_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {b : ℤ}
    (hb : Nat.Coprime m b.natAbs) (v : Fin 2 → ℂ) (hv : v ≠ 0) (z : Fin 2 → ℂ) :
    (∃ k : ZMod m, k ≠ 0 ∧ toroidalConicAction m b k (Projectivization.mk ℂ v hv, z) =
      (Projectivization.mk ℂ v hv, z)) ↔ (z 0 = 0 ∧ z 1 = 0) ∧ (v 0 = 0 ∨ v 1 = 0) := by
  constructor
  · rintro ⟨k, hk, hfix⟩
    have hpos : 0 < k.val := ZMod.val_pos.mpr hk; have hlt : k.val < m := ZMod.val_lt k
    have hndvd : ¬ ((m : ℤ) ∣ (k.val : ℤ)) := fun hd ↦ by
      have := Int.le_of_dvd (by omega) hd; omega
    have hζ1 : toroidalRootOfUnity m ^ (k.val : ℤ) ≠ 1 := by
      rw [ne_eq, toroidalRootOfUnity_zpow_eq_one_iff]; exact hndvd
    have hζ2 : toroidalRootOfUnity m ^ (-(k.val : ℤ)) ≠ 1 := by
      rw [ne_eq, toroidalRootOfUnity_zpow_eq_one_iff, Int.dvd_neg]; exact hndvd
    have hbase : baseCyclicAction m k z = z := by simpa using congr_arg Prod.snd hfix
    have hz0 : z 0 = 0 := (mul_eq_zero.mp (by
      have h := congr_fun hbase 0; rw [baseCyclicAction_apply_zero] at h
      linear_combination h : (toroidalRootOfUnity m ^ (k.val : ℤ) - 1) * z 0 = 0)).resolve_left
      (sub_ne_zero.mpr hζ1)
    have hz1 : z 1 = 0 := (mul_eq_zero.mp (by
      have h := congr_fun hbase 1; rw [baseCyclicAction_apply_one] at h
      linear_combination h : (toroidalRootOfUnity m ^ (-(k.val : ℤ)) - 1) * z 1 = 0)).resolve_left
      (sub_ne_zero.mpr hζ2)
    rcases (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp
        (by simpa using congr_arg Prod.fst hfix : Projectivization.mk ℂ
          ![toroidalRootOfUnity m ^ (b * (k.val : ℤ)) * v 0, v 1]
          (toroidalConicAction_mk_ne_zero m b k hv) = Projectivization.mk ℂ v hv) with ⟨a, ha⟩
    have ha0 := congr_fun ha 0; have ha1 := congr_fun ha 1
    simp only [smul_eq_mul, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at ha0 ha1
    refine ⟨⟨hz0, hz1⟩, ?_⟩
    by_cases hv1 : v 1 = 0
    · exact Or.inr hv1
    · have ha_eq : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination ha1 : (a - 1) * v 1 = 0)).resolve_right hv1)
      rw [ha_eq, one_mul] at ha0
      have hcop : IsCoprime (m : ℤ) b :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_eq_natAbs] using hb)
      have hζb : toroidalRootOfUnity m ^ (b * (k.val : ℤ)) ≠ 1 := by
        rw [ne_eq, toroidalRootOfUnity_zpow_eq_one_iff]
        exact fun hdiv ↦ hndvd (hcop.dvd_of_dvd_mul_left hdiv)
      exact Or.inl ((mul_eq_zero.mp (by linear_combination ha0.symm :
        (toroidalRootOfUnity m ^ (b * (k.val : ℤ)) - 1) * v 0 = 0)).resolve_left
        (sub_ne_zero.mpr hζb))
  · rintro ⟨⟨hz0, hz1⟩, hv01⟩
    have hone_ne : (1 : ZMod m) ≠ 0 := fun h ↦ by
      have hval := congr_arg ZMod.val h
      rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      exact one_ne_zero hval
    refine ⟨1, hone_ne, ?_⟩; rw [toroidalConicAction_mk]
    refine Prod.ext ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ?_)
      (by ext i; fin_cases i <;> simp [hz0, hz1])
    rcases hv01 with hv0 | hv1
    · exact ⟨1, by ext i; fin_cases i <;> simp [hv0]⟩
    · exact ⟨toroidalRootOfUnity m ^ (b * ((1 : ZMod m).val : ℤ)),
        by ext i; fin_cases i <;> simp [hv1]⟩

/-- Exact isolated fixed-point classification: when $m \ge 2$ and $\gcd(m, |b|) = 1$, a point
$p \in \mathbb{P}^1(\mathbb{C}) \times \mathbb{C}^2$ has a nontrivial stabilizer iff
$p = ([0:1], 0)$ or $p = ([1:0], 0)$. -/
theorem toroidalConicAction_fixed_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {b : ℤ}
    (hb : Nat.Coprime m b.natAbs) (p : Projectivization ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    (∃ k : ZMod m, k ≠ 0 ∧ toroidalConicAction m b k p = p) ↔
      p = (Projectivization.mk ℂ ![0, 1] (by simp), 0) ∨
        p = (Projectivization.mk ℂ ![1, 0] (by simp), 0) := by
  rcases p with ⟨P, z⟩; induction P using Projectivization.ind with | h v hv =>
  rw [toroidalConicAction_fixed_mk_iff hm hb v hv z]
  constructor
  · rintro ⟨⟨hz0, hz1⟩, hv01⟩
    have hz : z = 0 := by ext i; fin_cases i <;> assumption
    subst hz; rcases hv01 with hv0 | hv1
    · exact Or.inl (Prod.ext ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
        ⟨v 1, by ext i; fin_cases i <;> simp [hv0]⟩) rfl)
    · exact Or.inr (Prod.ext ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
        ⟨v 0, by ext i; fin_cases i <;> simp [hv1]⟩) rfl)
  · rintro (hp | hp)
    · have hz : z = 0 := congr_arg Prod.snd hp
      rcases (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp (congr_arg Prod.fst hp) with ⟨a, ha⟩
      exact ⟨⟨by simp [hz], by simp [hz]⟩, Or.inl (by simpa using (congr_fun ha 0).symm)⟩
    · have hz : z = 0 := congr_arg Prod.snd hp
      rcases (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp (congr_arg Prod.fst hp) with ⟨a, ha⟩
      exact ⟨⟨by simp [hz], by simp [hz]⟩, Or.inr (by simpa using (congr_fun ha 1).symm)⟩

/-- Smoothness criterion: `toroidalConicAction m b` acts trivially iff $m = 1$. -/
theorem toroidalConicAction_eq_id_iff (m : ℕ) [NeZero m] (b : ℤ) :
    (∀ k : ZMod m, ∀ p, toroidalConicAction m b k p = p) ↔ m = 1 := by
  constructor
  · intro h; by_contra hm1
    have hm2 : 2 ≤ m := by have hm0 : m ≠ 0 := NeZero.ne m; omega
    have hbase := congr_arg (fun q ↦ q.2 0)
      (h (1 : ZMod m) (Projectivization.mk ℂ ![0, 1] (by simp), ![1, 0]))
    simp only [snd_toroidalConicAction, baseCyclicAction_apply_zero, Matrix.cons_val_zero,
      mul_one] at hbase
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), Nat.cast_one,
      toroidalRootOfUnity_zpow_eq_one_iff] at hbase
    have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hbase; omega
  · rintro rfl k p; rw [Subsingleton.elim k 0, toroidalConicAction_zero]

end ToroidalConicAction

section Witnesses

/-- Concrete `[Nontrivial]` rank-three Grothendieck ring evaluation over $\mathbb{Q}$. -/
theorem conicCanonical_sq_rat_witness :
    let c : Fin 3 → ℚ := ![3, 2, 1]; let K_S : ℚ := -2
    Nontrivial (AdjoinRoot (grothendieckChernPoly c)) ∧
      relPushforward c (tautologicalClass c ^ 2 * conicDivisorClass c K_S) = 5 ∧
      conicDiscriminantClass c K_S = 3 ∧
      (4 / 3 : ℚ) * c 0 + (1 / 3 : ℚ) * conicDiscriminantClass c K_S = 5 := by
  intro c K_S; refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [relPushforward_conicCanonical_sq]; norm_num [c, K_S]
  · rw [conicDiscriminantClass_def]; norm_num [c, K_S]
  · rw [← relPushforward_conicCanonical_sq_eq_div_three (by norm_num) c K_S,
      relPushforward_conicCanonical_sq]; norm_num [c, K_S]

/-- Concrete `[Nontrivial]` rank-two numerically flat vanishing witness over $\mathbb{Q}$. -/
theorem rankTwo_flat_vanishing_rat_witness :
    let c : Fin 2 → ℚ := 0
    Nontrivial (AdjoinRoot (grothendieckChernPoly c)) ∧ tautologicalClass c ≠ 0 ∧
      tautologicalClass c ^ 2 = 0 ∧ (-2 * tautologicalClass c) ^ 2 = 0 := by
  intro c; refine ⟨inferInstance, ?_, tautologicalClass_sq_eq_zero_of_chern_zero c rfl rfl,
    neg_two_mul_tautologicalClass_sq_eq_zero c rfl rfl⟩
  intro h0; have hpush := congr_arg (relPushforward c) h0
  rw [relPushforward_tautologicalClass_fin_two, map_zero] at hpush; exact one_ne_zero hpush

/-- Concrete toroidal quotient separation witness contrasting $(m, b) = (2, 1)$ against $m = 1$. -/
theorem toroidalConicAction_two_one_witness :
    (∀ k : ZMod 1, ∀ p, toroidalConicAction 1 1 k p = p) ∧
    (¬ ∀ k : ZMod 2, ∀ p, toroidalConicAction 2 1 k p = p) ∧
    (∃ k : ZMod 2, k ≠ 0 ∧
      toroidalConicAction 2 1 k (Projectivization.mk ℂ ![0, 1] (by simp), 0) =
        (Projectivization.mk ℂ ![0, 1] (by simp), 0)) ∧
    (∃ k : ZMod 2, k ≠ 0 ∧
      toroidalConicAction 2 1 k (Projectivization.mk ℂ ![1, 0] (by simp), 0) =
        (Projectivization.mk ℂ ![1, 0] (by simp), 0)) ∧
    (¬ ∃ k : ZMod 2, k ≠ 0 ∧
      toroidalConicAction 2 1 k (Projectivization.mk ℂ ![1, 1] (by simp), ![1, 1]) =
        (Projectivization.mk ℂ ![1, 1] (by simp), ![1, 1])) := by
  refine ⟨(toroidalConicAction_eq_id_iff 1 1).mpr rfl, ?_, ?_, ?_, ?_⟩
  · rw [toroidalConicAction_eq_id_iff]; decide
  · exact (toroidalConicAction_fixed_iff (m := 2) le_rfl (by decide) _).mpr (Or.inl rfl)
  · exact (toroidalConicAction_fixed_iff (m := 2) le_rfl (by decide) _).mpr (Or.inr rfl)
  · rw [toroidalConicAction_fixed_mk_iff (m := 2) le_rfl (by decide) ![1, 1] (by simp) ![1, 1]]
    simp

end Witnesses

end AlgebraicGeometry.ProjectiveBundle
