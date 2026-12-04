/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.Geometry.IndexTheory.ChernRootGenus
public import PaperLib.Geometry.IndexTheory.EllipticOperator

import PaperLib.Geometry.IndexTheory.AtiyahBott
import PaperLib.Geometry.IndexTheory.AtiyahSinger
import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance

/-!
# Further Index, Homotopy Lefschetz, Curvature, and Characteristic-Genus Corollaries

Develops homotopy invariance of the de Rham Lefschetz number, quasi-positive Lichnerowicz energy
rigidity, Mumford's `6k² - 6k + 1` Todd–Chern expansion, and the four-dimensional `Â`-genus
truncation, together with elliptic Fredholm, Hodge–Poincaré parity, Chern–Gauss–Bonnet curvature,
Hopf–Lefschetz fixed-point, Spin Dirac, and Rochlin divisibility corollaries of the Atiyah–Singer
and Atiyah–Bott theorems, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

Inside `PaperLib.Geometry.IndexTheory`:

### Homotopy Lefschetz, Lichnerowicz Rigidity, and Algebraic Genera
- `deRhamLefschetzNumber_eq_of_homotopy`,
  `deRhamLefschetzNumber_eq_deRhamEulerChar_of_homotopic_id`: smooth homotopy invariance of de
  Rham Lefschetz numbers and identification with `χ_dR` when homotopic to the identity.
- `HasLichnerowiczEnergyBound.eq_zero_of_nonneg_of_const_norm_exists_pos`: quasi-positive
  Lichnerowicz energy rigidity for constant-norm smooth sections.
- `toddGenus_singleton_mul_expChernChar_of_pow_three_eq_zero`,
  `toddGenus_singleton_mul_expChernChar_one_of_pow_three_eq_zero`,
  `toddGenus_singleton_mul_expChernChar_two_of_pow_three_eq_zero`,
  `mumford_serre_duality_coeff`: Mumford's `6k² - 6k + 1` Todd–Chern expansion, weights `k = 1, 2`,
  and Serre-duality symmetry.
- `aHatGenus_fin_two_of_pow_four_eq_zero`, `aHatGenus_fin_two_of_pow_four_and_mul_sq_eq_zero`,
  `aHatGenus_fin_two_eq_one_sub_twentyfourth_pontryaginClass_one`: four-dimensional nilpotent
  `Â`-genus truncations.

### Elliptic Fredholm, Hodge, Curvature, Fixed-Point, and Spin Dirac Corollaries
- `elliptic_index_pow`, `elliptic_finrank_ker_eq_finrank_coker_of_odd`,
  `elliptic_bijective_iff_surjective_of_odd`, `elliptic_injective_iff_surjective_of_odd`:
  power-additivity of the elliptic index and odd-dimensional Fredholm alternatives.
- `nonempty_linearEquiv_harmonicForms_deRhamCohomology`, `deRhamBetti_top_eq_deRhamBetti_zero`,
  `deRhamBetti_top_eq_one_of_connected`, `two_dvd_deRhamEulerChar_sub_middle_deRhamBetti`,
  `two_dvd_deRhamEulerChar_sub_harmonicSignatureIndex`: Hodge linear equivalence, Poincaré Betti
  symmetry, and Euler–signature mod-2 congruences.
- `deRhamEulerChar_ne_zero_of_constSectionalCurvature_ne_zero_even`,
  `deRhamEulerChar_pos_of_pos_constSectionalCurvature_even`,
  `not_flat_of_deRhamEulerChar_ne_zero_even`,
  `not_pos_scalarCurvature_surface_of_deRhamEulerChar_nonpos`,
  `not_neg_scalarCurvature_surface_of_deRhamEulerChar_nonneg`,
  `integral_scalarCurvature_eq_zero_of_deRhamEulerChar_eq_zero_surface`,
  `exists_scalarCurvature_eq_zero_of_deRhamEulerChar_eq_zero_surface`: Gauss–Bonnet curvature sign
  obstructions and constant-curvature Euler bounds.
- `deRhamLefschetzNumber_id_eq_deRhamEulerChar_of_oriented_compact`,
  `deRhamLefschetzNumber_eq_deRhamEulerChar_of_homotopic_id_of_oriented_compact`,
  `harmonicSignatureIndex_eq_neg_eight_mul_aHatGenus_dim_four`,
  `exists_fixedPt_of_homotopic_id_of_deRhamEulerChar_ne_zero`: Hopf–Lefschetz homotopy fixed-point
  theorems and four-dimensional `σ = -8 ∫ Â dV`.
- `finiteDimensional_ker_spinDirac_pos`, `finiteDimensional_ker_spinDirac_neg`,
  `two_dvd_spinDiracIndex_of_quaternionic`,
  `exists_even_int_aHatGenus_of_spinDirac_quaternionic`,
  `exists_sixteen_mul_int_integral_hirzebruchLDensity_dim_four`,
  `exists_twenty_four_mul_int_integral_firstPontryagin_of_spinDirac_dim_four`,
  `exists_forty_eight_mul_int_firstPontryagin_of_spinDirac_quaternionic_dim_four`,
  `not_pos_scalarCurvature_of_aHatGenus_ne_zero`,
  `exists_scalarCurvature_nonpos_of_aHatGenus_ne_zero`,
  `not_pos_scalarCurvature_of_harmonicSignatureIndex_ne_zero_dim_four`,
  `exists_scalarCurvature_nonpos_of_harmonicSignatureIndex_ne_zero_dim_four`: Spin Dirac kernel
  finiteness, Rochlin divisibilities, and Lichnerowicz scalar-curvature obstructions.

## References

* M. F. Atiyah and R. Bott, *A Lefschetz Fixed Point Formula for Elliptic Complexes: I*,
  Annals of Mathematics **86** (1967), no. 2, 374–407, Theorem A and §4.
* M. F. Atiyah and I. M. Singer, *The Index of Elliptic Operators: I & III*, Annals of
  Mathematics **87** (1968), no. 3, 484–530 & 546–604, Theorems 5.3 & 6.6 and §6.
* W. Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, Berlin (1998), Ch. 3 & Ch. 15,
  ISBN 978-3-540-62046-4.
* [A. Hatcher, *Algebraic topology*][hatcher02], Cambridge University Press (2002), Ch. 2 & 3,
  ISBN 0-521-79540-0, Zbl 1044.55001.
* F. Hirzebruch, *Neue topologische Methoden in der algebraischen Geometrie*, Springer-Verlag,
  Berlin (1956).
* H. B. Lawson Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton Mathematical Series **38**,
  Princeton University Press, Princeton, NJ (1989), Ch. II & III.
* [J. Lee, *Introduction to Smooth Manifolds*][lee2012], 2nd ed., Springer New York (2012),
  Ch. 14, 16, & 17, doi:10.1007/978-1-4419-9982-5.
* D. Mumford, *Stability of projective varieties*, L'Enseignement Mathématique (2) **23** (1977),
  39–110; and *Towards an enumerative geometry of the moduli space of curves*, Progr. Math. **36**,
  Birkhäuser (1983), 271–328.

## Tags

index theory, Atiyah-Singer, Atiyah-Bott, Lefschetz fixed-point, Rochlin theorem, Lichnerowicz,
Todd genus, A-hat genus, Mumford relation
-/

public section

noncomputable section

open TauCeti
open Bundle CovariantDerivative MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.IndexTheory

/-! ### 1. Auxiliary Results (Under Standard Lean Axioms) -/

section HomotopyLefschetzStandardAxioms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Homotopy invariance of the de Rham Lefschetz number**: smoothly homotopic self-maps of a
smooth manifold (possibly with boundary or corners) have the same de Rham Lefschetz number. -/
theorem deRhamLefschetzNumber_eq_of_homotopy {f g : M → M} (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) {F : M × Set.Icc (0 : ℝ) 1 → M}
    (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F) (h₀ : ∀ x, F (x, 0) = f x)
    (h₁ : ∀ x, F (x, 1) = g x) :
    deRhamLefschetzNumber I f hf = deRhamLefschetzNumber I g hg := by
  rw [deRhamLefschetzNumber_def, deRhamLefschetzNumber_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [deRhamCohomology.map_eq_of_homotopy hf hg hF h₀ h₁ k]

/-- When all de Rham cohomology groups of a smooth manifold `M` are finite-dimensional, any smooth
self-map smoothly homotopic to the identity has de Rham Lefschetz number equal to the de Rham Euler
characteristic `deRhamEulerChar I M`. -/
theorem deRhamLefschetzNumber_eq_deRhamEulerChar_of_homotopic_id
    [∀ k, FiniteDimensional ℝ (deRhamCohomology I M k)] {f : M → M} (hf : ContMDiff I I ∞ f)
    {F : M × Set.Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (h₀ : ∀ x, F (x, 0) = f x) (h₁ : ∀ x, F (x, 1) = x) :
    deRhamLefschetzNumber I f hf = (deRhamEulerChar I M : ℝ) := by
  rw [deRhamLefschetzNumber_eq_of_homotopy I hf contMDiff_id hF h₀ h₁,
    deRhamLefschetzNumber_id I]

end HomotopyLefschetzStandardAxioms

section LichnerowiczRigidityStandardAxioms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, Module ℝ (S x)]
  [FiberBundle F S] [VectorBundle ℝ F S]

/-- **Quasi-positive Lichnerowicz energy rigidity**: on a compact Hausdorff smooth Riemannian
manifold with nonnegative scalar curvature strictly positive at some point `x₀`, any smooth section
of constant pointwise norm satisfying `HasLichnerowiczEnergyBound` vanishes identically. -/
theorem HasLichnerowiczEnergyBound.eq_zero_of_nonneg_of_const_norm_exists_pos
    {s : Cₛ^∞⟮I; F, S⟯} (hs : HasLichnerowiczEnergyBound s)
    (hnonneg : ∀ x : M, 0 ≤ (leviCivitaConnection I M).scalarCurvature x)
    (hexpos : ∃ x₀ : M, 0 < (leviCivitaConnection I M).scalarCurvature x₀)
    (hconst : ∃ c : ℝ, ∀ x : M, ‖s x‖ = c) :
    s = 0 := by
  rw [hasLichnerowiczEnergyBound_def] at hs
  obtain ⟨hs_cont, e, he_cont, he_nonneg, hint⟩ := hs
  obtain ⟨x₀, hx₀⟩ := hexpos
  obtain ⟨c, hc⟩ := hconst
  have hvan := weitzenbock_eq_zero_of_integral_nonpos he_cont
    (continuous_const.mul (leviCivitaConnection I M).continuous_scalarCurvature)
    hs_cont he_nonneg (fun y ↦ mul_nonneg (by norm_num) (hnonneg y)) hint
  have hpos₀ : 0 < (1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature x₀ :=
    mul_pos (by norm_num) hx₀
  have hsq : ‖s x₀‖ ^ 2 = 0 := (mul_eq_zero.1 (hvan.2 x₀)).resolve_left hpos₀.ne'
  have hc0 : c = 0 := by
    rw [← hc x₀]
    exact (pow_eq_zero_iff two_ne_zero).1 hsq
  ext x
  exact norm_eq_zero.1 ((hc x).trans hc0)

end LichnerowiczRigidityStandardAxioms

section AlgebraicGeneraStandardAxioms

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma evalNilpotent1_todd_of_pow_three_eq_zero {x : A} (hx : x ^ 3 = 0) :
    PaperLib.FormalGroup.evalNilpotent1 (bernoulli'PowerSeries ℚ) x =
      1 + (1 / 2 : ℚ) • x + (1 / 12 : ℚ) • x ^ 2 := by
  rw [PaperLib.FormalGroup.evalNilpotent1_eq_sum_range _ hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_bernoulli'PowerSeries, one_smul,
    coeff_one_bernoulli'PowerSeries, coeff_two_bernoulli'PowerSeries,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma evalNilpotent1_exp_of_pow_three_eq_zero (c : ℚ) {x : A} (hx : x ^ 3 = 0) :
    PaperLib.FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (c • x) =
      1 + c • x + (c ^ 2 / 2 : ℚ) • x ^ 2 := by
  have hcx : (c • x) ^ 3 = 0 := by rw [smul_pow, hx, smul_zero]
  rw [PaperLib.FormalGroup.evalNilpotent1_eq_sum_range _ hcx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    PowerSeries.coeff_exp, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, smul_pow, smul_smul, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 : (1 / 2 : ℚ) * c ^ 2 = c ^ 2 / 2 := by ring
  rw [h2]
  simp

private lemma evalNilpotent1_aHat_of_pow_four_eq_zero {a : A} (ha : a ^ 4 = 0) :
    PaperLib.FormalGroup.evalNilpotent1 (aHatSeries ℚ) a = 1 - (1 / 24 : ℚ) • a ^ 2 := by
  rw [PaperLib.FormalGroup.evalNilpotent1_eq_sum_range _ ha]
  have h1 : PowerSeries.coeff 1 (aHatSeries ℚ) = 0 := coeff_aHatSeries_of_odd ℚ odd_one
  have h3 : PowerSeries.coeff 3 (aHatSeries ℚ) = 0 := coeff_aHatSeries_of_odd ℚ (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_aHatSeries, one_smul,
    h1, h3, zero_smul, add_zero, coeff_two_aHatSeries, Algebra.algebraMap_self, RingHom.id_apply]
  rw [neg_div, neg_smul, sub_eq_add_neg]

/-- **Mumford's `6k² - 6k + 1` Todd–Chern identity**: in any commutative `ℚ`-algebra `A` with
`x ^ 3 = 0`, the degree-`≤ 2` truncation of `Td(x) · ch(-k · x)` has quadratic coefficient
`(6k² - 6k + 1) / 12`. -/
theorem toddGenus_singleton_mul_expChernChar_of_pow_three_eq_zero (k : ℤ) {x : A}
    (hx : x ^ 3 = 0) :
    AlgebraicTopology.toddGenus ![x] * AlgebraicTopology.expChernChar ![(-(k : ℚ) • x)] =
      1 + ((1 - 2 * (k : ℚ)) / 2) • x +
        (((6 * (k : ℚ) ^ 2 - 6 * (k : ℚ) + 1) / 12) : ℚ) • x ^ 2 := by
  rw [AlgebraicTopology.toddGenus_def, AlgebraicTopology.expChernChar_def,
    Fin.prod_univ_one, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [evalNilpotent1_todd_of_pow_three_eq_zero hx,
    evalNilpotent1_exp_of_pow_three_eq_zero (-(k : ℚ)) hx]
  simp only [Algebra.smul_def]
  have hx4 : x ^ 4 = 0 := by rw [pow_succ, hx, zero_mul]
  have hc1 : algebraMap ℚ A ((1 - 2 * (k : ℚ)) / 2) =
      algebraMap ℚ A (1 / 2) + algebraMap ℚ A (-(k : ℚ)) := by
    rw [← map_add]; congr 1; ring
  have hc2 : algebraMap ℚ A ((6 * (k : ℚ) ^ 2 - 6 * (k : ℚ) + 1) / 12) =
      algebraMap ℚ A ((-(k : ℚ)) ^ 2 / 2) +
        algebraMap ℚ A (1 / 2) * algebraMap ℚ A (-(k : ℚ)) + algebraMap ℚ A (1 / 12) := by
    rw [← map_mul, ← map_add, ← map_add]; congr 1; ring
  rw [hc1, hc2]
  linear_combination
    (algebraMap ℚ A (1 / 2) * algebraMap ℚ A ((-(k : ℚ)) ^ 2 / 2) +
      algebraMap ℚ A (1 / 12) * algebraMap ℚ A (-(k : ℚ))) * hx +
      (algebraMap ℚ A (1 / 12) * algebraMap ℚ A ((-(k : ℚ)) ^ 2 / 2)) * hx4

/-- Weight `k = 1` specialization of Mumford's Todd–Chern identity:
`Td(x) · ch(-x) = 1 - (1/2) x + (1/12) x²` whenever `x ^ 3 = 0`. -/
theorem toddGenus_singleton_mul_expChernChar_one_of_pow_three_eq_zero {x : A} (hx : x ^ 3 = 0) :
    AlgebraicTopology.toddGenus ![x] * AlgebraicTopology.expChernChar ![-x] =
      1 - (1 / 2 : ℚ) • x + (1 / 12 : ℚ) • x ^ 2 := by
  have h := toddGenus_singleton_mul_expChernChar_of_pow_three_eq_zero (k := 1) hx
  norm_num at h
  simpa [neg_div, sub_eq_add_neg] using h

/-- Weight `k = 2` (quadratic-differential / Mumford `13`-anomaly) specialization of Mumford's
Todd–Chern identity: `Td(x) · ch(-2x) = 1 - (3/2) x + (13/12) x²` whenever `x ^ 3 = 0`. -/
theorem toddGenus_singleton_mul_expChernChar_two_of_pow_three_eq_zero {x : A} (hx : x ^ 3 = 0) :
    AlgebraicTopology.toddGenus ![x] * AlgebraicTopology.expChernChar ![(-(2 : ℚ)) • x] =
      1 - (3 / 2 : ℚ) • x + (13 / 12 : ℚ) • x ^ 2 := by
  have h := toddGenus_singleton_mul_expChernChar_of_pow_three_eq_zero (k := 2) hx
  norm_num at h
  simpa [neg_div, sub_eq_add_neg] using h

/-- **Serre-duality symmetry of Mumford's quadratic coefficient**: the rational coefficient
`(6k² - 6k + 1) / 12` is invariant under `k ↦ 1 - k`. -/
theorem mumford_serre_duality_coeff (k : ℤ) :
    (6 * (1 - (k : ℚ)) ^ 2 - 6 * (1 - (k : ℚ)) + 1) / 12 =
      (6 * (k : ℚ) ^ 2 - 6 * (k : ℚ) + 1) / 12 := by
  ring

/-- Four-dimensional (`m = 2`) quadratic truncation of the `Â`-genus when `x_i ^ 4 = 0`:
`Â(x₀, x₁) = 1 - (1/24)(x₀² + x₁²) + (1/576) x₀² x₁²`. -/
theorem aHatGenus_fin_two_of_pow_four_eq_zero {x : Fin 2 → A} (hx : ∀ i : Fin 2, x i ^ 4 = 0) :
    AlgebraicTopology.aHatGenus x =
      1 - (1 / 24 : ℚ) • (x 0 ^ 2 + x 1 ^ 2) + (1 / 576 : ℚ) • (x 0 ^ 2 * x 1 ^ 2) := by
  rw [AlgebraicTopology.aHatGenus_def, Fin.prod_univ_two,
    evalNilpotent1_aHat_of_pow_four_eq_zero (hx 0),
    evalNilpotent1_aHat_of_pow_four_eq_zero (hx 1)]
  simp only [Algebra.smul_def]
  have h576 : algebraMap ℚ A (1 / 24) * algebraMap ℚ A (1 / 24) = algebraMap ℚ A (1 / 576) := by
    rw [← map_mul]; norm_num
  linear_combination (x 0 ^ 2 * x 1 ^ 2) * h576

/-- Four-dimensional `Â`-genus truncation `Â(x₀, x₁) = 1 - (1/24)(x₀² + x₁²)` when `x_i ^ 4 = 0`
and `x₀² x₁² = 0`. -/
theorem aHatGenus_fin_two_of_pow_four_and_mul_sq_eq_zero {x : Fin 2 → A}
    (hx : ∀ i : Fin 2, x i ^ 4 = 0) (hx01 : x 0 ^ 2 * x 1 ^ 2 = 0) :
    AlgebraicTopology.aHatGenus x = 1 - (1 / 24 : ℚ) • (x 0 ^ 2 + x 1 ^ 2) := by
  rw [aHatGenus_fin_two_of_pow_four_eq_zero hx, hx01, smul_zero, add_zero]

/-- Four-dimensional `Â`-genus formula `Â(x₀, x₁) = 1 - (1/24) p₁(x)` when `x_i ^ 4 = 0` and
`x₀² x₁² = 0`. -/
theorem aHatGenus_fin_two_eq_one_sub_twentyfourth_pontryaginClass_one {x : Fin 2 → A}
    (hx : ∀ i : Fin 2, x i ^ 4 = 0) (hx01 : x 0 ^ 2 * x 1 ^ 2 = 0) :
    AlgebraicTopology.aHatGenus x = 1 - (1 / 24 : ℚ) • AlgebraicTopology.pontryaginClass x 1 := by
  rw [aHatGenus_fin_two_of_pow_four_and_mul_sq_eq_zero hx hx01,
    AlgebraicTopology.pontryaginClass_one, Fin.sum_univ_two]

end AlgebraicGeneraStandardAxioms

/-! ### 2. Elliptic Fredholm & Odd-Dimension Corollaries -/

section EllipticCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem isElliptic_of_eq {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ d₁}
    {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ d₂}
    (hPQ : P.1 = Q.1) (hP : IsEllipticDifferentialOperator P) :
    IsEllipticDifferentialOperator Q := by
  subst hd; have hEq : P = Q := Subtype.ext hPQ; subst hEq; exact hP

private theorem pow_succ_mem_and_isElliptic {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    ∀ k : ℕ, ∃ hmem : D.1 ^ (k + 1) ∈
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ ((k + 1) * d),
      IsEllipticDifferentialOperator
        (⟨D.1 ^ (k + 1), hmem⟩ :
          differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ ((k + 1) * d))
  | 0 =>
    ⟨(one_mul d).symm ▸ (pow_one D.1).symm ▸ D.2,
      isElliptic_of_eq (one_mul d).symm (pow_one D.1).symm hD⟩
  | k + 1 => by
    obtain ⟨hmem, hell⟩ := pow_succ_mem_and_isElliptic hD k
    have hpow : (D.1 ^ (k + 1)).comp D.1 = D.1 ^ (k + 1 + 1) := (pow_succ D.1 (k + 1)).symm
    have hord : (k + 1) * d + d = (k + 1 + 1) * d := (Nat.succ_mul (k + 1) d).symm
    exact ⟨hord ▸ hpow ▸ comp_mem_differentialOperators hmem D.2,
      isElliptic_of_eq hord hpow (IsEllipticDifferentialOperator.comp hell hD)⟩

section ClosedElliptic

variable [CompactSpace M] [BoundarylessManifold I M]

/-- **Power-additivity of the elliptic index**: for any elliptic differential endomorphism `D` of a
smooth finite-rank real vector bundle on a closed smooth manifold and any `n : ℕ`,
`index (D ^ n) = n * index D`. -/
theorem elliptic_index_pow {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ d}
    (hD : IsEllipticDifferentialOperator D) (n : ℕ) :
    LinearMap.index (D.1 ^ n) = (n : ℤ) * LinearMap.index D.1 := by
  cases n with
  | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.index_id, Nat.cast_zero, zero_mul]
  | succ k =>
    induction k with
    | zero => simp [pow_one]
    | succ k ih =>
      obtain ⟨hmem, hell⟩ := pow_succ_mem_and_isElliptic hD k
      have hcomp := elliptic_index_comp (P := ⟨D.1 ^ (k + 1), hmem⟩) (Q := D) hell hD
      rw [pow_succ, Module.End.mul_eq_comp, hcomp, ih]; push_cast; ring

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- On an odd-dimensional closed smooth manifold, every elliptic differential operator has equal
kernel and cokernel dimensions. -/
theorem elliptic_finrank_ker_eq_finrank_coker_of_odd {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (hodd : Odd (Module.finrank ℝ E)) :
    Module.finrank ℝ (LinearMap.ker D.1) =
      Module.finrank ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) := by
  have hidx : LinearMap.index D.1 = 0 := elliptic_index_eq_zero_of_odd hD hodd
  rw [LinearMap.index_eq_finrank_sub, sub_eq_zero] at hidx
  exact Int.ofNat.inj hidx

/-- **Odd-dimensional elliptic Fredholm alternative (surjectivity form)**: on an odd-dimensional
closed smooth manifold, an elliptic differential operator is bijective if and only if it is
surjective. -/
theorem elliptic_bijective_iff_surjective_of_odd {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (hodd : Odd (Module.finrank ℝ E)) :
    Function.Bijective D.1 ↔ Function.Surjective D.1 := by
  refine ⟨fun h ↦ h.2, fun hsurj ↦ ⟨?_, hsurj⟩⟩
  have _ := elliptic_finiteDimensional_ker hD
  have hidx : LinearMap.index D.1 = 0 := elliptic_index_eq_zero_of_odd hD hodd
  rw [LinearMap.index_of_surjective hsurj, Nat.cast_eq_zero] at hidx
  have hsub : Subsingleton (LinearMap.ker D.1) := (Module.finrank_zero_iff (R := ℝ)).1 hidx
  exact LinearMap.ker_eq_bot.1 (Submodule.subsingleton_iff_eq_bot.1 hsub)

/-- **Odd-dimensional elliptic Fredholm alternative**: on an odd-dimensional closed smooth
manifold, an elliptic differential operator is injective if and only if it is surjective. -/
theorem elliptic_injective_iff_surjective_of_odd {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (hodd : Odd (Module.finrank ℝ E)) :
    Function.Injective D.1 ↔ Function.Surjective D.1 :=
  (elliptic_bijective_iff_injective_of_odd hD hodd).symm.trans
    (elliptic_bijective_iff_surjective_of_odd hD hodd)

end ClosedElliptic

end EllipticCorollaries

/-! ### 3. Hodge, Poincaré, Euler, Signature, & Curvature Corollaries -/

section HodgePoincareCurvatureCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Hodge linear equivalence existence**: on a closed oriented smooth Riemannian `m`-manifold,
`harmonicForms o hkl` is linearly isomorphic to `deRhamCohomology I M k` for all `k + l = m`. -/
theorem nonempty_linearEquiv_harmonicForms_deRhamCohomology {m k l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Nonempty (harmonicForms o hkl ≃ₗ[ℝ] deRhamCohomology I M k) :=
  ⟨LinearEquiv.ofBijective _ (harmonicForms_toDeRhamCohomology_bijective o hkl)⟩

/-- On a closed oriented smooth Riemannian `m`-manifold, the top de Rham Betti number equals the
degree-`0` de Rham Betti number (`b_m(M) = b_0(M)`). -/
theorem deRhamBetti_top_eq_deRhamBetti_zero {m : ℕ} (o : Manifold.Orientation I M (Fin m)) :
    deRhamBetti I M m = deRhamBetti I M 0 := by
  simpa using deRhamBetti_poincare_symmetry o (le_refl m)

/-- On a connected closed oriented smooth Riemannian `m`-manifold, the top de Rham Betti number
equals `1`. -/
theorem deRhamBetti_top_eq_one_of_connected [ConnectedSpace M] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) :
    deRhamBetti I M m = 1 := by
  rw [deRhamBetti_top_eq_deRhamBetti_zero o, deRhamBetti_def, finrank_deRhamCohomology_zero I M]

/-- **Euler–middle-Betti mod-2 congruence**: on a closed oriented smooth Riemannian manifold of
even dimension `m = 2 * r`, `χ_dR(M) ≡ b_r(M) (mod 2)`. -/
theorem two_dvd_deRhamEulerChar_sub_middle_deRhamBetti {m r : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hm : m = 2 * r) :
    2 ∣ (deRhamEulerChar I M - (deRhamBetti I M r : ℤ)) := by
  have hdim : Module.finrank ℝ E = 2 * r :=
    (by simpa using o.card_eq.symm : Module.finrank ℝ E = m).trans hm
  set f : ℕ → ℤ := fun k ↦ (-1 : ℤ) ^ k * (deRhamBetti I M k : ℤ)
  have hsplit : deRhamEulerChar I M =
      (∑ k ∈ Finset.range r, f k) + f r + ∑ k ∈ Finset.Ico (r + 1) (2 * r + 1), f k := by
    rw [deRhamEulerChar_def, hdim, ← Finset.sum_range_succ,
      Finset.sum_range_add_sum_Ico f (by omega : r + 1 ≤ 2 * r + 1)]
  have hpair : ∑ k ∈ Finset.Ico (r + 1) (2 * r + 1), f k = ∑ k ∈ Finset.range r, f k := by
    refine Finset.sum_bij (fun k _ ↦ 2 * r - k)
      (fun k hk ↦ Finset.mem_range.2 (by
        have := Finset.mem_Ico.1 hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := (Finset.mem_Ico.1 hk₁).2; have := (Finset.mem_Ico.1 hk₂).2; omega)
      (fun j hj ↦ ⟨2 * r - j,
        Finset.mem_Ico.2 ⟨by have := Finset.mem_range.1 hj; omega,
          by have := Finset.mem_range.1 hj; omega⟩,
        by have := Finset.mem_range.1 hj; omega⟩)
      (fun k hk ↦ ?_)
    have hkle : k ≤ 2 * r := by have := (Finset.mem_Ico.1 hk).2; omega
    have hbetti : deRhamBetti I M k = deRhamBetti I M (2 * r - k) := by
      simpa [hm] using deRhamBetti_poincare_symmetry o (hm.symm ▸ hkle)
    have hsign : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (2 * r - k) := by
      rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
      · rw [Even.neg_one_pow ⟨a, ha⟩, Even.neg_one_pow (⟨r - a, by omega⟩ : Even (2 * r - k))]
      · rw [Odd.neg_one_pow ⟨a, ha⟩, Odd.neg_one_pow (⟨r - a - 1, by omega⟩ : Odd (2 * r - k))]
    simp only [f, hbetti, hsign]
  rw [hsplit, hpair]
  rcases Nat.even_or_odd r with hr | hr
  · refine ⟨∑ k ∈ Finset.range r, f k, ?_⟩; simp only [f, hr.neg_one_pow, one_mul]; ring
  · refine ⟨(∑ k ∈ Finset.range r, f k) - (deRhamBetti I M r : ℤ), ?_⟩
    simp only [f, hr.neg_one_pow, neg_one_mul]; ring

/-- **Euler–signature mod-2 congruence**: on a closed oriented smooth Riemannian manifold of
dimension `m = 4 * k`, `χ_dR(M) ≡ σ(M) (mod 2)`. -/
theorem two_dvd_deRhamEulerChar_sub_harmonicSignatureIndex {m k : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hm : m = 4 * k) :
    2 ∣ (deRhamEulerChar I M - harmonicSignatureIndex o (by omega : 2 * k + 2 * k = m)) := by
  have hkk : 2 * k + 2 * k = m := by omega
  have h1 : 2 ∣ (deRhamEulerChar I M - (deRhamBetti I M (2 * k) : ℤ)) :=
    two_dvd_deRhamEulerChar_sub_middle_deRhamBetti o (by omega : m = 2 * (2 * k))
  have _ := finiteDimensional_deRhamCohomology_of_oriented_compact o (2 * k)
  have _ : FiniteDimensional ℝ (harmonicForms o hkk) :=
    (LinearEquiv.ofBijective _
      (harmonicForms_toDeRhamCohomology_bijective o hkk)).symm.finiteDimensional
  have h2 := two_dvd_finrank_harmonicForms_sub_harmonicSignatureIndex o hkk (even_two_mul k)
  rw [(harmonicBetti_of_add_eq o hkk).symm.trans (harmonicBetti_eq_deRhamBetti o (2 * k))] at h2
  have hsum : deRhamEulerChar I M - harmonicSignatureIndex o hkk =
      (deRhamEulerChar I M - (deRhamBetti I M (2 * k) : ℤ)) +
        ((deRhamBetti I M (2 * k) : ℤ) - harmonicSignatureIndex o hkk) := by ring
  rw [hsum]; exact dvd_add h1 h2

/-- Every nonempty closed oriented smooth Riemannian manifold of even dimension `2 * r` and
nonzero constant sectional curvature `c ≠ 0` has nonzero de Rham Euler characteristic. -/
theorem deRhamEulerChar_ne_zero_of_constSectionalCurvature_ne_zero_even [Nonempty M] {m r : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * r) {c : ℝ}
    (hc : c ≠ 0)
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        c • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v)) :
    deRhamEulerChar I M ≠ 0 := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hvol := riemannianTotalVolume_constSectionalCurvature_even o r hdim c hR
  have hne_coeff : c ^ r * ((2 * r).factorial : ℝ) /
      ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero r hc) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ Real.pi_pos.ne'))
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
  have hne_real : (deRhamEulerChar I M : ℝ) ≠ 0 :=
    hvol ▸ mul_ne_zero hne_coeff (riemannianTotalVolume_pos (I := I) (M := M)).ne'
  exact fun h0 ↦ hne_real (by rw [h0, Int.cast_zero])

/-- Every nonempty closed oriented smooth Riemannian manifold of even dimension `2 * r` and
strictly positive constant sectional curvature `c > 0` has strictly positive de Rham Euler
characteristic. -/
theorem deRhamEulerChar_pos_of_pos_constSectionalCurvature_even [Nonempty M] {m r : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * r) {c : ℝ}
    (hc : 0 < c)
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        c • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v)) :
    0 < deRhamEulerChar I M := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hvol := riemannianTotalVolume_constSectionalCurvature_even o r hdim c hR
  have hfac1 : (0 : ℝ) < ((2 * r).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hpos_coeff : 0 < c ^ r * ((2 * r).factorial : ℝ) /
      ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ)) := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos; positivity
  exact Int.cast_pos.1 (hvol ▸ mul_pos hpos_coeff (riemannianTotalVolume_pos (I := I) (M := M)))

/-- Every closed oriented smooth Riemannian manifold of positive even dimension `2 * r` (`1 ≤ r`)
with nonzero de Rham Euler characteristic is non-flat (its curvature tensor is nonzero at some
point). -/
theorem not_flat_of_deRhamEulerChar_ne_zero_even {m r : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2 * r)
    (hχ : deRhamEulerChar I M ≠ 0) :
    ∃ x : M, (leviCivitaConnection I M).curvatureTensor x ≠ 0 := by
  by_contra h; push Not at h
  exact hχ (deRhamEulerChar_eq_zero_of_flat_even o hr hdim h)

/-- A nonempty closed oriented smooth Riemannian surface with `χ_dR(M) ≤ 0` cannot have everywhere
strictly positive scalar curvature: there exists `x ∈ M` with `Scal(x) ≤ 0`. -/
theorem not_pos_scalarCurvature_surface_of_deRhamEulerChar_nonpos [Nonempty M] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * 1)
    (hχ : deRhamEulerChar I M ≤ 0) :
    ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≤ 0 := by
  by_contra h; push Not at h
  exact hχ.not_gt (deRhamEulerChar_pos_of_pos_scalarCurvature_surface o hdim h)

/-- A nonempty closed oriented smooth Riemannian surface with `0 ≤ χ_dR(M)` cannot have everywhere
strictly negative scalar curvature: there exists `x ∈ M` with `0 ≤ Scal(x)`. -/
theorem not_neg_scalarCurvature_surface_of_deRhamEulerChar_nonneg [Nonempty M] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * 1)
    (hχ : 0 ≤ deRhamEulerChar I M) :
    ∃ x : M, 0 ≤ (leviCivitaConnection I M).scalarCurvature x := by
  by_contra h; push Not at h
  exact hχ.not_gt (deRhamEulerChar_neg_of_neg_scalarCurvature_surface o hdim h)

/-- On a closed oriented smooth Riemannian surface with vanishing Euler characteristic
(`χ_dR(M) = 0`), the total scalar curvature vanishes. -/
theorem integral_scalarCurvature_eq_zero_of_deRhamEulerChar_eq_zero_surface
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * 1)
    (hχ : deRhamEulerChar I M = 0) :
    ∫ x, (leviCivitaConnection I M).scalarCurvature x ∂riemannianVolume I M = 0 := by
  rw [gaussBonnet_surface o hdim, hχ, Int.cast_zero, mul_zero]

/-- On a connected closed oriented smooth Riemannian surface with vanishing Euler characteristic
(`χ_dR(M) = 0`), the scalar curvature vanishes at some point `x ∈ M`. -/
theorem exists_scalarCurvature_eq_zero_of_deRhamEulerChar_eq_zero_surface [ConnectedSpace M]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * 1)
    (hχ : deRhamEulerChar I M = 0) :
    ∃ x : M, (leviCivitaConnection I M).scalarCurvature x = 0 := by
  obtain ⟨x₁, hx₁⟩ := not_pos_scalarCurvature_surface_of_deRhamEulerChar_nonpos o hdim hχ.le
  obtain ⟨x₂, hx₂⟩ := not_neg_scalarCurvature_surface_of_deRhamEulerChar_nonneg o hdim hχ.ge
  exact intermediate_value_univ x₁ x₂ (leviCivitaConnection I M).continuous_scalarCurvature
    ⟨hx₁, hx₂⟩

/-! ### 4. Hopf–Lefschetz Homotopy Fixed-Point Corollaries -/

/-- On a closed oriented smooth Riemannian manifold, the de Rham Lefschetz number of the identity
map equals the de Rham Euler characteristic. -/
theorem deRhamLefschetzNumber_id_eq_deRhamEulerChar_of_oriented_compact {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) :
    deRhamLefschetzNumber I (id : M → M) contMDiff_id = (deRhamEulerChar I M : ℝ) := by
  have _ := finiteDimensional_deRhamCohomology_of_oriented_compact o
  exact deRhamLefschetzNumber_id I

/-- On a closed oriented smooth Riemannian manifold, any smooth self-map smoothly homotopic to the
identity has de Rham Lefschetz number equal to the de Rham Euler characteristic. -/
theorem deRhamLefschetzNumber_eq_deRhamEulerChar_of_homotopic_id_of_oriented_compact {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) {f : M → M} (hf : ContMDiff I I ∞ f)
    {F : M × Set.Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (h₀ : ∀ x, F (x, 0) = f x) (h₁ : ∀ x, F (x, 1) = x) :
    deRhamLefschetzNumber I f hf = (deRhamEulerChar I M : ℝ) := by
  have _ := finiteDimensional_deRhamCohomology_of_oriented_compact o
  exact deRhamLefschetzNumber_eq_deRhamEulerChar_of_homotopic_id I hf hF h₀ h₁

/-- **Dimension-4 signature vs. `Â`-genus formula**: on any closed oriented smooth Riemannian
`4`-manifold, `σ(M) = -8 * ∫ Â dV`. -/
theorem harmonicSignatureIndex_eq_neg_eight_mul_aHatGenus_dim_four
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 4) (o : Manifold.Orientation I M (Fin 4)) :
    (harmonicSignatureIndex o (by decide : 2 + 2 = 4) : ℝ) =
      -8 * ∫ x, aHatDensity I M 1 hdim o x ∂riemannianVolume I M := by
  have hsig := hirzebruch_signature_dim_four hdim o
  simp_rw [aHatDensity_one I M hdim o]
  rw [integral_const_mul]; linarith

end HodgePoincareCurvatureCorollaries

section HopfLefschetzFixedPoint

/-- **Hopf–Lefschetz fixed-point theorem**: on any closed smooth manifold `M` with nonzero de Rham
Euler characteristic `χ_dR(M) ≠ 0`, every smooth self-map smoothly homotopic to the identity admits
at least one fixed point. -/
theorem exists_fixedPt_of_homotopic_id_of_deRhamEulerChar_ne_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M]
    {f : M → M} (hf : ContMDiff I I ∞ f)
    {F : M × Set.Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (h₀ : ∀ x, F (x, 0) = f x) (h₁ : ∀ x, F (x, 1) = x) (hχ : deRhamEulerChar I M ≠ 0) :
    ∃ x : M, f x = x := by
  by_contra h; push Not at h
  have hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1 := fun x ↦ absurd x.2 (h x.1)
  have _ := (atiyahBott_deRham_lefschetz_fixedPoint I f hf hnd).1
  have hL := deRhamLefschetzNumber_eq_deRhamEulerChar_of_homotopic_id I hf hF h₀ h₁
  have hzero := deRhamLefschetzNumber_eq_zero_of_no_fixedPt I f hf h
  exact hχ (Int.cast_eq_zero.1 (hL.symm.trans hzero))

end HopfLefschetzFixedPoint

/-! ### 5. Spin Dirac, Lichnerowicz, & Rochlin Divisibility Corollaries -/

private theorem finiteDimensional_ker_complex_of_real {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [Module ℂ U] [IsScalarTower ℝ ℂ U]
    [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    {L : U →ₗ[ℝ] V} {Lc : U →ₗ[ℂ] V} (hL : ∀ u, Lc u = L u)
    [FiniteDimensional ℝ (LinearMap.ker L)] :
    FiniteDimensional ℂ (LinearMap.ker Lc) := by
  let e : LinearMap.ker L ≃ₗ[ℝ] LinearMap.ker Lc :=
    { toFun := fun u ↦ ⟨u.1, LinearMap.mem_ker.2 (by rw [hL]; exact LinearMap.mem_ker.1 u.2)⟩
      invFun := fun u ↦ ⟨u.1, LinearMap.mem_ker.2 (by simpa [hL] using LinearMap.mem_ker.1 u.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional ℝ (LinearMap.ker Lc) := e.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

section SpinDiracRochlinCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}

/-- The positive chiral harmonic spinor space `ker Dpos` of an untwisted chiral Spin Dirac pair on
a closed oriented Riemannian `4(k + 1)`-manifold is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_ker_spinDirac_pos {k : ℕ}
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))} (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    FiniteDimensional ℂ (LinearMap.ker hD.toComplexLinearMapPos) := by
  have _ : FiniteDimensional ℝ Fpos := Module.Finite.trans ℂ Fpos
  have _ : FiniteDimensional ℝ Fneg := Module.Finite.trans ℂ Fneg
  have _ : FiniteDimensional ℝ (LinearMap.ker Dpos.1) :=
    elliptic_finiteDimensional_ker hD.isElliptic_pos
  exact finiteDimensional_ker_complex_of_real hD.toComplexLinearMapPos_def

/-- The negative chiral harmonic spinor space `ker Dneg` of an untwisted chiral Spin Dirac pair on
a closed oriented Riemannian `4(k + 1)`-manifold is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_ker_spinDirac_neg {k : ℕ}
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))} (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    FiniteDimensional ℂ (LinearMap.ker hD.toComplexLinearMapNeg) := by
  have _ : FiniteDimensional ℝ Fpos := Module.Finite.trans ℂ Fpos
  have _ : FiniteDimensional ℝ Fneg := Module.Finite.trans ℂ Fneg
  have _ : FiniteDimensional ℝ (LinearMap.ker Dneg.1) :=
    elliptic_finiteDimensional_ker hD.isElliptic_neg
  exact finiteDimensional_ker_complex_of_real hD.toComplexLinearMapNeg_def

/-- **Quaternionic Spin Dirac index parity**: on a closed oriented Riemannian `4(k + 1)`-manifold,
an untwisted chiral Spin Dirac pair intertwined by quaternionic structures `(Jpos, Jneg)` has even
complex chiral index. -/
theorem two_dvd_spinDiracIndex_of_quaternionic {k : ℕ}
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))} (hD : IsChiralSpinDiracPair o Dpos Dneg)
    {Jpos : Cₛ^∞⟮I; Fpos, Spos⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fpos, Spos⟯}
    {Jneg : Cₛ^∞⟮I; Fneg, Sneg⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ ψ, Dpos.1 (Jpos ψ) = Jneg (Dpos.1 ψ))
    (hneg : ∀ φ, Dneg.1 (Jneg φ) = Jpos (Dneg.1 φ)) :
    2 ∣ ((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ)) := by
  have _ := finiteDimensional_ker_spinDirac_pos hD
  have _ := finiteDimensional_ker_spinDirac_neg hD
  exact hD.two_dvd_complexIndex_of_quaternionic hJpos hJneg hpos hneg

/-- **Even integrality of the `Â`-genus**: on a closed oriented Riemannian `4(k + 1)`-manifold
admitting an untwisted chiral Spin Dirac pair intertwined by quaternionic structures,
`∫ Â dV ∈ 2ℤ`. -/
theorem exists_even_int_aHatGenus_of_spinDirac_quaternionic {k : ℕ}
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))} (hD : IsChiralSpinDiracPair o Dpos Dneg)
    {Jpos : Cₛ^∞⟮I; Fpos, Spos⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fpos, Spos⟯}
    {Jneg : Cₛ^∞⟮I; Fneg, Sneg⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ ψ, Dpos.1 (Jpos ψ) = Jneg (Dpos.1 ψ))
    (hneg : ∀ φ, Dneg.1 (Jneg φ) = Jpos (Dneg.1 φ)) :
    ∃ n : ℤ, ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M = 2 * (n : ℝ) := by
  obtain ⟨n, hn⟩ := two_dvd_spinDiracIndex_of_quaternionic hD hJpos hJneg hpos hneg
  refine ⟨n, ?_⟩
  rw [← atiyahSinger_spin_dirac_index hdim hD, hn]; push_cast; ring

/-- **Rochlin divisibility of the Hirzebruch `L`-genus integral**: on a closed oriented Riemannian
`4`-manifold admitting a quaternionic untwisted chiral Spin Dirac pair, `∫ L dV ∈ 16ℤ`. -/
theorem exists_sixteen_mul_int_integral_hirzebruchLDensity_dim_four
    (hdim : Module.finrank ℝ E = 4) {o : Manifold.Orientation I M (Fin 4)}
    (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg)
    {Jpos : Cₛ^∞⟮I; Fpos, Spos⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fpos, Spos⟯}
    {Jneg : Cₛ^∞⟮I; Fneg, Sneg⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ ψ, Dpos.1 (Jpos ψ) = Jneg (Dpos.1 ψ))
    (hneg : ∀ φ, Dneg.1 (Jneg φ) = Jpos (Dneg.1 φ)) :
    ∃ n : ℤ, ∫ x, hirzebruchLDensity I M 1 hdim o x ∂riemannianVolume I M = 16 * (n : ℝ) := by
  obtain ⟨n, hn⟩ :=
    sixteen_dvd_harmonicSignatureIndex_of_spinDirac_quaternionic_dim_four hD hJpos hJneg hpos hneg
  refine ⟨n, ?_⟩
  have hsig := hirzebruch_signature_dim_four hdim o
  rw [hn] at hsig; push_cast at hsig
  simp_rw [hirzebruchLDensity_one I M hdim o]
  rw [integral_const_mul, ← hsig]

/-- **Spin `24`-divisibility of the first Pontryagin number**: on a closed oriented Riemannian
`4`-manifold admitting an untwisted chiral Spin Dirac pair, `∫ p₁ dV ∈ 24ℤ`. -/
theorem exists_twenty_four_mul_int_integral_firstPontryagin_of_spinDirac_dim_four
    (hdim : Module.finrank ℝ E = 4) {o : Manifold.Orientation I M (Fin 4)}
    (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg) :
    ∃ n : ℤ, ∫ x, firstPontryaginDensity I M hdim o x ∂riemannianVolume I M = 24 * (n : ℝ) := by
  obtain ⟨n, hn⟩ := eight_dvd_harmonicSignatureIndex_of_spinDirac_dim_four hD
  refine ⟨n, ?_⟩
  have hsig := hirzebruch_signature_dim_four hdim o
  rw [hn] at hsig; push_cast at hsig; linarith

/-- **Quaternionic Spin `48`-divisibility of the first Pontryagin number**: on a closed oriented
Riemannian `4`-manifold admitting a quaternionic untwisted chiral Spin Dirac pair,
`∫ p₁ dV ∈ 48ℤ`. -/
theorem exists_forty_eight_mul_int_firstPontryagin_of_spinDirac_quaternionic_dim_four
    (hdim : Module.finrank ℝ E = 4) {o : Manifold.Orientation I M (Fin 4)}
    (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg)
    {Jpos : Cₛ^∞⟮I; Fpos, Spos⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fpos, Spos⟯}
    {Jneg : Cₛ^∞⟮I; Fneg, Sneg⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ ψ, Dpos.1 (Jpos ψ) = Jneg (Dpos.1 ψ))
    (hneg : ∀ φ, Dneg.1 (Jneg φ) = Jpos (Dneg.1 φ)) :
    ∃ n : ℤ, ∫ x, firstPontryaginDensity I M hdim o x ∂riemannianVolume I M = 48 * (n : ℝ) := by
  obtain ⟨n, hn⟩ :=
    sixteen_dvd_harmonicSignatureIndex_of_spinDirac_quaternionic_dim_four hD hJpos hJneg hpos hneg
  refine ⟨n, ?_⟩
  have hsig := hirzebruch_signature_dim_four hdim o
  rw [hn] at hsig; push_cast at hsig; linarith

/-- **Lichnerowicz positive-scalar-curvature obstruction**: a closed oriented Riemannian
`4(k + 1)`-manifold with nonzero `Â`-genus admitting an untwisted chiral Spin Dirac pair cannot
have everywhere strictly positive scalar curvature. -/
theorem not_pos_scalarCurvature_of_aHatGenus_ne_zero {k : ℕ}
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))} (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (hne : ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M ≠ 0) :
    ¬ ∀ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x :=
  fun hpsc ↦ hne (aHatGenus_eq_zero_of_pos_scalarCurvature hdim hD hpsc)

/-- **Pointwise Lichnerowicz obstruction**: a closed oriented Riemannian `4(k + 1)`-manifold with
nonzero `Â`-genus admitting an untwisted chiral Spin Dirac pair has some point `x ∈ M` with
`Scal(x) ≤ 0`. -/
theorem exists_scalarCurvature_nonpos_of_aHatGenus_ne_zero {k : ℕ}
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))} (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (hne : ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M ≠ 0) :
    ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≤ 0 := by
  by_contra h; push Not at h
  exact not_pos_scalarCurvature_of_aHatGenus_ne_zero hdim hD hne h

/-- **Dimension-4 signature obstruction to positive scalar curvature**: a closed oriented
Riemannian `4`-manifold with nonzero signature admitting an untwisted chiral Spin Dirac pair cannot
have everywhere strictly positive scalar curvature. -/
theorem not_pos_scalarCurvature_of_harmonicSignatureIndex_ne_zero_dim_four
    {o : Manifold.Orientation I M (Fin 4)} (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg)
    (hsig : harmonicSignatureIndex o (by decide : 2 + 2 = 4) ≠ 0) :
    ¬ ∀ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x := by
  intro hpsc
  have hdim : Module.finrank ℝ E = 4 := by simpa using o.card_eq.symm
  have h0 : (harmonicSignatureIndex o (by decide : 2 + 2 = 4) : ℝ) = 0 := by
    rw [harmonicSignatureIndex_eq_neg_eight_mul_aHatGenus_dim_four hdim o,
      aHatGenus_eq_zero_of_pos_scalarCurvature (k := 0) hdim hD hpsc, mul_zero]
  exact hsig (Int.cast_eq_zero.1 h0)

/-- **Pointwise dimension-4 signature obstruction**: a closed oriented Riemannian `4`-manifold with
nonzero signature admitting an untwisted chiral Spin Dirac pair has some point `x ∈ M` with
`Scal(x) ≤ 0`. -/
theorem exists_scalarCurvature_nonpos_of_harmonicSignatureIndex_ne_zero_dim_four
    {o : Manifold.Orientation I M (Fin 4)} (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg)
    (hsig : harmonicSignatureIndex o (by decide : 2 + 2 = 4) ≠ 0) :
    ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≤ 0 := by
  by_contra h; push Not at h
  exact not_pos_scalarCurvature_of_harmonicSignatureIndex_ne_zero_dim_four hD hsig h

end SpinDiracRochlinCorollaries

end PaperLib.Geometry.IndexTheory
