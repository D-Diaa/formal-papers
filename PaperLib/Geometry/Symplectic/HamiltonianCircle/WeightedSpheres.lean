/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Geometry.HamiltonianCircle.IsolatedLocalization
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Sphere

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import TauCeti.Geometry.Symplectic.Darboux.Basis

/-!
# Weighted Hamiltonian Circle Actions on Two-Spheres and Their Symplectic Products

Constructs genuine closed symplectic Hamiltonian `Circle`-manifolds under standard Lean axioms,
supplying concrete non-vacuous geometric witnesses for isolated fixed points, equivariant Darboux
weights, Morse perfection, index-increasing moment maps, and non-index-increasing moment maps:

1. **Weighted two-sphere `(WeightedSphere a, weightedSphereForm a, weightedSphereMomentMap a)`**:
   the unit two-sphere $S^2 \subset \mathbb{R}^3$ equipped with its symplectic area form
   $\omega_{S^2}(v, w) = x \cdot (v \times w)$ and the weight-$a$ rotation around the $e_3$-axis
   $g \cdot (x_0, x_1, x_2) = (\mathrm{Re}(g^a) x_0 - \mathrm{Im}(g^a) x_1,
   \mathrm{Im}(g^a) x_0 + \mathrm{Re}(g^a) x_1, x_2)$. Its Hamiltonian circle moment map is
   $H_a(x) = -2\pi a x_2$. For $a \ne 0$, the fixed-point locus is the discrete pair
   $\{N, S\}$ of north and south poles, with isotropy weights $+a$ at $N$ and $-a$ at $S$; when
   $a > 0$, their Morse indices are $0$ and $2$ with $H_a(N) = -2\pi a < 2\pi a = H_a(S)$.
2. **Product equivariant Darboux weights and Morse indices**:
   for any two smooth symplectic `Circle`-manifolds `(M₁, σ₁)` and `(M₂, σ₂)`, an equivariant
   Darboux basis on `M₁` with weights `w₁` and one on `M₂` with weights `w₂` combine into an
   equivariant Darboux basis on `M₁ × M₂` with concatenated weights, so the Morse index of the
   product moment map $\mu_1 + \mu_2$ is additive at every fixed point $(p, q)$.
3. **Index-increasing symplectic $4$-manifold `WeightedSphere a × WeightedSphere b` (`0 < a`,
   `0 < b`)**:
   a closed symplectic $4$-manifold with $4$ isolated fixed points $(N, N), (N, S), (S, N), (S, S)$
   having Morse indices $(0, 2, 2, 4)$, moment values
   $(-2\pi(a + b), 2\pi(b - a), 2\pi(a - b), 2\pi(a + b))$, index-increasing moment map, and
   non-constant unimodal even Betti numbers $(b_0, b_2, b_4) = (1, 2, 1)$ computed using only
   standard Lean axioms via Morse perfection.
4. **Non-index-increasing symplectic $6$-manifold
   `(WeightedSphere a × WeightedSphere b) × WeightedSphere c` (`0 < a`, `0 < b`, `a + b < c`)**:
   a closed symplectic $6$-manifold with $8$ isolated fixed points whose moment map fails the
   index-increasing condition at $((N, N), S)$ (index $2$, moment $2\pi(c - a - b)$) versus
   $((S, S), N)$ (index $4$, moment $-2\pi(c - a - b)$).

## Main declarations

- `PaperLib.Geometry.Symplectic.HamiltonianCircle.WeightedSphere`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.ambientRot`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.ambientRot_zero`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.ambientRot_one`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.ambientRot_two`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.ambientRot_one_left`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.ambientRot_mul`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.norm_ambientRot_eq`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereForm`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereForm_eq_sphereAreaForm`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.eval₂_weightedSphereForm`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.isSymplectic_weightedSphereForm`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereMomentMap`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.isCircleMomentMap_weightedSphereMomentMap`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereNorth`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereSouth`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.fixedPoints_weightedSphere_eq`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.discreteTopology_fixedPoints_weightedSphere`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.manifoldMorseIndex_weightedSphereNorth`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.manifoldMorseIndex_weightedSphereSouth`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereMomentMap_indexIncreasing`.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.isEquivariantDarbouxWeights_prod`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.manifoldMorseIndex_circleMomentMap_prod`.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereProdForm`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereProdForm_eq`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.isSymplectic_weightedSphereProdForm`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereProdMomentMap`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.isCircleMomentMap_weightedSphereProdMomentMap`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.discreteTopology_fixedPoints_weightedSphereProd`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.weightedSphereProdMomentMap_indexIncreasing`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.bettiNumber_weightedSphereProd_zero`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.bettiNumber_weightedSphereProd_two`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.bettiNumber_weightedSphereProd_four`.
- Triple-sphere non-index-increasing witness: in `PaperLib.Geometry.Symplectic.HamiltonianCircle`,
  `weightedSphereTripleForm`, `weightedSphereTripleForm_eq`,
  `isSymplectic_weightedSphereTripleForm`, `weightedSphereTripleMomentMap`,
  `isCircleMomentMap_weightedSphereTripleMomentMap`,
  `discreteTopology_fixedPoints_weightedSphereTriple`, and
  `not_weightedSphereTripleMomentMap_indexIncreasing`.

## References

- M. F. Atiyah and R. Bott (1984), *The moment map and equivariant cohomology*, Topology **23**,
  1–28, DOI `10.1016/0040-9383(84)90021-1`.
- M. Audin (2004), *Torus Actions on Symplectic Manifolds*, Birkhäuser, Basel,
  DOI `10.1007/978-3-0348-7960-6`.
- A. Cannas da Silva (2008), *Lectures on Symplectic Geometry*, Springer-Verlag, Berlin,
  DOI `10.1007/978-3-540-45330-7`.
- D. McDuff and D. Salamon (2017), *Introduction to Symplectic Topology*, Oxford University Press,
  DOI `10.1093/oso/9780198794899.001.0001`.
-/

public section

noncomputable section

open Function Manifold Matrix Metric Module Set Topology WithLp
open TauCeti
open scoped ContDiff EuclideanSpace Manifold Topology

namespace PaperLib.Geometry.Symplectic.HamiltonianCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Weighted Hamiltonian Circle Action on the Unit Two-Sphere -/

section WeightedSphereSection

/-- Local abbreviation for Euclidean three-space $\mathbb{R}^3$. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit two-sphere $S^2 \subset \mathbb{R}^3$, tagged by an integer weight `a : ℤ` so that
different weighted `Circle`-actions can coexist and form symplectic products cleanly. -/
@[expose] def WeightedSphere (_ : ℤ) : Type := Metric.sphere (0 : ℝ³) 1

/-- Canonical identification of `WeightedSphere a` with the unit sphere `Metric.sphere (0 : ℝ³) 1`.
-/
abbrev WeightedSphere.toSphere {a : ℤ} (x : WeightedSphere a) : Metric.sphere (0 : ℝ³) 1 := x

instance instTopologicalSpaceWeightedSphere (a : ℤ) : TopologicalSpace (WeightedSphere a) :=
  inferInstanceAs (TopologicalSpace (Metric.sphere (0 : ℝ³) 1))

instance instCompactSpaceWeightedSphere (a : ℤ) : CompactSpace (WeightedSphere a) :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : ℝ³) 1))

instance instT2SpaceWeightedSphere (a : ℤ) : T2Space (WeightedSphere a) :=
  inferInstanceAs (T2Space (Metric.sphere (0 : ℝ³) 1))

instance instChartedSpaceWeightedSphere (a : ℤ) :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (WeightedSphere a) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Metric.sphere (0 : ℝ³) 1))

instance instIsManifoldWeightedSphere (a : ℤ) : IsManifold (𝓡 2) ∞ (WeightedSphere a) :=
  inferInstanceAs (IsManifold (𝓡 2) ∞ (Metric.sphere (0 : ℝ³) 1))

/-- Ambient Euclidean rotation of `ℝ³` around the $e_3$-axis by `z : ℂ`:
`(x₀, x₁, x₂) ↦ (z.re * x₀ - z.im * x₁, z.im * x₀ + z.re * x₁, x₂)`. -/
def ambientRot (z : ℂ) (v : ℝ³) : ℝ³ :=
  toLp 2 ![z.re * v 0 - z.im * v 1, z.im * v 0 + z.re * v 1, v 2]

/-- Zeroth coordinate of the ambient rotation `ambientRot z v`. -/
@[simp]
theorem ambientRot_zero (z : ℂ) (v : ℝ³) :
    ambientRot z v 0 = z.re * v 0 - z.im * v 1 := by rfl

/-- First coordinate of the ambient rotation `ambientRot z v`. -/
@[simp]
theorem ambientRot_one (z : ℂ) (v : ℝ³) :
    ambientRot z v 1 = z.im * v 0 + z.re * v 1 := by rfl

/-- Vertical (second) coordinate of the ambient rotation `ambientRot z v`. -/
@[simp]
theorem ambientRot_two (z : ℂ) (v : ℝ³) :
    ambientRot z v 2 = v 2 := by rfl

/-- Ambient rotation by `1 : ℂ` acts as the identity on `ℝ³`. -/
theorem ambientRot_one_left (v : ℝ³) : ambientRot 1 v = v := by
  ext i; fin_cases i <;> simp

/-- Multiplicativity of `ambientRot`: `ambientRot (z * w) v = ambientRot z (ambientRot w v)`. -/
theorem ambientRot_mul (z w : ℂ) (v : ℝ³) :
    ambientRot (z * w) v = ambientRot z (ambientRot w v) := by
  ext i; fin_cases i <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Ambient rotation by a unit complex number `g : Circle` preserves the Euclidean norm on `ℝ³`. -/
theorem norm_ambientRot_eq (g : Circle) (v : ℝ³) :
    ‖ambientRot (g : ℂ) v‖ = ‖v‖ := by
  have hg : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
    have hnorm : Complex.normSq (g : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simpa [Complex.normSq_apply, sq] using hnorm
  have hsq : ‖ambientRot (g : ℂ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      ambientRot_zero, ambientRot_one, ambientRot_two]
    calc ((g : ℂ).re * v 0 - (g : ℂ).im * v 1) ^ 2 +
          ((g : ℂ).im * v 0 + (g : ℂ).re * v 1) ^ 2 + v 2 ^ 2
        = ((g : ℂ).re ^ 2 + (g : ℂ).im ^ 2) * (v 0 ^ 2 + v 1 ^ 2) + v 2 ^ 2 := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by rw [hg, one_mul]
  nlinarith [norm_nonneg (ambientRot (g : ℂ) v), norm_nonneg v]

/-- The ambient linear map `ambientRot z : ℝ³ →L[ℝ] ℝ³`. -/
private def ambientRotCLM (z : ℂ) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := ambientRot z
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [ambientRot] <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp [ambientRot] <;> ring }

@[simp]
private lemma ambientRotCLM_apply (z : ℂ) (v : ℝ³) :
    ambientRotCLM z v = ambientRot z v := rfl

/-- Smoothness of `(z, v) ↦ ambientRot z v` on `ℂ × ℝ³`. -/
private lemma contDiff_ambientRot :
    ContDiff ℝ ∞ (fun p : ℂ × ℝ³ ↦ ambientRot p.1 p.2) := by
  have hpi : ContDiff ℝ ∞
      (fun p : ℂ × ℝ³ ↦ (![p.1.re * p.2 0 - p.1.im * p.2 1,
        p.1.im * p.2 0 + p.1.re * p.2 1, p.2 2] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun p : ℂ × ℝ³ ↦ p.1.re * p.2 0 - p.1.im * p.2 1)
      exact ((Complex.reCLM.contDiff.comp contDiff_fst).mul
        ((EuclideanSpace.proj (0 : Fin 3)).contDiff.comp contDiff_snd)).sub
        ((Complex.imCLM.contDiff.comp contDiff_fst).mul
          ((EuclideanSpace.proj (1 : Fin 3)).contDiff.comp contDiff_snd))
    · change ContDiff ℝ ∞ (fun p : ℂ × ℝ³ ↦ p.1.im * p.2 0 + p.1.re * p.2 1)
      exact ((Complex.imCLM.contDiff.comp contDiff_fst).mul
        ((EuclideanSpace.proj (0 : Fin 3)).contDiff.comp contDiff_snd)).add
        ((Complex.reCLM.contDiff.comp contDiff_fst).mul
          ((EuclideanSpace.proj (1 : Fin 3)).contDiff.comp contDiff_snd))
    · change ContDiff ℝ ∞ (fun p : ℂ × ℝ³ ↦ p.2 2)
      exact ((EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff).comp contDiff_snd
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi

/-- Smoothness of `g ↦ g ^ a` on `Circle` for any `a : ℤ`. -/
private lemma contMDiff_circle_zpow (a : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun g : Circle ↦ g ^ a) := by
  have hnat : ∀ n : ℕ, ContMDiff (𝓡 1) (𝓡 1) ∞ (fun g : Circle ↦ g ^ n) := by
    intro n
    induction n with
    | zero => simpa using (contMDiff_const (c := (1 : Circle)))
    | succ k ih =>
      have hmul : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun g : Circle ↦ g ^ k * g) :=
        ih.mul contMDiff_id
      simpa only [pow_succ] using hmul
  rcases a with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
  · simpa only [zpow_negSucc] using (hnat (n + 1)).inv

/-- Weight-`a` `Circle`-action on `WeightedSphere a` by rotation around the $e_3$-axis. -/
instance instMulActionWeightedSphere (a : ℤ) : MulAction Circle (WeightedSphere a) where
  smul g x := ⟨ambientRot ((g ^ a : Circle) : ℂ) x.1, by
    rw [mem_sphere_zero_iff_norm, norm_ambientRot_eq, ← mem_sphere_zero_iff_norm]
    exact x.2⟩
  one_smul x := Subtype.ext (by
    change ambientRot (((1 : Circle) ^ a : Circle) : ℂ) x.1 = x.1
    rw [_root_.one_zpow, Circle.coe_one, ambientRot_one_left])
  mul_smul g h x := Subtype.ext (by
    change ambientRot ((((g * h) ^ a : Circle) : ℂ)) x.1 =
      ambientRot ((g ^ a : Circle) : ℂ) (ambientRot ((h ^ a : Circle) : ℂ) x.1)
    rw [mul_zpow, Circle.coe_mul, ambientRot_mul])

@[simp]
theorem weightedSphere_smul_coe (a : ℤ) (g : Circle) (x : WeightedSphere a) :
    ((g • x : WeightedSphere a).1 : ℝ³) = ambientRot ((g ^ a : Circle) : ℂ) x.1 := rfl

/-- Joint smoothness ($C^\infty$) of the weight-`a` `Circle`-action on `WeightedSphere a`. -/
instance instContMDiffSMulWeightedSphere (a : ℤ) :
    ContMDiffSMul (𝓡 1) (𝓡 2) ∞ Circle (WeightedSphere a) where
  contMDiff_smul := by
    have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    refine ContMDiff.codRestrict_sphere ?_ _
    have h1 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun p : Circle × WeightedSphere a ↦ ((p.1 ^ a : Circle) : ℂ)) :=
      (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp
        ((contMDiff_circle_zpow a).comp contMDiff_fst)
    have h2 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ³) ∞
        (fun p : Circle × WeightedSphere a ↦ (p.2.1 : ℝ³)) :=
      (contMDiff_coe_sphere (n := 2) (E := ℝ³)).comp contMDiff_snd
    exact contDiff_ambientRot.contMDiff.comp (h1.prodMk_space h2)

/-- The symplectic area form $\omega_{S^2}(v, w) = x \cdot (v \times w)$ on `WeightedSphere a`. -/
def weightedSphereForm (a : ℤ) : SmoothTwoForm (𝓡 2) (WeightedSphere a) :=
  sphereAreaForm

/-- Identification of `weightedSphereForm a` with the standard unit-sphere area form
`TauCeti.sphereAreaForm` on `WeightedSphere a`. -/
theorem weightedSphereForm_eq_sphereAreaForm (a : ℤ) :
    weightedSphereForm a = sphereAreaForm := by rfl

/-- `weightedSphereForm a` is a smooth symplectic two-form on `WeightedSphere a`. -/
theorem isSymplectic_weightedSphereForm (a : ℤ) : (weightedSphereForm a).IsSymplectic :=
  isSymplectic_sphereAreaForm

/-- The Hamiltonian circle moment map $H_a(x) = -2\pi a x_2$ on `WeightedSphere a` (in the
integral-generator normalization). -/
def weightedSphereMomentMap (a : ℤ) (x : WeightedSphere a) : ℝ :=
  -(2 * Real.pi * (a : ℝ)) * (x.1 : ℝ³) 2

@[simp, grind =]
theorem weightedSphereMomentMap_apply (a : ℤ) (x : WeightedSphere a) :
    weightedSphereMomentMap a x = -(2 * Real.pi * (a : ℝ)) * (x.1 : ℝ³) 2 := by rfl

/-- The north pole $N = (0, 0, 1) \in S^2$. -/
def weightedSphereNorth (a : ℤ) : WeightedSphere a :=
  ⟨toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖toLp 2 (![0, 0, 1] : Fin 3 → ℝ)‖ ^ 2 = 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [norm_nonneg (toLp 2 (![0, 0, 1] : Fin 3 → ℝ))]⟩

/-- The south pole $S = (0, 0, -1) \in S^2$. -/
def weightedSphereSouth (a : ℤ) : WeightedSphere a :=
  ⟨toLp 2 ![0, 0, -1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖toLp 2 (![0, 0, -1] : Fin 3 → ℝ)‖ ^ 2 = 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [norm_nonneg (toLp 2 (![0, 0, -1] : Fin 3 → ℝ))]⟩

instance instNonemptyWeightedSphere (a : ℤ) : Nonempty (WeightedSphere a) :=
  ⟨weightedSphereNorth a⟩

instance instConnectedSpaceWeightedSphere (a : ℤ) : ConnectedSpace (WeightedSphere a) := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact isConnected_iff_connectedSpace.mp <| isConnected_sphere
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one

@[simp]
theorem weightedSphereNorth_coe (a : ℤ) :
    (weightedSphereNorth a).1 = toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by rfl

@[simp]
theorem weightedSphereSouth_coe (a : ℤ) :
    (weightedSphereSouth a).1 = toLp 2 (![0, 0, -1] : Fin 3 → ℝ) := by rfl

theorem weightedSphereNorth_ne_south (a : ℤ) :
    weightedSphereNorth a ≠ weightedSphereSouth a := by
  intro h
  have h2 : ((weightedSphereNorth a).1 : ℝ³) 2 = ((weightedSphereSouth a).1 : ℝ³) 2 :=
    congrArg (fun x : WeightedSphere a ↦ (x.1 : ℝ³) 2) h
  norm_num [weightedSphereNorth, weightedSphereSouth] at h2

theorem weightedSphereMomentMap_north (a : ℤ) :
    weightedSphereMomentMap a (weightedSphereNorth a) = -(2 * Real.pi * (a : ℝ)) := by
  simp [weightedSphereMomentMap, weightedSphereNorth]

theorem weightedSphereMomentMap_south (a : ℤ) :
    weightedSphereMomentMap a (weightedSphereSouth a) = 2 * Real.pi * (a : ℝ) := by
  simp [weightedSphereMomentMap, weightedSphereSouth]

/-- Ambient velocity of the integral fundamental vector field on `WeightedSphere a`:
$d\iota_x(X_{\mathbb{Z}}(x)) = (0, 0, 2\pi a) \times x$. -/
private theorem mvfderiv_coe_circleIntegralVectorField_weightedSphere (a : ℤ)
    (x : WeightedSphere a) :
    mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x
        (circleIntegralVectorField (𝓡 2) (WeightedSphere a) x) =
      toLp 2 (![0, 0, 2 * Real.pi * (a : ℝ)] ⨯₃ ofLp (x.1 : ℝ³)) := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  have : ContMDiffSMul (𝓡 1) (𝓡 2) 1 Circle (WeightedSphere a) :=
    ContMDiffSMul.of_le (M := WeightedSphere a) ENat.LEInfty.out
  let γ : ℝ → WeightedSphere a :=
    fun t ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleIntegralGenerator) • x
  have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (circleIntegralVectorField (𝓡 2) (WeightedSphere a) x)) := by
    have h0 := isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := 𝓡 2)
      circleIntegralGenerator x 0
    have hpt : mulInvariantExp (I := 𝓡 1) ((0 : ℝ) • circleIntegralGenerator) • x = x := by
      simp [zero_smul, mulInvariantExp_zero, one_smul]
    change HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (circleIntegralVectorField (𝓡 2) (WeightedSphere a) (γ 0))) at h0
    have hγ0 : γ 0 = x := hpt
    rwa [hγ0] at h0
  have hcomp : HasFDerivAt (fun t : ℝ ↦ ((γ t).1 : ℝ³))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (circleIntegralVectorField (𝓡 2) (WeightedSphere a) x))) 0 := by
    have hι : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ³) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) (γ 0)
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) (γ 0)) :=
      ((contMDiff_coe_sphere (n := 2) (E := ℝ³) (m := ∞)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hc := hι.comp 0 hcurve
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0] at hc
    exact hc.hasFDerivAt
  have hγ_coe : (fun t : ℝ ↦ ((γ t).1 : ℝ³)) =
      fun t : ℝ ↦ ambientRot (Complex.exp ((2 * Real.pi * (a : ℝ) * t : ℝ) * Complex.I)) x.1 := by
    funext t
    rw [show ((γ t).1 : ℝ³) =
      ambientRot (((mulInvariantExp (I := 𝓡 1) (t • circleIntegralGenerator)) ^ a : Circle) : ℂ)
        x.1 from rfl]
    rw [mulInvariantExp_circleIntegralGenerator, ← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    change Complex.exp (((a : ℝ) * (2 * Real.pi * t) : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (a : ℝ) * t : ℝ) * Complex.I)
    congr 1
    push_cast
    ring
  have hderiv_coord : HasFDerivAt
      (fun t : ℝ ↦ ambientRot (Complex.exp ((2 * Real.pi * (a : ℝ) * t : ℝ) * Complex.I)) x.1)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (![0, 0, 2 * Real.pi * (a : ℝ)] ⨯₃ ofLp (x.1 : ℝ³)))) 0 := by
    let freq : ℝ := 2 * Real.pi * (a : ℝ)
    have hre : HasDerivAt (fun t : ℝ ↦ Real.cos (freq * t)) 0 0 := by
      have h : HasDerivAt (fun t : ℝ ↦ Real.cos (freq * t)) (-Real.sin (freq * 0) * (freq * 1))
          0 :=
        (Real.hasDerivAt_cos (freq * 0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul freq)
      simpa using h
    have him : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t)) freq 0 := by
      have h : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t)) (Real.cos (freq * 0) * (freq * 1))
          0 :=
        (Real.hasDerivAt_sin (freq * 0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul freq)
      simpa using h
    have hfun : (fun t : ℝ ↦ ambientRot (Complex.exp ((freq * t : ℝ) * Complex.I)) x.1) =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
          fun t : ℝ ↦ ![Real.cos (freq * t) * x.1 0 - Real.sin (freq * t) * x.1 1,
            Real.sin (freq * t) * x.1 0 + Real.cos (freq * t) * x.1 1, x.1 2] := by
      funext t
      ext i
      have hexp : Complex.exp ((freq * t : ℝ) * Complex.I) =
          Complex.cos (freq * t : ℝ) + Complex.sin (freq * t : ℝ) * Complex.I :=
        Complex.exp_mul_I _
      have hexp_re : (Complex.exp ((freq * t : ℝ) * Complex.I)).re = Real.cos (freq * t) := by
        rw [hexp, Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
      have hexp_im : (Complex.exp ((freq * t : ℝ) * Complex.I)).im = Real.sin (freq * t) := by
        rw [hexp, Complex.add_im, Complex.mul_I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_im, Complex.ofReal_re, zero_add]
      fin_cases i
      · change (Complex.exp ((freq * t : ℝ) * Complex.I)).re * x.1 0 -
            (Complex.exp ((freq * t : ℝ) * Complex.I)).im * x.1 1 =
          Real.cos (freq * t) * x.1 0 - Real.sin (freq * t) * x.1 1
        rw [hexp_re, hexp_im]
      · change (Complex.exp ((freq * t : ℝ) * Complex.I)).im * x.1 0 +
            (Complex.exp ((freq * t : ℝ) * Complex.I)).re * x.1 1 =
          Real.sin (freq * t) * x.1 0 + Real.cos (freq * t) * x.1 1
        rw [hexp_re, hexp_im]
      · rfl
    rw [hfun]
    have hpi : HasDerivAt
        (fun t : ℝ ↦ (![Real.cos (freq * t) * x.1 0 - Real.sin (freq * t) * x.1 1,
          Real.sin (freq * t) * x.1 0 + Real.cos (freq * t) * x.1 1, x.1 2] : Fin 3 → ℝ))
        (![0, 0, freq] ⨯₃ ofLp (x.1 : ℝ³)) 0 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · have h0 : HasDerivAt (fun t : ℝ ↦ Real.cos (freq * t) * x.1 0 - Real.sin (freq * t) * x.1 1)
            (0 * x.1 0 - freq * x.1 1) 0 := (hre.mul_const (x.1 0)).sub (him.mul_const (x.1 1))
        have hval : (![0, 0, freq] ⨯₃ ofLp (x.1 : ℝ³)) 0 = 0 * x.1 0 - freq * x.1 1 := by
          simp [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one]
        change HasDerivAt (fun t : ℝ ↦ Real.cos (freq * t) * x.1 0 - Real.sin (freq * t) * x.1 1)
          ((![0, 0, freq] ⨯₃ ofLp (x.1 : ℝ³)) 0) 0
        rwa [hval]
      · have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t) * x.1 0 + Real.cos (freq * t) * x.1 1)
            (freq * x.1 0 + 0 * x.1 1) 0 := (him.mul_const (x.1 0)).add (hre.mul_const (x.1 1))
        have hval : (![0, 0, freq] ⨯₃ ofLp (x.1 : ℝ³)) 1 = freq * x.1 0 + 0 * x.1 1 := by
          simp [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one]
        change HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t) * x.1 0 + Real.cos (freq * t) * x.1 1)
          ((![0, 0, freq] ⨯₃ ofLp (x.1 : ℝ³)) 1) 0
        rwa [hval]
      · have hval : (![0, 0, freq] ⨯₃ ofLp (x.1 : ℝ³)) 2 = 0 := by
          simp [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one]
        change HasDerivAt (fun _ : ℝ ↦ x.1 2) ((![0, 0, freq] ⨯₃ ofLp (x.1 : ℝ³)) 2) 0
        rw [hval]
        exact hasDerivAt_const (0 : ℝ) (x.1 2)
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi.hasFDerivAt
  rw [hγ_coe] at hcomp
  rw [mvfderiv_apply_eq_mfderiv_apply]
  ext i
  have h1 := ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp 0 hcomp).hasDerivAt
  have h2 := ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp 0 hderiv_coord).hasDerivAt
  have hu := h1.unique h2
  have hlhs :
      ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp
        ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (circleIntegralVectorField (𝓡 2) (WeightedSphere a) x)))) 1 =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x
        (circleIntegralVectorField (𝓡 2) (WeightedSphere a) x)).ofLp i := by
    change (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ)
        ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x)
          (((1 : ℝ →L[ℝ] ℝ) 1) • circleIntegralVectorField (𝓡 2) (WeightedSphere a) x)) = _
    rw [one_apply_eq_self, one_smul]; rfl
  have hrhs :
      ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (![0, 0, 2 * Real.pi * (a : ℝ)] ⨯₃ ofLp (x.1 : ℝ³))))) 1 =
      (![0, 0, 2 * Real.pi * (a : ℝ)] ⨯₃ ofLp (x.1 : ℝ³)) i := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply]
    rfl
  exact hlhs.symm.trans (hu.trans hrhs)

/-- `weightedSphereMomentMap a` ($H_a(x) = -2\pi a x_2$) is a Hamiltonian circle moment map for
`weightedSphereForm a` on `WeightedSphere a`. -/
theorem isCircleMomentMap_weightedSphereMomentMap (a : ℤ) :
    IsCircleMomentMap (𝓡 2) (weightedSphereForm a) (weightedSphereMomentMap a) where
  contMDiff := by
    have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
    have hproj : ContDiff ℝ ∞ (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact contMDiff_const.mul (hproj.contMDiff.comp (contMDiff_coe_sphere (n := 2) (E := ℝ³)))
  isHamiltonianVectorField_neg := by
    have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
    let ξ : Fin 3 → ℝ := ![0, 0, 2 * Real.pi * (a : ℝ)]
    have hneg : -(weightedSphereMomentMap a) =
        fun x : WeightedSphere a ↦ ofLp (x.1 : ℝ³) ⬝ᵥ ξ := by
      funext x
      simp only [Pi.neg_apply, weightedSphereMomentMap, ξ, Fin.sum_univ_three, dotProduct,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add]
      ring
    rw [hneg, (isSymplectic_weightedSphereForm a).isNondegenerate.isHamiltonianVectorField_iff_eq]
    funext x
    apply injective_mvfderiv_subtypeVal_sphere (n := 2) x.toSphere
    have h1 := mvfderiv_coe_circleIntegralVectorField_weightedSphere a x
    have h2 := mvfderiv_hamiltonianVectorField_sphereAreaForm ξ x.toSphere
    exact h1.trans h2.symm

/-- For any nonzero weight `a ≠ 0`, the fixed points of `WeightedSphere a` are precisely the north
and south poles `{weightedSphereNorth a, weightedSphereSouth a}`. -/
theorem fixedPoints_weightedSphere_eq {a : ℤ} (ha : a ≠ 0) :
    MulAction.fixedPoints Circle (WeightedSphere a) =
      {weightedSphereNorth a, weightedSphereSouth a} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hvf : circleIntegralVectorField (𝓡 2) (WeightedSphere a) x = 0 :=
      circleIntegralVectorField_eq_zero_of_mem_fixedPoints (𝓡 2) hx
    have hcross : toLp 2 (![0, 0, 2 * Real.pi * (a : ℝ)] ⨯₃ ofLp (x.1 : ℝ³)) = 0 := by
      rw [← mvfderiv_coe_circleIntegralVectorField_weightedSphere a x, hvf, map_zero]
    have h0 : -(2 * Real.pi * (a : ℝ)) * (x.1 : ℝ³) 1 = 0 := by
      have hc := congrArg (fun v : ℝ³ ↦ v 0) hcross
      simpa [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hc
    have h1 : (2 * Real.pi * (a : ℝ)) * (x.1 : ℝ³) 0 = 0 := by
      have hc := congrArg (fun v : ℝ³ ↦ v 1) hcross
      simpa [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hc
    have hω : 2 * Real.pi * (a : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr ha)
    have hx0 : (x.1 : ℝ³) 0 = 0 := (mul_eq_zero.mp h1).resolve_left hω
    have hx1 : (x.1 : ℝ³) 1 = 0 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hω)
    have hnorm : ‖(x.1 : ℝ³)‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    have hx2_sq : ((x.1 : ℝ³) 2) ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
      simpa [hx0, hx1, Real.norm_eq_abs, sq_abs] using hnorm
    rcases sq_eq_one_iff.mp hx2_sq with h2 | h2
    · left; apply Subtype.ext; ext i; fin_cases i <;> simp [weightedSphereNorth, hx0, hx1, h2]
    · right; apply Subtype.ext; ext i; fin_cases i <;> simp [weightedSphereSouth, hx0, hx1, h2]
  · rintro (rfl | rfl) g
    · apply Subtype.ext; ext i
      rw [weightedSphere_smul_coe]
      fin_cases i <;> simp [weightedSphereNorth, ambientRot]
    · apply Subtype.ext; ext i
      rw [weightedSphere_smul_coe]
      fin_cases i <;> simp [weightedSphereSouth, ambientRot]

/-- For `a ≠ 0`, `MulAction.fixedPoints Circle (WeightedSphere a)` is finite. -/
theorem finite_fixedPoints_weightedSphere {a : ℤ} (ha : a ≠ 0) :
    Finite (MulAction.fixedPoints Circle (WeightedSphere a)) := by
  rw [fixedPoints_weightedSphere_eq ha]
  exact Set.toFinite _

/-- For `a ≠ 0`, `MulAction.fixedPoints Circle (WeightedSphere a)` has the discrete topology. -/
theorem discreteTopology_fixedPoints_weightedSphere {a : ℤ} (ha : a ≠ 0) :
    DiscreteTopology (MulAction.fixedPoints Circle (WeightedSphere a)) := by
  have : Finite (MulAction.fixedPoints Circle (WeightedSphere a)) :=
    finite_fixedPoints_weightedSphere ha
  exact Finite.instDiscreteTopology

/-- The north pole is a fixed point of `WeightedSphere a`. -/
theorem weightedSphereNorth_mem_fixedPoints (a : ℤ) :
    weightedSphereNorth a ∈ MulAction.fixedPoints Circle (WeightedSphere a) := fun g ↦
  Subtype.ext (by
    ext i; rw [weightedSphere_smul_coe]; fin_cases i <;> simp [weightedSphereNorth, ambientRot])

/-- The south pole is a fixed point of `WeightedSphere a`. -/
theorem weightedSphereSouth_mem_fixedPoints (a : ℤ) :
    weightedSphereSouth a ∈ MulAction.fixedPoints Circle (WeightedSphere a) := fun g ↦
  Subtype.ext (by
    ext i; rw [weightedSphere_smul_coe]; fin_cases i <;> simp [weightedSphereSouth, ambientRot])

/-- Helper: tangent vector on `WeightedSphere a` at `x` whose ambient image in `ℝ³` is `v`
(orthogonal to `x`). -/
private lemma exists_tangent_with_mvfderiv (a : ℤ) (x : WeightedSphere a) (v : ℝ³)
    (hv : v ∈ (ℝ ∙ (x.1 : ℝ³))ᗮ) :
    ∃ u : TangentSpace (𝓡 2) x,
      mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x u = v := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  have hr : v ∈ LinearMap.range
      (mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : ℝ³) 1 → ℝ³) x.toSphere :
        TangentSpace (𝓡 2) x.toSphere →ₗ[ℝ] ℝ³) := by
    rw [range_mvfderiv_subtypeVal (n := 2) x.toSphere]
    exact hv
  obtain ⟨u, hu⟩ := hr
  exact ⟨u, hu⟩

/-- Ambient action of `circleTangentRepresentation` on `WeightedSphere a` at a fixed point `p`:
$d\iota_p(g \cdot u) = \mathrm{ambientRot}(g^a)(d\iota_p(u))$. -/
private lemma mvfderiv_circleTangentRepresentation_weightedSphere (a : ℤ)
    (p : MulAction.fixedPoints Circle (WeightedSphere a)) (g : Circle)
    (u : TangentSpace (𝓡 2) p.1) :
    mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (circleTangentRepresentation (𝓡 2) p g u) =
      ambientRot ((g ^ a : Circle) : ℂ)
        (mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1 u) := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  let coeS : WeightedSphere a → ℝ³ := fun y ↦ y.1
  let actS : WeightedSphere a → WeightedSphere a := fun y ↦ g • y
  have hcomp_fun : coeS ∘ actS = (ambientRotCLM ((g ^ a : Circle) : ℂ)) ∘ coeS := by
    funext y; rfl
  have hmd1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ³) coeS (actS p.1) :=
    (contMDiff_coe_sphere (n := 2) (E := ℝ³) (m := ∞)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) actS p.1 :=
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := 𝓡 2) (n := ∞) g).mdifferentiableAt
      (by simp)
  have hmd3 : MDifferentiableAt 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³)
      (ambientRotCLM ((g ^ a : Circle) : ℂ)) (coeS p.1) :=
    ((ambientRotCLM ((g ^ a : Circle) : ℂ)).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have hmd4 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ³) coeS p.1 :=
    (contMDiff_coe_sphere (n := 2) (E := ℝ³) (m := ∞)).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (coeS ∘ actS) p.1 =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) coeS (actS p.1)).comp (mfderiv (𝓡 2) (𝓡 2) actS p.1) :=
    mfderiv_comp p.1 hmd1 hmd2
  have h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) ((ambientRotCLM ((g ^ a : Circle) : ℂ)) ∘ coeS) p.1 =
      (mfderiv 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) (ambientRotCLM ((g ^ a : Circle) : ℂ)) (coeS p.1)).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) coeS p.1) :=
    mfderiv_comp p.1 hmd3 hmd4
  have hfix : actS p.1 = p.1 := p.2 g
  have hder_clm : mfderiv 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) (ambientRotCLM ((g ^ a : Circle) : ℂ)) (coeS p.1) =
      ambientRotCLM ((g ^ a : Circle) : ℂ) := by
    rw [mfderiv_eq_fderiv]; exact ContinuousLinearMap.fderiv _
  have h1' : mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (coeS ∘ actS) p.1 =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) coeS p.1).comp (mfderiv (𝓡 2) (𝓡 2) actS p.1) := by
    have hcomp_eq : ∀ q : WeightedSphere a, q = p.1 →
        ∀ (L₁ : TangentSpace (𝓡 2) p.1 →L[ℝ] TangentSpace (𝓡 2) q)
          (L₂ : TangentSpace (𝓡 2) p.1 →L[ℝ] TangentSpace (𝓡 2) p.1),
          HEq L₁ L₂ →
          (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) coeS q).comp L₁ =
            (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) coeS p.1).comp L₂ := by
      rintro _ rfl L₁ _ hL; rw [eq_of_heq hL]
    exact h1.trans (hcomp_eq (actS p.1) hfix _ _ HEq.rfl)
  have heq : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) coeS p.1).comp (mfderiv (𝓡 2) (𝓡 2) actS p.1) =
      (ambientRotCLM ((g ^ a : Circle) : ℂ)).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) coeS p.1) := by
    rw [← h1', hcomp_fun, h2, hder_clm]; rfl
  have hval := congrArg (fun L : TangentSpace (𝓡 2) p.1 →L[ℝ] ℝ³ ↦ L u) heq
  rw [circleTangentRepresentation_apply, mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_apply_eq_mfderiv_apply]
  exact hval

/-- Evaluation formula for `weightedSphereForm a` via the 3D scalar triple product. -/
theorem eval₂_weightedSphereForm (a : ℤ) (x : WeightedSphere a)
    (v w : TangentSpace (𝓡 2) x) :
    (weightedSphereForm a).eval₂ x v w =
      ofLp (x.1 : ℝ³) ⬝ᵥ
        (ofLp (mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x v) ⨯₃
         ofLp (mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) x w)) :=
  eval₂_sphereAreaForm x.toSphere v w

/-- Equivariant Darboux basis at the north pole of `WeightedSphere a` with single weight `+a`. -/
theorem exists_isEquivariantDarbouxWeights_weightedSphereNorth (a : ℤ) :
    ∃ b : Basis (Fin 1 × Fin 2) ℝ (TangentSpace (𝓡 2) (weightedSphereNorth a)),
      IsEquivariantDarbouxWeights (isSymplectic_weightedSphereForm a).isNondegenerate
        ⟨weightedSphereNorth a, weightedSphereNorth_mem_fixedPoints a⟩ b (fun _ ↦ a) := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  let p : MulAction.fixedPoints Circle (WeightedSphere a) :=
    ⟨weightedSphereNorth a, weightedSphereNorth_mem_fixedPoints a⟩
  obtain ⟨u₀, hu₀⟩ := exists_tangent_with_mvfderiv a p.1 (toLp 2 ![1, 0, 0]) (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [weightedSphereNorth, p, Fin.sum_univ_three, dotProduct])
  obtain ⟨u₁, hu₁⟩ := exists_tangent_with_mvfderiv a p.1 (toLp 2 ![0, 1, 0]) (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [weightedSphereNorth, p, Fin.sum_univ_three, dotProduct])
  let v : Fin 1 × Fin 2 → TangentSpace (𝓡 2) p.1
    | (_, 0) => u₀
    | (_, 1) => u₁
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmap := congrArg (mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1) hc
    rw [map_sum, map_zero, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      map_smul, map_smul] at hmap
    change c (0, 0) • mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1 u₀ +
      c (0, 1) • mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1 u₁ = 0 at hmap
    rw [hu₀, hu₁] at hmap
    rintro ⟨j, k⟩
    fin_cases j; fin_cases k
    · have h0 := congrArg (fun w : ℝ³ ↦ w 0) hmap; simpa using h0
    · have h1 := congrArg (fun w : ℝ³ ↦ w 1) hmap; simpa using h1
  have hcard : Fintype.card (Fin 1 × Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) p.1) := by
    change 1 * 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
    rw [finrank_euclideanSpace_fin]
  let b : Basis (Fin 1 × Fin 2) ℝ (TangentSpace (𝓡 2) p.1) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 (i : Fin 1) : b (i, 0) = u₀ := by simp [b, v]
  have hb1 (i : Fin 1) : b (i, 1) = u₁ := by simp [b, v]
  refine ⟨b, ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩, fun g j ↦ ?_, fun g j ↦ ?_⟩⟩
  · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, eval₂_weightedSphereForm,
      hb0 i, hb0 j, hu₀]
    simp [weightedSphereNorth, crossProduct, dotProduct, Fin.sum_univ_three]
  · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, eval₂_weightedSphereForm,
      hb1 i, hb1 j, hu₁]
    simp [weightedSphereNorth, crossProduct, dotProduct, Fin.sum_univ_three]
  · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, eval₂_weightedSphereForm,
      hb0 i, hb1 j, hu₀, hu₁, Subsingleton.elim i j]
    simp [weightedSphereNorth, crossProduct, dotProduct, Fin.sum_univ_three]
  · apply injective_mvfderiv_subtypeVal_sphere (n := 2) p.1.toSphere
    change mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (circleTangentRepresentation (𝓡 2) p g (b (j, 0))) =
      mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (((g ^ a : Circle) : ℂ).re • b (j, 0) + ((g ^ a : Circle) : ℂ).im • b (j, 1))
    rw [mvfderiv_circleTangentRepresentation_weightedSphere, map_add, map_smul, map_smul,
      hb0 j, hb1 j, hu₀, hu₁]
    ext i; fin_cases i <;> simp [ambientRot]
  · apply injective_mvfderiv_subtypeVal_sphere (n := 2) p.1.toSphere
    change mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (circleTangentRepresentation (𝓡 2) p g (b (j, 1))) =
      mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (-((g ^ a : Circle) : ℂ).im • b (j, 0) + ((g ^ a : Circle) : ℂ).re • b (j, 1))
    rw [mvfderiv_circleTangentRepresentation_weightedSphere, map_add, map_smul, map_smul,
      hb0 j, hb1 j, hu₀, hu₁]
    ext i; fin_cases i <;> simp [ambientRot]

/-- Equivariant Darboux basis at the south pole of `WeightedSphere a` with single weight `-a`. -/
theorem exists_isEquivariantDarbouxWeights_weightedSphereSouth (a : ℤ) :
    ∃ b : Basis (Fin 1 × Fin 2) ℝ (TangentSpace (𝓡 2) (weightedSphereSouth a)),
      IsEquivariantDarbouxWeights (isSymplectic_weightedSphereForm a).isNondegenerate
        ⟨weightedSphereSouth a, weightedSphereSouth_mem_fixedPoints a⟩ b (fun _ ↦ -a) := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  let p : MulAction.fixedPoints Circle (WeightedSphere a) :=
    ⟨weightedSphereSouth a, weightedSphereSouth_mem_fixedPoints a⟩
  obtain ⟨u₀, hu₀⟩ := exists_tangent_with_mvfderiv a p.1 (toLp 2 ![1, 0, 0]) (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [weightedSphereSouth, p, Fin.sum_univ_three, dotProduct])
  obtain ⟨u₁, hu₁⟩ := exists_tangent_with_mvfderiv a p.1 (toLp 2 ![0, -1, 0]) (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [weightedSphereSouth, p, Fin.sum_univ_three, dotProduct])
  let v : Fin 1 × Fin 2 → TangentSpace (𝓡 2) p.1
    | (_, 0) => u₀
    | (_, 1) => u₁
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmap := congrArg (mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1) hc
    rw [map_sum, map_zero, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      map_smul, map_smul] at hmap
    change c (0, 0) • mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1 u₀ +
      c (0, 1) • mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1 u₁ = 0 at hmap
    rw [hu₀, hu₁] at hmap
    rintro ⟨j, k⟩
    fin_cases j; fin_cases k
    · have h0 := congrArg (fun w : ℝ³ ↦ w 0) hmap; simpa using h0
    · have h1 := congrArg (fun w : ℝ³ ↦ w 1) hmap; simpa using h1
  have hcard : Fintype.card (Fin 1 × Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) p.1) := by
    change 1 * 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
    rw [finrank_euclideanSpace_fin]
  let b : Basis (Fin 1 × Fin 2) ℝ (TangentSpace (𝓡 2) p.1) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 (i : Fin 1) : b (i, 0) = u₀ := by simp [b, v]
  have hb1 (i : Fin 1) : b (i, 1) = u₁ := by simp [b, v]
  have hre_neg (g : Circle) : ((g ^ (-a) : Circle) : ℂ).re = ((g ^ a : Circle) : ℂ).re := by
    rw [_root_.zpow_neg, Circle.coe_inv_eq_conj, Complex.conj_re]
  have him_neg (g : Circle) : ((g ^ (-a) : Circle) : ℂ).im = -((g ^ a : Circle) : ℂ).im := by
    rw [_root_.zpow_neg, Circle.coe_inv_eq_conj, Complex.conj_im]
  refine ⟨b, ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩, fun g j ↦ ?_, fun g j ↦ ?_⟩⟩
  · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, eval₂_weightedSphereForm,
      hb0 i, hb0 j, hu₀]
    simp [weightedSphereSouth, crossProduct, dotProduct, Fin.sum_univ_three]
  · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, eval₂_weightedSphereForm,
      hb1 i, hb1 j, hu₁]
    simp [weightedSphereSouth, crossProduct, dotProduct, Fin.sum_univ_three]
  · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, eval₂_weightedSphereForm,
      hb0 i, hb1 j, hu₀, hu₁, Subsingleton.elim i j]
    simp [weightedSphereSouth, crossProduct, dotProduct, Fin.sum_univ_three]
  · apply injective_mvfderiv_subtypeVal_sphere (n := 2) p.1.toSphere
    change mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (circleTangentRepresentation (𝓡 2) p g (b (j, 0))) =
      mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (((g ^ (-a) : Circle) : ℂ).re • b (j, 0) + ((g ^ (-a) : Circle) : ℂ).im • b (j, 1))
    rw [mvfderiv_circleTangentRepresentation_weightedSphere, map_add, map_smul, map_smul,
      hb0 j, hb1 j, hu₀, hu₁, hre_neg, him_neg]
    ext i; fin_cases i <;> simp [ambientRot]
  · apply injective_mvfderiv_subtypeVal_sphere (n := 2) p.1.toSphere
    change mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (circleTangentRepresentation (𝓡 2) p g (b (j, 1))) =
      mvfderiv (𝓡 2) (fun y : WeightedSphere a ↦ (y.1 : ℝ³)) p.1
        (-((g ^ (-a) : Circle) : ℂ).im • b (j, 0) + ((g ^ (-a) : Circle) : ℂ).re • b (j, 1))
    rw [mvfderiv_circleTangentRepresentation_weightedSphere, map_add, map_smul, map_smul,
      hb0 j, hb1 j, hu₀, hu₁, hre_neg, him_neg]
    ext i; fin_cases i <;> simp [ambientRot]

/-- For `0 < a`, the Morse index of `weightedSphereMomentMap a` at the north pole is `0`. -/
theorem manifoldMorseIndex_weightedSphereNorth {a : ℤ} (ha : 0 < a) :
    manifoldMorseIndex (𝓡 2) (weightedSphereMomentMap a) (weightedSphereNorth a) = 0 := by
  obtain ⟨b, hb⟩ := exists_isEquivariantDarbouxWeights_weightedSphereNorth a
  rw [hb.manifoldMorseIndex_eq (isCircleMomentMap_weightedSphereMomentMap a)]
  have hfilt : (Finset.univ.filter (fun _ : Fin 1 ↦ a < 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro _ _; omega
  rw [hfilt, Finset.card_empty, mul_zero]

/-- For `0 < a`, the Morse index of `weightedSphereMomentMap a` at the south pole is `2`. -/
theorem manifoldMorseIndex_weightedSphereSouth {a : ℤ} (ha : 0 < a) :
    manifoldMorseIndex (𝓡 2) (weightedSphereMomentMap a) (weightedSphereSouth a) = 2 := by
  obtain ⟨b, hb⟩ := exists_isEquivariantDarbouxWeights_weightedSphereSouth a
  rw [hb.manifoldMorseIndex_eq (isCircleMomentMap_weightedSphereMomentMap a)]
  have hfilt : (Finset.univ.filter (fun _ : Fin 1 ↦ -a < 0)) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro _ _; omega
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- For every `0 < a`, `weightedSphereMomentMap a` is index-increasing on `WeightedSphere a`. -/
theorem weightedSphereMomentMap_indexIncreasing {a : ℤ} (ha : 0 < a) :
    ∀ p q : MulAction.fixedPoints Circle (WeightedSphere a),
      manifoldMorseIndex (𝓡 2) (weightedSphereMomentMap a) p.1 <
          manifoldMorseIndex (𝓡 2) (weightedSphereMomentMap a) q.1 →
        weightedSphereMomentMap a p.1 < weightedSphereMomentMap a q.1 := by
  intro p q hlt
  have hp : p.1 = weightedSphereNorth a ∨ p.1 = weightedSphereSouth a := by
    simpa only [fixedPoints_weightedSphere_eq ha.ne', Set.mem_insert_iff, Set.mem_singleton_iff]
      using p.2
  have hq : q.1 = weightedSphereNorth a ∨ q.1 = weightedSphereSouth a := by
    simpa only [fixedPoints_weightedSphere_eq ha.ne', Set.mem_insert_iff, Set.mem_singleton_iff]
      using q.2
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    rw [hp, hq] at hlt ⊢ <;>
    simp only [manifoldMorseIndex_weightedSphereNorth ha,
      manifoldMorseIndex_weightedSphereSouth ha, weightedSphereMomentMap_north,
      weightedSphereMomentMap_south] at hlt ⊢
  · omega
  · nlinarith [Real.pi_pos]
  · omega
  · omega

end WeightedSphereSection

/-! ### 2. Product Equivariant Darboux Bases and Morse-Index Additivity -/

section ProductMorseIndex

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [MulAction Circle M₁] [ContMDiffSMul (𝓡 1) I₁ ∞ Circle M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [MulAction Circle M₂] [ContMDiffSMul (𝓡 1) I₂ ∞ Circle M₂]

omit [TopologicalSpace M₁] [TopologicalSpace M₂] in
/-- Fixed points of the diagonal `Circle`-action on `M₁ × M₂` are products of fixed points. -/
theorem mem_fixedPoints_prod_iff (x : M₁ × M₂) :
    x ∈ MulAction.fixedPoints Circle (M₁ × M₂) ↔
      x.1 ∈ MulAction.fixedPoints Circle M₁ ∧ x.2 ∈ MulAction.fixedPoints Circle M₂ :=
  ⟨fun hx ↦ ⟨fun g ↦ congrArg Prod.fst (hx g), fun g ↦ congrArg Prod.snd (hx g)⟩,
   fun ⟨h1, h2⟩ g ↦ Prod.ext (h1 g) (h2 g)⟩

/-- Equivariant Darboux basis on a symplectic product `M₁ × M₂` with concatenated weights
`Fin.append w₁ w₂`. -/
theorem isEquivariantDarbouxWeights_prod {n₁ n₂ : ℕ}
    {σ₁ : SmoothTwoForm I₁ M₁} {hσ₁ : σ₁.IsNondegenerate}
    {σ₂ : SmoothTwoForm I₂ M₂} {hσ₂ : σ₂.IsNondegenerate}
    {p₁ : MulAction.fixedPoints Circle M₁} {p₂ : MulAction.fixedPoints Circle M₂}
    {b₁ : Basis (Fin n₁ × Fin 2) ℝ (TangentSpace I₁ p₁.1)} {w₁ : Fin n₁ → ℤ}
    {b₂ : Basis (Fin n₂ × Fin 2) ℝ (TangentSpace I₂ p₂.1)} {w₂ : Fin n₂ → ℤ}
    (hb₁ : IsEquivariantDarbouxWeights hσ₁ p₁ b₁ w₁)
    (hb₂ : IsEquivariantDarbouxWeights hσ₂ p₂ b₂ w₂) :
    let p : MulAction.fixedPoints Circle (M₁ × M₂) :=
      ⟨(p₁.1, p₂.1), (mem_fixedPoints_prod_iff _).mpr ⟨p₁.2, p₂.2⟩⟩
    ∃ b : Basis (Fin (n₁ + n₂) × Fin 2) ℝ (TangentSpace (I₁.prod I₂) p.1),
      IsEquivariantDarbouxWeights (hσ₁.prod hσ₂) p b (Fin.append w₁ w₂) := by
  intro p
  let eT := (Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p.1).toLinearEquiv
  let bProd := (b₁.prod b₂).reindex
    ((Equiv.sumProdDistrib (Fin n₁) (Fin n₂) (Fin 2)).symm.trans
      (finSumFinEquiv.prodCongr (Equiv.refl (Fin 2))))
  let b : Basis (Fin (n₁ + n₂) × Fin 2) ℝ (TangentSpace (I₁.prod I₂) p.1) :=
    bProd.map eT.symm
  have hb_darboux : ((hσ₁.prod hσ₂).symplecticFormAt p.1).IsDarbouxBasis b := by
    have hd := hb₁.isDarbouxBasis.prod hb₂.isDarbouxBasis
    have hsymp : SymplecticForm.IsSymplectomorphism
        ((hσ₁.symplecticFormAt p₁.1).prod (hσ₂.symplecticFormAt p₂.1))
        ((hσ₁.prod hσ₂).symplecticFormAt p.1) eT.symm :=
      (SymplecticForm.isSymplectomorphism_iff_transport_eq.mpr
        (hσ₁.symplecticFormAt_prod hσ₂ p.1)).symm
    exact hd.map hsymp
  have hrep (g : Circle) (v : TangentSpace (I₁.prod I₂) p.1) :
      eT (circleTangentRepresentation (I₁.prod I₂) p g v) =
        (circleTangentRepresentation I₁ p₁ g (eT v).1,
         circleTangentRepresentation I₂ p₂ g (eT v).2) := by
    have h1 := ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I₁) (n := ∞) g)
      p₁.1).mdifferentiableAt (by simp)
    have h2 := ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I₂) (n := ∞) g)
      p₂.1).mdifferentiableAt (by simp)
    have hpm := Manifold.mfderiv_prodMap_apply (I := I₁) (J := I₂) (I' := I₁) (J' := I₂)
      (f := fun x : M₁ ↦ g • x) (g := fun y : M₂ ↦ g • y) (p := p.1) h1 h2 (eT v)
    have hfix : (g • p₁.1, g • p₂.1) = p.1 := Prod.ext (p₁.2 g) (p₂.2 g)
    have hsmul : (fun q : M₁ × M₂ ↦ g • q) = Prod.map (fun x ↦ g • x) (fun y ↦ g • y) := rfl
    rw [circleTangentRepresentation_apply, circleTangentRepresentation_apply,
      circleTangentRepresentation_apply]
    change Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p.1
        (mfderiv (I₁.prod I₂) (I₁.prod I₂) (fun q : M₁ × M₂ ↦ g • q) p.1 v) =
      (mfderiv I₁ I₁ (fun x : M₁ ↦ g • x) p₁.1 (eT v).1,
       mfderiv I₂ I₂ (fun y : M₂ ↦ g • y) p₂.1 (eT v).2)
    conv_lhs =>
      rw [hsmul, show v = (Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p.1).symm (eT v) from
        (ContinuousLinearEquiv.symm_apply_apply _ v).symm, hpm,
        show (g • p.1.1, g • p.1.2) = p.1 from hfix, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hb_fst (j : Fin (n₁ + n₂)) :
      b (j, 0) = Fin.addCases (fun i₁ ↦ eT.symm (b₁ (i₁, 0), 0))
        (fun i₂ ↦ eT.symm (0, b₂ (i₂, 0))) j := by
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j <;>
      simp [b, bProd]
  have hb_snd (j : Fin (n₁ + n₂)) :
      b (j, 1) = Fin.addCases (fun i₁ ↦ eT.symm (b₁ (i₁, 1), 0))
        (fun i₂ ↦ eT.symm (0, b₂ (i₂, 1))) j := by
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j <;>
      simp [b, bProd]
  refine ⟨b, ⟨hb_darboux, fun g j ↦ ?_, fun g j ↦ ?_⟩⟩
  · apply eT.injective
    rw [hrep, map_add, map_smul, map_smul]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j
    · simp only [hb_fst, hb_snd, Fin.addCases_left, Fin.append_left,
        LinearEquiv.apply_symm_apply, map_zero, hb₁.map_fst g i₁]
      ext <;> simp
    · simp only [hb_fst, hb_snd, Fin.addCases_right, Fin.append_right,
        LinearEquiv.apply_symm_apply, map_zero, hb₂.map_fst g i₂]
      ext <;> simp
  · apply eT.injective
    rw [hrep, map_add, map_smul, map_smul]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j
    · simp only [hb_fst, hb_snd, Fin.addCases_left, Fin.append_left,
        LinearEquiv.apply_symm_apply, map_zero, hb₁.map_snd g i₁]
      ext <;> simp
    · simp only [hb_fst, hb_snd, Fin.addCases_right, Fin.append_right,
        LinearEquiv.apply_symm_apply, map_zero, hb₂.map_snd g i₂]
      ext <;> simp

/-- Additivity of the Morse index of a product Hamiltonian circle moment map at every fixed point
`(p₁, p₂)`. -/
theorem manifoldMorseIndex_circleMomentMap_prod [I₁.Boundaryless] [I₂.Boundaryless]
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {n₁ n₂ : ℕ} (hdim₁ : Module.finrank ℝ E₁ = 2 * n₁) (hdim₂ : Module.finrank ℝ E₂ = 2 * n₂)
    {σ₁ : SmoothTwoForm I₁ M₁} (hσ₁ : σ₁.IsSymplectic) {μ₁ : M₁ → ℝ}
    (hμ₁ : IsCircleMomentMap I₁ σ₁ μ₁)
    {σ₂ : SmoothTwoForm I₂ M₂} (hσ₂ : σ₂.IsSymplectic) {μ₂ : M₂ → ℝ}
    (hμ₂ : IsCircleMomentMap I₂ σ₂ μ₂)
    (p₁ : MulAction.fixedPoints Circle M₁) (p₂ : MulAction.fixedPoints Circle M₂) :
    manifoldMorseIndex (I₁.prod I₂) (fun x : M₁ × M₂ ↦ μ₁ x.1 + μ₂ x.2) (p₁.1, p₂.1) =
      manifoldMorseIndex I₁ μ₁ p₁.1 + manifoldMorseIndex I₂ μ₂ p₂.1 := by
  obtain ⟨b₁, hb₁⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim₁
    hσ₁.isNondegenerate (hμ₁.mpullback_smul_eq_self hσ₁.isClosed) p₁
  obtain ⟨b₂, hb₂⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim₂
    hσ₂.isNondegenerate (hμ₂.mpullback_smul_eq_self hσ₂.isClosed) p₂
  obtain ⟨b, hb⟩ := isEquivariantDarbouxWeights_prod hb₁ hb₂
  rw [hb.manifoldMorseIndex_eq (hμ₁.prod hμ₂), hb₁.manifoldMorseIndex_eq hμ₁,
    hb₂.manifoldMorseIndex_eq hμ₂, ← mul_add]
  congr 1
  let w₁ := circleIsotropyWeights hdim₁ hσ₁.isNondegenerate
    (hμ₁.mpullback_smul_eq_self hσ₁.isClosed) p₁
  let w₂ := circleIsotropyWeights hdim₂ hσ₂.isNondegenerate
    (hμ₂.mpullback_smul_eq_self hσ₂.isClosed) p₂
  have hcard :
      (Finset.univ.filter (fun j : Fin (n₁ + n₂) ↦ Fin.append w₁ w₂ j < 0)).card =
      (Finset.univ.filter (fun j : Fin n₁ ↦ w₁ j < 0)).card +
      (Finset.univ.filter (fun j : Fin n₂ ↦ w₂ j < 0)).card := by
    let S₁ := (Finset.univ.filter (fun j : Fin n₁ ↦ w₁ j < 0)).map
      (Fin.castAddEmb n₂)
    let S₂ := (Finset.univ.filter (fun j : Fin n₂ ↦ w₂ j < 0)).map
      (Fin.natAddEmb n₁)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨i₂, _, heq⟩
      have hval := congrArg Fin.val heq
      simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have hunion : Finset.univ.filter (fun j : Fin (n₁ + n₂) ↦ Fin.append w₁ w₂ j < 0) =
        S₁ ∪ S₂ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, S₁, S₂, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) j
      · simp only [Fin.append_left]
        constructor
        · intro h; left; exact ⟨i₁, h, rfl⟩
        · rintro (⟨i', hi', heq⟩ | ⟨i', _, heq⟩)
          · have : i' = i₁ := Fin.ext (by simpa using congrArg Fin.val heq)
            exact this ▸ hi'
          · exfalso; have hval := congrArg Fin.val heq; simp at hval; omega
      · simp only [Fin.append_right]
        constructor
        · intro h; right; exact ⟨i₂, h, rfl⟩
        · rintro (⟨i', _, heq⟩ | ⟨i', hi', heq⟩)
          · exfalso; have hval := congrArg Fin.val heq; simp at hval; omega
          · have : i' = i₂ := Fin.ext (by simpa using congrArg Fin.val heq)
            exact this ▸ hi'
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  exact hcard

end ProductMorseIndex

/-! ### 3. Index-Increasing Symplectic 4-Manifold `WeightedSphere a × WeightedSphere b` -/

section WeightedSphereProd

/-- Product symplectic two-form on `WeightedSphere a × WeightedSphere b`. -/
def weightedSphereProdForm (a b : ℤ) :
    SmoothTwoForm ((𝓡 2).prod (𝓡 2)) (WeightedSphere a × WeightedSphere b) :=
  (weightedSphereForm a).prod (weightedSphereForm b)

/-- Defining equation for `weightedSphereProdForm a b` as the product two-form. -/
theorem weightedSphereProdForm_eq (a b : ℤ) :
    weightedSphereProdForm a b = (weightedSphereForm a).prod (weightedSphereForm b) := by rfl

/-- `weightedSphereProdForm a b` is symplectic. -/
theorem isSymplectic_weightedSphereProdForm (a b : ℤ) :
    (weightedSphereProdForm a b).IsSymplectic :=
  (isSymplectic_weightedSphereForm a).prod (isSymplectic_weightedSphereForm b)

/-- Product Hamiltonian circle moment map on `WeightedSphere a × WeightedSphere b`. -/
def weightedSphereProdMomentMap (a b : ℤ) (x : WeightedSphere a × WeightedSphere b) : ℝ :=
  weightedSphereMomentMap a x.1 + weightedSphereMomentMap b x.2

@[simp, grind =]
theorem weightedSphereProdMomentMap_apply (a b : ℤ) (x : WeightedSphere a × WeightedSphere b) :
    weightedSphereProdMomentMap a b x =
      weightedSphereMomentMap a x.1 + weightedSphereMomentMap b x.2 := by rfl

/-- `weightedSphereProdMomentMap a b` is a Hamiltonian circle moment map for
`weightedSphereProdForm a b`. -/
theorem isCircleMomentMap_weightedSphereProdMomentMap (a b : ℤ) :
    IsCircleMomentMap ((𝓡 2).prod (𝓡 2)) (weightedSphereProdForm a b)
      (weightedSphereProdMomentMap a b) :=
  (isCircleMomentMap_weightedSphereMomentMap a).prod (isCircleMomentMap_weightedSphereMomentMap b)

/-- For nonzero weights `a, b ≠ 0`, `WeightedSphere a × WeightedSphere b` has discrete (finite,
4-point) fixed locus. -/
theorem discreteTopology_fixedPoints_weightedSphereProd {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    DiscreteTopology (MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b)) := by
  have : Finite (MulAction.fixedPoints Circle (WeightedSphere a)) :=
    finite_fixedPoints_weightedSphere ha
  have : Finite (MulAction.fixedPoints Circle (WeightedSphere b)) :=
    finite_fixedPoints_weightedSphere hb
  let f : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) →
      MulAction.fixedPoints Circle (WeightedSphere a) ×
        MulAction.fixedPoints Circle (WeightedSphere b) :=
    fun p ↦ (⟨p.1.1, ((mem_fixedPoints_prod_iff p.1).mp p.2).1⟩,
             ⟨p.1.2, ((mem_fixedPoints_prod_iff p.1).mp p.2).2⟩)
  have hf : Function.Injective f := fun p q h ↦
    Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.2.1) h))
  have : Finite (MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b)) :=
    Finite.of_injective f hf
  exact Finite.instDiscreteTopology

/-- Dimension identity for `WeightedSphere a × WeightedSphere b` (`2 + 2 = 2 * 2`). -/
theorem finrank_weightedSphereProd :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 2 * 2 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

/-- Exact Morse-index values at the four fixed points of `WeightedSphere a × WeightedSphere b` for
`0 < a, 0 < b`. -/
theorem manifoldMorseIndex_weightedSphereProd_eq {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (p : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b)) :
    (p.1 = (weightedSphereNorth a, weightedSphereNorth b) →
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p.1 = 0) ∧
    (p.1 = (weightedSphereNorth a, weightedSphereSouth b) →
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p.1 = 2) ∧
    (p.1 = (weightedSphereSouth a, weightedSphereNorth b) →
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p.1 = 2) ∧
    (p.1 = (weightedSphereSouth a, weightedSphereSouth b) →
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p.1 = 4) := by
  have hprod := manifoldMorseIndex_circleMomentMap_prod
    (n₁ := 1) (n₂ := 1) (by rw [finrank_euclideanSpace_fin]) (by rw [finrank_euclideanSpace_fin])
    (isSymplectic_weightedSphereForm a) (isCircleMomentMap_weightedSphereMomentMap a)
    (isSymplectic_weightedSphereForm b) (isCircleMomentMap_weightedSphereMomentMap b)
  have hfun : weightedSphereProdMomentMap a b =
      fun x : WeightedSphere a × WeightedSphere b ↦
        weightedSphereMomentMap a x.1 + weightedSphereMomentMap b x.2 := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, hfun, hprod ⟨weightedSphereNorth a, weightedSphereNorth_mem_fixedPoints a⟩
      ⟨weightedSphereNorth b, weightedSphereNorth_mem_fixedPoints b⟩,
      manifoldMorseIndex_weightedSphereNorth ha, manifoldMorseIndex_weightedSphereNorth hb]
  · rw [h, hfun, hprod ⟨weightedSphereNorth a, weightedSphereNorth_mem_fixedPoints a⟩
      ⟨weightedSphereSouth b, weightedSphereSouth_mem_fixedPoints b⟩,
      manifoldMorseIndex_weightedSphereNorth ha, manifoldMorseIndex_weightedSphereSouth hb]
  · rw [h, hfun, hprod ⟨weightedSphereSouth a, weightedSphereSouth_mem_fixedPoints a⟩
      ⟨weightedSphereNorth b, weightedSphereNorth_mem_fixedPoints b⟩,
      manifoldMorseIndex_weightedSphereSouth ha, manifoldMorseIndex_weightedSphereNorth hb]
  · rw [h, hfun, hprod ⟨weightedSphereSouth a, weightedSphereSouth_mem_fixedPoints a⟩
      ⟨weightedSphereSouth b, weightedSphereSouth_mem_fixedPoints b⟩,
      manifoldMorseIndex_weightedSphereSouth ha, manifoldMorseIndex_weightedSphereSouth hb]

/-- Classification of the four fixed points of `WeightedSphere a × WeightedSphere b` for
`a, b ≠ 0`. -/
private lemma fixedPoint_weightedSphereProd_cases {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b)) :
    p.1 = (weightedSphereNorth a, weightedSphereNorth b) ∨
    p.1 = (weightedSphereNorth a, weightedSphereSouth b) ∨
    p.1 = (weightedSphereSouth a, weightedSphereNorth b) ∨
    p.1 = (weightedSphereSouth a, weightedSphereSouth b) := by
  have h12 := (mem_fixedPoints_prod_iff p.1).mp p.2
  have h1 : p.1.1 = weightedSphereNorth a ∨ p.1.1 = weightedSphereSouth a := by
    simpa only [fixedPoints_weightedSphere_eq ha, Set.mem_insert_iff, Set.mem_singleton_iff]
      using h12.1
  have h2 : p.1.2 = weightedSphereNorth b ∨ p.1.2 = weightedSphereSouth b := by
    simpa only [fixedPoints_weightedSphere_eq hb, Set.mem_insert_iff, Set.mem_singleton_iff]
      using h12.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Or.inl (Prod.ext h1 h2))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))

/-- **Genuine closed symplectic 4-manifold witness with index-increasing moment map**: for any
`0 < a` and `0 < b`, on `WeightedSphere a × WeightedSphere b`, the four fixed points have moment
values `-2π(a + b), 2π(b - a), 2π(a - b), 2π(a + b)` and Morse indices `0, 2, 2, 4`, so
`ind(p) < ind(q) → μ(p) < μ(q)`. -/
theorem weightedSphereProdMomentMap_indexIncreasing {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ∀ p q : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b),
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p.1 <
          manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) q.1 →
        weightedSphereProdMomentMap a b p.1 < weightedSphereProdMomentMap a b q.1 := by
  intro p q hlt
  have hp := fixedPoint_weightedSphereProd_cases ha.ne' hb.ne' p
  have hq := fixedPoint_weightedSphereProd_cases ha.ne' hb.ne' q
  have hmp := manifoldMorseIndex_weightedSphereProd_eq ha hb p
  have hmq := manifoldMorseIndex_weightedSphereProd_eq ha hb q
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq
  · rw [hmp.1 hp, hmq.1 hq] at hlt; omega
  · rw [hp, hq]
    simp only [weightedSphereProdMomentMap, weightedSphereMomentMap_north,
      weightedSphereMomentMap_south]
    nlinarith [Real.pi_pos, haR, hbR]
  · rw [hp, hq]
    simp only [weightedSphereProdMomentMap, weightedSphereMomentMap_north,
      weightedSphereMomentMap_south]
    nlinarith [Real.pi_pos, haR, hbR]
  · rw [hp, hq]
    simp only [weightedSphereProdMomentMap, weightedSphereMomentMap_north,
      weightedSphereMomentMap_south]
    nlinarith [Real.pi_pos, haR, hbR]
  · rw [hmp.2.1 hp, hmq.1 hq] at hlt; omega
  · rw [hmp.2.1 hp, hmq.2.1 hq] at hlt; omega
  · rw [hmp.2.1 hp, hmq.2.2.1 hq] at hlt; omega
  · rw [hp, hq]
    simp only [weightedSphereProdMomentMap, weightedSphereMomentMap_north,
      weightedSphereMomentMap_south]
    nlinarith [Real.pi_pos, haR, hbR]
  · rw [hmp.2.2.1 hp, hmq.1 hq] at hlt; omega
  · rw [hmp.2.2.1 hp, hmq.2.1 hq] at hlt; omega
  · rw [hmp.2.2.1 hp, hmq.2.2.1 hq] at hlt; omega
  · rw [hp, hq]
    simp only [weightedSphereProdMomentMap, weightedSphereMomentMap_north,
      weightedSphereMomentMap_south]
    nlinarith [Real.pi_pos, haR, hbR]
  · rw [hmp.2.2.2 hp, hmq.1 hq] at hlt; omega
  · rw [hmp.2.2.2 hp, hmq.2.1 hq] at hlt; omega
  · rw [hmp.2.2.2 hp, hmq.2.2.1 hq] at hlt; omega
  · rw [hmp.2.2.2 hp, hmq.2.2.2 hq] at hlt; omega

/-- Standard Lean axioms Betti number $b_0(S^2 \times S^2; \mathbb{R}) = 1$. -/
theorem bettiNumber_weightedSphereProd_zero {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    bettiNumber ℝ (WeightedSphere a × WeightedSphere b) 0 = 1 := by
  have hdisc := discreteTopology_fixedPoints_weightedSphereProd ha.ne' hb.ne'
  rw [show (0 : ℕ) = 2 * 0 by rfl,
    bettiNumber_even_eq_card_fixedPoints ℝ (isSymplectic_weightedSphereProdForm a b)
      (isCircleMomentMap_weightedSphereProdMomentMap a b) hdisc 0]
  let p0 : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) :=
    ⟨(weightedSphereNorth a, weightedSphereNorth b),
      (mem_fixedPoints_prod_iff _).mpr
        ⟨weightedSphereNorth_mem_fixedPoints a, weightedSphereNorth_mem_fixedPoints b⟩⟩
  have hp0 :
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p0.1 = 2 * 0 :=
    (manifoldMorseIndex_weightedSphereProd_eq ha hb p0).1 rfl
  let e : {p : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) //
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p.1 = 2 * 0} ≃
      Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨p0, hp0⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hmp := manifoldMorseIndex_weightedSphereProd_eq ha hb p
        rcases fixedPoint_weightedSphereProd_cases ha.ne' hb.ne' p with h | h | h | h
        · exact h.symm
        · rw [hmp.2.1 h] at hp; omega
        · rw [hmp.2.2.1 h] at hp; omega
        · rw [hmp.2.2.2 h] at hp; omega
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Standard Lean axioms Betti number $b_2(S^2 \times S^2; \mathbb{R}) = 2$. -/
theorem bettiNumber_weightedSphereProd_two {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    bettiNumber ℝ (WeightedSphere a × WeightedSphere b) 2 = 2 := by
  classical
  have hdisc := discreteTopology_fixedPoints_weightedSphereProd ha.ne' hb.ne'
  rw [show (2 : ℕ) = 2 * 1 by rfl,
    bettiNumber_even_eq_card_fixedPoints ℝ (isSymplectic_weightedSphereProdForm a b)
      (isCircleMomentMap_weightedSphereProdMomentMap a b) hdisc 1]
  let p1 : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) :=
    ⟨(weightedSphereNorth a, weightedSphereSouth b),
      (mem_fixedPoints_prod_iff _).mpr
        ⟨weightedSphereNorth_mem_fixedPoints a, weightedSphereSouth_mem_fixedPoints b⟩⟩
  let p2 : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) :=
    ⟨(weightedSphereSouth a, weightedSphereNorth b),
      (mem_fixedPoints_prod_iff _).mpr
        ⟨weightedSphereSouth_mem_fixedPoints a, weightedSphereNorth_mem_fixedPoints b⟩⟩
  have hp1 :
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p1.1 = 2 * 1 :=
    (manifoldMorseIndex_weightedSphereProd_eq ha hb p1).2.1 rfl
  have hp2 :
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p2.1 = 2 * 1 :=
    (manifoldMorseIndex_weightedSphereProd_eq ha hb p2).2.2.1 rfl
  have hne : (weightedSphereNorth a, weightedSphereSouth b) ≠
      (weightedSphereSouth a, weightedSphereNorth b) :=
    fun h ↦ weightedSphereNorth_ne_south a (congrArg Prod.fst h)
  let e : {p : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) //
      manifoldMorseIndex ((𝓡 2).prod (𝓡 2)) (weightedSphereProdMomentMap a b) p.1 = 2 * 1} ≃
      Fin 2 :=
    { toFun := fun q ↦
        if q.1.1 = (weightedSphereNorth a, weightedSphereSouth b) then 0 else 1
      invFun := fun
        | 0 => ⟨p1, hp1⟩
        | 1 => ⟨p2, hp2⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        have hmp := manifoldMorseIndex_weightedSphereProd_eq ha hb p
        rcases fixedPoint_weightedSphereProd_cases ha.ne' hb.ne' p with h | h | h | h
        · rw [hmp.1 h] at hp; omega
        · apply Subtype.ext; apply Subtype.ext; simp [h, p1]
        · apply Subtype.ext; apply Subtype.ext; dsimp only
          split_ifs with hcond
          · exact (hne (hcond.symm.trans h)).elim
          · exact h.symm
        · rw [hmp.2.2.2 h] at hp; omega
      right_inv := fun i ↦ by
        fin_cases i
        · simp [p1]
        · dsimp only
          split_ifs with hcond
          · exact (hne hcond.symm).elim
          · rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Standard Lean axioms Betti number $b_4(S^2 \times S^2; \mathbb{R}) = 1$. -/
theorem bettiNumber_weightedSphereProd_four {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    bettiNumber ℝ (WeightedSphere a × WeightedSphere b) 4 = 1 := by
  have hsymm := bettiNumber_even_symm ℝ finrank_weightedSphereProd
    (isSymplectic_weightedSphereProdForm a b) (isCircleMomentMap_weightedSphereProdMomentMap a b)
    (discreteTopology_fixedPoints_weightedSphereProd ha.ne' hb.ne') (i := 0) (by omega)
  exact hsymm.trans (bettiNumber_weightedSphereProd_zero ha hb)

end WeightedSphereProd

/-! ### 4. Non-Index-Increasing Symplectic 6-Manifold `(S²)³` with Weights `(a, b, c)` -/

section WeightedSphereTriple

/-- Product symplectic two-form on `(WeightedSphere a × WeightedSphere b) × WeightedSphere c`. -/
def weightedSphereTripleForm (a b c : ℤ) :
    SmoothTwoForm (((𝓡 2).prod (𝓡 2)).prod (𝓡 2))
      ((WeightedSphere a × WeightedSphere b) × WeightedSphere c) :=
  (weightedSphereProdForm a b).prod (weightedSphereForm c)

/-- Defining equation for `weightedSphereTripleForm a b c` as the product two-form. -/
theorem weightedSphereTripleForm_eq (a b c : ℤ) :
    weightedSphereTripleForm a b c =
      (weightedSphereProdForm a b).prod (weightedSphereForm c) := by rfl

/-- `weightedSphereTripleForm a b c` is symplectic. -/
theorem isSymplectic_weightedSphereTripleForm (a b c : ℤ) :
    (weightedSphereTripleForm a b c).IsSymplectic :=
  (isSymplectic_weightedSphereProdForm a b).prod (isSymplectic_weightedSphereForm c)

/-- Product Hamiltonian circle moment map on
`(WeightedSphere a × WeightedSphere b) × WeightedSphere c`. -/
def weightedSphereTripleMomentMap (a b c : ℤ)
    (x : (WeightedSphere a × WeightedSphere b) × WeightedSphere c) : ℝ :=
  weightedSphereProdMomentMap a b x.1 + weightedSphereMomentMap c x.2

@[simp, grind =]
theorem weightedSphereTripleMomentMap_apply (a b c : ℤ)
    (x : (WeightedSphere a × WeightedSphere b) × WeightedSphere c) :
    weightedSphereTripleMomentMap a b c x =
      weightedSphereProdMomentMap a b x.1 + weightedSphereMomentMap c x.2 := by rfl

/-- `weightedSphereTripleMomentMap a b c` is a Hamiltonian circle moment map for
`weightedSphereTripleForm a b c`. -/
theorem isCircleMomentMap_weightedSphereTripleMomentMap (a b c : ℤ) :
    IsCircleMomentMap (((𝓡 2).prod (𝓡 2)).prod (𝓡 2)) (weightedSphereTripleForm a b c)
      (weightedSphereTripleMomentMap a b c) :=
  (isCircleMomentMap_weightedSphereProdMomentMap a b).prod
    (isCircleMomentMap_weightedSphereMomentMap c)

/-- For nonzero weights `a, b, c ≠ 0`, `(WeightedSphere a × WeightedSphere b) × WeightedSphere c`
has discrete fixed locus. -/
theorem discreteTopology_fixedPoints_weightedSphereTriple {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    DiscreteTopology (MulAction.fixedPoints Circle
      ((WeightedSphere a × WeightedSphere b) × WeightedSphere c)) := by
  have : DiscreteTopology (MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b)) :=
    discreteTopology_fixedPoints_weightedSphereProd ha hb
  have : Finite (MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b)) :=
    finite_fixedPoints_of_discreteTopology ((𝓡 2).prod (𝓡 2)) inferInstance
  have : Finite (MulAction.fixedPoints Circle (WeightedSphere c)) :=
    finite_fixedPoints_weightedSphere hc
  let f : MulAction.fixedPoints Circle
        ((WeightedSphere a × WeightedSphere b) × WeightedSphere c) →
      MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) ×
        MulAction.fixedPoints Circle (WeightedSphere c) :=
    fun p ↦ (⟨p.1.1, ((mem_fixedPoints_prod_iff p.1).mp p.2).1⟩,
             ⟨p.1.2, ((mem_fixedPoints_prod_iff p.1).mp p.2).2⟩)
  have hf : Function.Injective f := fun p q h ↦
    Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.2.1) h))
  have : Finite (MulAction.fixedPoints Circle
      ((WeightedSphere a × WeightedSphere b) × WeightedSphere c)) :=
    Finite.of_injective f hf
  exact Finite.instDiscreteTopology

/-- **Genuine closed symplectic 6-manifold witness whose Hamiltonian circle moment map is NOT
index-increasing**: on `(WeightedSphere a × WeightedSphere b) × WeightedSphere c` with `0 < a`,
`0 < b`, and `a + b < c`, the fixed point `((N, N), S)` has Morse index `2` and moment value
`2π(c - a - b)`, while `((S, S), N)` has Morse index `4` and moment value `-2π(c - a - b)`. -/
theorem not_weightedSphereTripleMomentMap_indexIncreasing {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b < c) :
    ¬ (∀ p q : MulAction.fixedPoints Circle
        ((WeightedSphere a × WeightedSphere b) × WeightedSphere c),
        manifoldMorseIndex (((𝓡 2).prod (𝓡 2)).prod (𝓡 2))
            (weightedSphereTripleMomentMap a b c) p.1 <
          manifoldMorseIndex (((𝓡 2).prod (𝓡 2)).prod (𝓡 2))
            (weightedSphereTripleMomentMap a b c) q.1 →
          weightedSphereTripleMomentMap a b c p.1 <
            weightedSphereTripleMomentMap a b c q.1) := by
  intro hinc
  have hc : 0 < c := by omega
  let p₁ : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) :=
    ⟨(weightedSphereNorth a, weightedSphereNorth b),
      (mem_fixedPoints_prod_iff _).mpr
        ⟨weightedSphereNorth_mem_fixedPoints a, weightedSphereNorth_mem_fixedPoints b⟩⟩
  let q₁ : MulAction.fixedPoints Circle (WeightedSphere a × WeightedSphere b) :=
    ⟨(weightedSphereSouth a, weightedSphereSouth b),
      (mem_fixedPoints_prod_iff _).mpr
        ⟨weightedSphereSouth_mem_fixedPoints a, weightedSphereSouth_mem_fixedPoints b⟩⟩
  let p : MulAction.fixedPoints Circle
      ((WeightedSphere a × WeightedSphere b) × WeightedSphere c) :=
    ⟨(p₁.1, weightedSphereSouth c),
      (mem_fixedPoints_prod_iff _).mpr ⟨p₁.2, weightedSphereSouth_mem_fixedPoints c⟩⟩
  let q : MulAction.fixedPoints Circle
      ((WeightedSphere a × WeightedSphere b) × WeightedSphere c) :=
    ⟨(q₁.1, weightedSphereNorth c),
      (mem_fixedPoints_prod_iff _).mpr ⟨q₁.2, weightedSphereNorth_mem_fixedPoints c⟩⟩
  have hprod := manifoldMorseIndex_circleMomentMap_prod
    (n₁ := 2) (n₂ := 1) finrank_weightedSphereProd (by rw [finrank_euclideanSpace_fin])
    (isSymplectic_weightedSphereProdForm a b) (isCircleMomentMap_weightedSphereProdMomentMap a b)
    (isSymplectic_weightedSphereForm c) (isCircleMomentMap_weightedSphereMomentMap c)
  have hind_p : manifoldMorseIndex (((𝓡 2).prod (𝓡 2)).prod (𝓡 2))
      (weightedSphereTripleMomentMap a b c) p.1 = 2 := by
    change manifoldMorseIndex (((𝓡 2).prod (𝓡 2)).prod (𝓡 2))
      (fun x : (WeightedSphere a × WeightedSphere b) × WeightedSphere c ↦
        weightedSphereProdMomentMap a b x.1 + weightedSphereMomentMap c x.2)
      (p₁.1, weightedSphereSouth c) = 2
    rw [hprod p₁ ⟨weightedSphereSouth c, weightedSphereSouth_mem_fixedPoints c⟩,
      (manifoldMorseIndex_weightedSphereProd_eq ha hb p₁).1 rfl,
      manifoldMorseIndex_weightedSphereSouth hc]
  have hind_q : manifoldMorseIndex (((𝓡 2).prod (𝓡 2)).prod (𝓡 2))
      (weightedSphereTripleMomentMap a b c) q.1 = 4 := by
    change manifoldMorseIndex (((𝓡 2).prod (𝓡 2)).prod (𝓡 2))
      (fun x : (WeightedSphere a × WeightedSphere b) × WeightedSphere c ↦
        weightedSphereProdMomentMap a b x.1 + weightedSphereMomentMap c x.2)
      (q₁.1, weightedSphereNorth c) = 4
    have hq₁ := (manifoldMorseIndex_weightedSphereProd_eq ha hb q₁).2.2.2 rfl
    rw [hprod q₁ ⟨weightedSphereNorth c, weightedSphereNorth_mem_fixedPoints c⟩,
      hq₁, manifoldMorseIndex_weightedSphereNorth hc]
  have hlt := hinc p q (by rw [hind_p, hind_q]; decide)
  simp only [p, q, p₁, q₁, weightedSphereTripleMomentMap, weightedSphereProdMomentMap,
    weightedSphereMomentMap_north, weightedSphereMomentMap_south] at hlt
  have habcR : (a : ℝ) + (b : ℝ) < (c : ℝ) := by
    rw [← Int.cast_add, Int.cast_lt]
    exact habc
  nlinarith [Real.pi_pos, habcR]

end WeightedSphereTriple

end PaperLib.Geometry.Symplectic.HamiltonianCircle

end
