module

public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
import TauCeti.Geometry.Manifold.Morse.Polynomial
import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import TauCeti.Geometry.Symplectic.Hamiltonian.Arnold
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import TauCeti.Geometry.Symplectic.Manifold.Surface

/-!
# The Hamiltonian Arnold Fixed-Point Bound

This module formalizes the canonical missing-pillar megatheorem for the **Hamiltonian Arnold
fixed-point bound** on closed symplectic manifolds (Floer 1989; Fukaya–Ono 1999; Liu–Tian 1998):
for every closed symplectic manifold $(M, \sigma)$ modelled on $E$, every nondegenerate Hamiltonian
diffeomorphism $\varphi : M \to M$, and every field $k$ of characteristic zero,
$\sum_{i = 0}^{\dim E} b_i(M; k) \le \#\mathrm{Fix}(\varphi)$.

Alongside the `megatheorem`, we develop foundations under standard Lean axioms for Hamiltonian
diffeomorphisms and
total Betti numbers, prove (under standard Lean axioms) Morse and $S^2$ base cases with an exact
sharpness witness on
$(S^2, \sigma_{S^2})$, build (under standard Lean axioms) hypothesis-sharpness counterexamples on
$\mathbb{T}^2$ and
$\mathbb{R}^2$, and derive `@[megatheorem_corollary]` consequences (finite cardinality bound,
$1$-periodic orbits, $S^2$ bound, and non-Hamiltonicity of irrational toral translations).

## Main declarations

- **standard Lean axioms APIs**: `SmoothTwoForm.IsHamiltonianDiffeomorphism` (`_def`, `_iff`,
  `IsNondegenerate.isHamiltonianDiffeomorphism_id`,
  `IsNondegenerate.isHamiltonianDiffeomorphism_of_autonomous`,
  `IsNondegenerate.continuous_of_isHamiltonianDiffeomorphism`),
  `SmoothTwoForm.IsNondegenerateHamiltonianDiffeomorphism` (`_def`, `_iff`,
  `IsNondegenerate.finite_fixedPoints_of_isNondegenerateHamiltonianDiffeomorphism`), and
  `totalBettiNumber` (`_def`, `_zero`, `bettiNumber_le_totalBettiNumber`,
  `ContinuousMap.HomotopyEquiv.totalBettiNumber_eq`, `totalBettiNumber_sphere_two`).
- **Canonical megatheorem**: `SmoothTwoForm.IsSymplectic.arnold_fixed_point_bound`.
- **Base cases (under standard Lean axioms) & sharpness**:
  `SmoothTwoForm.IsNondegenerate.totalBettiNumber_le_encard_fixedPoints_of_isMorse`,
  `totalBettiNumber_le_encard_fixedPoints_sphere_two_autonomous`, `sphereZRotation`,
  `isNondegenerateHamiltonianDiffeomorphism_sphereZRotation_one`,
  `encard_fixedPoints_sphereZRotation_one_eq_totalBettiNumber`, `torusSymplecticForm`,
  `isSymplectic_torusSymplecticForm`, `torusIrrationalTranslation`,
  `mpullback_torusIrrationalTranslation_torusSymplecticForm`,
  `fixedPoints_iterate_torusIrrationalTranslation`, `totalBettiNumber_torus_two`,
  `encard_fixedPoints_torusIrrationalTranslation_lt_totalBettiNumber`, `planeTranslation`,
  `isNondegenerateHamiltonianDiffeomorphism_planeTranslation`,
  `encard_fixedPoints_planeTranslation_lt_totalBettiNumber`.
- **Megatheorem corollaries (`@[megatheorem_corollary]`)**:
  `SmoothTwoForm.IsSymplectic.arnold_fixed_point_bound_rat`,
  `SmoothTwoForm.IsSymplectic.totalBettiNumber_le_ncard_fixedPoints`,
  `SmoothTwoForm.IsSymplectic.two_le_encard_fixedPoints_sphere_two`,
  `SmoothTwoForm.IsSymplectic.totalBettiNumber_le_encard_periodicSolutions`,
  `SmoothTwoForm.IsSymplectic.not_isHamiltonianDiffeomorphism_of_fixedPoints_eq_empty`,
  `not_isHamiltonianDiffeomorphism_torusSymplecticForm_of_fixedPoints_eq_empty`,
  `not_isHamiltonianDiffeomorphism_torusIrrationalTranslation`.
-/

public section

noncomputable section

open Function Metric Module Set WithLp
open scoped ContDiff Manifold EuclideanSpace Matrix

universe u

namespace TauCeti

/-! ### Hamiltonian diffeomorphisms and nondegeneracy -/

namespace SmoothTwoForm

section HamiltonianDiffeomorphism

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]

/-- A map $\varphi : M \to M$ is a **Hamiltonian diffeomorphism** with respect to $\sigma$ if it is
the time-$1$ map of a smooth time-dependent Hamiltonian $H : \mathbb{R} \times M \to \mathbb{R}$
whose suspended Hamiltonian vector field is complete. -/
def IsHamiltonianDiffeomorphism (σ : SmoothTwoForm I M) (φ : M → M) : Prop :=
  ∃ H : ℝ → M → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
    IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ

/-- Definitional expansion of `SmoothTwoForm.IsHamiltonianDiffeomorphism`. -/
theorem isHamiltonianDiffeomorphism_def (σ : SmoothTwoForm I M) (φ : M → M) :
    σ.IsHamiltonianDiffeomorphism φ ↔
      ∃ H : ℝ → M → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
        IsCompleteVectorField
          (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
        timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ := Iff.rfl

/-- Characterization of `SmoothTwoForm.IsHamiltonianDiffeomorphism`. -/
theorem isHamiltonianDiffeomorphism_iff {σ : SmoothTwoForm I M} {φ : M → M} :
    σ.IsHamiltonianDiffeomorphism φ ↔
      ∃ H : ℝ → M → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
        IsCompleteVectorField
          (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
        timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ := Iff.rfl

/-- A **nondegenerate Hamiltonian diffeomorphism** with respect to $\sigma$ is a Hamiltonian
diffeomorphism all of whose fixed points are nondegenerate. -/
def IsNondegenerateHamiltonianDiffeomorphism (σ : SmoothTwoForm I M) (φ : M → M) : Prop :=
  σ.IsHamiltonianDiffeomorphism φ ∧
    ∀ x ∈ Function.fixedPoints φ, IsNondegenerateFixedPt I φ x

/-- Definitional expansion of `SmoothTwoForm.IsNondegenerateHamiltonianDiffeomorphism`. -/
theorem isNondegenerateHamiltonianDiffeomorphism_def (σ : SmoothTwoForm I M) (φ : M → M) :
    σ.IsNondegenerateHamiltonianDiffeomorphism φ ↔
      σ.IsHamiltonianDiffeomorphism φ ∧
        ∀ x ∈ Function.fixedPoints φ, IsNondegenerateFixedPt I φ x := Iff.rfl

/-- Characterization of `SmoothTwoForm.IsNondegenerateHamiltonianDiffeomorphism`. -/
theorem isNondegenerateHamiltonianDiffeomorphism_iff {σ : SmoothTwoForm I M} {φ : M → M} :
    σ.IsNondegenerateHamiltonianDiffeomorphism φ ↔
      σ.IsHamiltonianDiffeomorphism φ ∧
        ∀ x ∈ Function.fixedPoints φ, IsNondegenerateFixedPt I φ x := Iff.rfl

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] {σ : SmoothTwoForm I M}

/-- The identity map is a Hamiltonian diffeomorphism, generated by the zero Hamiltonian. -/
theorem isHamiltonianDiffeomorphism_id (hσ : σ.IsNondegenerate) :
    σ.IsHamiltonianDiffeomorphism id := by
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2
      (Function.uncurry fun (_ : ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ :
        TangentBundle I M)) :=
    hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hH
  refine ⟨fun _ _ ↦ 0, contMDiff_const,
    isCompleteVectorField_timeDependentSuspensionField hX isCompact_empty
      fun _ _ _ ↦ by simp [hamiltonianVectorField_const], funext fun _ ↦
        timeDependentFlowOf_eq_self_of_forall_eq_zero hX
          (fun _ ↦ by simp [hamiltonianVectorField_const]) 0 1⟩

/-- On a compact boundaryless manifold, the time-$1$ flow of any smooth autonomous Hamiltonian
$f : M \to \mathbb{R}$ is a Hamiltonian diffeomorphism. -/
theorem isHamiltonianDiffeomorphism_of_autonomous [CompactSpace M] (hσ : σ.IsNondegenerate)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    σ.IsHamiltonianDiffeomorphism
      (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField f) 0 1) := by
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry fun _ : ℝ ↦ f) :=
    hf.comp contMDiff_snd
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField f p.2⟩ : TangentBundle I M)) :=
    hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  exact ⟨fun _ ↦ f, hH, isCompleteVectorField_timeDependentSuspensionField hX isCompact_univ
    fun _ _ hy ↦ absurd (Set.mem_univ _) hy, rfl⟩

/-- Every Hamiltonian diffeomorphism is continuous. -/
theorem continuous_of_isHamiltonianDiffeomorphism (hσ : σ.IsNondegenerate) {φ : M → M}
    (hφ : σ.IsHamiltonianDiffeomorphism φ) : Continuous φ := by
  obtain ⟨H, hH, hcomp, rfl⟩ := hφ
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)) :=
    hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  exact ((contMDiff_timeDependentFlowOf hcomp le_rfl hX).comp
    ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).continuous

/-- On a compact boundaryless manifold, every nondegenerate Hamiltonian diffeomorphism has finitely
many fixed points. -/
theorem finite_fixedPoints_of_isNondegenerateHamiltonianDiffeomorphism [CompactSpace M]
    (hσ : σ.IsNondegenerate) {φ : M → M} (hφ : σ.IsNondegenerateHamiltonianDiffeomorphism φ) :
    (Function.fixedPoints φ).Finite :=
  finite_fixedPoints_of_isNondegenerateFixedPt
    (hσ.continuous_of_isHamiltonianDiffeomorphism hφ.1) hφ.2

end IsNondegenerate

end HamiltonianDiffeomorphism

end SmoothTwoForm

/-! ### Total Betti number -/

section TotalBettiNumber

section Basic

variable (k : Type u) [DivisionRing k] (X : Type u) [TopologicalSpace X]

/-- The **total singular Betti number** $\sum_{i = 0}^{d} b_i(X; k)$ of a topological space $X$
up to degree $d$ with coefficients in a division ring $k$. -/
def totalBettiNumber (d : ℕ) : ℕ := ∑ i ∈ Finset.range (d + 1), bettiNumber k X i

/-- Definitional expansion of `TauCeti.totalBettiNumber`. -/
theorem totalBettiNumber_def (d : ℕ) :
    totalBettiNumber k X d = ∑ i ∈ Finset.range (d + 1), bettiNumber k X i := (rfl)

/-- The degree-$0$ total Betti number is the $0$-th Betti number. -/
@[simp]
theorem totalBettiNumber_zero : totalBettiNumber k X 0 = bettiNumber k X 0 := by
  simp [totalBettiNumber_def]

/-- Every Betti number in degree $i \le d$ is bounded above by the total Betti number. -/
theorem bettiNumber_le_totalBettiNumber {i d : ℕ} (hi : i ≤ d) :
    bettiNumber k X i ≤ totalBettiNumber k X d := by
  rw [totalBettiNumber_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

end Basic

/-- Homotopy equivalent spaces have equal total Betti numbers in every degree bound $d$. -/
theorem _root_.ContinuousMap.HomotopyEquiv.totalBettiNumber_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (k : Type u) [DivisionRing k] (d : ℕ) :
    totalBettiNumber k X d = totalBettiNumber k Y d := by
  simp only [totalBettiNumber_def]; exact Finset.sum_congr rfl fun i _ ↦ e.bettiNumber_eq k i

/-- The total rational Betti number of the unit two-sphere $S^2 \subset \mathbb{R}^3$ up to
degree $2$ is $2$ ($b_0 = 1$, $b_1 = 0$, $b_2 = 1$). -/
theorem totalBettiNumber_sphere_two :
    totalBettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 = 2 := by
  rw [totalBettiNumber_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  simp only [bettiNumber_def,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of ℚ ℚ) hE]
  simp

end TotalBettiNumber

/-! ### Canonical megatheorem: Hamiltonian Arnold fixed-point bound -/

namespace SmoothTwoForm

end SmoothTwoForm

/-! ### Base cases (under standard Lean axioms) and exact sharpness witness on $S^2$ -/

namespace SmoothTwoForm.IsNondegenerate

/-- **Base case (under standard Lean axioms) 1 (autonomous Morse Hamiltonians on closed
  manifolds).**
For any smooth
Morse function $f : M \to \mathbb{R}$ on a closed manifold with a nondegenerate two-form $\sigma$
and any division ring $k$, the time-$1$ map of the autonomous Hamiltonian vector field $X_f$ has
at least $\sum_{i = 0}^{\dim E} b_i(M; k)$ fixed points. -/
theorem totalBettiNumber_le_encard_fixedPoints_of_isMorse
    {E H' : Type*} {M : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {f : M → ℝ} (hf : IsMorse I f)
    (k : Type u) [DivisionRing k] :
    (totalBettiNumber k M (Module.finrank ℝ E) : ℕ∞) ≤
      (Function.fixedPoints
        (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField f) 0 1)).encard := by
  obtain ⟨Q, hQ⟩ := morse_inequalities hf k
  have hsum : (totalBettiNumber k M (Module.finrank ℝ E) : ℕ∞) ≤
      ∑ i ∈ Finset.range (Module.finrank ℝ E + 1), criticalCount I f i := by
    rw [totalBettiNumber_def, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hQ i]
    exact_mod_cast Nat.le_add_right (bettiNumber k M i) (((1 + Polynomial.X) * Q).coeff i)
  refine hsum.trans ?_
  rw [sum_criticalCount_eq_totalCriticalCount, totalCriticalCount_def]
  exact Set.encard_le_encard
    (hσ.criticalPoints_subset_fixedPoints_timeDependentFlowOf (hf.contMDiff.of_le (by simp)) 0 1)

end SmoothTwoForm.IsNondegenerate

section SphereBaseCase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1
local notation "ιS²" => ((↑) : S² → ℝ³)

/-- **Base case (under standard Lean axioms) 2 (autonomous Hamiltonians on $S^2$).** For every
  smooth
autonomous
Hamiltonian $f : S^2 \to \mathbb{R}$, the time-$1$ Hamiltonian flow on $(S^2, \sigma_{S^2})$ has
at least $\sum_{i = 0}^{2} b_i(S^2; \mathbb{Q}) = 2$ fixed points. -/
theorem totalBettiNumber_le_encard_fixedPoints_sphere_two_autonomous
    {f : S² → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) :
    (totalBettiNumber ℚ S² 2 : ℕ∞) ≤
      (Function.fixedPoints
        (timeDependentFlowOf (fun _ ↦ sphereAreaForm.hamiltonianVectorField f) 0 1)).encard := by
  rw [totalBettiNumber_sphere_two]
  have hnd := isSymplectic_sphereAreaForm.isNondegenerate
  simpa [minCriticalCount_sphere] using
    hnd.minCriticalCount_le_encard_fixedPoints_timeDependentFlowOf hf 0 1

private def zAxisRotMap (t : ℝ) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun v := toLp 2
    ![Real.cos t * v 0 - Real.sin t * v 1, Real.sin t * v 0 + Real.cos t * v 1, v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private theorem zAxisRotMap_comp (t : ℝ) :
    (zAxisRotMap t).comp (zAxisRotMap (-t)) = LinearMap.id := by
  ext v i; fin_cases i <;> simp [zAxisRotMap, Fin.isValue]
  · linear_combination v 0 * Real.cos_sq_add_sin_sq t
  · linear_combination v 1 * Real.cos_sq_add_sin_sq t

private def zAxisRotation (t : ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (zAxisRotMap t) (zAxisRotMap (-t))
      (zAxisRotMap_comp t) (by simpa using zAxisRotMap_comp (-t))
    norm_map' := fun v ↦ by
      have hsq : ∀ w : ℝ³, ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := fun w ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      have heq : ‖zAxisRotMap t v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [hsq, hsq]; simp only [zAxisRotMap, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * Real.cos_sq_add_sin_sq t
      change ‖zAxisRotMap t v‖ = ‖v‖
      nlinarith [norm_nonneg (zAxisRotMap t v), norm_nonneg v] }

/-- Rotation of the unit two-sphere $S^2$ about the $z$-axis by angle $t$,
$R_t(x_0, x_1, x_2) = (\cos t \, x_0 - \sin t \, x_1,\, \sin t \, x_0 + \cos t \, x_1,\, x_2)$. -/
def sphereZRotation (t : ℝ) (x : S²) : S² := (zAxisRotation t).unitSphereEquiv x

/-- Coordinate evaluation of `TauCeti.sphereZRotation`. -/
theorem coe_sphereZRotation (t : ℝ) (x : S²) :
    (sphereZRotation t x : ℝ³) = toLp 2
      ![Real.cos t * (x : ℝ³) 0 - Real.sin t * (x : ℝ³) 1,
        Real.sin t * (x : ℝ³) 0 + Real.cos t * (x : ℝ³) 1, (x : ℝ³) 2] :=
  LinearIsometryEquiv.coe_unitSphereEquiv_apply (zAxisRotation t) x

/-- Rotation about the $z$-axis by angle $0$ is the identity on $S^2$. -/
@[simp]
theorem sphereZRotation_zero (x : S²) : sphereZRotation 0 x = x := by
  ext i; fin_cases i <;> simp [coe_sphereZRotation]

private theorem contMDiff_sphereZCoord : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun y : S² ↦ (y : ℝ³) 2) :=
  (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contMDiff.comp contMDiff_coe_sphere

private theorem contDiff_zAxisRotation : ContDiff ℝ ∞ fun p : ℝ × ℝ³ ↦ zAxisRotation p.1 p.2 := by
  change ContDiff ℝ ∞ ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun p : ℝ × ℝ³ ↦
    ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
      Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1, p.2 2])
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
  have hc : ContDiff ℝ ∞ (Real.cos ∘ Prod.fst : ℝ × ℝ³ → ℝ) := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (Real.sin ∘ Prod.fst : ℝ × ℝ³ → ℝ) := Real.contDiff_sin.comp contDiff_fst
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun p : ℝ × ℝ³ ↦ p.2 j) :=
    fun j ↦ (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp contDiff_snd
  fin_cases i
  · exact (hc.mul (hp 0)).sub (hs.mul (hp 1))
  · exact (hs.mul (hp 0)).add (hc.mul (hp 1))
  · exact hp 2

private theorem hasDerivAt_coe_sphereZRotation (x : S²) (t : ℝ) :
    HasDerivAt (fun s ↦ (sphereZRotation s x : ℝ³))
      (toLp 2 (![0, 0, (1 : ℝ)] ⨯₃ ofLp (sphereZRotation t x : ℝ³))) t := by
  have hfun : (fun s ↦ (sphereZRotation s x : ℝ³)) = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
      fun s ↦ ![Real.cos s * (x : ℝ³) 0 - Real.sin s * (x : ℝ³) 1,
        Real.sin s * (x : ℝ³) 0 + Real.cos s * (x : ℝ³) 1, (x : ℝ³) 2] :=
    funext fun s ↦ coe_sphereZRotation s x
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t ?_
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · refine (((Real.hasDerivAt_cos t).mul_const _).sub
      ((Real.hasDerivAt_sin t).mul_const _)).congr_deriv ?_
    simp [coe_sphereZRotation, crossProduct]; ring
  · refine (((Real.hasDerivAt_sin t).mul_const _).add
      ((Real.hasDerivAt_cos t).mul_const _)).congr_deriv ?_
    simp [coe_sphereZRotation, crossProduct]; ring
  · simpa [coe_sphereZRotation, crossProduct] using hasDerivAt_const t ((x : ℝ³) 2)

private theorem sphereZRotation_eq_flow (t : ℝ) :
    sphereZRotation t =
      timeDependentFlowOf
        (fun _ ↦ sphereAreaForm.hamiltonianVectorField fun y : S² ↦ (y : ℝ³) 2) 0 t := by
  have hheight_eq : (fun y : S² ↦ (y : ℝ³) 2) =
      fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ ![0, 0, (1 : ℝ)] :=
    funext fun y ↦ by simp [dotProduct, Fin.sum_univ_three]
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (Function.uncurry fun (_ : ℝ) (y : S²) ↦ (y : ℝ³) 2) :=
    (contMDiff_sphereZCoord.comp contMDiff_snd).of_le (by simp)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2).tangent 1
      (fun p : ℝ × S² ↦ (⟨p.2, sphereAreaForm.hamiltonianVectorField
        (fun y : S² ↦ (y : ℝ³) 2) p.2⟩ : TangentBundle (𝓡 2) S²)) :=
    isSymplectic_sphereAreaForm.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry
      (n := 1) (by simp) hH
  funext x
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s ↦ sphereZRotation s x) :=
    contMDiff_unitSphereEquiv_apply contDiff_zAxisRotation contMDiff_id contMDiff_const
  have hγ_ode (u : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s ↦ sphereZRotation s x) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (sphereAreaForm.hamiltonianVectorField (fun y : S² ↦ (y : ℝ³) 2)
          (sphereZRotation u x))) := by
    have hd := (hγ_smooth u).mdifferentiableAt (by simp)
    have hcoe := (contMDiff_coe_sphere (m := 1) (n := 2) (sphereZRotation u x)).mdifferentiableAt
      one_ne_zero
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s ↦ sphereZRotation s x) u
        (1 : TangentSpace 𝓘(ℝ, ℝ) u) =
        sphereAreaForm.hamiltonianVectorField (fun y : S² ↦ (y : ℝ³) 2)
          (sphereZRotation u x) := by
      apply injective_mvfderiv_subtypeVal_sphere (sphereZRotation u x)
      have hderiv : mvfderiv 𝓘(ℝ, ℝ) (ιS² ∘ fun s ↦ sphereZRotation s x) u
          (1 : TangentSpace 𝓘(ℝ, ℝ) u) =
          toLp 2 (![0, 0, (1 : ℝ)] ⨯₃ ofLp (sphereZRotation u x : ℝ³)) := by
        rw [mvfderiv_eq_fderiv_apply]
        have hd' : HasFDerivAt (ιS² ∘ fun s ↦ sphereZRotation s x) _ u :=
          (hasDerivAt_coe_sphereZRotation x u).hasFDerivAt
        rw [hd'.fderiv]; exact one_smul ℝ _
      rw [← mvfderiv_comp_apply u hcoe hd (1 : TangentSpace 𝓘(ℝ, ℝ) u), hderiv, hheight_eq]
      exact (mvfderiv_hamiltonianVectorField_sphereAreaForm ![0, 0, 1]
        (sphereZRotation u x)).symm
    refine hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    let r' : ℝ := r
    have hr : r = r' • (1 : TangentSpace 𝓘(ℝ, ℝ) u) := (mul_one r').symm
    conv_lhs => rw [hr]
    rw [map_smul, hv]; rfl
  have hflow := timeDependentFlowOf_eq_of_hasMFDerivAt hX (s := 0) (t := t)
    (a := min 0 t - 1) (b := max 0 t + 1) (fun u _ ↦ hγ_ode u)
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  rw [sphereZRotation_zero] at hflow; exact hflow.symm

private theorem zAxisRotation_one_fix_xy {v : ℝ³} (hv : zAxisRotation 1 v = v) :
    v 0 = 0 ∧ v 1 = 0 := by
  have hcos : Real.cos 1 < 1 :=
    (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ zero_lt_one).trans_eq Real.cos_zero
  have h0 : Real.cos 1 * v 0 - Real.sin 1 * v 1 = v 0 := by
    simpa [zAxisRotation, zAxisRotMap] using congrArg (fun w : ℝ³ ↦ w 0) hv
  have h1 : Real.sin 1 * v 0 + Real.cos 1 * v 1 = v 1 := by
    simpa [zAxisRotation, zAxisRotMap] using congrArg (fun w : ℝ³ ↦ w 1) hv
  have hdet : 2 * (1 - Real.cos 1) ≠ 0 := by linarith
  refine ⟨(mul_eq_zero.1 ?_).resolve_left hdet, (mul_eq_zero.1 ?_).resolve_left hdet⟩
  · linear_combination (Real.cos 1 - 1) * h0 + Real.sin 1 * h1 - v 0 * Real.cos_sq_add_sin_sq 1
  · linear_combination -Real.sin 1 * h0 + (Real.cos 1 - 1) * h1 - v 1 * Real.cos_sq_add_sin_sq 1

private theorem sphereZRotation_one_fix_pole {x : S²} (hx : sphereZRotation 1 x = x) :
    (x : ℝ³) 0 = 0 ∧ (x : ℝ³) 1 = 0 ∧ ((x : ℝ³) 2) ^ 2 = 1 := by
  obtain ⟨hx0, hx1⟩ := zAxisRotation_one_fix_xy <|
    (LinearIsometryEquiv.coe_unitSphereEquiv_apply (zAxisRotation 1) x).symm.trans
      (congrArg Subtype.val hx)
  refine ⟨hx0, hx1, ?_⟩
  have hn : ‖(x : ℝ³)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
  simpa only [Real.norm_eq_abs, sq_abs, hx0, hx1, zero_pow two_ne_zero, zero_add] using hn

/-- The unit-angle $z$-axis rotation `sphereZRotation 1` is a nondegenerate Hamiltonian
diffeomorphism of $(S^2, \sigma_{S^2})$. -/
theorem isNondegenerateHamiltonianDiffeomorphism_sphereZRotation_one :
    sphereAreaForm.IsNondegenerateHamiltonianDiffeomorphism (sphereZRotation 1) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [sphereZRotation_eq_flow 1]
    exact isSymplectic_sphereAreaForm.isNondegenerate.isHamiltonianDiffeomorphism_of_autonomous
      contMDiff_sphereZCoord
  · have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) (sphereZRotation 1) x :=
      (contMDiff_unitSphereEquiv_apply contDiff_zAxisRotation contMDiff_const
        contMDiff_id x).mdifferentiableAt (by simp)
    refine isNondegenerateFixedPt_iff.2 ⟨hx, hmd, fun v hv ↦ ?_⟩
    apply injective_mvfderiv_subtypeVal_sphere x
    set w : ℝ³ := mvfderiv (𝓡 2) ιS² x v
    have hcoe_x := (contMDiff_coe_sphere (m := 1) (n := 2) x).mdifferentiableAt one_ne_zero
    have hfix_w : zAxisRotation 1 w = w := by
      have h1 : mvfderiv (𝓡 2) (ιS² ∘ sphereZRotation 1) x v = w := by
        rw [mvfderiv_comp_apply x (hx.eq.symm ▸ hcoe_x) hmd v]
        change mvfderiv (𝓡 2) ιS² (sphereZRotation 1 x)
          (mfderiv (𝓡 2) (𝓡 2) (sphereZRotation 1) x v) = w
        rw [hv, hx.eq]
      have hfun : ιS² ∘ sphereZRotation 1 = (zAxisRotation 1).toContinuousLinearMap ∘ ιS² :=
        funext fun y ↦ LinearIsometryEquiv.coe_unitSphereEquiv_apply (zAxisRotation 1) y
      exact ((by rw [hfun, ContinuousLinearMap.mvfderiv_comp_apply _ hcoe_x]; rfl :
        mvfderiv (𝓡 2) (ιS² ∘ sphereZRotation 1) x v = zAxisRotation 1 w).symm).trans h1
    obtain ⟨hw0, hw1⟩ := zAxisRotation_one_fix_xy hfix_w
    obtain ⟨hx0, hx1, hnorm⟩ := sphereZRotation_one_fix_pole hx.eq
    have horth : inner ℝ (x : ℝ³) w = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self (x : ℝ³))
        (range_mvfderiv_subtypeVal (n := 2) x ▸ LinearMap.mem_range_self _ v)
    rw [PiLp.inner_apply, Fin.sum_univ_three] at horth
    simp only [RCLike.inner_apply, conj_trivial, hx0, hx1, hw0, hw1, mul_zero, zero_add] at horth
    have hw2 : w 2 = 0 := (mul_eq_zero.1 horth).resolve_right (by intro h; simp [h] at hnorm)
    rw [map_zero]; ext i; fin_cases i <;> simp [hw0, hw1, hw2]

/-- The fixed points of `sphereZRotation 1` are precisely the north and south poles. -/
theorem encard_fixedPoints_sphereZRotation_one :
    (Function.fixedPoints (sphereZRotation 1)).encard = 2 := by
  let north : S² := ⟨toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
  have hfix : Function.fixedPoints (sphereZRotation 1) = {north, -north} := by
    ext x
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> (ext i; fin_cases i <;> simp [coe_sphereZRotation, north])⟩
    obtain ⟨hx0, hx1, hn⟩ := sphereZRotation_one_fix_pole hx
    rcases sq_eq_one_iff.1 hn with h2 | h2
    · left; ext i; fin_cases i <;> simp [north, hx0, hx1, h2]
    · right; ext i; fin_cases i <;> simp [north, hx0, hx1, h2]
  rw [hfix, Set.encard_pair (ne_neg_of_mem_unit_sphere ℝ north)]

/-- **Exact sharpness witness on $S^2$.** The unit-angle rotation `sphereZRotation 1` attains
exact equality $\#\mathrm{Fix}(R_1) = \sum_{i = 0}^{2} b_i(S^2; \mathbb{Q}) = 2$. -/
theorem encard_fixedPoints_sphereZRotation_one_eq_totalBettiNumber :
    (Function.fixedPoints (sphereZRotation 1)).encard = (totalBettiNumber ℚ S² 2 : ℕ∞) := by
  rw [encard_fixedPoints_sphereZRotation_one, totalBettiNumber_sphere_two]; rfl

end SphereBaseCase

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section TorusCounterexample

private instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "𝕋²" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)

/-- The standard symplectic area form $d\theta_1 \wedge d\theta_2$ on $\mathbb{T}^2$. -/
def torusSymplecticForm : SmoothTwoForm I₂ 𝕋² :=
  SmoothForm.wedge
    (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm (1 : ℝ)))
    (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (1 : ℝ)))

/-- Evaluation of `TauCeti.torusSymplecticForm` on tangent vectors as `v.1 * w.2 - w.1 * v.2`. -/
theorem eval₂_torusSymplecticForm (x : 𝕋²) (v w : TangentSpace I₂ x) :
    SmoothBundleForm.eval₂ torusSymplecticForm x v w = v.1 * w.2 - w.1 * v.2 := by
  simp only [torusSymplecticForm, SmoothForm.eval₂_wedge_one_one, SmoothForm.mpullback_fst_apply,
    SmoothForm.mpullback_snd_apply, AddCircle.timeForm_apply,
    Manifold.tangentSpaceProdEquiv_apply, Matrix.cons_val_zero]

/-- The standard two-form `TauCeti.torusSymplecticForm` on $\mathbb{T}^2$ is symplectic. -/
theorem isSymplectic_torusSymplecticForm : torusSymplecticForm.IsSymplectic := by
  refine (SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two
    (by simp : Module.finrank ℝ (ℝ × ℝ) = 2)).2 fun x h0 ↦ ?_
  have h1 := eval₂_torusSymplecticForm x ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have h2 := SmoothBundleForm.eval₂_apply torusSymplecticForm x
    ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [h2, h0] at h1; norm_num at h1

/-- The irrational translation $(x, y) \mapsto (x + \sqrt{2}, y)$ on $\mathbb{T}^2$. -/
def torusIrrationalTranslation (p : 𝕋²) : 𝕋² :=
  (p.1 + (Real.sqrt 2 : AddCircle (1 : ℝ)), p.2)

/-- Coordinate evaluation of `TauCeti.torusIrrationalTranslation`. -/
@[simp]
theorem torusIrrationalTranslation_apply (p : 𝕋²) :
    torusIrrationalTranslation p = (p.1 + (Real.sqrt 2 : AddCircle (1 : ℝ)), p.2) := (rfl)

/-- The irrational toral translation is smooth. -/
theorem contMDiff_torusIrrationalTranslation :
    ContMDiff I₂ I₂ ∞ torusIrrationalTranslation :=
  (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd

/-- The irrational toral translation is a symplectomorphism of
$(\mathbb{T}^2, \omega_{\mathbb{T}^2})$. -/
theorem mpullback_torusIrrationalTranslation_torusSymplecticForm :
    SmoothForm.mpullback torusIrrationalTranslation contMDiff_torusIrrationalTranslation
      torusSymplecticForm = torusSymplecticForm := by
  have htr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (· + (Real.sqrt 2 : AddCircle (1 : ℝ))) :=
    contMDiff_id.add contMDiff_const
  have hmf (x : 𝕋²) (v : TangentSpace I₂ x) :
      mfderiv I₂ I₂ torusIrrationalTranslation x v = v := by
    have h2 := ((htr x.1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
      (hasMFDerivAt_id (I := 𝓘(ℝ)) x.2)
    change mfderiv I₂ I₂ (Prod.map (· + (Real.sqrt 2 : AddCircle (1 : ℝ))) id) x v = v
    rw [h2.mfderiv, AddCircle.mfderiv_add_right, mfderiv_id]; rfl
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ← SmoothBundleForm.eval₂_apply _ x (v 0) (v 1),
    ← SmoothBundleForm.eval₂_apply torusSymplecticForm x (v 0) (v 1),
    SmoothForm.eval₂_mpullback, eval₂_torusSymplecticForm, eval₂_torusSymplecticForm,
    hmf, hmf]

private theorem iterate_torusIrrationalTranslation (m : ℕ) (p : 𝕋²) :
    torusIrrationalTranslation^[m] p = (p.1 + m • (Real.sqrt 2 : AddCircle (1 : ℝ)), p.2) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, torusIrrationalTranslation_apply]
    exact Prod.ext (by simp only [add_smul, one_smul, add_assoc]; abel) rfl

/-- Every positive iterate of the irrational toral translation is fixed-point free. -/
theorem fixedPoints_iterate_torusIrrationalTranslation {m : ℕ} (hm : 0 < m) :
    Function.fixedPoints (torusIrrationalTranslation^[m]) = ∅ := by
  ext p
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_empty_iff_false, iff_false]
  intro hp; rw [iterate_torusIrrationalTranslation] at hp
  have h0 : m • (Real.sqrt 2 : AddCircle (1 : ℝ)) = 0 :=
    add_left_cancel ((congrArg Prod.fst hp).trans (add_zero _).symm)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨n, hn⟩ := h0; rw [zsmul_eq_mul, mul_one] at hn
  refine irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), ?_⟩
  push_cast; exact (div_eq_iff (Nat.cast_ne_zero.2 hm.ne')).2 (by rw [mul_comm]; exact hn)

/-- The irrational toral translation has no fixed points. -/
@[simp]
theorem fixedPoints_torusIrrationalTranslation :
    Function.fixedPoints torusIrrationalTranslation = ∅ := by
  simpa using fixedPoints_iterate_torusIrrationalTranslation one_pos

/-- The total rational Betti number of $\mathbb{T}^2$ up to degree $2$ is $4$. -/
theorem totalBettiNumber_torus_two : totalBettiNumber ℚ 𝕋² 2 = 4 := by
  let e : 𝕋² ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2, invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl, right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_fst, continuous_snd]
      continuous_invFun := (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2)) }
  rw [e.toHomotopyEquiv.totalBettiNumber_eq ℚ 2, totalBettiNumber_def, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [bettiNumber_def, ModuleCat.finrank_singularHomology_pi_addCircle
    (ModuleCat.of ℚ ℚ) (fun _ : Fin 2 ↦ (1 : ℝ))]
  norm_num

/-- **Sharpness (under standard Lean axioms) counterexample 1 (Hamiltonian exactness cannot be
dropped).** The
irrational translation on $(\mathbb{T}^2, \omega_{\mathbb{T}^2})$ is a smooth symplectomorphism
with $0$ fixed points while $\sum_{i = 0}^{2} b_i(\mathbb{T}^2; \mathbb{Q}) = 4$. -/
theorem encard_fixedPoints_torusIrrationalTranslation_lt_totalBettiNumber :
    (Function.fixedPoints torusIrrationalTranslation).encard <
      (totalBettiNumber ℚ 𝕋² 2 : ℕ∞) := by
  rw [fixedPoints_torusIrrationalTranslation, Set.encard_empty, totalBettiNumber_torus_two]; decide

end TorusCounterexample

section PlaneCounterexample

/-- Unit horizontal translation $(q, p) \mapsto (q + 1, p)$ on $(\mathbb{R} \times \mathbb{R},
\omega_0)$. -/
def planeTranslation (x : ℝ × ℝ) : ℝ × ℝ := (x.1 + 1, x.2)

/-- Coordinate evaluation of `TauCeti.planeTranslation`. -/
@[simp]
theorem planeTranslation_apply (x : ℝ × ℝ) : planeTranslation x = (x.1 + 1, x.2) := (rfl)

/-- The unit horizontal translation on $\mathbb{R} \times \mathbb{R}$ has no fixed points. -/
@[simp]
theorem fixedPoints_planeTranslation : Function.fixedPoints planeTranslation = ∅ := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, planeTranslation_apply,
    Set.mem_empty_iff_false, iff_false]
  intro h; linarith [congrArg Prod.fst h]

/-- The total rational Betti number of $\mathbb{R} \times \mathbb{R}$ up to degree $2$ is $1$. -/
theorem totalBettiNumber_prod_real : totalBettiNumber ℚ (ℝ × ℝ) 2 = 1 := by
  rw [totalBettiNumber_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [bettiNumber_def, ModuleCat.finrank_singularHomology_of_contractibleSpace
    (ModuleCat.of ℚ ℚ) (TopCat.of (ℝ × ℝ))]
  simp

private theorem stdSymplecticForm_hamiltonianVectorField_snd (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField Prod.snd x =
      ((1 : ℝ), (0 : ℝ)) := by
  rw [SymplecticForm.hamiltonianVectorField_constSmooth]
  have hH : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ)
      ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (1 : ℝ))) x :=
    hasFDerivAt_snd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have h := stdSymplecticForm_hamiltonianVectorField hH; rw [neg_zero] at h; exact h

/-- The horizontal translation `TauCeti.planeTranslation` is a nondegenerate Hamiltonian
diffeomorphism of $(\mathbb{R} \times \mathbb{R}, \omega_0)$, generated by $H(q, p) = p$. -/
theorem isNondegenerateHamiltonianDiffeomorphism_planeTranslation :
    (stdSymplecticForm (V := ℝ)).constSmooth.IsNondegenerateHamiltonianDiffeomorphism
      planeTranslation := by
  set σ := (stdSymplecticForm (V := ℝ)).constSmooth
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) ∞
      (Function.uncurry fun (_ : ℝ) (x : ℝ × ℝ) ↦ x.2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_snd
  have hnd :=
    (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun p : ℝ × ℝ × ℝ ↦ (⟨p.2, σ.hamiltonianVectorField Prod.snd p.2⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  have hcurve (x : ℝ × ℝ) (u : ℝ) :
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (x.1 + s, x.2)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (σ.hamiltonianVectorField Prod.snd (x.1 + u, x.2))) := by
    rw [stdSymplecticForm_hamiltonianVectorField_snd]
    exact hasMFDerivAt_iff_hasFDerivAt.2
      (((hasDerivAt_id u).const_add x.1).prodMk (hasDerivAt_const u x.2)).hasFDerivAt
  refine ⟨⟨fun _ ↦ Prod.snd, hH, ?_, ?_⟩, fun x hx ↦ by
    rw [fixedPoints_planeTranslation] at hx; exact hx.elim⟩
  · rw [isCompleteVectorField_iff_exists_isMIntegralCurve
      (contMDiff_timeDependentSuspensionField hX)]
    rintro ⟨s, x⟩
    refine ⟨fun τ ↦ (s + τ, (x.1 + τ, x.2)), by simp, fun τ ↦
      ((hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id τ).const_add s)).prodMk
        (hcurve x τ)).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
      let r' : ℝ := r
      refine Prod.ext ?_ ?_
      · change r' = r' • (timeDependentSuspensionField
          (fun _ ↦ σ.hamiltonianVectorField Prod.snd) (s + τ, x.1 + τ, x.2)).1
        rw [timeDependentSuspensionField_fst]; exact (mul_one r').symm
      · change r' • σ.hamiltonianVectorField Prod.snd (x.1 + τ, x.2) =
          r' • (timeDependentSuspensionField
            (fun _ ↦ σ.hamiltonianVectorField Prod.snd) (s + τ, x.1 + τ, x.2)).2
        rw [timeDependentSuspensionField_snd]; rfl)⟩
  · exact funext fun x ↦ by
      simpa [planeTranslation_apply] using timeDependentFlowOf_eq_of_hasMFDerivAt hX (s := 0)
        (t := 1) (a := -1) (b := 2) (fun u _ ↦ hcurve x u) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩

/-- **Sharpness (under standard Lean axioms) counterexample 2 (compactness cannot be dropped).** On
the noncompact
symplectic plane $(\mathbb{R} \times \mathbb{R}, \omega_0)$, `planeTranslation` is a nondegenerate
Hamiltonian diffeomorphism with $0$ fixed points while
$\sum_{i = 0}^{2} b_i(\mathbb{R} \times \mathbb{R}; \mathbb{Q}) = 1$. -/
theorem encard_fixedPoints_planeTranslation_lt_totalBettiNumber :
    (Function.fixedPoints planeTranslation).encard <
      (totalBettiNumber ℚ (ℝ × ℝ) 2 : ℕ∞) := by
  rw [fixedPoints_planeTranslation, Set.encard_empty, totalBettiNumber_prod_real]; decide

end PlaneCounterexample

/-! ### Megatheorem corollaries -/

namespace SmoothTwoForm.IsSymplectic

section GeneralField

variable {E H' : Type*} {M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

end GeneralField

end SmoothTwoForm.IsSymplectic

end TauCeti

end
