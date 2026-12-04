/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
import PaperLib.Analysis.Pseudodifferential.SphericalMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Wodzicki Residue and Second-Order Laplace-Type Symbol Calculus

Spherical moment identities on unit spheres `S^{n-1} ⊆ ℝⁿ`, normal-coordinate symbol jets for
second-order differential operators and Laplace-type operators on finite-dimensional complex vector
bundles over closed Riemannian manifolds, Levi-Civita curvature bridges, and the Gilkey–Wodzicki
residue trace formulas for `Wres(O L^{-m})` and `Wres(E L^{-m+1})`.

## Main declarations

- Spherical moments: `WodzickiResidue.unitSphereArea`, `WodzickiResidue.unitSphereArea_zero`,
  `WodzickiResidue.unitSphereArea_pos`, `WodzickiResidue.unitSphereArea_two`,
  `WodzickiResidue.unitSphereArea_four`, `WodzickiResidue.unitSphereArea_six`,
  `WodzickiResidue.integral_sphere_coord_two`, `WodzickiResidue.integral_sphere_coord_four`.
- Normal-coordinate symbol jets & curvature bridge:
  `WodzickiResidue.SecondOrderSymbolJet`, `WodzickiResidue.LaplaceSymbolJet`,
  `WodzickiResidue.LaplaceSymbolJet.invPowerSubprincipal`,
  `WodzickiResidue.LaplaceSymbolJet.invPowerSubsubprincipalEven`,
  `WodzickiResidue.LaplaceSymbolJet.compResidueSymbol`,
  `WodzickiResidue.LaplaceSymbolJet.ofLeviCivita`,
  `WodzickiResidue.LaplaceSymbolJet.laplaceBeltramiJet`.
- Wodzicki residue & Gilkey–Wodzicki formulas:
  `WodzickiResidue.SecondOrderSymbolJet.IsContinuous`,
  `WodzickiResidue.LaplaceSymbolJet.IsContinuous`,
  `WodzickiResidue.wodzickiDensity`, `WodzickiResidue.wodzickiDensity_eq`,
  `WodzickiResidue.wodzickiDensity_integrable`, `WodzickiResidue.wodzickiResidue`,
  `WodzickiResidue.wodzickiResidue_of_finrank`, `WodzickiResidue.wodzickiResidue_eq_of_finrank`,
  `WodzickiResidue.wodzickiResidue_eq`, `WodzickiResidue.wodzickiResidue_zeroOrder_of_finrank`,
  `WodzickiResidue.wodzickiResidue_zeroOrder`, `WodzickiResidue.wodzickiDensity_sub_trace`,
  `WodzickiResidue.wodzickiResidue_sub_trace`.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Set Finset
open scoped BigOperators Manifold RealInnerProductSpace ContDiff

namespace WodzickiResidue

/-! ### 1. Unit-sphere surface area and isotropic fourth moments -/

/-- Surface area `ν_{n-1} = \mathrm{Vol}(S^{n-1})` of the unit sphere in `ℝⁿ` (`n ≥ 1`), defined
via `TauCeti.roundSphereVolume (n - 1)`, and guarded to `0` for `n = 0`. -/
def unitSphereArea (n : ℕ) : ℝ :=
  if n = 0 then 0 else TauCeti.roundSphereVolume (n - 1)

/-- Unfolding lemma for `unitSphereArea`. -/
theorem unitSphereArea_def (n : ℕ) :
    unitSphereArea n = if n = 0 then 0 else TauCeti.roundSphereVolume (n - 1) := by
  rw [unitSphereArea]

@[simp]
theorem unitSphereArea_zero : unitSphereArea 0 = 0 := by
  simp [unitSphereArea_def]

theorem unitSphereArea_of_pos {n : ℕ} (hn : 1 ≤ n) :
    unitSphereArea n = TauCeti.roundSphereVolume (n - 1) := by
  simp [unitSphereArea_def, show n ≠ 0 by omega]

/-- Positivity of `unitSphereArea n` for `n ≥ 1`. -/
theorem unitSphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitSphereArea n := by
  rw [unitSphereArea_of_pos hn]
  exact TauCeti.roundSphereVolume_pos (n - 1)

/-- Area of the unit circle `S¹ ⊆ ℝ²`: `ν₁ = 2π`. -/
@[simp]
theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi := by
  rw [unitSphereArea_of_pos (by omega), TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num [Real.Gamma_one]

/-- Area of the unit 3-sphere `S³ ⊆ ℝ⁴`: `ν₃ = 2π²`. -/
@[simp]
theorem unitSphereArea_four : unitSphereArea 4 = 2 * Real.pi ^ 2 := by
  rw [unitSphereArea_of_pos (by omega), TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num [Real.Gamma_two]

/-- Area of the unit 5-sphere `S⁵ ⊆ ℝ⁶`: `ν₅ = π³`. -/
@[simp]
theorem unitSphereArea_six : unitSphereArea 6 = Real.pi ^ 3 := by
  rw [unitSphereArea_of_pos (by omega), TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h3 : (((6 - 1 : ℕ) : ℝ) + 1) / 2 = 3 := by norm_num
  rw [h3, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private theorem sphereArea_eq_unitSphereArea {n : ℕ} (hn : 1 ≤ n) :
    KineticTransport.sphereArea n = unitSphereArea n := by
  rw [KineticTransport.sphereArea_eq hn, unitSphereArea_of_pos hn,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have : n - 1 + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast this
  rw [hsub]

private theorem sphereMeasure_univ_eq {n : ℕ} (hn : 1 ≤ n) :
    KineticTransport.sphereMeasure n Set.univ = ENNReal.ofReal (unitSphereArea n) := by
  have h := sphereArea_eq_unitSphereArea hn
  rw [KineticTransport.sphereArea_def, Measure.real] at h
  have hfin : KineticTransport.sphereMeasure n Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, h]

/-- **Isotropic fourth spherical moment**: for `n ≥ 2`, integrating `ξ_a ξ_b ξ_c ξ_d` over the
unit sphere `S^{n-1} ⊆ ℝⁿ` yields `(ν_{n-1} / (n (n + 2))) (δ_{ab} δ_{cd} + δ_{ac} δ_{bd} +
δ_{ad} δ_{bc})`. -/
theorem integral_sphere_coord_four {n : ℕ} (hn : 2 ≤ n) (a b c d : Fin n) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u.val a * u.val b * u.val c * u.val d ∂KineticTransport.sphereMeasure n =
      (unitSphereArea n / ((n : ℝ) * ((n : ℝ) + 2))) *
        ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
         (if a = c then 1 else 0) * (if b = d then 1 else 0) +
         (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by
  have hn1 : 1 ≤ n := by omega
  have hunif : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (ENNReal.ofReal (unitSphereArea n))⁻¹ • KineticTransport.sphereMeasure n := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, ← KineticTransport.sphereMeasure_def,
      sphereMeasure_univ_eq hn1]
  have h := SphericalMoments.expect_uniformSphere_coord_four hn a b c d
  rw [hunif, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (unitSphereArea_pos hn1).le, smul_eq_mul] at h
  have hpos := (unitSphereArea_pos hn1).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hpos] at h
  rw [h]; ring

/-- **Isotropic second spherical moment**: for `n ≥ 1`, integrating `ξ_a ξ_b` over `S^{n-1}` yields
`(ν_{n-1} / n) δ_{ab}`. -/
theorem integral_sphere_coord_two {n : ℕ} (hn : 1 ≤ n) (a b : Fin n) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u.val a * u.val b ∂KineticTransport.sphereMeasure n =
      if a = b then unitSphereArea n / (n : ℝ) else 0 := by
  simpa only [sphereArea_eq_unitSphereArea hn] using
    KineticTransport.integral_sphere_coord_mul_coord hn a b

/-! ### 2. Normal-coordinate symbol jets and curvature bridge -/

/-- Normal-coordinate second-order differential operator symbol jet
`σ(O)(0, ξ) = F^{ab} ξ_a ξ_b + i G^a ξ_a + H` on a finite-dimensional complex normed bundle
fiber `F`, with symmetric principal coefficients `F^{ab} = F^{ba}`. -/
@[ext]
structure SecondOrderSymbolJet (n : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] where
  /-- Leading second-order symbol coefficients `F^{ab}`. -/
  principal : Fin n → Fin n → (F →ₗ[ℂ] F)
  /-- Symmetry `F^{ab} = F^{ba}`. -/
  principal_symm : ∀ a b, principal a b = principal b a
  /-- Subprincipal first-order symbol coefficients `G^a`. -/
  subprincipal : Fin n → (F →ₗ[ℂ] F)
  /-- Zeroth-order symbol term `H`. -/
  zeroOrder : F →ₗ[ℂ] F

/-- Normal-coordinate symbol jet of a Laplace-type operator `L` at the center `x = 0` of a normal
coordinate chart:
`𝔞₂ = (δ_{ab} + (1/3) R_{acbd} x^c x^d) ξ_a ξ_b`, `𝔞₁ = i(P_{ab} x^b + S_a) ξ_a`, `𝔞₀ = Q`. -/
@[ext]
structure LaplaceSymbolJet (n : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] where
  /-- Riemann curvature components `R_{acbd}` at `x = 0`. -/
  riemann : Fin n → Fin n → Fin n → Fin n → ℝ
  /-- Antisymmetry in the first pair: `R_{acbd} = -R_{cabd}`. -/
  riemann_antisymm_left : ∀ a c b d, riemann a c b d = -riemann c a b d
  /-- Antisymmetry in the second pair: `R_{acbd} = -R_{acdb}`. -/
  riemann_antisymm_right : ∀ a c b d, riemann a c b d = -riemann a c d b
  /-- Pair interchange symmetry: `R_{acbd} = R_{bdac}`. -/
  riemann_pair_symm : ∀ a c b d, riemann a c b d = riemann b d a c
  /-- First Bianchi identity: `R_{acbd} + R_{abdc} + R_{adcb} = 0`. -/
  riemann_bianchi : ∀ a c b d, riemann a c b d + riemann a b d c + riemann a d c b = 0
  /-- Linear first-order symbol jet `P_{ab}` at `x = 0`. -/
  linSubprincipal : Fin n → Fin n → (F →ₗ[ℂ] F)
  /-- Constant first-order symbol jet `S_a` at `x = 0`. -/
  constSubprincipal : Fin n → (F →ₗ[ℂ] F)
  /-- Zeroth-order symbol term `Q` at `x = 0`. -/
  zeroOrder : F →ₗ[ℂ] F

namespace LaplaceSymbolJet

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (L : LaplaceSymbolJet n F)

/-- Ricci tensor components `Ric_{ab} = ∑_c R_{cacb}` extracted from `L.riemann`. -/
def ricci (a b : Fin n) : ℝ :=
  ∑ c : Fin n, L.riemann c a c b

/-- Scalar curvature `R = ∑_a Ric_{aa}` extracted from `L.riemann`. -/
def scalarCurvature : ℝ :=
  ∑ a : Fin n, L.ricci a a

theorem ricci_def (a b : Fin n) : L.ricci a b = ∑ c : Fin n, L.riemann c a c b := by
  rw [ricci]

theorem scalarCurvature_def : L.scalarCurvature = ∑ a : Fin n, L.ricci a a := by
  rw [scalarCurvature]

theorem ricci_symm (a b : Fin n) : L.ricci a b = L.ricci b a := by
  simp only [ricci]
  exact Finset.sum_congr rfl fun c _ ↦ L.riemann_pair_symm c a c b

/-- The `(2m + 1)`-homogeneous term `𝔠_{-2m-1}(0, ξ) = -i m |ξ|^{-2m-2} S_a ξ_a` of `σ(L^{-m})` at
`x = 0`. -/
def invPowerSubprincipal (m : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : F →ₗ[ℂ] F :=
  (-Complex.I * (m : ℂ)) • ∑ a : Fin n, (ξ.ofLp a : ℂ) • L.constSubprincipal a

theorem invPowerSubprincipal_def (m : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    L.invPowerSubprincipal m ξ =
      (-Complex.I * (m : ℂ)) • ∑ a : Fin n, (ξ.ofLp a : ℂ) • L.constSubprincipal a := by
  rw [invPowerSubprincipal]

/-- Even-parity part on `|ξ| = 1` of the `(2m + 2)`-homogeneous symbol `𝔠_{-2m-2}(0, ξ)` of
`L^{-m}`, determined recursively from the Kohn–Nirenberg symbol composition expansion
`(σ(L) ⋆ σ(L^{-1})) = 1` and `m`-fold star-product `σ(L^{-m}) = σ(L^{-1})^{⋆ m}`. -/
def invPowerSubsubprincipalEven (m : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : F →ₗ[ℂ] F :=
  (-(m : ℂ)) • L.zeroOrder
    + ((m : ℂ) * ((m : ℂ) + 1)) • ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • L.linSubprincipal a b
    - (((m : ℂ) * ((m : ℂ) + 1)) / 3) • ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • ((L.ricci a b : ℂ) • LinearMap.id)
    - (((m : ℂ) * ((m : ℂ) + 1)) / 2) • ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.constSubprincipal a ∘ₗ L.constSubprincipal b)

theorem invPowerSubsubprincipalEven_def (m : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    L.invPowerSubsubprincipalEven m ξ =
      (-(m : ℂ)) • L.zeroOrder
        + ((m : ℂ) * ((m : ℂ) + 1)) • ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • L.linSubprincipal a b
        - (((m : ℂ) * ((m : ℂ) + 1)) / 3) • ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • ((L.ricci a b : ℂ) • LinearMap.id)
        - (((m : ℂ) * ((m : ℂ) + 1)) / 2) • ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.constSubprincipal a ∘ₗ L.constSubprincipal b) := by
  rw [invPowerSubsubprincipalEven]

/-- The order-`-2m` homogeneous symbol `σ_{-2m}(O L^{-m})(0, ξ)` on the unit sphere `|ξ| = 1`
from the Kohn–Nirenberg star-product `(σ(O) ⋆ σ(L^{-m}))_{-2m}` in normal coordinates. -/
def compResidueSymbol (O : SecondOrderSymbolJet n F) (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n)) : F →ₗ[ℂ] F :=
  O.zeroOrder
    + (m : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.subprincipal a ∘ₗ L.constSubprincipal b)
    + ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a b ∘ₗ L.invPowerSubsubprincipalEven m ξ)
    - (2 * (m : ℂ)) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a c ∘ₗ L.linSubprincipal b c)
    + ((2 * (m : ℂ)) / 3) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
          ((L.riemann a c b d : ℂ) • O.principal c d)

theorem compResidueSymbol_def (O : SecondOrderSymbolJet n F) (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    L.compResidueSymbol O m ξ =
      O.zeroOrder
        + (m : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.subprincipal a ∘ₗ L.constSubprincipal b)
        + ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a b ∘ₗ L.invPowerSubsubprincipalEven m ξ)
        - (2 * (m : ℂ)) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a c ∘ₗ L.linSubprincipal b c)
        + ((2 * (m : ℂ)) / 3) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
              ((L.riemann a c b d : ℂ) • O.principal c d) := by
  rw [compResidueSymbol]

end LaplaceSymbolJet

section LeviCivitaBridge

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

section OfLeviCivita

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 2 E (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hcompat : CovariantDerivative.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E)) cov)
  (ht : cov.torsion = 0)
  (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
  (P : Fin n → Fin n → (F →ₗ[ℂ] F)) (S : Fin n → (F →ₗ[ℂ] F)) (Q : F →ₗ[ℂ] F)

/-- Construct a `LaplaceSymbolJet` at a point `x : M` on a smooth Riemannian manifold `(M, g)`
from a metric-compatible torsion-free covariant derivative `cov` (such as the Levi-Civita
connection) and an orthonormal basis `e` of `T_x M`. -/
def LaplaceSymbolJet.ofLeviCivita : LaplaceSymbolJet n F where
  riemann a c b d := cov.riemannCurvatureTensor x (e a) (e c) (e d) (e b)
  riemann_antisymm_left a c b d := cov.riemannCurvatureTensor_antisymm_first x _ _ _ _
  riemann_antisymm_right a c b d :=
    CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      cov hcompat x _ _ _ _
  riemann_pair_symm a c b d := by
    rw [CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcompat ht x,
      cov.riemannCurvatureTensor_antisymm_first x (e d) (e b),
      CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        cov hcompat x (e b) (e d)]
    ring
  riemann_bianchi a c b d := by
    have hcyc := cov.riemannCurvatureTensor_cyclic_eq_zero ht x (e c) (e d) (e b) (e a)
    have h1 : cov.riemannCurvatureTensor x (e c) (e d) (e b) (e a) =
        -cov.riemannCurvatureTensor x (e a) (e b) (e c) (e d) := by
      rw [CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcompat ht x,
        cov.riemannCurvatureTensor_antisymm_first x (e b) (e a)]
    have h2 : cov.riemannCurvatureTensor x (e d) (e b) (e c) (e a) =
        -cov.riemannCurvatureTensor x (e a) (e c) (e d) (e b) := by
      rw [CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcompat ht x,
        cov.riemannCurvatureTensor_antisymm_first x (e c) (e a)]
    have h3 : cov.riemannCurvatureTensor x (e b) (e c) (e d) (e a) =
        -cov.riemannCurvatureTensor x (e a) (e d) (e b) (e c) := by
      rw [CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcompat ht x,
        cov.riemannCurvatureTensor_antisymm_first x (e d) (e a)]
    rw [h1, h2, h3] at hcyc
    linarith
  linSubprincipal := P
  constSubprincipal := S
  zeroOrder := Q

@[simp]
theorem LaplaceSymbolJet.ofLeviCivita_riemann (a c b d : Fin n) :
    (LaplaceSymbolJet.ofLeviCivita cov hcompat ht x e P S Q).riemann a c b d =
      cov.riemannCurvatureTensor x (e a) (e c) (e d) (e b) := by
  rw [LaplaceSymbolJet.ofLeviCivita]

@[simp]
theorem LaplaceSymbolJet.ofLeviCivita_linSubprincipal :
    (LaplaceSymbolJet.ofLeviCivita cov hcompat ht x e P S Q).linSubprincipal = P := by
  rw [LaplaceSymbolJet.ofLeviCivita]

@[simp]
theorem LaplaceSymbolJet.ofLeviCivita_constSubprincipal :
    (LaplaceSymbolJet.ofLeviCivita cov hcompat ht x e P S Q).constSubprincipal = S := by
  rw [LaplaceSymbolJet.ofLeviCivita]

@[simp]
theorem LaplaceSymbolJet.ofLeviCivita_zeroOrder :
    (LaplaceSymbolJet.ofLeviCivita cov hcompat ht x e P S Q).zeroOrder = Q := by
  rw [LaplaceSymbolJet.ofLeviCivita]

theorem LaplaceSymbolJet.ofLeviCivita_ricci (a b : Fin n) :
    (LaplaceSymbolJet.ofLeviCivita cov hcompat ht x e P S Q).ricci a b =
      cov.ricciTensor x (e a) (e b) := by
  rw [LaplaceSymbolJet.ricci_def, cov.ricciTensor_eq_sum_riemannCurvatureTensor x e]
  rfl

theorem LaplaceSymbolJet.ofLeviCivita_scalarCurvature :
    (LaplaceSymbolJet.ofLeviCivita cov hcompat ht x e P S Q).scalarCurvature =
      cov.scalarCurvature x := by
  rw [LaplaceSymbolJet.scalarCurvature_def, cov.scalarCurvature_eq_sum_riemannCurvatureTensor x e]
  simp_rw [LaplaceSymbolJet.ricci_def]
  rfl

end OfLeviCivita

section LaplaceBeltrami

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))

/-- `LaplaceSymbolJet` of the scalar Hodge–Laplace / Laplace–Beltrami operator `-Δ` at `x : M`
(`P_{ab} = 0`, `S_a = 0`, `Q = 0`) associated with a smooth Riemannian metric `g`. -/
def LaplaceSymbolJet.laplaceBeltramiJet : LaplaceSymbolJet n ℂ :=
  LaplaceSymbolJet.ofLeviCivita (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M)
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E) (M := M))
    x e (fun _ _ ↦ 0) (fun _ ↦ 0) 0

theorem LaplaceSymbolJet.laplaceBeltramiJet_def :
    LaplaceSymbolJet.laplaceBeltramiJet x e =
      LaplaceSymbolJet.ofLeviCivita (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E))
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E) (M := M))
        x e (fun _ _ ↦ 0) (fun _ ↦ 0) 0 := by
  rw [LaplaceSymbolJet.laplaceBeltramiJet]

@[simp]
theorem LaplaceSymbolJet.laplaceBeltramiJet_linSubprincipal :
    (LaplaceSymbolJet.laplaceBeltramiJet x e).linSubprincipal = fun _ _ ↦ 0 := by
  rw [LaplaceSymbolJet.laplaceBeltramiJet_def, LaplaceSymbolJet.ofLeviCivita_linSubprincipal]

@[simp]
theorem LaplaceSymbolJet.laplaceBeltramiJet_constSubprincipal :
    (LaplaceSymbolJet.laplaceBeltramiJet x e).constSubprincipal = fun _ ↦ 0 := by
  rw [LaplaceSymbolJet.laplaceBeltramiJet_def, LaplaceSymbolJet.ofLeviCivita_constSubprincipal]

@[simp]
theorem LaplaceSymbolJet.laplaceBeltramiJet_zeroOrder :
    (LaplaceSymbolJet.laplaceBeltramiJet x e).zeroOrder = 0 := by
  rw [LaplaceSymbolJet.laplaceBeltramiJet_def, LaplaceSymbolJet.ofLeviCivita_zeroOrder]

@[simp]
theorem LaplaceSymbolJet.laplaceBeltramiJet_ricci (a b : Fin n) :
    (LaplaceSymbolJet.laplaceBeltramiJet x e).ricci a b =
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x (e a) (e b) := by
  rw [LaplaceSymbolJet.laplaceBeltramiJet_def, LaplaceSymbolJet.ofLeviCivita_ricci]

theorem LaplaceSymbolJet.laplaceBeltramiJet_scalarCurvature
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (hg : RiemannianBundle.g = g.toRiemannianMetric) :
    (LaplaceSymbolJet.laplaceBeltramiJet x e).scalarCurvature = g.scalarCurvature x := by
  rw [LaplaceSymbolJet.laplaceBeltramiJet, LaplaceSymbolJet.ofLeviCivita_scalarCurvature,
    g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection hg x]

end LaplaceBeltrami

end LeviCivitaBridge

/-! ### 3. Spherical residue density and Gilkey–Wodzicki trace theorem -/

section EndTrHelpers

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F]

private def endTr (T : F →ₗ[ℂ] F) : ℂ :=
  LinearMap.trace ℂ F T

@[simp]
private theorem endTr_zero : endTr (0 : F →ₗ[ℂ] F) = 0 :=
  map_zero _

@[simp]
private theorem endTr_add (A B : F →ₗ[ℂ] F) : endTr (A + B) = endTr A + endTr B :=
  map_add _ A B

@[simp]
private theorem endTr_sub (A B : F →ₗ[ℂ] F) : endTr (A - B) = endTr A - endTr B :=
  map_sub _ A B

@[simp]
private theorem endTr_smul (c : ℂ) (A : F →ₗ[ℂ] F) : endTr (c • A) = c * endTr A :=
  map_smul _ c A

@[simp]
private theorem endTr_sum {ι : Type*} (s : Finset ι) (f : ι → (F →ₗ[ℂ] F)) :
    endTr (∑ i ∈ s, f i) = ∑ i ∈ s, endTr (f i) :=
  map_sum _ f s

private theorem comp_sum_apply_right (A : F →ₗ[ℂ] F) (f : Fin n → (F →ₗ[ℂ] F)) :
    A ∘ₗ (∑ a : Fin n, f a) = ∑ a : Fin n, A ∘ₗ f a := by
  ext v; simp [LinearMap.sum_apply]

end EndTrHelpers

section ResidueDensity

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Local Wodzicki residue density of `O L^{-m}` at a point with normal-coordinate jets `O` and `L`,
defined by integrating `Tr_F(σ_{-2m}(O L^{-m})(0, ξ))` over the unit sphere `S^{n-1} ⊆ ℝⁿ`. -/
def wodzickiDensity (O : SecondOrderSymbolJet n F) (L : LaplaceSymbolJet n F) (m : ℕ) : ℂ :=
  ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    LinearMap.trace ℂ F (L.compResidueSymbol O m ξ.val) ∂KineticTransport.sphereMeasure n

theorem wodzickiDensity_def (O : SecondOrderSymbolJet n F) (L : LaplaceSymbolJet n F) (m : ℕ) :
    wodzickiDensity O L m =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        LinearMap.trace ℂ F (L.compResidueSymbol O m ξ.val) ∂KineticTransport.sphereMeasure n := by
  rw [wodzickiDensity]

private theorem integral_sphere_coord_two_complex (hn : 1 ≤ n) (a b : Fin n) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ξ.val.ofLp a * ξ.val.ofLp b : ℝ) : ℂ) ∂KineticTransport.sphereMeasure n =
      if a = b then ((unitSphereArea n / (n : ℝ) : ℝ) : ℂ) else 0 := by
  have h := integral_sphere_coord_two hn a b
  have hcast :
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ξ.val.ofLp a * ξ.val.ofLp b : ℝ) : ℂ) ∂KineticTransport.sphereMeasure n) =
        ((∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ξ.val.ofLp a * ξ.val.ofLp b ∂KineticTransport.sphereMeasure n : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast, h]
  split_ifs <;> simp

private theorem integral_sphere_coord_four_complex (hn : 2 ≤ n) (a b c d : Fin n) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ξ.val.ofLp a * ξ.val.ofLp b * ξ.val.ofLp c * ξ.val.ofLp d : ℝ) : ℂ)
      ∂KineticTransport.sphereMeasure n =
      ((unitSphereArea n / ((n : ℝ) * ((n : ℝ) + 2)) : ℝ) : ℂ) *
        ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
         (if a = c then 1 else 0) * (if b = d then 1 else 0) +
         (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by
  have h := integral_sphere_coord_four hn a b c d
  have hcast :
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ξ.val.ofLp a * ξ.val.ofLp b * ξ.val.ofLp c * ξ.val.ofLp d : ℝ) : ℂ)
        ∂KineticTransport.sphereMeasure n) =
        ((∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ξ.val.ofLp a * ξ.val.ofLp b * ξ.val.ofLp c * ξ.val.ofLp d
          ∂KineticTransport.sphereMeasure n : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast, h]
  split_ifs <;> simp

private theorem integrable_sphere_coord_two_smul (a b : Fin n) (z : ℂ) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ((ξ.val.ofLp a * ξ.val.ofLp b : ℝ) : ℂ) * z) (KineticTransport.sphereMeasure n) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

private theorem integrable_sphere_coord_four_smul (a b c d : Fin n) (z : ℂ) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ((ξ.val.ofLp a * ξ.val.ofLp b * ξ.val.ofLp c * ξ.val.ofLp d : ℝ) : ℂ) * z)
      (KineticTransport.sphereMeasure n) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

private theorem sum_ite_mul_zero {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℂ) :
    ∑ b : α, (if a = b then (1 : ℂ) else 0) * f b = f a := by
  simp [ite_mul]

private theorem sum_ite_mul_zero' {α : Type*} [Fintype α] [DecidableEq α] (b : α) (f : α → ℂ) :
    ∑ a : α, (if a = b then (1 : ℂ) else 0) * f a = f b := by
  simp [ite_mul]

private theorem sum_ite_two_mul {α : Type*} [Fintype α] [DecidableEq α] (a b : α)
    (g : α → α → ℂ) :
    ∑ c : α, ∑ d : α, (if a = c then (1 : ℂ) else 0) * (if b = d then (1 : ℂ) else 0) * g c d =
      g a b := by
  simp only [mul_assoc, ← Finset.mul_sum, sum_ite_mul_zero]

private theorem sum_ite_two_mul_swap {α : Type*} [Fintype α] [DecidableEq α] (a b : α)
    (g : α → α → ℂ) :
    ∑ c : α, ∑ d : α, (if a = d then (1 : ℂ) else 0) * (if b = c then (1 : ℂ) else 0) * g c d =
      g b a := by
  simp only [mul_assoc, sum_ite_mul_zero]

/-- **Gilkey–Wodzicki local residue density formula**: in even dimension `n = 2m ≥ 2`, the
spherical integral of `Tr_F(σ_{-2m}(O L^{-m})(0, ξ))` evaluates to the universal linear
combination of jets with prefactor `ν_{n-1} / 24`. -/
theorem wodzickiDensity_eq (O : SecondOrderSymbolJet n F) (L : LaplaceSymbolJet n F)
    {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    wodzickiDensity O L m =
      ((unitSphereArea n / 24 : ℝ) : ℂ) *
        LinearMap.trace ℂ F
          ((24 : ℂ) • O.zeroOrder
            + (12 : ℂ) • ∑ a : Fin n, O.subprincipal a ∘ₗ L.constSubprincipal a
            + (∑ a : Fin n, O.principal a a) ∘ₗ
                ((-12 : ℂ) • L.zeroOrder
                  + (6 : ℂ) • ∑ b : Fin n, L.linSubprincipal b b
                  - ((2 * L.scalarCurvature : ℝ) : ℂ) • LinearMap.id
                  - (3 : ℂ) • ∑ b : Fin n, L.constSubprincipal b ∘ₗ L.constSubprincipal b)
            + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
                O.principal a b ∘ₗ
                  ((-6 : ℂ) • L.linSubprincipal a b
                    + ((2 * L.ricci a b : ℝ) : ℂ) • LinearMap.id
                    - (3 : ℂ) • L.constSubprincipal a ∘ₗ L.constSubprincipal b)) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn2c : (n : ℂ) + 2 ≠ 0 := by
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    exact_mod_cast this
  have hmc : (n : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hn
  let μ := KineticTransport.sphereMeasure n
  rw [wodzickiDensity_def]
  change ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      endTr (L.compResidueSymbol O m ξ.val) ∂μ =
    ((unitSphereArea n / 24 : ℝ) : ℂ) * endTr _
  have htrace : ∀ ξ : EuclideanSpace ℝ (Fin n),
      endTr (L.compResidueSymbol O m ξ) =
        endTr O.zeroOrder
        + ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
              ((m : ℂ) * endTr (O.subprincipal a ∘ₗ L.constSubprincipal b)
               - (m : ℂ) * endTr (O.principal a b ∘ₗ L.zeroOrder)
               - (2 * (m : ℂ)) * ∑ c : Fin n,
                   endTr (O.principal a c ∘ₗ L.linSubprincipal b c)
               + ((2 * (m : ℂ)) / 3) * ∑ c : Fin n, ∑ d : Fin n,
                   (L.riemann a c b d : ℂ) * endTr (O.principal c d))
        + ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            ((ξ.ofLp a * ξ.ofLp b * ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) *
              (((m : ℂ) * ((m : ℂ) + 1)) * endTr (O.principal a b ∘ₗ L.linSubprincipal c d)
               - (((m : ℂ) * ((m : ℂ) + 1)) / 3) * (L.ricci c d : ℂ) * endTr (O.principal a b)
               - (((m : ℂ) * ((m : ℂ) + 1)) / 2) *
                   endTr (O.principal a b ∘ₗ
                     (L.constSubprincipal c ∘ₗ L.constSubprincipal d))) := by
    intro ξ
    simp only [LaplaceSymbolJet.compResidueSymbol, LaplaceSymbolJet.invPowerSubsubprincipalEven,
      endTr_add, endTr_sub, endTr_smul, endTr_sum, LinearMap.comp_add, LinearMap.comp_sub,
      LinearMap.comp_smul, Finset.mul_sum]
    have hcomp_sum : ∀ (A : F →ₗ[ℂ] F) (f : Fin n → (F →ₗ[ℂ] F)),
        endTr (A ∘ₗ ∑ i : Fin n, f i) = ∑ i : Fin n, endTr (A ∘ₗ f i) := by
      intro A f
      have h : A ∘ₗ ∑ i : Fin n, f i = ∑ i : Fin n, A ∘ₗ f i := by
        ext v; simp [LinearMap.sum_apply]
      rw [h, endTr_sum]
    simp only [hcomp_sum, LinearMap.comp_smul, LinearMap.comp_id, endTr_smul, Finset.mul_sum,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    push_cast
    have e1 : (∑ a : Fin n, ∑ b : Fin n, (m : ℂ) * ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
          endTr (O.subprincipal a ∘ₗ L.constSubprincipal b))) =
        ∑ a : Fin n, ∑ b : Fin n, (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
          ((m : ℂ) * endTr (O.subprincipal a ∘ₗ L.constSubprincipal b)) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have e2 : (∑ a : Fin n, ∑ b : Fin n, (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
          (-(m : ℂ) * endTr (O.principal a b ∘ₗ L.zeroOrder))) =
        -(∑ a : Fin n, ∑ b : Fin n, (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
          ((m : ℂ) * endTr (O.principal a b ∘ₗ L.zeroOrder))) := by
      simp only [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ by ring
    have e3 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, 2 * (m : ℂ) *
          ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
            endTr (O.principal a c ∘ₗ L.linSubprincipal b c))) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
          (2 * (m : ℂ) * endTr (O.principal a c ∘ₗ L.linSubprincipal b c)) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ by ring
    have e4 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, 2 * (m : ℂ) / 3 *
          ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
            ((L.riemann a c b d : ℂ) * endTr (O.principal c d)))) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) *
          (2 * (m : ℂ) / 3 * ((L.riemann a c b d : ℂ) * endTr (O.principal c d))) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have e5 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) * (((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) *
            ((ξ.ofLp c : ℂ) * (ξ.ofLp d : ℂ) *
              endTr (O.principal a b ∘ₗ L.linSubprincipal c d)))) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) * (ξ.ofLp c : ℂ) * (ξ.ofLp d : ℂ) *
            (((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) *
              endTr (O.principal a b ∘ₗ L.linSubprincipal c d)) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have e6 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) * (((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 3 *
            ((ξ.ofLp c : ℂ) * (ξ.ofLp d : ℂ) *
              ((L.ricci c d : ℂ) * endTr (O.principal a b))))) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) * (ξ.ofLp c : ℂ) * (ξ.ofLp d : ℂ) *
            (((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 3 * (L.ricci c d : ℂ) *
              endTr (O.principal a b)) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have e7 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) * (((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 2 *
            ((ξ.ofLp c : ℂ) * (ξ.ofLp d : ℂ) *
              endTr (O.principal a b ∘ₗ L.constSubprincipal c ∘ₗ L.constSubprincipal d)))) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) * (ξ.ofLp c : ℂ) * (ξ.ofLp d : ℂ) *
            (((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 2 *
              endTr (O.principal a b ∘ₗ L.constSubprincipal c ∘ₗ L.constSubprincipal d)) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [e1, e2, e3, e4, e5, e6, e7]
    ring
  simp_rw [htrace]
  let cq (a b : Fin n) : ℂ :=
    (m : ℂ) * endTr (O.subprincipal a ∘ₗ L.constSubprincipal b)
     - (m : ℂ) * endTr (O.principal a b ∘ₗ L.zeroOrder)
     - (2 * (m : ℂ)) * ∑ c : Fin n, endTr (O.principal a c ∘ₗ L.linSubprincipal b c)
     + ((2 * (m : ℂ)) / 3) * ∑ c : Fin n, ∑ d : Fin n,
         (L.riemann a c b d : ℂ) * endTr (O.principal c d)
  let c4 (a b c d : Fin n) : ℂ :=
    ((m : ℂ) * ((m : ℂ) + 1)) * endTr (O.principal a b ∘ₗ L.linSubprincipal c d)
     - (((m : ℂ) * ((m : ℂ) + 1)) / 3) * (L.ricci c d : ℂ) * endTr (O.principal a b)
     - (((m : ℂ) * ((m : ℂ) + 1)) / 2) *
         endTr (O.principal a b ∘ₗ (L.constSubprincipal c ∘ₗ L.constSubprincipal d))
  let fC : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ := fun _ ↦ endTr O.zeroOrder
  let fQ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ := fun ξ ↦
    ∑ a : Fin n, ∑ b : Fin n, ((ξ.val.ofLp a * ξ.val.ofLp b : ℝ) : ℂ) * cq a b
  let f4 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ := fun ξ ↦
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      ((ξ.val.ofLp a * ξ.val.ofLp b * ξ.val.ofLp c * ξ.val.ofLp d : ℝ) : ℂ) * c4 a b c d
  have hint_c : Integrable fC μ := integrable_const _
  have hint_q : Integrable fQ μ :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_sphere_coord_two_smul a b _
  have hint_4 : Integrable f4 μ :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
        integrable_sphere_coord_four_smul a b c d _
  change ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ((fC ξ + fQ ξ) + f4 ξ) ∂μ = _
  rw [integral_add (f := fun ξ ↦ fC ξ + fQ ξ) (g := f4) (hint_c.add hint_q) hint_4,
    integral_add (f := fC) (g := fQ) hint_c hint_q]
  dsimp only [fC, fQ, f4, cq, c4]
  rw [integral_const, Measure.real, sphereMeasure_univ_eq hn1,
    ENNReal.toReal_ofReal (unitSphereArea_pos hn1).le, Complex.real_smul]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_sphere_coord_two_smul a b _]
  simp_rw [integral_finsetSum _ fun b _ ↦ integrable_sphere_coord_two_smul _ b _,
    integral_mul_const, integral_sphere_coord_two_complex hn1]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
      integrable_sphere_coord_four_smul a b c d _]
  simp_rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun d _ ↦ integrable_sphere_coord_four_smul _ b c d _,
    integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
      integrable_sphere_coord_four_smul _ _ c d _,
    integral_finsetSum _ fun d _ ↦ integrable_sphere_coord_four_smul _ _ _ d _,
    integral_mul_const, integral_sphere_coord_four_complex hn2]
  have hsum_if_left : ∀ (a : Fin n) (f : Fin n → ℂ),
      (∑ b : Fin n, if a = b then f b else 0) = f a := fun a f ↦ by simp
  have hsum_if_comm : ∀ (a : Fin n) (f : Fin n → Fin n → ℂ),
      (∑ b : Fin n, ∑ c : Fin n, if a = b then f b c else 0) = ∑ c : Fin n, f a c :=
    fun a f ↦ by rw [Finset.sum_comm]; simp
  have hsum_if_comm2 : ∀ (a : Fin n) (f : Fin n → Fin n → Fin n → ℂ),
      (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, if a = b then f b c d else 0) =
        ∑ c : Fin n, ∑ d : Fin n, f a c d := fun a f ↦ by rw [Finset.sum_comm]; simp
  simp only [ite_mul, zero_mul, hsum_if_left]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul, one_mul, hsum_if_comm2,
    hsum_if_comm, hsum_if_left]
  simp only [Finset.mul_sum]
  push_cast
  have hriem_diag : ∀ c d : Fin n,
      ∑ a : Fin n, L.riemann a c a d = L.ricci c d := fun _ _ ↦ rfl
  have hriem_sum :
      (∑ x : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (unitSphereArea n : ℂ) / (n : ℂ) *
          (2 * (m : ℂ) / 3 * ((L.riemann x c x d : ℂ) * endTr (O.principal c d)))) =
      ∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (n : ℂ) *
          ((2 * (m : ℂ) / 3) * (L.ricci a b : ℂ) * endTr (O.principal a b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hr := congrArg (fun r : ℝ ↦ (r : ℂ)) (hriem_diag c d)
    push_cast at hr
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hr]
    ring
  have hscal_sum : ∑ a : Fin n, (L.ricci a a : ℂ) = (L.scalarCurvature : ℂ) := by
    simp only [LaplaceSymbolJet.scalarCurvature]; push_cast; rfl
  rw [hriem_sum]
  -- Expand RHS `endTr` into sums over `Fin n`.
  have hrhs_expand :
      endTr
        ((24 : ℂ) • O.zeroOrder
          + (12 : ℂ) • ∑ a : Fin n, O.subprincipal a ∘ₗ L.constSubprincipal a
          + (∑ a : Fin n, O.principal a a) ∘ₗ
              ((-12 : ℂ) • L.zeroOrder
                + (6 : ℂ) • ∑ b : Fin n, L.linSubprincipal b b
                - (2 * (L.scalarCurvature : ℂ)) • LinearMap.id
                - (3 : ℂ) • ∑ b : Fin n, L.constSubprincipal b ∘ₗ L.constSubprincipal b)
          + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
              O.principal a b ∘ₗ
                ((-6 : ℂ) • L.linSubprincipal a b
                  + (2 * (L.ricci a b : ℂ)) • LinearMap.id
                  - (3 : ℂ) • L.constSubprincipal a ∘ₗ L.constSubprincipal b)) =
      24 * endTr O.zeroOrder
        + 12 * ∑ a : Fin n, endTr (O.subprincipal a ∘ₗ L.constSubprincipal a)
        + ∑ a : Fin n, (-12 * endTr (O.principal a a ∘ₗ L.zeroOrder))
        + 6 * ∑ a : Fin n, ∑ b : Fin n, endTr (O.principal a a ∘ₗ L.linSubprincipal b b)
        + ∑ a : Fin n, (-(2 * (L.scalarCurvature : ℂ) * endTr (O.principal a a)))
        - 3 * ∑ a : Fin n, ∑ b : Fin n,
            endTr (O.principal a a ∘ₗ (L.constSubprincipal b ∘ₗ L.constSubprincipal b))
        + 2 * ∑ a : Fin n, ∑ b : Fin n, (-6 * endTr (O.principal a b ∘ₗ L.linSubprincipal a b))
        + 2 * ∑ a : Fin n, ∑ b : Fin n, 2 * (L.ricci a b : ℂ) * endTr (O.principal a b)
        + 2 * ∑ a : Fin n, ∑ b : Fin n,
            (-(3 * endTr (O.principal a b ∘ₗ
              (L.constSubprincipal a ∘ₗ L.constSubprincipal b)))) := by
    have hsum_comp : ∀ (f : Fin n → (F →ₗ[ℂ] F)) (B : F →ₗ[ℂ] F),
        (∑ a : Fin n, f a) ∘ₗ B = ∑ a : Fin n, f a ∘ₗ B := fun f B ↦ by
      ext v; simp [LinearMap.sum_apply]
    have hcomp_sum : ∀ (A : F →ₗ[ℂ] F) (f : Fin n → (F →ₗ[ℂ] F)),
        A ∘ₗ (∑ a : Fin n, f a) = ∑ a : Fin n, A ∘ₗ f a := fun A f ↦ by
      ext v; simp [LinearMap.sum_apply]
    simp only [sub_eq_add_neg, LinearMap.comp_add, LinearMap.comp_smul,
      LinearMap.comp_neg, hsum_comp, hcomp_sum, LinearMap.comp_id]
    unfold endTr
    simp only [map_add, map_neg, map_smul, map_sum, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_neg_distrib]
    simp only [mul_add, Finset.mul_sum]
    ring
  rw [hrhs_expand, hmc]
  have hmc' : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1c : (m : ℂ) + 1 ≠ 0 := by
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have h_sub :
      (∑ a : Fin n, (unitSphereArea n : ℂ) / (2 * (m : ℂ)) *
        ((m : ℂ) * endTr (O.subprincipal a ∘ₗ L.constSubprincipal a))) =
      ((unitSphereArea n : ℂ) / 24) *
        (12 * ∑ a : Fin n, endTr (O.subprincipal a ∘ₗ L.constSubprincipal a)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp; ring
  have h_zero :
      (∑ a : Fin n, (unitSphereArea n : ℂ) / (2 * (m : ℂ)) *
        (-((m : ℂ) * endTr (O.principal a a ∘ₗ L.zeroOrder)))) =
      ((unitSphereArea n : ℂ) / 24) *
        ∑ a : Fin n, (-12 * endTr (O.principal a a ∘ₗ L.zeroOrder)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp; ring
  have h_lin :
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) *
            endTr (O.principal a a ∘ₗ L.linSubprincipal b b))) +
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) *
            endTr (O.principal a b ∘ₗ L.linSubprincipal a b))) +
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) *
            endTr (O.principal a b ∘ₗ L.linSubprincipal a b))) -
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ)) *
          (2 * (m : ℂ) * endTr (O.principal a b ∘ₗ L.linSubprincipal a b))) =
      ((unitSphereArea n : ℂ) / 24) *
        (6 * ∑ a : Fin n, ∑ b : Fin n, endTr (O.principal a a ∘ₗ L.linSubprincipal b b)
         + 2 * ∑ a : Fin n, ∑ b : Fin n,
             (-6 * endTr (O.principal a b ∘ₗ L.linSubprincipal a b))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    field_simp; ring
  have h_curv :
      -(∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci b b : ℂ) * endTr (O.principal a a))) -
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci a b : ℂ) * endTr (O.principal a b))) -
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci a b : ℂ) * endTr (O.principal a b))) +
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ)) *
          ((2 * (m : ℂ) / 3) * (L.ricci a b : ℂ) * endTr (O.principal a b))) =
      ((unitSphereArea n : ℂ) / 24) *
        ((∑ a : Fin n, (-(2 * (L.scalarCurvature : ℂ) * endTr (O.principal a a))))
         + 2 * ∑ a : Fin n, ∑ b : Fin n, 2 * (L.ricci a b : ℂ) * endTr (O.principal a b)) := by
    have hb_sum :
        (∑ a : Fin n, ∑ b : Fin n,
          (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
            ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci b b : ℂ) * endTr (O.principal a a))) =
        ∑ a : Fin n, (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.scalarCurvature : ℂ) * endTr (O.principal a a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hscal_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hb_sum]
    have hdiag_part :
        -(∑ a : Fin n, (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.scalarCurvature : ℂ) * endTr (O.principal a a))) =
        ((unitSphereArea n : ℂ) / 24) *
          ∑ a : Fin n, (-(2 * (L.scalarCurvature : ℂ) * endTr (O.principal a a))) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      field_simp; ring
    have hoff_part :
        -(∑ a : Fin n, ∑ b : Fin n,
          (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
            ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci a b : ℂ) * endTr (O.principal a b))) -
        (∑ a : Fin n, ∑ b : Fin n,
          (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
            ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci a b : ℂ) * endTr (O.principal a b))) +
        (∑ a : Fin n, ∑ b : Fin n,
          (unitSphereArea n : ℂ) / (2 * (m : ℂ)) *
            ((2 * (m : ℂ) / 3) * (L.ricci a b : ℂ) * endTr (O.principal a b))) =
        ((unitSphereArea n : ℂ) / 24) *
          (2 * ∑ a : Fin n, ∑ b : Fin n, 2 * (L.ricci a b : ℂ) * endTr (O.principal a b)) := by
      simp only [← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      field_simp; ring
    calc
      _ = -(∑ a : Fin n, (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
            ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.scalarCurvature : ℂ) * endTr (O.principal a a))) +
          (-(∑ a : Fin n, ∑ b : Fin n,
              (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
                ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci a b : ℂ) * endTr (O.principal a b))) -
           (∑ a : Fin n, ∑ b : Fin n,
              (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
                ((m : ℂ) * ((m : ℂ) + 1) / 3 * (L.ricci a b : ℂ) * endTr (O.principal a b))) +
           (∑ a : Fin n, ∑ b : Fin n,
              (unitSphereArea n : ℂ) / (2 * (m : ℂ)) *
                ((2 * (m : ℂ) / 3) * (L.ricci a b : ℂ) * endTr (O.principal a b)))) := by ring
      _ = _ := by rw [hdiag_part, hoff_part]; ring
  have h_ss :
      -(∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 2 *
            endTr (O.principal a a ∘ₗ (L.constSubprincipal b ∘ₗ L.constSubprincipal b)))) -
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 2 *
            endTr (O.principal a b ∘ₗ (L.constSubprincipal a ∘ₗ L.constSubprincipal b)))) -
      (∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ) + 2)) *
          ((m : ℂ) * ((m : ℂ) + 1) / 2 *
            endTr (O.principal a b ∘ₗ (L.constSubprincipal a ∘ₗ L.constSubprincipal b)))) =
      ((unitSphereArea n : ℂ) / 24) *
        (-(3 * ∑ a : Fin n, ∑ b : Fin n,
            endTr (O.principal a a ∘ₗ (L.constSubprincipal b ∘ₗ L.constSubprincipal b)))
         + 2 * ∑ a : Fin n, ∑ b : Fin n,
            (-(3 * endTr (O.principal a b ∘ₗ
              (L.constSubprincipal a ∘ₗ L.constSubprincipal b))))) := by
    simp only [← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    field_simp; ring
  have hswap_third : (∑ x : Fin n, ∑ x_1 : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ)) + 2 * (m : ℂ) * 2) *
          ((m : ℂ) * ((m : ℂ) * endTr (O.principal x x_1 ∘ₗ L.linSubprincipal x_1 x)) +
            (m : ℂ) * endTr (O.principal x x_1 ∘ₗ L.linSubprincipal x_1 x) -
            ((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 3 *
              ((L.ricci x_1 x : ℂ) * endTr (O.principal x x_1)) -
            ((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 2 *
              endTr (O.principal x x_1 ∘ₗ (L.constSubprincipal x_1 ∘ₗ L.constSubprincipal x)))) =
      ∑ a : Fin n, ∑ b : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ)) + 2 * (m : ℂ) * 2) *
          ((m : ℂ) * ((m : ℂ) * endTr (O.principal a b ∘ₗ L.linSubprincipal a b)) +
            (m : ℂ) * endTr (O.principal a b ∘ₗ L.linSubprincipal a b) -
            ((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 3 *
              ((L.ricci a b : ℂ) * endTr (O.principal a b)) -
            ((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) / 2 *
              endTr (O.principal a b ∘ₗ (L.constSubprincipal a ∘ₗ L.constSubprincipal b))) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by rw [O.principal_symm b a]
  rw [hswap_third]
  have hrhs_grp : ∀ v Z₀ S₀ Z₁ L₀ R₀ C₀ L₁ R₁ C₁ : ℂ,
      (v / 24) * (24 * Z₀ + 12 * S₀ + Z₁ + 6 * L₀ + R₀ - 3 * C₀ + 2 * L₁ + 2 * R₁ + 2 * C₁) =
      v * Z₀ + (v / 24) * (12 * S₀) + (v / 24) * Z₁ + (v / 24) * (6 * L₀ + 2 * L₁) +
        (v / 24) * (R₀ + 2 * R₁) + (v / 24) * (-(3 * C₀) + 2 * C₁) := fun _ _ _ _ _ _ _ _ _ _ ↦ by
    ring
  rw [hrhs_grp, ← h_sub, ← h_zero, ← h_lin, ← h_curv, ← h_ss]
  have hden : 2 * (m : ℂ) * (2 * (m : ℂ) + 2) =
      2 * (m : ℂ) * (2 * (m : ℂ)) + 2 * (m : ℂ) * 2 := by ring
  have hnum : (m : ℂ) * ((m : ℂ) + 1) = (m : ℂ) * (m : ℂ) + (m : ℂ) * 1 := by ring
  rw [hden, hnum]
  have hsplit : ∀ T : Fin n → Fin n → ℂ, (∑ x : Fin n, ∑ y : Fin n,
        (unitSphereArea n : ℂ) / (2 * (m : ℂ) * (2 * (m : ℂ)) + 2 * (m : ℂ) * 2) *
          (((m : ℂ) * (m : ℂ) + (m : ℂ) * 1) * T x y)) =
      (∑ x : Fin n, ∑ y : Fin n, (unitSphereArea n : ℂ) /
          (2 * (m : ℂ) * (2 * (m : ℂ)) + 2 * (m : ℂ) * 2) * ((m : ℂ) * ((m : ℂ) * T x y))) +
      (∑ x : Fin n, ∑ y : Fin n, (unitSphereArea n : ℂ) /
          (2 * (m : ℂ) * (2 * (m : ℂ)) + 2 * (m : ℂ) * 2) * ((m : ℂ) * T x y)) := by
    intro T; simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsplit (fun x y ↦ endTr (O.principal x x ∘ₗ L.linSubprincipal y y)),
    hsplit (fun x y ↦ endTr (O.principal x y ∘ₗ L.linSubprincipal x y))]
  simp only [mul_sub, mul_add, mul_neg, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum]
  ring

/-- The second-order symbol jet of `E L` at `x = 0` for a zeroth-order bundle endomorphism `E`,
with principal part `F^{ab} = δ_{ab} E`, subprincipal part `G^a = E S_a`, and zeroth-order part
`H = E Q`. -/
def zeroOrderMulLaplaceJet (E₀ : F →ₗ[ℂ] F) (L : LaplaceSymbolJet n F) :
    SecondOrderSymbolJet n F where
  principal a b := if a = b then E₀ else 0
  principal_symm a b := by by_cases h : a = b <;> simp [h, eq_comm]
  subprincipal a := E₀ ∘ₗ L.constSubprincipal a
  zeroOrder := E₀ ∘ₗ L.zeroOrder

/-- Unfolding lemma for `zeroOrderMulLaplaceJet`. -/
theorem zeroOrderMulLaplaceJet_def (E₀ : F →ₗ[ℂ] F) (L : LaplaceSymbolJet n F) :
    zeroOrderMulLaplaceJet E₀ L =
      { principal := fun a b ↦ if a = b then E₀ else 0
        principal_symm := fun a b ↦ by by_cases h : a = b <;> simp [h, eq_comm]
        subprincipal := fun a ↦ E₀ ∘ₗ L.constSubprincipal a
        zeroOrder := E₀ ∘ₗ L.zeroOrder } := by
  rw [zeroOrderMulLaplaceJet]

@[simp]
theorem zeroOrderMulLaplaceJet_principal (E₀ : F →ₗ[ℂ] F) (L : LaplaceSymbolJet n F)
    (a b : Fin n) :
    (zeroOrderMulLaplaceJet E₀ L).principal a b = if a = b then E₀ else 0 := by
  rw [zeroOrderMulLaplaceJet_def]

@[simp]
theorem zeroOrderMulLaplaceJet_subprincipal (E₀ : F →ₗ[ℂ] F) (L : LaplaceSymbolJet n F)
    (a : Fin n) :
    (zeroOrderMulLaplaceJet E₀ L).subprincipal a = E₀ ∘ₗ L.constSubprincipal a := by
  rw [zeroOrderMulLaplaceJet_def]

@[simp]
theorem zeroOrderMulLaplaceJet_zeroOrder (E₀ : F →ₗ[ℂ] F) (L : LaplaceSymbolJet n F) :
    (zeroOrderMulLaplaceJet E₀ L).zeroOrder = E₀ ∘ₗ L.zeroOrder := by
  rw [zeroOrderMulLaplaceJet_def]

/-- **Zeroth-order local residue density formula**: for a zeroth-order bundle endomorphism `E`,
the local residue density of `E L^{-m+1}` equals
`((n - 2) ν_{n-1} / 24) Tr_F(E (-12 Q + 6 P_{aa} - 2 R - 3 S_a S_a))`. -/
theorem wodzickiDensity_zeroOrder (E₀ : F →ₗ[ℂ] F) (L : LaplaceSymbolJet n F)
    {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    wodzickiDensity (zeroOrderMulLaplaceJet E₀ L) L m =
      ((((n : ℝ) - 2) * unitSphereArea n / 24 : ℝ) : ℂ) *
        LinearMap.trace ℂ F
          (E₀ ∘ₗ
            ((-12 : ℂ) • L.zeroOrder
              + (6 : ℂ) • ∑ a : Fin n, L.linSubprincipal a a
              - ((2 * L.scalarCurvature : ℝ) : ℂ) • LinearMap.id
              - (3 : ℂ) • ∑ a : Fin n, L.constSubprincipal a ∘ₗ L.constSubprincipal a)) := by
  rw [wodzickiDensity_eq _ _ hm hn]
  change ((unitSphereArea n / 24 : ℝ) : ℂ) * endTr _ =
    ((((n : ℝ) - 2) * unitSphereArea n / 24 : ℝ) : ℂ) * endTr _
  have hdiag : (∑ a : Fin n, (zeroOrderMulLaplaceJet E₀ L).principal a a) = (n : ℂ) • E₀ := by
    simp [Nat.cast_smul_eq_nsmul]
  have hoff :
      (∑ a : Fin n, ∑ b : Fin n,
        (zeroOrderMulLaplaceJet E₀ L).principal a b ∘ₗ
          ((-6 : ℂ) • L.linSubprincipal a b
            + ((2 * L.ricci a b : ℝ) : ℂ) • LinearMap.id
            - (3 : ℂ) • L.constSubprincipal a ∘ₗ L.constSubprincipal b)) =
      E₀ ∘ₗ
        ((-6 : ℂ) • ∑ a : Fin n, L.linSubprincipal a a
          + ((2 * L.scalarCurvature : ℝ) : ℂ) • LinearMap.id
          - (3 : ℂ) • ∑ a : Fin n, L.constSubprincipal a ∘ₗ L.constSubprincipal a) := by
    have h1 : ∀ a b : Fin n,
        (zeroOrderMulLaplaceJet E₀ L).principal a b ∘ₗ
          ((-6 : ℂ) • L.linSubprincipal a b
            + ((2 * L.ricci a b : ℝ) : ℂ) • LinearMap.id
            - (3 : ℂ) • L.constSubprincipal a ∘ₗ L.constSubprincipal b) =
        if a = b then
          E₀ ∘ₗ
            ((-6 : ℂ) • L.linSubprincipal a b
              + ((2 * L.ricci a b : ℝ) : ℂ) • LinearMap.id
              - (3 : ℂ) • L.constSubprincipal a ∘ₗ L.constSubprincipal b)
        else 0 := by
      intro a b
      simp only [zeroOrderMulLaplaceJet_principal]
      split_ifs <;> simp
    simp_rw [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_smul,
      comp_sum_apply_right, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have hric_sum :
        (∑ a : Fin n, ((2 * L.ricci a a : ℝ) : ℂ) • (E₀ ∘ₗ LinearMap.id)) =
          ((2 * L.scalarCurvature : ℝ) : ℂ) • (E₀ ∘ₗ LinearMap.id) := by
      rw [← Finset.sum_smul]
      congr 1
      simp only [LaplaceSymbolJet.scalarCurvature]
      push_cast
      rw [Finset.mul_sum]
    rw [hric_sum]
  have hsub_term :
      (∑ a : Fin n, (zeroOrderMulLaplaceJet E₀ L).subprincipal a ∘ₗ L.constSubprincipal a) =
        E₀ ∘ₗ ∑ a : Fin n, L.constSubprincipal a ∘ₗ L.constSubprincipal a := by
    simp only [zeroOrderMulLaplaceJet_subprincipal, comp_sum_apply_right, LinearMap.comp_assoc]
  rw [hdiag, hoff, hsub_term]
  simp only [zeroOrderMulLaplaceJet_zeroOrder, endTr_add, endTr_sub, endTr_smul,
    LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.smul_comp]
  push_cast
  ring

/-- **Trace-subtracted local residue density**: for `n = 2m > 2`, subtracting
`(1 / (n - 2)) F^{aa} L` from `O` eliminates the scalar-trace term `F^{aa}(...)`. -/
theorem wodzickiDensity_sub_trace (O : SecondOrderSymbolJet n F) (L : LaplaceSymbolJet n F)
    {m : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m) :
    wodzickiDensity O L m -
      wodzickiDensity
        (zeroOrderMulLaplaceJet
          ((((n : ℝ) - 2)⁻¹ : ℂ) • ∑ a : Fin n, O.principal a a) L) L m =
      ((unitSphereArea n / 24 : ℝ) : ℂ) *
        LinearMap.trace ℂ F
          ((24 : ℂ) • O.zeroOrder
            + (12 : ℂ) • ∑ a : Fin n, O.subprincipal a ∘ₗ L.constSubprincipal a
            + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
                O.principal a b ∘ₗ
                  ((-6 : ℂ) • L.linSubprincipal a b
                    + ((2 * L.ricci a b : ℝ) : ℂ) • LinearMap.id
                    - (3 : ℂ) • L.constSubprincipal a ∘ₗ L.constSubprincipal b)) := by
  have hm1 : 1 ≤ m := by omega
  have hn_ne : ((n : ℂ) - 2) ≠ 0 := by
    have : (n : ℝ) - 2 ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      linarith
    exact_mod_cast this
  rw [wodzickiDensity_eq O L hm1 hn, wodzickiDensity_zeroOrder _ L hm1 hn]
  change ((unitSphereArea n / 24 : ℝ) : ℂ) * endTr _ -
    ((((n : ℝ) - 2) * unitSphereArea n / 24 : ℝ) : ℂ) * endTr _ =
    ((unitSphereArea n / 24 : ℝ) : ℂ) * endTr _
  simp only [endTr_add, endTr_smul, LinearMap.smul_comp]; push_cast; field_simp [hn_ne]; ring

end ResidueDensity

/-! ### 4. Global Wodzicki residue on a closed Riemannian manifold -/

section Continuity

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type*} [TopologicalSpace M]

/-- Pointwise continuity of a family `O : M → SecondOrderSymbolJet n F` along `M`. -/
def SecondOrderSymbolJet.IsContinuous (O : M → SecondOrderSymbolJet n F) : Prop :=
  (∀ a b : Fin n, Continuous fun x ↦ ((O x).principal a b).toContinuousLinearMap) ∧
  (∀ a : Fin n, Continuous fun x ↦ ((O x).subprincipal a).toContinuousLinearMap) ∧
  Continuous fun x ↦ (O x).zeroOrder.toContinuousLinearMap

theorem SecondOrderSymbolJet.isContinuous_def (O : M → SecondOrderSymbolJet n F) :
    SecondOrderSymbolJet.IsContinuous O ↔
      (∀ a b : Fin n, Continuous fun x ↦ ((O x).principal a b).toContinuousLinearMap) ∧
      (∀ a : Fin n, Continuous fun x ↦ ((O x).subprincipal a).toContinuousLinearMap) ∧
      Continuous fun x ↦ (O x).zeroOrder.toContinuousLinearMap := by
  rw [SecondOrderSymbolJet.IsContinuous]

/-- Pointwise continuity of a family `L : M → LaplaceSymbolJet n F` along `M`. -/
def LaplaceSymbolJet.IsContinuous (L : M → LaplaceSymbolJet n F) : Prop :=
  (∀ a c b d : Fin n, Continuous fun x ↦ (L x).riemann a c b d) ∧
  (∀ a b : Fin n, Continuous fun x ↦ ((L x).linSubprincipal a b).toContinuousLinearMap) ∧
  (∀ a : Fin n, Continuous fun x ↦ ((L x).constSubprincipal a).toContinuousLinearMap) ∧
  Continuous fun x ↦ (L x).zeroOrder.toContinuousLinearMap

theorem LaplaceSymbolJet.isContinuous_def (L : M → LaplaceSymbolJet n F) :
    LaplaceSymbolJet.IsContinuous L ↔
      (∀ a c b d : Fin n, Continuous fun x ↦ (L x).riemann a c b d) ∧
      (∀ a b : Fin n, Continuous fun x ↦ ((L x).linSubprincipal a b).toContinuousLinearMap) ∧
      (∀ a : Fin n, Continuous fun x ↦ ((L x).constSubprincipal a).toContinuousLinearMap) ∧
      Continuous fun x ↦ (L x).zeroOrder.toContinuousLinearMap := by
  rw [LaplaceSymbolJet.IsContinuous]

private def clmTraceCLM : (F →L[ℂ] F) →ₗ[ℂ] ℂ where
  toFun A := LinearMap.trace ℂ F A.toLinearMap
  map_add' A B := map_add (LinearMap.trace ℂ F) A.toLinearMap B.toLinearMap
  map_smul' c A := map_smul (LinearMap.trace ℂ F) c A.toLinearMap

private theorem continuous_clmTrace :
    Continuous (fun A : F →L[ℂ] F ↦ LinearMap.trace ℂ F A.toLinearMap) :=
  LinearMap.continuous_of_finiteDimensional (clmTraceCLM (F := F))

private theorem continuous_finset_sum_fn {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_toCLM_comp {A B : M → (F →ₗ[ℂ] F)}
    (hA : Continuous fun x ↦ (A x).toContinuousLinearMap)
    (hB : Continuous fun x ↦ (B x).toContinuousLinearMap) :
    Continuous fun x ↦ ((A x).comp (B x)).toContinuousLinearMap :=
  hA.clm_comp hB

private theorem continuous_toCLM_add {A B : M → (F →ₗ[ℂ] F)}
    (hA : Continuous fun x ↦ (A x).toContinuousLinearMap)
    (hB : Continuous fun x ↦ (B x).toContinuousLinearMap) :
    Continuous fun x ↦ (A x + B x).toContinuousLinearMap :=
  (hA.add hB).congr fun _ ↦ by ext _; simp [LinearMap.toContinuousLinearMap]

private theorem continuous_toCLM_sub {A B : M → (F →ₗ[ℂ] F)}
    (hA : Continuous fun x ↦ (A x).toContinuousLinearMap)
    (hB : Continuous fun x ↦ (B x).toContinuousLinearMap) :
    Continuous fun x ↦ (A x - B x).toContinuousLinearMap :=
  (hA.sub hB).congr fun _ ↦ by ext _; simp [LinearMap.toContinuousLinearMap]

private theorem continuous_toCLM_const_smul (c : ℂ) {A : M → (F →ₗ[ℂ] F)}
    (hA : Continuous fun x ↦ (A x).toContinuousLinearMap) :
    Continuous fun x ↦ (c • A x).toContinuousLinearMap :=
  ((continuous_const (y := c)).smul hA).congr
    fun _ ↦ by ext _; simp [LinearMap.toContinuousLinearMap]

private theorem continuous_toCLM_smul_id {f : M → ℂ} (hf : Continuous f) :
    Continuous fun x ↦ (f x • (LinearMap.id : F →ₗ[ℂ] F)).toContinuousLinearMap :=
  (hf.smul (continuous_const (y := (LinearMap.id : F →ₗ[ℂ] F).toContinuousLinearMap))).congr
    fun _ ↦ by ext _; simp [LinearMap.toContinuousLinearMap]

private theorem continuous_toCLM_sum {ι : Type*} (s : Finset ι) (f : ι → M → (F →ₗ[ℂ] F))
    (hf : ∀ i ∈ s, Continuous fun x ↦ (f i x).toContinuousLinearMap) :
    Continuous fun x ↦ (∑ i ∈ s, f i x).toContinuousLinearMap :=
  (continuous_finset_sum_fn s (fun i x ↦ (f i x).toContinuousLinearMap) hf).congr fun _ ↦ by
    ext _; simp [LinearMap.toContinuousLinearMap, sum_apply]

theorem SecondOrderSymbolJet.IsContinuous.zeroOrderMulLaplaceJet
    {E₀ : M → (F →ₗ[ℂ] F)} {L : M → LaplaceSymbolJet n F}
    (hE : Continuous fun x ↦ (E₀ x).toContinuousLinearMap)
    (hL : LaplaceSymbolJet.IsContinuous L) :
    SecondOrderSymbolJet.IsContinuous (fun x ↦ zeroOrderMulLaplaceJet (E₀ x) (L x)) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab
      simpa only [zeroOrderMulLaplaceJet_principal, ite_true] using hE
    · have heq :
          (fun x ↦
            ((WodzickiResidue.zeroOrderMulLaplaceJet (E₀ x) (L x)).principal a b
              ).toContinuousLinearMap) =
          fun _ ↦ 0 := by
        ext x v; simp [hab]
      rw [heq]; exact continuous_const
  · simpa only [zeroOrderMulLaplaceJet_subprincipal] using continuous_toCLM_comp hE (hL.2.2.1 a)
  · simpa only [zeroOrderMulLaplaceJet_zeroOrder] using continuous_toCLM_comp hE hL.2.2.2

theorem wodzickiDensity_continuous {O : M → SecondOrderSymbolJet n F}
    {L : M → LaplaceSymbolJet n F} (hO : SecondOrderSymbolJet.IsContinuous O)
    (hL : LaplaceSymbolJet.IsContinuous L) {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    Continuous fun x : M ↦ wodzickiDensity (O x) (L x) m := by
  have hric : ∀ a b : Fin n, Continuous fun x ↦ (L x).ricci a b := fun a b ↦
    (continuous_finset_sum_fn Finset.univ (fun c x ↦ (L x).riemann c a c b)
      fun c _ ↦ hL.1 c a c b).congr fun x ↦ (LaplaceSymbolJet.ricci_def (L x) a b).symm
  have hscal : Continuous fun x ↦ (L x).scalarCurvature :=
    (continuous_finset_sum_fn Finset.univ (fun a x ↦ (L x).ricci a a)
      fun a _ ↦ hric a a).congr fun x ↦ (LaplaceSymbolJet.scalarCurvature_def (L x)).symm
  have hL_ss_sum : Continuous fun x ↦
      (∑ b : Fin n, (L x).constSubprincipal b ∘ₗ (L x).constSubprincipal b).toContinuousLinearMap :=
    continuous_toCLM_sum Finset.univ _ fun b _ ↦ continuous_toCLM_comp (hL.2.2.1 b) (hL.2.2.1 b)
  have hL_lin_sum : Continuous fun x ↦
      (∑ b : Fin n, (L x).linSubprincipal b b).toContinuousLinearMap :=
    continuous_toCLM_sum Finset.univ _ fun b _ ↦ hL.2.1 b b
  have hO_prin_sum : Continuous fun x ↦
      (∑ a : Fin n, (O x).principal a a).toContinuousLinearMap :=
    continuous_toCLM_sum Finset.univ _ fun a _ ↦ hO.1 a a
  have hterm1 : Continuous fun x ↦ ((24 : ℂ) • (O x).zeroOrder).toContinuousLinearMap :=
    continuous_toCLM_const_smul 24 hO.2.2
  have hterm2 : Continuous fun x ↦
      ((12 : ℂ) • ∑ a : Fin n,
        (O x).subprincipal a ∘ₗ (L x).constSubprincipal a).toContinuousLinearMap :=
    continuous_toCLM_const_smul 12
      (continuous_toCLM_sum Finset.univ _ fun a _ ↦ continuous_toCLM_comp (hO.2.1 a) (hL.2.2.1 a))
  have hterm3 : Continuous fun x ↦
      ((∑ a : Fin n, (O x).principal a a) ∘ₗ
        ((-12 : ℂ) • (L x).zeroOrder
          + (6 : ℂ) • ∑ b : Fin n, (L x).linSubprincipal b b
          - ((2 * (L x).scalarCurvature : ℝ) : ℂ) • LinearMap.id
          - (3 : ℂ) • ∑ b : Fin n, (L x).constSubprincipal b ∘ₗ (L x).constSubprincipal b)
      ).toContinuousLinearMap :=
    continuous_toCLM_comp hO_prin_sum
      (continuous_toCLM_sub
        (continuous_toCLM_sub
          (continuous_toCLM_add
            (continuous_toCLM_const_smul (-12) hL.2.2.2)
            (continuous_toCLM_const_smul 6 hL_lin_sum))
          (continuous_toCLM_smul_id (Complex.continuous_ofReal.comp (continuous_const.mul hscal))))
        (continuous_toCLM_const_smul 3 hL_ss_sum))
  have hterm4 : Continuous fun x ↦
      ((2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
        (O x).principal a b ∘ₗ
          ((-6 : ℂ) • (L x).linSubprincipal a b
            + ((2 * (L x).ricci a b : ℝ) : ℂ) • LinearMap.id
            - (3 : ℂ) • (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal b)
      ).toContinuousLinearMap :=
    continuous_toCLM_const_smul 2
      (continuous_toCLM_sum Finset.univ _ fun a _ ↦
        continuous_toCLM_sum Finset.univ _ fun b _ ↦
          continuous_toCLM_comp (hO.1 a b)
            (continuous_toCLM_sub
              (continuous_toCLM_add
                (continuous_toCLM_const_smul (-6) (hL.2.1 a b))
                (continuous_toCLM_smul_id
                  (Complex.continuous_ofReal.comp (continuous_const.mul (hric a b)))))
              (continuous_toCLM_const_smul 3 (continuous_toCLM_comp (hL.2.2.1 a) (hL.2.2.1 b)))))
  have hclm : Continuous fun x : M ↦
      (((24 : ℂ) • (O x).zeroOrder
        + (12 : ℂ) • ∑ a : Fin n, (O x).subprincipal a ∘ₗ (L x).constSubprincipal a
        + (∑ a : Fin n, (O x).principal a a) ∘ₗ
            ((-12 : ℂ) • (L x).zeroOrder
              + (6 : ℂ) • ∑ b : Fin n, (L x).linSubprincipal b b
              - ((2 * (L x).scalarCurvature : ℝ) : ℂ) • LinearMap.id
              - (3 : ℂ) • ∑ b : Fin n, (L x).constSubprincipal b ∘ₗ (L x).constSubprincipal b)
        + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
            (O x).principal a b ∘ₗ
              ((-6 : ℂ) • (L x).linSubprincipal a b
                + ((2 * (L x).ricci a b : ℝ) : ℂ) • LinearMap.id
                - (3 : ℂ) • (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal b)
      ).toContinuousLinearMap) :=
    continuous_toCLM_add (continuous_toCLM_add (continuous_toCLM_add hterm1 hterm2) hterm3) hterm4
  have hmul : Continuous fun x : M ↦
      ((unitSphereArea n / 24 : ℝ) : ℂ) *
        LinearMap.trace ℂ F
          ((24 : ℂ) • (O x).zeroOrder
            + (12 : ℂ) • ∑ a : Fin n, (O x).subprincipal a ∘ₗ (L x).constSubprincipal a
            + (∑ a : Fin n, (O x).principal a a) ∘ₗ
                ((-12 : ℂ) • (L x).zeroOrder
                  + (6 : ℂ) • ∑ b : Fin n, (L x).linSubprincipal b b
                  - ((2 * (L x).scalarCurvature : ℝ) : ℂ) • LinearMap.id
                  - (3 : ℂ) • ∑ b : Fin n,
                      (L x).constSubprincipal b ∘ₗ (L x).constSubprincipal b)
            + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
                (O x).principal a b ∘ₗ
                  ((-6 : ℂ) • (L x).linSubprincipal a b
                    + ((2 * (L x).ricci a b : ℝ) : ℂ) • LinearMap.id
                    - (3 : ℂ) • (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal b)) :=
    continuous_const.mul ((continuous_clmTrace (F := F)).comp hclm)
  exact hmul.congr fun x ↦ (wodzickiDensity_eq (O x) (L x) hm hn).symm

end Continuity

section ManifoldResidue

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem wodzickiDensity_integrable [CompactSpace M] {O : M → SecondOrderSymbolJet n F}
    {L : M → LaplaceSymbolJet n F} (hO : SecondOrderSymbolJet.IsContinuous O)
    (hL : LaplaceSymbolJet.IsContinuous L) {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    Integrable (fun x : M ↦ wodzickiDensity (O x) (L x) m)
      (TauCeti.riemannianVolume 𝓘(ℝ, E) M) :=
  (wodzickiDensity_continuous hO hL hm hn).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Global Wodzicki residue `Wres(O L^{-m})` over a closed Riemannian manifold `(M, g)` of
dimension `n = 2m`, defined as `∫_M wodzickiDensity (O x) (L x) m dvol_g(x)` when
`Module.finrank ℝ E = n` and guarded to `0` otherwise. -/
def wodzickiResidue (O : M → SecondOrderSymbolJet n F) (L : M → LaplaceSymbolJet n F)
    (m : ℕ) : ℂ :=
  if Module.finrank ℝ E = n then
    ∫ x : M, wodzickiDensity (O x) (L x) m ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M
  else 0

theorem wodzickiResidue_def (O : M → SecondOrderSymbolJet n F) (L : M → LaplaceSymbolJet n F)
    (m : ℕ) :
    wodzickiResidue (E := E) O L m =
      if Module.finrank ℝ E = n then
        ∫ x : M, wodzickiDensity (O x) (L x) m ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M
      else 0 := by
  rw [wodzickiResidue]

theorem wodzickiResidue_of_finrank (hdim : Module.finrank ℝ E = n)
    (O : M → SecondOrderSymbolJet n F) (L : M → LaplaceSymbolJet n F) (m : ℕ) :
    wodzickiResidue (E := E) O L m =
      ∫ x : M, wodzickiDensity (O x) (L x) m ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M := by
  simp [wodzickiResidue_def, hdim]

/-- Algebraic **Gilkey–Wodzicki trace identity** on an `n = 2m`-dimensional Riemannian manifold:
`Wres(O L^{-m}) = (ν_{n-1} / 24) ∫_M dvol_g Tr_F(...)`. -/
theorem wodzickiResidue_eq_of_finrank (hdim : Module.finrank ℝ E = n)
    (O : M → SecondOrderSymbolJet n F) (L : M → LaplaceSymbolJet n F)
    {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    wodzickiResidue (E := E) O L m =
      ((unitSphereArea n / 24 : ℝ) : ℂ) *
        ∫ x : M,
          LinearMap.trace ℂ F
            ((24 : ℂ) • (O x).zeroOrder
              + (12 : ℂ) • ∑ a : Fin n, (O x).subprincipal a ∘ₗ (L x).constSubprincipal a
              + (∑ a : Fin n, (O x).principal a a) ∘ₗ
                  ((-12 : ℂ) • (L x).zeroOrder
                    + (6 : ℂ) • ∑ b : Fin n, (L x).linSubprincipal b b
                    - ((2 * (L x).scalarCurvature : ℝ) : ℂ) • LinearMap.id
                    - (3 : ℂ) • ∑ b : Fin n,
                        (L x).constSubprincipal b ∘ₗ (L x).constSubprincipal b)
              + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
                  (O x).principal a b ∘ₗ
                    ((-6 : ℂ) • (L x).linSubprincipal a b
                      + ((2 * (L x).ricci a b : ℝ) : ℂ) • LinearMap.id
                      - (3 : ℂ) • (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal b))
          ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M := by
  rw [wodzickiResidue_of_finrank hdim]
  simp_rw [wodzickiDensity_eq _ _ hm hn]; rw [integral_const_mul]

/-- **Gilkey–Wodzicki trace theorem on closed Riemannian manifolds**: for `n = 2m ≥ 2` and
continuous symbol families `O, L` on compact `(M, g)`, `wodzickiDensity` is integrable and
`Wres(O L^{-m}) = (ν_{n-1} / 24) ∫_M dvol_g Tr_F(...)`. -/
theorem wodzickiResidue_eq [CompactSpace M] (hdim : Module.finrank ℝ E = n)
    (O : M → SecondOrderSymbolJet n F) (L : M → LaplaceSymbolJet n F)
    (hO : SecondOrderSymbolJet.IsContinuous O) (hL : LaplaceSymbolJet.IsContinuous L)
    {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    Integrable (fun x : M ↦ wodzickiDensity (O x) (L x) m)
        (TauCeti.riemannianVolume 𝓘(ℝ, E) M) ∧
      wodzickiResidue (E := E) O L m =
        ((unitSphereArea n / 24 : ℝ) : ℂ) *
          ∫ x : M,
            LinearMap.trace ℂ F
              ((24 : ℂ) • (O x).zeroOrder
                + (12 : ℂ) • ∑ a : Fin n, (O x).subprincipal a ∘ₗ (L x).constSubprincipal a
                + (∑ a : Fin n, (O x).principal a a) ∘ₗ
                    ((-12 : ℂ) • (L x).zeroOrder
                      + (6 : ℂ) • ∑ b : Fin n, (L x).linSubprincipal b b
                      - ((2 * (L x).scalarCurvature : ℝ) : ℂ) • LinearMap.id
                      - (3 : ℂ) • ∑ b : Fin n,
                          (L x).constSubprincipal b ∘ₗ (L x).constSubprincipal b)
                + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
                    (O x).principal a b ∘ₗ
                      ((-6 : ℂ) • (L x).linSubprincipal a b
                        + ((2 * (L x).ricci a b : ℝ) : ℂ) • LinearMap.id
                        - (3 : ℂ) • (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal b))
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M :=
  ⟨wodzickiDensity_integrable hO hL hm hn, wodzickiResidue_eq_of_finrank hdim O L hm hn⟩

/-- Algebraic **zeroth-order Gilkey–Wodzicki identity** on an `n = 2m`-dimensional manifold:
`Wres(E L^{-m+1}) = ((n - 2) ν_{n-1} / 24) ∫ dvol_g Tr_F(E (-12 Q + 6 P_{aa} - 2 R - 3 S_a²))`. -/
theorem wodzickiResidue_zeroOrder_of_finrank (hdim : Module.finrank ℝ E = n)
    (E₀ : M → (F →ₗ[ℂ] F)) (L : M → LaplaceSymbolJet n F)
    {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    wodzickiResidue (E := E) (fun x ↦ zeroOrderMulLaplaceJet (E₀ x) (L x)) L m =
      ((((n : ℝ) - 2) * unitSphereArea n / 24 : ℝ) : ℂ) *
        ∫ x : M,
          LinearMap.trace ℂ F
            ((E₀ x) ∘ₗ
              ((-12 : ℂ) • (L x).zeroOrder
                + (6 : ℂ) • ∑ a : Fin n, (L x).linSubprincipal a a
                - ((2 * (L x).scalarCurvature : ℝ) : ℂ) • LinearMap.id
                - (3 : ℂ) • ∑ a : Fin n, (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal a))
          ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M := by
  rw [wodzickiResidue_of_finrank hdim]
  simp_rw [wodzickiDensity_zeroOrder _ _ hm hn]; rw [integral_const_mul]

/-- **Zeroth-order Gilkey–Wodzicki corollary**: on compact `(M, g)` with continuous `E(x)` and `L`,
the local residue density is integrable and `Wres(E L^{-m+1})` equals
`((n - 2) ν_{n-1} / 24) ∫_M dvol_g Tr_F(E (-12 Q + 6 P_{aa} - 2 R - 3 S_a S_a))`. -/
theorem wodzickiResidue_zeroOrder [CompactSpace M] (hdim : Module.finrank ℝ E = n)
    (E₀ : M → (F →ₗ[ℂ] F)) (L : M → LaplaceSymbolJet n F)
    (hE : Continuous fun x ↦ (E₀ x).toContinuousLinearMap)
    (hL : LaplaceSymbolJet.IsContinuous L)
    {m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    Integrable (fun x : M ↦ wodzickiDensity (zeroOrderMulLaplaceJet (E₀ x) (L x)) (L x) m)
        (TauCeti.riemannianVolume 𝓘(ℝ, E) M) ∧
      wodzickiResidue (E := E) (fun x ↦ zeroOrderMulLaplaceJet (E₀ x) (L x)) L m =
        ((((n : ℝ) - 2) * unitSphereArea n / 24 : ℝ) : ℂ) *
          ∫ x : M,
            LinearMap.trace ℂ F
              ((E₀ x) ∘ₗ
                ((-12 : ℂ) • (L x).zeroOrder
                  + (6 : ℂ) • ∑ a : Fin n, (L x).linSubprincipal a a
                  - ((2 * (L x).scalarCurvature : ℝ) : ℂ) • LinearMap.id
                  - (3 : ℂ) • ∑ a : Fin n, (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal a))
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M :=
  ⟨wodzickiDensity_integrable (SecondOrderSymbolJet.IsContinuous.zeroOrderMulLaplaceJet hE hL) hL
      hm hn,
   wodzickiResidue_zeroOrder_of_finrank hdim E₀ L hm hn⟩

/-- **Trace-subtracted Gilkey–Wodzicki corollary**: for `n = 2m > 2` and continuous symbol
families `O, L` on compact `(M, g)`, subtracting `(1 / (n - 2)) F^{aa} L` from `O` eliminates the
scalar-trace term `F^{aa}(...)`. -/
theorem wodzickiResidue_sub_trace [CompactSpace M] (hdim : Module.finrank ℝ E = n)
    (O : M → SecondOrderSymbolJet n F) (L : M → LaplaceSymbolJet n F)
    (hO : SecondOrderSymbolJet.IsContinuous O) (hL : LaplaceSymbolJet.IsContinuous L)
    {m : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m) :
    wodzickiResidue (E := E) O L m -
      wodzickiResidue (E := E)
        (fun x ↦ zeroOrderMulLaplaceJet
          ((((n : ℝ) - 2)⁻¹ : ℂ) • ∑ a : Fin n, (O x).principal a a) (L x)) L m =
      ((unitSphereArea n / 24 : ℝ) : ℂ) *
        ∫ x : M,
          LinearMap.trace ℂ F
            ((24 : ℂ) • (O x).zeroOrder
              + (12 : ℂ) • ∑ a : Fin n, (O x).subprincipal a ∘ₗ (L x).constSubprincipal a
              + (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
                  (O x).principal a b ∘ₗ
                    ((-6 : ℂ) • (L x).linSubprincipal a b
                      + ((2 * (L x).ricci a b : ℝ) : ℂ) • LinearMap.id
                      - (3 : ℂ) • (L x).constSubprincipal a ∘ₗ (L x).constSubprincipal b))
          ∂TauCeti.riemannianVolume 𝓘(ℝ, E) M := by
  have hm1 : 1 ≤ m := by omega
  have hintO : Integrable (fun x : M ↦ wodzickiDensity (O x) (L x) m)
      (TauCeti.riemannianVolume 𝓘(ℝ, E) M) :=
    wodzickiDensity_integrable hO hL hm1 hn
  have hE0 : Continuous fun x : M ↦
      (((((n : ℝ) - 2)⁻¹ : ℂ) • ∑ a : Fin n, (O x).principal a a)).toContinuousLinearMap :=
    continuous_toCLM_const_smul _ (continuous_toCLM_sum Finset.univ _ fun a _ ↦ hO.1 a a)
  have hintE : Integrable (fun x : M ↦
      wodzickiDensity
        (zeroOrderMulLaplaceJet
          ((((n : ℝ) - 2)⁻¹ : ℂ) • ∑ a : Fin n, (O x).principal a a) (L x)) (L x) m)
      (TauCeti.riemannianVolume 𝓘(ℝ, E) M) :=
    wodzickiDensity_integrable (SecondOrderSymbolJet.IsContinuous.zeroOrderMulLaplaceJet hE0 hL) hL
      hm1 hn
  rw [wodzickiResidue_of_finrank hdim, wodzickiResidue_of_finrank hdim, ← integral_sub hintO hintE]
  simp_rw [wodzickiDensity_sub_trace _ _ hm hn]; rw [integral_const_mul]

end ManifoldResidue

end WodzickiResidue
