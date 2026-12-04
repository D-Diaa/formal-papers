module

public import PaperLib.Analysis.PDE.EricksenLeslie.Kinematics
public import PaperLib.Analysis.PDE.EricksenLeslie.SobolevWirtinger

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Eight-Parameter Ericksen–Leslie System, Parodi Coercivity, and Global Weak Solutions

Coupled incompressible tangential hydrodynamics on $(\mathbb{S}^2, dv_0)$ for the full
eight-parameter Ericksen–Leslie liquid-crystal system: Parodi thermodynamic compatibility,
$\alpha_0$-coercive Leslie dissipation, co-rotational director rate, six-term Leslie viscous
stress, Ericksen elastic stress, tangential flux divergence, dissipation density, classical smooth
solutions, admissible initial data, total kinetic-plus-Dirichlet energy, global weak solutions
with finite singular set, and asymptotic bubble-tree decompositions (under standard Lean axioms).

## Main declarations

- `PaperLib.EricksenLeslie.IsThermodynamicallyCompatible`,
  `PaperLib.EricksenLeslie.HasCoerciveLeslieDissipation`: Parodi reciprocity and
  $\alpha_0$-coercive Leslie viscous dissipation for $p \in \mathbb{R}^8$.
- `PaperLib.EricksenLeslie.corotationalRate`, `PaperLib.EricksenLeslie.leslieStress`,
  `PaperLib.EricksenLeslie.ericksenStress`, `PaperLib.EricksenLeslie.sphereFluxDiv`,
  `PaperLib.EricksenLeslie.elDissipationDensity`: constitutive stresses, tangential flux
  divergence, and entropy production density.
- `PaperLib.EricksenLeslie.IsClassicalELSolution`,
  `PaperLib.EricksenLeslie.IsAdmissibleELInitialData`, `PaperLib.EricksenLeslie.elTotalEnergy`,
  `PaperLib.EricksenLeslie.IsGlobalWeakELSolution`,
  `PaperLib.EricksenLeslie.IsAsymptoticBubbleTree`: smooth and global weak solution predicates,
  total energy, and asymptotic bubble-tree decompositions.
- `PaperLib.EricksenLeslie.hasDerivAt_kineticEnergy`,
  `PaperLib.EricksenLeslie.hasDerivAt_dirichletEnergy`,
  `PaperLib.EricksenLeslie.hasDerivAt_elTotalEnergy`: classical differentiation of kinetic,
  Dirichlet, and total energies via flux duality and Green's identity.
- `PaperLib.EricksenLeslie.inner_corotationalRate_self_eq_zero`,
  `PaperLib.EricksenLeslie.elDissipationDensity_eq_quadratic`,
  `PaperLib.EricksenLeslie.elDissipationDensity_coercive_pointwise`,
  `PaperLib.EricksenLeslie.elDissipationDensity_nonneg`,
  `PaperLib.EricksenLeslie.integral_elDissipationDensity_ge_covDeriv`,
  `PaperLib.EricksenLeslie.integral_elDissipationDensity_ge_L2`: Parodi quadratic reduction and
  pointwise/spatial coercive dissipation bounds.
- `PaperLib.EricksenLeslie.hasWeakSphereTension_of_isGlobalWeakELSolution`: regular-time weak
  spherical tension.
- `PaperLib.EricksenLeslie.isotropicELParams`,
  `PaperLib.EricksenLeslie.isThermodynamicallyCompatible_isotropicELParams`,
  `PaperLib.EricksenLeslie.hasCoerciveLeslieDissipation_isotropicELParams`,
  `PaperLib.EricksenLeslie.isAdmissibleELInitialData_stationary_harmonic`,
  `PaperLib.EricksenLeslie.isClassicalELSolution_stationary_harmonic`,
  `PaperLib.EricksenLeslie.isGlobalWeakELSolution_stationary_harmonic`,
  `PaperLib.EricksenLeslie.isAsymptoticBubbleTree_stationary_harmonic`, and negative
  non-witnesses.

## References

- H. Bahouri, J.-Y. Chemin & R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften **343**, Springer Berlin Heidelberg,
  2011, `doi:10.1007/978-3-642-16830-7`.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, 2010, `doi:10.1090/gsm/019`.
- M.-C. Hong, *Global existence of solutions of the simplified Ericksen–Leslie system in dimension
  two*, Calc. Var. Partial Differential Equations **40** (2011), no. 1–2, 15–36,
  `doi:10.1007/s00526-010-0331-5`.
- J. Huang, F. Lin & C. Wang, *Regularity and Existence of Global Solutions to the Ericksen-Leslie
  System in $\mathbb{R}^2$*, Comm. Math. Phys. **331** (2014), no. 2, 805–850,
  `doi:10.1007/s00220-014-2079-9`.
- F.-H. Lin & C. Liu, *Existence of Solutions for the Ericksen-Leslie System*, Arch. Ration. Mech.
  Anal. **154** (2000), no. 2, 135–156, `doi:10.1007/s002050000102`.
- F. Lin & C. Wang, *The Analysis of Harmonic Maps and Their Heat Flows*, World Scientific,
  2008, `doi:10.1142/6679`.
- H. Wu, X. Xu & C. Liu, *On the General Ericksen–Leslie System: Parodi's Relation, Well-Posedness
  and Stability*, Arch. Ration. Mech. Anal. **208** (2013), no. 1, 59–107,
  `doi:10.1007/s00205-012-0588-2`.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

private noncomputable abbrev S2 := Metric.sphere (0 : Vec3) 1

/-! ### Constitutive parameters, stresses, solutions, and bubble trees -/

/-- Parodi thermodynamic compatibility for $p = (\lambda_1, \lambda_2, \mu_1, \mu_2, \mu_3, \mu_4,
\mu_5, \mu_6) \in \mathbb{R}^8$: $\mu_2 + \mu_3 = \mu_6 - \mu_5$, $\lambda_1 = \mu_3 - \mu_2 > 0$,
and $\lambda_2 = \mu_6 - \mu_5$. -/
@[expose] def IsThermodynamicallyCompatible (p : Fin 8 → ℝ) : Prop :=
  p 3 + p 4 = p 7 - p 6 ∧ p 0 = p 4 - p 3 ∧ 0 < p 0 ∧ p 1 = p 7 - p 6

lemma isThermodynamicallyCompatible_def (p : Fin 8 → ℝ) :
    IsThermodynamicallyCompatible p =
      (p 3 + p 4 = p 7 - p 6 ∧ p 0 = p 4 - p 3 ∧ 0 < p 0 ∧ p 1 = p 7 - p 6) := rfl

@[grind =] lemma isThermodynamicallyCompatible_iff (p : Fin 8 → ℝ) :
    IsThermodynamicallyCompatible p ↔
      p 3 + p 4 = p 7 - p 6 ∧ p 0 = p 4 - p 3 ∧ 0 < p 0 ∧ p 1 = p 7 - p 6 := Iff.rfl

/-- Pointwise $\alpha_0$-coercive Leslie viscous dissipation inequality for $p \in \mathbb{R}^8$
and $\alpha_0 \in \mathbb{R}$. -/
@[expose] def HasCoerciveLeslieDissipation (p : Fin 8 → ℝ) (α₀ : ℝ) : Prop :=
  0 < p 0 ∧ 0 < α₀ ∧
  ∀ d N : Vec3, ‖d‖ = 1 → ⟪N, d⟫ = 0 →
    ∀ A : Fin 3 → Fin 3 → ℝ, (∀ i j, A i j = A j i) → (∑ i : Fin 3, A i i = 0) →
      let Ad : Vec3 := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, A i j * d j
      let normASq := ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2
      (p 0)⁻¹ * ‖p 0 • N + p 1 • (Ad - ⟪d, Ad⟫ • d)‖ ^ 2 + 2 * α₀ * normASq ≤
        p 2 * ⟪d, Ad⟫ ^ 2 + p 5 * normASq + (p 6 + p 7) * ‖Ad‖ ^ 2 +
          p 0 * ‖N‖ ^ 2 + 2 * p 1 * ⟪N, Ad⟫

@[grind =] lemma hasCoerciveLeslieDissipation_def (p : Fin 8 → ℝ) (α₀ : ℝ) :
    HasCoerciveLeslieDissipation p α₀ ↔
      0 < p 0 ∧ 0 < α₀ ∧
      ∀ d N : Vec3, ‖d‖ = 1 → ⟪N, d⟫ = 0 →
        ∀ A : Fin 3 → Fin 3 → ℝ, (∀ i j, A i j = A j i) → (∑ i : Fin 3, A i i = 0) →
          let Ad : Vec3 := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, A i j * d j
          let normASq := ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2
          (p 0)⁻¹ * ‖p 0 • N + p 1 • (Ad - ⟪d, Ad⟫ • d)‖ ^ 2 + 2 * α₀ * normASq ≤
            p 2 * ⟪d, Ad⟫ ^ 2 + p 5 * normASq + (p 6 + p 7) * ‖Ad‖ ^ 2 +
              p 0 * ‖N‖ ^ 2 + 2 * p 1 * ⟪N, Ad⟫ := Iff.rfl

/-- Co-rotational director rate $N(u, d)(t, x) = \partial_t d(t, x) +
(u(t) \cdot \nabla_{\mathbb{S}^2}) d(t)(x) - \Omega(u(t))(x)\,d(t, x)$. -/
@[expose] noncomputable def corotationalRate (u d : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Vec3 :=
  deriv (fun s ↦ d s x) t + sphereDirTransport (u t) (d t) x -
    sphereVorticityMulVec (u t) x (d t x)

lemma corotationalRate_def (u d : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    corotationalRate u d t x = deriv (fun s ↦ d s x) t + sphereDirTransport (u t) (d t) x -
      sphereVorticityMulVec (u t) x (d t x) := rfl

@[grind =] lemma corotationalRate_apply (u d : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    corotationalRate u d t x = deriv (fun s ↦ d s x) t + sphereDirTransport (u t) (d t) x -
      sphereVorticityMulVec (u t) x (d t x) := rfl

/-- Six-term Leslie viscous stress tensor $\sigma^L_p(u, d)_{ij}(t, x)$. -/
@[expose] noncomputable def leslieStress (p : Fin 8 → ℝ) (u d : ℝ → Vec3 → Vec3) (t : ℝ)
    (x : Vec3) (i j : Fin 3) : ℝ :=
  let Ad := sphereStrainMulVec (u t) x (d t x)
  let N := corotationalRate u d t x
  p 2 * ⟪d t x, Ad⟫ * d t x i * d t x j + p 3 * N i * d t x j + p 4 * d t x i * N j +
    p 5 * sphereStrain (u t) x i j + p 6 * Ad i * d t x j + p 7 * Ad j * d t x i

lemma leslieStress_def (p : Fin 8 → ℝ) (u d : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) (i j : Fin 3) :
    leslieStress p u d t x i j =
      p 2 * ⟪d t x, sphereStrainMulVec (u t) x (d t x)⟫ * d t x i * d t x j +
        p 3 * corotationalRate u d t x i * d t x j + p 4 * d t x i * corotationalRate u d t x j +
        p 5 * sphereStrain (u t) x i j + p 6 * sphereStrainMulVec (u t) x (d t x) i * d t x j +
        p 7 * sphereStrainMulVec (u t) x (d t x) j * d t x i := rfl

@[grind =] lemma leslieStress_apply (p : Fin 8 → ℝ) (u d : ℝ → Vec3 → Vec3) (t : ℝ)
    (x : Vec3) (i j : Fin 3) :
    leslieStress p u d t x i j =
      p 2 * ⟪d t x, sphereStrainMulVec (u t) x (d t x)⟫ * d t x i * d t x j +
        p 3 * corotationalRate u d t x i * d t x j + p 4 * d t x i * corotationalRate u d t x j +
        p 5 * sphereStrain (u t) x i j + p 6 * sphereStrainMulVec (u t) x (d t x) i * d t x j +
        p 7 * sphereStrainMulVec (u t) x (d t x) j * d t x i := rfl

/-- Ericksen elastic stress tensor $(\nabla_{\mathbb{S}^2} d \odot \nabla_{\mathbb{S}^2} d)_{ij}(x)
= \langle (\nabla_{\mathbb{S}^2} d)_i(x), (\nabla_{\mathbb{S}^2} d)_j(x)\rangle$. -/
@[expose] noncomputable def ericksenStress (d : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ :=
  ⟪sphereVecGrad i d x, sphereVecGrad j d x⟫

lemma ericksenStress_def (d : Vec3 → Vec3) :
    ericksenStress d = fun x i j ↦ ⟪sphereVecGrad i d x, sphereVecGrad j d x⟫ := rfl

@[grind =] lemma ericksenStress_apply (d : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    ericksenStress d x i j = ⟪sphereVecGrad i d x, sphereVecGrad j d x⟫ := rfl

/-- Tangential flux divergence $(\mathrm{div}_{\mathbb{S}^2}^{\mathrm{flux}} S)_i(x) =
\sum_{j=1}^3 (\nabla_{\mathbb{S}^2} S_{ij}(x))_j - 2 \sum_{j=1}^3 x_j S_{ij}(x)$. -/
@[expose] noncomputable def sphereFluxDiv (S : Vec3 → Fin 3 → Fin 3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦
    (∑ j : Fin 3, sphereGrad (fun y ↦ S y i j) x j) - 2 * ∑ j : Fin 3, x j * S x i j

lemma sphereFluxDiv_def (S : Vec3 → Fin 3 → Fin 3 → ℝ) (x : Vec3) :
    sphereFluxDiv S x = WithLp.toLp 2 fun i ↦
      (∑ j : Fin 3, sphereGrad (fun y ↦ S y i j) x j) - 2 * ∑ j : Fin 3, x j * S x i j := rfl

@[grind =] lemma sphereFluxDiv_apply (S : Vec3 → Fin 3 → Fin 3 → ℝ) (x : Vec3) (i : Fin 3) :
    sphereFluxDiv S x i =
      (∑ j : Fin 3, sphereGrad (fun y ↦ S y i j) x j) - 2 * ∑ j : Fin 3, x j * S x i j := rfl

/-- Ericksen–Leslie dissipation density $\mathcal{D}_p(u, d)(t, x)$. -/
@[expose] noncomputable def elDissipationDensity (p : Fin 8 → ℝ) (u d : ℝ → Vec3 → Vec3) (t : ℝ)
    (x : Vec3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, leslieStress p u d t x i j * sphereVelGrad (u t) x i j) +
    p 0 * ‖corotationalRate u d t x‖ ^ 2 +
    ⟪sphereVecLaplacian (d t) x, sphereVorticityMulVec (u t) x (d t x)⟫ +
    p 1 * ⟪sphereStrainMulVec (u t) x (d t x), corotationalRate u d t x⟫

lemma elDissipationDensity_def (p : Fin 8 → ℝ) (u d : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    elDissipationDensity p u d t x =
      (∑ i : Fin 3, ∑ j : Fin 3, leslieStress p u d t x i j * sphereVelGrad (u t) x i j) +
        p 0 * ‖corotationalRate u d t x‖ ^ 2 +
        ⟪sphereVecLaplacian (d t) x, sphereVorticityMulVec (u t) x (d t x)⟫ +
        p 1 * ⟪sphereStrainMulVec (u t) x (d t x), corotationalRate u d t x⟫ := rfl

@[grind =] lemma elDissipationDensity_apply (p : Fin 8 → ℝ) (u d : ℝ → Vec3 → Vec3) (t : ℝ)
    (x : Vec3) :
    elDissipationDensity p u d t x =
      (∑ i : Fin 3, ∑ j : Fin 3, leslieStress p u d t x i j * sphereVelGrad (u t) x i j) +
        p 0 * ‖corotationalRate u d t x‖ ^ 2 +
        ⟪sphereVecLaplacian (d t) x, sphereVorticityMulVec (u t) x (d t x)⟫ +
        p 1 * ⟪sphereStrainMulVec (u t) x (d t x), corotationalRate u d t x⟫ := rfl

/-- Classical smooth Ericksen–Leslie solution $(u, d, P)$ on $U_t \times \mathbb{S}^2$ for $p$. -/
@[expose] def IsClassicalELSolution (p : Fin 8 → ℝ) (Ut : Set ℝ) (u d : ℝ → Vec3 → Vec3)
    (P : ℝ → Vec3 → ℝ) : Prop :=
  IsOpen Ut ∧
  ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ u q.1 q.2) (Ut ×ˢ ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
  ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ d q.1 q.2) (Ut ×ˢ ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
  ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ P q.1 q.2) (Ut ×ˢ ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
  (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u t z, z⟫ = 0) ∧
  (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereDiv (u t) z = 0) ∧
  (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖d t z‖ = 1) ∧
  (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1,
    deriv (fun s ↦ u s z) t + sphereConvect (u t) z + sphereGrad (P t) z =
      tangentProj z (-(sphereFluxDiv (ericksenStress (d t)) z) +
        sphereFluxDiv (leslieStress p u d t) z)) ∧
  (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1,
    p 0 • corotationalRate u d t z + p 1 • sphereStrainMulVec (u t) z (d t z) =
      sphereTension (d t) z +
        p 1 • (⟪d t z, sphereStrainMulVec (u t) z (d t z)⟫ • d t z))

@[grind =] lemma isClassicalELSolution_def (p : Fin 8 → ℝ) (Ut : Set ℝ) (u d : ℝ → Vec3 → Vec3)
    (P : ℝ → Vec3 → ℝ) :
    IsClassicalELSolution p Ut u d P ↔
      IsOpen Ut ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ u q.1 q.2) (Ut ×ˢ ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ d q.1 q.2) (Ut ×ˢ ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ P q.1 q.2) (Ut ×ˢ ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
      (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u t z, z⟫ = 0) ∧
      (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereDiv (u t) z = 0) ∧
      (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖d t z‖ = 1) ∧
      (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1,
        deriv (fun s ↦ u s z) t + sphereConvect (u t) z + sphereGrad (P t) z =
          tangentProj z (-(sphereFluxDiv (ericksenStress (d t)) z) +
            sphereFluxDiv (leslieStress p u d t) z)) ∧
      (∀ t ∈ Ut, ∀ z ∈ Metric.sphere (0 : Vec3) 1,
        p 0 • corotationalRate u d t z + p 1 • sphereStrainMulVec (u t) z (d t z) =
          sphereTension (d t) z +
            p 1 • (⟪d t z, sphereStrainMulVec (u t) z (d t z)⟫ • d t z)) := Iff.rfl

/-- Admissible Ericksen–Leslie initial data: $u_0 \in L^2_\sigma(\mathbb{S}^2; T\mathbb{S}^2)$
and $d_0 \in H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
@[expose] def IsAdmissibleELInitialData (u₀ d₀ : Vec3 → Vec3) : Prop :=
  IsDivFreeTangentL2 u₀ ∧ MemSphereMapH1 d₀

lemma isAdmissibleELInitialData_def (u₀ d₀ : Vec3 → Vec3) :
    IsAdmissibleELInitialData u₀ d₀ = (IsDivFreeTangentL2 u₀ ∧ MemSphereMapH1 d₀) := rfl

@[grind =] lemma isAdmissibleELInitialData_iff (u₀ d₀ : Vec3 → Vec3) :
    IsAdmissibleELInitialData u₀ d₀ ↔ IsDivFreeTangentL2 u₀ ∧ MemSphereMapH1 d₀ := Iff.rfl

/-- Total kinetic-plus-Dirichlet energy $\mathcal{E}(u, d)(t) =
\frac{1}{2}\|u(t)\|_{L^2(\mathbb{S}^2)}^2 + E(d(t))$. -/
@[expose] noncomputable def elTotalEnergy (u d : ℝ → Vec3 → Vec3) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sphereL2NormSq (u t) + sphereDirichletEnergy (d t)

lemma elTotalEnergy_def (u d : ℝ → Vec3 → Vec3) :
    elTotalEnergy u d = fun t ↦ (1 / 2 : ℝ) * sphereL2NormSq (u t) + sphereDirichletEnergy (d t) :=
  rfl

@[grind =] lemma elTotalEnergy_apply (u d : ℝ → Vec3 → Vec3) (t : ℝ) :
    elTotalEnergy u d t = (1 / 2 : ℝ) * sphereL2NormSq (u t) + sphereDirichletEnergy (d t) := rfl

/-- Global weak Ericksen–Leslie solution $(u, d, P, \mathcal{S})$ on $[0, \infty) \times
\mathbb{S}^2$ for parameters $(p, \alpha_0)$ and initial data $(u_0, d_0)$. -/
@[expose] def IsGlobalWeakELSolution (p : Fin 8 → ℝ) (α₀ : ℝ) (u₀ d₀ : Vec3 → Vec3)
    (u d : ℝ → Vec3 → Vec3) (P : ℝ → Vec3 → ℝ) (S : Finset ℝ) : Prop :=
  (IsThermodynamicallyCompatible p ∧ HasCoerciveLeslieDissipation p α₀ ∧
    IsAdmissibleELInitialData u₀ d₀ ∧ ∀ T ∈ S, 0 < T) ∧
  ((fun z : Metric.sphere (0 : Vec3) 1 ↦ u 0 z.1) =ᵐ[sphereMeasure2] (fun z ↦ u₀ z.1) ∧
    (fun z : Metric.sphere (0 : Vec3) 1 ↦ d 0 z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₀ z.1)) ∧
  ((∀ t ≥ 0, IsDivFreeTangentL2 (u t) ∧ MemSphereMapH1 (d t)) ∧
    ∃ M ≥ 0, ∀ t ≥ 0, sphereL2NormSq (u t) + sphereDirichletEnergy (d t) ≤ M) ∧
  (IntegrableOn (fun t ↦ sphereHkNormSq 1 (u t) + sphereL2NormSq (sphereTension (d t)))
      (Set.Ioi 0 \ (S : Set ℝ)) volume ∧
    IsClassicalELSolution p (Set.Ioi 0 \ (S : Set ℝ)) u d P) ∧
  (∀ T ∈ S, ∃ x₀ ∈ Metric.sphere (0 : Vec3) 1,
    ∀ r > 0, ∀ ε > 0, ∀ δ > 0,
      ∃ t ∈ Set.Ioo (max 0 (T - δ)) T \ (S : Set ℝ),
        8 * Real.pi - ε ≤
          ∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r},
            (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2) ∧
  ((∀ s t, 0 ≤ s → s ≤ t → elTotalEnergy u d t ≤ elTotalEnergy u d s) ∧
    (∀ s t, 0 ≤ s → s ≤ t → (Set.Ioc s t) ∩ (S : Set ℝ) = ∅ →
      IntegrableOn (fun τ ↦ ∫ z : Metric.sphere (0 : Vec3) 1,
        elDissipationDensity p u d τ z.1 ∂sphereMeasure2) (Set.Ioc s t) volume ∧
      elTotalEnergy u d t +
        ∫ τ in Set.Ioc s t, (∫ z : Metric.sphere (0 : Vec3) 1,
          elDissipationDensity p u d τ z.1 ∂sphereMeasure2) =
        elTotalEnergy u d s)) ∧
  ((∀ t₀ ≥ 0,
      Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ u t x - u t₀ x)) (𝓝[>] t₀) (𝓝 0) ∧
      Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ d t x - d t₀ x)) (𝓝[>] t₀) (𝓝 0) ∧
      ∀ i : Fin 3, Tendsto (fun t ↦ sphereL2NormSq (fun x ↦
        weakSphereGrad (d t) i x - weakSphereGrad (d t₀) i x)) (𝓝[>] t₀) (𝓝 0)) ∧
    (∀ T > 0,
      (∀ Ψ : Vec3 → Vec3, MemLp (fun z : Metric.sphere (0 : Vec3) 1 ↦ Ψ z.1) 2 sphereMeasure2 →
        Tendsto (fun t ↦ ∫ z : Metric.sphere (0 : Vec3) 1, ⟪u t z.1, Ψ z.1⟫ ∂sphereMeasure2)
          (𝓝[<] T) (𝓝 (∫ z : Metric.sphere (0 : Vec3) 1, ⟪u T z.1, Ψ z.1⟫ ∂sphereMeasure2))) ∧
      TendstoWeakSphereH1 d (d T) (𝓝[<] T) ∧
      Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ d t x - d T x)) (𝓝[<] T) (𝓝 0)))

lemma isGlobalWeakELSolution_def (p : Fin 8 → ℝ) (α₀ : ℝ) (u₀ d₀ : Vec3 → Vec3)
    (u d : ℝ → Vec3 → Vec3) (P : ℝ → Vec3 → ℝ) (S : Finset ℝ) :
    IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S ↔
      (IsThermodynamicallyCompatible p ∧ HasCoerciveLeslieDissipation p α₀ ∧
        IsAdmissibleELInitialData u₀ d₀ ∧ ∀ T ∈ S, 0 < T) ∧
      ((fun z : Metric.sphere (0 : Vec3) 1 ↦ u 0 z.1) =ᵐ[sphereMeasure2] (fun z ↦ u₀ z.1) ∧
        (fun z : Metric.sphere (0 : Vec3) 1 ↦ d 0 z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₀ z.1)) ∧
      ((∀ t ≥ 0, IsDivFreeTangentL2 (u t) ∧ MemSphereMapH1 (d t)) ∧
        ∃ M ≥ 0, ∀ t ≥ 0, sphereL2NormSq (u t) + sphereDirichletEnergy (d t) ≤ M) ∧
      (IntegrableOn (fun t ↦ sphereHkNormSq 1 (u t) + sphereL2NormSq (sphereTension (d t)))
          (Set.Ioi 0 \ (S : Set ℝ)) volume ∧
        IsClassicalELSolution p (Set.Ioi 0 \ (S : Set ℝ)) u d P) ∧
      (∀ T ∈ S, ∃ x₀ ∈ Metric.sphere (0 : Vec3) 1,
        ∀ r > 0, ∀ ε > 0, ∀ δ > 0,
          ∃ t ∈ Set.Ioo (max 0 (T - δ)) T \ (S : Set ℝ),
            8 * Real.pi - ε ≤
              ∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r},
                (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2) ∧
      ((∀ s t, 0 ≤ s → s ≤ t → elTotalEnergy u d t ≤ elTotalEnergy u d s) ∧
        (∀ s t, 0 ≤ s → s ≤ t → (Set.Ioc s t) ∩ (S : Set ℝ) = ∅ →
          IntegrableOn (fun τ ↦ ∫ z : Metric.sphere (0 : Vec3) 1,
            elDissipationDensity p u d τ z.1 ∂sphereMeasure2) (Set.Ioc s t) volume ∧
          elTotalEnergy u d t +
            ∫ τ in Set.Ioc s t, (∫ z : Metric.sphere (0 : Vec3) 1,
              elDissipationDensity p u d τ z.1 ∂sphereMeasure2) =
            elTotalEnergy u d s)) ∧
      ((∀ t₀ ≥ 0,
          Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ u t x - u t₀ x)) (𝓝[>] t₀) (𝓝 0) ∧
          Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ d t x - d t₀ x)) (𝓝[>] t₀) (𝓝 0) ∧
          ∀ i : Fin 3, Tendsto (fun t ↦ sphereL2NormSq (fun x ↦
            weakSphereGrad (d t) i x - weakSphereGrad (d t₀) i x)) (𝓝[>] t₀) (𝓝 0)) ∧
        (∀ T > 0,
          (∀ Ψ : Vec3 → Vec3,
            MemLp (fun z : Metric.sphere (0 : Vec3) 1 ↦ Ψ z.1) 2 sphereMeasure2 →
              Tendsto (fun t ↦ ∫ z : Metric.sphere (0 : Vec3) 1,
                  ⟪u t z.1, Ψ z.1⟫ ∂sphereMeasure2)
                (𝓝[<] T) (𝓝 (∫ z : Metric.sphere (0 : Vec3) 1,
                  ⟪u T z.1, Ψ z.1⟫ ∂sphereMeasure2))) ∧
          TendstoWeakSphereH1 d (d T) (𝓝[<] T) ∧
          Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ d t x - d T x)) (𝓝[<] T) (𝓝 0))) := Iff.rfl

/-- Asymptotic bubble-tree decomposition $(t_n, d_\infty, \{\omega_j\}_{j=1}^K)$ along a
regular-time sequence $t_n \to +\infty$ avoiding the singular set $\mathcal{S}$. -/
@[expose] def IsAsymptoticBubbleTree (u d : ℝ → Vec3 → Vec3) (S : Finset ℝ) (tSeq : ℕ → ℝ)
    (dInf : Vec3 → Vec3) (K : ℕ) (bubbles : Fin K → Vec3 → Vec3) : Prop :=
  StrictMono tSeq ∧
  (∀ n, tSeq n ∈ Set.Ioi 0 \ (S : Set ℝ)) ∧
  Tendsto tSeq atTop atTop ∧
  IsSmoothSphereHarmonic dInf ∧
  (∀ j, IsSmoothSphereHarmonic (bubbles j) ∧ 0 < sphereDirichletEnergy (bubbles j)) ∧
  Tendsto (fun n ↦ sphereHkNormSq 1 (u (tSeq n))) atTop (𝓝 0) ∧
  TendstoWeakSphereH1 (fun n ↦ d (tSeq n)) dInf atTop ∧
  Tendsto (fun n ↦ sphereL2NormSq (fun x ↦ d (tSeq n) x - dInf x)) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ sphereDirichletEnergy (d (tSeq n))) atTop
    (𝓝 (sphereDirichletEnergy dInf + ∑ j, sphereDirichletEnergy (bubbles j))) ∧
  Tendsto (fun n ↦ sphereJacobianIntegral (d (tSeq n))) atTop
    (𝓝 (sphereJacobianIntegral dInf + ∑ j, sphereJacobianIntegral (bubbles j)))

lemma isAsymptoticBubbleTree_def (u d : ℝ → Vec3 → Vec3) (S : Finset ℝ) (tSeq : ℕ → ℝ)
    (dInf : Vec3 → Vec3) (K : ℕ) (bubbles : Fin K → Vec3 → Vec3) :
    IsAsymptoticBubbleTree u d S tSeq dInf K bubbles ↔
      StrictMono tSeq ∧
      (∀ n, tSeq n ∈ Set.Ioi 0 \ (S : Set ℝ)) ∧
      Tendsto tSeq atTop atTop ∧
      IsSmoothSphereHarmonic dInf ∧
      (∀ j, IsSmoothSphereHarmonic (bubbles j) ∧ 0 < sphereDirichletEnergy (bubbles j)) ∧
      Tendsto (fun n ↦ sphereHkNormSq 1 (u (tSeq n))) atTop (𝓝 0) ∧
      TendstoWeakSphereH1 (fun n ↦ d (tSeq n)) dInf atTop ∧
      Tendsto (fun n ↦ sphereL2NormSq (fun x ↦ d (tSeq n) x - dInf x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sphereDirichletEnergy (d (tSeq n))) atTop
        (𝓝 (sphereDirichletEnergy dInf + ∑ j, sphereDirichletEnergy (bubbles j))) ∧
      Tendsto (fun n ↦ sphereJacobianIntegral (d (tSeq n))) atTop
        (𝓝 (sphereJacobianIntegral dInf + ∑ j, sphereJacobianIntegral (bubbles j))) := Iff.rfl

/-! ### Private smoothness, differentiation, and flux-duality helpers -/

private noncomputable abbrev W0 : Set Vec3 := ({(0 : Vec3)}ᶜ : Set Vec3)

private lemma isOpen_W0 : IsOpen W0 := isClosed_singleton.isOpen_compl

private lemma norm_sq_vec3 (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma inner_vec3 (u v : Vec3) : ⟪u, v⟫ = ∑ i : Fin 3, u i * v i := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma proj_cd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {n : WithTop ℕ∞} {f : X → Vec3} (hf : ContDiffOn ℝ n f U) (i : Fin 3) :
    ContDiffOn ℝ n (fun x ↦ f x i) U :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hf (Set.mapsTo_univ _ _)

private lemma contDiffOn_toLp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {n : WithTop ℕ∞} {f : Fin 3 → X → ℝ} (hf : ∀ i, ContDiffOn ℝ n (f i) U) :
    ContDiffOn ℝ n (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) U := by
  have heq : (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) =
      fun x ↦ ∑ i : Fin 3, f i x • EuclideanSpace.single i (1 : ℝ) := by
    funext x; ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  rw [heq]; exact ContDiffOn.sum fun i _ ↦ (hf i).smul contDiffOn_const

private lemma cont_sph {E : Type*} [TopologicalSpace E] {f : Vec3 → E} (hf : ContinuousOn f W0) :
    Continuous (fun z : S2 ↦ f z.1) :=
  hf.comp_continuous continuous_subtype_val fun z ↦ sphere_subset_compl_zero z.2

private lemma int_sph {f : S2 → ℝ} (hf : Continuous f) : Integrable f sphereMeasure2 :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma diffAt_W0 {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 1 f W0) {x : Vec3} (hx : x ∈ W0) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (isOpen_W0.mem_nhds hx)).differentiableAt one_ne_zero

private lemma contDiffOn_sphereGrad_inf {f : Vec3 → ℝ} (hf : ContDiffOn ℝ ∞ f W0) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ sphereGrad f y i) W0 := by
  have hp : ∀ a : Fin 3, ContDiffOn ℝ ∞ (coordPartialDeriv a f) W0 := fun a ↦ by
    rw [show coordPartialDeriv a f =
        fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)) (fderiv ℝ f x) from
      funext (coordPartialDeriv_apply a f)]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen isOpen_W0 (m := ∞) (by simp))
  simp_rw [sphereGrad_apply]
  exact (hp i).sub ((ContDiffOn.sum fun j _ ↦
    (hp j).mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn).mul
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn)

private lemma slice_space_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ut : Set ℝ}
    {f : ℝ → Vec3 → E} (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) : ContDiffOn ℝ ∞ (f t) W0 :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨ht, hx⟩

private lemma hasDerivAt_prod_const (t : ℝ) (x : Vec3) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Vec3)) t := by
  have h := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
      (ContinuousLinearMap.toSpanSingleton ℝ (0 : Vec3)) =
      ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : Vec3)) := by
    ext <;> simp
  rwa [heq] at h

private lemma slice_time_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ut : Set ℝ} (hUt : IsOpen Ut) {f : ℝ → Vec3 → E}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) {x : Vec3} (hx : x ∈ W0) :
    HasDerivAt (fun s ↦ f s x)
      (fderiv ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (t, x) ((1 : ℝ), (0 : Vec3))) t := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (t, x) :=
    (hf.contDiffAt ((hUt.prod isOpen_W0).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
  simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_const t x)

private lemma deriv_time_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ut : Set ℝ} (hUt : IsOpen Ut) {f : ℝ → Vec3 → E}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) {x : Vec3} (hx : x ∈ W0) :
    deriv (fun s ↦ f s x) t =
      fderiv ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (t, x) ((1 : ℝ), (0 : Vec3)) :=
  (slice_time_hasDerivAt hUt hf ht hx).deriv

private lemma contDiffOn_deriv_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ut : Set ℝ} (hUt : IsOpen Ut) {f : ℝ → Vec3 → E}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ deriv (fun s ↦ f s q.2) q.1) (Ut ×ˢ W0) :=
  ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Vec3))).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen (hUt.prod isOpen_W0) (m := ∞) (by simp))).congr fun _ hq ↦
    deriv_time_eq_fderiv hUt hf hq.1 hq.2

private lemma coordPartialDeriv_eq_fderiv {Ut : Set ℝ} (hUt : IsOpen Ut) {f : ℝ → Vec3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) {x : Vec3} (hx : x ∈ W0) (i : Fin 3) :
    coordPartialDeriv i (f t) x =
      fderiv ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (t, x) ((0 : ℝ), EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (t, x) :=
    (hf.contDiffAt ((hUt.prod isOpen_W0).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [coordPartialDeriv_apply, show f t = (fun q : ℝ × Vec3 ↦ f q.1 q.2) ∘ (fun y ↦ (t, y))
    from rfl, hcomp.fderiv]; rfl

private lemma contDiffOn_coordPartialDeriv_joint {Ut : Set ℝ} (hUt : IsOpen Ut)
    {f : ℝ → Vec3 → ℝ} (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ coordPartialDeriv i (f q.1) q.2) (Ut ×ˢ W0) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i 1)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen (hUt.prod isOpen_W0) (m := ∞) (by simp))).congr fun _ hq ↦ by
    simpa [Function.comp_def] using coordPartialDeriv_eq_fderiv hUt hf hq.1 hq.2 i

private lemma contDiffOn_sphereGrad_joint {Ut : Set ℝ} (hUt : IsOpen Ut) {f : ℝ → Vec3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ sphereGrad (f q.1) q.2 i) (Ut ×ˢ W0) := by
  simp_rw [sphereGrad_apply]
  have hx : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ q.2 j) (Ut ×ˢ W0) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd).contDiffOn
  exact (contDiffOn_coordPartialDeriv_joint hUt hf i).sub
    ((ContDiffOn.sum fun j _ ↦ (contDiffOn_coordPartialDeriv_joint hUt hf j).mul (hx j)).mul (hx i))

private lemma hasDerivAt_coordPartialDeriv {Ut : Set ℝ} (hUt : IsOpen Ut) {f : ℝ → Vec3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) {x : Vec3} (hx : x ∈ W0) (i : Fin 3) :
    HasDerivAt (fun s ↦ coordPartialDeriv i (f s) x)
      (coordPartialDeriv i (fun y ↦ deriv (fun s ↦ f s y) t) x) t := by
  set F : ℝ × Vec3 → ℝ := fun q ↦ f q.1 q.2
  set v₁ : ℝ × Vec3 := ((1 : ℝ), (0 : Vec3))
  set v₂ : ℝ × Vec3 := ((0 : ℝ), EuclideanSpace.single i 1)
  have hca : ContDiffAt ℝ 2 F (t, x) :=
    (hf.of_le (by simp)).contDiffAt ((hUt.prod isOpen_W0).mem_nhds ⟨ht, hx⟩)
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hca.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun s ↦ fderiv ℝ F (s, x) v₂) (fderiv ℝ (fderiv ℝ F) (t, x) v₁ v₂) t := by
    simpa [v₁, Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ v₂).hasFDerivAt.comp (t, x) hdf.hasFDerivAt).comp_hasDerivAt
        t (hasDerivAt_prod_const t x)
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ F (t, y) v₁)
      (((ContinuousLinearMap.apply ℝ ℝ v₁).comp (fderiv ℝ (fderiv ℝ F) (t, x))).comp
        ((0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3))) x := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp (t, x) hdf.hasFDerivAt).comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hsymm : fderiv ℝ (fderiv ℝ F) (t, x) v₁ v₂ =
      coordPartialDeriv i (fun y ↦ deriv (fun s ↦ f s y) t) x := by
    rw [coordPartialDeriv_apply, (Filter.eventuallyEq_of_mem (isOpen_W0.mem_nhds hx) fun y hy ↦
      deriv_time_eq_fderiv hUt hf ht hy).fderiv_eq, h2.fderiv]
    exact hca.isSymmSndFDerivAt (by simp) v₁ v₂
  exact (hsymm ▸ h1).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hUt.mem_nhds ht) fun s hs ↦
      coordPartialDeriv_eq_fderiv hUt hf hs hx i)

private lemma hasDerivAt_sphereGrad {Ut : Set ℝ} (hUt : IsOpen Ut) {f : ℝ → Vec3 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) {x : Vec3} (hx : x ∈ W0) (i : Fin 3) :
    HasDerivAt (fun s ↦ sphereGrad (f s) x i)
      (sphereGrad (fun y ↦ deriv (fun s ↦ f s y) t) x i) t := by
  simp_rw [sphereGrad_apply]
  exact (hasDerivAt_coordPartialDeriv hUt hf ht hx i).sub
    ((HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_coordPartialDeriv hUt hf ht hx j).mul_const (x j)).mul_const (x i))

private lemma hasDerivAt_integral_sphere {Ut : Set ℝ} (hUt : IsOpen Ut) {g g' : ℝ → Vec3 → ℝ}
    (hg : ContinuousOn (fun q : ℝ × Vec3 ↦ g q.1 q.2) (Ut ×ˢ W0))
    (hg' : ContinuousOn (fun q : ℝ × Vec3 ↦ g' q.1 q.2) (Ut ×ˢ W0))
    (hd : ∀ s ∈ Ut, ∀ z ∈ S2, HasDerivAt (fun τ ↦ g τ z) (g' s z) s)
    {t : ℝ} (ht : t ∈ Ut) :
    HasDerivAt (fun τ ↦ ∫ z : S2, g τ z.1 ∂sphereMeasure2)
      (∫ z : S2, g' t z.1 ∂sphereMeasure2) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUt t ht
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hcb_sub : Metric.closedBall t δ ⊆ Ut := fun s hs ↦
    hball ((Metric.mem_closedBall.mp hs).trans_lt (half_lt_self hε))
  have hcomp : IsCompact (Metric.closedBall t δ ×ˢ (Set.univ : Set S2)) :=
    (isCompact_closedBall t δ).prod isCompact_univ
  have hcont_g' : ContinuousOn (fun p : ℝ × S2 ↦ g' p.1 p.2.1)
      (Metric.closedBall t δ ×ˢ Set.univ) :=
    hg'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨hcb_sub hp.1, sphere_subset_compl_zero p.2.2⟩
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_g'
  have hcont_g : ∀ s ∈ Ut, Continuous (fun z : S2 ↦ g s z.1) := fun s hs ↦
    hg.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun z ↦
      ⟨hs, sphere_subset_compl_zero z.2⟩
  have hcont_g't : Continuous (fun z : S2 ↦ g' t z.1) :=
    hg'.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun z ↦
      ⟨ht, sphere_subset_compl_zero z.2⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.closedBall_mem_nhds t hδ)
    (Filter.eventually_of_mem (hUt.mem_nhds ht) fun s hs ↦ (hcont_g s hs).aestronglyMeasurable)
    (int_sph (hcont_g t ht)) hcont_g't.aestronglyMeasurable
    (Eventually.of_forall fun z s hs ↦ hB (s, z) ⟨hs, Set.mem_univ z⟩) (integrable_const B)
    (Eventually.of_forall fun z s hs ↦ hd s (hcb_sub hs) z.1 z.2)).2

private lemma integral_inner_sphereFluxDiv_eq {S : Vec3 → Fin 3 → Fin 3 → ℝ}
    (hS : ∀ i j : Fin 3, ContDiffOn ℝ 1 (fun y ↦ S y i j) W0)
    {Φ : Vec3 → Vec3} (hΦ : ContDiffOn ℝ 1 Φ W0) :
    (∫ z : S2, ⟪sphereFluxDiv S z.1, Φ z.1⟫ ∂sphereMeasure2) =
      -(∫ z : S2, (∑ i : Fin 3, ∑ j : Fin 3, S z.1 i j * sphereVelGrad Φ z.1 i j)
        ∂sphereMeasure2) := by
  have hΦ1 := proj_cd hΦ
  have hstep : ∀ i j : Fin 3,
      (∫ z : S2, (sphereGrad (fun y ↦ S y i j) z.1 j - 2 * (z.1 j * S z.1 i j)) * Φ z.1 i
        ∂sphereMeasure2) =
      -(∫ z : S2, S z.1 i j * sphereVelGrad Φ z.1 i j ∂sphereMeasure2) := fun i j ↦ by
    have hibp := integral_sphereGrad_eq_two_mul j isOpen_W0 sphere_subset_compl_zero
      ((hS i j).mul (hΦ1 i))
    have hpt : ∀ z : S2, sphereGrad (fun y ↦ S y i j * Φ y i) z.1 j =
        S z.1 i j * sphereVelGrad Φ z.1 i j + sphereGrad (fun y ↦ S y i j) z.1 j * Φ z.1 i :=
      fun z ↦ by
        rw [sphereGrad_mul (diffAt_W0 (hS i j) (sphere_subset_compl_zero z.2))
          (diffAt_W0 (hΦ1 i) (sphere_subset_compl_zero z.2)) j, sphereVelGrad_apply]; ring
    have hi1 : Integrable (fun z : S2 ↦ S z.1 i j * sphereVelGrad Φ z.1 i j) sphereMeasure2 := by
      simp_rw [sphereVelGrad_apply]
      exact int_sph ((cont_sph (hS i j).continuousOn).mul
        (continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero (hΦ1 i) j))
    have hi2 : Integrable (fun z : S2 ↦ sphereGrad (fun y ↦ S y i j) z.1 j * Φ z.1 i)
        sphereMeasure2 :=
      int_sph ((continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero (hS i j) j).mul
        (cont_sph (hΦ1 i).continuousOn))
    have hi3 : Integrable (fun z : S2 ↦ 2 * (z.1 j * S z.1 i j) * Φ z.1 i) sphereMeasure2 :=
      int_sph ((continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        continuous_subtype_val).mul (cont_sph (hS i j).continuousOn))).mul
        (cont_sph (hΦ1 i).continuousOn))
    simp_rw [hpt] at hibp
    rw [integral_add hi1 hi2] at hibp
    have hmul : (∫ z : S2, 2 * (z.1 j * S z.1 i j) * Φ z.1 i ∂sphereMeasure2) =
        2 * ∫ z : S2, z.1 j * (S z.1 i j * Φ z.1 i) ∂sphereMeasure2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    simp_rw [sub_mul]; rw [integral_sub hi2 hi3, hmul]; linarith
  have hcont_l : ∀ i j : Fin 3, Continuous (fun z : S2 ↦
      (sphereGrad (fun y ↦ S y i j) z.1 j - 2 * (z.1 j * S z.1 i j)) * Φ z.1 i) := fun i j ↦
    ((continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero (hS i j) j).sub
      (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        continuous_subtype_val).mul (cont_sph (hS i j).continuousOn)))).mul
      (cont_sph (hΦ1 i).continuousOn)
  have hcont_r : ∀ i j : Fin 3, Continuous (fun z : S2 ↦ S z.1 i j * sphereVelGrad Φ z.1 i j) :=
    fun i j ↦ by
      simp_rw [sphereVelGrad_apply]
      exact (cont_sph (hS i j).continuousOn).mul
        (continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero (hΦ1 i) j)
  have hlhs : ∀ z : S2, ⟪sphereFluxDiv S z.1, Φ z.1⟫ = ∑ i : Fin 3, ∑ j : Fin 3,
      (sphereGrad (fun y ↦ S y i j) z.1 j - 2 * (z.1 j * S z.1 i j)) * Φ z.1 i := fun z ↦ by
    simp only [inner_vec3, sphereFluxDiv_apply, Fin.sum_univ_three]; ring
  simp_rw [hlhs]
  rw [integral_finsetSum _ fun i _ ↦ int_sph (continuous_finsetSum _ fun j _ ↦ hcont_l i j),
    integral_finsetSum _ fun i _ ↦ int_sph (continuous_finsetSum _ fun j _ ↦ hcont_r i j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ int_sph (hcont_l i j),
    integral_finsetSum _ fun j _ ↦ int_sph (hcont_r i j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hstep i j

private lemma sphereFluxDiv_ericksenStress_scalar {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f W0)
    {z : Vec3} (hz : z ∈ S2) (i : Fin 3) :
    (∑ j : Fin 3, sphereGrad (fun y ↦ sphereGrad f y i * sphereGrad f y j) z j) -
      2 * (∑ j : Fin 3, z j * (sphereGrad f z i * sphereGrad f z j)) =
      sphereLaplacian f z * sphereGrad f z i +
        sphereGrad (fun y ↦ (1 / 2 : ℝ) * ‖sphereGrad f y‖ ^ 2) z i -
        ‖sphereGrad f z‖ ^ 2 * z i := by
  have hzW : z ∈ W0 := sphere_subset_compl_zero hz
  have hgc1 := contDiffOn_sphereGrad_c1 isOpen_W0 hf
  have hdg : ∀ k, DifferentiableAt ℝ (fun y ↦ sphereGrad f y k) z := fun k ↦
    diffAt_W0 (hgc1 k) hzW
  have hrad : (∑ j : Fin 3, z j * sphereGrad f z j) = 0 := by
    have h0 := sphereGrad_inner_self f hz; rw [inner_vec3] at h0
    simpa [mul_comm] using h0
  have hsum2 : (∑ j : Fin 3, z j * (sphereGrad f z i * sphereGrad f z j)) = 0 := by
    rw [show (∑ j : Fin 3, z j * (sphereGrad f z i * sphereGrad f z j)) =
        sphereGrad f z i * ∑ j : Fin 3, z j * sphereGrad f z j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hrad, mul_zero]
  have hhalf : sphereGrad (fun y ↦ (1 / 2 : ℝ) * ‖sphereGrad f y‖ ^ 2) z i =
      ∑ j : Fin 3, sphereGrad f z j * sphereGrad (fun y ↦ sphereGrad f y j) z i := by
    simp_rw [norm_sq_vec3, sq]
    have hsum_d : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin 3, sphereGrad f y j * sphereGrad f y j) z :=
      DifferentiableAt.fun_sum fun j _ ↦ (hdg j).fun_mul (hdg j)
    have h1 := sphereGrad_mul (differentiableAt_const (1 / 2 : ℝ)) hsum_d i
    rw [sphereGrad_const, PiLp.zero_apply, mul_zero, add_zero,
      sphereGrad_finset_sum_apply Finset.univ (fun j _ ↦ (hdg j).fun_mul (hdg j)) i] at h1
    rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sphereGrad_mul (hdg j) (hdg j) i]; ring
  rw [hsum2, mul_zero, sub_zero, hhalf, norm_sq_vec3]
  have hleib : ∀ j : Fin 3, sphereGrad (fun y ↦ sphereGrad f y i * sphereGrad f y j) z j =
      sphereGrad f z i * sphereGrad (fun y ↦ sphereGrad f y j) z j +
        sphereGrad f z j * sphereGrad (fun y ↦ sphereGrad f y j) z i -
        z i * sphereGrad f z j ^ 2 + sphereGrad f z i * (z j * sphereGrad f z j) := fun j ↦ by
    rw [sphereGrad_mul (hdg i) (hdg j) j]
    have hc := sphereGrad_comm_on isOpen_W0 hf hzW i j
    linear_combination sphereGrad f z j * hc
  simp_rw [hleib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sphereLaplacian_eq_sum_sphereGrad_on_sphere isOpen_W0 hf hzW hz, hrad]
  ring

private lemma sphereFluxDiv_ericksenStress_eq {d : Vec3 → Vec3} (hd : ContDiffOn ℝ 2 d W0)
    {z : Vec3} (hz : z ∈ S2) (i : Fin 3) :
    sphereFluxDiv (ericksenStress d) z i =
      (∑ α : Fin 3, sphereLaplacian (fun y ↦ d y α) z * sphereGrad (fun y ↦ d y α) z i) +
        sphereGrad (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq d y) z i -
        sphereVecGradNormSq d z * z i := by
  have hzW : z ∈ W0 := sphere_subset_compl_zero hz
  have hd2 := proj_cd hd
  have hgc1 : ∀ α k, ContDiffOn ℝ 1 (fun y ↦ sphereGrad (fun x ↦ d x α) y k) W0 := fun α k ↦
    contDiffOn_sphereGrad_c1 isOpen_W0 (hd2 α) k
  have hdg : ∀ α k, DifferentiableAt ℝ (fun y ↦ sphereGrad (fun x ↦ d x α) y k) z := fun α k ↦
    diffAt_W0 (hgc1 α k) hzW
  have her : ∀ y j, ericksenStress d y i j =
      ∑ α : Fin 3, sphereGrad (fun x ↦ d x α) y i * sphereGrad (fun x ↦ d x α) y j := fun y j ↦ by
    rw [ericksenStress_apply, inner_vec3]; simp [sphereVecGrad_apply]
  have hgn : ∀ y, (1 / 2 : ℝ) * sphereVecGradNormSq d y =
      ∑ α : Fin 3, (1 / 2 : ℝ) * ‖sphereGrad (fun x ↦ d x α) y‖ ^ 2 := fun y ↦ by
    simp only [sphereVecGradNormSq_apply, norm_sq_vec3, sphereVecGrad_apply, Fin.sum_univ_three]
    ring
  have hgn0 : sphereVecGradNormSq d z = ∑ α : Fin 3, ‖sphereGrad (fun x ↦ d x α) z‖ ^ 2 := by
    simp only [sphereVecGradNormSq_apply, norm_sq_vec3, sphereVecGrad_apply, Fin.sum_univ_three]
    ring
  have hgd_sum : sphereGrad (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq d y) z i =
      ∑ α : Fin 3, sphereGrad (fun y ↦ (1 / 2 : ℝ) * ‖sphereGrad (fun x ↦ d x α) y‖ ^ 2) z i := by
    simp_rw [hgn]
    exact sphereGrad_finset_sum_apply Finset.univ (fun α _ ↦ by
      simp_rw [norm_sq_vec3]
      exact (differentiableAt_const _).fun_mul
        (DifferentiableAt.fun_sum fun k _ ↦ (hdg α k).pow 2)) i
  have hterm1 : (∑ j : Fin 3, sphereGrad (fun y ↦ ericksenStress d y i j) z j) =
      ∑ α : Fin 3, ∑ j : Fin 3, sphereGrad
        (fun y ↦ sphereGrad (fun x ↦ d x α) y i * sphereGrad (fun x ↦ d x α) y j) z j := by
    simp_rw [fun j ↦ show (fun y ↦ ericksenStress d y i j) =
        fun y ↦ ∑ α : Fin 3, sphereGrad (fun x ↦ d x α) y i * sphereGrad (fun x ↦ d x α) y j from
      funext fun y ↦ her y j,
      fun j ↦ sphereGrad_finset_sum_apply Finset.univ (fun α _ ↦ (hdg α i).fun_mul (hdg α j)) j]
    exact Finset.sum_comm
  have hterm2 : 2 * (∑ j : Fin 3, z j * ericksenStress d z i j) =
      ∑ α : Fin 3, 2 * ∑ j : Fin 3,
        z j * (sphereGrad (fun x ↦ d x α) z i * sphereGrad (fun x ↦ d x α) z j) := by
    simp_rw [her, Finset.mul_sum]; exact Finset.sum_comm
  rw [sphereFluxDiv_apply, hterm1, hterm2, hgd_sum, hgn0, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ sphereFluxDiv_ericksenStress_scalar (hd2 α) hz i

private lemma inner_sphereVecGrad_eq_zero {d : Vec3 → Vec3} (hd : ContDiffOn ℝ 1 d W0)
    (hnorm : ∀ z ∈ S2, ‖d z‖ = 1) {z : Vec3} (hz : z ∈ S2) (i : Fin 3) :
    ⟪d z, sphereVecGrad i d z⟫ = 0 := by
  have hd1 := proj_cd hd
  have hg0 := sphereGrad_eq_zero_on_sphere isOpen_W0 sphere_subset_compl_zero
    ((ContDiffOn.sum (s := Finset.univ) fun α _ ↦ (hd1 α).pow 2).sub
      (contDiffOn_const (c := (1 : ℝ)))) (fun y hy ↦ by
      have h2 := congrArg (· ^ 2) (hnorm y hy); rw [norm_sq_vec3] at h2; linarith) hz i
  have hda : ∀ α, DifferentiableAt ℝ (fun y ↦ d y α) z := fun α ↦
    diffAt_W0 (hd1 α) (sphere_subset_compl_zero hz)
  simp only [sphereGrad_apply, coordPartialDeriv_apply, fderiv_sub_const] at hg0
  simp_rw [← coordPartialDeriv_apply] at hg0
  rw [← sphereGrad_apply, sphereGrad_finset_sum_apply Finset.univ (f := fun α y ↦ d y α ^ 2)
    (fun α _ ↦ (hda α).pow 2) i] at hg0
  simp_rw [fun α : Fin 3 ↦ (show sphereGrad (fun y ↦ d y α ^ 2) z i =
      2 * (d z α * sphereVecGrad i d z α) by
    rw [show (fun y ↦ d y α ^ 2) = fun y ↦ d y α * d y α from funext fun _ ↦ sq _,
      sphereGrad_mul (hda α) (hda α) i, sphereVecGrad_apply]; ring), ← Finset.mul_sum] at hg0
  rw [inner_vec3]; linarith

private lemma cl_velGrad_cd {u : Vec3 → Vec3} (hu : ContDiffOn ℝ ∞ u W0) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ sphereVelGrad u y i j) W0 := by
  simp_rw [sphereVelGrad_apply]
  exact contDiffOn_sphereGrad_inf (proj_cd hu i) j

private lemma cl_strain_cd {u : Vec3 → Vec3} (hu : ContDiffOn ℝ ∞ u W0) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ sphereStrain u y i j) W0 := by
  simp_rw [sphereStrain_apply]
  exact contDiffOn_const.mul ((cl_velGrad_cd hu i j).add (cl_velGrad_cd hu j i))

private lemma cl_vort_cd {u : Vec3 → Vec3} (hu : ContDiffOn ℝ ∞ u W0) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ sphereVorticity u y i j) W0 := by
  simp_rw [sphereVorticity_apply]
  exact contDiffOn_const.mul ((cl_velGrad_cd hu i j).sub (cl_velGrad_cd hu j i))

private lemma cl_Ad_cd {u d : Vec3 → Vec3} (hu : ContDiffOn ℝ ∞ u W0) (hd : ContDiffOn ℝ ∞ d W0) :
    ContDiffOn ℝ ∞ (fun y ↦ sphereStrainMulVec u y (d y)) W0 :=
  contDiffOn_toLp fun i ↦ by
    simp_rw [sphereStrainMulVec_apply]
    exact ContDiffOn.sum fun j _ ↦ (cl_strain_cd hu i j).mul (proj_cd hd j)

private lemma cl_Od_cd {u d : Vec3 → Vec3} (hu : ContDiffOn ℝ ∞ u W0) (hd : ContDiffOn ℝ ∞ d W0) :
    ContDiffOn ℝ ∞ (fun y ↦ sphereVorticityMulVec u y (d y)) W0 :=
  contDiffOn_toLp fun i ↦ by
    simp_rw [sphereVorticityMulVec_apply]
    exact ContDiffOn.sum fun j _ ↦ (cl_vort_cd hu i j).mul (proj_cd hd j)

private lemma cl_tr_cd {u d : Vec3 → Vec3} (hu : ContDiffOn ℝ ∞ u W0) (hd : ContDiffOn ℝ ∞ d W0) :
    ContDiffOn ℝ ∞ (fun y ↦ sphereDirTransport u d y) W0 :=
  contDiffOn_toLp fun α ↦ by
    simp_rw [sphereDirTransport_apply, inner_vec3]
    exact ContDiffOn.sum fun j _ ↦ (proj_cd hu j).mul (contDiffOn_sphereGrad_inf (proj_cd hd α) j)

private lemma cl_N_cd {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ}
    (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut) :
    ContDiffOn ℝ ∞ (fun y ↦ corotationalRate u d t y) W0 := by
  have hut := slice_space_cd hsol.2.1 ht; have hdt := slice_space_cd hsol.2.2.1 ht
  have hddt : ContDiffOn ℝ ∞ (fun y ↦ deriv (fun s ↦ d s y) t) W0 :=
    slice_space_cd (f := fun s y ↦ deriv (fun r ↦ d r y) s)
      (contDiffOn_deriv_time hsol.1 hsol.2.2.1) ht
  simp_rw [corotationalRate_apply]
  exact (hddt.add (cl_tr_cd hut hdt)).sub (cl_Od_cd hut hdt)

private lemma cl_leslie_cd {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ}
    (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ leslieStress p u d t y i j) W0 := by
  have hut := slice_space_cd hsol.2.1 ht; have hdt := slice_space_cd hsol.2.2.1 ht
  have hAd := cl_Ad_cd hut hdt; have hN := cl_N_cd hsol ht
  simp_rw [leslieStress_apply, inner_vec3]
  exact (((((contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦
      (proj_cd hdt k).mul (proj_cd hAd k))).mul (proj_cd hdt i)).mul (proj_cd hdt j)).add
    ((contDiffOn_const.mul (proj_cd hN i)).mul (proj_cd hdt j))).add
    ((contDiffOn_const.mul (proj_cd hdt i)).mul (proj_cd hN j))).add
    (contDiffOn_const.mul (cl_strain_cd hut i j)) |>.add
    ((contDiffOn_const.mul (proj_cd hAd i)).mul (proj_cd hdt j)) |>.add
    ((contDiffOn_const.mul (proj_cd hAd j)).mul (proj_cd hdt i))

private lemma cl_lap_cont {d : Vec3 → Vec3} (hd : ContDiffOn ℝ ∞ d W0) :
    Continuous (fun z : S2 ↦ sphereVecLaplacian d z.1) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ by
    simp_rw [sphereVecLaplacian_apply]
    rw [show (fun z : S2 ↦ sphereLaplacian (fun y ↦ d y α) z.1) =
        fun z ↦ ∑ i : Fin 3, sphereGrad (fun y ↦ sphereGrad (fun x ↦ d x α) y i) z.1 i from
      funext fun z ↦ (sphereLaplacian_eq_sum_sphereGrad_on_sphere isOpen_W0
        ((proj_cd hd α).of_le (by simp)) (sphere_subset_compl_zero z.2) z.2).symm]
    exact continuous_finsetSum _ fun i _ ↦ continuous_sphereGrad_on_sphere isOpen_W0
      sphere_subset_compl_zero (contDiffOn_sphereGrad_c1 isOpen_W0
        ((proj_cd hd α).of_le (by simp)) i) i)

private lemma cl_dissip_cont {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut) :
    Continuous (fun z : S2 ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        leslieStress p u d t z.1 i j * sphereVelGrad (u t) z.1 i j) ∧
    Continuous (fun z : S2 ↦
      p 0 * ‖corotationalRate u d t z.1‖ ^ 2 +
        ⟪sphereVecLaplacian (d t) z.1, sphereVorticityMulVec (u t) z.1 (d t z.1)⟫ +
        p 1 * ⟪sphereStrainMulVec (u t) z.1 (d t z.1), corotationalRate u d t z.1⟫) := by
  have hut := slice_space_cd hsol.2.1 ht; have hdt := slice_space_cd hsol.2.2.1 ht
  exact ⟨continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (cont_sph (cl_leslie_cd hsol ht i j).continuousOn).mul
        (cont_sph (cl_velGrad_cd hut i j).continuousOn),
    ((continuous_const.mul ((cont_sph (cl_N_cd hsol ht).continuousOn).norm.pow 2)).add
      ((cl_lap_cont hdt).inner (𝕜 := ℝ) (cont_sph (cl_Od_cd hut hdt).continuousOn))).add
      (continuous_const.mul ((cont_sph (cl_Ad_cd hut hdt).continuousOn).inner (𝕜 := ℝ)
        (cont_sph (cl_N_cd hsol ht).continuousOn)))⟩

/-- Orthogonality $\langle N(u, d)(t, z), d(t, z)\rangle = 0$ of the co-rotational director rate
along any classical smooth Ericksen–Leslie solution. -/
theorem inner_corotationalRate_self_eq_zero {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) : ⟪corotationalRate u d t z, d t z⟫ = 0 := by
  have hUt := hsol.1; have hd_cd := hsol.2.2.1; have hnorm := hsol.2.2.2.2.2.2.1
  have hd_t := slice_time_hasDerivAt hUt hd_cd ht (sphere_subset_compl_zero hz)
  have hdt_eq : deriv (fun s ↦ d s z) t = _ := deriv_time_eq_fderiv hUt hd_cd ht
    (sphere_subset_compl_zero hz)
  have h1 : ⟪deriv (fun s ↦ d s z) t, d t z⟫ = 0 := by
    have hsq := hd_t.inner ℝ hd_t
    have heq : (fun s ↦ ⟪d s z, d s z⟫) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hUt.mem_nhds ht) fun s hs ↦ by
        rw [real_inner_self_eq_norm_sq, hnorm s hs z hz, one_pow]
    have h0 := (hsq.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const t (1 : ℝ))
    rw [hdt_eq, real_inner_comm]; rw [real_inner_comm (d t z)] at h0; linarith
  have h2 : ⟪sphereDirTransport (u t) (d t) z, d t z⟫ = 0 := by
    have hsvg := inner_sphereVecGrad_eq_zero ((slice_space_cd hd_cd ht).of_le (by simp))
      (hnorm t ht) hz
    simp only [inner_vec3, sphereVecGrad_apply, Fin.sum_univ_three] at hsvg ⊢
    simp only [sphereDirTransport_apply, inner_vec3, Fin.sum_univ_three]
    linear_combination u t z 0 * hsvg 0 + u t z 1 * hsvg 1 + u t z 2 * hsvg 2
  rw [corotationalRate_apply, inner_sub_left, inner_add_left, h1, h2,
    inner_sphereVorticityMulVec_self]; ring

/-! ### Part (1): Classical kinetic, Dirichlet, and total energy differentiation -/

/-- Classical kinetic-energy differentiation identity for smooth Ericksen–Leslie solutions. -/
theorem hasDerivAt_kineticEnergy {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * sphereL2NormSq (u s))
      (-(∫ z : Metric.sphere (0 : Vec3) 1,
          ⟪sphereDirTransport (u t) (d t) z.1, sphereVecLaplacian (d t) z.1⟫ ∂sphereMeasure2) -
        ∫ z : Metric.sphere (0 : Vec3) 1,
          (∑ i : Fin 3, ∑ j : Fin 3,
            leslieStress p u d t z.1 i j * sphereVelGrad (u t) z.1 i j) ∂sphereMeasure2) t := by
  have hUt := hsol.1; have hu_cd := hsol.2.1; have hd_cd := hsol.2.2.1
  have hP_cd := hsol.2.2.2.1; have htan := hsol.2.2.2.2.1; have hdiv := hsol.2.2.2.2.2.1
  have hmom := hsol.2.2.2.2.2.2.2.1
  have hdu_cd := contDiffOn_deriv_time hUt hu_cd
  have hkin : HasDerivAt (fun s ↦ ∫ z : S2, (1 / 2 : ℝ) * ‖u s z.1‖ ^ 2 ∂sphereMeasure2)
      (∫ z : S2, ⟪deriv (fun s ↦ u s z.1) t, u t z.1⟫ ∂sphereMeasure2) t := by
    refine hasDerivAt_integral_sphere (g := fun s y ↦ (1 / 2 : ℝ) * ‖u s y‖ ^ 2)
      (g' := fun s y ↦ ⟪deriv (fun r ↦ u r y) s, u s y⟫) hUt
      (continuousOn_const.mul (hu_cd.continuousOn.norm.pow 2))
      (hdu_cd.continuousOn.inner (𝕜 := ℝ) hu_cd.continuousOn) (fun s hs z hz ↦ ?_) ht
    have hds := slice_time_hasDerivAt hUt hu_cd hs (sphere_subset_compl_zero hz)
    have h1 := (hds.inner ℝ hds).const_mul (1 / 2 : ℝ)
    simp_rw [real_inner_self_eq_norm_sq] at h1
    rw [deriv_time_eq_fderiv hUt hu_cd hs (sphere_subset_compl_zero hz)]
    convert h1 using 1; rw [real_inner_comm (u s z)]; ring
  have hkin' : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * sphereL2NormSq (u s))
      (∫ z : S2, ⟪deriv (fun s ↦ u s z.1) t, u t z.1⟫ ∂sphereMeasure2) t := by
    simpa only [sphereL2NormSq_apply, integral_const_mul] using hkin
  have hut := slice_space_cd hu_cd ht; have hdt := slice_space_cd hd_cd ht
  have hPt := slice_space_cd hP_cd ht
  have hS_L : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ leslieStress p u d t y i j) W0 := fun i j ↦
    (cl_leslie_cd hsol ht i j).of_le (by simp)
  have hS_E : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ ericksenStress (d t) y i j) W0 := fun i j ↦ by
    have hcd : ContDiffOn ℝ ∞ (fun y ↦ ericksenStress (d t) y i j) W0 := by
      simp_rw [ericksenStress_apply, inner_vec3, sphereVecGrad_apply]
      exact ContDiffOn.sum fun α _ ↦
        (contDiffOn_sphereGrad_inf (proj_cd hdt α) i).mul
          (contDiffOn_sphereGrad_inf (proj_cd hdt α) j)
    exact hcd.of_le (by simp)
  have hconv_cd : ContDiffOn ℝ ∞ (sphereConvect (u t)) W0 := by
    have htuu := cl_tr_cd hut hut
    have heq : sphereConvect (u t) = fun x ↦ WithLp.toLp 2 fun i ↦
        sphereDirTransport (u t) (u t) x i -
          (∑ j : Fin 3, x j * sphereDirTransport (u t) (u t) x j) * x i := by
      funext x; ext i
      simp [sphereConvect_apply, tangentProj_apply, inner_vec3]
    rw [heq]; refine contDiffOn_toLp fun i ↦ (proj_cd htuu i).sub ((ContDiffOn.sum fun j _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.mul (proj_cd htuu j)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn)
  have hflux_c : ∀ {S : Vec3 → Fin 3 → Fin 3 → ℝ},
      (∀ i j, ContDiffOn ℝ 1 (fun y ↦ S y i j) W0) →
        Continuous (fun z : S2 ↦ sphereFluxDiv S z.1) :=
    fun {S} hS ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_finsetSum _ fun j _ ↦
        continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero (hS i j) j).sub
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).mul
          (cont_sph (hS i j).continuousOn))))
  have h_ut_c : Continuous (fun z : S2 ↦ u t z.1) := cont_sph hut.continuousOn
  have hpt : ∀ z : S2, ⟪deriv (fun s ↦ u s z.1) t, u t z.1⟫ =
      -⟪sphereConvect (u t) z.1, u t z.1⟫ - ⟪sphereGrad (P t) z.1, u t z.1⟫ -
        ⟪sphereFluxDiv (ericksenStress (d t)) z.1, u t z.1⟫ +
        ⟪sphereFluxDiv (leslieStress p u d t) z.1, u t z.1⟫ := fun z ↦ by
    have hm := hmom t ht z.1 z.2
    have hdu : deriv (fun s ↦ u s z.1) t =
        tangentProj z.1 (-(sphereFluxDiv (ericksenStress (d t)) z.1) +
          sphereFluxDiv (leslieStress p u d t) z.1) -
        sphereConvect (u t) z.1 - sphereGrad (P t) z.1 := by
      ext i; have hmi := congrArg (fun v : Vec3 ↦ v i) hm; simp only [PiLp.add_apply,
        PiLp.sub_apply] at hmi ⊢; linarith
    rw [hdu, inner_sub_left, inner_sub_left, tangentProj_apply, inner_sub_left,
      real_inner_smul_left, real_inner_comm (u t z.1) z.1, htan t ht z.1 z.2, mul_zero, sub_zero,
      inner_add_left, inner_neg_left]; ring
  have hgradP_c : Continuous (fun z : S2 ↦ sphereGrad (P t) z.1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero (hPt.of_le (by simp)) i)
  have hi_conv : Integrable (fun z : S2 ↦ ⟪sphereConvect (u t) z.1, u t z.1⟫) sphereMeasure2 :=
    int_sph ((cont_sph hconv_cd.continuousOn).inner (𝕜 := ℝ) h_ut_c)
  have hi_gradP : Integrable (fun z : S2 ↦ ⟪sphereGrad (P t) z.1, u t z.1⟫) sphereMeasure2 :=
    int_sph (hgradP_c.inner (𝕜 := ℝ) h_ut_c)
  have hi_E : Integrable (fun z : S2 ↦ ⟪sphereFluxDiv (ericksenStress (d t)) z.1, u t z.1⟫)
      sphereMeasure2 := int_sph ((hflux_c hS_E).inner (𝕜 := ℝ) h_ut_c)
  have hi_L : Integrable (fun z : S2 ↦ ⟪sphereFluxDiv (leslieStress p u d t) z.1, u t z.1⟫)
      sphereMeasure2 := int_sph ((hflux_c hS_L).inner (𝕜 := ℝ) h_ut_c)
  have hconv0 := integral_inner_sphereConvect_self_eq_zero isOpen_W0 sphere_subset_compl_zero
    (hut.of_le (by simp)) (htan t ht) (hdiv t ht)
  have hP0 := integral_inner_sphereGrad_eq_zero isOpen_W0 sphere_subset_compl_zero
    (hPt.of_le (by simp)) (hut.of_le (by simp)) (htan t ht) (hdiv t ht)
  have hL_eq := integral_inner_sphereFluxDiv_eq hS_L (hut.of_le (by simp))
  have hE_eq : (∫ z : S2, ⟪sphereFluxDiv (ericksenStress (d t)) z.1, u t z.1⟫ ∂sphereMeasure2) =
      ∫ z : S2, ⟪sphereDirTransport (u t) (d t) z.1, sphereVecLaplacian (d t) z.1⟫
        ∂sphereMeasure2 := by
    have hgn_cd : ContDiffOn ℝ 1 (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq (d t) y) W0 := by
      have hcd : ContDiffOn ℝ ∞ (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq (d t) y) W0 := by
        simp_rw [sphereVecGradNormSq_apply, norm_sq_vec3, sphereVecGrad_apply]
        exact contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun α _ ↦
          (contDiffOn_sphereGrad_inf (proj_cd hdt α) i).pow 2)
      exact hcd.of_le (by simp)
    have hgn0 := integral_inner_sphereGrad_eq_zero isOpen_W0 sphere_subset_compl_zero hgn_cd
      (hut.of_le (by simp)) (htan t ht) (hdiv t ht)
    have hE_pt : ∀ z : S2, ⟪sphereFluxDiv (ericksenStress (d t)) z.1, u t z.1⟫ =
        ⟪sphereDirTransport (u t) (d t) z.1, sphereVecLaplacian (d t) z.1⟫ +
          ⟪sphereGrad (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq (d t) y) z.1, u t z.1⟫ :=
      fun z ↦ by
        have htz := htan t ht z.1 z.2; rw [inner_vec3] at htz
        simp only [inner_vec3, sphereFluxDiv_ericksenStress_eq (hdt.of_le (by simp)) z.2,
          sphereDirTransport_apply, sphereVecLaplacian_apply, Fin.sum_univ_three] at htz ⊢
        linear_combination -(sphereVecGradNormSq (d t) z.1) * htz
    have hi_gn : Integrable (fun z : S2 ↦
        ⟪sphereGrad (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq (d t) y) z.1, u t z.1⟫)
        sphereMeasure2 :=
      int_sph (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero hgn_cd i)).inner
        (𝕜 := ℝ) h_ut_c)
    simp_rw [hE_pt]
    rw [integral_add (int_sph ((cont_sph (cl_tr_cd hut hdt).continuousOn).inner (𝕜 := ℝ)
      (cl_lap_cont hdt))) hi_gn, hgn0, add_zero]
  have hint_eq : (∫ z : S2, ⟪deriv (fun s ↦ u s z.1) t, u t z.1⟫ ∂sphereMeasure2) =
      -(∫ z : S2, ⟪sphereDirTransport (u t) (d t) z.1, sphereVecLaplacian (d t) z.1⟫
          ∂sphereMeasure2) -
        ∫ z : S2, (∑ i : Fin 3, ∑ j : Fin 3,
          leslieStress p u d t z.1 i j * sphereVelGrad (u t) z.1 i j) ∂sphereMeasure2 := by
    simp_rw [hpt]
    rw [integral_add (f := fun z : S2 ↦ -⟪sphereConvect (u t) z.1, u t z.1⟫ -
          ⟪sphereGrad (P t) z.1, u t z.1⟫ - ⟪sphereFluxDiv (ericksenStress (d t)) z.1, u t z.1⟫)
        ((hi_conv.neg.sub hi_gradP).sub hi_E) hi_L,
      integral_sub (f := fun z : S2 ↦ -⟪sphereConvect (u t) z.1, u t z.1⟫ -
          ⟪sphereGrad (P t) z.1, u t z.1⟫) (hi_conv.neg.sub hi_gradP) hi_E,
      integral_sub (f := fun z : S2 ↦ -⟪sphereConvect (u t) z.1, u t z.1⟫) hi_conv.neg hi_gradP,
      integral_neg, hconv0, hP0, hE_eq, hL_eq]; ring
  rwa [hint_eq] at hkin'

/-- Classical Dirichlet-energy differentiation identity for smooth Ericksen–Leslie solutions. -/
theorem hasDerivAt_dirichletEnergy {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut) :
    HasDerivAt (fun s ↦ sphereDirichletEnergy (d s))
      ((∫ z : Metric.sphere (0 : Vec3) 1,
          ⟪sphereDirTransport (u t) (d t) z.1, sphereVecLaplacian (d t) z.1⟫ ∂sphereMeasure2) -
        ∫ z : Metric.sphere (0 : Vec3) 1,
          (p 0 * ‖corotationalRate u d t z.1‖ ^ 2 +
            ⟪sphereVecLaplacian (d t) z.1, sphereVorticityMulVec (u t) z.1 (d t z.1)⟫ +
            p 1 * ⟪sphereStrainMulVec (u t) z.1 (d t z.1), corotationalRate u d t z.1⟫)
          ∂sphereMeasure2) t := by
  have hUt := hsol.1; have hu_cd := hsol.2.1; have hd_cd := hsol.2.2.1
  have hdir_eq := hsol.2.2.2.2.2.2.2.2
  have hdt := slice_space_cd hd_cd ht; have hut := slice_space_cd hu_cd ht
  have hddt : ContDiffOn ℝ ∞ (fun y ↦ deriv (fun s ↦ d s y) t) W0 :=
    slice_space_cd (f := fun s y ↦ deriv (fun r ↦ d r y) s) (contDiffOn_deriv_time hUt hd_cd) ht
  have hev : (fun s ↦ sphereDirichletEnergy (d s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ z : S2, (1 / 2 : ℝ) * sphereVecGradNormSq (d s) z.1 ∂sphereMeasure2 :=
    Filter.eventuallyEq_of_mem (hUt.mem_nhds ht) fun s hs ↦ by
      rw [sphereDirichletEnergy_def, ← integral_const_mul]
      exact integral_congr_ae ((ae_all_iff.mpr fun i ↦
        weakSphereGrad_ae_eq_sphereVecGrad isOpen_W0 sphere_subset_compl_zero
          ((slice_space_cd hd_cd hs).of_le (by simp)) i).mono fun z hz ↦ by
        dsimp at hz ⊢; rw [sphereVecGradNormSq_apply]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i])
  have hsg_j : ∀ α i, ContDiffOn ℝ ∞
      (fun q : ℝ × Vec3 ↦ sphereGrad (fun y ↦ d q.1 y α) q.2 i) (Ut ×ˢ W0) := fun α i ↦
    contDiffOn_sphereGrad_joint (f := fun s y ↦ d s y α) hUt (proj_cd hd_cd α) i
  have hsg_dt_j : ∀ α i, ContDiffOn ℝ ∞
      (fun q : ℝ × Vec3 ↦ sphereGrad (fun y ↦ deriv (fun r ↦ d r y α) q.1) q.2 i) (Ut ×ˢ W0) :=
    fun α i ↦ contDiffOn_sphereGrad_joint (f := fun s y ↦ deriv (fun r ↦ d r y α) s) hUt
      (contDiffOn_deriv_time (f := fun s y ↦ d s y α) hUt (proj_cd hd_cd α)) i
  have hder_int : HasDerivAt
      (fun s ↦ ∫ z : S2, (1 / 2 : ℝ) * sphereVecGradNormSq (d s) z.1 ∂sphereMeasure2)
      (∫ z : S2, (∑ α : Fin 3, ∑ i : Fin 3, sphereGrad (fun y ↦ d t y α) z.1 i *
        sphereGrad (fun y ↦ deriv (fun r ↦ d r y α) t) z.1 i) ∂sphereMeasure2) t := by
    refine hasDerivAt_integral_sphere
      (g := fun s y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq (d s) y)
      (g' := fun s y ↦ ∑ α : Fin 3, ∑ i : Fin 3, sphereGrad (fun x ↦ d s x α) y i *
        sphereGrad (fun x ↦ deriv (fun r ↦ d r x α) s) y i) hUt ?_ ?_ (fun s hs z hz ↦ ?_) ht
    · have hcd : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ (1 / 2 : ℝ) * sphereVecGradNormSq (d q.1) q.2)
          (Ut ×ˢ W0) := by
        simp_rw [sphereVecGradNormSq_apply, norm_sq_vec3, sphereVecGrad_apply]
        exact contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun α _ ↦
          (hsg_j α i).pow 2)
      exact hcd.continuousOn
    · exact (ContDiffOn.sum fun α _ ↦ ContDiffOn.sum fun i _ ↦
        (hsg_j α i).mul (hsg_dt_j α i)).continuousOn
    · simp_rw [sphereVecGradNormSq_apply, norm_sq_vec3, sphereVecGrad_apply]
      have h1 : HasDerivAt
          (fun τ ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ α : Fin 3, sphereGrad (fun y ↦ d τ y α) z i ^ 2)
          ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ α : Fin 3,
            (2 : ℝ) * sphereGrad (fun y ↦ d s y α) z i ^ (2 - 1) *
              sphereGrad (fun y ↦ deriv (fun r ↦ d r y α) s) z i) s :=
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦
            (hasDerivAt_sphereGrad (f := fun r y ↦ d r y α) hUt (proj_cd hd_cd α) hs
              (sphere_subset_compl_zero hz) i).pow 2).const_mul (1 / 2 : ℝ)
      convert h1 using 1
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring
  have hdt_comp : ∀ α y, y ∈ W0 → deriv (fun r ↦ d r y α) t = deriv (fun r ↦ d r y) t α :=
    fun α y hy ↦ ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp_hasDerivAt t
      (slice_time_hasDerivAt hUt hd_cd ht hy)).deriv.trans
      (by rw [deriv_time_eq_fderiv hUt hd_cd ht hy]; rfl)
  have hgreen : (∫ z : S2, (∑ α : Fin 3, ∑ i : Fin 3, sphereGrad (fun y ↦ d t y α) z.1 i *
      sphereGrad (fun y ↦ deriv (fun r ↦ d r y α) t) z.1 i) ∂sphereMeasure2) =
      -(∫ z : S2, ⟪sphereVecLaplacian (d t) z.1, deriv (fun r ↦ d r z.1) t⟫ ∂sphereMeasure2) := by
    have hsg_eq : ∀ α z, z ∈ S2 → sphereGrad (fun y ↦ deriv (fun r ↦ d r y α) t) z =
        sphereGrad (fun y ↦ deriv (fun r ↦ d r y) t α) z := fun α z hz ↦
      sphereGrad_eq_of_eq_on_sphere isOpen_W0 sphere_subset_compl_zero
        ((slice_space_cd (f := fun s y ↦ deriv (fun r ↦ d r y α) s)
          (contDiffOn_deriv_time (f := fun s y ↦ d s y α) hUt (proj_cd hd_cd α)) ht).of_le
          (by simp))
        ((proj_cd hddt α).of_le (by simp))
        (fun y hy ↦ hdt_comp α y (sphere_subset_compl_zero hy)) hz
    simp_rw [fun z : S2 ↦ fun α ↦ fun i ↦ congrArg (fun v : Vec3 ↦ v i) (hsg_eq α z.1 z.2)]
    rw [integral_finsetSum Finset.univ (f := fun α (z : S2) ↦
        ∑ i : Fin 3, sphereGrad (fun y ↦ d t y α) z.1 i *
          sphereGrad (fun y ↦ deriv (fun r ↦ d r y) t α) z.1 i) fun α _ ↦
      int_sph (continuous_finsetSum _ fun i _ ↦
        (continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero
          ((proj_cd hdt α).of_le (by simp)) i).mul
        (continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero
          ((proj_cd hddt α).of_le (by simp)) i))]
    simp_rw [fun α ↦ integral_sum_sphereGrad_mul_eq_neg_laplacian isOpen_W0
      sphere_subset_compl_zero ((proj_cd hdt α).of_le (by simp)) ((proj_cd hddt α).of_le (by simp)),
      Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (f := fun α (z : S2) ↦
        sphereLaplacian (fun y ↦ d t y α) z.1 * deriv (fun r ↦ d r z.1) t α) fun α _ ↦
        int_sph (by
          have hlap_c : Continuous fun z : S2 ↦ sphereLaplacian (fun y ↦ d t y α) z.1 := by
            simp_rw [← sphereVecLaplacian_apply (d t) _ α]
            exact (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp (cl_lap_cont hdt)
          exact hlap_c.mul (cont_sph (proj_cd hddt α).continuousOn))]
    congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only; rw [inner_vec3]; simp_rw [sphereVecLaplacian_apply]
  have hpt : ∀ z : S2, -⟪sphereVecLaplacian (d t) z.1, deriv (fun r ↦ d r z.1) t⟫ =
      ⟪sphereDirTransport (u t) (d t) z.1, sphereVecLaplacian (d t) z.1⟫ -
        (p 0 * ‖corotationalRate u d t z.1‖ ^ 2 +
          ⟪sphereVecLaplacian (d t) z.1, sphereVorticityMulVec (u t) z.1 (d t z.1)⟫ +
          p 1 * ⟪sphereStrainMulVec (u t) z.1 (d t z.1), corotationalRate u d t z.1⟫) := fun z ↦ by
    set N := corotationalRate u d t z.1
    set Ad := sphereStrainMulVec (u t) z.1 (d t z.1)
    have hNd : ⟪N, d t z.1⟫ = 0 := inner_corotationalRate_self_eq_zero hsol ht z.2
    have hpair := congrArg (fun v : Vec3 ↦ ⟪v, N⟫) (hdir_eq t ht z.1 z.2)
    simp only [inner_add_left, real_inner_smul_left, sphereTension_apply] at hpair
    change p 0 * ⟪N, N⟫ + p 1 * ⟪Ad, N⟫ =
      ⟪sphereVecLaplacian (d t) z.1, N⟫ + sphereVecGradNormSq (d t) z.1 * ⟪d t z.1, N⟫ +
        p 1 * (⟪d t z.1, Ad⟫ * ⟪d t z.1, N⟫) at hpair
    rw [real_inner_self_eq_norm_sq, real_inner_comm N (d t z.1), hNd, mul_zero, mul_zero,
      mul_zero, add_zero, add_zero] at hpair
    have hdecomp : deriv (fun r ↦ d r z.1) t =
        N - sphereDirTransport (u t) (d t) z.1 + sphereVorticityMulVec (u t) z.1 (d t z.1) := by
      dsimp only [N]; rw [corotationalRate_apply]; abel
    rw [hdecomp, inner_add_right, inner_sub_right,
      real_inner_comm (sphereDirTransport (u t) (d t) z.1)]
    linarith
  have hfinal : -(∫ z : S2, ⟪sphereVecLaplacian (d t) z.1, deriv (fun r ↦ d r z.1) t⟫
      ∂sphereMeasure2) =
      (∫ z : S2, ⟪sphereDirTransport (u t) (d t) z.1, sphereVecLaplacian (d t) z.1⟫
        ∂sphereMeasure2) -
      ∫ z : S2, (p 0 * ‖corotationalRate u d t z.1‖ ^ 2 +
        ⟪sphereVecLaplacian (d t) z.1, sphereVorticityMulVec (u t) z.1 (d t z.1)⟫ +
        p 1 * ⟪sphereStrainMulVec (u t) z.1 (d t z.1), corotationalRate u d t z.1⟫)
        ∂sphereMeasure2 := by
    rw [← integral_neg]; simp_rw [hpt]
    exact integral_sub
      (int_sph ((cont_sph (cl_tr_cd hut hdt).continuousOn).inner (𝕜 := ℝ) (cl_lap_cont hdt)))
      (int_sph (cl_dissip_cont hsol ht).2)
  rw [hgreen, hfinal] at hder_int
  exact hder_int.congr_of_eventuallyEq hev

/-- Classical total-energy dissipation identity
$\frac{d}{dt}\mathcal{E}(u, d)(t) = -\int_{\mathbb{S}^2} \mathcal{D}_p(u, d)(t, z)\,dv_0(z)$. -/
theorem hasDerivAt_elTotalEnergy {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut) :
    HasDerivAt (elTotalEnergy u d)
      (-(∫ z : Metric.sphere (0 : Vec3) 1,
        elDissipationDensity p u d t z.1 ∂sphereMeasure2)) t := by
  have ⟨hL_c, hrest_c⟩ := cl_dissip_cont hsol ht
  have hadd := (hasDerivAt_kineticEnergy hsol ht).fun_add (hasDerivAt_dirichletEnergy hsol ht)
  rw [show (fun s ↦ (1 / 2 : ℝ) * sphereL2NormSq (u s) + sphereDirichletEnergy (d s)) =
      elTotalEnergy u d from rfl] at hadd
  convert hadd using 1
  rw [show -(∫ z : S2, elDissipationDensity p u d t z.1 ∂sphereMeasure2) =
      -((∫ z : S2, (∑ i : Fin 3, ∑ j : Fin 3,
          leslieStress p u d t z.1 i j * sphereVelGrad (u t) z.1 i j) ∂sphereMeasure2) +
        ∫ z : S2, (p 0 * ‖corotationalRate u d t z.1‖ ^ 2 +
          ⟪sphereVecLaplacian (d t) z.1, sphereVorticityMulVec (u t) z.1 (d t z.1)⟫ +
          p 1 * ⟪sphereStrainMulVec (u t) z.1 (d t z.1), corotationalRate u d t z.1⟫)
          ∂sphereMeasure2) by
    rw [← integral_add (int_sph hL_c) (int_sph hrest_c)]
    congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by
      simp only [elDissipationDensity_apply]; ring)]
  ring

/-! ### Part (2): Parodi quadratic reduction and coercive dissipation bounds -/

/-- Under Parodi thermodynamic compatibility, all vorticity terms cancel identically from the
Ericksen–Leslie dissipation density, leaving the quadratic form in $(A, N)$. -/
theorem elDissipationDensity_eq_quadratic {p : Fin 8 → ℝ} {Ut : Set ℝ} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} (hp : IsThermodynamicallyCompatible p)
    (hsol : IsClassicalELSolution p Ut u d P) {t : ℝ} (ht : t ∈ Ut)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    elDissipationDensity p u d t z =
      p 2 * ⟪d t z, sphereStrainMulVec (u t) z (d t z)⟫ ^ 2 +
        p 5 * sphereStrainNormSq (u t) z +
        (p 6 + p 7) * ‖sphereStrainMulVec (u t) z (d t z)‖ ^ 2 +
        p 0 * ‖corotationalRate u d t z‖ ^ 2 +
        2 * p 1 * ⟪corotationalRate u d t z, sphereStrainMulVec (u t) z (d t z)⟫ := by
  set Od := sphereVorticityMulVec (u t) z (d t z)
  have hOd_d : ⟪Od, d t z⟫ = 0 := inner_sphereVorticityMulVec_self (u t) z (d t z)
  have hpair := congrArg (fun v : Vec3 ↦ ⟪v, Od⟫) (hsol.2.2.2.2.2.2.2.2 t ht z hz)
  simp only [inner_add_left, real_inner_smul_left, sphereTension_apply] at hpair
  rw [real_inner_comm Od (d t z), hOd_d, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hpair
  have hLapOd : ⟪sphereVecLaplacian (d t) z, Od⟫ =
      p 0 * ⟪corotationalRate u d t z, Od⟫ +
        p 1 * ⟪sphereStrainMulVec (u t) z (d t z), Od⟫ := hpair.symm
  rw [elDissipationDensity_apply, hLapOd]
  simp_rw [sphereVelGrad_eq_strain_add_vorticity (u t) z]
  rcases hp with ⟨hpar, hlam1, -, hlam2⟩
  have hp7 : p 7 = p 3 + p 4 + p 6 := by linarith
  have hA : ∀ i j, sphereStrain (u t) z i j = sphereStrain (u t) z j i := sphereStrain_symm _ _
  have hO : ∀ i j, sphereVorticity (u t) z i j = -sphereVorticity (u t) z j i :=
    sphereVorticity_skew _ _
  have hO0 : ∀ i, sphereVorticity (u t) z i i = 0 := fun i ↦ by linarith [hO i i]
  dsimp only [Od]
  simp only [leslieStress_apply, sphereStrainNormSq_apply, norm_sq_vec3, inner_vec3,
    sphereStrainMulVec_apply, sphereVorticityMulVec_apply, Fin.sum_univ_three,
    hA 1 0, hA 2 0, hA 2 1, hO0 0, hO0 1, hO0 2, hO 1 0, hO 2 0, hO 2 1, hlam1, hlam2, hp7]
  ring

/-- Pointwise coercive dissipation lower bound
$\lambda_1^{-1}\|\tau_{\mathbb{S}^2}(d(t))(z)\|^2 + 2\alpha_0 \|A(u(t))(z)\|_F^2 \le
\mathcal{D}_p(u, d)(t, z)$. -/
theorem elDissipationDensity_coercive_pointwise {p : Fin 8 → ℝ} {α₀ : ℝ} {Ut : Set ℝ}
    {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} (hp : IsThermodynamicallyCompatible p)
    (hcoerc : HasCoerciveLeslieDissipation p α₀) (hsol : IsClassicalELSolution p Ut u d P)
    {t : ℝ} (ht : t ∈ Ut) {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    (p 0)⁻¹ * ‖sphereTension (d t) z‖ ^ 2 + 2 * α₀ * sphereStrainNormSq (u t) z ≤
      elDissipationDensity p u d t z := by
  have hdir : sphereTension (d t) z = p 0 • corotationalRate u d t z +
      p 1 • (sphereStrainMulVec (u t) z (d t z) -
        ⟪d t z, sphereStrainMulVec (u t) z (d t z)⟫ • d t z) := by
    have he := hsol.2.2.2.2.2.2.2.2 t ht z hz
    ext i; have hei := congrArg (fun v : Vec3 ↦ v i) he
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hei ⊢; linarith
  have htr : ∑ i : Fin 3, sphereStrain (u t) z i i = 0 :=
    (trace_sphereStrain_eq_sphereDiv (u t) z).trans (hsol.2.2.2.2.2.1 t ht z hz)
  have hle := hcoerc.2.2 (d t z) (corotationalRate u d t z) (hsol.2.2.2.2.2.2.1 t ht z hz)
    (inner_corotationalRate_self_eq_zero hsol ht hz) (sphereStrain (u t) z)
    (sphereStrain_symm (u t) z) htr
  dsimp only at hle
  simp only [← sphereStrainMulVec_def, ← sphereStrainNormSq_apply] at hle
  rw [hdir, elDissipationDensity_eq_quadratic hp hsol ht hz]
  exact hle

/-- Pointwise nonnegativity $0 \le \mathcal{D}_p(u, d)(t, z)$ under Parodi compatibility and
$\alpha_0$-coercive Leslie dissipation. -/
theorem elDissipationDensity_nonneg {p : Fin 8 → ℝ} {α₀ : ℝ} {Ut : Set ℝ}
    {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} (hp : IsThermodynamicallyCompatible p)
    (hcoerc : HasCoerciveLeslieDissipation p α₀) (hsol : IsClassicalELSolution p Ut u d P)
    {t : ℝ} (ht : t ∈ Ut) {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    0 ≤ elDissipationDensity p u d t z := by
  have h1 : 0 ≤ (p 0)⁻¹ * ‖sphereTension (d t) z‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hcoerc.1.le) (sq_nonneg _)
  have h2 : 0 ≤ 2 * α₀ * sphereStrainNormSq (u t) z :=
    mul_nonneg (by linarith [hcoerc.2.1]) (sphereStrainNormSq_nonneg (u t) z)
  exact (add_nonneg h1 h2).trans (elDissipationDensity_coercive_pointwise hp hcoerc hsol ht hz)

/-- Spatial coercive dissipation lower bound in terms of tension and covariant velocity gradient:
$\lambda_1^{-1}\|\tau_{\mathbb{S}^2}(d(t))\|_{L^2}^2 + \alpha_0 \int |D_{g_0} u(t)|^2\,dv_0 \le
\int \mathcal{D}_p(u, d)(t)\,dv_0$. -/
theorem integral_elDissipationDensity_ge_covDeriv {p : Fin 8 → ℝ} {α₀ : ℝ} {Ut : Set ℝ}
    {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} (hp : IsThermodynamicallyCompatible p)
    (hcoerc : HasCoerciveLeslieDissipation p α₀) (hsol : IsClassicalELSolution p Ut u d P)
    {t : ℝ} (ht : t ∈ Ut) :
    (p 0)⁻¹ * sphereL2NormSq (sphereTension (d t)) +
      α₀ * ∫ z : Metric.sphere (0 : Vec3) 1, sphereCovDerivNormSq (u t) z.1 ∂sphereMeasure2 ≤
      ∫ z : Metric.sphere (0 : Vec3) 1, elDissipationDensity p u d t z.1 ∂sphereMeasure2 := by
  have hut := slice_space_cd hsol.2.1 ht; have hdt := slice_space_cd hsol.2.2.1 ht
  have hgn_c : Continuous (fun z : S2 ↦ sphereVecGradNormSq (d t) z.1) := by
    simp_rw [sphereVecGradNormSq_apply, norm_sq_vec3, sphereVecGrad_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun α _ ↦
      (cont_sph (contDiffOn_sphereGrad_inf (proj_cd hdt α) i).continuousOn).pow 2
  have htau_i : Integrable (fun z : S2 ↦ ‖sphereTension (d t) z.1‖ ^ 2) sphereMeasure2 := by
    simp_rw [sphereTension_apply]
    exact int_sph (((cl_lap_cont hdt).add (hgn_c.smul (cont_sph hdt.continuousOn))).norm.pow 2)
  have hstr_i : Integrable (fun z : S2 ↦ sphereStrainNormSq (u t) z.1) sphereMeasure2 := by
    simp_rw [sphereStrainNormSq_apply]
    exact int_sph (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (cont_sph (cl_strain_cd hut i j).continuousOn).pow 2)
  have hdis_i : Integrable (fun z : S2 ↦ elDissipationDensity p u d t z.1) sphereMeasure2 := by
    have ⟨hL_c, hR_c⟩ := cl_dissip_cont hsol ht
    refine int_sph ((hL_c.add hR_c).congr fun z ↦ ?_)
    simp only [Pi.add_apply, elDissipationDensity_apply]; ring
  have hint := integral_mono ((htau_i.const_mul (p 0)⁻¹).add (hstr_i.const_mul (2 * α₀))) hdis_i
    fun z ↦ elDissipationDensity_coercive_pointwise hp hcoerc hsol ht z.2
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (htau_i.const_mul _) (hstr_i.const_mul _), integral_const_mul,
    integral_const_mul, ← sphereL2NormSq_apply,
    integral_sphereStrainNormSq_eq_half_covDeriv isOpen_W0 sphere_subset_compl_zero
      (hut.of_le (by simp)) (hsol.2.2.2.2.1 t ht) (hsol.2.2.2.2.2.1 t ht)] at hint
  linarith

/-- Spatial coercive dissipation lower bound in terms of tension and velocity $L^2$ norm:
$\lambda_1^{-1}\|\tau_{\mathbb{S}^2}(d(t))\|_{L^2}^2 + \alpha_0 \|u(t)\|_{L^2}^2 \le
\int \mathcal{D}_p(u, d)(t)\,dv_0$. -/
theorem integral_elDissipationDensity_ge_L2 {p : Fin 8 → ℝ} {α₀ : ℝ} {Ut : Set ℝ}
    {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} (hp : IsThermodynamicallyCompatible p)
    (hcoerc : HasCoerciveLeslieDissipation p α₀) (hsol : IsClassicalELSolution p Ut u d P)
    {t : ℝ} (ht : t ∈ Ut) :
    (p 0)⁻¹ * sphereL2NormSq (sphereTension (d t)) + α₀ * sphereL2NormSq (u t) ≤
      ∫ z : Metric.sphere (0 : Vec3) 1, elDissipationDensity p u d t z.1 ∂sphereMeasure2 := by
  have hpoinc := sphereL2NormSq_le_integral_sphereCovDerivNormSq isOpen_W0
    sphere_subset_compl_zero ((slice_space_cd hsol.2.1 ht).of_le (by simp))
    (hsol.2.2.2.2.1 t ht) (hsol.2.2.2.2.2.1 t ht)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hpoinc hcoerc.2.1.le) _).trans
    (integral_elDissipationDensity_ge_covDeriv hp hcoerc hsol ht)

/-! ### Part (3): Regular-time weak tension for global weak solutions -/

/-- Every global weak Ericksen–Leslie solution admits weak spherical tension
$\tau_{\mathbb{S}^2}(d(t))$ at every regular time $t \in (0, \infty) \setminus \mathcal{S}$. -/
theorem hasWeakSphereTension_of_isGlobalWeakELSolution {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {t : ℝ}
    (ht : t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ)) :
    HasWeakSphereTension (d t) (sphereTension (d t)) :=
  hasWeakSphereTension_of_contDiffOn isOpen_W0 sphere_subset_compl_zero
    ((slice_space_cd hsol.2.2.2.1.2.2.2.1 ht).of_le (by simp))
    (hsol.2.2.2.1.2.2.2.2.2.2.2.1 t ht)

/-! ### Part (4): Isotropic parameters, stationary harmonic solutions, and non-witnesses -/

/-- Isotropic Ericksen–Leslie parameter vector $p_{\mathrm{iso}} = (1, 0, 0, -\frac{1}{2},
\frac{1}{2}, 1, 0, 0) \in \mathbb{R}^8$. -/
@[expose] noncomputable def isotropicELParams : Fin 8 → ℝ :=
  ![1, 0, 0, -(1 / 2 : ℝ), 1 / 2, 1, 0, 0]

lemma isotropicELParams_def :
    isotropicELParams = ![1, 0, 0, -(1 / 2 : ℝ), 1 / 2, 1, 0, 0] := rfl

@[grind =] lemma isotropicELParams_apply (i : Fin 8) :
    isotropicELParams i = ![1, 0, 0, -(1 / 2 : ℝ), 1 / 2, 1, 0, 0] i := rfl

/-- The isotropic parameter vector $p_{\mathrm{iso}}$ satisfies Parodi compatibility. -/
theorem isThermodynamicallyCompatible_isotropicELParams :
    IsThermodynamicallyCompatible isotropicELParams := by
  simp only [isThermodynamicallyCompatible_iff, isotropicELParams_apply]
  norm_num

/-- The isotropic parameter vector $p_{\mathrm{iso}}$ satisfies $\frac{1}{2}$-coercive
Leslie dissipation. -/
theorem hasCoerciveLeslieDissipation_isotropicELParams :
    HasCoerciveLeslieDissipation isotropicELParams (1 / 2) := by
  refine ⟨by simp [isotropicELParams_apply], by norm_num, fun d N _ _ A _ _ ↦ ?_⟩
  dsimp only
  simp only [isotropicELParams_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inv_one, one_smul, zero_smul, add_zero, one_mul, zero_mul, zero_add]
  linarith

/-- Negative witness: $p = 0$ is not thermodynamically compatible (fails $\lambda_1 > 0$). -/
theorem not_isThermodynamicallyCompatible_zero :
    ¬ IsThermodynamicallyCompatible (0 : Fin 8 → ℝ) := fun h ↦
  lt_irrefl (0 : ℝ) h.2.2.1

/-- Negative witness: $p = 0$ fails $\alpha_0$-coercive Leslie dissipation for every
$\alpha_0 \in \mathbb{R}$. -/
theorem not_hasCoerciveLeslieDissipation_zero (α₀ : ℝ) :
    ¬ HasCoerciveLeslieDissipation (0 : Fin 8 → ℝ) α₀ := fun h ↦
  lt_irrefl (0 : ℝ) h.1

/-- Negative witness: no parameter vector satisfies $\alpha_0$-coercive Leslie dissipation
for $\alpha_0 \le 0$. -/
theorem not_hasCoerciveLeslieDissipation_of_nonpos (p : Fin 8 → ℝ) {α₀ : ℝ} (hα : α₀ ≤ 0) :
    ¬ HasCoerciveLeslieDissipation p α₀ := fun h ↦
  not_lt_of_ge hα h.2.1

/-- Every smooth spherical harmonic map $\omega$ yields admissible initial data $(0, \omega)$. -/
theorem isAdmissibleELInitialData_stationary_harmonic {ω₀ : Vec3 → Vec3}
    (hω : IsSmoothSphereHarmonic ω₀) : IsAdmissibleELInitialData (fun _ ↦ 0) ω₀ :=
  ⟨isDivFreeTangentL2_zero, hω.memSphereMapH1⟩

private lemma sphereHkNormSq_zero (k : ℕ) : sphereHkNormSq k (fun _ : Vec3 ↦ (0 : Vec3)) = 0 := by
  have hik : ∀ w : List (Fin 3 × Fin 3),
      iteratedKillingDeriv w (fun _ : Vec3 ↦ (0 : Vec3)) = fun _ ↦ 0 := fun w ↦ by
    induction w with
    | nil => simp [iteratedKillingDeriv_nil]
    | cons p w ih =>
      rcases p with ⟨i, j⟩
      rw [iteratedKillingDeriv_cons, ih]; funext x; ext α
      simp [killingDerivVec_apply, killingDerivScalar_apply, coordPartialDeriv_apply]
  rw [sphereHkNormSq_apply]
  refine Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  rw [hik, sphereL2NormSq_apply]; simp

private lemma strainMulVec_zero (y v : Vec3) : sphereStrainMulVec (fun _ ↦ 0) y v = 0 := by
  ext i; simp [sphereStrainMulVec_apply, sphereStrain_apply, sphereVelGrad_apply, sphereGrad_const]

private lemma vortMulVec_zero (y v : Vec3) : sphereVorticityMulVec (fun _ ↦ 0) y v = 0 := by
  ext i
  simp [sphereVorticityMulVec_apply, sphereVorticity_apply, sphereVelGrad_apply, sphereGrad_const]

private lemma dirTransport_zero (f : Vec3 → Vec3) (y : Vec3) :
    sphereDirTransport (fun _ ↦ 0) f y = 0 := by
  ext α; simp [sphereDirTransport_apply]

/-- For every smooth spherical harmonic map $\omega$ and any $p \in \mathbb{R}^8$, the stationary
triple $(0, \omega, -\frac{1}{2}|\nabla_{\mathbb{S}^2} \omega|^2)$ is a classical smooth
Ericksen–Leslie solution on $(0, \infty) \times \mathbb{S}^2$. -/
theorem isClassicalELSolution_stationary_harmonic (p : Fin 8 → ℝ) {ω₀ : Vec3 → Vec3}
    (hω : IsSmoothSphereHarmonic ω₀) :
    IsClassicalELSolution p (Set.Ioi (0 : ℝ)) (fun _ _ ↦ 0) (fun _ x ↦ ω₀ x)
      (fun _ x ↦ -(1 / 2 : ℝ) * sphereVecGradNormSq ω₀ x) := by
  obtain ⟨hω_cd, hω_norm, hω_ten⟩ := (isSmoothSphereHarmonic_def ω₀).mp hω
  have hgn_cd : ContDiffOn ℝ ∞ (fun x ↦ sphereVecGradNormSq ω₀ x) W0 := by
    simp_rw [sphereVecGradNormSq_apply, norm_sq_vec3, sphereVecGrad_apply]
    exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun α _ ↦
      (contDiffOn_sphereGrad_inf (proj_cd hω_cd α) i).pow 2
  have hL0 : ∀ t y i j, leslieStress p (fun _ _ ↦ 0) (fun _ x ↦ ω₀ x) t y i j = 0 := by
    intro t y i j
    simp [leslieStress_apply, corotationalRate_apply, deriv_const, strainMulVec_zero,
      vortMulVec_zero, dirTransport_zero, sphereStrain_apply, sphereVelGrad_apply, sphereGrad_const]
  refine ⟨isOpen_Ioi, contDiffOn_const, hω_cd.comp contDiffOn_snd fun _ h ↦ h.2,
    (contDiffOn_const.mul hgn_cd).comp contDiffOn_snd fun _ h ↦ h.2,
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp [sphereDiv_apply, sphereGrad_const],
    fun _ _ z hz ↦ hω_norm z hz, fun t _ z hz ↦ ?_, fun t _ z hz ↦ ?_⟩
  · have hfluxL : sphereFluxDiv (leslieStress p (fun _ _ ↦ 0) (fun _ x ↦ ω₀ x) t) z = 0 := by
      ext i; rw [sphereFluxDiv_apply]; simp_rw [hL0]; simp [sphereGrad_const]
    have hgrad_neg : sphereGrad (fun y ↦ -(1 / 2 : ℝ) * sphereVecGradNormSq ω₀ y) z =
        -(sphereGrad (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq ω₀ y) z) := by
      have heq : (fun y ↦ -(1 / 2 : ℝ) * sphereVecGradNormSq ω₀ y) =
          fun y ↦ -((1 / 2 : ℝ) * sphereVecGradNormSq ω₀ y) := funext fun _ ↦ by ring
      ext i; rw [heq, sphereGrad_apply, PiLp.neg_apply, sphereGrad_apply]
      simp [coordPartialDeriv_apply]; ring
    have hfluxE : sphereFluxDiv (ericksenStress ω₀) z =
        sphereGrad (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq ω₀ y) z -
          sphereVecGradNormSq ω₀ z • z := by
      ext i
      rw [sphereFluxDiv_ericksenStress_eq (hω_cd.of_le (by simp)) hz i]
      have htau : sphereVecLaplacian ω₀ z = -(sphereVecGradNormSq ω₀ z) • ω₀ z := by
        have ht0 := hω_ten z hz; rw [sphereTension_apply] at ht0
        ext α; have hα := congrArg (fun v : Vec3 ↦ v α) ht0
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hα ⊢
        linarith
      have horth : (∑ α : Fin 3, sphereLaplacian (fun y ↦ ω₀ y α) z *
          sphereGrad (fun y ↦ ω₀ y α) z i) = 0 := by
        have hinner : ⟪sphereVecLaplacian ω₀ z, sphereVecGrad i ω₀ z⟫ = 0 := by
          rw [htau, real_inner_smul_left,
            inner_sphereVecGrad_eq_zero (hω_cd.of_le (by simp)) hω_norm hz i, mul_zero]
        simpa only [inner_vec3, sphereVecLaplacian_apply, sphereVecGrad_apply] using hinner
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, horth, zero_add]
    have hnorm_z : ⟪z, z⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hz, one_pow]
    have hgrad_z : ⟪z, sphereGrad (fun y ↦ (1 / 2 : ℝ) * sphereVecGradNormSq ω₀ y) z⟫ = 0 := by
      rw [real_inner_comm, sphereGrad_inner_self _ hz]
    simp only [deriv_const, sphereConvect_apply, dirTransport_zero, tangentProj_zero, zero_add,
      hfluxL, add_zero, hfluxE, neg_sub, hgrad_neg]
    rw [tangentProj_apply, inner_sub_right, real_inner_smul_right, hnorm_z, hgrad_z, mul_one,
      sub_zero]; abel
  · rw [show sphereTension (fun x ↦ ω₀ x) z = 0 from hω_ten z hz]
    simp [corotationalRate_apply, dirTransport_zero, vortMulVec_zero, strainMulVec_zero]

/-- For every compatible, $\alpha_0$-coercive $p$ and every smooth spherical harmonic map $\omega$,
$(0, \omega, -\frac{1}{2}|\nabla_{\mathbb{S}^2} \omega|^2, \emptyset)$ is a global weak
Ericksen–Leslie solution on $[0, \infty) \times \mathbb{S}^2$. -/
theorem isGlobalWeakELSolution_stationary_harmonic {p : Fin 8 → ℝ} {α₀ : ℝ}
    (hp : IsThermodynamicallyCompatible p) (hcoerc : HasCoerciveLeslieDissipation p α₀)
    {ω₀ : Vec3 → Vec3} (hω : IsSmoothSphereHarmonic ω₀) :
    IsGlobalWeakELSolution p α₀ (fun _ ↦ 0) ω₀ (fun _ _ ↦ 0) (fun _ x ↦ ω₀ x)
      (fun _ x ↦ -(1 / 2 : ℝ) * sphereVecGradNormSq ω₀ x) ∅ := by
  have hω_ten := ((isSmoothSphereHarmonic_def ω₀).mp hω).2.2
  have htau0 : sphereL2NormSq (sphereTension ω₀) = 0 := by
    rw [sphereL2NormSq_apply]
    exact integral_eq_zero_of_ae (.of_forall fun z ↦ by dsimp only; rw [hω_ten z.1 z.2]; simp)
  have hdiss0 : ∀ τ z, elDissipationDensity p (fun _ _ ↦ 0) (fun _ x ↦ ω₀ x) τ z = 0 :=
    fun τ z ↦ by
      simp [elDissipationDensity_apply, corotationalRate_apply, deriv_const, dirTransport_zero,
        vortMulVec_zero, strainMulVec_zero, leslieStress_apply, sphereStrain_apply,
        sphereVelGrad_apply, sphereGrad_const]
  have hL2_0 : sphereL2NormSq (fun _ : Vec3 ↦ (0 : Vec3)) = 0 := by
    rw [sphereL2NormSq_apply]; simp
  refine ⟨⟨hp, hcoerc, isAdmissibleELInitialData_stationary_harmonic hω,
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩,
    ⟨.of_forall fun _ ↦ rfl, .of_forall fun _ ↦ rfl⟩,
    ⟨fun _ _ ↦ ⟨isDivFreeTangentL2_zero, hω.memSphereMapH1⟩,
      sphereDirichletEnergy ω₀, sphereDirichletEnergy_nonneg ω₀, fun _ _ ↦ by
        rw [hL2_0, zero_add]⟩,
    ⟨by simp_rw [sphereHkNormSq_zero, htau0, add_zero]; exact integrableOn_zero,
      by simpa only [Finset.coe_empty, Set.sdiff_empty] using
        isClassicalELSolution_stationary_harmonic p hω⟩,
    fun _ h ↦ absurd h (Finset.notMem_empty _),
    ⟨fun _ _ _ _ ↦ le_rfl, fun s t _ _ _ ↦ by
      simp_rw [hdiss0, integral_zero]
      exact ⟨integrableOn_zero, by simp [elTotalEnergy_apply, hL2_0]⟩⟩,
    ⟨fun _ _ ↦ ⟨by simp_rw [sub_self, hL2_0]; exact tendsto_const_nhds,
        by simp_rw [sub_self, hL2_0]; exact tendsto_const_nhds,
        fun _ ↦ by simp_rw [sub_self, hL2_0]; exact tendsto_const_nhds⟩,
      fun _ _ ↦ ⟨fun _ _ ↦ tendsto_const_nhds, tendstoWeakSphereH1_const ω₀ _,
        by simp_rw [sub_self, hL2_0]; exact tendsto_const_nhds⟩⟩⟩

/-- For every smooth spherical harmonic map $\omega$, $(t_n = n + 1, \omega, \emptyset)$ is an
asymptotic bubble tree with $K = 0$ for the stationary solution $(0, \omega)$. -/
theorem isAsymptoticBubbleTree_stationary_harmonic {ω₀ : Vec3 → Vec3}
    (hω : IsSmoothSphereHarmonic ω₀) :
    IsAsymptoticBubbleTree (fun _ _ ↦ 0) (fun _ x ↦ ω₀ x) ∅ (fun n : ℕ ↦ (n : ℝ) + 1) ω₀ 0
      Fin.elim0 := by
  have hL2_0 : sphereL2NormSq (fun _ : Vec3 ↦ (0 : Vec3)) = 0 := by
    rw [sphereL2NormSq_apply]; simp
  refine ⟨fun m n h ↦ by dsimp only; linarith [Nat.cast_lt (α := ℝ).mpr h],
    fun n ↦ ⟨show (0 : ℝ) < (n : ℝ) + 1 by positivity, by simp⟩,
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds,
    hω, fun j ↦ Fin.elim0 j,
    by simp_rw [sphereHkNormSq_zero]; exact tendsto_const_nhds,
    tendstoWeakSphereH1_const ω₀ atTop,
    by simp_rw [sub_self, hL2_0]; exact tendsto_const_nhds,
    by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; exact tendsto_const_nhds,
    by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; exact tendsto_const_nhds⟩

/-- Negative witness: $(0, 0)$ is not admissible Ericksen–Leslie initial data. -/
theorem not_isAdmissibleELInitialData_zero :
    ¬ IsAdmissibleELInitialData (fun _ ↦ 0) (fun _ ↦ 0) := fun h ↦
  not_memSphereMapH1_zero h.2

/-- Negative witness: $(0, 0, 0)$ is not a classical smooth Ericksen–Leslie solution on
$(0, \infty) \times \mathbb{S}^2$. -/
theorem not_isClassicalELSolution_zero (p : Fin 8 → ℝ) :
    ¬ IsClassicalELSolution p (Set.Ioi (0 : ℝ)) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  fun h ↦ by
    have h1 := h.2.2.2.2.2.2.1 1 one_pos northPole northPole_mem_sphere
    simp at h1

/-- Negative witness: $(0, 0, 0, \mathcal{S})$ is never a global weak Ericksen–Leslie solution. -/
theorem not_isGlobalWeakELSolution_zero (p : Fin 8 → ℝ) (α₀ : ℝ) (u₀ d₀ : Vec3 → Vec3)
    (S : Finset ℝ) :
    ¬ IsGlobalWeakELSolution p α₀ u₀ d₀ (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) S := fun h ↦
  not_memSphereMapH1_zero (h.2.2.1.1 0 le_rfl).2

/-- Negative witness: the constant time sequence $t_n \equiv 0$ is never an asymptotic bubble
tree. -/
theorem not_isAsymptoticBubbleTree_const_zero (u d : ℝ → Vec3 → Vec3) (S : Finset ℝ)
    (dInf : Vec3 → Vec3) (K : ℕ) (bubbles : Fin K → Vec3 → Vec3) :
    ¬ IsAsymptoticBubbleTree u d S (fun _ ↦ (0 : ℝ)) dInf K bubbles := fun h ↦ by
  have h01 := h.1 (show (0 : ℕ) < 1 by omega)
  simp at h01

end PaperLib.EricksenLeslie
