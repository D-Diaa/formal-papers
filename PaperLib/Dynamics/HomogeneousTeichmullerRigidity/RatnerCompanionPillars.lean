module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SpinOppenheim
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.Dynamics.Homogeneous.RatnerRigidity
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelDensityProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.DaniMargulisProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.DiagonalRigidity
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Algebra.Lie.GeneralLinear.Radical

/-!
# Ratner Unipotent Equidistribution, Dani–Margulis Non-Divergence, and Borel Zariski Density

This module provides algebraic, exterior-power, and matrix-exponential foundations for homogeneous
dynamics on `SL(n, ℝ)` and general connected finite-dimensional real Lie groups, deduces Ratner's
individual one-parameter unipotent equidistribution theorem as a `@[megatheorem_corollary]` from
`PaperLib.Dynamics.shah_unipotentProductEquidistribution` (Shah 1994, *Duke Math. J.* 75,
711–732, Section 1), proves the Dani–Margulis quantitative polynomial non-divergence theorem and
Borel's Zariski density theorem under standard Lean axioms, and records base-case and
hypothesis-sharpness theorems under standard Lean axioms.

## Main definitions

- `Dynamics.glCoord`, `Dynamics.realToComplexGL`, `Dynamics.slComplexGLSubgroup`: affine coordinate
  evaluation on `GL (Fin N) K`, the real-to-complex embedding `GL (Fin N) ℝ →* GL (Fin N) ℂ`, and
  the complex special linear subgroup `SL(N, ℂ) ≤ GL (Fin N) ℂ`.
- `Dynamics.IsRealAlgebraicGLSubgroup`, `Dynamics.realPointsGL`,
  `Dynamics.realPointsIdentityComponent`, `Dynamics.IsZariskiDenseInGL`,
  `Dynamics.glSubgroupLieSubalgebra`, `Dynamics.IsAdZariskiDense`: real linear algebraic subgroups,
  real points and identity components, Zariski density in `GL (Fin N) ℂ`, and adjoint Zariski
  density in `Ad(G)`.
- `Dynamics.slEuclideanLinearMap`, `Dynamics.slExteriorAction`, `Dynamics.unipotentRadius`,
  `Dynamics.slExp`: exterior-power action of `SL(n, ℝ)`, Dani–Margulis non-divergence radius, and
  the matrix exponential `sl(n, ℝ) → SL(n, ℝ)`.

## Main results

- `Dynamics.ratner_unipotentEquidistribution`: `@[megatheorem_corollary]` proving Ratner's
  individual one-parameter unipotent equidistribution theorem (Ratner 1991, Theorem B) from
  `PaperLib.Dynamics.shah_unipotentProductEquidistribution` (Shah 1994, Section 1).
- `Dynamics.daniMargulis_nonDivergence`: Dani–Margulis / Kleinbock–Margulis quantitative polynomial
  non-divergence theorem (proved under standard Lean axioms).
- `Dynamics.borel_zariskiDensity`: Borel's Zariski density theorem for finite-covolume lattices in
  semisimple real algebraic groups without compact factors (proved under standard Lean axioms).
- `Dynamics.tendsto_timeAverage_trivialOneParam`,
  `Dynamics.ratner_unipotentEquidistribution_trivialOneParam`,
  `Dynamics.not_ratner_unipotentEquidistribution_of_geodesic_sl2`,
  `Dynamics.daniMargulis_nonDivergence_const`, `Dynamics.daniMargulis_nonDivergence_sharpness_cusp`,
  `Dynamics.isRealAlgebraicGLSubgroup_slComplex`, `Dynamics.isZariskiDenseInGL_self`,
  `Dynamics.not_isZariskiDenseInGL_bot_slComplex`, `Dynamics.isAdZariskiDense_top`,
  `Dynamics.not_isAdZariskiDense_bot_gl2`: base cases and hypothesis-sharpness counterexamples
  under standard Lean axioms.

## References

- Nimish A. Shah, *Limit distributions of polynomial trajectories on homogeneous spaces*,
  Duke Mathematical Journal **75** (1994), no. 3, 711–732, Section 1.
  DOI: `10.1215/S0012-7094-94-07521-2`, `MR1291701`, `Zbl 0821.22006`.
- Marina Ratner, *Raghunathan's topological conjecture and distributions of unipotent flows*,
  Duke Mathematical Journal **63** (1991), no. 1, 235–280, Theorem B.
  DOI: `10.1215/S0012-7094-91-06311-8`.
- S. G. Dani and G. A. Margulis, *Limit distributions of orbits of unipotent flows and values of
  quadratic forms*, I. M. Gelfand Seminar, Adv. Soviet Math. **16** (1993), Part 1, 91–137.
  DOI: `10.1090/advsov/016.1/03`.
- D. Y. Kleinbock and G. A. Margulis, *Flows on homogeneous spaces and Diophantine approximation on
  manifolds*, Annals of Mathematics (2) **148** (1998), no. 1, 339–360, Theorem 5.2.
  DOI: `10.2307/120997`.
- Armand Borel, *Density properties for certain subgroups of semi-simple groups without compact
  components*, Annals of Mathematics (2) **72** (1960), no. 1, 179–188.
  DOI: `10.2307/1970150`.
- Yves Benoist and Jean-François Quint, *Mesures stationnaires et fermés invariants des espaces
  homogènes*, Annals of Mathematics (2) **174** (2011), no. 2, 1111–1162.
  DOI: `10.4007/annals.2011.174.2.8`.
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Manifold Matrix MatrixGroups Matrix.Norms.Operator NNReal Pointwise

namespace Dynamics

/-! ### 1. Under standard Lean axioms, algebraic-group, Zariski-density, and exterior
non-divergence foundations -/
section AlgebraicAndZariskiPredicates

/-- Affine coordinate evaluation `(g_{i,j}, det(g⁻¹))` on `GL (Fin N) K`. -/
def glCoord {N : ℕ} {K : Type*} [CommRing K] (g : GL (Fin N) K) : Fin N × Fin N ⊕ Unit → K
  | Sum.inl p => (g : Matrix (Fin N) (Fin N) K) p.1 p.2
  | Sum.inr () => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det

theorem glCoord_def {N : ℕ} {K : Type*} [CommRing K] (g : GL (Fin N) K)
    (k : Fin N × Fin N ⊕ Unit) : glCoord g k = match k with
      | Sum.inl p => (g : Matrix (Fin N) (Fin N) K) p.1 p.2
      | Sum.inr () => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det := by
  cases k <;> rfl

@[simp, grind =] theorem glCoord_inl {N : ℕ} {K : Type*} [CommRing K] (g : GL (Fin N) K)
    (p : Fin N × Fin N) : glCoord g (Sum.inl p) = (g : Matrix (Fin N) (Fin N) K) p.1 p.2 := by
  rfl

@[simp, grind =] theorem glCoord_inr {N : ℕ} {K : Type*} [CommRing K] (g : GL (Fin N) K) :
    glCoord g (Sum.inr ()) = ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det := by rfl

/-- Canonical embedding `GL (Fin N) ℝ →* GL (Fin N) ℂ` induced by `algebraMap ℝ ℂ`. -/
noncomputable def realToComplexGL (N : ℕ) : GL (Fin N) ℝ →* GL (Fin N) ℂ :=
  Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom

theorem realToComplexGL_def (N : ℕ) :
    realToComplexGL N = Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom := by rfl

@[simp, grind =] theorem coe_realToComplexGL {N : ℕ} (g : GL (Fin N) ℝ) :
    (realToComplexGL N g : Matrix (Fin N) (Fin N) ℂ) =
      (g : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) := by rfl

theorem realToComplexGL_injective (N : ℕ) : Function.Injective (realToComplexGL N) :=
  fun _ _ h ↦ Units.ext <| Matrix.ext fun i j ↦ Complex.ofReal_injective <| by
    simpa using congrFun (congrFun (congrArg
      (fun u : GL (Fin N) ℂ ↦ (u : Matrix (Fin N) (Fin N) ℂ)) h) i) j

/-- The complex special linear subgroup `SL(N, ℂ) = ker det ≤ GL (Fin N) ℂ`. -/
def slComplexGLSubgroup (N : ℕ) : Subgroup (GL (Fin N) ℂ) :=
  (Matrix.GeneralLinearGroup.det : GL (Fin N) ℂ →* ℂˣ).ker

theorem slComplexGLSubgroup_def (N : ℕ) :
    slComplexGLSubgroup N = (Matrix.GeneralLinearGroup.det : GL (Fin N) ℂ →* ℂˣ).ker := by rfl

@[simp, grind =] theorem mem_slComplexGLSubgroup_iff {N : ℕ} {g : GL (Fin N) ℂ} :
    g ∈ slComplexGLSubgroup N ↔ (g : Matrix (Fin N) (Fin N) ℂ).det = 1 := by
  simp [slComplexGLSubgroup, MonoidHom.mem_ker, Units.ext_iff]

/-- Real linear algebraic subgroup of `GL (Fin N) ℂ` cut out by real polynomials. -/
def IsRealAlgebraicGLSubgroup {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) : Prop :=
  ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℂ,
    g ∈ G ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoord g) P = 0

theorem isRealAlgebraicGLSubgroup_def {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) :
    IsRealAlgebraicGLSubgroup G = (∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ),
      ∀ g : GL (Fin N) ℂ,
        g ∈ G ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoord g) P = 0) := by rfl

@[grind =] theorem isRealAlgebraicGLSubgroup_iff {N : ℕ} {G : Subgroup (GL (Fin N) ℂ)} :
    IsRealAlgebraicGLSubgroup G ↔ ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ),
      ∀ g : GL (Fin N) ℂ,
        g ∈ G ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoord g) P = 0 := Iff.rfl

/-- Real points `G(ℝ) = G ∩ GL (Fin N) ℝ` of `G ≤ GL (Fin N) ℂ`. -/
noncomputable def realPointsGL {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) : Subgroup (GL (Fin N) ℝ) :=
  G.comap (realToComplexGL N)

theorem realPointsGL_def {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) :
    realPointsGL G = G.comap (realToComplexGL N) := by rfl

@[simp, grind =] theorem mem_realPointsGL_iff {N : ℕ} {G : Subgroup (GL (Fin N) ℂ)}
    {g : GL (Fin N) ℝ} : g ∈ realPointsGL G ↔ realToComplexGL N g ∈ G := Iff.rfl

/-- Identity component `G(ℝ)° ≤ GL (Fin N) ℝ` of the real points of `G ≤ GL (Fin N) ℂ`. -/
noncomputable def realPointsIdentityComponent {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) :
    Subgroup (GL (Fin N) ℝ) :=
  (Subgroup.connectedComponentOfOne (realPointsGL G)).map (realPointsGL G).subtype

theorem realPointsIdentityComponent_def {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) :
    realPointsIdentityComponent G =
      (Subgroup.connectedComponentOfOne (realPointsGL G)).map (realPointsGL G).subtype := by rfl

theorem realPointsIdentityComponent_le_realPointsGL {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) :
    realPointsIdentityComponent G ≤ realPointsGL G := by rintro _ ⟨x, _, rfl⟩; exact x.2

/-- Zariski density of `S ⊆ GL (Fin N) ℂ` in `G ≤ GL (Fin N) ℂ`. -/
def IsZariskiDenseInGL {N : ℕ} (S : Set (GL (Fin N) ℂ)) (G : Subgroup (GL (Fin N) ℂ)) : Prop :=
  S ⊆ (G : Set (GL (Fin N) ℂ)) ∧ ∀ P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ,
    (∀ s ∈ S, MvPolynomial.eval (glCoord s) P = 0) → ∀ g ∈ G, MvPolynomial.eval (glCoord g) P = 0

theorem isZariskiDenseInGL_def {N : ℕ} (S : Set (GL (Fin N) ℂ)) (G : Subgroup (GL (Fin N) ℂ)) :
    IsZariskiDenseInGL S G = (S ⊆ (G : Set (GL (Fin N) ℂ)) ∧
      ∀ P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ,
        (∀ s ∈ S, MvPolynomial.eval (glCoord s) P = 0) →
        ∀ g ∈ G, MvPolynomial.eval (glCoord g) P = 0) := by rfl

@[grind =] theorem isZariskiDenseInGL_iff {N : ℕ} {S : Set (GL (Fin N) ℂ)}
    {G : Subgroup (GL (Fin N) ℂ)} : IsZariskiDenseInGL S G ↔ S ⊆ (G : Set (GL (Fin N) ℂ)) ∧
      ∀ P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ,
        (∀ s ∈ S, MvPolynomial.eval (glCoord s) P = 0) →
        ∀ g ∈ G, MvPolynomial.eval (glCoord g) P = 0 := Iff.rfl

section GLSubgroupLie
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Canonical real Lie subalgebra of `H ≤ GL (Fin N) ℝ` via `TauCeti.Lie`. -/
noncomputable abbrev glSubgroupLieSubalgebra {N : ℕ} (H : Subgroup (GL (Fin N) ℝ)) :=
  TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) H
end GLSubgroupLie

section AdZariski
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- Adjoint Zariski density of `Hsub ≤ G` in `Ad(G)` over `ℝ`. -/
def IsAdZariskiDense (Hsub : Subgroup G) : Prop :=
  ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ (GroupLieAlgebra I G))
    (P : MvPolynomial (Fin d × Fin d) ℝ),
    (∀ h ∈ Hsub, MvPolynomial.eval (fun p : Fin d × Fin d ↦ LinearMap.toMatrix b b
      (TauCeti.Lie.adjointContinuousLinearMap (I := I) h).toLinearMap p.1 p.2) P = 0) →
    ∀ g : G, MvPolynomial.eval (fun p : Fin d × Fin d ↦ LinearMap.toMatrix b b
      (TauCeti.Lie.adjointContinuousLinearMap (I := I) g).toLinearMap p.1 p.2) P = 0

theorem isAdZariskiDense_def (Hsub : Subgroup G) : IsAdZariskiDense I Hsub =
    (∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ (GroupLieAlgebra I G))
      (P : MvPolynomial (Fin d × Fin d) ℝ),
      (∀ h ∈ Hsub, MvPolynomial.eval (fun p : Fin d × Fin d ↦ LinearMap.toMatrix b b
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) h).toLinearMap p.1 p.2) P = 0) →
      ∀ g : G, MvPolynomial.eval (fun p : Fin d × Fin d ↦ LinearMap.toMatrix b b
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) g).toLinearMap p.1 p.2) P = 0) := by rfl

@[grind =] theorem isAdZariskiDense_iff {Hsub : Subgroup G} : IsAdZariskiDense I Hsub ↔
    ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ (GroupLieAlgebra I G))
      (P : MvPolynomial (Fin d × Fin d) ℝ),
      (∀ h ∈ Hsub, MvPolynomial.eval (fun p : Fin d × Fin d ↦ LinearMap.toMatrix b b
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) h).toLinearMap p.1 p.2) P = 0) →
      ∀ g : G, MvPolynomial.eval (fun p : Fin d × Fin d ↦ LinearMap.toMatrix b b
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) g).toLinearMap p.1 p.2) P = 0 := Iff.rfl
end AdZariski
end AlgebraicAndZariskiPredicates

section ExteriorActionAndRadius

/-- Linear action of `g : SL(n, ℝ)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def slEuclideanLinearMap {n : ℕ} (g : SL(n, ℝ)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (g.1.mulVec v.ofLp)
  map_add' _ _ := by ext i; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_smul]

theorem slEuclideanLinearMap_apply {n : ℕ} (g : SL(n, ℝ)) (v : EuclideanSpace ℝ (Fin n)) :
    slEuclideanLinearMap g v = WithLp.toLp 2 (g.1.mulVec v.ofLp) := by rfl

/-- Continuous exterior-power action `⋀^ℓ g` on `⋀[ℝ]^ℓ (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def slExteriorAction {n : ℕ} (ℓ : ℕ) (g : SL(n, ℝ)) :
    (⋀[ℝ]^ℓ (EuclideanSpace ℝ (Fin n))) →L[ℝ] (⋀[ℝ]^ℓ (EuclideanSpace ℝ (Fin n))) :=
  (exteriorPower.map ℓ (slEuclideanLinearMap g)).toContinuousLinearMap

theorem slExteriorAction_def {n : ℕ} (ℓ : ℕ) (g : SL(n, ℝ)) : slExteriorAction ℓ g =
    (exteriorPower.map ℓ (slEuclideanLinearMap g)).toContinuousLinearMap := by rfl

@[simp] theorem slExteriorAction_one {n : ℕ} (ℓ : ℕ) :
    slExteriorAction ℓ (1 : SL(n, ℝ)) = ContinuousLinearMap.id ℝ _ := by
  ext w
  have h1 : slEuclideanLinearMap (1 : SL(n, ℝ)) = LinearMap.id := by
    ext v i; simp [slEuclideanLinearMap]
  simp [slExteriorAction, h1]

theorem slExteriorAction_mul {n : ℕ} (ℓ : ℕ) (g₁ g₂ : SL(n, ℝ)) :
    slExteriorAction ℓ (g₁ * g₂) = (slExteriorAction ℓ g₁).comp (slExteriorAction ℓ g₂) := by
  ext w
  have hmul : slEuclideanLinearMap (g₁ * g₂) =
      (slEuclideanLinearMap g₁).comp (slEuclideanLinearMap g₂) := by
    ext v i; simp [slEuclideanLinearMap, Matrix.mulVec_mulVec]
  simp only [ContinuousLinearMap.comp_apply, slExteriorAction_def,
    LinearMap.coe_toContinuousLinearMap', hmul, exteriorPower.map_comp, LinearMap.comp_apply]

theorem norm_slExteriorAction_pos {n ℓ : ℕ} (hℓ : ℓ ≤ n) (g : SL(n, ℝ)) :
    0 < ‖slExteriorAction ℓ g‖ := by
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower ℓ
  let w₀ := b ⟨t, ht⟩
  have hle : (1 : ℝ) ≤ ‖slExteriorAction ℓ g‖ * ‖slExteriorAction ℓ g⁻¹ w₀‖ := by
    calc (1 : ℝ) = ‖w₀‖ := (b.orthonormal.1 ⟨t, ht⟩).symm
      _ = ‖slExteriorAction ℓ g (slExteriorAction ℓ g⁻¹ w₀)‖ := by
          rw [← ContinuousLinearMap.comp_apply, ← slExteriorAction_mul, mul_inv_cancel,
            slExteriorAction_one, ContinuousLinearMap.id_apply]
      _ ≤ _ := (slExteriorAction ℓ g).le_opNorm _
  by_contra h0; push Not at h0
  linarith [mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg (slExteriorAction ℓ g⁻¹ w₀))]

/-- Non-divergence radius `ρ(g) = min(1, min_{1 ≤ ℓ ≤ n - 1} ‖⋀^ℓ g⁻¹‖⁻¹) ∈ (0, 1]`. -/
noncomputable def unipotentRadius {n : ℕ} (g : SL(n, ℝ)) : ℝ :=
  if h : (Finset.Icc 1 (n - 1)).Nonempty then
    min 1 ((Finset.Icc 1 (n - 1)).inf' h fun ℓ ↦ ‖slExteriorAction ℓ g⁻¹‖⁻¹) else 1

theorem unipotentRadius_def {n : ℕ} (g : SL(n, ℝ)) : unipotentRadius g =
    if h : (Finset.Icc 1 (n - 1)).Nonempty then
      min 1 ((Finset.Icc 1 (n - 1)).inf' h fun ℓ ↦ ‖slExteriorAction ℓ g⁻¹‖⁻¹) else 1 := by rfl

theorem unipotentRadius_mem_Ioc {n : ℕ} (g : SL(n, ℝ)) : unipotentRadius g ∈ Ioc (0 : ℝ) 1 := by
  rw [unipotentRadius_def]; split_ifs with h
  · exact ⟨lt_min zero_lt_one ((Finset.lt_inf'_iff h).mpr fun ℓ hℓ ↦ inv_pos.mpr
      (norm_slExteriorAction_pos ((Finset.mem_Icc.mp hℓ).2.trans (Nat.sub_le n 1)) g⁻¹)),
      min_le_left _ _⟩
  · exact ⟨zero_lt_one, le_rfl⟩

theorem unipotentRadius_mul_le_norm_slExteriorAction {n ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 1)
    (g : SL(n, ℝ)) (w : ⋀[ℝ]^ℓ (EuclideanSpace ℝ (Fin n))) :
    unipotentRadius g * ‖w‖ ≤ ‖slExteriorAction ℓ g w‖ := by
  have hpos := norm_slExteriorAction_pos (h2.trans (Nat.sub_le n 1)) g⁻¹
  have hbd : ‖w‖ ≤ ‖slExteriorAction ℓ g⁻¹‖ * ‖slExteriorAction ℓ g w‖ := by
    calc ‖w‖ = ‖slExteriorAction ℓ g⁻¹ (slExteriorAction ℓ g w)‖ := by
          rw [← ContinuousLinearMap.comp_apply, ← slExteriorAction_mul, inv_mul_cancel,
            slExteriorAction_one, ContinuousLinearMap.id_apply]
      _ ≤ _ := (slExteriorAction ℓ g⁻¹).le_opNorm _
  have hmem : ℓ ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hinv_le : unipotentRadius g ≤ ‖slExteriorAction ℓ g⁻¹‖⁻¹ := by
    rw [unipotentRadius_def]; split_ifs with h
    · exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)
    · exact absurd ⟨ℓ, hmem⟩ h
  exact (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg w)).trans ((inv_mul_le_iff₀ hpos).mpr hbd)

/-- Matrix exponential `slExp : sl(n, ℝ) → SL(n, ℝ)`. -/
noncomputable def slExp {n : ℕ} (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) : SL(n, ℝ) :=
  ⟨NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ), Matrix.det_exp_eq_one_of_mem_sl X.1 X.2⟩

theorem slExp_def {n : ℕ} (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    (slExp X : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp] theorem slExp_zero {n : ℕ} : slExp (0 : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) = 1 :=
  Subtype.ext (by simp [slExp_def])

theorem slExp_add_smul {n : ℕ} (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) (s t : ℝ) :
    slExp ((s + t) • X) = slExp (s • X) * slExp (t • X) := Subtype.ext <| by
  change NormedSpace.exp ((s + t) • X.1) = NormedSpace.exp (s • X.1) * NormedSpace.exp (t • X.1)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl X.1).smul_left s |>.smul_right t)

theorem continuous_slExp_smul {n : ℕ} (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    Continuous fun t : ℝ ↦ slExp (t • X) := by
  have hcont : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) (fun t ↦ NormedSpace.exp (t • X.1)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  rw [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ] at hcont
  exact hcont.subtype_mk _

theorem isPolynomialSLMap_slExp_mul_of_pow_eq_zero {n : ℕ}
    {X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ}
    (hpow : (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0) (g : SL(n, ℝ)) :
    IsPolynomialSLMap (n - 1) (fun t : ℝ ↦ slExp (t • X) * g) := by
  rw [isPolynomialSLMap_iff]; intro i j
  let P : Polynomial ℝ := ∑ k ∈ Finset.range n,
    Polynomial.C (((k.factorial : ℝ)⁻¹) * ∑ m : Fin n, (X.1 ^ k) i m * g.1 m j) * Polynomial.X ^ k
  refine ⟨P, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ k).trans
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))), fun t ↦ ?_⟩
  have hexp_sum : NormedSpace.exp (t • X.1) =
      ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • (t • X.1) ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
    exact tsum_eq_sum fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
      rw [smul_pow, pow_add X.1, hpow, zero_mul, smul_zero, smul_zero]
  change (NormedSpace.exp (t • X.1) * g.1) i j = P.eval t
  rw [Matrix.mul_apply, hexp_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_pow, Finset.sum_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end ExteriorActionAndRadius

/-! ### 2. Ratner equidistribution corollary, Dani–Margulis non-divergence, and Borel density -/
section CompanionMegatheorems

private lemma range_le_of_orbit_subset_of_isClosed
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {Γ L : Subgroup G} [Countable Γ] (hL_cl : IsClosed (L : Set G))
    {φ : Multiplicative ℝ →* G} (hφ_cont : Continuous φ) {x : G ⧸ Γ}
    (hsub : MulAction.orbit φ.range x ⊆ MulAction.orbit L x) : φ.range ≤ L := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let f : ℝ → G := fun t ↦ φ (Multiplicative.ofAdd t)
  have hf_cont : Continuous f := hφ_cont.comp continuous_id
  let F : Γ → Set ℝ := fun γ ↦ {t : ℝ | f t * (g * γ.1⁻¹ * g⁻¹) ∈ L}
  have hF_cl : ∀ γ : Γ, IsClosed (F γ) := fun γ ↦
    hL_cl.preimage (hf_cont.mul continuous_const)
  have hF_univ : ⋃ γ : Γ, F γ = univ := by
    refine eq_univ_of_forall fun t ↦ ?_
    obtain ⟨l, hl⟩ := hsub ⟨⟨f t, ⟨Multiplicative.ofAdd t, rfl⟩⟩, rfl⟩
    have hmem : (l.1 * g)⁻¹ * (f t * g) ∈ Γ := QuotientGroup.eq.mp hl
    refine mem_iUnion.mpr ⟨⟨(l.1 * g)⁻¹ * (f t * g), hmem⟩, ?_⟩
    change f t * (g * ((l.1 * g)⁻¹ * (f t * g))⁻¹ * g⁻¹) ∈ L
    have heq : f t * (g * ((l.1 * g)⁻¹ * (f t * g))⁻¹ * g⁻¹) = l.1 := by group
    rw [heq]; exact l.2
  obtain ⟨γ₀, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hF_cl hF_univ
  let H : AddSubgroup ℝ :=
    { carrier := {t : ℝ | f t ∈ L}
      zero_mem' := by simp [f]
      add_mem' := fun {s t} hs ht ↦ by
        change φ (Multiplicative.ofAdd (s + t)) ∈ L
        rw [ofAdd_add, map_mul]; exact L.mul_mem hs ht
      neg_mem' := fun {s} hs ↦ by
        change φ (Multiplicative.ofAdd (-s)) ∈ L
        rw [ofAdd_neg, map_inv]; exact L.inv_mem hs }
  have hW_sub : (· + a) ⁻¹' interior (F γ₀) ⊆ (H : Set ℝ) := fun w hw ↦ by
    have hwa : w + a ∈ F γ₀ := interior_subset hw
    have haF : a ∈ F γ₀ := interior_subset ha
    change f w ∈ L
    have hmul : f (w + a) * (g * γ₀.1⁻¹ * g⁻¹) * (f a * (g * γ₀.1⁻¹ * g⁻¹))⁻¹ ∈ L :=
      L.mul_mem hwa (L.inv_mem haF)
    have hfw : f (w + a) = f w * f a := by
      change φ (Multiplicative.ofAdd (w + a)) = _; rw [ofAdd_add, map_mul]
    rw [hfw] at hmul
    have heq : f w * f a * (g * γ₀.1⁻¹ * g⁻¹) * (f a * (g * γ₀.1⁻¹ * g⁻¹))⁻¹ = f w := by group
    rwa [heq] at hmul
  have hH_open : IsOpen (H : Set ℝ) :=
    AddSubgroup.isOpen_of_mem_nhds H (g := 0) <|
      Filter.mem_of_superset
        ((isOpen_interior.preimage (continuous_add_const a)).mem_nhds (by simpa using ha)) hW_sub
  have hH_univ : (H : Set ℝ) = univ :=
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH_open, hH_open⟩ ⟨0, H.zero_mem⟩
  rintro _ ⟨t, rfl⟩
  exact Set.eq_univ_iff_forall.mp hH_univ (Multiplicative.toAdd t)

private lemma setIntegral_pi_fin1_eq_intervalIntegral
    (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T), f (t 0) =
      ∫ s in (0 : ℝ)..T, f s := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioc (0 : ℝ) T =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T) := by
    ext t
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_univ_pi]
    exact ⟨fun ht i ↦ by rwa [Fin.eq_zero i], fun ht ↦ ht 0⟩
  rw [← hpre]
  change ∫ t in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioc (0 : ℝ) T,
      f (MeasurableEquiv.funUnique (Fin 1) ℝ t) = _
  rw [hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    f (Set.Ioc (0 : ℝ) T), intervalIntegral.integral_of_le hT]

private lemma measure_compl_orbit_eq_zero_of_oneParam_equidistribution
    {G : Type*} [TopologicalSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [Group G] [IsTopologicalGroup G]
    {Γ L : Subgroup G} [IsClosed (Γ : Set G)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {φ : Multiplicative ℝ →* G} {x : G ⧸ Γ}
    (hcl : closure (MulAction.orbit φ.range x) = MulAction.orbit L x)
    {ν : Measure (G ⧸ Γ)} (hprob : IsProbabilityMeasure ν)
    (hequid : ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (φ (Multiplicative.ofAdd t) • x))
        atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ν (MulAction.orbit L x)ᶜ = 0 := by
  have _ : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
  have _ : LocallyCompactSpace (G ⧸ Γ) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have _ : SecondCountableTopology (G ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : TopologicalSpace.MetrizableSpace (G ⧸ Γ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let F : Set (G ⧸ Γ) := MulAction.orbit L x
  have hF_cl : IsClosed F := by
    change IsClosed (MulAction.orbit L x); rw [← hcl]; exact isClosed_closure
  have hF_ne : F.Nonempty := ⟨x, 1, one_smul _ _⟩
  let m : MetricSpace (G ⧸ Γ) := TopologicalSpace.metrizableSpaceMetric (G ⧸ Γ)
  let ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ min 1 (@Metric.infDist _ m.toPseudoMetricSpace y F),
        continuous_const.min (@Metric.continuous_infDist_pt _ m.toPseudoMetricSpace F)⟩ 1
      fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        change |min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₁ F) -
          min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₂ F)| ≤ 1
        have h1 : 0 ≤ min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₁ F) :=
          le_min zero_le_one (@Metric.infDist_nonneg _ m.toPseudoMetricSpace _ _)
        have h2 : 0 ≤ min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₂ F) :=
          le_min zero_le_one (@Metric.infDist_nonneg _ m.toPseudoMetricSpace _ _)
        have h3 : min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₁ F) ≤ 1 := min_le_left _ _
        have h4 : min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₂ F) ≤ 1 := min_le_left _ _
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hψ_zero_traj : ∀ t : ℝ, ψ (φ (Multiplicative.ofAdd t) • x) = 0 := fun t ↦ by
    have hmemF : φ (Multiplicative.ofAdd t) • x ∈ F := by
      change _ ∈ MulAction.orbit L x
      rw [← hcl]
      exact subset_closure ⟨⟨_, ⟨Multiplicative.ofAdd t, rfl⟩⟩, rfl⟩
    change min 1 (@Metric.infDist _ m.toPseudoMetricSpace _ F) = 0
    rw [@Metric.infDist_zero_of_mem _ m.toPseudoMetricSpace _ _ hmemF, min_eq_right zero_le_one]
  have hint_zero : ∫ y, ψ y ∂ν = 0 := by
    have h0 : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (φ (Multiplicative.ofAdd t) • x))
        atTop (𝓝 0) := by
      simp only [hψ_zero_traj, intervalIntegral.integral_zero, mul_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hequid ψ) h0
  have hψ_ae : (ψ : G ⧸ Γ → ℝ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun y ↦
        le_min zero_le_one (@Metric.infDist_nonneg _ m.toPseudoMetricSpace _ _))
      (ψ.integrable ν)).mp hint_zero
  have hsub : Fᶜ ⊆ {y : G ⧸ Γ | ψ y ≠ 0} := fun y hy ↦ by
    have hpos : 0 < @Metric.infDist _ m.toPseudoMetricSpace y F :=
      (@IsClosed.notMem_iff_infDist_pos _ m.toPseudoMetricSpace _ _ hF_cl hF_ne).mp hy
    exact (lt_min zero_lt_one hpos).ne'
  exact measure_mono_null hsub hψ_ae

private lemma exists_pullback_smulInvariant_closed_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Γ L : Subgroup G} {g : G} [T2Space (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (hL_cl : IsClosed (L : Set G))
    (horb_cl : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)))
    {ν : Measure (G ⧸ Γ)} (hprob : IsProbabilityMeasure ν)
    (hinvL : SMulInvariantMeasure L (G ⧸ Γ) ν)
    (hcompl0 : ν (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))ᶜ = 0) :
    ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
        (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
      @IsProbabilityMeasure _ (borel _) μL ∧
      @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL ∧
      @Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL = ν := by
  have _ : LocallyCompactSpace (G ⧸ Γ) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have _ : LocallyCompactSpace L := hL_cl.locallyCompactSpace
  have _ : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SigmaCompactSpace L := sigmaCompactSpace_of_locallyCompact_secondCountable
  let Q := L ⧸ orbitStabilizerSubgroup L Γ g
  let O := MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)
  let e : Q ≃ₜ O := homogeneousOrbitHomeomorphOfIsClosed horb_cl
  let _ : MeasurableSpace Q := borel Q; have _ : BorelSpace Q := ⟨rfl⟩
  have hval_me : MeasurableEmbedding (Subtype.val : O → G ⧸ Γ) :=
    horb_cl.isClosedEmbedding_subtypeVal.measurableEmbedding
  let μL : Measure Q := Measure.map e.symm (Measure.comap Subtype.val ν)
  have hμL_apply {A : Set Q} (hA : MeasurableSet A) :
      μL A = ν ((Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' A)) := by
    rw [Measure.map_apply e.symm.continuous.measurable hA, Measure.comap_apply Subtype.val
      hval_me.injective (fun _ hs ↦ hval_me.measurableSet_image.mpr hs) _
      (hA.preimage e.symm.continuous.measurable)]
  have he_smul (l : L) (z : O) : e.symm (l • z) = l • e.symm z := e.injective <| by
    rw [Homeomorph.apply_symm_apply, show e (l • e.symm z) = l • e (e.symm z) from
      homogeneousOrbitHomeomorphOfIsClosed_smul horb_cl l (e.symm z), Homeomorph.apply_symm_apply]
  refine ⟨μL, ⟨by
    rw [hμL_apply MeasurableSet.univ, preimage_univ, image_univ, Subtype.range_val]
    have hadd := measure_add_measure_compl horb_cl.measurableSet (μ := ν)
    rwa [hcompl0, add_zero, hprob.measure_univ] at hadd⟩, ⟨fun l A hA ↦ by
    rw [hμL_apply (hA.preimage (continuous_const_smul l).measurable), hμL_apply hA,
      show (Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' ((l • ·) ⁻¹' A)) =
        (l • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' ((Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' A)) from
        ext fun x ↦ ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨l • z, by simpa [he_smul] using hz, rfl⟩,
          by rintro ⟨w, hw, hwx⟩; obtain ⟨l', hl'⟩ := w.2
             have hxO : x ∈ (O : Set (G ⧸ Γ)) := ⟨l⁻¹ * l', by
               change (l⁻¹ * l' : L) • (QuotientGroup.mk g : G ⧸ Γ) = x
               rw [mul_smul, show l' • _ = (w : G ⧸ Γ) from hl', (hwx : _ = l • x),
                 inv_smul_smul]⟩
             refine ⟨⟨x, hxO⟩, ?_, rfl⟩
             have hlw : l • (⟨x, hxO⟩ : O) = w := Subtype.ext (hwx : (w : G ⧸ Γ) = l • x).symm
             simpa only [mem_preimage, ← he_smul, hlw] using hw⟩]
    exact hinvL.measure_preimage_smul l
      (hval_me.measurableSet_image.mpr (hA.preimage e.symm.continuous.measurable))⟩,
    Measure.ext fun B hB ↦ ?_⟩
  have hf_m := (continuous_homogeneousOrbitMap L Γ g).measurable
  rw [Measure.map_apply hf_m hB, hμL_apply (hB.preimage hf_m),
    show (Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' (homogeneousOrbitMap L Γ g ⁻¹' B)) =
      B ∩ (O : Set (G ⧸ Γ)) from ext fun x ↦
      ⟨by rintro ⟨z, hz, rfl⟩; have hz' : homogeneousOrbitMap L Γ g (e.symm z) ∈ B := hz
          rw [← coe_homogeneousOrbitHomeomorphOfIsClosed_apply horb_cl,
            Homeomorph.apply_symm_apply] at hz'; exact ⟨hz', z.2⟩,
       by rintro ⟨hxB, hxO⟩; refine ⟨⟨x, hxO⟩, ?_, rfl⟩
          change homogeneousOrbitMap L Γ g (e.symm ⟨x, hxO⟩) ∈ B
          rw [← coe_homogeneousOrbitHomeomorphOfIsClosed_apply horb_cl,
            Homeomorph.apply_symm_apply]; exact hxB⟩]
  have hdiff0 : ν (B \ (O : Set (G ⧸ Γ))) = 0 := measure_mono_null (fun _ h ↦ h.2) hcompl0
  have hsplit := measure_inter_add_sdiff B horb_cl.measurableSet (μ := ν)
  rwa [hdiff0, add_zero] at hsplit

private lemma eq_of_smulInvariant_probabilityMeasure_closed_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Γ L : Subgroup G} [DiscreteTopology Γ] [T2Space (G ⧸ Γ)]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (hL_cl : IsClosed (L : Set G)) {x : G ⧸ Γ} (horb_cl : IsClosed (MulAction.orbit L x))
    {ν₁ ν₂ : Measure (G ⧸ Γ)} (hprob₁ : IsProbabilityMeasure ν₁)
    (hinv₁ : SMulInvariantMeasure L (G ⧸ Γ) ν₁) (hcompl₁ : ν₁ (MulAction.orbit L x)ᶜ = 0)
    (hprob₂ : IsProbabilityMeasure ν₂) (hinv₂ : SMulInvariantMeasure L (G ⧸ Γ) ν₂)
    (hcompl₂ : ν₂ (MulAction.orbit L x)ᶜ = 0) : ν₁ = ν₂ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨μ₁, _, _, hm₁⟩ :=
    exists_pullback_smulInvariant_closed_orbit hL_cl horb_cl hprob₁ hinv₁ hcompl₁
  obtain ⟨μ₂, _, _, hm₂⟩ :=
    exists_pullback_smulInvariant_closed_orbit hL_cl horb_cl hprob₂ hinv₂ hcompl₂
  have _ : LocallyCompactSpace L := hL_cl.locallyCompactSpace
  have _ : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology (orbitStabilizerSubgroup L Γ g) :=
    discreteTopology_orbitStabilizerSubgroup L Γ g
  let _ : MeasurableSpace (L ⧸ orbitStabilizerSubgroup L Γ g) := borel _
  have _ : BorelSpace (L ⧸ orbitStabilizerSubgroup L Γ g) := ⟨rfl⟩
  rw [← hm₁, ← hm₂, (eq_of_smulInvariant_probabilityMeasure_quotient : μ₁ = μ₂)]

/-- **Ratner's Individual One-Parameter Unipotent Equidistribution Theorem** (Marina Ratner,
*Raghunathan's topological conjecture and distributions of unipotent flows*, Duke Math. J. **63**
(1991), no. 1, 235–280, Theorem B; DOI `10.1215/S0012-7094-91-06311-8`), deduced from
`PaperLib.Dynamics.shah_unipotentProductEquidistribution` (Nimish A. Shah, *Limit distributions of
polynomial trajectories on homogeneous spaces*, Duke Math. J. **75** (1994), no. 3, 711–732,
Section 1; DOI `10.1215/S0012-7094-94-07521-2`).

Let `G` be a connected, finite-dimensional, smooth, boundaryless, Hausdorff, second-countable real
Lie group, `Γ ≤ G` a finite-covolume measure lattice with respect to a regular left Haar measure
`μ`, and `φ : Multiplicative ℝ →* G` a continuous $\mathrm{Ad}$-unipotent one-parameter subgroup.
Then for every `x : G ⧸ Γ`, there exist a closed connected subgroup `L ≥ φ.range` and a unique
`L`-invariant Borel probability measure `ν` on `G ⧸ Γ` supported on `L • x = closure (φ.range • x)`
such that `ν` is `φ.range`-ergodic and the Birkhoff averages
`T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (φ (Multiplicative.ofAdd t) • x)` converge to `∫ y, ψ y ∂ν` as
`T → +∞` for every bounded continuous observable `ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ`. -/
@[megatheorem_corollary]
theorem ratner_unipotentEquidistribution.{uE, uH, uG}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type uG} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [ConnectedSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ) [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (φ : Multiplicative ℝ →* G) (hφ_cont : Continuous φ)
    (hφ_unip : ∀ t : Multiplicative ℝ, IsAdUnipotent I (φ t)) (x : G ⧸ Γ) :
    ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
      φ.range ≤ L ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
      closure (MulAction.orbit φ.range x) = MulAction.orbit L x ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
      ErgodicSMul φ.range (G ⧸ Γ) ν ∧ ν (MulAction.orbit L x)ᶜ = 0 ∧
      ν.support = MulAction.orbit L x ∧
      (∀ ν' : Measure (G ⧸ Γ), IsProbabilityMeasure ν' → SMulInvariantMeasure L (G ⧸ Γ) ν' →
        ν' (MulAction.orbit L x)ᶜ = 0 → ν' = ν) ∧
      ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
        Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (φ (Multiplicative.ofAdd t) • x))
          atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have _ : Countable Γ := hΓ.countable
  have _ : IsClosed (Γ : Set G) := hΓ.isClosed
  have _ : DiscreteTopology Γ := hΓ.discreteTopology
  have _ : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
  let φ' : Fin 1 → (Multiplicative ℝ →* G) := fun _ ↦ φ
  have hU_eq : Subgroup.closure (⋃ i : Fin 1, ((φ' i).range : Set G)) = φ.range := by
    refine le_antisymm ((Subgroup.closure_le φ.range).mpr ?_) ?_
    · rintro g hg
      obtain ⟨_, ⟨_, rfl⟩, hgi⟩ := hg
      exact hgi
    · intro g hg
      exact Subgroup.subset_closure (mem_iUnion.mpr ⟨0, hg⟩)
  obtain ⟨L, ν, hL_cl, hL_conn, hcl', hprob, hinv, herg', hequid'⟩ :=
    PaperLib.Dynamics.shah_unipotentProductEquidistribution (I := I) hΓ (k := 1) φ'
      (fun _ ↦ hφ_cont) (fun _ ↦ hφ_unip) x
  have hcl : closure (MulAction.orbit φ.range x) = MulAction.orbit L x := hU_eq ▸ hcl'
  have herg : ErgodicSMul φ.range (G ⧸ Γ) ν := hU_eq ▸ herg'
  have horb_cl : IsClosed (MulAction.orbit L x) := hcl ▸ isClosed_closure
  have hφ_le : φ.range ≤ L :=
    range_le_of_orbit_subset_of_isClosed hL_cl hφ_cont (hcl ▸ subset_closure)
  have hequid : ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (φ (Multiplicative.ofAdd t) • x))
        atTop (𝓝 (∫ y, ψ y ∂ν)) := fun ψ ↦ by
    have hev : (fun T : ℝ ↦ T⁻¹ ^ 1 *
        ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T),
          ψ ((List.ofFn fun i : Fin 1 ↦ φ' i (Multiplicative.ofAdd (t i))).prod • x)) =ᶠ[atTop]
        fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (φ (Multiplicative.ofAdd t) • x) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have harg : ∀ t : Fin 1 → ℝ,
          ψ ((List.ofFn fun i : Fin 1 ↦ φ' i (Multiplicative.ofAdd (t i))).prod • x) =
            ψ (φ (Multiplicative.ofAdd (t 0)) • x) := fun t ↦ by
        simp [φ']
      simp only [pow_one, harg]
      rw [setIntegral_pi_fin1_eq_intervalIntegral (fun s ↦ ψ (φ (Multiplicative.ofAdd s) • x)) hT]
    exact (hequid' ψ).congr' hev
  have hcompl : ν (MulAction.orbit L x)ᶜ = 0 :=
    measure_compl_orbit_eq_zero_of_oneParam_equidistribution hcl hprob hequid
  have hsupp : ν.support = MulAction.orbit L x :=
    PaperLib.Dynamics.support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero horb_cl hprob hinv
      hcompl
  have huniq : ∀ ν' : Measure (G ⧸ Γ), IsProbabilityMeasure ν' →
      SMulInvariantMeasure L (G ⧸ Γ) ν' → ν' (MulAction.orbit L x)ᶜ = 0 → ν' = ν :=
    fun ν' hprob' hinv' hcompl' ↦
      eq_of_smulInvariant_probabilityMeasure_closed_orbit hL_cl horb_cl hprob' hinv' hcompl'
        hprob hinv hcompl
  exact ⟨L, ν, hφ_le, hL_cl, hL_conn, hcl, hprob, hinv, herg, hcompl, hsupp, huniq, hequid⟩

/-- **Dani–Margulis / Kleinbock–Margulis Quantitative Polynomial Non-Divergence Theorem**
(Dani–Margulis 1993, *Adv. Soviet Math.* 16, 91–137; Kleinbock–Margulis 1998, Thm. 5.2). -/
theorem daniMargulis_nonDivergence {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (a b : ℝ), a < b → ∀ ρ ∈ Ioc (0 : ℝ) 1,
        ∀ h : ℝ → SL(n, ℝ), IsPolynomialSLMap d h →
          (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n - 1 →
            ∀ v : Fin ℓ → (Fin n → ℤ), IsPrimitiveIntFrame v →
              ρ ≤ sSup ((fun t : ℝ ↦
                ‖slExteriorAction ℓ (h t) (intFrameWedge v)‖) '' Icc a b)) →
          ∀ ε ∈ Ioc (0 : ℝ) ρ,
            volume.real {t : ℝ | t ∈ Icc a b ∧
              cosetMinkowskiSystole (QuotientGroup.mk (h t)) < ε} ≤ C * (ε / ρ) ^ α * (b - a) :=
  by
  obtain ⟨C, α, hC, hα, hmain⟩ := daniMargulis_nonDivergence_core hn hd
  refine ⟨C, α, hC, hα, fun a b hab ρ hρ h hh hsup ε hε ↦ hmain a b hab ρ hρ h hh ?_ ε hε⟩
  intro ℓ hℓ1 hℓn v hv
  have heq : (fun t : ℝ ↦ ‖slFrameWedge (h t) v‖) =
      fun t : ℝ ↦ ‖slExteriorAction ℓ (h t) (intFrameWedge v)‖ := funext fun t ↦ by
    rw [slExteriorAction_def, LinearMap.coe_toContinuousLinearMap', intFrameWedge_def,
      exteriorPower.map_apply_ιMulti, slFrameWedge_def]
    rfl
  rw [heq]
  exact hsup ℓ hℓ1 hℓn v hv

private theorem borel_zariskiDensity_of_top_eq {N : ℕ}
    [tℝ : TopologicalSpace (Matrix (Fin N) (Fin N) ℝ)]
    [tℂ : TopologicalSpace (Matrix (Fin N) (Fin N) ℂ)]
    [ContinuousMul (Matrix (Fin N) (Fin N) ℝ)]
    (htℝ : tℝ = Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℝ)
    (htℂ : tℂ = Matrix.linftyOpTopologicalSpace (Fin N) (Fin N) ℂ)
    (G_alg : Subgroup (GL (Fin N) ℂ)) (G : Subgroup (GL (Fin N) ℝ))
    (hG : G = (Subgroup.connectedComponentOfOne (realPointsGL G_alg)).map
      (realPointsGL G_alg).subtype)
    (halg : IsRealAlgebraicGLSubgroup G_alg) (hconn : IsConnected (G_alg : Set (GL (Fin N) ℂ)))
    (hss : LieAlgebra.IsSemisimple ℝ (glSubgroupLieSubalgebra G))
    (hnc : ∀ K : Subgroup G, K.Normal → IsCompact (K : Set G) → (K : Set G).Finite)
    [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ) :
    IsZariskiDenseInGL ((fun γ : G ↦ realToComplexGL N γ.1) '' (Γ : Set _)) G_alg := by
  subst htℝ htℂ
  have hcoord_eq : ∀ g : GL (Fin N) ℂ, glCoord g = glCoordAux g := fun g ↦
    funext fun k ↦ by rcases k with p | ⟨⟩ <;> rw [glCoord_def, glCoordAux_def]
  have halg' : ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℂ,
      g ∈ G_alg ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P = 0 := by
    obtain ⟨ℱ, hℱ⟩ := halg
    exact ⟨ℱ, fun g ↦ by simpa only [hcoord_eq g] using hℱ g⟩
  have hres := borel_zariskiDensity_proof G_alg (realPointsGL G_alg) G rfl hG halg'
    hconn hss hnc hΓ
  refine ⟨hres.1, fun P hP g hg ↦ ?_⟩
  rw [hcoord_eq g]
  exact hres.2 P (fun s hs ↦ by rw [← hcoord_eq s]; exact hP s hs) g hg

/-- **Borel's Zariski Density Theorem** (Borel 1960, *Ann. of Math.* 72, 179–188). -/
theorem borel_zariskiDensity {N : ℕ} (G_alg : Subgroup (GL (Fin N) ℂ))
    (halg : IsRealAlgebraicGLSubgroup G_alg) (hconn : IsConnected (G_alg : Set (GL (Fin N) ℂ)))
    (hss : LieAlgebra.IsSemisimple ℝ
      (glSubgroupLieSubalgebra (realPointsIdentityComponent G_alg)))
    (hnc : ∀ K : Subgroup (realPointsIdentityComponent G_alg), K.Normal →
      IsCompact (K : Set (realPointsIdentityComponent G_alg)) →
      (K : Set (realPointsIdentityComponent G_alg)).Finite)
    [MeasurableSpace (realPointsIdentityComponent G_alg)]
    [BorelSpace (realPointsIdentityComponent G_alg)]
    {μ : Measure (realPointsIdentityComponent G_alg)} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup (realPointsIdentityComponent G_alg)} (hΓ : Γ.IsMeasureLattice μ) :
    IsZariskiDenseInGL
      ((fun γ : realPointsIdentityComponent G_alg ↦ realToComplexGL N γ.1) '' (Γ : Set _))
      G_alg :=
  borel_zariskiDensity_of_top_eq
    (Matrix.linftyOpTopologicalSpace_eq (Fin N) (Fin N) ℝ).symm
    (Matrix.linftyOpTopologicalSpace_eq (Fin N) (Fin N) ℂ).symm
    G_alg (realPointsIdentityComponent G_alg) rfl halg hconn hss hnc hΓ

end CompanionMegatheorems

/-! ### 3. Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/
section StandardAxiomsBaseAndSharpness

/-- **Standard Lean axioms Ratner base case**: `φ = 1` Birkhoff averages converge to `dirac x`.
-/
theorem tendsto_timeAverage_trivialOneParam {G : Type*} [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (x : G ⧸ Γ) (ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ) :
    Tendsto (fun T : ℝ ↦
      T⁻¹ * ∫ t in (0 : ℝ)..T, ψ ((1 : Multiplicative ℝ →* G) (Multiplicative.ofAdd t) • x))
      atTop (𝓝 (∫ y, ψ y ∂Measure.dirac x)) := by
  rw [integral_dirac' ψ x ψ.continuous.stronglyMeasurable]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [MonoidHom.one_apply, one_smul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- **Standard Lean axioms full Ratner base case**: for the trivial one-parameter subgroup `φ = 1`,
every conjunct of `Dynamics.ratner_unipotentEquidistribution` holds unconditionally with `L = ⊥`
and `ν = Measure.dirac x`. -/
theorem ratner_unipotentEquidistribution_trivialOneParam {G : Type*} [Group G]
    [TopologicalSpace G] [T1Space G] {Γ : Subgroup G} [T1Space (G ⧸ Γ)]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] (x : G ⧸ Γ) :
    ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
      (1 : Multiplicative ℝ →* G).range ≤ L ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
      closure (MulAction.orbit (1 : Multiplicative ℝ →* G).range x) = MulAction.orbit L x ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
      ErgodicSMul (1 : Multiplicative ℝ →* G).range (G ⧸ Γ) ν ∧
      ν (MulAction.orbit L x)ᶜ = 0 ∧ ν.support = MulAction.orbit L x ∧
      (∀ ν' : Measure (G ⧸ Γ), IsProbabilityMeasure ν' → SMulInvariantMeasure L (G ⧸ Γ) ν' →
        ν' (MulAction.orbit L x)ᶜ = 0 → ν' = ν) ∧
      ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
        Tendsto (fun T : ℝ ↦
          T⁻¹ * ∫ t in (0 : ℝ)..T, ψ ((1 : Multiplicative ℝ →* G) (Multiplicative.ofAdd t) • x))
          atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  have hrange : (1 : Multiplicative ℝ →* G).range = ⊥ := MonoidHom.range_one
  have horb_bot : MulAction.orbit (⊥ : Subgroup G) x = {x} := by
    ext y; simp [MulAction.mem_orbit_iff, eq_comm]
  have horb_one : MulAction.orbit (1 : Multiplicative ℝ →* G).range x = {x} := by
    rw [hrange, horb_bot]
  have hinv_bot : SMulInvariantMeasure (⊥ : Subgroup G) (G ⧸ Γ) (Measure.dirac x) := by
    refine ⟨fun g s _ ↦ ?_⟩
    have hg : (g : G) = 1 := Subgroup.mem_bot.mp g.2
    have hpre : ((g • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' s) = s := by
      ext y; change (g : G) • y ∈ s ↔ y ∈ s; rw [hg, one_smul]
    rw [hpre]
  have hinv_one :
      SMulInvariantMeasure (1 : Multiplicative ℝ →* G).range (G ⧸ Γ) (Measure.dirac x) := by
    refine ⟨fun g s _ ↦ ?_⟩
    have hg : (g : G) = 1 := Subgroup.mem_bot.mp (hrange ▸ g.2)
    have hpre : ((g • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' s) = s := by
      ext y; change (g : G) • y ∈ s ↔ y ∈ s; rw [hg, one_smul]
    rw [hpre]
  refine ⟨⊥, Measure.dirac x, hrange.le, ?_, ?_, ?_, inferInstance, hinv_bot, ?_, ?_, ?_, ?_,
    fun ψ ↦ tendsto_timeAverage_trivialOneParam x ψ⟩
  · simp
  · simpa using (isConnected_singleton : IsConnected ({(1 : G)} : Set G))
  · rw [horb_one, horb_bot, isClosed_singleton.closure_eq]
  · refine ⟨fun {s} hs _ ↦ ?_⟩
    rw [Filter.eventuallyEmptyOrUniv_iff']
    by_cases hx : x ∈ s
    · right; simp [hx]
    · left; rw [Filter.eventuallyEqSet_empty]; simp [hx]
  · rw [horb_bot, Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]; simp
  · rw [horb_bot]
    ext y
    simp only [Measure.mem_support_iff, mem_singleton_iff]
    constructor
    · intro hy; by_contra hne
      have hopen : IsOpen ({x}ᶜ : Set (G ⧸ Γ)) := isClosed_singleton.isOpen_compl
      have hzero : Measure.dirac x ({x}ᶜ : Set (G ⧸ Γ)) = 0 := by
        rw [Measure.dirac_apply' _ hopen.measurableSet]; simp
      exact hy <| Filter.eventually_smallSets.mpr ⟨{x}ᶜ, hopen.mem_nhds hne, fun t ht ↦
        not_lt.mpr ((measure_mono ht).trans hzero.le)⟩
    · rintro rfl hsmall
      obtain ⟨U, hU, hU0⟩ := Filter.eventually_smallSets.mp hsmall
      have h0 : Measure.dirac y U = 0 := le_antisymm (not_lt.mp (hU0 U Subset.rfl)) bot_le
      have h1 : (1 : ℝ≥0∞) ≤ 0 := by
        calc (1 : ℝ≥0∞) = Measure.dirac y {y} := by
              rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet]; simp
          _ ≤ Measure.dirac y U := measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU))
          _ = 0 := h0
      exact absurd h1 (by simp)
  · intro ν' hprob' _ hcompl'
    rw [horb_bot] at hcompl'
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ hs]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, Pi.one_apply]
      have hsc : ν' sᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) hcompl'
      have hadd := measure_add_measure_compl hs (μ := ν')
      rw [hsc, add_zero, hprob'.measure_univ] at hadd
      exact hadd
    · simp only [indicator_of_notMem hx]
      exact measure_mono_null
        (show s ⊆ ({x} : Set (G ⧸ Γ))ᶜ from fun y hy hyeq ↦ hx (mem_singleton_iff.mp hyeq ▸ hy))
        hcompl'

/-- **Standard Lean axioms Ratner sharpness counterexample**: dropping the `Ad`-unipotency
hypothesis allows the continuous geodesic flow `sl2GeodesicHom` on the finite-covolume quotient
`SL(2, ℝ) ⧸ SL(2, ℤ)` to escape to infinity so that no Borel probability measure satisfies the
Birkhoff equidistribution limit at `QuotientGroup.mk 1`. -/
theorem not_ratner_unipotentEquidistribution_of_geodesic_sl2 :
    ¬ ∃ ν : Measure (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2),
      IsProbabilityMeasure ν ∧
      ∀ ψ : BoundedContinuousFunction (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ℝ,
        Tendsto (fun T : ℝ ↦
          T⁻¹ * ∫ t in (0 : ℝ)..T,
            ψ (sl2GeodesicHom (Multiplicative.ofAdd t) • (QuotientGroup.mk 1)))
          atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  have _ : PolishSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  have _ : PolishSpace SL(2, ℝ) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.polishSpace
  have _ : SecondCountableTopology (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : BorelSpace (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) := CosetSpace.borelSpace
  rintro ⟨ν, hprob, hequid⟩
  let ψ : BoundedContinuousFunction (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨cosetMinkowskiSystole, continuous_cosetMinkowskiSystole 2⟩ (2 * Real.sqrt 2) fun x y ↦ by
        rw [Real.dist_eq]
        change |cosetMinkowskiSystole x - cosetMinkowskiSystole y| ≤ 2 * Real.sqrt 2
        have hx0 : 0 ≤ cosetMinkowskiSystole x := (cosetMinkowskiSystole_pos x).le
        have hy0 : 0 ≤ cosetMinkowskiSystole y := (cosetMinkowskiSystole_pos y).le
        have hx1 : cosetMinkowskiSystole x ≤ Real.sqrt 2 := by
          simpa using cosetMinkowskiSystole_le_sqrt x
        have hy1 : cosetMinkowskiSystole y ≤ Real.sqrt 2 := by
          simpa using cosetMinkowskiSystole_le_sqrt y
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hψ_pos : ∀ y, 0 < ψ y := fun y ↦ cosetMinkowskiSystole_pos y
  have hψ_le : ∀ t : ℝ,
      ψ (sl2GeodesicHom (Multiplicative.ofAdd t) • (QuotientGroup.mk 1)) ≤ Real.exp (-t) := by
    intro t
    have hsmul : sl2GeodesicHom (Multiplicative.ofAdd t) •
        (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) =
        QuotientGroup.mk (sl2Geodesic t) := by
      change QuotientGroup.mk (sl2GeodesicHom (Multiplicative.ofAdd t) * 1) = _
      rw [mul_one, sl2GeodesicHom_def, toAdd_ofAdd]
    change cosetMinkowskiSystole _ ≤ Real.exp (-t)
    rw [hsmul, cosetMinkowskiSystole_mk]
    let z₀ : Fin 2 → ℤ := ![0, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ((sl2Geodesic t).1.mulVec (fun k ↦ (z₀ k : ℝ)))
    have hv₀_mem : v₀ ∈ unimodularLatticeOfMatrix (sl2Geodesic t) :=
      mem_unimodularLatticeOfMatrix_iff.mpr ⟨z₀, rfl⟩
    have hv₀_0 : v₀.ofLp 0 = 0 := by
      change ((sl2Geodesic t).1.mulVec (fun k ↦ (z₀ k : ℝ))) 0 = 0
      simp [Matrix.mulVec, dotProduct, sl2Geodesic_apply, z₀]
    have hv₀_1 : v₀.ofLp 1 = Real.exp (-t) := by
      change ((sl2Geodesic t).1.mulVec (fun k ↦ (z₀ k : ℝ))) 1 = Real.exp (-t)
      simp [Matrix.mulVec, dotProduct, sl2Geodesic_apply, z₀]
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have h1 : v₀.ofLp 1 = 0 := by rw [h0]; rfl
      rw [hv₀_1] at h1; exact (Real.exp_pos (-t)).ne' h1
    have hv₀_norm : ‖v₀‖ = Real.exp (-t) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv₀_0, hv₀_1]
      simp [Real.sqrt_sq (Real.exp_pos (-t)).le]
    exact (minkowskiSystole_le_norm hv₀_mem hv₀_ne).trans hv₀_norm.le
  have hzero : Tendsto (fun T : ℝ ↦
      T⁻¹ * ∫ t in (0 : ℝ)..T,
        ψ (sl2GeodesicHom (Multiplicative.ofAdd t) • (QuotientGroup.mk 1))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine mul_nonneg (inv_nonneg.mpr hT.le) ?_
      exact intervalIntegral.integral_nonneg hT.le fun t _ ↦ (hψ_pos _).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hcont_lhs : Continuous fun t : ℝ ↦
          ψ (sl2GeodesicHom (Multiplicative.ofAdd t) • (QuotientGroup.mk 1)) := by
        have hact : (fun t : ℝ ↦ sl2GeodesicHom (Multiplicative.ofAdd t) •
            (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) =
            fun t : ℝ ↦ QuotientGroup.mk (sl2Geodesic t) := funext fun t ↦ by
          change QuotientGroup.mk (sl2GeodesicHom (Multiplicative.ofAdd t) * 1) = _
          rw [mul_one, sl2GeodesicHom_def, toAdd_ofAdd]
        exact ψ.continuous.comp
          (hact ▸ QuotientGroup.continuous_mk.comp continuous_sl2Geodesic)
      have hle_int : (∫ t in (0 : ℝ)..T,
          ψ (sl2GeodesicHom (Multiplicative.ofAdd t) • (QuotientGroup.mk 1))) ≤
          ∫ t in (0 : ℝ)..T, Real.exp (-t) :=
        intervalIntegral.integral_mono_on hT.le (hcont_lhs.intervalIntegrable 0 T)
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T) fun t _ ↦ hψ_le t
      have hexp_int : (∫ t in (0 : ℝ)..T, Real.exp (-t)) = 1 - Real.exp (-T) := by
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
            HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := fun t _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
            (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          convert h1.neg using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T)]
        simp; ring
      have hle1 : (∫ t in (0 : ℝ)..T,
          ψ (sl2GeodesicHom (Multiplicative.ofAdd t) • (QuotientGroup.mk 1))) ≤ 1 := by
        linarith [hle_int, hexp_int, Real.exp_pos (-T)]
      simpa using mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hT.le)
  have hint_zero : ∫ y, ψ y ∂ν = 0 := tendsto_nhds_unique (hequid ψ) hzero
  have hint_ae : (ψ : _ → ℝ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ (hψ_pos y).le)
      (ψ.integrable ν)).mp hint_zero
  have hnull : ν univ = 0 := by
    have hsub : (univ : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) ⊆ {y | ψ y ≠ 0} :=
      fun y _ ↦ (hψ_pos y).ne'
    exact measure_mono_null hsub hint_ae
  exact absurd (hnull.symm.trans hprob.measure_univ) (by norm_num)

/-- **standard Lean axioms Dani–Margulis base case**: constant maps with `ε ≤ sys(g)` have
empty cusp set. -/
theorem daniMargulis_nonDivergence_const {n : ℕ} (g : SL(n, ℝ)) (a b ε : ℝ)
    (hε : ε ≤ cosetMinkowskiSystole (QuotientGroup.mk g)) :
    IsPolynomialSLMap 1 (fun _ : ℝ ↦ g) ∧
      volume.real {t : ℝ | t ∈ Icc a b ∧ cosetMinkowskiSystole (QuotientGroup.mk g) < ε} = 0 := by
  refine ⟨isPolynomialSLMap_iff.mpr fun i j ↦ ⟨Polynomial.C (g.1 i j), by simp, fun _ ↦ by simp⟩,
    ?_⟩
  have h0 : {t : ℝ | t ∈ Icc a b ∧ cosetMinkowskiSystole (QuotientGroup.mk g) < ε} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_lt_of_ge hε h.2
  rw [h0, measureReal_empty]

/-- **standard Lean axioms Dani–Margulis sharpness witness**: dropping the `ρ` non-divergence
bound allows
a constant cusp trajectory whose cusp excursion set has full measure `b - a`. -/
theorem daniMargulis_nonDivergence_sharpness_cusp {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (hab : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SL(n, ℝ), IsPolynomialSLMap 1 (fun _ : ℝ ↦ g) ∧
      volume.real {t : ℝ | t ∈ Icc a b ∧ cosetMinkowskiSystole (QuotientGroup.mk g) < ε} =
        b - a := by
  let s : ℝ := Real.log (2 / ε)
  have hlt : cosetMinkowskiSystole (QuotientGroup.mk (diagonalEscapeFlow n s)) < ε :=
    (cosetMinkowskiSystole_diagonalEscapeFlow_le hn s).trans_lt <| by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      linarith
  refine ⟨diagonalEscapeFlow n s,
    isPolynomialSLMap_iff.mpr fun i j ↦
      ⟨Polynomial.C ((diagonalEscapeFlow n s).1 i j), by simp, fun _ ↦ by simp⟩, ?_⟩
  have hset : {t : ℝ | t ∈ Icc a b ∧
      cosetMinkowskiSystole (QuotientGroup.mk (diagonalEscapeFlow n s)) < ε} = Icc a b :=
    ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hlt⟩⟩
  rw [hset, Real.volume_real_Icc_of_le hab]

/-- **Under standard Lean axioms, algebraic-subgroup base case**: `SL(N, ℂ)` is a real algebraic
subgroup. -/
theorem isRealAlgebraicGLSubgroup_slComplex (N : ℕ) :
    IsRealAlgebraicGLSubgroup (slComplexGLSubgroup N) := by
  rw [isRealAlgebraicGLSubgroup_iff]; refine ⟨{MvPolynomial.X (Sum.inr ()) - 1}, fun g ↦ ?_⟩
  simp only [mem_slComplexGLSubgroup_iff, mem_singleton_iff, forall_eq, ← MvPolynomial.coe_eval₂Hom,
    map_sub, MvPolynomial.eval₂Hom_X', map_one, glCoord_inr]
  have hmul : (g : Matrix (Fin N) (Fin N) ℂ).det *
      ((g⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]
  exact ⟨fun h ↦ by rw [h, one_mul] at hmul; rw [hmul, sub_self],
    fun h ↦ by rw [sub_eq_zero.mp h, mul_one] at hmul; exact hmul⟩

/-- **standard Lean axioms Borel base case**: every subgroup is Zariski-dense in itself. -/
theorem isZariskiDenseInGL_self {N : ℕ} (G : Subgroup (GL (Fin N) ℂ)) :
    IsZariskiDenseInGL (G : Set (GL (Fin N) ℂ)) G :=
  ⟨Subset.rfl, fun _ hP g hg ↦ hP g hg⟩

/-- **standard Lean axioms Borel sharpness witness**: `{1}` is not Zariski-dense in `SL(N, ℂ)`
(`N ≥ 2`). -/
theorem not_isZariskiDenseInGL_bot_slComplex {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsZariskiDenseInGL ({(1 : GL (Fin N) ℂ)} : Set (GL (Fin N) ℂ)) (slComplexGLSubgroup N) := by
  intro hzar
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let g₁ : GL (Fin N) ℂ := (Matrix.SpecialLinearGroup.transvection h01 (1 : ℂ)).toGL
  have hvan := (isZariskiDenseInGL_iff.mp hzar).2 (MvPolynomial.X (Sum.inl (i₀, i₁)))
    (by rintro _ rfl; simp [h01]) g₁
    (mem_slComplexGLSubgroup_iff.mpr (Matrix.SpecialLinearGroup.transvection h01 (1 : ℂ)).2)
  have hval : (g₁ : Matrix (Fin N) (Fin N) ℂ) i₀ i₁ = 1 := by
    simp [g₁, Matrix.SpecialLinearGroup.transvection_coe, h01]
  simp [hval] at hvan

/-- **standard Lean axioms Benoist–Quint base case**: `⊤ ≤ G` is always adjoint Zariski-dense.
-/
theorem isAdZariskiDense_top {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I 1 G] : IsAdZariskiDense I (⊤ : Subgroup G) :=
  fun _ _ _ hP g ↦ hP g (Subgroup.mem_top g)

section GLAdSharpness
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **standard Lean axioms Benoist–Quint sharpness witness**: `⊥ ≤ GL (Fin 2) ℝ` is not
`Ad`-Zariski-dense. -/
theorem not_isAdZariskiDense_bot_gl2 :
    ¬ IsAdZariskiDense 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (⊥ : Subgroup (GL (Fin 2) ℝ)) := by
  intro hzar
  let IGL := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
  let b := Module.finBasis ℝ (GroupLieAlgebra IGL (GL (Fin 2) ℝ))
  let g : GL (Fin 2) ℝ := (sl2Geodesic 1).toGL
  have hne_id : TauCeti.Lie.adjointContinuousLinearMap (I := IGL) g ≠
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IGL (GL (Fin 2) ℝ)) := by
    intro hid
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    let X' : GroupLieAlgebra IGL (GL (Fin 2) ℝ) := X
    have hX : TauCeti.Lie.tangentAd (I := IGL) g X' = X' := by
      rw [TauCeti.Lie.tangentAd_apply, hid]; rfl
    have hconj := (TauCeti.Lie.tangentAd_units (R := Matrix (Fin 2) (Fin 2) ℝ) g X).symm.trans hX
    have hg_inv : ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = (sl2Geodesic (-1)).1 := by
      rw [show g⁻¹ = (sl2Geodesic (-1)).toGL by rw [← sl2Geodesic_inv, map_inv]]; rfl
    have h01 := congrFun (congrFun hconj 0) 1
    rw [show (g : Matrix (Fin 2) (Fin 2) ℝ) = (sl2Geodesic 1).1 from rfl, hg_inv] at h01
    simp only [X, X', Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, sl2Geodesic_apply,
      Matrix.single_apply, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one, neg_neg] at h01
    rw [← Real.exp_add] at h01
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 + 1)]
  have hmat_ne : LinearMap.toMatrix b b
      (TauCeti.Lie.adjointContinuousLinearMap (I := IGL) g).toLinearMap ≠ 1 := fun hm ↦ hne_id <|
    ContinuousLinearMap.coe_injective ((LinearMap.toMatrix b b).injective
      (hm.trans (LinearMap.toMatrix_id (v₁ := b)).symm))
  obtain ⟨i, j, hij⟩ : ∃ i j, LinearMap.toMatrix b b
      (TauCeti.Lie.adjointContinuousLinearMap (I := IGL) g).toLinearMap i j ≠
      (1 : Matrix _ _ ℝ) i j := by by_contra! hall; exact hmat_ne (Matrix.ext hall)
  let P : MvPolynomial _ ℝ := MvPolynomial.X (i, j) - MvPolynomial.C ((1 : Matrix _ _ ℝ) i j)
  have hP0 := (isAdZariskiDense_iff IGL).mp hzar _ b P (fun h hh ↦ by
    rw [Subgroup.mem_bot.mp hh, TauCeti.Lie.adjointContinuousLinearMap_one]; simp [P]) g
  exact hij (by simpa [P, sub_eq_zero] using hP0)
end GLAdSharpness
end StandardAxiomsBaseAndSharpness

/-! ### 4. standard Lean axioms `SL(n, ℝ)` semisimple Lie algebra and compact-normal finiteness
helpers -/
private lemma secondCountable_sl_aux (n : ℕ) : SecondCountableTopology SL(n, ℝ) :=
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  (⟨rfl⟩ : Topology.IsInducing (fun g : SL(n, ℝ) ↦ g.1)).secondCountableTopology

private lemma locallyCompact_sl_aux (n : ℕ) : LocallyCompactSpace SL(n, ℝ) :=
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := Pi.locallyCompactSpace_of_finite
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

section SLSimpleAndNormalHelpers
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem isSemisimple_glSubgroupLieSubalgebra_sl (n : ℕ) :
    LieAlgebra.IsSemisimple ℝ (glSubgroupLieSubalgebra (slToGLRange n)) := by
  let eGL := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)
  let eSL : glSubgroupLieSubalgebra (slToGLRange n) ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin n) ℝ :=
    { toFun := fun X ↦ ⟨eGL X.1,
        (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl
          (eGL X.1)).mp (by rw [eGL.symm_apply_apply, ← slToGLRange_def]; exact X.2)⟩
      invFun := fun A ↦ ⟨eGL.symm A.1, by
        rw [glSubgroupLieSubalgebra, slToGLRange_def]
        exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl
          A.1).mpr A.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add eGL _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eGL _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext (eGL.map_lie _ _)
      left_inv := fun X ↦ Subtype.ext (eGL.symm_apply_apply X.1)
      right_inv := fun A ↦ Subtype.ext (eGL.apply_symm_apply A.1) }
  have _ : LieAlgebra.IsKilling ℝ (glSubgroupLieSubalgebra (slToGLRange n)) := eSL.symm.isKilling
  have _ : Module.Finite ℝ (glSubgroupLieSubalgebra (slToGLRange n)) :=
    Module.Finite.equiv eSL.toLinearEquiv.symm
  infer_instance
end SLSimpleAndNormalHelpers

section SLCompactNormal

private theorem finite_of_normal_isCompact_sl {n : ℕ} (hn : 2 ≤ n)
    (KSL : Subgroup SL(n, ℝ)) (hKSL_norm : KSL.Normal)
    (hKSL_comp : IsCompact (KSL : Set SL(n, ℝ))) : (KSL : Set SL(n, ℝ)).Finite := by
  have hdiag (g : SL(n, ℝ)) (hg : g ∈ KSL) (i j : Fin n) (hij : i ≠ j) : g.1 i j = 0 := by
    by_contra hne
    obtain ⟨M, hM⟩ := (hKSL_comp.image (f := fun h : SL(n, ℝ) ↦ |h.1 i j|)
      (((continuous_apply_apply i j).comp
        (continuous_subtype_val : Continuous fun h : SL(n, ℝ) ↦ h.1)).abs)).bddAbove
    let t : ℝ := max 1 ((|M| + 1) / |g.1 i j| + 1)
    have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    let f : Fin n → ℝ := fun k ↦ if k = i then t else if k = j then t⁻¹ else 1
    have hprod_f : ∏ k : Fin n, f k = 1 := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.prod_eq_one fun k hk ↦ by
          simp [f, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]]
      simp [f, hij.symm, mul_inv_cancel₀ ht0.ne']
    let d : SL(n, ℝ) := ⟨Matrix.diagonal f, by rw [Matrix.det_diagonal]; exact hprod_f⟩
    have hd_inv : d⁻¹.1 = Matrix.diagonal (fun k ↦ (f k)⁻¹) := by
      have hmul : d.1 * Matrix.diagonal (fun k ↦ (f k)⁻¹) = 1 := by
        change Matrix.diagonal f * Matrix.diagonal (fun k ↦ (f k)⁻¹) = 1
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one; simp only [f]; split_ifs <;> simp [ht0.ne']
      calc d⁻¹.1 = (d⁻¹.1 * d.1) * Matrix.diagonal (fun k ↦ (f k)⁻¹) := by
              rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
        _ = Matrix.diagonal (fun k ↦ (f k)⁻¹) := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    have hle : |(d * g * d⁻¹).1 i j| ≤ M := hM ⟨d * g * d⁻¹, hKSL_norm.conj_mem g hg d, rfl⟩
    have hval : (d * g * d⁻¹).1 i j = t ^ 2 * g.1 i j := by
      change (Matrix.diagonal f * g.1 * d⁻¹.1) i j = _
      rw [hd_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [f, hij.symm, pow_two]; ring
    rw [hval, abs_mul, abs_pow, abs_of_pos ht0] at hle
    have hge : t * |g.1 i j| ≤ t ^ 2 * |g.1 i j| := by
      rw [sq, mul_assoc]; exact le_mul_of_one_le_left (by positivity) ht1
    have hgt : |M| + 1 < t * |g.1 i j| := by
      have h1 := mul_le_mul_of_nonneg_right
        (le_max_right 1 ((|M| + 1) / |g.1 i j| + 1)) (abs_nonneg (g.1 i j))
      rw [add_mul, div_mul_cancel₀ _ (abs_ne_zero.mpr hne), one_mul] at h1
      linarith [abs_pos.mpr hne]
    linarith [le_abs_self M]
  have hscalar (g : SL(n, ℝ)) (hg : g ∈ KSL) (i j : Fin n) : g.1 i i = g.1 j j := by
    by_cases hij : i = j
    · rw [hij]
    · let u := Matrix.SpecialLinearGroup.transvection hij (1 : ℝ)
      let u' := Matrix.SpecialLinearGroup.transvection hij (-1 : ℝ)
      have hu_inv : u⁻¹ = u' := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
        change (1 + Matrix.single i j (1 : ℝ)) * (1 + Matrix.single i j (-1 : ℝ)) = 1
        rw [add_mul, mul_add, mul_add, one_mul, mul_one,
          Matrix.single_mul_single_of_ne (h := Ne.symm hij), add_zero, add_assoc]
        ext a b; simp [Matrix.single_apply]; split_ifs <;> ring
      have h0 := hdiag (u * g * u⁻¹) (hKSL_norm.conj_mem g hg u) i j hij; rw [hu_inv] at h0
      have h1 : (Matrix.single i j (1 : ℝ) * g.1) i j = g.1 j j := by
        rw [Matrix.mul_apply]; simp [Matrix.single_apply]
      have h2 : (g.1 * Matrix.single i j (-1 : ℝ)) i j = -g.1 i i := by
        rw [Matrix.mul_apply]; simp [Matrix.single_apply]
      have h3 : (Matrix.single i j (1 : ℝ) * g.1 * Matrix.single i j (-1 : ℝ)) i j = 0 := by
        rw [Matrix.mul_apply]
        simp [Matrix.single_apply, Matrix.mul_apply, hdiag g hg j i (Ne.symm hij)]
      change ((1 + Matrix.single i j (1 : ℝ)) * g.1 *
        (1 + Matrix.single i j (-1 : ℝ))) i j = 0 at h0
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.add_apply, h1, h2, h3,
        hdiag g hg i j hij] at h0
      linarith
  have hsub : (KSL : Set SL(n, ℝ)) ⊆
      Subtype.val ⁻¹' ({(1 : Matrix (Fin n) (Fin n) ℝ), -1} : Set _) := fun g hg ↦ by
    let i₀ : Fin n := ⟨0, by omega⟩; let c : ℝ := g.1 i₀ i₀
    have hg_eq : g.1 = c • (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [c, hscalar g hg i i₀]
      · simp [hij, hdiag g hg i j hij]
    have hc_pow : c ^ n = 1 := by
      have hd := g.2; rwa [hg_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
    have habs : |c| = 1 := pow_left_inj₀ (abs_nonneg c) zero_le_one (by omega : n ≠ 0) |>.mp <| by
      rw [← abs_pow, hc_pow, abs_one, one_pow]
    rcases (abs_eq zero_le_one).mp habs with hc1 | hcm1
    · exact Or.inl (by simpa [hc1] using hg_eq)
    · exact Or.inr (by simpa [hcm1] using hg_eq)
  exact ((Set.toFinite ({(1 : Matrix (Fin n) (Fin n) ℝ), -1} : Set _)).preimage
    Subtype.val_injective.injOn).subset hsub
end SLCompactNormal

/-! ### 5. Non-degenerate joint-hypothesis witness (under standard Lean axioms) -/
private theorem ratner_unipotentEquidistribution_jointHyps_sl2 :
    ConnectedSpace SL(2, ℝ) ∧ SecondCountableTopology SL(2, ℝ) ∧
    (∃ μ : Measure SL(2, ℝ),
      μ.IsHaarMeasure ∧ μ.Regular ∧ (specialLinearIntSubgroup 2).IsMeasureLattice μ) ∧
    Continuous sl2UpperHorocycleHom ∧
    (∀ t : Multiplicative ℝ,
      IsAdUnipotent 𝓘(ℝ, slLieModel 2) (sl2UpperHorocycleHom t)) ∧
    sl2UpperHorocycleHom ≠ 1 ∧
    Nontrivial (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) := by
  refine ⟨connectedSpace_specialLinearGroup 2, secondCountable_sl_aux 2,
    (pglIntSubgroup_and_specialLinearIntSubgroup_lattice (n := 2) (by omega)).2.2.2, ?_, ?_, ?_, ?_⟩
  · exact (show (sl2UpperHorocycleHom : Multiplicative ℝ → SL(2, ℝ)) =
      sl2UpperHorocycle ∘ Multiplicative.toAdd from funext sl2UpperHorocycleHom_def) ▸
      continuous_sl2UpperHorocycle.comp (continuous_id : Continuous (Multiplicative.toAdd : _ → ℝ))
  · intro t
    refine isAdUnipotent_sl_of_isNilpotent_sub_one ⟨2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2UpperHorocycleHom_def, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  · intro h1
    have h01 := congrFun (congrFun (congrArg Subtype.val
      (DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 : ℝ)))) 0) 1
    simp [sl2UpperHorocycleHom_def] at h01
  · refine ⟨⟨QuotientGroup.mk 1, QuotientGroup.mk (sl2UpperHorocycle (2⁻¹ : ℝ)), fun heq ↦ ?_⟩⟩
    have hmem : (1 : SL(2, ℝ))⁻¹ * sl2UpperHorocycle (2⁻¹ : ℝ) ∈ specialLinearIntSubgroup 2 :=
      QuotientGroup.eq.mp heq
    rw [inv_one, one_mul] at hmem
    obtain ⟨γ, hγ⟩ := (mem_specialLinearIntSubgroup_iff _).mp hmem
    have hval : ((γ.1 0 1 : ℤ) : ℝ) = 2⁻¹ := by
      have h01 := congrFun (congrFun (congrArg Subtype.val hγ) 0) 1
      simpa using h01
    have hmul : (2 : ℤ) * γ.1 0 1 = 1 := by
      exact_mod_cast (by push_cast; linarith : (((2 : ℤ) * γ.1 0 1 : ℤ) : ℝ) = 1)
    omega

end Dynamics
