/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CausalGeometry
public import PaperLib.Geometry.Lorentzian.CotangentLightCone
public import PaperLib.Geometry.Lorentzian.TimeSeparation
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Bicharacteristic Flow, Flowouts, Null Cut Function, and Scattering Relations

This module develops the cotangent-bundle bicharacteristic flow, directional flowouts, covector
null geodesics, the Lorentzian null cut function, and the three-to-one lightlike scattering
relation on a smooth manifold `(X, g)` equipped with a nondegenerate metric `g` and time
orientation `τ`:

* **Bicharacteristic vector field and flow**: defines `bicharacteristicVectorField g` as the
  Hamiltonian vector field of `g.cotangentPrincipalSymbol` for the canonical cotangent symplectic
  form, proves smoothness (`C^∞` and `C^1`), defines the maximal existence interval
  `bicharacteristicFlowInterval g z` and flow `bicharacteristicFlow g z s`, and proves
  conservation of the principal symbol along every maximal bicharacteristic curve.
* **Bicharacteristic flowouts**: defines the full flowout `bicharacteristicFlowout g K` and the
  time-oriented future and past flowouts `futureFlowout τ K` and `pastFlowout τ K` (along with
  pointwise specializations `bicharacteristicFlowoutPt`, `futureFlowoutPt`, `pastFlowoutPt`),
  proving inclusion, time-reversal duality, monotonicity, empty/union laws, and reflexivity.
* **Covector geodesics and the null cut function**: lifts the maximal pseudo-Riemannian geodesic
  with initial velocity `g.sharp z.proj z.2` to `covectorGeodesic`, its maximal forward existence
  time `covectorGeodesicMaxTime`, the future and past null cut functions `nullCutFunction`,
  `pastNullCutFunction`, and `covectorPastCutTime`, and establishes geodesic completeness criteria
  and comparison inequalities.
* **Three-to-one scattering relation**: defines `IsThreeToOneScatteringRelation τ Ω R` encoding
  the geometric intersection condition (R1) and the causal lightlike three-wave interaction
  condition (R2), together with unfolding and accessor lemmas.

All results are proved under standard Lean axioms.

## Main declarations

* `Lorentzian.bicharacteristicVectorField`, `Lorentzian.bicharacteristicFlowInterval`,
  `Lorentzian.bicharacteristicFlow`, `Lorentzian.cotangentPrincipalSymbol_bicharacteristicFlow`
* `Lorentzian.bicharacteristicFlowout`, `Lorentzian.bicharacteristicFlowoutPt`,
  `Lorentzian.futureFlowout`, `Lorentzian.pastFlowout`,
  `Lorentzian.futureFlowoutPt`, `Lorentzian.pastFlowoutPt`
* `Lorentzian.covectorGeodesicInterval`, `Lorentzian.covectorGeodesic`,
  `Lorentzian.covectorGeodesicVelocityCovector`, `Lorentzian.covectorGeodesicMaxTime`,
  `Lorentzian.nullCutFunction`, `Lorentzian.pastNullCutFunction`, `Lorentzian.covectorPastCutTime`
* `Lorentzian.IsThreeToOneScatteringRelation`
-/

public section

noncomputable section

namespace Lorentzian

open Bundle Filter Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Topology

/-! ### 1. Cotangent Hamiltonian Vector Field and Bicharacteristic Flow -/

section BicharacteristicFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **bicharacteristic vector field** of a smooth nondegenerate metric `g`, defined as the
Hamiltonian vector field of `g.cotangentPrincipalSymbol` with respect to the canonical cotangent
symplectic form `TauCeti.CotangentBundle.symplecticForm`. -/
def bicharacteristicVectorField (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    (z : CotangentBundle I X) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z :=
  (TauCeti.CotangentBundle.symplecticForm (I := I) (M := X)).hamiltonianVectorField
    g.cotangentPrincipalSymbol

/-- Unfolding lemma for `Lorentzian.bicharacteristicVectorField`. -/
theorem bicharacteristicVectorField_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    bicharacteristicVectorField g =
      (TauCeti.CotangentBundle.symplecticForm (I := I) (M := X)).hamiltonianVectorField
        g.cotangentPrincipalSymbol := by
  rfl

/-- Pointwise evaluation of `Lorentzian.bicharacteristicVectorField`. -/
@[simp]
theorem bicharacteristicVectorField_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    bicharacteristicVectorField g z =
      (TauCeti.CotangentBundle.symplecticForm (I := I) (M := X)).hamiltonianVectorField
        g.cotangentPrincipalSymbol z := by
  rfl

/-- `bicharacteristicVectorField g` is a Hamiltonian vector field of `g.cotangentPrincipalSymbol`
for the canonical cotangent symplectic form. -/
theorem isHamiltonianVectorField_bicharacteristicVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    (TauCeti.CotangentBundle.symplecticForm (I := I) (M := X)).IsHamiltonianVectorField
      g.cotangentPrincipalSymbol (bicharacteristicVectorField g) :=
  (TauCeti.CotangentBundle.isSymplectic_symplecticForm
    (I := I) (M := X)).isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField
    g.cotangentPrincipalSymbol

/-- The bicharacteristic vector field of a smooth nondegenerate metric is `C^∞`. -/
theorem contMDiff_bicharacteristicVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent ∞
      (T% (bicharacteristicVectorField g)) :=
  (TauCeti.CotangentBundle.isSymplectic_symplecticForm
    (I := I) (M := X)).isNondegenerate.contMDiff_hamiltonianVectorField
    le_rfl (by simpa using g.contMDiff_cotangentPrincipalSymbol)

/-- The bicharacteristic vector field of a smooth nondegenerate metric is `C^1`. -/
theorem contMDiff_one_bicharacteristicVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent 1
      (fun z : CotangentBundle I X ↦
        (⟨z, bicharacteristicVectorField g z⟩ :
          TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I X))) :=
  (contMDiff_bicharacteristicVectorField g).of_le (by simp)

/-- The maximal existence interval of the bicharacteristic curve starting at `z : T* X`. -/
def bicharacteristicFlowInterval (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : Set ℝ :=
  maximalIntegralCurveInterval (bicharacteristicVectorField g) z

/-- Unfolding lemma for `Lorentzian.bicharacteristicFlowInterval`. -/
theorem bicharacteristicFlowInterval_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    bicharacteristicFlowInterval g =
      maximalIntegralCurveInterval (bicharacteristicVectorField g) := by
  rfl

/-- Pointwise evaluation of `Lorentzian.bicharacteristicFlowInterval`. -/
theorem bicharacteristicFlowInterval_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    bicharacteristicFlowInterval g z =
      maximalIntegralCurveInterval (bicharacteristicVectorField g) z := by
  rfl

/-- The **bicharacteristic flow** `s ↦ Φ_s(z)` on `T* X`, defined as the maximal integral curve of
`bicharacteristicVectorField g` starting at `z` (taking the value `z` outside
`bicharacteristicFlowInterval g z`). -/
def bicharacteristicFlow (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) (s : ℝ) : CotangentBundle I X :=
  maximalIntegralCurve (bicharacteristicVectorField g) z s

/-- Unfolding lemma for `Lorentzian.bicharacteristicFlow`. -/
theorem bicharacteristicFlow_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    bicharacteristicFlow g = maximalIntegralCurve (bicharacteristicVectorField g) := by
  rfl

/-- Pointwise evaluation of `Lorentzian.bicharacteristicFlow`. -/
theorem bicharacteristicFlow_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) (s : ℝ) :
    bicharacteristicFlow g z s =
      maximalIntegralCurve (bicharacteristicVectorField g) z s := by
  rfl

/-- At parameter `s = 0`, the bicharacteristic flow evaluates to the initial covector `z`. -/
@[simp]
theorem bicharacteristicFlow_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    bicharacteristicFlow g z 0 = z :=
  maximalIntegralCurve_zero

/-- Outside the maximal existence interval, `bicharacteristicFlow` evaluates to `z`. -/
theorem bicharacteristicFlow_eq_of_not_mem
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {z : CotangentBundle I X} {s : ℝ}
    (hs : s ∉ bicharacteristicFlowInterval g z) :
    bicharacteristicFlow g z s = z :=
  maximalIntegralCurve_eq_of_not_mem hs

/-- If any time belongs to `bicharacteristicFlowInterval g z`, then `0` does as well. -/
theorem zero_mem_bicharacteristicFlowInterval_of_mem
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {z : CotangentBundle I X} {s : ℝ}
    (hs : s ∈ bicharacteristicFlowInterval g z) :
    (0 : ℝ) ∈ bicharacteristicFlowInterval g z :=
  zero_mem_maximalIntegralCurveInterval_of_mem hs

/-- On a boundaryless manifold, `0` always lies in `bicharacteristicFlowInterval g z`. -/
@[simp]
theorem zero_mem_bicharacteristicFlowInterval [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    (0 : ℝ) ∈ bicharacteristicFlowInterval g z :=
  zero_mem_maximalIntegralCurveInterval
    (contMDiff_one_bicharacteristicVectorField g).contMDiffAt

/-- The maximal existence interval of a bicharacteristic curve is open. -/
theorem isOpen_bicharacteristicFlowInterval
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    IsOpen (bicharacteristicFlowInterval g z) :=
  isOpen_maximalIntegralCurveInterval

/-- The maximal existence interval of a bicharacteristic curve is order-connected. -/
theorem ordConnected_bicharacteristicFlowInterval
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    (bicharacteristicFlowInterval g z).OrdConnected :=
  ordConnected_maximalIntegralCurveInterval

/-- The maximal existence interval of a bicharacteristic curve is preconnected. -/
theorem isPreconnected_bicharacteristicFlowInterval
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    IsPreconnected (bicharacteristicFlowInterval g z) :=
  isPreconnected_maximalIntegralCurveInterval

/-- The maximal bicharacteristic curve is an integral curve of `bicharacteristicVectorField g` on
its maximal existence interval. -/
theorem isMIntegralCurveOn_bicharacteristicFlow [I.Boundaryless] [T2Space X]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    IsMIntegralCurveOn (bicharacteristicFlow g z) (bicharacteristicVectorField g)
      (bicharacteristicFlowInterval g z) :=
  isMIntegralCurveOn_maximalIntegralCurve (contMDiff_one_bicharacteristicVectorField g)

/-- **Conservation of the principal symbol**: `g.cotangentPrincipalSymbol` is constant along
every maximal bicharacteristic curve. -/
theorem cotangentPrincipalSymbol_bicharacteristicFlow [I.Boundaryless] [T2Space X]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {z : CotangentBundle I X} {s : ℝ}
    (hs : s ∈ bicharacteristicFlowInterval g z) :
    g.cotangentPrincipalSymbol (bicharacteristicFlow g z s) = g.cotangentPrincipalSymbol z := by
  have hham := isHamiltonianVectorField_bicharacteristicVectorField g
  have hcurve := isMIntegralCurveOn_bicharacteristicFlow g z
  have hdiff : ∀ t ∈ bicharacteristicFlowInterval g z,
      MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g.cotangentPrincipalSymbol
        (bicharacteristicFlow g z t) :=
    fun t _ ↦ g.contMDiff_cotangentPrincipalSymbol.mdifferentiableAt (by simp)
  have h0 := zero_mem_bicharacteristicFlowInterval_of_mem g hs
  simpa only [bicharacteristicFlow_zero] using
    hham.apply_eq_of_isMIntegralCurveOn (isPreconnected_bicharacteristicFlowInterval g z)
      hcurve hdiff h0 hs

end BicharacteristicFlow

/-! ### 2. Bicharacteristic Flowouts -/

section Flowouts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **bicharacteristic flowout** `FLO(K)` of a subset `K ⊆ T* X`: the set of all covectors in
the characteristic set `characteristicSet g` reachable along a maximal bicharacteristic curve from
some characteristic covector in `K`. -/
def bicharacteristicFlowout (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Set (CotangentBundle I X)) : Set (CotangentBundle I X) :=
  {w | w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
    ∃ s ∈ bicharacteristicFlowInterval g z, bicharacteristicFlow g z s = w}

/-- Unfolding lemma for `Lorentzian.bicharacteristicFlowout`. -/
theorem bicharacteristicFlowout_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Set (CotangentBundle I X)) :
    bicharacteristicFlowout g K =
      {w | w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z, bicharacteristicFlow g z s = w} := by
  rfl

/-- Membership characterization for `Lorentzian.bicharacteristicFlowout`. -/
@[simp]
theorem mem_bicharacteristicFlowout_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Set (CotangentBundle I X)) (w : CotangentBundle I X) :
    w ∈ bicharacteristicFlowout g K ↔
      w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z, bicharacteristicFlow g z s = w := by
  rfl

/-- The **pointwise bicharacteristic flowout** `FLO({z})` of a single covector `z : T* X`. -/
def bicharacteristicFlowoutPt (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : Set (CotangentBundle I X) :=
  bicharacteristicFlowout g {z}

/-- Unfolding lemma for `Lorentzian.bicharacteristicFlowoutPt`. -/
theorem bicharacteristicFlowoutPt_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    bicharacteristicFlowoutPt g z = bicharacteristicFlowout g {z} := by
  rfl

/-- Membership characterization for `Lorentzian.bicharacteristicFlowoutPt`. -/
@[simp]
theorem mem_bicharacteristicFlowoutPt_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z w : CotangentBundle I X) :
    w ∈ bicharacteristicFlowoutPt g z ↔
      w ∈ characteristicSet g ∧ z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z, bicharacteristicFlow g z s = w := by
  rw [bicharacteristicFlowoutPt_def, mem_bicharacteristicFlowout_iff]
  simp

/-- The **future bicharacteristic flowout** `FLO^+(K)` of a subset `K ⊆ T* X` with respect to a
time orientation `τ`: characteristic covectors reachable from `K ∩ Σ(□_g)` along a maximal
bicharacteristic whose basepoint lies in the causal future of the starting basepoint. -/
def futureFlowout {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K : Set (CotangentBundle I X)) : Set (CotangentBundle I X) :=
  {w | w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
    ∃ s ∈ bicharacteristicFlowInterval g z,
      bicharacteristicFlow g z s = w ∧ CausalLe τ z.proj w.proj}

/-- Unfolding lemma for `Lorentzian.futureFlowout`. -/
theorem futureFlowout_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K : Set (CotangentBundle I X)) :
    futureFlowout τ K =
      {w | w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z,
          bicharacteristicFlow g z s = w ∧ CausalLe τ z.proj w.proj} := by
  rfl

/-- Membership characterization for `Lorentzian.futureFlowout`. -/
@[simp]
theorem mem_futureFlowout_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K : Set (CotangentBundle I X)) (w : CotangentBundle I X) :
    w ∈ futureFlowout τ K ↔
      w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z,
          bicharacteristicFlow g z s = w ∧ CausalLe τ z.proj w.proj := by
  rfl

/-- The **past bicharacteristic flowout** `FLO^-(K)` of a subset `K ⊆ T* X` with respect to a
time orientation `τ`: characteristic covectors reachable from `K ∩ Σ(□_g)` along a maximal
bicharacteristic whose basepoint lies in the causal past of the starting basepoint. -/
def pastFlowout {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K : Set (CotangentBundle I X)) : Set (CotangentBundle I X) :=
  {w | w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
    ∃ s ∈ bicharacteristicFlowInterval g z,
      bicharacteristicFlow g z s = w ∧ CausalLe τ w.proj z.proj}

/-- Unfolding lemma for `Lorentzian.pastFlowout`. -/
theorem pastFlowout_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K : Set (CotangentBundle I X)) :
    pastFlowout τ K =
      {w | w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z,
          bicharacteristicFlow g z s = w ∧ CausalLe τ w.proj z.proj} := by
  rfl

/-- Membership characterization for `Lorentzian.pastFlowout`. -/
@[simp]
theorem mem_pastFlowout_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K : Set (CotangentBundle I X)) (w : CotangentBundle I X) :
    w ∈ pastFlowout τ K ↔
      w ∈ characteristicSet g ∧ ∃ z ∈ K, z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z,
          bicharacteristicFlow g z s = w ∧ CausalLe τ w.proj z.proj := by
  rfl

/-- The **pointwise future bicharacteristic flowout** `FLO^+({z})` of a single covector `z`. -/
def futureFlowoutPt {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) : Set (CotangentBundle I X) :=
  futureFlowout τ {z}

/-- Unfolding lemma for `Lorentzian.futureFlowoutPt`. -/
theorem futureFlowoutPt_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) :
    futureFlowoutPt τ z = futureFlowout τ {z} := by
  rfl

/-- Membership characterization for `Lorentzian.futureFlowoutPt`. -/
@[simp]
theorem mem_futureFlowoutPt_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z w : CotangentBundle I X) :
    w ∈ futureFlowoutPt τ z ↔
      w ∈ characteristicSet g ∧ z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z,
          bicharacteristicFlow g z s = w ∧ CausalLe τ z.proj w.proj := by
  rw [futureFlowoutPt_def, mem_futureFlowout_iff]
  simp

/-- The **pointwise past bicharacteristic flowout** `FLO^-({z})` of a single covector `z`. -/
def pastFlowoutPt {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) : Set (CotangentBundle I X) :=
  pastFlowout τ {z}

/-- Unfolding lemma for `Lorentzian.pastFlowoutPt`. -/
theorem pastFlowoutPt_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) :
    pastFlowoutPt τ z = pastFlowout τ {z} := by
  rfl

/-- Membership characterization for `Lorentzian.pastFlowoutPt`. -/
@[simp]
theorem mem_pastFlowoutPt_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z w : CotangentBundle I X) :
    w ∈ pastFlowoutPt τ z ↔
      w ∈ characteristicSet g ∧ z ∈ characteristicSet g ∧
        ∃ s ∈ bicharacteristicFlowInterval g z,
          bicharacteristicFlow g z s = w ∧ CausalLe τ w.proj z.proj := by
  rw [pastFlowoutPt_def, mem_pastFlowout_iff]
  simp

/-- Every bicharacteristic flowout is contained in the characteristic set. -/
theorem bicharacteristicFlowout_subset_characteristicSet
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (K : Set (CotangentBundle I X)) :
    bicharacteristicFlowout g K ⊆ characteristicSet g :=
  fun _ hw ↦ ((mem_bicharacteristicFlowout_iff g K _).mp hw).1

/-- The future flowout is contained in the full bicharacteristic flowout. -/
theorem futureFlowout_subset_bicharacteristicFlowout
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (K : Set (CotangentBundle I X)) :
    futureFlowout τ K ⊆ bicharacteristicFlowout g K := by
  intro w hw
  rcases (mem_futureFlowout_iff τ K w).mp hw with ⟨hwc, z, hzK, hzc, s, hs, hflow, _⟩
  exact (mem_bicharacteristicFlowout_iff g K w).mpr ⟨hwc, z, hzK, hzc, s, hs, hflow⟩

/-- The past flowout is contained in the full bicharacteristic flowout. -/
theorem pastFlowout_subset_bicharacteristicFlowout
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (K : Set (CotangentBundle I X)) :
    pastFlowout τ K ⊆ bicharacteristicFlowout g K := by
  intro w hw
  rcases (mem_pastFlowout_iff τ K w).mp hw with ⟨hwc, z, hzK, hzc, s, hs, hflow, _⟩
  exact (mem_bicharacteristicFlowout_iff g K w).mpr ⟨hwc, z, hzK, hzc, s, hs, hflow⟩

/-- Reversing the time orientation converts the future flowout into the past flowout. -/
theorem futureFlowout_reverse_eq_pastFlowout
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (K : Set (CotangentBundle I X)) :
    futureFlowout (reverseTimeOrientation τ) K = pastFlowout τ K := by
  ext w
  simp only [mem_futureFlowout_iff, mem_pastFlowout_iff, causalLe_reverse_iff]

/-- Reversing the time orientation converts the past flowout into the future flowout. -/
theorem pastFlowout_reverse_eq_futureFlowout
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (K : Set (CotangentBundle I X)) :
    pastFlowout (reverseTimeOrientation τ) K = futureFlowout τ K := by
  ext w
  simp only [mem_pastFlowout_iff, mem_futureFlowout_iff, causalLe_reverse_iff]

/-- Monotonicity of `bicharacteristicFlowout` in the seed set. -/
theorem bicharacteristicFlowout_mono (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {K₁ K₂ : Set (CotangentBundle I X)} (h : K₁ ⊆ K₂) :
    bicharacteristicFlowout g K₁ ⊆ bicharacteristicFlowout g K₂ := by
  intro w hw
  rcases (mem_bicharacteristicFlowout_iff g K₁ w).mp hw with ⟨hwc, z, hz, hzc, s, hs, hflow⟩
  exact (mem_bicharacteristicFlowout_iff g K₂ w).mpr ⟨hwc, z, h hz, hzc, s, hs, hflow⟩

/-- Monotonicity of `futureFlowout` in the seed set. -/
theorem futureFlowout_mono {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) {K₁ K₂ : Set (CotangentBundle I X)} (h : K₁ ⊆ K₂) :
    futureFlowout τ K₁ ⊆ futureFlowout τ K₂ := by
  intro w hw
  rcases (mem_futureFlowout_iff τ K₁ w).mp hw with ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩
  exact (mem_futureFlowout_iff τ K₂ w).mpr ⟨hwc, z, h hz, hzc, s, hs, hflow, hc⟩

/-- Monotonicity of `pastFlowout` in the seed set. -/
theorem pastFlowout_mono {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) {K₁ K₂ : Set (CotangentBundle I X)} (h : K₁ ⊆ K₂) :
    pastFlowout τ K₁ ⊆ pastFlowout τ K₂ := by
  intro w hw
  rcases (mem_pastFlowout_iff τ K₁ w).mp hw with ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩
  exact (mem_pastFlowout_iff τ K₂ w).mpr ⟨hwc, z, h hz, hzc, s, hs, hflow, hc⟩

/-- The bicharacteristic flowout of the empty set is empty. -/
@[simp]
theorem bicharacteristicFlowout_empty (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    bicharacteristicFlowout g ∅ = ∅ := by
  ext w
  simp

/-- The future flowout of the empty set is empty. -/
@[simp]
theorem futureFlowout_empty {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    futureFlowout τ ∅ = ∅ := by
  ext w
  simp

/-- The past flowout of the empty set is empty. -/
@[simp]
theorem pastFlowout_empty {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    pastFlowout τ ∅ = ∅ := by
  ext w
  simp

/-- The bicharacteristic flowout distributes over binary unions. -/
theorem bicharacteristicFlowout_union (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K₁ K₂ : Set (CotangentBundle I X)) :
    bicharacteristicFlowout g (K₁ ∪ K₂) =
      bicharacteristicFlowout g K₁ ∪ bicharacteristicFlowout g K₂ := by
  ext w
  simp only [mem_bicharacteristicFlowout_iff, mem_union]
  constructor
  · rintro ⟨hwc, z, hz | hz, hzc, s, hs, hflow⟩
    · exact Or.inl ⟨hwc, z, hz, hzc, s, hs, hflow⟩
    · exact Or.inr ⟨hwc, z, hz, hzc, s, hs, hflow⟩
  · rintro (⟨hwc, z, hz, hzc, s, hs, hflow⟩ | ⟨hwc, z, hz, hzc, s, hs, hflow⟩)
    · exact ⟨hwc, z, Or.inl hz, hzc, s, hs, hflow⟩
    · exact ⟨hwc, z, Or.inr hz, hzc, s, hs, hflow⟩

/-- The future flowout distributes over binary unions. -/
theorem futureFlowout_union {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K₁ K₂ : Set (CotangentBundle I X)) :
    futureFlowout τ (K₁ ∪ K₂) = futureFlowout τ K₁ ∪ futureFlowout τ K₂ := by
  ext w
  simp only [mem_futureFlowout_iff, mem_union]
  constructor
  · rintro ⟨hwc, z, hz | hz, hzc, s, hs, hflow, hc⟩
    · exact Or.inl ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩
    · exact Or.inr ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩
  · rintro (⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩ | ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩)
    · exact ⟨hwc, z, Or.inl hz, hzc, s, hs, hflow, hc⟩
    · exact ⟨hwc, z, Or.inr hz, hzc, s, hs, hflow, hc⟩

/-- The past flowout distributes over binary unions. -/
theorem pastFlowout_union {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (K₁ K₂ : Set (CotangentBundle I X)) :
    pastFlowout τ (K₁ ∪ K₂) = pastFlowout τ K₁ ∪ pastFlowout τ K₂ := by
  ext w
  simp only [mem_pastFlowout_iff, mem_union]
  constructor
  · rintro ⟨hwc, z, hz | hz, hzc, s, hs, hflow, hc⟩
    · exact Or.inl ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩
    · exact Or.inr ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩
  · rintro (⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩ | ⟨hwc, z, hz, hzc, s, hs, hflow, hc⟩)
    · exact ⟨hwc, z, Or.inl hz, hzc, s, hs, hflow, hc⟩
    · exact ⟨hwc, z, Or.inr hz, hzc, s, hs, hflow, hc⟩

/-- On a boundaryless manifold, every characteristic covector in `K` lies in
`bicharacteristicFlowout g K`. -/
theorem self_mem_bicharacteristicFlowout [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {K : Set (CotangentBundle I X)}
    {z : CotangentBundle I X} (hzK : z ∈ K) (hzc : z ∈ characteristicSet g) :
    z ∈ bicharacteristicFlowout g K :=
  (mem_bicharacteristicFlowout_iff g K z).mpr
    ⟨hzc, z, hzK, hzc, 0, zero_mem_bicharacteristicFlowInterval g z, bicharacteristicFlow_zero g z⟩

/-- On a boundaryless manifold, every characteristic covector in `K` lies in
`futureFlowout τ K`. -/
theorem self_mem_futureFlowout [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    {K : Set (CotangentBundle I X)} {z : CotangentBundle I X}
    (hzK : z ∈ K) (hzc : z ∈ characteristicSet g) :
    z ∈ futureFlowout τ K :=
  (mem_futureFlowout_iff τ K z).mpr
    ⟨hzc, z, hzK, hzc, 0, zero_mem_bicharacteristicFlowInterval g z,
      bicharacteristicFlow_zero g z, CausalLe.refl τ z.proj⟩

/-- On a boundaryless manifold, every characteristic covector in `K` lies in
`pastFlowout τ K`. -/
theorem self_mem_pastFlowout [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    {K : Set (CotangentBundle I X)} {z : CotangentBundle I X}
    (hzK : z ∈ K) (hzc : z ∈ characteristicSet g) :
    z ∈ pastFlowout τ K :=
  (mem_pastFlowout_iff τ K z).mpr
    ⟨hzc, z, hzK, hzc, 0, zero_mem_bicharacteristicFlowInterval g z,
      bicharacteristicFlow_zero g z, CausalLe.refl τ z.proj⟩

end Flowouts

/-! ### 3. Null Geodesics from Covectors and the Null Cut Function -/

section NullCutFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The maximal existence interval of the pseudo-Riemannian geodesic starting at `z.proj` with
initial velocity `g.sharp z.proj z.2`. -/
def covectorGeodesicInterval (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : Set ℝ :=
  g.pseudoGeodesicInterval z.proj (g.sharp z.proj z.2)

/-- Unfolding lemma for `Lorentzian.covectorGeodesicInterval`. -/
theorem covectorGeodesicInterval_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    covectorGeodesicInterval g = fun z ↦ g.pseudoGeodesicInterval z.proj (g.sharp z.proj z.2) := by
  rfl

/-- Pointwise evaluation of `Lorentzian.covectorGeodesicInterval`. -/
@[simp]
theorem covectorGeodesicInterval_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    covectorGeodesicInterval g z = g.pseudoGeodesicInterval z.proj (g.sharp z.proj z.2) := by
  rfl

/-- The maximal pseudo-Riemannian geodesic `γ_z` starting at `z.proj` with initial velocity
`g.sharp z.proj z.2`. -/
def covectorGeodesic (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) (s : ℝ) : X :=
  g.maximalPseudoGeodesic z.proj (g.sharp z.proj z.2) s

/-- Unfolding lemma for `Lorentzian.covectorGeodesic`. -/
theorem covectorGeodesic_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    covectorGeodesic g = fun z s ↦ g.maximalPseudoGeodesic z.proj (g.sharp z.proj z.2) s := by
  rfl

/-- Pointwise evaluation of `Lorentzian.covectorGeodesic`. -/
@[simp]
theorem covectorGeodesic_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) (s : ℝ) :
    covectorGeodesic g z s = g.maximalPseudoGeodesic z.proj (g.sharp z.proj z.2) s := by
  rfl

/-- The velocity covector `(γ_z(s), g♭(γ_z'(s))) ∈ T* X` along the covector geodesic `γ_z`. -/
def covectorGeodesicVelocityCovector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) (s : ℝ) : CotangentBundle I X :=
  ⟨covectorGeodesic g z s,
    (g.flat (covectorGeodesic g z s)
      (curveVelocity I (covectorGeodesic g z) s)).toContinuousLinearMap⟩

/-- Unfolding lemma for `Lorentzian.covectorGeodesicVelocityCovector`. -/
theorem covectorGeodesicVelocityCovector_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    covectorGeodesicVelocityCovector g = fun z s ↦
      ⟨covectorGeodesic g z s,
        (g.flat (covectorGeodesic g z s)
          (curveVelocity I (covectorGeodesic g z) s)).toContinuousLinearMap⟩ := by
  rfl

/-- Pointwise evaluation of `Lorentzian.covectorGeodesicVelocityCovector`. -/
@[simp]
theorem covectorGeodesicVelocityCovector_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) (s : ℝ) :
    covectorGeodesicVelocityCovector g z s =
      ⟨covectorGeodesic g z s,
        (g.flat (covectorGeodesic g z s)
          (curveVelocity I (covectorGeodesic g z) s)).toContinuousLinearMap⟩ := by
  rfl

/-- The maximal forward existence time `s(z) ∈ [0, ∞]` of the covector geodesic `γ_z`. -/
def covectorGeodesicMaxTime (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s ∧ s ∈ covectorGeodesicInterval g z), ENNReal.ofReal s

/-- Unfolding lemma for `Lorentzian.covectorGeodesicMaxTime`. -/
theorem covectorGeodesicMaxTime_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    covectorGeodesicMaxTime g = fun z ↦
      ⨆ (s : ℝ) (_ : 0 ≤ s ∧ s ∈ covectorGeodesicInterval g z), ENNReal.ofReal s := by
  rfl

/-- Pointwise evaluation of `Lorentzian.covectorGeodesicMaxTime`. -/
@[simp]
theorem covectorGeodesicMaxTime_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    covectorGeodesicMaxTime g z =
      ⨆ (s : ℝ) (_ : 0 ≤ s ∧ s ∈ covectorGeodesicInterval g z), ENNReal.ofReal s := by
  rfl

/-- The **future null cut function** `ρ(z) ∈ [0, ∞]` of a covector `z ∈ T* X`: the supremum of
nonnegative existence times `s` along `γ_z` at which the Lorentzian time separation from `z.proj`
to `γ_z(s)` vanishes. -/
def nullCutFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) : ℝ≥0∞ :=
  ⨆ (s : ℝ)
    (_ : 0 ≤ s ∧ s ∈ covectorGeodesicInterval g z ∧
      timeSeparation τ z.proj (covectorGeodesic g z s) = 0),
    ENNReal.ofReal s

/-- Unfolding lemma for `Lorentzian.nullCutFunction`. -/
theorem nullCutFunction_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    nullCutFunction τ = fun z ↦
      ⨆ (s : ℝ)
        (_ : 0 ≤ s ∧ s ∈ covectorGeodesicInterval g z ∧
          timeSeparation τ z.proj (covectorGeodesic g z s) = 0),
        ENNReal.ofReal s := by
  rfl

/-- Pointwise evaluation of `Lorentzian.nullCutFunction`. -/
@[simp]
theorem nullCutFunction_apply {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) :
    nullCutFunction τ z =
      ⨆ (s : ℝ)
        (_ : 0 ≤ s ∧ s ∈ covectorGeodesicInterval g z ∧
          timeSeparation τ z.proj (covectorGeodesic g z s) = 0),
        ENNReal.ofReal s := by
  rfl

/-- The **past null cut function** of a covector `z`, defined as `nullCutFunction` with respect to
the reversed time orientation `reverseTimeOrientation τ`. -/
def pastNullCutFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) : ℝ≥0∞ :=
  nullCutFunction (reverseTimeOrientation τ) z

/-- Unfolding lemma for `Lorentzian.pastNullCutFunction`. -/
theorem pastNullCutFunction_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    pastNullCutFunction τ = nullCutFunction (reverseTimeOrientation τ) := by
  rfl

/-- Pointwise evaluation of `Lorentzian.pastNullCutFunction`. -/
@[simp]
theorem pastNullCutFunction_apply {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) :
    pastNullCutFunction τ z = nullCutFunction (reverseTimeOrientation τ) z := by
  rfl

/-- The past null cut time associated to a future-pointing covector `z`, evaluated along the
negated covector `⟨z.proj, -z.2⟩` in the reversed time orientation. -/
def covectorPastCutTime {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) : ℝ≥0∞ :=
  pastNullCutFunction τ ⟨z.proj, -z.2⟩

/-- Unfolding lemma for `Lorentzian.covectorPastCutTime`. -/
theorem covectorPastCutTime_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    covectorPastCutTime τ = fun z ↦ pastNullCutFunction τ ⟨z.proj, -z.2⟩ := by
  rfl

/-- Pointwise evaluation of `Lorentzian.covectorPastCutTime`. -/
@[simp]
theorem covectorPastCutTime_apply {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) :
    covectorPastCutTime τ z = pastNullCutFunction τ ⟨z.proj, -z.2⟩ := by
  rfl

/-- At `s = 0`, the covector geodesic starts at `z.proj`. -/
theorem covectorGeodesic_zero (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    covectorGeodesic g z 0 = z.proj :=
  g.maximalPseudoGeodesic_zero z.proj (g.sharp z.proj z.2)

/-- On a boundaryless manifold, `0` lies in `covectorGeodesicInterval g z`. -/
theorem zero_mem_covectorGeodesicInterval [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    (0 : ℝ) ∈ covectorGeodesicInterval g z :=
  g.zero_mem_pseudoGeodesicInterval

/-- The basepoint projection of `covectorGeodesicVelocityCovector g z s` is
`covectorGeodesic g z s`. -/
theorem covectorGeodesicVelocityCovector_proj
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) (s : ℝ) :
    (covectorGeodesicVelocityCovector g z s).proj = covectorGeodesic g z s := by
  rfl

/-- Every nonnegative parameter in `covectorGeodesicInterval g z` gives a lower bound for
`covectorGeodesicMaxTime g z`. -/
theorem le_covectorGeodesicMaxTime_of_mem
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {z : CotangentBundle I X} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ∈ covectorGeodesicInterval g z) :
    ENNReal.ofReal s ≤ covectorGeodesicMaxTime g z :=
  le_iSup₂_of_le s ⟨hs0, hs⟩ le_rfl

private theorem covectorGeodesicMaxTime_eq_top_of_interval_eq_univ
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {z : CotangentBundle I X}
    (huniv : covectorGeodesicInterval g z = Set.univ) :
    covectorGeodesicMaxTime g z = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have hmem : (r : ℝ) ∈ covectorGeodesicInterval g z := by
    rw [huniv]
    exact mem_univ _
  simpa only [ENNReal.ofReal_coe_nnreal] using
    le_covectorGeodesicMaxTime_of_mem r.coe_nonneg hmem

/-- On a pseudo-Riemannian geodesically complete manifold, every covector geodesic has infinite
forward existence time. -/
theorem covectorGeodesicMaxTime_eq_top_of_isPseudoGeodesicComplete
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hcomp : g.IsPseudoGeodesicComplete) (z : CotangentBundle I X) :
    covectorGeodesicMaxTime g z = ⊤ :=
  covectorGeodesicMaxTime_eq_top_of_interval_eq_univ
    (g.isPseudoGeodesicComplete_def.mp hcomp z.proj (g.sharp z.proj z.2))

/-- On a lightlike geodesically complete manifold, every lightlike covector has infinite forward
existence time. -/
theorem covectorGeodesicMaxTime_eq_top_of_isLightlikeGeodesicComplete
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hcomp : g.IsLightlikeGeodesicComplete) {z : CotangentBundle I X}
    (hz : IsLightlikeCovector g z) :
    covectorGeodesicMaxTime g z = ⊤ := by
  have hsharp : IsLightlikeVector g z.proj (g.sharp z.proj z.2.toLinearMap) :=
    (isLightlikeCovector_iff_sharp g z).mp hz
  have hnull : g z.proj (g.sharp z.proj z.2.toLinearMap) (g.sharp z.proj z.2.toLinearMap) = 0 :=
    ((isLightlikeVector_iff g z.proj _).mp hsharp).1
  exact covectorGeodesicMaxTime_eq_top_of_interval_eq_univ
    (g.isLightlikeGeodesicComplete_def.mp hcomp z.proj (g.sharp z.proj z.2) hnull)

/-- The null cut function is bounded above by the maximal forward existence time. -/
theorem nullCutFunction_le_covectorGeodesicMaxTime
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (z : CotangentBundle I X) :
    nullCutFunction τ z ≤ covectorGeodesicMaxTime g z :=
  iSup₂_le fun _ hs ↦ le_covectorGeodesicMaxTime_of_mem hs.1 hs.2.1

/-- Any nonnegative existence time at which the time separation vanishes gives a lower bound for
`nullCutFunction`. -/
theorem le_nullCutFunction_of_timeSeparation_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    {z : CotangentBundle I X} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ∈ covectorGeodesicInterval g z)
    (hτ : timeSeparation τ z.proj (covectorGeodesic g z s) = 0) :
    ENNReal.ofReal s ≤ nullCutFunction τ z :=
  le_iSup₂_of_le s ⟨hs0, hs, hτ⟩ le_rfl

/-- `pastNullCutFunction τ z` equals `nullCutFunction (reverseTimeOrientation τ) z`. -/
theorem pastNullCutFunction_eq_nullCutFunction_reverse
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (z : CotangentBundle I X) :
    pastNullCutFunction τ z = nullCutFunction (reverseTimeOrientation τ) z := by
  rfl

/-- `covectorPastCutTime τ z` equals `pastNullCutFunction τ ⟨z.proj, -z.2⟩`. -/
theorem covectorPastCutTime_eq_pastNullCutFunction_neg
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (z : CotangentBundle I X) :
    covectorPastCutTime τ z = pastNullCutFunction τ ⟨z.proj, -z.2⟩ := by
  rfl

end NullCutFunction

/-! ### 4. Three-to-One Scattering Relation -/

section ScatteringRelation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A relation `R` on quadruples of covectors is a **three-to-one scattering relation** on
`Ω ⊆ X` for `(g, τ)` if:
1. `R ⊆ (L^+ Ω)^4`,
2. (R1) for every `(ξ₀, ξ₁, ξ₂, ξ₃) ∈ R`, the basepoint projections of `FLO^-(ξ₀)` and
   `FLO^+(ξ₁), FLO^+(ξ₂), FLO^+(ξ₃)` have nonempty common intersection, and
3. (R2) whenever `ξ₀, ξ₁, ξ₂, ξ₃ ∈ L^+ Ω` have pairwise distinct bicharacteristic flowouts and
   their covector geodesics meet at some `y ∈ X` before their respective past/future null cut
   times with velocity covectors satisfying `η₀ ∈ span_ℝ {η₁, η₂, η₃}`, then
   `(ξ₀, ξ₁, ξ₂, ξ₃) ∈ R`. -/
def IsThreeToOneScatteringRelation {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (Ω : Set X)
    (R : Set (CotangentBundle I X × CotangentBundle I X ×
      CotangentBundle I X × CotangentBundle I X)) : Prop :=
  R ⊆ futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω ×ˢ
        futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω ∧
  (∀ ξ ∈ R,
    (Bundle.TotalSpace.proj '' pastFlowoutPt τ ξ.1 ∩
      (Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.1 ∩
        Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.1 ∩
        Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.2)).Nonempty) ∧
  (∀ (ξ₀ ξ₁ ξ₂ ξ₃ : CotangentBundle I X),
    ξ₀ ∈ futureLightConeCovector τ Ω →
    ξ₁ ∈ futureLightConeCovector τ Ω →
    ξ₂ ∈ futureLightConeCovector τ Ω →
    ξ₃ ∈ futureLightConeCovector τ Ω →
    (let v : Fin 4 → CotangentBundle I X := ![ξ₀, ξ₁, ξ₂, ξ₃]
      ∀ i j : Fin 4, i ≠ j →
        bicharacteristicFlowoutPt g (v i) ≠ bicharacteristicFlowoutPt g (v j)) →
    (∃ (y : X) (s₀ s₁ s₂ s₃ : ℝ) (η₀ η₁ η₂ η₃ : TangentSpace I y →L[ℝ] ℝ),
      s₀ < 0 ∧ ENNReal.ofReal (-s₀) < covectorPastCutTime τ ξ₀ ∧
        s₀ ∈ covectorGeodesicInterval g ξ₀ ∧
      0 < s₁ ∧ ENNReal.ofReal s₁ < nullCutFunction τ ξ₁ ∧
        s₁ ∈ covectorGeodesicInterval g ξ₁ ∧
      0 < s₂ ∧ ENNReal.ofReal s₂ < nullCutFunction τ ξ₂ ∧
        s₂ ∈ covectorGeodesicInterval g ξ₂ ∧
      0 < s₃ ∧ ENNReal.ofReal s₃ < nullCutFunction τ ξ₃ ∧
        s₃ ∈ covectorGeodesicInterval g ξ₃ ∧
      (⟨y, η₀⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₀ s₀ ∧
      (⟨y, η₁⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₁ s₁ ∧
      (⟨y, η₂⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₂ s₂ ∧
      (⟨y, η₃⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₃ s₃ ∧
      η₀ ∈ Submodule.span ℝ ({η₁, η₂, η₃} : Set (TangentSpace I y →L[ℝ] ℝ))) →
    (ξ₀, ξ₁, ξ₂, ξ₃) ∈ R)

/-- Unfolding lemma for `Lorentzian.IsThreeToOneScatteringRelation`. -/
theorem isThreeToOneScatteringRelation_def
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g) (Ω : Set X) :
    IsThreeToOneScatteringRelation τ Ω = fun R ↦
      R ⊆ futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω ×ˢ
            futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω ∧
      (∀ ξ ∈ R,
        (Bundle.TotalSpace.proj '' pastFlowoutPt τ ξ.1 ∩
          (Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.1 ∩
            Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.1 ∩
            Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.2)).Nonempty) ∧
      (∀ (ξ₀ ξ₁ ξ₂ ξ₃ : CotangentBundle I X),
        ξ₀ ∈ futureLightConeCovector τ Ω →
        ξ₁ ∈ futureLightConeCovector τ Ω →
        ξ₂ ∈ futureLightConeCovector τ Ω →
        ξ₃ ∈ futureLightConeCovector τ Ω →
        (let v : Fin 4 → CotangentBundle I X := ![ξ₀, ξ₁, ξ₂, ξ₃]
          ∀ i j : Fin 4, i ≠ j →
            bicharacteristicFlowoutPt g (v i) ≠ bicharacteristicFlowoutPt g (v j)) →
        (∃ (y : X) (s₀ s₁ s₂ s₃ : ℝ) (η₀ η₁ η₂ η₃ : TangentSpace I y →L[ℝ] ℝ),
          s₀ < 0 ∧ ENNReal.ofReal (-s₀) < covectorPastCutTime τ ξ₀ ∧
            s₀ ∈ covectorGeodesicInterval g ξ₀ ∧
          0 < s₁ ∧ ENNReal.ofReal s₁ < nullCutFunction τ ξ₁ ∧
            s₁ ∈ covectorGeodesicInterval g ξ₁ ∧
          0 < s₂ ∧ ENNReal.ofReal s₂ < nullCutFunction τ ξ₂ ∧
            s₂ ∈ covectorGeodesicInterval g ξ₂ ∧
          0 < s₃ ∧ ENNReal.ofReal s₃ < nullCutFunction τ ξ₃ ∧
            s₃ ∈ covectorGeodesicInterval g ξ₃ ∧
          (⟨y, η₀⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₀ s₀ ∧
          (⟨y, η₁⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₁ s₁ ∧
          (⟨y, η₂⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₂ s₂ ∧
          (⟨y, η₃⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₃ s₃ ∧
          η₀ ∈ Submodule.span ℝ ({η₁, η₂, η₃} : Set (TangentSpace I y →L[ℝ] ℝ))) →
        (ξ₀, ξ₁, ξ₂, ξ₃) ∈ R) := by
  rfl

/-- Logical characterization of `Lorentzian.IsThreeToOneScatteringRelation`. -/
theorem isThreeToOneScatteringRelation_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g) (Ω : Set X)
    (R : Set (CotangentBundle I X × CotangentBundle I X ×
      CotangentBundle I X × CotangentBundle I X)) :
    IsThreeToOneScatteringRelation τ Ω R ↔
      R ⊆ futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω ×ˢ
            futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω ∧
      (∀ ξ ∈ R,
        (Bundle.TotalSpace.proj '' pastFlowoutPt τ ξ.1 ∩
          (Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.1 ∩
            Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.1 ∩
            Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.2)).Nonempty) ∧
      (∀ (ξ₀ ξ₁ ξ₂ ξ₃ : CotangentBundle I X),
        ξ₀ ∈ futureLightConeCovector τ Ω →
        ξ₁ ∈ futureLightConeCovector τ Ω →
        ξ₂ ∈ futureLightConeCovector τ Ω →
        ξ₃ ∈ futureLightConeCovector τ Ω →
        (let v : Fin 4 → CotangentBundle I X := ![ξ₀, ξ₁, ξ₂, ξ₃]
          ∀ i j : Fin 4, i ≠ j →
            bicharacteristicFlowoutPt g (v i) ≠ bicharacteristicFlowoutPt g (v j)) →
        (∃ (y : X) (s₀ s₁ s₂ s₃ : ℝ) (η₀ η₁ η₂ η₃ : TangentSpace I y →L[ℝ] ℝ),
          s₀ < 0 ∧ ENNReal.ofReal (-s₀) < covectorPastCutTime τ ξ₀ ∧
            s₀ ∈ covectorGeodesicInterval g ξ₀ ∧
          0 < s₁ ∧ ENNReal.ofReal s₁ < nullCutFunction τ ξ₁ ∧
            s₁ ∈ covectorGeodesicInterval g ξ₁ ∧
          0 < s₂ ∧ ENNReal.ofReal s₂ < nullCutFunction τ ξ₂ ∧
            s₂ ∈ covectorGeodesicInterval g ξ₂ ∧
          0 < s₃ ∧ ENNReal.ofReal s₃ < nullCutFunction τ ξ₃ ∧
            s₃ ∈ covectorGeodesicInterval g ξ₃ ∧
          (⟨y, η₀⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₀ s₀ ∧
          (⟨y, η₁⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₁ s₁ ∧
          (⟨y, η₂⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₂ s₂ ∧
          (⟨y, η₃⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₃ s₃ ∧
          η₀ ∈ Submodule.span ℝ ({η₁, η₂, η₃} : Set (TangentSpace I y →L[ℝ] ℝ))) →
        (ξ₀, ξ₁, ξ₂, ξ₃) ∈ R) := by
  rfl

/-- Accessor for the quadruple light-cone inclusion of a three-to-one scattering relation. -/
theorem IsThreeToOneScatteringRelation.subset_quadruple
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {Ω : Set X}
    {R : Set (CotangentBundle I X × CotangentBundle I X ×
      CotangentBundle I X × CotangentBundle I X)}
    (hR : IsThreeToOneScatteringRelation τ Ω R) :
    R ⊆ futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω ×ˢ
        futureLightConeCovector τ Ω ×ˢ futureLightConeCovector τ Ω :=
  hR.1

/-- Accessor for condition (R1) of a three-to-one scattering relation. -/
theorem IsThreeToOneScatteringRelation.r1
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {Ω : Set X}
    {R : Set (CotangentBundle I X × CotangentBundle I X ×
      CotangentBundle I X × CotangentBundle I X)}
    (hR : IsThreeToOneScatteringRelation τ Ω R)
    {ξ : CotangentBundle I X × CotangentBundle I X × CotangentBundle I X × CotangentBundle I X}
    (hξ : ξ ∈ R) :
    (Bundle.TotalSpace.proj '' pastFlowoutPt τ ξ.1 ∩
      (Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.1 ∩
        Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.1 ∩
        Bundle.TotalSpace.proj '' futureFlowoutPt τ ξ.2.2.2)).Nonempty :=
  hR.2.1 ξ hξ

/-- Accessor for condition (R2) of a three-to-one scattering relation. -/
theorem IsThreeToOneScatteringRelation.r2
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {Ω : Set X}
    {R : Set (CotangentBundle I X × CotangentBundle I X ×
      CotangentBundle I X × CotangentBundle I X)}
    (hR : IsThreeToOneScatteringRelation τ Ω R)
    {ξ₀ ξ₁ ξ₂ ξ₃ : CotangentBundle I X}
    (h₀ : ξ₀ ∈ futureLightConeCovector τ Ω) (h₁ : ξ₁ ∈ futureLightConeCovector τ Ω)
    (h₂ : ξ₂ ∈ futureLightConeCovector τ Ω) (h₃ : ξ₃ ∈ futureLightConeCovector τ Ω)
    (hdist : let v : Fin 4 → CotangentBundle I X := ![ξ₀, ξ₁, ξ₂, ξ₃]
      ∀ i j : Fin 4, i ≠ j →
        bicharacteristicFlowoutPt g (v i) ≠ bicharacteristicFlowoutPt g (v j))
    (hmeet : ∃ (y : X) (s₀ s₁ s₂ s₃ : ℝ) (η₀ η₁ η₂ η₃ : TangentSpace I y →L[ℝ] ℝ),
      s₀ < 0 ∧ ENNReal.ofReal (-s₀) < covectorPastCutTime τ ξ₀ ∧
        s₀ ∈ covectorGeodesicInterval g ξ₀ ∧
      0 < s₁ ∧ ENNReal.ofReal s₁ < nullCutFunction τ ξ₁ ∧
        s₁ ∈ covectorGeodesicInterval g ξ₁ ∧
      0 < s₂ ∧ ENNReal.ofReal s₂ < nullCutFunction τ ξ₂ ∧
        s₂ ∈ covectorGeodesicInterval g ξ₂ ∧
      0 < s₃ ∧ ENNReal.ofReal s₃ < nullCutFunction τ ξ₃ ∧
        s₃ ∈ covectorGeodesicInterval g ξ₃ ∧
      (⟨y, η₀⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₀ s₀ ∧
      (⟨y, η₁⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₁ s₁ ∧
      (⟨y, η₂⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₂ s₂ ∧
      (⟨y, η₃⟩ : CotangentBundle I X) = covectorGeodesicVelocityCovector g ξ₃ s₃ ∧
      η₀ ∈ Submodule.span ℝ ({η₁, η₂, η₃} : Set (TangentSpace I y →L[ℝ] ℝ))) :
    (ξ₀, ξ₁, ξ₂, ξ₃) ∈ R :=
  hR.2.2 ξ₀ ξ₁ ξ₂ ξ₃ h₀ h₁ h₂ h₃ hdist hmeet

end ScatteringRelation

end Lorentzian

end
