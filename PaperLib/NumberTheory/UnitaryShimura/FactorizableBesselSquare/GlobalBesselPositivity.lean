module

public import PaperLib.NumberTheory.UnitaryShimura.FactorizableBesselSquare.BesselPeriodCore
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.RepresentationTheory.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Eulerian Bessel Square Factorization, Central $L$-Value Positivity, and Local Obstructions

Building on the global Bessel period and Petersson inner-product foundations of
`BesselPeriodCore`, this module establishes unconditional finite-product Fubini factorization of
automorphic matrix-coefficient periods, the reality and nonnegativity of central Rankin--Selberg /
base-change $L$-values from the refined Ichino--Ikeda--Harris period formula, concrete compact
unitary group witnesses on `Circle = U(1)`, and local Gross--Prasad branching-obstruction
sharpness counterexamples under standard Lean axioms:

1. **Unconditional Finite-Product Fubini Factorization for Factorizable Vectors and Automorphic
   Matrix Coefficients**:
   On finite products `((v : S) → X_H v, Measure.pi μ_H)` of sigma-finite measure spaces and
   factorizable automorphic matrix coefficients `φ_V(g) = ∏_{v ∈ S} Φ_{π_v}(v_v, u_v)(g_v)` and
   `φ_W(h) = ∏_{v ∈ S} Φ_{σ_v}(w_v, z_v)(h_v)` attached to `ℂ`-linear group representations
   `Representation ℂ`, we prove unconditionally via `MeasureTheory.integral_fintype_prod_eq_prod`
   that `besselPeriod`, `besselPeriodSquare`, `peterssonInner`, `peterssonNormSq`, and
   `normalizedBesselRatio` factor into exact Euler products of local periods and local double
   matrix-coefficient integrals.
2. **Central $L$-Value Reality, Nonnegativity, and Global Nonvanishing Dichotomy**:
   Suppose for nonzero-norm test vectors `(φ_V, φ_W)` the normalized Bessel ratio satisfies the
   refined Ichino--Ikeda--Harris identity
   `(normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =`
   `C_S * Δ_U * (L_central / (L_Ad_π * L_Ad_σ)) * ∏_{v ∈ S} α_sharp v`
   with positive global constants and strictly positive real local factors `α_sharp v` at every
   ramified/archimedean place `v ∈ S`. In `centralLValue_re_nonneg_of_refinedPeriod`, we prove:
   - `L_central.im = 0` (reality of the central $L$-value),
   - `0 ≤ L_central.re` (nonnegativity of the central $L$-value), and
   - `0 < L_central.re ↔ besselPeriod ι μ_H φ_V φ_W ≠ 0` (global nonvanishing criterion).
3. **Concrete Unitary Group `Circle = U(1)` Matrix-Coefficient Witnesses and Local Gross--Prasad
   Obstruction Sharpness Counterexamples**:
   We construct unitary weight representations `circleModeRep m` on `Circle` with Haar probability
   measure `unitCircleHaar`, evaluate multi-place matrix-coefficient Bessel squares on
   `Fin r → Circle`, prove `besselSquare_eq_zero_of_local_obstruction`, construct unconditional
   two-place sharpness counterexamples where `0 < L_central.re` while `α_sharp 1 = 0` forces
   `besselPeriodSquare = 0`, and prove the pure inner form dichotomy across a global Vogan packet.

## Main declarations

* `GlobalPositivity.diagProdMap`, `GlobalPositivity.factorizableVec`,
  `GlobalPositivity.repMatrixCoeff`, `GlobalPositivity.factorizableMatrixCoeff`.
* `GlobalPositivity.besselPeriod_factorizableVec`,
  `GlobalPositivity.besselPeriodSquare_factorizableVec`,
  `GlobalPositivity.besselPeriodSquare_factorizableMatrixCoeff`,
  `GlobalPositivity.besselPeriodSquare_factorizableMatrixCoeff_double_integral`,
  `GlobalPositivity.normalizedBesselRatio_factorizableMatrixCoeff`.
* `GlobalPositivity.refinedGlobalFactor`,
  `GlobalPositivity.centralLValue_im_eq_zero_of_refinedPeriod`,
  `GlobalPositivity.centralLValue_nonneg_of_refinedPeriod`,
  `GlobalPositivity.centralLValue_re_nonneg_of_refinedPeriod`,
  `GlobalPositivity.centralLValue_eq_zero_iff_besselPeriod_eq_zero`.
* `GlobalPositivity.unitCircleHaar`, `GlobalPositivity.circleModeRep`,
  `GlobalPositivity.besselSquare_eq_zero_of_local_obstruction`,
  `GlobalPositivity.exists_pos_centralLValue_with_zero_besselSquare_of_local_obstruction`,
  `GlobalPositivity.pure_inner_form_dichotomy_of_pos_centralLValue`.

## References

* A. Ichino and T. Ikeda, *On the periods of automorphic forms on special orthogonal groups and
  the Gross--Prasad conjecture*, Geom. Funct. Anal. **19** (2010), 1378--1425, Sections 1--2.
* R. N. Harris, *The refined Gross--Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  **2014** (2014), 303--389, Conjecture 1.3 and Section 4.
* W. Zhang, *Automorphic period and the central value of Rankin--Selberg L-function*, J. Amer.
  Math. Soc. **27** (2014), 541--612, and *Fourier transform and the global Gan--Gross--Prasad
  conjecture for unitary groups*, Ann. of Math. (2) **180** (2014), 971--1049.

## Source correspondence

* Paired with `FactorizableBesselSquare/GlobalBesselPositivity.tex`.
-/

@[expose] public section
noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-! ### 1. Finite-Product Fubini Factorization for Factorizable Vectors -/

/-- Coordinatewise diagonal product map `((v : S) → X_H v) → ((v : S) → X_G v)` induced by a
family of local embeddings `ι v : X_H v → X_G v`. -/
def diagProdMap {S : Type*} {X_H X_G : S → Type*}
    (ι : (v : S) → X_H v → X_G v) (x : (v : S) → X_H v) : (v : S) → X_G v :=
  fun v ↦ ι v (x v)

/-- Pure tensor / factorizable global function `x ↦ ∏ v : S, f v (x v)` across a finite set of
places `S`. -/
def factorizableVec {S : Type*} [Fintype S] {X : S → Type*}
    (f : (v : S) → X v → ℂ) (x : (v : S) → X v) : ℂ :=
  ∏ v : S, f v (x v)

/-- Pointwise evaluation of `diagProdMap`. -/
@[simp]
theorem diagProdMap_apply {S : Type*} {X_H X_G : S → Type*}
    (ι : (v : S) → X_H v → X_G v) (x : (v : S) → X_H v) (v : S) :
    diagProdMap ι x v = ι v (x v) :=
  rfl

/-- Composition of two `diagProdMap`s is the `diagProdMap` of coordinatewise compositions. -/
@[simp]
theorem diagProdMap_comp {S : Type*} {X₁ X₂ X₃ : S → Type*}
    (ι₂ : (v : S) → X₂ v → X₃ v) (ι₁ : (v : S) → X₁ v → X₂ v) (x : (v : S) → X₁ v) :
    diagProdMap ι₂ (diagProdMap ι₁ x) = diagProdMap (fun v t ↦ ι₂ v (ι₁ v t)) x :=
  rfl

/-- Pointwise evaluation of `factorizableVec`. -/
@[simp]
theorem factorizableVec_apply {S : Type*} [Fintype S] {X : S → Type*}
    (f : (v : S) → X v → ℂ) (x : (v : S) → X v) :
    factorizableVec f x = ∏ v : S, f v (x v) :=
  rfl

/-- Pullback of a `factorizableVec` along `diagProdMap` is again a `factorizableVec` of local
pullbacks. -/
@[simp]
theorem factorizableVec_comp_diagProdMap {S : Type*} [Fintype S] {X_H X_G : S → Type*}
    (ι : (v : S) → X_H v → X_G v) (f : (v : S) → X_G v → ℂ) (x : (v : S) → X_H v) :
    factorizableVec f (diagProdMap ι x) = factorizableVec (fun v t ↦ f v (ι v t)) x :=
  rfl

/-- Pointwise product of two `factorizableVec`s is the `factorizableVec` of pointwise products. -/
theorem factorizableVec_mul {S : Type*} [Fintype S] {X : S → Type*}
    (f₁ f₂ : (v : S) → X v → ℂ) (x : (v : S) → X v) :
    factorizableVec f₁ x * factorizableVec f₂ x =
      factorizableVec (fun v t ↦ f₁ v t * f₂ v t) x :=
  Finset.prod_mul_distrib.symm

/-- **Unconditional Fubini Factorization of Global Bessel Periods on Finite Products**:
On a finite product `((v : S) → X_H v, Measure.pi μ_H)` of sigma-finite measure spaces, the
global Bessel period of factorizable vectors `(factorizableVec φ_V, factorizableVec φ_W)` equals
the Euler product of the local Bessel periods. -/
theorem besselPeriod_factorizableVec {S : Type*} [Fintype S]
    {X_H X_G : S → Type*} [∀ v, MeasurableSpace (X_H v)]
    (ι : (v : S) → X_H v → X_G v) (μ_H : (v : S) → Measure (X_H v))
    [∀ v, SigmaFinite (μ_H v)]
    (φ_V : (v : S) → X_G v → ℂ) (φ_W : (v : S) → X_H v → ℂ) :
    besselPeriod (diagProdMap ι) (Measure.pi μ_H)
        (factorizableVec φ_V) (factorizableVec φ_W) =
      ∏ v : S, besselPeriod (ι v) (μ_H v) (φ_V v) (φ_W v) := by
  rw [besselPeriod_def]
  have hprod :
      (fun x : (v : S) → X_H v ↦
        factorizableVec φ_V (diagProdMap ι x) * factorizableVec φ_W x) =
      fun x : (v : S) → X_H v ↦ ∏ v : S, (φ_V v (ι v (x v)) * φ_W v (x v)) := by
    ext x
    simp only [factorizableVec_apply, diagProdMap_apply]
    exact Finset.prod_mul_distrib.symm
  rw [hprod, integral_fintype_prod_eq_prod (fun v t ↦ φ_V v (ι v t) * φ_W v t)]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  rw [← besselPeriod_def]

/-- **Unconditional Fubini Factorization of the Global Bessel Period Square**:
On `((v : S) → X_H v, Measure.pi μ_H)`, `besselPeriodSquare` of factorizable test vectors
factors unconditionally into the exact product of local Bessel period squares. -/
theorem besselPeriodSquare_factorizableVec {S : Type*} [Fintype S]
    {X_H X_G : S → Type*} [∀ v, MeasurableSpace (X_H v)]
    (ι : (v : S) → X_H v → X_G v) (μ_H : (v : S) → Measure (X_H v))
    [∀ v, SigmaFinite (μ_H v)]
    (φ_V : (v : S) → X_G v → ℂ) (φ_W : (v : S) → X_H v → ℂ) :
    besselPeriodSquare (diagProdMap ι) (Measure.pi μ_H)
        (factorizableVec φ_V) (factorizableVec φ_W) =
      ∏ v : S, besselPeriodSquare (ι v) (μ_H v) (φ_V v) (φ_W v) := by
  rw [besselPeriodSquare_def, besselPeriod_factorizableVec, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  rw [← besselPeriodSquare_def]

/-- **Unconditional Fubini Factorization of Global Petersson Inner Products**:
On `((v : S) → X v, Measure.pi μ)`, `peterssonInner` of factorizable vectors equals the product
of the local Petersson inner products. -/
theorem peterssonInner_factorizableVec {S : Type*} [Fintype S]
    {X : S → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : (v : S) → Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (f₁ f₂ : (v : S) → X v → ℂ) :
    peterssonInner (Measure.pi μ) (factorizableVec f₁) (factorizableVec f₂) =
      ∏ v : S, peterssonInner (μ v) (f₁ v) (f₂ v) := by
  rw [peterssonInner_def]
  have hprod :
      (fun x : (v : S) → X v ↦ conj (factorizableVec f₁ x) * factorizableVec f₂ x) =
      fun x : (v : S) → X v ↦ ∏ v : S, (conj (f₁ v (x v)) * f₂ v (x v)) := by
    ext x
    simp only [factorizableVec_apply]
    rw [map_prod, Finset.prod_mul_distrib]
  rw [hprod, integral_fintype_prod_eq_prod (fun v t ↦ conj (f₁ v t) * f₂ v t)]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  rw [← peterssonInner_def]

/-- **Unconditional Fubini Factorization of Global Petersson $L^2$-Norm Squares**:
On `((v : S) → X v, Measure.pi μ)`, `peterssonNormSq` of a factorizable vector equals the product
of the local Petersson $L^2$-norm squares. -/
theorem peterssonNormSq_factorizableVec {S : Type*} [Fintype S]
    {X : S → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : (v : S) → Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (f : (v : S) → X v → ℂ) :
    peterssonNormSq (Measure.pi μ) (factorizableVec f) =
      ∏ v : S, peterssonNormSq (μ v) (f v) := by
  rw [peterssonNormSq_def]
  have hprod :
      (fun x : (v : S) → X v ↦ ‖factorizableVec f x‖ ^ 2) =
      fun x : (v : S) → X v ↦ ∏ v : S, ‖f v (x v)‖ ^ 2 := by
    ext x
    simp only [factorizableVec_apply]
    rw [norm_prod, Finset.prod_pow]
  rw [hprod, integral_fintype_prod_eq_prod (fun v t ↦ ‖f v t‖ ^ 2)]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  rw [← peterssonNormSq_def]

/-- **Unconditional Fubini Factorization of the Normalized Bessel Ratio**:
On finite products of sigma-finite measure spaces, `normalizedBesselRatio` of factorizable test
vectors equals the exact Euler product of the local normalized Bessel ratios. -/
theorem normalizedBesselRatio_factorizableVec {S : Type*} [Fintype S]
    {X_H X_G : S → Type*} [∀ v, MeasurableSpace (X_H v)] [∀ v, MeasurableSpace (X_G v)]
    (ι : (v : S) → X_H v → X_G v)
    (μ_H : (v : S) → Measure (X_H v)) (μ_G : (v : S) → Measure (X_G v))
    [∀ v, SigmaFinite (μ_H v)] [∀ v, SigmaFinite (μ_G v)]
    (φ_V : (v : S) → X_G v → ℂ) (φ_W : (v : S) → X_H v → ℂ) :
    normalizedBesselRatio (diagProdMap ι) (Measure.pi μ_H) (Measure.pi μ_G)
        (factorizableVec φ_V) (factorizableVec φ_W) =
      ∏ v : S, normalizedBesselRatio (ι v) (μ_H v) (μ_G v) (φ_V v) (φ_W v) := by
  rw [normalizedBesselRatio_def, besselPeriodSquare_factorizableVec,
    peterssonNormSq_factorizableVec, peterssonNormSq_factorizableVec]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  rw [← normalizedBesselRatio_def]

/-! ### 2. Automorphic Matrix Coefficients and Unconditional Compact-Quotient Factorization -/

/-- Local matrix coefficient `Φ_π(v, u)(g) = u (π g v)` attached to a `ℂ`-linear representation
`π : Representation ℂ G V`, a vector `v : V`, and a linear functional `u : Module.Dual ℂ V`. -/
def repMatrixCoeff {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (v : V) (u : Module.Dual ℂ V) (g : G) : ℂ :=
  u (π g v)

/-- Factorizable global automorphic matrix coefficient
`g ↦ ∏ v : S, Φ_{π_v}(v_v, u_v)(g_v)` across a finite set of places `S`. -/
def factorizableMatrixCoeff {S : Type*} [Fintype S] {G V : S → Type*}
    [∀ v, Monoid (G v)] [∀ v, AddCommMonoid (V v)] [∀ v, Module ℂ (V v)]
    (π : (v : S) → Representation ℂ (G v) (V v))
    (v_loc : (v : S) → V v) (u_loc : (v : S) → Module.Dual ℂ (V v)) :
    ((v : S) → G v) → ℂ :=
  factorizableVec (fun v ↦ repMatrixCoeff (π v) (v_loc v) (u_loc v))

/-- Pointwise evaluation of `repMatrixCoeff`. -/
@[simp]
theorem repMatrixCoeff_apply {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (v : V) (u : Module.Dual ℂ V) (g : G) :
    repMatrixCoeff π v u g = u (π g v) :=
  rfl

/-- Evaluating `repMatrixCoeff π v u` at `1 : G` recovers the canonical pairing `u v`. -/
theorem repMatrixCoeff_one {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (v : V) (u : Module.Dual ℂ V) :
    repMatrixCoeff π v u 1 = u v := by
  simp [repMatrixCoeff]

/-- Right-translation equivariance of `repMatrixCoeff`: translating `v` by `π h v` shifts the
group argument on the right by `h`. -/
@[simp]
theorem repMatrixCoeff_mul_right {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (v : V) (u : Module.Dual ℂ V) (g h : G) :
    repMatrixCoeff π (π h v) u g = repMatrixCoeff π v u (g * h) := by
  simp [repMatrixCoeff, map_mul]

/-- Vanishing of `repMatrixCoeff` when the vector `v` is zero. -/
@[simp]
theorem repMatrixCoeff_zero_left {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (u : Module.Dual ℂ V) :
    repMatrixCoeff π 0 u = 0 := by
  ext g
  simp [repMatrixCoeff]

/-- Vanishing of `repMatrixCoeff` when the dual functional `u` is zero. -/
@[simp]
theorem repMatrixCoeff_zero_right {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (v : V) :
    repMatrixCoeff π v 0 = 0 := by
  ext g
  simp [repMatrixCoeff]

/-- Scalar homogeneity of `repMatrixCoeff` in the vector argument `v`. -/
@[simp]
theorem repMatrixCoeff_smul_left {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (c : ℂ) (v : V) (u : Module.Dual ℂ V) :
    repMatrixCoeff π (c • v) u = c • repMatrixCoeff π v u := by
  ext g
  simp [repMatrixCoeff]

/-- Scalar homogeneity of `repMatrixCoeff` in the functional argument `u`. -/
@[simp]
theorem repMatrixCoeff_smul_right {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    (π : Representation ℂ G V) (v : V) (c : ℂ) (u : Module.Dual ℂ V) :
    repMatrixCoeff π v (c • u) = c • repMatrixCoeff π v u := by
  ext g
  simp [repMatrixCoeff]

/-- Pointwise evaluation of `factorizableMatrixCoeff`. -/
@[simp]
theorem factorizableMatrixCoeff_apply {S : Type*} [Fintype S] {G V : S → Type*}
    [∀ v, Monoid (G v)] [∀ v, AddCommMonoid (V v)] [∀ v, Module ℂ (V v)]
    (π : (v : S) → Representation ℂ (G v) (V v))
    (v_loc : (v : S) → V v) (u_loc : (v : S) → Module.Dual ℂ (V v))
    (g : (v : S) → G v) :
    factorizableMatrixCoeff π v_loc u_loc g =
      ∏ v : S, u_loc v (π v (g v) (v_loc v)) :=
  rfl

/-- **Unconditional Compact-Quotient / Finite-Product Factorization for Automorphic Matrix
Coefficients (`besselPeriod`)**:
When `φ_V(g) = ∏_{v ∈ S} Φ_{π_v}(v_v, u_v)(g_v)` and
`φ_W(h) = ∏_{v ∈ S} Φ_{σ_v}(w_v, z_v)(h_v)` are factorizable matrix coefficients along subgroup
homomorphisms `ι_hom v : H_loc v →* G_loc v`, the global Bessel period factors unconditionally
into the Euler product of local matrix-coefficient periods. -/
theorem besselPeriod_factorizableMatrixCoeff {S : Type*} [Fintype S]
    {H_loc G_loc V_loc W_loc : S → Type*}
    [∀ v, Group (H_loc v)] [∀ v, Group (G_loc v)]
    [∀ v, MeasurableSpace (H_loc v)]
    [∀ v, AddCommGroup (V_loc v)] [∀ v, Module ℂ (V_loc v)]
    [∀ v, AddCommGroup (W_loc v)] [∀ v, Module ℂ (W_loc v)]
    (ι_hom : (v : S) → H_loc v →* G_loc v)
    (μ_H : (v : S) → Measure (H_loc v)) [∀ v, SigmaFinite (μ_H v)]
    (π : (v : S) → Representation ℂ (G_loc v) (V_loc v))
    (v_loc : (v : S) → V_loc v) (u_loc : (v : S) → Module.Dual ℂ (V_loc v))
    (σ : (v : S) → Representation ℂ (H_loc v) (W_loc v))
    (w_loc : (v : S) → W_loc v) (z_loc : (v : S) → Module.Dual ℂ (W_loc v)) :
    besselPeriod (diagProdMap fun v ↦ ⇑(ι_hom v)) (Measure.pi μ_H)
        (factorizableMatrixCoeff π v_loc u_loc)
        (factorizableMatrixCoeff σ w_loc z_loc) =
      ∏ v : S,
        besselPeriod (⇑(ι_hom v)) (μ_H v)
          (repMatrixCoeff (π v) (v_loc v) (u_loc v))
          (repMatrixCoeff (σ v) (w_loc v) (z_loc v)) :=
  besselPeriod_factorizableVec (fun v ↦ ⇑(ι_hom v)) μ_H
    (fun v ↦ repMatrixCoeff (π v) (v_loc v) (u_loc v))
    (fun v ↦ repMatrixCoeff (σ v) (w_loc v) (z_loc v))

/-- **Direct Concrete Compact-Quotient / Finite-Product Automorphic Theorem (Zero External
Hypotheses)**:
On `(∏_{v ∈ S} H_v, ∏_{v ∈ S} μ_{H, v})`, the global Bessel period modulus square `ℬ_sq` of
factorizable automorphic matrix coefficients `φ_V(g) = ∏_{v ∈ S} Φ_{π_v}(v_v, u_v)(g_v)` and
`φ_W(h) = ∏_{v ∈ S} Φ_{σ_v}(w_v, z_v)(h_v)` factors unconditionally by Fubini into the exact
Euler product of local Bessel period squares. -/
theorem besselPeriodSquare_factorizableMatrixCoeff {S : Type*} [Fintype S]
    {H_loc G_loc V_loc W_loc : S → Type*}
    [∀ v, Group (H_loc v)] [∀ v, Group (G_loc v)]
    [∀ v, MeasurableSpace (H_loc v)]
    [∀ v, AddCommGroup (V_loc v)] [∀ v, Module ℂ (V_loc v)]
    [∀ v, AddCommGroup (W_loc v)] [∀ v, Module ℂ (W_loc v)]
    (ι_hom : (v : S) → H_loc v →* G_loc v)
    (μ_H : (v : S) → Measure (H_loc v)) [∀ v, SigmaFinite (μ_H v)]
    (π : (v : S) → Representation ℂ (G_loc v) (V_loc v))
    (v_loc : (v : S) → V_loc v) (u_loc : (v : S) → Module.Dual ℂ (V_loc v))
    (σ : (v : S) → Representation ℂ (H_loc v) (W_loc v))
    (w_loc : (v : S) → W_loc v) (z_loc : (v : S) → Module.Dual ℂ (W_loc v)) :
    besselPeriodSquare (diagProdMap fun v ↦ ⇑(ι_hom v)) (Measure.pi μ_H)
        (factorizableMatrixCoeff π v_loc u_loc)
        (factorizableMatrixCoeff σ w_loc z_loc) =
      ∏ v : S,
        besselPeriodSquare (⇑(ι_hom v)) (μ_H v)
          (repMatrixCoeff (π v) (v_loc v) (u_loc v))
          (repMatrixCoeff (σ v) (w_loc v) (z_loc v)) :=
  besselPeriodSquare_factorizableVec (fun v ↦ ⇑(ι_hom v)) μ_H
    (fun v ↦ repMatrixCoeff (π v) (v_loc v) (u_loc v))
    (fun v ↦ repMatrixCoeff (σ v) (w_loc v) (z_loc v))

/-- **Euler Product of Local Double Matrix-Coefficient Integrals**:
In `ℂ`, `(besselPeriodSquare ... : ℂ)` for factorizable automorphic matrix coefficients equals
the finite Euler product of the local Ichino--Ikeda double integrals over `H_loc v × H_loc v`. -/
theorem besselPeriodSquare_factorizableMatrixCoeff_double_integral {S : Type*} [Fintype S]
    {H_loc G_loc V_loc W_loc : S → Type*}
    [∀ v, Group (H_loc v)] [∀ v, Group (G_loc v)]
    [∀ v, MeasurableSpace (H_loc v)]
    [∀ v, AddCommGroup (V_loc v)] [∀ v, Module ℂ (V_loc v)]
    [∀ v, AddCommGroup (W_loc v)] [∀ v, Module ℂ (W_loc v)]
    (ι_hom : (v : S) → H_loc v →* G_loc v)
    (μ_H : (v : S) → Measure (H_loc v)) [∀ v, SigmaFinite (μ_H v)]
    (π : (v : S) → Representation ℂ (G_loc v) (V_loc v))
    (v_loc : (v : S) → V_loc v) (u_loc : (v : S) → Module.Dual ℂ (V_loc v))
    (σ : (v : S) → Representation ℂ (H_loc v) (W_loc v))
    (w_loc : (v : S) → W_loc v) (z_loc : (v : S) → Module.Dual ℂ (W_loc v)) :
    (besselPeriodSquare (diagProdMap fun v ↦ ⇑(ι_hom v)) (Measure.pi μ_H)
        (factorizableMatrixCoeff π v_loc u_loc)
        (factorizableMatrixCoeff σ w_loc z_loc) : ℂ) =
      ∏ v : S,
        ∫ h₁ : H_loc v, ∫ h₂ : H_loc v,
          repMatrixCoeff (π v) (v_loc v) (u_loc v) (ι_hom v h₁) *
            conj (repMatrixCoeff (π v) (v_loc v) (u_loc v) (ι_hom v h₂)) *
            (repMatrixCoeff (σ v) (w_loc v) (z_loc v) h₁ *
              conj (repMatrixCoeff (σ v) (w_loc v) (z_loc v) h₂)) ∂(μ_H v) ∂(μ_H v) := by
  rw [besselPeriodSquare_factorizableMatrixCoeff, Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  exact besselPeriodSquare_eq_double_integral (⇑(ι_hom v)) (μ_H v)
    (repMatrixCoeff (π v) (v_loc v) (u_loc v))
    (repMatrixCoeff (σ v) (w_loc v) (z_loc v))

/-- **Unconditional Factorization of Petersson $L^2$-Norm Squares for Matrix Coefficients**:
On `(∏_{v ∈ S} G_v, ∏_{v ∈ S} μ_{G, v})`, `peterssonNormSq` of `factorizableMatrixCoeff` equals
the product of the local matrix-coefficient Petersson norm squares. -/
theorem peterssonNormSq_factorizableMatrixCoeff {S : Type*} [Fintype S]
    {G_loc V_loc : S → Type*}
    [∀ v, Group (G_loc v)] [∀ v, MeasurableSpace (G_loc v)]
    [∀ v, AddCommGroup (V_loc v)] [∀ v, Module ℂ (V_loc v)]
    (μ_G : (v : S) → Measure (G_loc v)) [∀ v, SigmaFinite (μ_G v)]
    (π : (v : S) → Representation ℂ (G_loc v) (V_loc v))
    (v_loc : (v : S) → V_loc v) (u_loc : (v : S) → Module.Dual ℂ (V_loc v)) :
    peterssonNormSq (Measure.pi μ_G) (factorizableMatrixCoeff π v_loc u_loc) =
      ∏ v : S, peterssonNormSq (μ_G v) (repMatrixCoeff (π v) (v_loc v) (u_loc v)) :=
  peterssonNormSq_factorizableVec μ_G (fun v ↦ repMatrixCoeff (π v) (v_loc v) (u_loc v))

/-- **Unconditional Factorization of Normalized Petersson-Quotient Ratios for Matrix
Coefficients**:
On finite products of sigma-finite group quotients, `normalizedBesselRatio` of factorizable
matrix coefficients equals the Euler product of the local normalized matrix-coefficient ratios. -/
theorem normalizedBesselRatio_factorizableMatrixCoeff {S : Type*} [Fintype S]
    {H_loc G_loc V_loc W_loc : S → Type*}
    [∀ v, Group (H_loc v)] [∀ v, Group (G_loc v)]
    [∀ v, MeasurableSpace (H_loc v)] [∀ v, MeasurableSpace (G_loc v)]
    [∀ v, AddCommGroup (V_loc v)] [∀ v, Module ℂ (V_loc v)]
    [∀ v, AddCommGroup (W_loc v)] [∀ v, Module ℂ (W_loc v)]
    (ι_hom : (v : S) → H_loc v →* G_loc v)
    (μ_H : (v : S) → Measure (H_loc v)) (μ_G : (v : S) → Measure (G_loc v))
    [∀ v, SigmaFinite (μ_H v)] [∀ v, SigmaFinite (μ_G v)]
    (π : (v : S) → Representation ℂ (G_loc v) (V_loc v))
    (v_loc : (v : S) → V_loc v) (u_loc : (v : S) → Module.Dual ℂ (V_loc v))
    (σ : (v : S) → Representation ℂ (H_loc v) (W_loc v))
    (w_loc : (v : S) → W_loc v) (z_loc : (v : S) → Module.Dual ℂ (W_loc v)) :
    normalizedBesselRatio (diagProdMap fun v ↦ ⇑(ι_hom v)) (Measure.pi μ_H) (Measure.pi μ_G)
        (factorizableMatrixCoeff π v_loc u_loc)
        (factorizableMatrixCoeff σ w_loc z_loc) =
      ∏ v : S,
        normalizedBesselRatio (⇑(ι_hom v)) (μ_H v) (μ_G v)
          (repMatrixCoeff (π v) (v_loc v) (u_loc v))
          (repMatrixCoeff (σ v) (w_loc v) (z_loc v)) :=
  normalizedBesselRatio_factorizableVec (fun v ↦ ⇑(ι_hom v)) μ_H μ_G
    (fun v ↦ repMatrixCoeff (π v) (v_loc v) (u_loc v))
    (fun v ↦ repMatrixCoeff (σ v) (w_loc v) (z_loc v))

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-! ### 3. Central $L$-Value Nonnegativity & Vanishing Dichotomy from Refined Period Formula -/

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-- The right-hand side of the refined Ichino--Ikeda--Harris global period formula outside a
finite set `S` of ramified and archimedean places:
`C_S * Δ_{U(n+1)}^S * (L^S(1/2, BC(π) × BC(σ)) / (L^S(1, Ad, π) * L^S(1, Ad, σ))) * ∏_{v ∈ S} α♯_v`
viewed in `ℂ`. -/
def refinedGlobalFactor {S : Type*} [Fintype S]
    (C_S Δ_U L_Ad_π L_Ad_σ : ℝ) (L_central : ℂ) (α_sharp : S → ℂ) : ℂ :=
  (C_S : ℂ) * (Δ_U : ℂ) *
    (L_central / ((L_Ad_π : ℂ) * (L_Ad_σ : ℂ))) *
    ∏ v : S, α_sharp v

/-- Explicit unfolding of `refinedGlobalFactor`. -/
theorem refinedGlobalFactor_def {S : Type*} [Fintype S]
    (C_S Δ_U L_Ad_π L_Ad_σ : ℝ) (L_central : ℂ) (α_sharp : S → ℂ) :
    refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp =
      (C_S : ℂ) * (Δ_U : ℂ) *
        (L_central / ((L_Ad_π : ℂ) * (L_Ad_σ : ℂ))) *
        ∏ v : S, α_sharp v :=
  rfl

/-- Vanishing of `refinedGlobalFactor` when the central $L$-value `L_central` vanishes. -/
@[simp]
theorem refinedGlobalFactor_zero_central {S : Type*} [Fintype S]
    (C_S Δ_U L_Ad_π L_Ad_σ : ℝ) (α_sharp : S → ℂ) :
    refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ 0 α_sharp = 0 := by
  simp [refinedGlobalFactor]

/-- Linearity of `refinedGlobalFactor` in the central $L$-value `L_central`. -/
theorem refinedGlobalFactor_mul_central {S : Type*} [Fintype S]
    (C_S Δ_U L_Ad_π L_Ad_σ : ℝ) (c L_central : ℂ) (α_sharp : S → ℂ) :
    refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ (c * L_central) α_sharp =
      c * refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp := by
  unfold refinedGlobalFactor
  ring

private lemma prod_eq_ofReal_prod_re {S : Type*} [Fintype S] {α_sharp : S → ℂ}
    (hα_im : ∀ v : S, (α_sharp v).im = 0) :
    (∏ v : S, α_sharp v) = ((∏ v : S, (α_sharp v).re : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  apply Complex.ext
  · simp
  · simpa using hα_im v

private lemma refinedGlobalFactor_eq_realScalar_mul {S : Type*} [Fintype S]
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    (hα_im : ∀ v : S, (α_sharp v).im = 0) :
    refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp =
      ((((C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re) : ℝ) : ℂ) * L_central := by
  unfold refinedGlobalFactor
  rw [prod_eq_ofReal_prod_re hα_im]
  push_cast
  ring

private lemma realScalar_pos {S : Type*} [Fintype S]
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {α_sharp : S → ℂ}
    (hC : 0 < C_S) (hΔ : 0 < Δ_U) (hAd_π : 0 < L_Ad_π) (hAd_σ : 0 < L_Ad_σ)
    (hα_pos : ∀ v : S, 0 < (α_sharp v).re) :
    0 < (C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re := by
  have hprod_pos : 0 < ∏ v : S, (α_sharp v).re :=
    Finset.prod_pos (fun v _ ↦ hα_pos v)
  exact mul_pos (div_pos (mul_pos hC hΔ) (mul_pos hAd_π hAd_σ)) hprod_pos

variable {X_H X_G : Type*} [MeasurableSpace X_H] [MeasurableSpace X_G]

/-- **Reality of the Central $L$-Value**:
Whenever `(normalizedBesselRatio : ℂ)` equals `refinedGlobalFactor` with positive global constants
and positive real local factors `α_sharp v` (`(α_sharp v).im = 0` and `0 < (α_sharp v).re`),
the partial central $L$-value `L_central` has vanishing imaginary part `L_central.im = 0`. -/
theorem centralLValue_im_eq_zero_of_refinedPeriod {S : Type*} [Fintype S]
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    (hC : 0 < C_S) (hΔ : 0 < Δ_U) (hAd_π : 0 < L_Ad_π) (hAd_σ : 0 < L_Ad_σ)
    (hα_im : ∀ v : S, (α_sharp v).im = 0)
    (hα_pos : ∀ v : S, 0 < (α_sharp v).re)
    (h_ii : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp) :
    L_central.im = 0 := by
  have hK_pos : 0 < (C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re :=
    realScalar_pos hC hΔ hAd_π hAd_σ hα_pos
  have him : 0 = ((C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re) * L_central.im := by
    have h1 := congrArg Complex.im (h_ii.trans (refinedGlobalFactor_eq_realScalar_mul hα_im))
    simpa only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] using h1
  exact (mul_eq_zero.mp him.symm).resolve_left hK_pos.ne'

/-- **Nonnegativity of the Central $L$-Value**:
Under the refined Ichino--Ikeda--Harris period formula with positive global constants and
strictly positive real local normalized periods `α_sharp v`, the central $L$-value satisfies
`0 ≤ L_central.re`. -/
theorem centralLValue_nonneg_of_refinedPeriod {S : Type*} [Fintype S]
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    (hC : 0 < C_S) (hΔ : 0 < Δ_U) (hAd_π : 0 < L_Ad_π) (hAd_σ : 0 < L_Ad_σ)
    (hα_im : ∀ v : S, (α_sharp v).im = 0)
    (hα_pos : ∀ v : S, 0 < (α_sharp v).re)
    (h_ii : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp) :
    0 ≤ L_central.re := by
  have hK_pos : 0 < (C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re :=
    realScalar_pos hC hΔ hAd_π hAd_σ hα_pos
  have hre :
      normalizedBesselRatio ι μ_H μ_G φ_V φ_W =
        ((C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re) * L_central.re := by
    have h1 := congrArg Complex.re (h_ii.trans (refinedGlobalFactor_eq_realScalar_mul hα_im))
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using h1
  have hrat_nonneg : 0 ≤ normalizedBesselRatio ι μ_H μ_G φ_V φ_W :=
    normalizedBesselRatio_nonneg ι μ_H μ_G φ_V φ_W
  rw [hre] at hrat_nonneg
  exact nonneg_of_mul_nonneg_right hrat_nonneg hK_pos

/-- **Explicit Inversion Formula for the Real Central $L$-Value**:
Under the refined Ichino--Ikeda--Harris identity with real positive local factors `α_sharp v`,
`L_central.re` equals `normalizedBesselRatio` divided by the positive local-global factor. -/
theorem centralLValue_re_eq_ratio_div_of_refinedPeriod {S : Type*} [Fintype S]
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    (hC : 0 < C_S) (hΔ : 0 < Δ_U) (hAd_π : 0 < L_Ad_π) (hAd_σ : 0 < L_Ad_σ)
    (hα_im : ∀ v : S, (α_sharp v).im = 0)
    (hα_pos : ∀ v : S, 0 < (α_sharp v).re)
    (h_ii : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp) :
    L_central.re =
      normalizedBesselRatio ι μ_H μ_G φ_V φ_W /
        ((C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re) := by
  have hK_pos : 0 < (C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re :=
    realScalar_pos hC hΔ hAd_π hAd_σ hα_pos
  have hre :
      normalizedBesselRatio ι μ_H μ_G φ_V φ_W =
        ((C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re) * L_central.re := by
    have h1 := congrArg Complex.re (h_ii.trans (refinedGlobalFactor_eq_realScalar_mul hα_im))
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using h1
  rw [eq_div_iff hK_pos.ne', mul_comm]
  exact hre.symm

/-- **Central $L$-Value Reality, Nonnegativity, and Global Nonvanishing Criterion**
(Ichino--Ikeda, Harris, W. Zhang):
Suppose for automorphic test vectors `(φ_V, φ_W)` with `0 < ‖φ_V‖_{Pet, μ_G}^2` and
`0 < ‖φ_W‖_{Pet, μ_H}^2`, the normalized Bessel period ratio satisfies
`(normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
  refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp`,
where `C_S > 0`, `Δ_U > 0`, `L_Ad_π > 0`, `L_Ad_σ > 0`, and at every place `v ∈ S` the local
normalized period satisfies `(α_sharp v).im = 0` and `0 < (α_sharp v).re`. Then:
1. `L_central.im = 0` (the central $L$-value is real),
2. `0 ≤ L_central.re` (the central $L$-value is nonnegative), and
3. `0 < L_central.re ↔ besselPeriod ι μ_H φ_V φ_W ≠ 0` (global nonvanishing dichotomy). -/
theorem centralLValue_re_nonneg_of_refinedPeriod {S : Type*} [Fintype S]
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    (hV_pos : 0 < peterssonNormSq μ_G φ_V)
    (hW_pos : 0 < peterssonNormSq μ_H φ_W)
    (hC : 0 < C_S) (hΔ : 0 < Δ_U) (hAd_π : 0 < L_Ad_π) (hAd_σ : 0 < L_Ad_σ)
    (hα_im : ∀ v : S, (α_sharp v).im = 0)
    (hα_pos : ∀ v : S, 0 < (α_sharp v).re)
    (h_ii : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp) :
    L_central.im = 0 ∧
      0 ≤ L_central.re ∧
      (0 < L_central.re ↔ besselPeriod ι μ_H φ_V φ_W ≠ 0) := by
  have him : L_central.im = 0 :=
    centralLValue_im_eq_zero_of_refinedPeriod hC hΔ hAd_π hAd_σ hα_im hα_pos h_ii
  have hnonneg : 0 ≤ L_central.re :=
    centralLValue_nonneg_of_refinedPeriod hC hΔ hAd_π hAd_σ hα_im hα_pos h_ii
  have hK_pos : 0 < (C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re :=
    realScalar_pos hC hΔ hAd_π hAd_σ hα_pos
  have hre_eq :
      L_central.re =
        normalizedBesselRatio ι μ_H μ_G φ_V φ_W /
          ((C_S * Δ_U / (L_Ad_π * L_Ad_σ)) * ∏ v : S, (α_sharp v).re) :=
    centralLValue_re_eq_ratio_div_of_refinedPeriod hC hΔ hAd_π hAd_σ hα_im hα_pos h_ii
  refine ⟨him, hnonneg, ?_⟩
  rw [hre_eq, div_pos_iff_of_pos_right hK_pos]
  exact normalizedBesselRatio_pos_iff hV_pos hW_pos

/-- **Global Vanishing Criterion (`L_central = 0 ↔ besselPeriod = 0`)**:
Under the hypotheses of `centralLValue_re_nonneg_of_refinedPeriod`, the complex central $L$-value
vanishes if and only if the global Bessel period vanishes. -/
theorem centralLValue_eq_zero_iff_besselPeriod_eq_zero {S : Type*} [Fintype S]
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    (hV_pos : 0 < peterssonNormSq μ_G φ_V)
    (hW_pos : 0 < peterssonNormSq μ_H φ_W)
    (hC : 0 < C_S) (hΔ : 0 < Δ_U) (hAd_π : 0 < L_Ad_π) (hAd_σ : 0 < L_Ad_σ)
    (hα_im : ∀ v : S, (α_sharp v).im = 0)
    (hα_pos : ∀ v : S, 0 < (α_sharp v).re)
    (h_ii : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp) :
    L_central = 0 ↔ besselPeriod ι μ_H φ_V φ_W = 0 := by
  obtain ⟨him, hnonneg, hpos_iff⟩ :=
    centralLValue_re_nonneg_of_refinedPeriod hV_pos hW_pos hC hΔ hAd_π hAd_σ hα_im hα_pos h_ii
  constructor
  · intro hL0
    have hre0 : ¬ (0 < L_central.re) := by
      rw [hL0]
      simp
    exact not_ne_iff.mp (hpos_iff.not.mp hre0)
  · intro hP0
    have hnot_pos : ¬ (0 < L_central.re) := hpos_iff.not.mpr (not_not.mpr hP0)
    have hre0 : L_central.re = 0 := le_antisymm (not_lt.mp hnot_pos) hnonneg
    apply Complex.ext
    · simpa using hre0
    · simpa using him

/-- **Scale-Invariance Stability of the Refined Period Formula**:
If `(φ_V, φ_W)` satisfies the refined Ichino--Ikeda--Harris identity with local factors
`α_sharp`, then for any nonzero complex scalars `c₁ ≠ 0`, `c₂ ≠ 0`, the rescaled test pair
`(c₁ • φ_V, c₂ • φ_W)` satisfies the exact same refined identity with the same `α_sharp`. -/
theorem refinedPeriod_smul_invariant {S : Type*} [Fintype S]
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h_ii : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp) :
    (normalizedBesselRatio ι μ_H μ_G (c₁ • φ_V) (c₂ • φ_W) : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp := by
  rw [normalizedBesselRatio_smul ι μ_H μ_G φ_V φ_W hc₁ hc₂]
  exact h_ii

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-! ### 4. Concrete Compact Unitary Group `Circle = U(1)` Matrix-Coefficient Witnesses -/

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-- Normalized Haar probability measure on the compact rank-one unitary group `Circle = U(1)`,
defined as the pushforward of `volume` on `AddCircle (1 : ℝ)` along the homeomorphism
`AddCircle.homeomorphCircle one_ne_zero`. -/
def unitCircleHaar : Measure Circle :=
  Measure.map (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0))
    (volume : Measure (AddCircle (1 : ℝ)))

/-- One-dimensional `ℂ`-linear unitary representation `z ↦ (w ↦ z^m * w)` of the compact unitary
group `Circle = U(1)` of weight `m ∈ ℤ`. -/
def circleModeRep (m : ℤ) : Representation ℂ Circle ℂ where
  toFun z := LinearMap.lsmul ℂ ℂ ((z ^ m : Circle) : ℂ)
  map_one' := by
    ext
    simp
  map_mul' z₁ z₂ := by
    ext
    simp [mul_zpow]

/-- Pointwise action of `circleModeRep m z` on `w : ℂ`. -/
@[scoped simp]
theorem circleModeRep_apply (m : ℤ) (z : Circle) (w : ℂ) :
    circleModeRep m z w = ((z ^ m : Circle) : ℂ) * w :=
  rfl

/-- Explicit matrix coefficient of `circleModeRep m` at `(1, id)`:
`repMatrixCoeff (circleModeRep m) 1 id z = ((z ^ m : Circle) : ℂ)`. -/
theorem repMatrixCoeff_circleModeRep (m : ℤ) (z : Circle) :
    repMatrixCoeff (circleModeRep m) (1 : ℂ) (LinearMap.id : Module.Dual ℂ ℂ) z =
      ((z ^ m : Circle) : ℂ) := by
  simp [repMatrixCoeff]

/-- Second concrete producer for `repMatrixCoeff`: the trivial representation of any monoid `G`
on `ℂ` produces constant matrix coefficients `g ↦ c`. -/
@[simp]
theorem repMatrixCoeff_trivial (G : Type*) [Monoid G] (c : ℂ) (g : G) :
    repMatrixCoeff (Representation.trivial ℂ G ℂ) c (LinearMap.id : Module.Dual ℂ ℂ) g = c := by
  simp [repMatrixCoeff]

/-- The pushforward measure `unitCircleHaar` on `Circle = U(1)` is a probability measure. -/
theorem isProbabilityMeasure_unitCircleHaar :
    IsProbabilityMeasure unitCircleHaar := by
  have hvol : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).continuous.aemeasurable).mpr hvol

attribute [local instance] isProbabilityMeasure_unitCircleHaar

/-- Sigma-finiteness of `unitCircleHaar` on `Circle = U(1)`. -/
theorem sigmaFinite_unitCircleHaar :
    SigmaFinite unitCircleHaar :=
  inferInstance

private lemma circleMode_comp_homeomorph (m : ℤ) (x : AddCircle (1 : ℝ)) :
    (((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) x) ^ m : Circle) : ℂ) =
      unitAddCircleChar m x := by
  rw [AddCircle.homeomorphCircle_apply, ← AddCircle.toCircle_zsmul]
  rfl

/-- Bessel period of `circleModeRep m₁` and `circleModeRep m₂` matrix coefficients on
`(Circle, unitCircleHaar)` evaluates to `1` when `m₁ + m₂ = 0` and `0` otherwise. -/
theorem besselPeriod_circleModeRep_eq_ite (m₁ m₂ : ℤ) :
    besselPeriod id unitCircleHaar
        (repMatrixCoeff (circleModeRep m₁) (1 : ℂ) LinearMap.id)
        (repMatrixCoeff (circleModeRep m₂) (1 : ℂ) LinearMap.id) =
      if m₁ + m₂ = 0 then 1 else 0 := by
  rw [besselPeriod_def]
  let e := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toMeasurableEquiv
  have hhaar : unitCircleHaar = Measure.map e (volume : Measure (AddCircle (1 : ℝ))) := rfl
  rw [hhaar, integral_map_equiv]
  have hfun :
      (fun x : AddCircle (1 : ℝ) ↦
        repMatrixCoeff (circleModeRep m₁) (1 : ℂ) LinearMap.id (id (e x)) *
          repMatrixCoeff (circleModeRep m₂) (1 : ℂ) LinearMap.id (e x)) =
      fun x : AddCircle (1 : ℝ) ↦ unitAddCircleChar m₁ x * unitAddCircleChar m₂ x := by
    ext x
    simp only [id_eq, repMatrixCoeff_circleModeRep]
    change (((AddCircle.homeomorphCircle one_ne_zero x) ^ m₁ : Circle) : ℂ) *
        (((AddCircle.homeomorphCircle one_ne_zero x) ^ m₂ : Circle) : ℂ) =
      unitAddCircleChar m₁ x * unitAddCircleChar m₂ x
    rw [circleMode_comp_homeomorph, circleMode_comp_homeomorph]
  rw [hfun, ← besselPeriod_def]
  exact besselPeriod_unitAddCircleChar_eq_ite m₁ m₂

/-- Every unitary mode matrix coefficient on `(Circle, unitCircleHaar)` has unit Petersson norm
square. -/
@[simp]
theorem peterssonNormSq_circleModeRep (m : ℤ) :
    peterssonNormSq unitCircleHaar (repMatrixCoeff (circleModeRep m) (1 : ℂ) LinearMap.id) = 1 := by
  rw [peterssonNormSq_def]
  have hnorm :
      (fun z : Circle ↦ ‖repMatrixCoeff (circleModeRep m) (1 : ℂ) LinearMap.id z‖ ^ 2) =
        fun _ : Circle ↦ (1 : ℝ) := by
    ext z
    rw [repMatrixCoeff_circleModeRep, Circle.norm_coe, one_pow]
  rw [hnorm, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Concrete multi-place producer 1 for `factorizableMatrixCoeff` and `diagProdMap`: on
`Fin r → Circle` (`U(1)^r`) with product Haar probability measure, matched mode tuples
`(m, -m)` have global `besselPeriodSquare = 1`. -/
theorem besselPeriodSquare_factorizableMatrixCoeff_circle_matched (r : ℕ) (m : Fin r → ℤ) :
    besselPeriodSquare (diagProdMap fun _ : Fin r ↦ ⇑(MonoidHom.id Circle))
        (Measure.pi fun _ : Fin r ↦ unitCircleHaar)
        (factorizableMatrixCoeff (fun i : Fin r ↦ circleModeRep (m i))
          (fun _ ↦ (1 : ℂ)) (fun _ ↦ LinearMap.id))
        (factorizableMatrixCoeff (fun i : Fin r ↦ circleModeRep (-m i))
          (fun _ ↦ (1 : ℂ)) (fun _ ↦ LinearMap.id)) = 1 := by
  rw [besselPeriodSquare_factorizableMatrixCoeff]
  refine Finset.prod_eq_one (fun i _ ↦ ?_)
  rw [besselPeriodSquare_def, MonoidHom.coe_id, besselPeriod_circleModeRep_eq_ite]
  simp

/-- Concrete multi-place producer 2 for `factorizableMatrixCoeff`: on `Fin 2 → Circle`,
when place `0` is matched `(1, -1)` and place `1` is obstructed `(1, 1)`, the global
`besselPeriodSquare` vanishes (`= 0`). -/
theorem besselPeriodSquare_factorizableMatrixCoeff_circle_obstructed :
    besselPeriodSquare (diagProdMap fun _ : Fin 2 ↦ ⇑(MonoidHom.id Circle))
        (Measure.pi fun _ : Fin 2 ↦ unitCircleHaar)
        (factorizableMatrixCoeff (fun _ : Fin 2 ↦ circleModeRep 1)
          (fun _ ↦ (1 : ℂ)) (fun _ ↦ LinearMap.id))
        (factorizableMatrixCoeff (fun i : Fin 2 ↦ circleModeRep (if i = 0 then -1 else 1))
          (fun _ ↦ (1 : ℂ)) (fun _ ↦ LinearMap.id)) = 0 := by
  rw [besselPeriodSquare_factorizableMatrixCoeff]
  refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) ?_
  rw [besselPeriodSquare_def, MonoidHom.coe_id, besselPeriod_circleModeRep_eq_ite]
  simp

/-- Second concrete producer for `diagProdMap`: diagonal embedding of `Circle` into
`Circle × Circle` across `Fin 2`. -/
theorem diagProdMap_circle_diagonal_apply (z : Fin 2 → Circle) (i : Fin 2) :
    diagProdMap (fun _ : Fin 2 ↦ fun w : Circle ↦ (w, w)) z i = (z i, z i) :=
  rfl

/-- Second concrete producer for `unitCircleHaar`: total volume of `Set.univ` under
`unitCircleHaar` equals `1`. -/
@[scoped simp]
theorem unitCircleHaar_univ :
    unitCircleHaar Set.univ = 1 :=
  measure_univ

/-- Concrete producer 1 for `refinedGlobalFactor`: unit global and local invariants evaluate
directly to `L_central`. -/
@[simp]
theorem refinedGlobalFactor_all_ones {S : Type*} [Fintype S] (L_central : ℂ) :
    refinedGlobalFactor 1 1 1 1 L_central (fun _ : S ↦ (1 : ℂ)) = L_central := by
  simp [refinedGlobalFactor]

/-- Concrete producer 2 for `refinedGlobalFactor`: on `Fin 2`, local factor `![1, 0]` annihilates
`refinedGlobalFactor` for every `L_central : ℂ`. -/
@[simp]
theorem refinedGlobalFactor_fin_two_obstructed (L_central : ℂ) :
    refinedGlobalFactor 1 1 1 1 L_central ![1, 0] = 0 := by
  simp [refinedGlobalFactor, Fin.prod_univ_two]

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-! ### 5. Local Gross--Prasad Obstruction Sharpness Counterexample & Pure Inner Forms -/

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-- Vanishing of `refinedGlobalFactor` whenever a single local normalized matrix-coefficient
period `α_sharp v₀ = 0` (modeling local Gross--Prasad branching obstruction
`Hom_{H(F_{v₀})}(π_{v₀} ⊗ σ_{v₀}, ℂ) = 0`), regardless of `L_central`. -/
theorem refinedGlobalFactor_eq_zero_of_local_obstruction {S : Type*} [Fintype S]
    (C_S Δ_U L_Ad_π L_Ad_σ : ℝ) (L_central : ℂ) {α_sharp : S → ℂ}
    {v₀ : S} (hα₀ : α_sharp v₀ = 0) :
    refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp = 0 := by
  unfold refinedGlobalFactor
  have hprod : (∏ v : S, α_sharp v) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ v₀) hα₀
  rw [hprod, mul_zero]

/-- **Sharpness Theorem: Local Gross--Prasad Obstruction Forces Global Bessel Vanishing
(`besselSquare_eq_zero_of_local_obstruction`)**:
Even when the central $L$-value `L_central` is nonzero or strictly positive (`0 < L_central.re`),
if at a single place `v₀ ∈ S` the local normalized matrix-coefficient integral vanishes
(`α_sharp v₀ = 0`, e.g. due to wrong local root-number / epsilon-dichotomy on an inner form),
the refined Ichino--Ikeda--Harris identity forces `besselPeriodSquare = 0` and
`besselPeriod = 0` for any nonzero-norm test vectors `(φ_V, φ_W)`. -/
theorem besselSquare_eq_zero_of_local_obstruction {S : Type*} [Fintype S]
    {X_H X_G : Type*} [MeasurableSpace X_H] [MeasurableSpace X_G]
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ} {α_sharp : S → ℂ}
    {v₀ : S}
    (hV_pos : 0 < peterssonNormSq μ_G φ_V)
    (hW_pos : 0 < peterssonNormSq μ_H φ_W)
    (hα₀ : α_sharp v₀ = 0)
    (h_ii : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp) :
    besselPeriodSquare ι μ_H φ_V φ_W = 0 ∧ besselPeriod ι μ_H φ_V φ_W = 0 := by
  have hrhs : refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp = 0 :=
    refinedGlobalFactor_eq_zero_of_local_obstruction C_S Δ_U L_Ad_π L_Ad_σ L_central hα₀
  have hrat_c : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) = 0 := h_ii.trans hrhs
  have hrat : normalizedBesselRatio ι μ_H μ_G φ_V φ_W = 0 :=
    Complex.ofReal_eq_zero.mp hrat_c
  have hP : besselPeriod ι μ_H φ_V φ_W = 0 :=
    (normalizedBesselRatio_eq_zero_iff hV_pos hW_pos).mp hrat
  have hB : besselPeriodSquare ι μ_H φ_V φ_W = 0 :=
    (besselPeriodSquare_eq_zero_iff ι μ_H φ_V φ_W).mpr hP
  exact ⟨hB, hP⟩

/-- **Unconditional Concrete Sharpness Counterexample on `Fin 2 → AddCircle (1 : ℝ)`**:
For every strictly positive real central $L$-value `0 < L_val`, there exist concrete automorphic
test vectors `φ_V, φ_W` on `Fin 2 → AddCircle (1 : ℝ)` with Haar probability measure
`Measure.pi (fun _ ↦ volume)` and nonnegative real local factors `α_sharp : Fin 2 → ℂ` with
`0 < (α_sharp 0).re` at place `0` and `α_sharp 1 = 0` at place `1` such that:
1. Both Petersson $L^2$-norm squares equal `1 > 0`,
2. The refined Ichino--Ikeda--Harris identity holds with `L_central = (L_val : ℂ)`, and
3. `0 < ((L_val : ℂ)).re` AND YET `besselPeriodSquare = 0`.
Thus strict positivity `0 < (α_sharp v).re` at *every* place `v ∈ S` in
`centralLValue_re_nonneg_of_refinedPeriod` cannot be weakened to nonnegativity or omitted at a
single place. -/
theorem exists_pos_centralLValue_with_zero_besselSquare_of_local_obstruction
    {L_val : ℝ} (hL_pos : 0 < L_val) :
    ∃ (φ_V φ_W : (Fin 2 → AddCircle (1 : ℝ)) → ℂ) (α_sharp : Fin 2 → ℂ),
      (∀ v : Fin 2, (α_sharp v).im = 0) ∧
      0 < (α_sharp 0).re ∧
      α_sharp 1 = 0 ∧
      0 < peterssonNormSq
        (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (1 : ℝ)))) φ_V ∧
      0 < peterssonNormSq
        (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (1 : ℝ)))) φ_W ∧
      (normalizedBesselRatio id
          (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (1 : ℝ))))
          (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (1 : ℝ))))
          φ_V φ_W : ℂ) =
        refinedGlobalFactor 1 1 1 1 (L_val : ℂ) α_sharp ∧
      (0 < ((L_val : ℂ)).re ∧
        besselPeriodSquare id
          (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (1 : ℝ))))
          φ_V φ_W = 0) := by
  let φ_V_loc : Fin 2 → AddCircle (1 : ℝ) → ℂ := fun _ ↦ unitAddCircleChar 1
  let φ_W_loc : Fin 2 → AddCircle (1 : ℝ) → ℂ :=
    fun i ↦ if i = 0 then unitAddCircleChar (-1) else unitAddCircleChar 1
  refine ⟨factorizableVec φ_V_loc, factorizableVec φ_W_loc, ![1, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · simp
    · simp
  · simp
  · simp
  · rw [peterssonNormSq_factorizableVec]
    have h1 :
        (∏ v : Fin 2, peterssonNormSq (volume : Measure (AddCircle (1 : ℝ))) (φ_V_loc v)) = 1 := by
      refine Finset.prod_eq_one (fun v _ ↦ ?_)
      exact peterssonNormSq_unitAddCircleChar 1
    rw [h1]
    exact zero_lt_one
  · rw [peterssonNormSq_factorizableVec]
    have h2 :
        (∏ v : Fin 2, peterssonNormSq (volume : Measure (AddCircle (1 : ℝ))) (φ_W_loc v)) = 1 := by
      refine Finset.prod_eq_one (fun v _ ↦ ?_)
      fin_cases v
      · exact peterssonNormSq_unitAddCircleChar (-1)
      · exact peterssonNormSq_unitAddCircleChar 1
    rw [h2]
    exact zero_lt_one
  · have hid : (id : (Fin 2 → AddCircle (1 : ℝ)) → (Fin 2 → AddCircle (1 : ℝ))) =
        diagProdMap (fun _ : Fin 2 ↦ id) :=
      rfl
    rw [hid, normalizedBesselRatio_factorizableVec, refinedGlobalFactor_fin_two_obstructed]
    have hprod0 :
        (∏ v : Fin 2,
          normalizedBesselRatio id
            (volume : Measure (AddCircle (1 : ℝ)))
            (volume : Measure (AddCircle (1 : ℝ)))
            (φ_V_loc v) (φ_W_loc v)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) ?_
      change normalizedBesselRatio id volume volume
          (unitAddCircleChar 1) (unitAddCircleChar 1) = 0
      exact normalizedBesselRatio_unitAddCircleChar_of_add_ne_zero (by decide)
    rw [hprod0, Complex.ofReal_zero]
  · refine ⟨by simpa using hL_pos, ?_⟩
    have hid : (id : (Fin 2 → AddCircle (1 : ℝ)) → (Fin 2 → AddCircle (1 : ℝ))) =
        diagProdMap (fun _ : Fin 2 ↦ id) :=
      rfl
    rw [hid, besselPeriodSquare_factorizableVec]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) ?_
    change besselPeriodSquare id volume (unitAddCircleChar 1) (unitAddCircleChar 1) = 0
    exact besselPeriodSquare_unitAddCircleChar_of_add_ne_zero (by decide)

/-- **Pure Inner Form / Vogan Packet Dichotomy under Positive Central $L$-Value**:
Suppose two global Gross--Prasad triples `(ι, μ_H, μ_G)` and `(ι', μ_H', μ_G')` in the same
global Vogan packet share the global $L$-datum `(C_S, Δ_U, L_Ad_π, L_Ad_σ, L_central)` with
`0 < L_central.re`:
- On the locally obstructed inner form `(ι, μ_H, μ_G)` where `α_sharp v₀ = 0` at some place
  `v₀ ∈ S`, the global Bessel period square vanishes (`besselPeriodSquare = 0`),
- On the distinguished pure inner form `(ι', μ_H', μ_G')` where every local factor satisfies
  `(α_sharp' v).im = 0` and `0 < (α_sharp' v).re`, the global Bessel period is nonzero and
  `0 < besselPeriodSquare`. -/
theorem pure_inner_form_dichotomy_of_pos_centralLValue {S : Type*} [Fintype S]
    {X_H X_G X_H' X_G' : Type*}
    [MeasurableSpace X_H] [MeasurableSpace X_G] [MeasurableSpace X_H'] [MeasurableSpace X_G']
    {ι : X_H → X_G} {μ_H : Measure X_H} {μ_G : Measure X_G}
    {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    {ι' : X_H' → X_G'} {μ_H' : Measure X_H'} {μ_G' : Measure X_G'}
    {φ_V' : X_G' → ℂ} {φ_W' : X_H' → ℂ}
    {C_S Δ_U L_Ad_π L_Ad_σ : ℝ} {L_central : ℂ}
    {α_sharp α_sharp' : S → ℂ} {v₀ : S}
    (hV_pos : 0 < peterssonNormSq μ_G φ_V)
    (hW_pos : 0 < peterssonNormSq μ_H φ_W)
    (hV'_pos : 0 < peterssonNormSq μ_G' φ_V')
    (hW'_pos : 0 < peterssonNormSq μ_H' φ_W')
    (hC : 0 < C_S) (hΔ : 0 < Δ_U) (hAd_π : 0 < L_Ad_π) (hAd_σ : 0 < L_Ad_σ)
    (hL_pos : 0 < L_central.re)
    (hα₀ : α_sharp v₀ = 0)
    (hα'_im : ∀ v : S, (α_sharp' v).im = 0)
    (hα'_pos : ∀ v : S, 0 < (α_sharp' v).re)
    (h_ii_obs : (normalizedBesselRatio ι μ_H μ_G φ_V φ_W : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp)
    (h_ii_dist : (normalizedBesselRatio ι' μ_H' μ_G' φ_V' φ_W' : ℂ) =
      refinedGlobalFactor C_S Δ_U L_Ad_π L_Ad_σ L_central α_sharp') :
    besselPeriodSquare ι μ_H φ_V φ_W = 0 ∧
      0 < besselPeriodSquare ι' μ_H' φ_V' φ_W' ∧
      besselPeriod ι' μ_H' φ_V' φ_W' ≠ 0 := by
  have hobs : besselPeriodSquare ι μ_H φ_V φ_W = 0 :=
    (besselSquare_eq_zero_of_local_obstruction hV_pos hW_pos hα₀ h_ii_obs).1
  obtain ⟨_, _, hpos_iff⟩ :=
    centralLValue_re_nonneg_of_refinedPeriod
      hV'_pos hW'_pos hC hΔ hAd_π hAd_σ hα'_im hα'_pos h_ii_dist
  have hP'_ne : besselPeriod ι' μ_H' φ_V' φ_W' ≠ 0 := hpos_iff.mp hL_pos
  have hB'_pos : 0 < besselPeriodSquare ι' μ_H' φ_V' φ_W' :=
    (besselPeriodSquare_pos_iff ι' μ_H' φ_V' φ_W').mpr hP'_ne
  exact ⟨hobs, hB'_pos, hP'_ne⟩

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity
