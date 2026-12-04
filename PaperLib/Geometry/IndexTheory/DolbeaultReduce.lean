/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultInvariants
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Interpolation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Algebraic Reductions and Flat-Near-Fixed-Point Hermitian Metrics

This module reduces `TauCeti.atiyahBott_holomorphic_lefschetz_fixedPoint` from an arbitrary
finite-dimensional coefficient space `(F, L)` to scalar coefficients `(ℂ, id)`, discharges the
degenerate cases (`IsEmpty M` and `finrank ℂ E = 0`), constructs a smooth `J`-invariant Riemannian
metric that is flat Euclidean in holomorphic chart coordinates on balls around every fixed point,
and transports the theorem across `TauCeti.WithMetric`.

## Main declarations

* `TauCeti.dolbeaultCohomologyFinBasisEquiv`: splits $H^{0,q}_{\bar\partial}(M; F)$ along a
  complex basis of $F$.
* `TauCeti.atiyahBott_of_scalar`: reduces the coefficient-endomorphism theorem to `(ℂ, id)`.
* `TauCeti.atiyahBott_scalar_of_isEmpty`: handles `IsEmpty M`.
* `TauCeti.atiyahBott_scalar_of_finrank_zero`: handles `Module.finrank ℂ E = 0`.
* `TauCeti.exists_flatNearFix_hermitianMetric`: constructs a smooth `J`-invariant Riemannian
  metric flat on holomorphic coordinate balls around every fixed point of `f`.
* `TauCeti.atiyahBott_scalar_of_withMetric`: transports the scalar theorem from `WithMetric g`
  back to `M`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### 1. Coefficient-space reduction `(F, L) → (ℂ, id)` -/

section CoeffReduction

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem dolbeaultCohomology_mapCoeff_add {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] (L₁ L₂ : F →L[ℂ] G) (p q : ℕ) :
    dolbeaultCohomology.mapCoeff (E := E) (M := M) (L₁ + L₂) p q =
      dolbeaultCohomology.mapCoeff L₁ p q + dolbeaultCohomology.mapCoeff L₂ p q := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q a
  rw [dolbeaultCohomology.mapCoeff_mk, LinearMap.add_apply, dolbeaultCohomology.mapCoeff_mk,
    dolbeaultCohomology.mapCoeff_mk, ← map_add]
  congr 1; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext x; ext v
  simp [Dolbeault.closedForms.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

private theorem dolbeaultCohomology_mapCoeff_sum {ι G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] (s : Finset ι) (L : ι → F →L[ℂ] G) (p q : ℕ) :
    dolbeaultCohomology.mapCoeff (E := E) (M := M) (∑ i ∈ s, L i) p q =
      ∑ i ∈ s, dolbeaultCohomology.mapCoeff (L i) p q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q a
    rw [Finset.sum_empty, Finset.sum_empty, LinearMap.zero_apply, dolbeaultCohomology.mapCoeff_mk]
    have hz : Dolbeault.closedForms.mapCoeff (E := E) (M := M) (0 : F →L[ℂ] G) p q φ = 0 := by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext x; ext v
      simp [Dolbeault.closedForms.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rw [hz, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dolbeaultCohomology_mapCoeff_add, ih]

private theorem dolbeaultCohomology_mapCoeff_smul' {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] (c : ℂ) (L : F →L[ℂ] G) (p q : ℕ) :
    dolbeaultCohomology.mapCoeff (E := E) (M := M) (c • L) p q =
      c • dolbeaultCohomology.mapCoeff L p q := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q a
  rw [dolbeaultCohomology.mapCoeff_mk, LinearMap.smul_apply, dolbeaultCohomology.mapCoeff_mk,
    ← map_smul]
  congr 1; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext x; ext v
  simp [Dolbeault.closedForms.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

variable [FiniteDimensional ℂ F]

/-- Linear map on `dolbeaultCohomology` sending a class with coefficients in `F` to its
coordinate tuple with respect to `Module.finBasis ℂ F`. -/
private def dolbeaultCohomology_toPi (p q : ℕ) :
    dolbeaultCohomology E M F p q →ₗ[ℂ]
      (Fin (Module.finrank ℂ F) → dolbeaultCohomology E M ℂ p q) :=
  LinearMap.pi fun i ↦
    dolbeaultCohomology.mapCoeff ((Module.finBasis ℂ F).coord i).toContinuousLinearMap p q

/-- Inverse linear map reconstructing an `F`-valued Dolbeault class from its scalar coordinate
classes. -/
private def dolbeaultCohomology_ofPi (p q : ℕ) :
    (Fin (Module.finrank ℂ F) → dolbeaultCohomology E M ℂ p q) →ₗ[ℂ]
      dolbeaultCohomology E M F p q :=
  ∑ i : Fin (Module.finrank ℂ F),
    (dolbeaultCohomology.mapCoeff
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (Module.finBasis ℂ F i)) p q).comp
      (LinearMap.proj i)

/-- Splitting $H^{p,q}_{\bar\partial}(M; F)$ along a finite complex basis of $F$. -/
def dolbeaultCohomologyFinBasisEquiv (p q : ℕ) :
    dolbeaultCohomology E M F p q ≃ₗ[ℂ]
      (Fin (Module.finrank ℂ F) → dolbeaultCohomology E M ℂ p q) :=
  LinearEquiv.ofLinearMap (dolbeaultCohomology_toPi p q) (dolbeaultCohomology_ofPi p q)
    (by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, dolbeaultCohomology_toPi,
        dolbeaultCohomology_ofPi, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply,
        map_sum]
      rw [Finset.sum_eq_single i]
      · rw [← LinearMap.comp_apply, ← dolbeaultCohomology.mapCoeff_comp]
        have hcomp :
            ((Module.finBasis ℂ F).coord i).toContinuousLinearMap.comp
              ((ContinuousLinearMap.id ℂ ℂ).smulRight (Module.finBasis ℂ F i)) =
              ContinuousLinearMap.id ℂ ℂ := by
          refine ContinuousLinearMap.ext fun z ↦ ?_
          simp
        rw [hcomp, dolbeaultCohomology.mapCoeff_id, LinearMap.id_apply]
      · intro j _ hji
        rw [← LinearMap.comp_apply, ← dolbeaultCohomology.mapCoeff_comp]
        have hcomp :
            ((Module.finBasis ℂ F).coord i).toContinuousLinearMap.comp
              ((ContinuousLinearMap.id ℂ ℂ).smulRight (Module.finBasis ℂ F j)) = 0 := by
          refine ContinuousLinearMap.ext fun z ↦ ?_
          simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
        rw [hcomp]
        have hz := dolbeaultCohomology_mapCoeff_smul' (E := E) (M := M) 0
          (0 : ℂ →L[ℂ] ℂ) p q
        simp only [zero_smul] at hz
        rw [hz, LinearMap.zero_apply]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    (by
      refine LinearMap.ext fun a ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, dolbeaultCohomology_toPi,
        dolbeaultCohomology_ofPi, LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.pi_apply]
      have hsum :
          ∑ i : Fin (Module.finrank ℂ F),
            ((ContinuousLinearMap.id ℂ ℂ).smulRight (Module.finBasis ℂ F i)).comp
              ((Module.finBasis ℂ F).coord i).toContinuousLinearMap =
            ContinuousLinearMap.id ℂ F := by
        ext v
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
        exact (Module.finBasis ℂ F).sum_repr v
      have hmap :
          ∑ i : Fin (Module.finrank ℂ F),
            dolbeaultCohomology.mapCoeff (E := E) (M := M)
              ((ContinuousLinearMap.id ℂ ℂ).smulRight (Module.finBasis ℂ F i)) p q
              (dolbeaultCohomology.mapCoeff
                ((Module.finBasis ℂ F).coord i).toContinuousLinearMap p q a) =
            dolbeaultCohomology.mapCoeff (E := E) (M := M) (ContinuousLinearMap.id ℂ F) p q a := by
        rw [← hsum, dolbeaultCohomology_mapCoeff_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← LinearMap.comp_apply, ← dolbeaultCohomology.mapCoeff_comp]
      rw [hmap, dolbeaultCohomology.mapCoeff_id, LinearMap.id_apply])

private theorem trace_pi_block {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : Fin n → Fin n → ℂ) (T : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (Fin n → V)
        (LinearMap.pi fun i ↦ ∑ j : Fin n, (A i j) • (T.comp (LinearMap.proj j))) =
      (∑ i : Fin n, A i i) * LinearMap.trace ℂ V T := by
  let bV := Module.finBasis ℂ V
  let bPi : Basis (Fin n × Fin (Module.finrank ℂ V)) ℂ (Fin n → V) :=
    (Pi.basis (fun _ : Fin n ↦ bV)).reindex (Equiv.sigmaEquivProd _ _)
  rw [LinearMap.trace_eq_matrix_trace ℂ bPi, Matrix.trace, Fintype.sum_prod_type]
  rw [LinearMap.trace_eq_matrix_trace ℂ bV, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bPi, Basis.coe_reindex,
    Basis.repr_reindex_apply, Function.comp_apply, Equiv.sigmaEquivProd_symm_apply,
    Pi.basis_apply, Pi.basis_repr, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same, map_smul, smul_eq_mul]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Reduction of `atiyahBott_holomorphic_lefschetz_fixedPoint` from `(F, L)` to `(ℂ, id)`. -/
theorem atiyahBott_of_scalar [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (L : F →L[ℂ] F)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1)
    (hscalar :
      (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q)) ∧
        holomorphicLefschetzNumber E f hf hJ =
          ∑ x ∈
            (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
            fixedPointFinset 𝓘(ℝ, E) hf.continuous
              (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
                ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
            (holomorphicFixedPointDet E f x)⁻¹) :
    (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M F 0 q)) ∧
      holomorphicLefschetzNumberCoeff E f hf hJ L =
        ∑ x ∈
          (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
          fixedPointFinset 𝓘(ℝ, E) hf.continuous
            (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
              ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
          LinearMap.trace ℂ F L.toLinearMap / holomorphicFixedPointDet E f x := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · have _ : FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q) := hscalar.1 q
    exact (dolbeaultCohomologyFinBasisEquiv (E := E) (M := M) (F := F) 0 q).symm.finiteDimensional
  · have htr :
        holomorphicLefschetzNumberCoeff E f hf hJ L =
          LinearMap.trace ℂ F L.toLinearMap * holomorphicLefschetzNumber E f hf hJ := by
      rw [holomorphicLefschetzNumberCoeff_def, holomorphicLefschetzNumber_def,
        holomorphicLefschetzNumberCoeff_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have _ : FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q) := hscalar.1 q
      let e := dolbeaultCohomologyFinBasisEquiv (E := E) (M := M) (F := F) 0 q
      let b := Module.finBasis ℂ F
      let A : Fin (Module.finrank ℂ F) → Fin (Module.finrank ℂ F) → ℂ :=
        fun i j ↦ b.coord i (L (b j))
      let T := dolbeaultCohomology.map (E := E) (M := M) (F := ℂ) hf hJ 0 q
      have hconj :
          (e.toLinearMap ∘ₗ
              (dolbeaultCohomology.mapCoeff L 0 q ∘ₗ dolbeaultCohomology.map hf hJ 0 q)) ∘ₗ
              e.symm.toLinearMap =
            LinearMap.pi fun i ↦ ∑ j, A i j • (T.comp (LinearMap.proj j)) := by
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        change dolbeaultCohomology_toPi 0 q
            (dolbeaultCohomology.mapCoeff L 0 q (dolbeaultCohomology.map hf hJ 0 q
              (dolbeaultCohomology_ofPi 0 q v))) i =
          (∑ j, A i j • (T.comp (LinearMap.proj j))) v
        simp only [dolbeaultCohomology_toPi, dolbeaultCohomology_ofPi, LinearMap.pi_apply,
          LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
          map_sum, T]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dolbeaultCohomology.map_mapCoeff (L := (ContinuousLinearMap.id ℂ ℂ).smulRight (b j)),
          ← LinearMap.comp_apply, ← dolbeaultCohomology.mapCoeff_comp,
          ← LinearMap.comp_apply, ← dolbeaultCohomology.mapCoeff_comp]
        have hcomp :
            ((b.coord i).toContinuousLinearMap.comp L).comp
              ((ContinuousLinearMap.id ℂ ℂ).smulRight (b j)) =
              A i j • ContinuousLinearMap.id ℂ ℂ := by
          refine ContinuousLinearMap.ext fun z ↦ ?_
          simp [A, b, smul_eq_mul, mul_comm]
        rw [hcomp, dolbeaultCohomology_mapCoeff_smul', dolbeaultCohomology.mapCoeff_id,
          LinearMap.smul_apply, LinearMap.id_apply]
      have htrace_eq :
          LinearMap.trace ℂ (dolbeaultCohomology E M F 0 q)
              (dolbeaultCohomology.mapCoeff L 0 q ∘ₗ dolbeaultCohomology.map hf hJ 0 q) =
            LinearMap.trace ℂ F L.toLinearMap *
              LinearMap.trace ℂ (dolbeaultCohomology E M ℂ 0 q)
                (dolbeaultCohomology.mapCoeff (ContinuousLinearMap.id ℂ ℂ) 0 q ∘ₗ T) := by
        rw [← LinearMap.trace_conj' _ e, LinearEquiv.conj_apply, hconj, trace_pi_block,
          dolbeaultCohomology.mapCoeff_id, LinearMap.id_comp]
        congr 1
        rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [A, b, LinearMap.toMatrix_apply, Basis.coord_apply]
      rw [htrace_eq]; ring
    rw [htr, hscalar.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (div_eq_mul_inv _ _).symm

end CoeffReduction

/-! ### 2. Degenerate cases: `IsEmpty M` and `Module.finrank ℂ E = 0` -/

section DegenerateCases

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On an empty manifold, every Dolbeault cohomology space vanishes and the fixed-point sum
is `0`. -/
theorem atiyahBott_scalar_of_isEmpty [IsEmpty M]
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1) :
    (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q)) ∧
      holomorphicLefschetzNumber E f hf hJ =
        ∑ x ∈
          (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
          fixedPointFinset 𝓘(ℝ, E) hf.continuous
            (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
              ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
          (holomorphicFixedPointDet E f x)⁻¹ := by
  have hsub : ∀ q, Subsingleton (dolbeaultCohomology E M ℂ 0 q) := fun q ↦ by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 q a
    obtain ⟨ψ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 q b
    congr 1; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext x; exact isEmptyElim x
  refine ⟨fun q ↦ by have _ := hsub q; infer_instance, ?_⟩
  rw [holomorphicLefschetzNumber_def, holomorphicLefschetzNumberCoeff_def]
  have hLHS :
      ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℂ) ^ q *
          LinearMap.trace ℂ (dolbeaultCohomology E M ℂ 0 q)
            (dolbeaultCohomology.mapCoeff (ContinuousLinearMap.id ℂ ℂ) 0 q ∘ₗ
              dolbeaultCohomology.map hf hJ 0 q) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have _ := hsub q
    rw [Subsingleton.elim (dolbeaultCohomology.mapCoeff _ 0 q ∘ₗ _) 0, map_zero, mul_zero]
  have hRHS :
      ∑ x ∈
        (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
        fixedPointFinset 𝓘(ℝ, E) hf.continuous
          (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
            ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
        (holomorphicFixedPointDet E f x)⁻¹ = 0 :=
    Finset.sum_eq_zero fun x _ ↦ isEmptyElim x.1
  rw [hLHS, hRHS]

/-- On a 0-dimensional compact complex manifold (`finrank ℂ E = 0`), `M` is finite discrete and
$L_{\bar\partial}(f) = \#\mathrm{Fix}(f) = \sum_{f(x)=x} 1^{-1}$. -/
theorem atiyahBott_scalar_of_finrank_zero (hdim : Module.finrank ℂ E = 0)
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1) :
    (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q)) ∧
      holomorphicLefschetzNumber E f hf hJ =
        ∑ x ∈
          (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
          fixedPointFinset 𝓘(ℝ, E) hf.continuous
            (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
              ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
          (holomorphicFixedPointDet E f x)⁻¹ := by
  have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hdim
  -- Every chart source is a singleton, so `M` is discrete and hence finite.
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have heq : {x} = (chartAt E x).source := by
      ext y
      simp only [mem_singleton_iff]
      refine ⟨fun hy ↦ hy ▸ mem_chart_source E x, fun hy ↦ ?_⟩
      exact (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _)
    rw [heq]
    exact (chartAt E x).open_source
  have hfinM : Finite M := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  let _ : Fintype M := Fintype.ofFinite M
  -- For `q ≥ 1`, alternating `q`-forms on the zero space `E` vanish.
  have hsub_pos : ∀ q : ℕ, Subsingleton (dolbeaultCohomology E M ℂ 0 (q + 1)) := fun q ↦ by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 (q + 1) a
    obtain ⟨ψ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 (q + 1) b
    congr 1; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext x; ext v
    have _ : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := hsubE
    have hv0 : v = 0 := funext fun i ↦ Subsingleton.elim _ _
    rw [hv0]
    exact (φ.1.1.1 x).map_coord_zero ⟨0, by omega⟩ rfl |>.trans
      ((ψ.1.1.1 x).map_coord_zero ⟨0, by omega⟩ rfl).symm
  -- For `q = 0`, `H^{0,0}(M; ℂ) ≃ₗ[ℂ] (M → ℂ)` since every function on discrete `M` is holomorphic.
  let e0 : dolbeaultCohomology E M ℂ 0 0 ≃ₗ[ℂ] (M → ℂ) :=
    (dolbeaultCohomology.zeroZeroEquiv E M ℂ).trans
      { toFun := fun g x ↦ g x
        invFun := fun g ↦ ⟨g, by
          intro x
          refine (contMDiffAt_const (c := g x)).congr_of_eventuallyEq ?_
          rw [Filter.EventuallyEq, nhds_discrete, eventually_pure]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hfin0 : FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 0) :=
    e0.symm.finiteDimensional
  refine ⟨fun q ↦ ?_, ?_⟩
  · cases q with
    | zero => exact hfin0
    | succ q => have _ := hsub_pos q; infer_instance
  · rw [holomorphicLefschetzNumber_def, holomorphicLefschetzNumberCoeff_def, hdim, zero_add,
      Finset.sum_range_one, pow_zero, one_mul, dolbeaultCohomology.mapCoeff_id, LinearMap.id_comp]
    -- Under `e0`, `dolbeaultCohomology.map hf hJ 0 0` corresponds to precomposition `g ↦ g ∘ f`.
    let pull : (M → ℂ) →ₗ[ℂ] (M → ℂ) :=
      { toFun := fun g x ↦ g (f x)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hconj :
        (e0.toLinearMap ∘ₗ dolbeaultCohomology.map (F := ℂ) hf hJ 0 0) ∘ₗ e0.symm.toLinearMap =
          pull := by
      ext g x
      obtain ⟨φ, hφ⟩ := dolbeaultCohomology.mk_surjective 0 0 (e0.symm g)
      have hg : ∀ y, g y = φ.1.1.1 y 0 := fun y ↦ by
        have h1 : (dolbeaultCohomology.zeroZeroEquiv E M ℂ (dolbeaultCohomology.mk 0 0 φ)) y =
            g y := by
          have := congrFun (congrArg e0 hφ) y
          rw [LinearEquiv.apply_symm_apply] at this
          exact this
        rw [← h1, dolbeaultCohomology.zeroZeroEquiv_mk]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        ← hφ, dolbeaultCohomology.map_mk]
      change dolbeaultCohomology.zeroZeroEquiv E M ℂ
        (dolbeaultCohomology.mk 0 0 (Dolbeault.closedForms.mpullback hf hJ 0 0 φ)) x = g (f x)
      rw [dolbeaultCohomology.zeroZeroEquiv_mk, Dolbeault.closedForms.coe_mpullback,
        SmoothForm.mpullback_apply, hg (f x)]
      congr 1; funext i; exact Fin.elim0 i
    rw [← LinearMap.trace_conj' _ e0, LinearEquiv.conj_apply, hconj]
    -- Trace of `g ↦ g ∘ f` on `M → ℂ` is the number of fixed points of `f`.
    classical
    let bM := Pi.basisFun ℂ M
    rw [LinearMap.trace_eq_matrix_trace ℂ bM, Matrix.trace]
    have htr_pull :
        ∑ x : M, LinearMap.toMatrix bM bM pull x x =
          ((Finset.univ.filter (fun x : M ↦ f x = x)).card : ℂ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [LinearMap.toMatrix_apply, bM, Pi.basisFun_apply, Pi.basisFun_repr, pull,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      split_ifs <;> simp
    simp only [Matrix.diag_apply]
    rw [htr_pull]
    -- Each fixed point has `holomorphicFixedPointDet = 1` on a 0-dimensional tangent space.
    have hdet_one : ∀ x : {x // f x = x}, (holomorphicFixedPointDet E f x)⁻¹ = 1 := fun x ↦ by
      rw [holomorphicFixedPointDet_def]
      have _ : Subsingleton (TangentSpace 𝓘(ℂ, E) x.1) := hsubE
      have h1 : LinearMap.id - fixedPointDerivative 𝓘(ℂ, E) f x = LinearMap.id :=
        LinearMap.ext fun v ↦ Subsingleton.elim _ _
      rw [h1, LinearMap.det_id, inv_one]
    rw [Finset.sum_congr rfl (fun x _ ↦ hdet_one x), Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    have hcard :
        (fixedPointFinset 𝓘(ℝ, E) hf.continuous
          (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
            ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))).card =
          (Finset.univ.filter (fun x : M ↦ f x = x)).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) (fun x _ ↦ ?_) (fun a _ b _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, mem_fixedPointFinset _ _ _ _, rfl⟩
    exact hcard.symm

end DegenerateCases

/-! ### 3. Flat-near-fixed-point smooth Hermitian metric and `WithMetric` transport -/

section FlatNearFixMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The standard real-linear equivalence
`EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n))` sending
`z ↦ (Re z_0, Im z_0, Re z_1, Im z_1, ...)`, which preserves Euclidean inner products and
intertwines multiplication by `i` with an orthogonal rotation. -/
def complexToRealEuclideanCLE (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) := by
  refine LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ WithLp.toLp 2 fun k : Fin (2 * n) ↦
        if k.1 % 2 = 0 then (z ⟨k.1 / 2, by omega⟩).re else (z ⟨k.1 / 2, by omega⟩).im
      invFun := fun x ↦ WithLp.toLp 2 fun j : Fin n ↦
        ⟨x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩⟩
      map_add' := fun z w ↦ by
        ext k
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext k
        simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul]
        split_ifs <;> simp
      left_inv := fun z ↦ by
        ext j
        apply Complex.ext
        · simp [Nat.mul_div_right _ (by decide : 0 < 2)]
        · have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
          have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
          simp [hmod, hdiv]
      right_inv := fun x ↦ by
        ext k
        dsimp only
        split_ifs with hk
        · exact congrArg x (Fin.ext (by omega : 2 * (k.1 / 2) = k.1))
        · exact congrArg x (Fin.ext (by omega : 2 * (k.1 / 2) + 1 = k.1)) }

theorem complexToRealEuclideanCLE_inner_smul_I (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    Inner.inner ℝ (complexToRealEuclideanCLE n (Complex.I • z))
        (complexToRealEuclideanCLE n (Complex.I • w)) =
      Inner.inner ℝ (complexToRealEuclideanCLE n z) (complexToRealEuclideanCLE n w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hpair (u v : EuclideanSpace ℂ (Fin n)) :
      ∑ k : Fin (2 * n),
          (complexToRealEuclideanCLE n u) k * (complexToRealEuclideanCLE n v) k =
        ∑ j : Fin n, ((u j).re * (v j).re + (u j).im * (v j).im) := by
    let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
      { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
        left_inv := fun ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ ↦ by
          ext
          · change (2 * j + r) / 2 = j; omega
          · change (2 * j + r) % 2 = r; omega
        right_inv := fun ⟨k, hk⟩ ↦ by ext; change 2 * (k / 2) + k % 2 = k; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
    have h1d : (2 * j.1 + 1) / 2 = j.1 := by omega
    simp [e, complexToRealEuclideanCLE, h1, h1d]
  rw [hpair, hpair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

/-- The flat Euclidean inner product on `E` pulled back via `complexToRealEuclideanCLE n ∘ eE`. -/
def flatEuclideanForm {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let T : E →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    (complexToRealEuclideanCLE n).toContinuousLinearMap.comp
      (eE.toContinuousLinearMap.restrictScalars ℝ)
  (innerSL ℝ).bilinearComp T T

@[simp]
theorem flatEuclideanForm_apply {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (v w : E) :
    flatEuclideanForm eE v w =
      Inner.inner ℝ (complexToRealEuclideanCLE n (eE v)) (complexToRealEuclideanCLE n (eE w)) := by
  rfl

theorem flatEuclideanForm_smul_I {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (v w : E) :
    flatEuclideanForm eE (Complex.I • v) (Complex.I • w) = flatEuclideanForm eE v w := by
  simp only [flatEuclideanForm_apply, map_smul]
  exact complexToRealEuclideanCLE_inner_smul_I n (eE v) (eE w)

section ChartBalls

variable [TopologicalSpace M] [ChartedSpace E M]

/-- A smooth chart ball `B_ρ(x)` inside `(chartAt E x).source` measured in the Euclidean norm of
`eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)`. -/
def holoChartBall {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x : M) (r : ℝ) : Set M :=
  (chartAt E x).source ∩ (chartAt E x) ⁻¹' (eE ⁻¹' ball (eE (chartAt E x x)) r)

theorem isOpen_holoChartBall {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x : M) (r : ℝ) :
    IsOpen (holoChartBall eE x r) :=
  (chartAt E x).continuousOn_toFun.isOpen_inter_preimage (chartAt E x).open_source
    (isOpen_ball.preimage eE.continuous)

theorem mem_holoChartBall_self {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x : M) {r : ℝ}
    (hr : 0 < r) : x ∈ holoChartBall eE x r :=
  ⟨mem_chart_source E x, by simp [mem_ball_self hr]⟩

theorem holoChartBall_subset_source {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x : M)
    (r : ℝ) : holoChartBall eE x r ⊆ (chartAt E x).source :=
  inter_subset_left

theorem holoChartBall_mono {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x : M)
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : holoChartBall eE x r₁ ⊆ holoChartBall eE x r₂ :=
  inter_subset_inter_right _ (preimage_mono (preimage_mono (ball_subset_ball h)))

end ChartBalls

variable [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The flat bilinear form pulled back along the preferred tangent trivialization at `x`. -/
def localFlatChartForm {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x p : M) :
    TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p)).comp
    ((flatEuclideanForm eE).comp
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p))

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
@[simp]
theorem localFlatChartForm_apply {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x p : M)
    (v w : TangentSpace 𝓘(ℝ, E) p) :
    localFlatChartForm eE x p v w =
      flatEuclideanForm eE
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p v)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p w) := by rfl

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private theorem trivializationAt_tangentSpace_ofComplexManifold (x p : M)
    (hp : p ∈ (chartAt E x).source) (v : TangentSpace 𝓘(ℝ, E) p) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p
        ((ofComplexManifold E M).toEndomorphism p v) =
      Complex.I • (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p v := by
  have hp' : p ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := hp
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hp',
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hp']
  let vE : E := v
  have hv : ((ofComplexManifold E M).toEndomorphism p v : E) = Complex.I • vE :=
    ofComplexManifold_apply (E := E) p vE
  change tangentCoordChange 𝓘(ℝ, E) p x p ((ofComplexManifold E M).toEndomorphism p v : E) =
    Complex.I • tangentCoordChange 𝓘(ℝ, E) p x p vE
  rw [hv]
  exact tangentCoordChange_smul (𝕜 := ℝ) (𝕜' := ℂ) (x := p) (y := x) (z := p)
    ⟨mem_chart_source E p, hp⟩ Complex.I vE

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
theorem localFlatChartForm_ofComplexManifold {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x p : M) (hp : p ∈ (chartAt E x).source) (v w : TangentSpace 𝓘(ℝ, E) p) :
    localFlatChartForm eE x p ((ofComplexManifold E M).toEndomorphism p v)
        ((ofComplexManifold E M).toEndomorphism p w) =
      localFlatChartForm eE x p v w := by
  simp only [localFlatChartForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rw [trivializationAt_tangentSpace_ofComplexManifold x p hp v,
    trivializationAt_tangentSpace_ofComplexManifold x p hp w]
  exact flatEuclideanForm_smul_I eE _ _

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private theorem ofComplexManifold_toEndomorphism_sq (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    (ofComplexManifold E M).toEndomorphism p ((ofComplexManifold E M).toEndomorphism p v) = -v := by
  let vE : E := v
  have h1 : ((ofComplexManifold E M).toEndomorphism p v : E) = Complex.I • vE :=
    ofComplexManifold_apply (E := E) p vE
  have h2 : ((ofComplexManifold E M).toEndomorphism p (Complex.I • vE : E) : E) =
      Complex.I • (Complex.I • vE) :=
    ofComplexManifold_apply (E := E) p (Complex.I • vE)
  change ((ofComplexManifold E M).toEndomorphism p
    ((ofComplexManifold E M).toEndomorphism p v : E) : E) = -vE
  rw [h1, h2, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Averaging any smooth Riemannian metric on the real tangent bundle of a complex manifold with
its `J`-translate produces a smooth `J`-invariant Riemannian metric. -/
private def hermitianAverageTangent
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let J := ofComplexManifold E M
  let J_equiv (p : M) : TangentSpace 𝓘(ℝ, E) p ≃L[ℝ] TangentSpace 𝓘(ℝ, E) p :=
    ContinuousLinearEquiv.equivOfInverse (J.toEndomorphism p) (-J.toEndomorphism p)
      (fun v ↦ by
        rw [_root_.neg_apply, ofComplexManifold_toEndomorphism_sq, _root_.neg_neg])
      (fun v ↦ by
        rw [_root_.neg_apply, map_neg, ofComplexManifold_toEndomorphism_sq, _root_.neg_neg])
  let gJ := g.pullbackBundleEquiv J_equiv
    (J.toEndomorphism.contMDiff.congr fun x ↦
      TotalSpace.ext rfl (heq_of_eq (ContinuousLinearMap.ext fun _ ↦ rfl)))
  g.convexCombination gJ ⟨(2 : ℝ)⁻¹, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

omit [CompactSpace M] [T2Space M] in
private theorem hermitianAverageTangent_inner
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (p : M) (v w : TangentSpace 𝓘(ℝ, E) p) :
    (hermitianAverageTangent g).inner p v w =
      (2 : ℝ)⁻¹ * (g.inner p v w +
        g.inner p ((ofComplexManifold E M).toEndomorphism p v)
          ((ofComplexManifold E M).toEndomorphism p w)) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  unfold hermitianAverageTangent
  dsimp only
  rw [ContMDiffRiemannianMetric.convexCombination_inner,
    ContMDiffRiemannianMetric.pullbackBundleEquiv_inner]
  change (1 - (2 : ℝ)⁻¹) * g.inner p v w +
      (2 : ℝ)⁻¹ * g.inner p ((ofComplexManifold E M).toEndomorphism p v)
        ((ofComplexManifold E M).toEndomorphism p w) = _
  ring

omit [CompactSpace M] [T2Space M] in
private theorem hermitianAverageTangent_J_inv
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (p : M) (v w : TangentSpace 𝓘(ℝ, E) p) :
    (hermitianAverageTangent g).inner p
        ((ofComplexManifold E M).toEndomorphism p v)
        ((ofComplexManifold E M).toEndomorphism p w) =
      (hermitianAverageTangent g).inner p v w := by
  rw [hermitianAverageTangent_inner, hermitianAverageTangent_inner,
    ofComplexManifold_toEndomorphism_sq, ofComplexManifold_toEndomorphism_sq,
    map_neg, map_neg, _root_.neg_apply, _root_.neg_neg]
  ring

omit [CompactSpace M] in
/-- Glue the flat Euclidean chart metric at `x` onto an existing smooth `J`-invariant metric `g`
inside `holoChartBall eE x (4 * r)` so the resulting metric agrees with `g` outside
`holoChartBall eE x (4 * r)` and equals `localFlatChartForm eE x` on
`holoChartBall eE x (3 * r)`. -/
private theorem glue_flat_chart_metric {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p))
    (hgJ : ∀ p v w,
      g.inner p ((ofComplexManifold E M).toEndomorphism p v)
        ((ofComplexManifold E M).toEndomorphism p w) = g.inner p v w)
    (x : M) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (eE (chartAt E x x)) (4 * r) ⊆ eE '' (chartAt E x).target) :
    ∃ g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p),
      (∀ p v w,
        g'.inner p ((ofComplexManifold E M).toEndomorphism p v)
          ((ofComplexManifold E M).toEndomorphism p w) = g'.inner p v w) ∧
      (∀ p ∉ holoChartBall eE x (4 * r), g'.inner p = g.inner p) ∧
      (∀ p ∈ holoChartBall eE x (3 * r), g'.inner p = localFlatChartForm eE x p) := by
  classical
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  -- Build a smooth bump function `b` on `EuclideanSpace ℂ (Fin n)` equal to `1` on radius `3 * r`
  -- and supported in radius `3.5 * r < 4 * r`.
  let b : ContDiffBump (eE (chartAt E x x)) :=
    ⟨3 * r, (7 / 2 : ℝ) * r, by linarith, by linarith⟩
  let ρ : M → ℝ := fun p ↦
    if p ∈ (chartAt E x).source then b (eE (chartAt E x p)) else 0
  have hρ_zero_outside : ∀ p ∉ holoChartBall eE x ((7 / 2 : ℝ) * r), ρ p = 0 := by
    intro p hp
    by_cases hps : p ∈ (chartAt E x).source
    · simp only [ρ, hps, ↓reduceIte]
      have hnot : eE (chartAt E x p) ∉ ball (eE (chartAt E x x)) b.rOut := fun hmem ↦
        hp ⟨hps, hmem⟩
      exact b.zero_of_le_dist (not_lt.mp (by simpa [mem_ball] using hnot))
    · simp [ρ, hps]
  have hρ_one_inside : ∀ p ∈ holoChartBall eE x (3 * r), ρ p = 1 := by
    intro p hp
    simp only [ρ, hp.1]
    exact b.one_of_mem_closedBall (ball_subset_closedBall hp.2)
  have hρ_nonneg : ∀ p, 0 ≤ ρ p := fun p ↦ by
    dsimp [ρ]; split_ifs; exacts [b.nonneg, le_rfl]
  have hρ_le_one : ∀ p, ρ p ≤ 1 := fun p ↦ by
    dsimp [ρ]; split_ifs; exacts [b.le_one, zero_le_one]
  -- Closed ball of radius `7/2 * r` inside `(chartAt E x).source` is compact and in `source`.
  have hclosed_sub : closedBall (eE (chartAt E x x)) ((7 / 2 : ℝ) * r) ⊆
      eE '' (chartAt E x).target :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  let K : Set M := (chartAt E x).source ∩ (chartAt E x) ⁻¹' (eE ⁻¹'
    closedBall (eE (chartAt E x x)) ((7 / 2 : ℝ) * r))
  have hK_compact : IsCompact K := by
    have hK_eq : K = (chartAt E x).symm '' (eE.symm ''
        closedBall (eE (chartAt E x x)) ((7 / 2 : ℝ) * r)) := by
      ext p
      constructor
      · intro ⟨hps, hpball⟩
        refine ⟨chartAt E x p, ⟨eE (chartAt E x p), hpball, eE.symm_apply_apply _⟩,
          (chartAt E x).left_inv hps⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have hyt : eE.symm z ∈ (chartAt E x).target := by
          obtain ⟨w, hw, hwe⟩ := hclosed_sub hz
          simpa [← hwe] using hw
        exact ⟨(chartAt E x).map_target hyt, by
          simp [(chartAt E x).right_inv hyt, hz]⟩
    rw [hK_eq]
    have hsub_t : eE.symm '' closedBall (eE (chartAt E x x)) ((7 / 2 : ℝ) * r) ⊆
        (chartAt E x).target := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hclosed_sub hz
      simpa [← hwe] using hw
    exact ((isCompact_closedBall _ _).image eE.symm.continuous).image_of_continuousOn
      ((chartAt E x).continuousOn_invFun.mono hsub_t)
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hρ_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ := by
    intro p
    by_cases hps : p ∈ (chartAt E x).source
    · have hcont : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun q ↦ b (eE (chartAt E x q))) p := by
        have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x) p :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hps
        have h2 : ContDiff ℝ ∞ (fun z : E ↦ b (eE z)) :=
          b.contDiff.comp (eE.toContinuousLinearMap.restrictScalars ℝ).contDiff
        exact h2.contMDiff.contMDiffAt.comp p h1
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt E x).open_source.mem_nhds hps] with q hq
      simp [ρ, hq]
    · have hpK : p ∉ K := fun hpK ↦ hps hpK.1
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hpK] with q hq
      exact hρ_zero_outside q fun hqb ↦ hq ⟨hqb.1, ball_subset_closedBall hqb.2⟩
  -- Define the blended bilinear section `s(p) = (1 - ρ p) g(p) + ρ p g_flat(p)`.
  let s : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
    fun p ↦ if p ∈ (chartAt E x).source then
      (1 - ρ p) • g.inner p + ρ p • localFlatChartForm eE x p
    else g.inner p
  have hs_eq_g : ∀ p ∉ K, s p = g.inner p := fun p hp ↦ by
    by_cases hps : p ∈ (chartAt E x).source
    · have hρ0 : ρ p = 0 := hρ_zero_outside p fun hqb ↦ hp ⟨hqb.1, ball_subset_closedBall hqb.2⟩
      simp [s, hps, hρ0]
    · simp [s, hps]
  have hs_cont : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M ↦ (⟨p, s p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ))) := by
    intro p
    by_cases hps : p ∈ (chartAt E x).source
    · have hflat : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun q ↦ (⟨q, localFlatChartForm eE x q⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ))) p := by
        have h_on := Manifold.contMDiffOn_trivializationAt_pullbackForm
          (IB := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) (F := E) (E := TangentSpace 𝓘(ℝ, E))
          (flatEuclideanForm eE) x
        exact h_on.contMDiffAt ((chartAt E x).open_source.mem_nhds hps)
      have h1sub : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q ↦ 1 - ρ q) p :=
        ((contMDiff_const (c := (1 : ℝ))).sub hρ_smooth).contMDiffAt
      have hblend : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun q ↦ (⟨q, (1 - ρ q) • g.inner q + ρ q • localFlatChartForm eE x q⟩ :
            TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
              (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ))) p :=
        (h1sub.smul_section (g.contMDiff p)).add_section (hρ_smooth.contMDiffAt.smul_section hflat)
      refine hblend.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt E x).open_source.mem_nhds hps] with q hq
      exact TotalSpace.ext rfl (heq_of_eq (by simp [s, hq]))
    · have hpK : p ∉ K := fun hpK ↦ hps hpK.1
      refine (g.contMDiff p).congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hpK] with q hq
      exact TotalSpace.ext rfl (heq_of_eq (hs_eq_g q hq))
  let hs_smooth : ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ) :=
    ⟨s, hs_cont⟩
  -- Verify symmetry and positive definiteness pointwise.
  have hflat_pos : ∀ p ∈ (chartAt E x).source, ∀ v : TangentSpace 𝓘(ℝ, E) p,
      v ≠ 0 → 0 < localFlatChartForm eE x p v v := by
    intro p hp v hv
    simp only [localFlatChartForm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, flatEuclideanForm_apply]
    have hL : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p v ≠ 0 := by
      have hp' : p ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := hp
      intro h0
      apply hv
      rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_continuousLinearMapAt (R := ℝ)
        hp' v, h0, map_zero]
    have hT : complexToRealEuclideanCLE n
        (eE ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ p v)) ≠ 0 :=
      fun h0 ↦ hL (eE.injective ((complexToRealEuclideanCLE n).injective (by simpa using h0)))
    exact real_inner_self_pos.mpr hT
  have hflat_symm : ∀ p v w, localFlatChartForm eE x p v w = localFlatChartForm eE x p w v := by
    intro p v w
    simp only [localFlatChartForm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, flatEuclideanForm_apply]
    exact real_inner_comm _ _
  have hpd :
      hs_smooth ∈ TauCeti.Manifold.positiveDefiniteBilinearSections 𝓘(ℝ, E) ∞ E
        (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p) :=
    (TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2 ⟨
      (TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun p v w ↦ by
        change s p v w = s p w v
        dsimp [s]; split_ifs
        · simp [g.symm p v w, hflat_symm p v w]
        · exact g.symm p v w,
      fun p v hv ↦ by
        change 0 < s p v v
        dsimp [s]; split_ifs with hps
        · simp only [add_apply, smul_apply, smul_eq_mul]
          have hgpos := g.pos p v hv
          have hfpos := hflat_pos p hps v hv
          have h0 := hρ_nonneg p
          have h1 := hρ_le_one p
          rcases eq_or_lt_of_le h0 with hρ0 | hρpos
          · rw [← hρ0]; linarith
          · nlinarith
        · exact g.pos p v hv⟩
  let g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p) :=
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection hs_smooth hpd
  have hg'_inner : ∀ p, g'.inner p = s p := fun p ↦ by
    ext v w
    exact ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner hs_smooth hpd p v w
  refine ⟨g', fun p v w ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hg'_inner p]
    dsimp [s]; split_ifs with hps
    · simp only [add_apply, smul_apply, smul_eq_mul,
        hgJ p v w, localFlatChartForm_ofComplexManifold eE x p hps v w]
    · exact hgJ p v w
  · rw [hg'_inner p]
    exact hs_eq_g p fun hpK ↦ hp ⟨hpK.1,
      (closedBall_subset_ball (by linarith : (7 / 2 : ℝ) * r < 4 * r)) hpK.2⟩
  · rw [hg'_inner p]
    have hρ1 := hρ_one_inside p hp
    simp [s, hp.1, hρ1]

/-- **Existence of a flat-near-Fix smooth Hermitian metric.** Given a compact Hausdorff complex
manifold `M` with `n = finrank ℂ E`, a `ℂ`-linear equivalence
`eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)`, and a continuous self-map `f` with finite fixed-point
set `S`, there exist a smooth `J`-invariant Riemannian metric `g` and positive radii
`rIn, rOut : M → ℝ` with `rIn x ≤ rOut x` such that the chart balls `B_{4 rOut x}(x)` around
`x ∈ S` are pairwise disjoint, `f(B_{rIn x}(x)) ⊆ B_{rOut x}(x)`, and `g` equals the flat
Euclidean chart metric on `B_{3 rOut x}(x)` for every `x ∈ S`. -/
theorem exists_flatNearFix_hermitianMetric {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (f : M → M) (hf : Continuous f) (S : Finset M) (hS : ∀ x ∈ S, f x = x) :
    ∃ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p))
      (rIn rOut : M → ℝ),
      (∀ p v w,
        g.inner p ((ofComplexManifold E M).toEndomorphism p v)
          ((ofComplexManifold E M).toEndomorphism p w) = g.inner p v w) ∧
      (∀ x ∈ S, 0 < rIn x ∧ rIn x ≤ rOut x) ∧
      (∀ x ∈ S, closedBall (eE (chartAt E x x)) (4 * rOut x) ⊆ eE '' (chartAt E x).target) ∧
      (S : Set M).PairwiseDisjoint (fun x ↦ holoChartBall eE x (4 * rOut x)) ∧
      (∀ x ∈ S, f '' holoChartBall eE x (rIn x) ⊆ holoChartBall eE x (rOut x)) ∧
      (∀ x ∈ S, ∀ p ∈ holoChartBall eE x (3 * rOut x),
        g.inner p = localFlatChartForm eE x p) := by
  classical
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  -- Step 1: Choose pairwise disjoint open neighborhoods `U x` separating points of `S`.
  have hpair_open : ∃ U : M → Set M, (∀ x ∈ S, IsOpen (U x) ∧ x ∈ U x) ∧
      (S : Set M).PairwiseDisjoint U := by
    have hdisj : ∀ x y : M, x ≠ y →
        ∃ W₁ W₂ : Set M, IsOpen W₁ ∧ IsOpen W₂ ∧ x ∈ W₁ ∧ y ∈ W₂ ∧ Disjoint W₁ W₂ :=
      fun _ _ hxy ↦ t2_separation hxy
    choose W₁ W₂ hW₁ hW₂ hxW hyW hdW using hdisj
    refine ⟨fun x ↦
        (⋂ y ∈ S, ⋂ (hxy : x ≠ y), W₁ x y hxy) ∩
        (⋂ y ∈ S, ⋂ (hyx : y ≠ x), W₂ y x hyx), ?_, ?_⟩
    · intro x _
      refine ⟨(isOpen_biInter_finset fun y _ ↦ isOpen_iInter_of_finite fun hxy ↦
          hW₁ x y hxy).inter
        (isOpen_biInter_finset fun y _ ↦ isOpen_iInter_of_finite fun hyx ↦
          hW₂ y x hyx), ?_⟩
      simp only [mem_inter_iff, mem_iInter]
      exact ⟨fun y _ hxy ↦ hxW x y hxy, fun y _ hyx ↦ hyW y x hyx⟩
    · intro x hx y hy hxy
      refine (hdW x y hxy).mono ?_ ?_
      · exact inter_subset_left.trans (iInter₂_subset_of_subset y hy (iInter_subset _ hxy))
      · exact inter_subset_right.trans (iInter₂_subset_of_subset x hx (iInter_subset _ hxy))
  obtain ⟨U, hU, hU_disj⟩ := hpair_open
  -- Step 2: Inside each `U x`, pick `rOut x > 0` and `0 < rIn x ≤ rOut x`.
  have hrad : ∀ x ∈ S, ∃ rIn rOut : ℝ, (0 < rIn ∧ rIn ≤ rOut) ∧
      closedBall (eE (chartAt E x x)) (4 * rOut) ⊆ eE '' (chartAt E x).target ∧
      holoChartBall eE x (4 * rOut) ⊆ U x ∧
      f '' holoChartBall eE x rIn ⊆ holoChartBall eE x rOut := by
    intro x hx
    have hopen_tgt : IsOpen (eE '' (chartAt E x).target) := by
      have : eE '' (chartAt E x).target = eE.symm ⁻¹' (chartAt E x).target := by
        ext z
        exact ⟨fun ⟨w, hw, hwe⟩ ↦ by simpa [← hwe] using hw,
          fun hz ↦ ⟨eE.symm z, hz, eE.apply_symm_apply z⟩⟩
      rw [this]
      exact (chartAt E x).open_target.preimage eE.symm.continuous
    have hmem_tgt : eE (chartAt E x x) ∈ eE '' (chartAt E x).target :=
      ⟨chartAt E x x, mem_chart_target E x, rfl⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := nhds_basis_closedBall.mem_iff.mp (hopen_tgt.mem_nhds hmem_tgt)
    have hcont_symm : ContinuousAt ((chartAt E x).symm ∘ eE.symm) (eE (chartAt E x x)) := by
      have h1 : ContinuousAt (chartAt E x).symm (eE.symm (eE (chartAt E x x))) := by
        rw [eE.symm_apply_apply]
        exact (chartAt E x).continuousAt_symm (mem_chart_target E x)
      exact h1.comp eE.symm.continuous.continuousAt
    have hval_symm : ((chartAt E x).symm ∘ eE.symm) (eE (chartAt E x x)) = x := by
      simp [(chartAt E x).left_inv (mem_chart_source E x)]
    have hpre_U : ((chartAt E x).symm ∘ eE.symm) ⁻¹' U x ∈ 𝓝 (eE (chartAt E x x)) :=
      hcont_symm.preimage_mem_nhds (hval_symm.symm ▸ (hU x hx).1.mem_nhds (hU x hx).2)
    obtain ⟨r₂, hr₂, hball₂⟩ := nhds_basis_ball.mem_iff.mp hpre_U
    let rOut := min (r₁ / 4) (r₂ / 4)
    have hrOut : 0 < rOut := lt_min (by linarith) (by linarith)
    have hrOut_tgt : closedBall (eE (chartAt E x x)) (4 * rOut) ⊆ eE '' (chartAt E x).target :=
      (closedBall_subset_closedBall (by
        have : rOut ≤ r₁ / 4 := min_le_left _ _
        linarith)).trans hball₁
    have hrOut_U : holoChartBall eE x (4 * rOut) ⊆ U x := by
      intro p hp
      have hmem : eE (chartAt E x p) ∈ ball (eE (chartAt E x x)) r₂ :=
        ball_subset_ball (by
          have : rOut ≤ r₂ / 4 := min_le_right _ _
          linarith) hp.2
      have := hball₂ hmem
      simpa [(chartAt E x).left_inv hp.1] using this
    have hf_nhds : f ⁻¹' holoChartBall eE x rOut ∈ 𝓝 x := by
      have hopenO := isOpen_holoChartBall eE x rOut
      have hmemO : f x ∈ holoChartBall eE x rOut := by
        rw [hS x hx]; exact mem_holoChartBall_self eE x hrOut
      exact hf.continuousAt.preimage_mem_nhds (hopenO.mem_nhds hmemO)
    have hpre_f : ((chartAt E x).symm ∘ eE.symm) ⁻¹' (f ⁻¹' holoChartBall eE x rOut) ∈
        𝓝 (eE (chartAt E x x)) :=
      hcont_symm.preimage_mem_nhds (hval_symm.symm ▸ hf_nhds)
    obtain ⟨r₃, hr₃, hball₃⟩ := nhds_basis_ball.mem_iff.mp hpre_f
    let rIn := min r₃ rOut
    have hrIn_pos : 0 < rIn := lt_min hr₃ hrOut
    refine ⟨rIn, rOut, ⟨hrIn_pos, min_le_right _ _⟩, hrOut_tgt, hrOut_U, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hmem : eE (chartAt E x p) ∈ ball (eE (chartAt E x x)) r₃ :=
      ball_subset_ball (min_le_left _ _) hp.2
    have := hball₃ hmem
    simpa [(chartAt E x).left_inv hp.1] using this
  let rIn : M → ℝ := fun x ↦ if hx : x ∈ S then (hrad x hx).choose else 1
  let rOut : M → ℝ := fun x ↦ if hx : x ∈ S then (hrad x hx).choose_spec.choose else 1
  have hr_spec : ∀ x ∈ S, (0 < rIn x ∧ rIn x ≤ rOut x) ∧
      closedBall (eE (chartAt E x x)) (4 * rOut x) ⊆ eE '' (chartAt E x).target ∧
      holoChartBall eE x (4 * rOut x) ⊆ U x ∧
      f '' holoChartBall eE x (rIn x) ⊆ holoChartBall eE x (rOut x) := fun x hx ↦ by
    simpa [rIn, rOut, hx] using (hrad x hx).choose_spec.choose_spec
  have hB_disj : (S : Set M).PairwiseDisjoint (fun x ↦ holoChartBall eE x (4 * rOut x)) := by
    intro x hx y hy hxy
    exact (hU_disj hx hy hxy).mono (hr_spec x hx).2.2.1 (hr_spec y hy).2.2.1
  -- Step 3: Start from any smooth `J`-invariant metric on `M`.
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞))
    (F := E) (E := fun p : M ↦ TangentSpace 𝓘(ℝ, E) p)
  let g_init := hermitianAverageTangent g₀
  -- Step 4: Glue the flat chart metric on each `x ∈ T` inductively for `T ⊆ S`.
  have hglue : ∀ T : Finset M, T ⊆ S →
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p),
        (∀ p v w,
          g.inner p ((ofComplexManifold E M).toEndomorphism p v)
            ((ofComplexManifold E M).toEndomorphism p w) = g.inner p v w) ∧
        (∀ x ∈ T, ∀ p ∈ holoChartBall eE x (3 * rOut x),
          g.inner p = localFlatChartForm eE x p) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨g_init, hermitianAverageTangent_J_inv g₀, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    | insert a T ha ih =>
      intro hTS
      have haS : a ∈ S := hTS (Finset.mem_insert_self a T)
      obtain ⟨gT, hgTJ, hgTflat⟩ := ih (Finset.Subset.trans (Finset.subset_insert a T) hTS)
      have ha_pos : 0 < rOut a := lt_of_lt_of_le (hr_spec a haS).1.1 (hr_spec a haS).1.2
      obtain ⟨g', hg'J, hg'out, hg'in⟩ :=
        glue_flat_chart_metric eE gT hgTJ a ha_pos (hr_spec a haS).2.1
      refine ⟨g', hg'J, fun x hx p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact hg'in p hp
      · have hxS : x ∈ S := hTS (Finset.mem_insert_of_mem hxT)
        have hax : a ≠ x := fun h ↦ ha (h ▸ hxT)
        have hp_not_a : p ∉ holoChartBall eE a (4 * rOut a) := by
          intro hpa
          have hp4 : p ∈ holoChartBall eE x (4 * rOut x) :=
            holoChartBall_mono eE x (by
              have hxpos : 0 < rOut x := lt_of_lt_of_le (hr_spec x hxS).1.1 (hr_spec x hxS).1.2
              linarith) hp
          exact Set.disjoint_left.mp (hB_disj haS hxS hax) hpa hp4
        rw [hg'out p hp_not_a]
        exact hgTflat x hxT p hp
  obtain ⟨g, hgJ, hgflat⟩ := hglue S Finset.Subset.rfl
  exact ⟨g, rIn, rOut, hgJ, fun x hx ↦ (hr_spec x hx).1, fun x hx ↦ (hr_spec x hx).2.1,
    hB_disj, fun x hx ↦ (hr_spec x hx).2.2.2, hgflat⟩

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
/-- The complex manifold structure on `WithMetric g` pulled back from `M`. -/
theorem withMetricIsManifoldComplex
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p)) :
    IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) :=
  (WithMetric.homeomorph g).pullback_isManifold 𝓘(ℂ, E) ∞

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
theorem withMetric_mdifferentiable_ofWithMetric_complex
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p)) :
    let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (WithMetric.ofWithMetric : WithMetric g → M) := by
  let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
  have hd : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (WithMetric.ofWithMetric : WithMetric g → M) := by
    have hcoe := (WithMetric.homeomorph g).coe_pullbackDiffeomorph 𝓘(ℂ, E) ∞
    rw [WithMetric.coe_homeomorph] at hcoe
    exact hcoe ▸ ((WithMetric.homeomorph g).pullbackDiffeomorph 𝓘(ℂ, E) ∞).contMDiff
  exact hd.mdifferentiable (by simp)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
theorem withMetric_mdifferentiable_toWithMetric_complex
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p)) :
    let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (WithMetric.toWithMetric g) := by
  let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
  have hd : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (WithMetric.toWithMetric g) := by
    have hcoe := (WithMetric.homeomorph g).coe_pullbackDiffeomorph_symm 𝓘(ℂ, E) ∞
    rw [WithMetric.coe_homeomorph_symm] at hcoe
    exact hcoe ▸ ((WithMetric.homeomorph g).pullbackDiffeomorph 𝓘(ℂ, E) ∞).symm.contMDiff
  exact hd.mdifferentiable (by simp)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
theorem withMetric_holomorphicFixedPointDet
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p))
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (x : WithMetric g) (hx : WithMetric.toWithMetric g (f x.ofWithMetric) = x) :
    let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
    let f' : WithMetric g → WithMetric g :=
      fun p ↦ WithMetric.toWithMetric g (f p.ofWithMetric)
    holomorphicFixedPointDet E f' ⟨x, hx⟩ =
      holomorphicFixedPointDet E f ⟨x.ofWithMetric, congrArg WithMetric.ofWithMetric hx⟩ := by
  let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
  let f' : WithMetric g → WithMetric g := fun p ↦ WithMetric.toWithMetric g (f p.ofWithMetric)
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f' :=
    WithMetric.contMDiff_toWithMetric.comp (hf.comp WithMetric.contMDiff_ofWithMetric)
  have hmfC : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f' x = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x.ofWithMetric := by
    have hW1 : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x f' =
        writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x.ofWithMetric f := by
      funext z
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, WithMetric.chartAt_eq,
        Homeomorph.transOpenPartialHomeomorph_apply,
        Homeomorph.transOpenPartialHomeomorph_symm_apply,
        WithMetric.coe_homeomorph, WithMetric.coe_homeomorph_symm, f',
        WithMetric.ofWithMetric_toWithMetric]
    have h1 : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x.ofWithMetric
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x.ofWithMetric) :=
      ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.ofWithMetric).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) f' x
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x.ofWithMetric) := by
      refine ⟨hf'.continuous.continuousAt, ?_⟩
      have hchart :
          extChartAt 𝓘(ℂ, E) x x = extChartAt 𝓘(ℂ, E) x.ofWithMetric x.ofWithMetric := by
        simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
          WithMetric.chartAt_eq, Homeomorph.transOpenPartialHomeomorph_apply,
          WithMetric.coe_homeomorph]
        rfl
      rw [hW1, hchart]
      exact h1.2
    exact h2.mfderiv
  have hfp :
      (fixedPointDerivative 𝓘(ℂ, E) f' ⟨x, hx⟩ : E →ₗ[ℂ] E) =
        fixedPointDerivative 𝓘(ℂ, E) f ⟨x.ofWithMetric, congrArg WithMetric.ofWithMetric hx⟩ := by
    refine LinearMap.ext fun v ↦ ?_
    have h1 : (fixedPointDerivative 𝓘(ℂ, E) f' ⟨x, hx⟩ v : E) =
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f' x v : E) :=
      fixedPointDerivative_apply (I := 𝓘(ℂ, E)) (f := f') ⟨x, hx⟩ v
    have h2 : (fixedPointDerivative 𝓘(ℂ, E) f
          ⟨x.ofWithMetric, congrArg WithMetric.ofWithMetric hx⟩ v : E) =
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x.ofWithMetric v : E) :=
      fixedPointDerivative_apply (I := 𝓘(ℂ, E)) (f := f)
        ⟨x.ofWithMetric, congrArg WithMetric.ofWithMetric hx⟩ v
    exact h1.trans ((congrArg (fun T ↦ T v) hmfC).trans h2.symm)
  simp only [holomorphicFixedPointDet_def]
  change LinearMap.det (LinearMap.id - (fixedPointDerivative 𝓘(ℂ, E) f' ⟨x, hx⟩ : E →ₗ[ℂ] E)) =
    LinearMap.det (LinearMap.id -
      (fixedPointDerivative 𝓘(ℂ, E) f ⟨x.ofWithMetric, congrArg WithMetric.ofWithMetric hx⟩ :
        E →ₗ[ℂ] E))
  rw [hfp]
  rfl

/-- Transporting the scalar Atiyah–Bott theorem from `WithMetric g` back to `M`. -/
theorem atiyahBott_scalar_of_withMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p))
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1)
    (hWM :
      let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
      let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
      let f' : WithMetric g → WithMetric g :=
        fun p ↦ WithMetric.toWithMetric g (f p.ofWithMetric)
      have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f' :=
        WithMetric.contMDiff_toWithMetric.comp (hf.comp WithMetric.contMDiff_ofWithMetric)
      have hJ' : IsPseudoholomorphic (ofComplexManifold E (WithMetric g))
          (ofComplexManifold E (WithMetric g)) f' :=
        isPseudoholomorphic_ofComplexManifold_iff.mpr
          ((withMetric_mdifferentiable_toWithMetric_complex g).comp
            ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ).comp
              (withMetric_mdifferentiable_ofWithMetric_complex g)))
      have hnd' : ∀ x : {x // f' x = x}, IsNondegenerateHolomorphicFixedPt E f' x.1 := by
        intro ⟨x, hx⟩
        refine ⟨hx, ?_⟩
        rw [withMetric_holomorphicFixedPointDet g f hf hJ x hx]
        exact (hnd ⟨x.ofWithMetric, congrArg WithMetric.ofWithMetric hx⟩).2
      (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E (WithMetric g) ℂ 0 q)) ∧
        holomorphicLefschetzNumber E f' hf' hJ' =
          ∑ x ∈
            (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
            fixedPointFinset 𝓘(ℝ, E) hf'.continuous
              (fun x ↦ (hnd' x).isNondegenerateFixedPt_real E
                ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ') x.1))),
            (holomorphicFixedPointDet E f' x)⁻¹) :
    (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q)) ∧
      holomorphicLefschetzNumber E f hf hJ =
        ∑ x ∈
          (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
          fixedPointFinset 𝓘(ℝ, E) hf.continuous
            (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
              ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
          (holomorphicFixedPointDet E f x)⁻¹ := by
  let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let f' : WithMetric g → WithMetric g :=
    fun p ↦ WithMetric.toWithMetric g (f p.ofWithMetric)
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f' :=
    WithMetric.contMDiff_toWithMetric.comp (hf.comp WithMetric.contMDiff_ofWithMetric)
  have hofJ : IsPseudoholomorphic (ofComplexManifold E (WithMetric g)) (ofComplexManifold E M)
      WithMetric.ofWithMetric :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      (withMetric_mdifferentiable_ofWithMetric_complex g)
  have htoJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E (WithMetric g))
      (WithMetric.toWithMetric g) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      (withMetric_mdifferentiable_toWithMetric_complex g)
  have hJ' : IsPseudoholomorphic (ofComplexManifold E (WithMetric g))
      (ofComplexManifold E (WithMetric g)) f' :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((withMetric_mdifferentiable_toWithMetric_complex g).comp
        ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ).comp
          (withMetric_mdifferentiable_ofWithMetric_complex g)))
  -- Linear equivalence on Dolbeault cohomology induced by `ofWithMetric` and `toWithMetric`.
  let equivH (q : ℕ) :
      dolbeaultCohomology E M ℂ 0 q ≃ₗ[ℂ] dolbeaultCohomology E (WithMetric g) ℂ 0 q :=
    LinearEquiv.ofLinearMap
      (dolbeaultCohomology.map (F := ℂ) WithMetric.contMDiff_ofWithMetric hofJ 0 q)
      (dolbeaultCohomology.map (F := ℂ) WithMetric.contMDiff_toWithMetric htoJ 0 q)
      (by
        rw [← dolbeaultCohomology.map_comp]
        have hid : WithMetric.toWithMetric g ∘ WithMetric.ofWithMetric = id := rfl
        simp [hid])
      (by
        rw [← dolbeaultCohomology.map_comp]
        have hid : WithMetric.ofWithMetric ∘ WithMetric.toWithMetric g = id := rfl
        simp [hid])
  refine ⟨fun q ↦ ?_, ?_⟩
  · have _ : FiniteDimensional ℂ (dolbeaultCohomology E (WithMetric g) ℂ 0 q) := hWM.1 q
    exact (equivH q).symm.finiteDimensional
  · have hLHS :
        holomorphicLefschetzNumber E f hf hJ = holomorphicLefschetzNumber E f' hf' hJ' := by
      rw [holomorphicLefschetzNumber_def, holomorphicLefschetzNumberCoeff_def,
        holomorphicLefschetzNumber_def, holomorphicLefschetzNumberCoeff_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [dolbeaultCohomology.mapCoeff_id, LinearMap.id_comp,
        dolbeaultCohomology.mapCoeff_id, LinearMap.id_comp]
      congr 1
      rw [← LinearMap.trace_conj' _ (equivH q), LinearEquiv.conj_apply]
      congr 1
      change dolbeaultCohomology.map WithMetric.contMDiff_ofWithMetric hofJ 0 q ∘ₗ
          dolbeaultCohomology.map hf hJ 0 q ∘ₗ
          dolbeaultCohomology.map WithMetric.contMDiff_toWithMetric htoJ 0 q =
        dolbeaultCohomology.map hf' hJ' 0 q
      rw [← dolbeaultCohomology.map_comp, ← dolbeaultCohomology.map_comp]
    rw [hLHS, hWM.2]
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1.ofWithMetric, congrArg WithMetric.ofWithMetric x.2⟩)
      (fun x _ ↦ mem_fixedPointFinset _ _ _ _)
      (fun a _ b _ h ↦ Subtype.ext (WithMetric.ofWithMetric_injective (congrArg Subtype.val h)))
      (fun y _ ↦ ⟨⟨WithMetric.toWithMetric g y.1, congrArg (WithMetric.toWithMetric g) y.2⟩,
        mem_fixedPointFinset _ _ _ _, Subtype.ext rfl⟩)
      fun x _ ↦ ?_
    congr 1
    exact withMetric_holomorphicFixedPointDet g f hf hJ x.1 x.2

end FlatNearFixMetric

end TauCeti

