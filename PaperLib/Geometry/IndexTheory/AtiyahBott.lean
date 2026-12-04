/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CartanLocalization
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.Geometry.IndexTheory.EllipticOperator

import PaperLib.Geometry.IndexTheory.LefschetzProof
import PaperLib.Geometry.IndexTheory.EllipticLef.ResolventLimit
import PaperLib.Meta.Megatheorem

/-!
# Atiyah–Bott Lefschetz Fixed-Point Formula for Elliptic Operators and de Rham Complexes

Under standard Lean axioms, algebraic Lefschetz trace primitives for intertwining endomorphisms
and geometric bundle
lifts, the two canonical Atiyah–Bott fixed-point megatheorems (de Rham complex and elliptic
differential operators on closed smooth manifolds), their proved corollaries, and (Lean with
standard axioms)
base-case witnesses and hypothesis-sharpness counterexamples.

## Main declarations

* Under standard Lean axioms, primitives: `TauCeti.intertwinerKerMap`,
  `TauCeti.intertwinerCokerMap`,
  `TauCeti.ellipticLefschetzNumber`, `TauCeti.ellipticLefschetzNumber_id`,
  `TauCeti.ellipticLefschetzNumber_eq_sub_trace_of_finiteDimensional`,
  `TauCeti.fixedPointFiberEndo`, `TauCeti.fixedPointFiberEndo_id`, `TauCeti.fixedPointFinset`,
  `TauCeti.card_fixedPointFinset_eq`.
* Canonical `megatheorem` pillars: `TauCeti.atiyahBott_deRham_lefschetz_fixedPoint`,
  `TauCeti.atiyahBott_elliptic_lefschetz_fixedPoint`.
* Proved `@[megatheorem_corollary]` consequences:
  `TauCeti.deRhamLefschetzNumber_eq_zero_of_no_fixedPt`,
  `TauCeti.exists_fixedPt_of_deRhamLefschetzNumber_ne_zero`,
  `TauCeti.deRhamLefschetzNumber_isInt_of_isNondegenerateFixedPt`,
  `TauCeti.abs_deRhamLefschetzNumber_le_card_fixedPoints`,
  `TauCeti.deRhamLefschetzNumber_eq_card_fixedPoints_of_pos_det`,
  `TauCeti.deRhamLefschetzNumber_eq_sum_exterior_quotient`,
  `TauCeti.two_dvd_card_fixedPoints_sub_deRhamLefschetzNumber`,
  `TauCeti.ellipticLefschetzNumber_eq_zero_of_no_fixedPt`,
  `TauCeti.elliptic_trace_ker_eq_trace_coker_of_no_fixedPt`,
  `TauCeti.exists_fixedPt_of_ellipticLefschetzNumber_ne_zero`.
* Unmarked (under standard Lean axioms) base-case witnesses & sharpness counterexamples:
  `TauCeti.atiyahBott_baseCase_circle_inv`, `TauCeti.atiyahBott_baseCase_circle_neg`,
  `TauCeti.atiyahBott_baseCase_finDim_hopf_trace`,
  `TauCeti.atiyahBott_sharpness_noncompact_real_shift`,
  `TauCeti.atiyahBott_sharpness_degenerate_circle_id`,
  `TauCeti.atiyahBott_sharpness_degenerate_sphere_two_id`.
-/

@[expose] public section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. standard Lean axioms Intertwiner & Elliptic Lefschetz Trace Primitives -/

section IntertwinerLefschetz

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Given `Tneg ∘ D = D ∘ Tpos`, `Tpos` preserves `LinearMap.ker D`. -/
theorem intertwiner_mapsTo_ker (D : V →ₗ[ℝ] W) (Tpos : V →ₗ[ℝ] V) (Tneg : W →ₗ[ℝ] W)
    (hcomm : Tneg.comp D = D.comp Tpos) : ∀ v ∈ LinearMap.ker D, Tpos v ∈ LinearMap.ker D := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have h := LinearMap.congr_fun hcomm v
  simp only [LinearMap.comp_apply] at h
  rw [← h, hv, map_zero]

/-- Given `Tneg ∘ D = D ∘ Tpos`, `Tneg` preserves `LinearMap.range D`. -/
theorem intertwiner_mapsTo_range (D : V →ₗ[ℝ] W) (Tpos : V →ₗ[ℝ] V) (Tneg : W →ₗ[ℝ] W)
    (hcomm : Tneg.comp D = D.comp Tpos) : ∀ w ∈ LinearMap.range D, Tneg w ∈ LinearMap.range D := by
  rintro _ ⟨v, rfl⟩
  exact ⟨Tpos v, (LinearMap.congr_fun hcomm v).symm⟩

section IntertwinerMaps

variable (D : V →ₗ[ℝ] W) (Tpos : V →ₗ[ℝ] V) (Tneg : W →ₗ[ℝ] W) (hcomm : Tneg.comp D = D.comp Tpos)

/-- Restriction of the domain intertwiner `Tpos` to `LinearMap.ker D` given
`Tneg ∘ D = D ∘ Tpos`. -/
def intertwinerKerMap : LinearMap.ker D →ₗ[ℝ] LinearMap.ker D :=
  Tpos.restrict (intertwiner_mapsTo_ker D Tpos Tneg hcomm)
theorem intertwinerKerMap_def :
    intertwinerKerMap D Tpos Tneg hcomm =
      Tpos.restrict (intertwiner_mapsTo_ker D Tpos Tneg hcomm) := rfl
@[simp, grind =]
theorem intertwinerKerMap_apply (v : LinearMap.ker D) :
    (intertwinerKerMap D Tpos Tneg hcomm v : V) = Tpos v := rfl

/-- Descent of the codomain intertwiner `Tneg` to `W ⧸ LinearMap.range D` given
`Tneg ∘ D = D ∘ Tpos`. -/
def intertwinerCokerMap : (W ⧸ LinearMap.range D) →ₗ[ℝ] (W ⧸ LinearMap.range D) :=
  Submodule.mapQ (LinearMap.range D) (LinearMap.range D) Tneg
    (intertwiner_mapsTo_range D Tpos Tneg hcomm)
theorem intertwinerCokerMap_def :
    intertwinerCokerMap D Tpos Tneg hcomm =
      Submodule.mapQ (LinearMap.range D) (LinearMap.range D) Tneg
        (intertwiner_mapsTo_range D Tpos Tneg hcomm) := rfl
@[simp, grind =]
theorem intertwinerCokerMap_mk (w : W) :
    intertwinerCokerMap D Tpos Tneg hcomm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (Tneg w) := rfl

/-- The **elliptic Lefschetz number** `tr(Tpos|_{ker D}) - tr(Tneg|_{coker D})` of an intertwining
pair `(Tpos, Tneg)` for a real linear map `D : V →ₗ[ℝ] W`. -/
noncomputable def ellipticLefschetzNumber : ℝ :=
  LinearMap.trace ℝ _ (intertwinerKerMap D Tpos Tneg hcomm) -
    LinearMap.trace ℝ _ (intertwinerCokerMap D Tpos Tneg hcomm)
theorem ellipticLefschetzNumber_def :
    ellipticLefschetzNumber D Tpos Tneg hcomm =
      LinearMap.trace ℝ _ (intertwinerKerMap D Tpos Tneg hcomm) -
        LinearMap.trace ℝ _ (intertwinerCokerMap D Tpos Tneg hcomm) := rfl

end IntertwinerMaps

@[simp]
theorem intertwinerKerMap_id (D : V →ₗ[ℝ] W) :
    intertwinerKerMap D LinearMap.id LinearMap.id rfl = LinearMap.id := by ext v; rfl
@[simp]
theorem intertwinerCokerMap_id (D : V →ₗ[ℝ] W) :
    intertwinerCokerMap D LinearMap.id LinearMap.id rfl = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rfl

/-- For the identity intertwiner `(id, id)` on a Fredholm linear map (finite-dimensional kernel
and cokernel), `ellipticLefschetzNumber` recovers `LinearMap.index D`. -/
theorem ellipticLefschetzNumber_id (D : V →ₗ[ℝ] W)
    [FiniteDimensional ℝ (LinearMap.ker D)] [FiniteDimensional ℝ (W ⧸ LinearMap.range D)] :
    ellipticLefschetzNumber D LinearMap.id LinearMap.id rfl = (LinearMap.index D : ℝ) := by
  rw [ellipticLefschetzNumber_def, intertwinerKerMap_id, intertwinerCokerMap_id,
    LinearMap.trace_id, LinearMap.trace_id, LinearMap.index_eq_finrank_sub]
  push_cast; rfl

private theorem trace_eq_trace_restrict_add_trace_mapQ {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (p : Submodule ℝ U) (T : U →ₗ[ℝ] U) (hp : ∀ u ∈ p, T u ∈ p) :
    LinearMap.trace ℝ U T =
      LinearMap.trace ℝ p (T.restrict hp) +
        LinearMap.trace ℝ (U ⧸ p) (Submodule.mapQ p p T hp) := by
  classical
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl p
  let e : (p × q) ≃ₗ[ℝ] U := Submodule.prodEquivOfIsCompl p q hpq
  let eQ : q ≃ₗ[ℝ] (U ⧸ p) := (Submodule.quotientEquivOfIsCompl p q hpq).symm
  let bp := Module.finBasis ℝ p
  let bq := Module.finBasis ℝ q
  let b : Module.Basis (Fin (Module.finrank ℝ p) ⊕ Fin (Module.finrank ℝ q)) ℝ U :=
    (bp.prod bq).map e
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ bp,
    LinearMap.trace_eq_matrix_trace ℝ (bq.map eQ)]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hbi : T (b (Sum.inl i)) = e (T.restrict hp (bp i), 0) := by simp [b, e]
    rw [hbi]; simp [b]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    set u := e.symm (T (bq j))
    have hbj : T (b (Sum.inr j)) = e u := by
      have h1 : b (Sum.inr j) = (bq j : U) := by simp [b, e]
      rw [h1, LinearEquiv.apply_symm_apply]
    have hq : Submodule.mapQ p p T hp (eQ (bq j)) = eQ u.2 := by
      have hT : T (bq j : U) = (u.1 : U) + (u.2 : U) := by
        simpa [e, u] using (LinearEquiv.apply_symm_apply e (T (bq j))).symm
      change Submodule.Quotient.mk (T (bq j : U)) = Submodule.Quotient.mk (u.2 : U)
      rw [hT, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero p).mpr u.1.2, zero_add]
    have hmap : (bq.map eQ).repr (Submodule.mapQ p p T hp ((bq.map eQ) j)) j = bq.repr u.2 j := by
      simp [hq]
    rw [hbj, hmap]; simp [b]

/-- **Finite-dimensional Hopf trace formula**: when `V` and `W` are finite-dimensional over `ℝ`,
the elliptic Lefschetz number of an intertwining pair `(Tpos, Tneg)` for `D : V →ₗ[ℝ] W` equals
`tr(Tpos) - tr(Tneg)`. -/
theorem ellipticLefschetzNumber_eq_sub_trace_of_finiteDimensional
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (D : V →ₗ[ℝ] W) (Tpos : V →ₗ[ℝ] V) (Tneg : W →ₗ[ℝ] W) (hcomm : Tneg.comp D = D.comp Tpos) :
    ellipticLefschetzNumber D Tpos Tneg hcomm =
      LinearMap.trace ℝ V Tpos - LinearMap.trace ℝ W Tneg := by
  have hker := intertwiner_mapsTo_ker D Tpos Tneg hcomm
  have hrange := intertwiner_mapsTo_range D Tpos Tneg hcomm
  have hV := trace_eq_trace_restrict_add_trace_mapQ (LinearMap.ker D) Tpos hker
  have hW := trace_eq_trace_restrict_add_trace_mapQ (LinearMap.range D) Tneg hrange
  have hconj :
      D.quotKerEquivRange.conj (Submodule.mapQ (LinearMap.ker D) (LinearMap.ker D) Tpos hker) =
        Tneg.restrict hrange := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, hv⟩ := y.2
    have hy : y = D.quotKerEquivRange (Submodule.Quotient.mk v) := by ext; exact hv.symm
    rw [hy, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    ext; exact (LinearMap.congr_fun hcomm v).symm
  have hmid :
      LinearMap.trace ℝ (V ⧸ LinearMap.ker D)
          (Submodule.mapQ (LinearMap.ker D) (LinearMap.ker D) Tpos hker) =
        LinearMap.trace ℝ (LinearMap.range D) (Tneg.restrict hrange) := by
    rw [← hconj, LinearMap.trace_conj']
  rw [ellipticLefschetzNumber_def, intertwinerKerMap_def, intertwinerCokerMap_def, hV, hW, hmid]
  ring

end IntertwinerLefschetz

section FiberEndo

variable {M : Type*} {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]

/-- Transport a fibrewise bundle lift `φ : ∀ x, V (f x) →ₗ[ℝ] V x` at a fixed point `x`
along `x.2 : f x.1 = x.1` to obtain a genuine fibre endomorphism `V x.1 →ₗ[ℝ] V x.1`. -/
def fixedPointFiberEndo (f : M → M) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (x : {x // f x = x}) :
    V x.1 →ₗ[ℝ] V x.1 :=
  @Eq.rec M (f x.1) (fun y _ ↦ V y →ₗ[ℝ] V x.1) (φ x.1) x.1 x.2
theorem fixedPointFiberEndo_def (f : M → M) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (x : {x // f x = x}) :
    fixedPointFiberEndo f φ x =
      @Eq.rec M (f x.1) (fun y _ ↦ V y →ₗ[ℝ] V x.1) (φ x.1) x.1 x.2 := rfl
@[simp, grind =]
theorem fixedPointFiberEndo_apply (f : M → M) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    (x : {x // f x = x}) (v : V x.1) :
    fixedPointFiberEndo f φ x v = φ x.1 (x.2.symm ▸ v) := by
  obtain ⟨x, hx⟩ := x
  have key : ∀ {y : M} (h : y = x) (L : V y →ₗ[ℝ] V x) (v : V x),
      (@Eq.rec M y (fun z _ ↦ V z →ₗ[ℝ] V x) L x h) v = L (h.symm ▸ v) := by
    rintro y rfl L v; rfl
  exact key hx (φ x) v
@[simp]
theorem fixedPointFiberEndo_id (x : {x : M // id x = x}) :
    fixedPointFiberEndo (V := V) (id : M → M) (fun _ ↦ LinearMap.id) x = LinearMap.id := by
  ext v; simp

end FiberEndo

section FixedPointSet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  {f : M → M} (hf : Continuous f) (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1)

/-- The finite set of fixed points `{x // f x = x}` of a continuous self-map `f : M → M` on a
compact Hausdorff finite-dimensional manifold whose fixed points are all nondegenerate. -/
noncomputable def fixedPointFinset : Finset {x // f x = x} :=
  let _ : Finite {x // f x = x} :=
    (finite_fixedPoints_of_isNondegenerateFixedPt (I := I) hf fun x hx ↦ hnd ⟨x, hx⟩).to_subtype
  (Set.finite_univ (α := {x // f x = x})).toFinset
theorem fixedPointFinset_def :
    fixedPointFinset I hf hnd =
      (let _ : Finite {x // f x = x} :=
        (finite_fixedPoints_of_isNondegenerateFixedPt (I := I) hf fun x hx ↦ hnd ⟨x, hx⟩).to_subtype
      (Set.finite_univ (α := {x // f x = x})).toFinset) := rfl
@[simp]
theorem mem_fixedPointFinset (x : {x // f x = x}) : x ∈ fixedPointFinset I hf hnd := by
  rw [fixedPointFinset_def]; simp

/-- The cardinality of `TauCeti.fixedPointFinset` equals that of
`(finite_fixedPoints_of_isNondegenerateFixedPt ...).toFinset`. -/
theorem card_fixedPointFinset_eq :
    (fixedPointFinset I hf hnd).card =
      (finite_fixedPoints_of_isNondegenerateFixedPt (I := I) hf
        fun x hx ↦ hnd ⟨x, hx⟩).toFinset.card :=
  Finset.card_bij (fun x _ ↦ x.1)
    (fun x _ ↦ (Set.Finite.mem_toFinset _).mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Set.Finite.mem_toFinset _).mp hy⟩, mem_fixedPointFinset I hf hnd _, rfl⟩)

/-- A fixed-point-free continuous map has empty `TauCeti.fixedPointFinset`. -/
theorem fixedPointFinset_eq_empty_of_no_fixedPt (hno : ∀ x : M, f x ≠ x) :
    fixedPointFinset I hf hnd = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hno x.1 x.2

end FixedPointSet

/-! ### 2. Canonical Atiyah–Bott `megatheorem` Pillars -/

section AtiyahBottPillars

/-- **Atiyah–Bott Lefschetz fixed-point theorem for the de Rham complex.** On a closed smooth
manifold `M`, for every smooth self-map `f : M → M` with nondegenerate fixed points, all de Rham
cohomology groups `H^k_dR(M)` are finite-dimensional and the de Rham Lefschetz number equals the
sum of local fixed-point signs `sgn det(I - df_x)`.

Reference: M. F. Atiyah and R. Bott (1967), *A Lefschetz Fixed Point Formula for Elliptic
Complexes: I*, Annals of Mathematics 86(2), 374–407, Theorem A and §4. -/
theorem atiyahBott_deRham_lefschetz_fixedPoint
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] (f : M → M) (hf : ContMDiff I I ∞ f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1) :
    (∀ k, FiniteDimensional ℝ (deRhamCohomology I M k)) ∧
      deRhamLefschetzNumber I f hf =
        ∑ x ∈ fixedPointFinset I hf.continuous hnd, (localLefschetzSign I f x : ℝ) :=
  atiyahBott_deRham_lefschetz_fixedPoint_proof I f hf hnd
    (fixedPointFinset I hf.continuous hnd) (mem_fixedPointFinset I hf.continuous hnd)

/-- **Atiyah–Bott Lefschetz fixed-point theorem for elliptic differential operators.** On a closed
smooth manifold `M`, let `D : Γ(V) → Γ(W)` be an elliptic differential operator between smooth
finite-rank real vector bundles, let `f : M → M` be a smooth self-map with nondegenerate fixed
points, and let `(Tpos, Tneg)` be geometric endomorphisms intertwining `D` induced by fibre lifts
`φV : f^* V → V` and `φW : f^* W → W`. Then `ker D` and `coker D` are finite-dimensional and
`L(D; Tpos, Tneg) = ∑_{f(x)=x} (tr(φV_x) - tr(φW_x)) / |det(I - df_x)|`.

Reference: M. F. Atiyah and R. Bott (1967), *A Lefschetz Fixed Point Formula for Elliptic
Complexes: I*, Annals of Mathematics 86(2), 374–407, Theorem A. -/
theorem atiyahBott_elliptic_lefschetz_fixedPoint
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1)
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x))) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      ellipticLefschetzNumber D.1 Tpos Tneg hcomm =
        ∑ x ∈ fixedPointFinset I hf.continuous hnd,
          (LinearMap.trace ℝ (V x.1) (fixedPointFiberEndo f φV x) -
            LinearMap.trace ℝ (W x.1) (fixedPointFiberEndo f φW x)) /
            |localLefschetzDet I f x| := by
  let _ : Finite {x // f x = x} :=
    (finite_fixedPoints_of_isNondegenerateFixedPt (I := I) hf.continuous
      fun x hx ↦ hnd ⟨x, hx⟩).to_subtype
  let _ : Fintype {x // f x = x} := Fintype.ofFinite _
  obtain ⟨hker, hcoker, hEq⟩ := atiyahBott_elliptic_lefschetz_fixedPoint_proof I D hD f hf hnd
    Tpos Tneg hcomm φV φW hTpos hTneg
  refine ⟨hker, hcoker, ?_⟩
  have hfin : fixedPointFinset I hf.continuous hnd = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (mem_fixedPointFinset I hf.continuous hnd)
  rw [ellipticLefschetzNumber_def, intertwinerKerMap_def, intertwinerCokerMap_def, hfin]
  refine hEq.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  have hV : fixedFiberEndo f φV x = fixedPointFiberEndo f φV x :=
    LinearMap.ext fun v ↦ by rw [fixedFiberEndo_apply, fixedPointFiberEndo_apply]
  have hW : fixedFiberEndo f φW x = fixedPointFiberEndo f φW x :=
    LinearMap.ext fun v ↦ by rw [fixedFiberEndo_apply, fixedPointFiberEndo_apply]
  rw [hV, hW]

end AtiyahBottPillars

/-! ### 3. Proved `@[megatheorem_corollary]` Consequences -/

section DeRhamCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M] (f : M → M) (hf : ContMDiff I I ∞ f)

/-- A fixed-point-free smooth self-map of a closed smooth manifold has vanishing de Rham Lefschetz
number. -/
theorem deRhamLefschetzNumber_eq_zero_of_no_fixedPt (hno : ∀ x : M, f x ≠ x) :
    deRhamLefschetzNumber I f hf = 0 := by
  have hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1 := fun x ↦ absurd x.2 (hno x.1)
  rw [(atiyahBott_deRham_lefschetz_fixedPoint I f hf hnd).2,
    fixedPointFinset_eq_empty_of_no_fixedPt I hf.continuous hnd hno, Finset.sum_empty]

/-- **Smooth Lefschetz fixed-point theorem**: any smooth self-map of a closed smooth manifold with
nonzero de Rham Lefschetz number admits at least one fixed point (no nondegeneracy needed). -/
theorem exists_fixedPt_of_deRhamLefschetzNumber_ne_zero (hne : deRhamLefschetzNumber I f hf ≠ 0) :
    ∃ x : M, f x = x := by
  by_contra h
  push Not at h
  exact hne (deRhamLefschetzNumber_eq_zero_of_no_fixedPt I f hf h)

/-- For a smooth self-map of a closed smooth manifold with nondegenerate fixed points, the de Rham
Lefschetz number is an integer. -/
theorem deRhamLefschetzNumber_isInt_of_isNondegenerateFixedPt
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1) :
    ∃ n : ℤ, deRhamLefschetzNumber I f hf = (n : ℝ) := by
  refine ⟨∑ x ∈ fixedPointFinset I hf.continuous hnd, localLefschetzSign I f x, ?_⟩
  rw [(atiyahBott_deRham_lefschetz_fixedPoint I f hf hnd).2]; push_cast; rfl

/-- **Morse–Lefschetz lower bound**: for a smooth self-map of a closed smooth manifold with
nondegenerate fixed points, `|L_dR(f)| ≤ #Fix(f)`. -/
theorem abs_deRhamLefschetzNumber_le_card_fixedPoints
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1) :
    |deRhamLefschetzNumber I f hf| ≤ ((fixedPointFinset I hf.continuous hnd).card : ℝ) := by
  rw [(atiyahBott_deRham_lefschetz_fixedPoint I f hf hnd).2]
  calc |∑ x ∈ fixedPointFinset I hf.continuous hnd, (localLefschetzSign I f x : ℝ)|
      ≤ ∑ x ∈ fixedPointFinset I hf.continuous hnd, |(localLefschetzSign I f x : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ fixedPointFinset I hf.continuous hnd, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases (isNondegenerateFixedPt_iff_localLefschetzSign_eq_one_or_neg_one x
          (hf.mdifferentiable (by simp) x.1)).mp (hnd x) with h1 | hm1
        · simp [h1]
        · simp [hm1]
    _ = ((fixedPointFinset I hf.continuous hnd).card : ℝ) := by simp

/-- **Positive-determinant / holomorphic fixed-point count**: if `det(I - df_x) > 0` at every fixed
point `x` of a smooth self-map of a closed smooth manifold, then `L_dR(f) = #Fix(f)`. -/
theorem deRhamLefschetzNumber_eq_card_fixedPoints_of_pos_det
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1)
    (hpos : ∀ x : {x // f x = x}, 0 < localLefschetzDet I f x) :
    deRhamLefschetzNumber I f hf = ((fixedPointFinset I hf.continuous hnd).card : ℝ) := by
  rw [(atiyahBott_deRham_lefschetz_fixedPoint I f hf hnd).2]
  have hsum :
      (∑ x ∈ fixedPointFinset I hf.continuous hnd, (localLefschetzSign I f x : ℝ)) =
        ∑ _x ∈ fixedPointFinset I hf.continuous hnd, (1 : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [localLefschetzSign_of_pos (hpos x), Int.cast_one]
  rw [hsum]; simp

/-- **Atiyah–Bott exterior-power quotient form for the de Rham Lefschetz number**: rewrites each
local fixed-point sign as the alternating cotangent exterior-power trace divided by
`|det(I - df_x)|`. -/
theorem deRhamLefschetzNumber_eq_sum_exterior_quotient
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1) :
    deRhamLefschetzNumber I f hf =
      ∑ x ∈ fixedPointFinset I hf.continuous hnd,
        (∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
          (-1 : ℝ) ^ k * LinearMap.trace ℝ (⋀[ℝ]^k (Module.Dual ℝ (TangentSpace I x.1)))
            (exteriorPower.map k (Module.Dual.transpose (fixedPointDerivative I f x)))) /
          |localLefschetzDet I f x| := by
  rw [(atiyahBott_deRham_lefschetz_fixedPoint I f hf hnd).2]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdet_ne : localLefschetzDet I f x ≠ 0 :=
    (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero x
      (hf.mdifferentiable (by simp) x.1)).mp (hnd x)
  have halt :
      (∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
        (-1 : ℝ) ^ k * LinearMap.trace ℝ (⋀[ℝ]^k (Module.Dual ℝ (TangentSpace I x.1)))
          (exteriorPower.map k (Module.Dual.transpose (fixedPointDerivative I f x)))) =
        localLefschetzDet I f x := by
    rw [← TauCeti.finrank_tangentSpace (I := I) x.1]
    exact alternating_sum_trace_exteriorPower_dualMap (fixedPointDerivative I f x)
  rw [halt]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · rw [localLefschetzSign_of_neg hneg, abs_of_neg hneg, div_neg, div_self hneg.ne, Int.cast_neg,
      Int.cast_one]
  · rw [localLefschetzSign_of_pos hpos, abs_of_pos hpos, div_self hpos.ne', Int.cast_one]

/-- **Fixed-point parity congruence**: for a smooth self-map of a closed smooth manifold with
nondegenerate fixed points, `#Fix(f) - L_dR(f)` is an even integer. -/
theorem two_dvd_card_fixedPoints_sub_deRhamLefschetzNumber
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1) :
    ∃ m : ℤ, ((fixedPointFinset I hf.continuous hnd).card : ℝ) -
      deRhamLefschetzNumber I f hf = 2 * (m : ℝ) := by
  classical
  refine ⟨∑ x ∈ fixedPointFinset I hf.continuous hnd,
      if localLefschetzSign I f x = 1 then (0 : ℤ) else 1, ?_⟩
  rw [(atiyahBott_deRham_lefschetz_fixedPoint I f hf hnd).2]
  have hcard :
      ((fixedPointFinset I hf.continuous hnd).card : ℝ) =
        ∑ _x ∈ fixedPointFinset I hf.continuous hnd, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases (isNondegenerateFixedPt_iff_localLefschetzSign_eq_one_or_neg_one x
    (hf.mdifferentiable (by simp) x.1)).mp (hnd x) with h1 | hm1
  · simp [h1]
  · rw [hm1]; norm_num

end DeRhamCorollaries

section EllipticCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- Any geometric endomorphism over a fixed-point-free smooth self-map of a closed smooth manifold
has vanishing elliptic Lefschetz number. -/
theorem ellipticLefschetzNumber_eq_zero_of_no_fixedPt
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hno : ∀ x : M, f x ≠ x) (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x))) :
    ellipticLefschetzNumber D.1 Tpos Tneg hcomm = 0 := by
  have hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1 := fun x ↦ absurd x.2 (hno x.1)
  rw [(atiyahBott_elliptic_lefschetz_fixedPoint I D hD f hf hnd Tpos Tneg hcomm
    φV φW hTpos hTneg).2.2,
    fixedPointFinset_eq_empty_of_no_fixedPt I hf.continuous hnd hno, Finset.sum_empty]

/-- For a geometric endomorphism over a fixed-point-free smooth self-map of a closed smooth
manifold, the traces on `ker D` and `coker D` are equal. -/
theorem elliptic_trace_ker_eq_trace_coker_of_no_fixedPt
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hno : ∀ x : M, f x ≠ x) (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x))) :
    LinearMap.trace ℝ (LinearMap.ker D.1) (intertwinerKerMap D.1 Tpos Tneg hcomm) =
      LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
        (intertwinerCokerMap D.1 Tpos Tneg hcomm) :=
  sub_eq_zero.mp (ellipticLefschetzNumber_eq_zero_of_no_fixedPt I D hD f hf hno
    Tpos Tneg hcomm φV φW hTpos hTneg)

/-- **Elliptic Lefschetz fixed-point theorem**: if an elliptic operator on a closed smooth manifold
admits a geometric endomorphism with nonzero elliptic Lefschetz number over `f : M → M`, then `f`
has at least one fixed point (no nondegeneracy needed). -/
theorem exists_fixedPt_of_ellipticLefschetzNumber_ne_zero
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (f : M → M) (hf : ContMDiff I I ∞ f)
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x)))
    (hne : ellipticLefschetzNumber D.1 Tpos Tneg hcomm ≠ 0) :
    ∃ x : M, f x = x := by
  by_contra h
  push Not at h
  exact hne (ellipticLefschetzNumber_eq_zero_of_no_fixedPt I D hD f hf h
    Tpos Tneg hcomm φV φW hTpos hTneg)

end EllipticCorollaries

/-! ### 4. Unmarked Base-Case Witnesses & Sharpness Counterexamples (in Lean with standard
axioms) -/

section StandardAxiomsWitnesses

attribute [local instance] finrank_real_complex_fact'

private theorem circle_inv_fixedPt_eq_one_or_neg_one (z : Circle) (hz : z⁻¹ = z) :
    z = 1 ∨ z = -1 := by
  have hsq : (z : ℂ) * (z : ℂ) = 1 := by
    have hmul : z * z = 1 := by nth_rw 2 [← hz]; exact mul_inv_cancel z
    exact_mod_cast congrArg Subtype.val hmul
  rcases mul_eq_zero.mp (show ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 by linear_combination hsq) with
    h1 | hm1
  · exact Or.inl (Subtype.ext (sub_eq_zero.mp h1))
  · exact Or.inr (Subtype.ext (eq_neg_of_add_eq_zero_left hm1))

private theorem circle_neg_ne_self (z : Circle) : -z ≠ z := fun h ↦ by
  have hc : -(z : ℂ) = (z : ℂ) := congrArg Subtype.val h
  have hz0 : (z : ℂ) = 0 :=
    (mul_eq_zero.mp (show (2 : ℂ) * (z : ℂ) = 0 by linear_combination -hc)).resolve_left two_ne_zero
  have hnorm : ‖(z : ℂ)‖ = 1 := by simp
  rw [hz0, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- Every fixed point of `z ↦ z⁻¹` on `Circle` is nondegenerate (under standard Lean axioms). -/
theorem isNondegenerateFixedPt_circle_inv (x : {z : Circle // z⁻¹ = z}) :
    IsNondegenerateFixedPt (𝓡 1) (Inv.inv : Circle → Circle) x.1 := by
  rcases circle_inv_fixedPt_eq_one_or_neg_one x.1 x.2 with h1 | hm1
  · rw [h1]; exact isNondegenerateFixedPt_circle_inv_one
  · rw [hm1]; exact isNondegenerateFixedPt_circle_inv_neg_one

/-- Every fixed point of `z ↦ -z` on `Circle` is vacuously nondegenerate (in Lean with standard
axioms). -/
theorem isNondegenerateFixedPt_circle_neg (x : {z : Circle // -z = z}) :
    IsNondegenerateFixedPt (𝓡 1) (fun z : Circle ↦ -z) x.1 :=
  absurd x.2 (circle_neg_ne_self x.1)

/-- **standard Lean axioms Atiyah–Bott base case (`Circle` inversion)**: `z ↦ z⁻¹` on `S¹` has
two
nondegenerate fixed points `{1, -1}` of local Lefschetz sign `+1`, matching `L_dR = 2`. -/
theorem atiyahBott_baseCase_circle_inv :
    deRhamLefschetzNumber (𝓡 1) (Inv.inv : Circle → Circle) (contMDiff_inv (𝓡 1) ∞) =
      ∑ x ∈ fixedPointFinset (𝓡 1) (contMDiff_inv (𝓡 1) ∞).continuous
          isNondegenerateFixedPt_circle_inv,
        (localLefschetzSign (𝓡 1) (Inv.inv : Circle → Circle) x : ℝ) ∧
    deRhamLefschetzNumber (𝓡 1) (Inv.inv : Circle → Circle) (contMDiff_inv (𝓡 1) ∞) = 2 ∧
    (fixedPointFinset (𝓡 1) (contMDiff_inv (𝓡 1) ∞).continuous
      isNondegenerateFixedPt_circle_inv).card = 2 := by
  classical
  let x1 : {z : Circle // z⁻¹ = z} := ⟨1, inv_one⟩
  let xm1 : {z : Circle // z⁻¹ = z} := ⟨-1, isFixedPt_circle_inv_neg_one⟩
  have hne : x1 ≠ xm1 := fun h ↦ by
    have hc : (1 : ℂ) = -1 := congrArg (fun u : {z : Circle // z⁻¹ = z} ↦ (u.1 : ℂ)) h
    norm_num at hc
  have hset :
      fixedPointFinset (𝓡 1) (contMDiff_inv (𝓡 1) ∞).continuous
        isNondegenerateFixedPt_circle_inv = {x1, xm1} := by
    ext x; simp only [mem_fixedPointFinset, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases circle_inv_fixedPt_eq_one_or_neg_one x.1 x.2 with h1 | hm1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext hm1)
  have hlhs := deRhamLefschetzNumber_circle_inv (contMDiff_inv (𝓡 1) ∞)
  have hrhs :
      (∑ x ∈ fixedPointFinset (𝓡 1) (contMDiff_inv (𝓡 1) ∞).continuous
          isNondegenerateFixedPt_circle_inv,
        (localLefschetzSign (𝓡 1) (Inv.inv : Circle → Circle) x : ℝ)) = 2 := by
    rw [hset, Finset.sum_pair hne]
    change (localLefschetzSign (𝓡 1) (Inv.inv : Circle → Circle) ⟨1, inv_one⟩ : ℝ) +
      (localLefschetzSign (𝓡 1) (Inv.inv : Circle → Circle)
        ⟨-1, isFixedPt_circle_inv_neg_one⟩ : ℝ) = 2
    rw [localLefschetzSign_circle_inv_one, localLefschetzSign_circle_inv_neg_one]; norm_num
  exact ⟨hlhs.trans hrhs.symm, hlhs, by rw [hset, Finset.card_pair hne]⟩

/-- **standard Lean axioms Atiyah–Bott base case (`Circle` antipodal map)**: `z ↦ -z` on `S¹`
is fixed-point
free and its de Rham Lefschetz number matches the empty Atiyah–Bott sum (`0`). -/
theorem atiyahBott_baseCase_circle_neg :
    (∀ z : Circle, -z ≠ z) ∧
    deRhamLefschetzNumber (𝓡 1) (fun z : Circle ↦ -z) contMDiff_circle_neg =
      ∑ x ∈ fixedPointFinset (𝓡 1) contMDiff_circle_neg.continuous
          isNondegenerateFixedPt_circle_neg,
        (localLefschetzSign (𝓡 1) (fun z : Circle ↦ -z) x : ℝ) ∧
    deRhamLefschetzNumber (𝓡 1) (fun z : Circle ↦ -z) contMDiff_circle_neg = 0 := by
  have hlhs := deRhamLefschetzNumber_circle_neg contMDiff_circle_neg
  have hempty := fixedPointFinset_eq_empty_of_no_fixedPt (𝓡 1) contMDiff_circle_neg.continuous
    isNondegenerateFixedPt_circle_neg circle_neg_ne_self
  exact ⟨circle_neg_ne_self, by rw [hlhs, hempty, Finset.sum_empty], hlhs⟩

/-- **Under standard Lean axioms, finite-dimensional Hopf trace base case**: concrete verification
of
`ellipticLefschetzNumber_eq_sub_trace_of_finiteDimensional` on `ℝ × ℝ → ℝ` with trace `3 ≠ 0`. -/
theorem atiyahBott_baseCase_finDim_hopf_trace :
    let D : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    let Tpos : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      LinearMap.prodMap ((2 : ℝ) • LinearMap.id) ((3 : ℝ) • LinearMap.id)
    let Tneg : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id
    have hcomm : Tneg.comp D = D.comp Tpos := by ext <;> simp [D, Tpos, Tneg]
    ellipticLefschetzNumber D Tpos Tneg hcomm =
        LinearMap.trace ℝ (ℝ × ℝ) Tpos - LinearMap.trace ℝ ℝ Tneg ∧
      ellipticLefschetzNumber D Tpos Tneg hcomm = 3 ∧
      ellipticLefschetzNumber D Tpos Tneg hcomm ≠ 0 := by
  intro D Tpos Tneg hcomm
  have hhopf := ellipticLefschetzNumber_eq_sub_trace_of_finiteDimensional D Tpos Tneg hcomm
  have hval : LinearMap.trace ℝ (ℝ × ℝ) Tpos - LinearMap.trace ℝ ℝ Tneg = 3 := by
    simp only [Tpos, Tneg, LinearMap.trace_prodMap', map_smul, LinearMap.trace_id,
      Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]; norm_num
  exact ⟨hhopf, hhopf.trans hval, by rw [hhopf, hval]; norm_num⟩

/-- **Sharpness (under standard Lean axioms) counterexample (compactness)**: on non-compact `ℝ`, `x
  ↦
x + 1` is smooth
and fixed-point free (vacuously nondegenerate), yet `L_dR = 1 ≠ 0`. -/
theorem atiyahBott_sharpness_noncompact_real_shift :
    ∃ hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ x + 1),
      (∀ x : ℝ, x + 1 ≠ x) ∧
      (∀ x : {x : ℝ // x + 1 = x}, IsNondegenerateFixedPt 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x + 1) x.1) ∧
      deRhamLefschetzNumber 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x + 1) hf = 1 ∧
      deRhamLefschetzNumber 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x + 1) hf ≠ 0 := by
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ x + 1) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  have hno : ∀ x : ℝ, x + 1 ≠ x := fun x hx ↦ by linarith
  have hval := deRhamLefschetzNumber_normedSpace ℝ (fun x : ℝ ↦ x + 1) hf
  exact ⟨hf, hno, fun x ↦ absurd x.2 (hno x.1), hval, by rw [hval]; exact one_ne_zero⟩

/-- **Sharpness (under standard Lean axioms) counterexample (nondegeneracy on `Circle`)**: `id : S¹
  →
S¹` fails
nondegeneracy at every point, with `localLefschetzDet = 0` and `localLefschetzSign = 0`. -/
theorem atiyahBott_sharpness_degenerate_circle_id :
    ∀ z : Circle, ¬ IsNondegenerateFixedPt (𝓡 1) (id : Circle → Circle) z ∧
      localLefschetzDet (𝓡 1) (id : Circle → Circle) ⟨z, rfl⟩ = 0 ∧
      localLefschetzSign (𝓡 1) (id : Circle → Circle) ⟨z, rfl⟩ = 0 :=
  fun z ↦ ⟨not_isNondegenerateFixedPt_circle_id z,
    localLefschetzDet_circle_id z, localLefschetzSign_circle_id z⟩

/-- **Sharpness (under standard Lean axioms) counterexample (nondegeneracy on `S²`)**: `id : S² →
  S²`
has `L_dR = 2`,
yet every point fails `IsNondegenerateFixedPt` with `localLefschetzDet = 0` and sign `0`. -/
theorem atiyahBott_sharpness_degenerate_sphere_two_id :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    deRhamLefschetzNumber (𝓡 2) (id : S → S) contMDiff_id = 2 ∧
    ∀ x : S, ¬ IsNondegenerateFixedPt (𝓡 2) (id : S → S) x ∧
      localLefschetzDet (𝓡 2) (id : S → S) ⟨x, rfl⟩ = 0 ∧
      localLefschetzSign (𝓡 2) (id : S → S) ⟨x, rfl⟩ = 0 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨by rw [deRhamLefschetzNumber_sphere_id (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (by omega)]; norm_num, fun x ↦ ?_⟩
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hdet : localLefschetzDet (𝓡 2) (id : S → S) ⟨x, rfl⟩ = 0 := by
    have hfpd : fixedPointDerivative (𝓡 2) (id : S → S) ⟨x, rfl⟩ = LinearMap.id := by
      ext v; rw [fixedPointDerivative_apply, mfderiv_id]; rfl
    have h0 : (0 : TangentSpace (𝓡 2) x →ₗ[ℝ] TangentSpace (𝓡 2) x) = (0 : ℝ) • LinearMap.id := by
      ext v; simp
    rw [localLefschetzDet_def, hfpd, sub_self, h0, LinearMap.det_smul, LinearMap.det_id,
      TauCeti.finrank_tangentSpace (I := 𝓡 2) x, finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2),
      zero_pow (by omega : (2 : ℕ) ≠ 0), zero_mul]
  exact ⟨mt (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨x, rfl⟩ mdifferentiableAt_id).mp
    (not_not.mpr hdet), hdet, localLefschetzSign_of_eq_zero hdet⟩

end StandardAxiomsWitnesses

end TauCeti
