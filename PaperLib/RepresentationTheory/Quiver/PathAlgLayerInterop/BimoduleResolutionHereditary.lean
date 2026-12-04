/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HallAlgebra.EulerForm
public import PaperLib.RepresentationTheory.Quiver.LayeringCriteria
public import PaperLib.RepresentationTheory.Quiver.OrientedPath
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Layer
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.BimoduleResolution.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.GradedSimple
public import TauCeti.RepresentationTheory.Quiver.Representation.VertexSimpleModule

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import TauCeti.RepresentationTheory.Quiver.FirstArrow
import TauCeti.RepresentationTheory.Quiver.ModuleDecomposition
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
import TauCeti.RepresentationTheory.Quiver.Radical
import TauCeti.RepresentationTheory.Quiver.Representation.AsModule
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Bimodule Resolutions, Heredity, and Radical-Layering Interoperability for Path Algebras

This module establishes the interoperability bridge connecting quiver path algebras, their
standard bimodule and simple projective resolutions, homological heredity ($\mathrm{Ext}^n = 0$
for $n \ge 2$), Jacobson radicals and admissible-quotient radical layers, and the radical-layering
filtration on coordinate representation spaces `QuiverLayering.radPowSubmodule`.

## Main results

1. **Vertex idempotent decomposition and acyclic dimension**:
   * `RepresentationTheory.QuiverPathInterop.vertexIdempotents_completeOrthogonal`: complete
     orthogonal idempotents, internal direct-sum decomposition of `pathAlgebra k Q` into principal
     idempotent ideals `(Ideal.span {e_v}).restrictScalars k`, and degree-`0` path-length grading.
   * `RepresentationTheory.QuiverPathInterop.acyclicPathAlgebra_finiteDimensional`:
     finite-dimensionality equivalence with acyclicity and exact path-count dimension formula.
2. **Standard bimodule resolution and Hochschild dimension**:
   * `RepresentationTheory.QuiverPathInterop.standardBimoduleResolution_shortExact`,
     `bimodule_hasProjectiveDimensionLT_two`, `hochschildExtDim_ge_two_eq_zero`.
3. **Heredity of path algebras over fields**:
   * `RepresentationTheory.QuiverPathInterop.pathAlgebra_isHereditary`,
     `pathAlgebra_module_extDim_ge_two_eq_zero`, `acyclicPathAlgebra_hereditary_and_nilpotent`.
4. **Graded and ungraded vertex-simple projective resolutions**:
   * `RepresentationTheory.QuiverPathInterop.gradedSimple_standardProjResolution`,
     `vertexSimple_standardProjResolution`.
5. **Jacobson radical, nilpotency, and admissible-quotient radical layers**:
   * `RepresentationTheory.QuiverPathInterop.arrowIdeal_pow_eq_sup_gradeBy`,
     `arrowIdeal_eq_jacobsonRadical_of_acyclic`, `jacobsonRadical_nilpotent_of_acyclic`,
     `admissibleQuotient_radicalLayer_finrank`.
6. **Radical layering and path-length filtration bridge**:
   * `RepresentationTheory.QuiverPathInterop.asModule_radicalPow_eq_sup_radPowSubmodule`,
     `radPowSubmodule_iff_mem_arrowIdeal_pow_smul`, `radicalLayering_matches_pathLengthGrade`.
7. **Concrete witness on `TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)`**:
   * `RepresentationTheory.QuiverPathInterop.a3UniserialRep`, `a3UniserialLayerVec`,
     `sum_a3UniserialLayerVec`, `a3UniserialWitness_radicalLayering`.

## Implementation notes

All results are proved under standard Lean axioms without additional assumptions.
The heredity theorem `pathAlgebra_isHereditary` constructs an explicit two-term projective
resolution $0 \to P_1 \to P_0 \to M \to 0$ for an arbitrary left $kQ$-module $M$ using a
$k$-vector-space basis of each vertex component $e_v M$, proving injectivity of the differential
by top-degree path-length cancellation and exactness by induction on path length.
-/

public section

namespace RepresentationTheory.QuiverPathInterop

open CategoryTheory MulOpposite TauCeti TauCeti.PathAlgebra QuiverLayering
open scoped BigOperators DirectSum TensorProduct ModuleCat

universe u v w r

/-! ### Section 1: Vertex idempotent decomposition and acyclic path algebras -/

section VertexIdempotentsAndAcyclic

/-- **Vertex idempotent decomposition of a path algebra**: for any finite quiver `Q` over a
commutative semiring `k`, the vertex idempotents `e_v` form a complete orthogonal family of
idempotents, `pathAlgebra k Q` decomposes as the internal `k`-direct sum of the principal left
ideals `kQ · e_v`, and the degree-`0` piece of the unit-weight grading `gradeBy k (fun _ ↦ 1)` is
the `k`-span of the vertex idempotents. -/
theorem vertexIdempotents_completeOrthogonal (k : Type w) (Q : Type u)
    [CommSemiring k] [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] :
    CompleteOrthogonalIdempotents (fun v : Q ↦ (vertexIdempotent k v : pathAlgebra k Q)) ∧
      DirectSum.IsInternal (fun v : Q ↦
        (Ideal.span {(vertexIdempotent k v : pathAlgebra k Q)} :
          Ideal (pathAlgebra k Q)).restrictScalars k) ∧
      gradeBy k (Q := Q) (fun {_ _} _ ↦ (1 : ℕ)) 0 =
        Submodule.span k (Set.range (vertexIdempotent k)) := by
  refine ⟨completeOrthogonalIdempotents_vertexIdempotent k Q, ?_, ?_⟩
  · let L : Q → Submodule k (pathAlgebra k Q) := fun v ↦
      (Ideal.span {(vertexIdempotent k v : pathAlgebra k Q)} :
        Ideal (pathAlgebra k Q)).restrictScalars k
    refine ⟨?_, ?_⟩
    · intro x y hxy
      ext u
      have hmul : ∀ z : ⨁ v : Q, L v,
          DirectSum.coeAddMonoidHom L z * vertexIdempotent k u = (z u : pathAlgebra k Q) := by
        intro z
        induction z using DirectSum.induction_on with
        | zero => simp
        | of w x =>
          simp only [DirectSum.coeAddMonoidHom_of]
          by_cases hwu : w = u
          · subst hwu
            simp only [DirectSum.of_eq_same]
            exact (mem_span_singleton_iff_mul_eq_self (vertexIdempotent_mul_self w)).1 x.2
          · have hzero : (DirectSum.of (fun v : Q ↦ L v) w x) u = 0 :=
              DFinsupp.single_eq_of_ne (Ne.symm hwu)
            rw [hzero, ZeroMemClass.coe_zero]
            have hx := (mem_span_singleton_iff_mul_eq_self (vertexIdempotent_mul_self w)).1 x.2
            rw [← hx, mul_assoc, vertexIdempotent_mul_vertexIdempotent_of_ne hwu, mul_zero]
        | add a b ha hb =>
          simp only [map_add, add_mul, ha, hb, DirectSum.add_apply, Submodule.coe_add]
      have h1 := congrArg (· * vertexIdempotent k u) hxy
      rw [hmul x, hmul y] at h1
      exact h1
    · intro a
      refine ⟨∑ v : Q, DirectSum.of (fun v : Q ↦ L v) v
          ⟨a * vertexIdempotent k v,
            Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_singleton _))⟩, ?_⟩
      change DirectSum.coeAddMonoidHom L _ = a
      simp only [map_sum, DirectSum.coeAddMonoidHom_of, ← Finset.mul_sum, ← PathAlgebra.one_def,
        mul_one]
  · rw [congrFun (gradeBy_const_one (k := k) (Q := Q)) 0,
      grade_zero_eq_span_range_vertexIdempotent]

/-- **Acyclic path algebra dimension characterization**: over a division ring `k`, the path algebra
of a finite quiver `Q` with finite arrow sets is finite-dimensional if and only if `Q` is acyclic,
and when `Q` is acyclic its `k`-dimension equals the cardinality of `Quiver.TotalPath Q`. -/
theorem acyclicPathAlgebra_finiteDimensional (k : Type w) (Q : Type u)
    [DivisionRing k] [Quiver.{v} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] :
    (FiniteDimensional k (pathAlgebra k Q) ↔ Quiver.IsAcyclic Q) ∧
      (Quiver.IsAcyclic Q →
        FiniteDimensional k (pathAlgebra k Q) ∧
        Module.finrank k (pathAlgebra k Q) = Nat.card (Quiver.TotalPath Q)) :=
  ⟨finiteDimensional_pathAlgebra_iff_isAcyclic k Q, fun hQ ↦
    ⟨finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ, by
      have _ : Finite (Quiver.TotalPath Q) := finite_paths_of_isAcyclic hQ
      exact Module.finrank_eq_nat_card_basis (pathAlgebraBasis k Q)⟩⟩

end VertexIdempotentsAndAcyclic

/-! ### Section 2: Standard bimodule resolution -/

section StandardBimoduleResolution

/-- **Standard bimodule resolution of a path algebra**: for any finite quiver `Q` over a
commutative ring `k`, the sequence
`0 → ⨁_{b : i ⟶ j} A e_j ⊗_k e_i A → ⨁_v A e_v ⊗_k e_v A → A → 0`
is short exact with projective terms over the enveloping algebra `Aᵉ = A ⊗_k Aᵒᵖ`, and its
differential acts on each arrow summand by right multiplication with `arrowTensorBoundary`. -/
theorem standardBimoduleResolution_shortExact (k : Type w) (Q : Type u)
    [CommRing k] [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)] :
    Function.Injective (arrowTensorDifferential k Q) ∧
      Function.Exact (arrowTensorDifferential k Q) (vertexTensorMul k Q) ∧
      Function.Surjective (vertexTensorMul k Q) ∧
      Module.Projective (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ) (arrowTensorBimodule k Q) ∧
      Module.Projective (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ) (vertexTensorBimodule k Q) ∧
      ∀ (b : Σ i j : Q, i ⟶ j)
        (u : (Ideal.span {arrowTensorIdempotent k Q b} :
          Ideal (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ))),
        (arrowTensorDifferential k Q
          (DirectSum.lof (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ) (Σ i j : Q, i ⟶ j)
            (fun b ↦ (Ideal.span {arrowTensorIdempotent k Q b} :
              Ideal (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ))) b u) :
          pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ) = u * arrowTensorBoundary k Q b :=
  ⟨arrowTensorDifferential_injective (k := k) (Q := Q),
    exact_arrowTensorDifferential_vertexTensorMul (k := k) (Q := Q),
    vertexTensorMul_surjective (k := k) (Q := Q),
    inferInstance, inferInstance,
    fun b u ↦ coe_arrowTensorDifferential_lof (k := k) (Q := Q) b u⟩

end StandardBimoduleResolution

/-! ### Section 3: Bimodule projective dimension and heredity of path algebras -/

section Heredity

private theorem hasProjectiveDimensionLT_two_of_linearMaps (R : Type r) [Ring R]
    {P₁ P₀ M : Type r} [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup P₀] [Module R P₀] [Module.Projective R P₀]
    [AddCommGroup M] [Module R M]
    (f : P₁ →ₗ[R] P₀) (g : P₀ →ₗ[R] M) (hcomp : g.comp f = 0)
    (hinj : Function.Injective f) (hex : Function.Exact f g) (hsurj : Function.Surjective g) :
    HasProjectiveDimensionLT (ModuleCat.of R M) 2 := by
  let S : ShortComplex (ModuleCat.{r} R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (by ext x; exact congrArg (fun φ ↦ φ x) hcomp)
  have hEx : S.Exact :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S := S)).2 hex
  have _ : Mono S.f := (ModuleCat.mono_iff_injective S.f).2 hinj
  have _ : Epi S.g := (ModuleCat.epi_iff_surjective S.g).2 hsurj
  have hSE : S.ShortExact := ShortComplex.ShortExact.mk hEx
  have _ : Projective S.X₁ := (IsProjective.iff_projective P₁).mp inferInstance
  have _ : Projective S.X₂ := (IsProjective.iff_projective P₀).mp inferInstance
  exact hSE.hasProjectiveDimensionLT_X₃ (n := 1) inferInstance inferInstance

/-- As a bimodule over itself (i.e. as a left module over `Aᵉ = A ⊗_k Aᵒᵖ`), the path algebra
`A = pathAlgebra k Q` of a finite quiver over a commutative ring `k` has projective dimension
strictly less than `2`. -/
theorem bimodule_hasProjectiveDimensionLT_two (k : Type w) (Q : Type u)
    [CommRing k] [Quiver.{v} Q] [Finite Q] :
    HasProjectiveDimensionLT
      (ModuleCat.of (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ)
        (Bimodule (AlgHom.id k (pathAlgebra k Q)))) 2 := by
  classical
  have _ : Fintype Q := Fintype.ofFinite Q
  exact hasProjectiveDimensionLT_two_of_linearMaps (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ)
    (arrowTensorDifferential k Q) (vertexTensorMul k Q)
    (vertexTensorMul_comp_arrowTensorDifferential (k := k) (Q := Q))
    (arrowTensorDifferential_injective (k := k) (Q := Q))
    (exact_arrowTensorDifferential_vertexTensorMul (k := k) (Q := Q))
    (vertexTensorMul_surjective (k := k) (Q := Q))

/-- For any finite quiver `Q` over a nontrivial commutative ring `k`, the Hochschild cohomology
dimensions `Ext^n_{Aᵉ}(A, N)` vanish for all `n ≥ 2`. -/
theorem hochschildExtDim_ge_two_eq_zero (k : Type w) (Q : Type u)
    [CommRing k] [Nontrivial k] [Quiver.{v} Q] [Finite Q]
    [Linear k (ModuleCat.{max u v w} (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ))]
    [HasExt.{max u v w} (ModuleCat.{max u v w} (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ))]
    (N : ModuleCat.{max u v w} (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ))
    {n : ℕ} (hn : 2 ≤ n) :
    CategoryTheory.Abelian.extDim.{max u v w} k n
      (ModuleCat.of (pathAlgebra k Q ⊗[k] (pathAlgebra k Q)ᵐᵒᵖ)
        (Bimodule (AlgHom.id k (pathAlgebra k Q)))) N = 0 := by
  have _ := bimodule_hasProjectiveDimensionLT_two k Q
  exact CategoryTheory.Abelian.extDim_eq_zero_of_hasProjectiveDimensionLT k _ N 2 n hn

/-! #### Explicit two-term projective resolution for any `pathAlgebra k Q`-module -/

section ArbitraryModuleResolution

private theorem directSum_finset_sum_apply {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {α : Type*} (s : Finset α) (f : α → ⨁ i, β i) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  map_sum (DFinsupp.evalAddMonoidHom i) f s

variable {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]

private noncomputable abbrev vertexIdeal (v : Q) : Ideal (pathAlgebra k Q) :=
  Ideal.span {(vertexIdempotent k v : pathAlgebra k Q)}

private theorem mem_vertexIdeal_iff (v : Q) {x : pathAlgebra k Q} :
    x ∈ vertexIdeal (k := k) v ↔ x * vertexIdempotent k v = x :=
  mem_span_singleton_iff_mul_eq_self (vertexIdempotent_mul_self v)

private theorem mul_ofArrow_mem_vertexIdeal {i j : Q} (a : i ⟶ j) (x : pathAlgebra k Q) :
    x * ofArrow a ∈ vertexIdeal (k := k) i := by
  rw [mem_vertexIdeal_iff, mul_assoc, ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent]

private theorem ofPath_mem_vertexIdeal {a b : Q} (p : _root_.Quiver.Path a b) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) ∈ vertexIdeal (k := k) a := by
  rw [mem_vertexIdeal_iff, ofPath_mul_vertexIdempotent]

private theorem smul_mem_vertexIdeal (v : Q) (c : k) {x : pathAlgebra k Q}
    (hx : x ∈ vertexIdeal (k := k) v) : c • x ∈ vertexIdeal (k := k) v := by
  rw [mem_vertexIdeal_iff] at hx ⊢; rw [smul_mul_assoc, hx]

private instance instProjectiveVertexIdeal (v : Q) :
    Module.Projective (pathAlgebra k Q) (vertexIdeal (k := k) v) :=
  IsIdempotentElem.projective_span_singleton (R := pathAlgebra k Q)
    (e := vertexIdempotent k v) (vertexIdempotent_mul_self v)

section FixedModule

variable (M : Type (max u v w)) [AddCommGroup M] [Module (pathAlgebra k Q) M]
  [Module k M] [IsScalarTower k (pathAlgebra k Q) M]

private abbrev StdP0Idx : Type (max u v w) :=
  Σ v : Q, Module.Basis.ofVectorSpaceIndex k (vertexComponent k M v)

private abbrev StdP1Idx : Type (max u v w) :=
  Σ (i : Q) (j : Q), (i ⟶ j) × Module.Basis.ofVectorSpaceIndex k (vertexComponent k M i)

private noncomputable abbrev StdP0 : Type (max u v w) :=
  ⨁ p : StdP0Idx (k := k) (Q := Q) M, vertexIdeal (k := k) p.1

private noncomputable abbrev StdP1 : Type (max u v w) :=
  ⨁ q : StdP1Idx (k := k) (Q := Q) M, vertexIdeal (k := k) q.2.1

private def IsDegZero (z : StdP0 (k := k) (Q := Q) M) : Prop :=
  ∀ u β, ∃ c : k, (z ⟨u, β⟩ : pathAlgebra k Q) = c • vertexIdempotent k u

private theorem isDegZero_sum_smul {ι : Type*} (s : Finset ι) (a : ι → k)
    (z : ι → StdP0 (k := k) (Q := Q) M) (hz : ∀ i, IsDegZero (k := k) (Q := Q) M (z i)) :
    IsDegZero (k := k) (Q := Q) M (∑ i ∈ s, a i • z i) := by
  intro u β
  choose c hc using fun i ↦ hz i u β
  refine ⟨∑ i ∈ s, a i * c i, ?_⟩
  rw [directSum_finset_sum_apply, Submodule.coe_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DFinsupp.smul_apply, Submodule.coe_smul_of_tower, hc, smul_smul]

private noncomputable def vertexBasis (v : Q) :
    Module.Basis (Module.Basis.ofVectorSpaceIndex k (vertexComponent k M v)) k
      (vertexComponent k M v) :=
  Module.Basis.ofVectorSpace k (vertexComponent k M v)

private noncomputable def arrowActionCoeff {i j : Q} (a : i ⟶ j)
    (α : Module.Basis.ofVectorSpaceIndex k (vertexComponent k M i)) :
    Module.Basis.ofVectorSpaceIndex k (vertexComponent k M j) →₀ k :=
  (vertexBasis (k := k) (Q := Q) M j).repr
    ⟨(ofArrow a : pathAlgebra k Q) • (vertexBasis (k := k) (Q := Q) M i α : M), by
      rw [ofArrow_eq_ofPath]; exact ofPath_smul_mem_vertexComponent a.toPath _⟩

private theorem sum_arrowActionCoeff_smul {i j : Q} (a : i ⟶ j)
    (α : Module.Basis.ofVectorSpaceIndex k (vertexComponent k M i)) :
    ∑ β ∈ (arrowActionCoeff (k := k) (Q := Q) M a α).support,
        arrowActionCoeff (k := k) (Q := Q) M a α β •
          (vertexBasis (k := k) (Q := Q) M j β : M) =
      (ofArrow a : pathAlgebra k Q) • (vertexBasis (k := k) (Q := Q) M i α : M) := by
  have h := (vertexBasis (k := k) (Q := Q) M j).linearCombination_repr
    ⟨(ofArrow a : pathAlgebra k Q) • (vertexBasis (k := k) (Q := Q) M i α : M), by
      rw [ofArrow_eq_ofPath]; exact ofPath_smul_mem_vertexComponent a.toPath _⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  have hval := congrArg Subtype.val h
  rwa [Submodule.coe_sum] at hval

variable [DecidableEq Q]
  [∀ v : Q, DecidableEq (Module.Basis.ofVectorSpaceIndex k (vertexComponent k M v))]

private noncomputable abbrev lofP0 (p : StdP0Idx (k := k) (Q := Q) M) :
    vertexIdeal (k := k) p.1 →ₗ[pathAlgebra k Q] StdP0 (k := k) (Q := Q) M :=
  DirectSum.lof (pathAlgebra k Q) (StdP0Idx (k := k) (Q := Q) M)
    (fun q ↦ vertexIdeal (k := k) q.1) p

private noncomputable def stdAugmentation : StdP0 (k := k) (Q := Q) M →ₗ[pathAlgebra k Q] M :=
  DirectSum.toModule (pathAlgebra k Q) (StdP0Idx (k := k) (Q := Q) M) M fun p ↦
    { toFun := fun x ↦ (x : pathAlgebra k Q) • (vertexBasis (k := k) (Q := Q) M p.1 p.2 : M)
      map_add' := fun x y ↦ add_smul (x : pathAlgebra k Q) (y : pathAlgebra k Q) _
      map_smul' := fun r x ↦ mul_smul r (x : pathAlgebra k Q) _ }

private theorem stdAugmentation_lof (p : StdP0Idx (k := k) (Q := Q) M)
    (x : vertexIdeal (k := k) p.1) :
    stdAugmentation (k := k) (Q := Q) M (lofP0 (k := k) (Q := Q) M p x) =
      (x : pathAlgebra k Q) • (vertexBasis (k := k) (Q := Q) M p.1 p.2 : M) := by
  simp [stdAugmentation, lofP0]

private theorem stdAugmentation_surjective :
    Function.Surjective (stdAugmentation (k := k) (Q := Q) M) := by
  have _ : Fintype Q := Fintype.ofFinite Q
  intro m
  refine ⟨∑ v : Q,
      ∑ α ∈ ((vertexBasis (k := k) (Q := Q) M v).repr (vertexProjection k M v m)).support,
      lofP0 (k := k) (Q := Q) M ⟨v, α⟩
        ⟨(vertexBasis (k := k) (Q := Q) M v).repr (vertexProjection k M v m) α •
            vertexIdempotent k v,
          smul_mem_vertexIdeal v _ (by rw [mem_vertexIdeal_iff, vertexIdempotent_mul_self])⟩, ?_⟩
  rw [map_sum]
  have hinner (v : Q) :
      stdAugmentation (k := k) (Q := Q) M
        (∑ α ∈ ((vertexBasis (k := k) (Q := Q) M v).repr (vertexProjection k M v m)).support,
          lofP0 (k := k) (Q := Q) M ⟨v, α⟩
            ⟨(vertexBasis (k := k) (Q := Q) M v).repr (vertexProjection k M v m) α •
                vertexIdempotent k v,
              smul_mem_vertexIdeal v _
                (by rw [mem_vertexIdeal_iff, vertexIdempotent_mul_self])⟩) =
        (vertexProjection k M v m : M) := by
    rw [map_sum]
    have hrepr :=
      (vertexBasis (k := k) (Q := Q) M v).linearCombination_repr (vertexProjection k M v m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    have hval := congrArg Subtype.val hrepr
    rw [Submodule.coe_sum] at hval; rw [← hval]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [stdAugmentation_lof]; dsimp only
    rw [smul_assoc, vertexIdempotent_smul_eq_self_of_mem_vertexComponent
      (vertexBasis (k := k) (Q := Q) M v α).2]
    rfl
  simp only [hinner, sum_coe_vertexProjection]

private theorem lofP0_smul_k (p : StdP0Idx (k := k) (Q := Q) M) (c : k)
    (x : vertexIdeal (k := k) p.1) :
    lofP0 (k := k) (Q := Q) M p (c • x) = c • lofP0 (k := k) (Q := Q) M p x := by
  rw [← algebraMap_smul (pathAlgebra k Q) c x,
    ← algebraMap_smul (pathAlgebra k Q) c (lofP0 (k := k) (Q := Q) M p x), map_smul]

variable [∀ i j : Q, DecidableEq (i ⟶ j)]

private noncomputable abbrev lofP1 (q : StdP1Idx (k := k) (Q := Q) M) :
    vertexIdeal (k := k) q.2.1 →ₗ[pathAlgebra k Q] StdP1 (k := k) (Q := Q) M :=
  DirectSum.lof (pathAlgebra k Q) (StdP1Idx (k := k) (Q := Q) M)
    (fun q' ↦ vertexIdeal (k := k) q'.2.1) q

private noncomputable def stdDifferentialComp (q : StdP1Idx (k := k) (Q := Q) M) :
    vertexIdeal (k := k) q.2.1 →ₗ[pathAlgebra k Q] StdP0 (k := k) (Q := Q) M where
  toFun x :=
    lofP0 (k := k) (Q := Q) M ⟨q.1, q.2.2.2⟩
        ⟨(x : pathAlgebra k Q) * ofArrow q.2.2.1, mul_ofArrow_mem_vertexIdeal q.2.2.1 _⟩ -
      ∑ β ∈ (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2).support,
        lofP0 (k := k) (Q := Q) M ⟨q.2.1, β⟩
          ⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (x : pathAlgebra k Q),
            smul_mem_vertexIdeal q.2.1 _ x.2⟩
  map_add' x y := by
    have h1 :
        (⟨((x + y : vertexIdeal (k := k) q.2.1) : pathAlgebra k Q) * ofArrow q.2.2.1,
          mul_ofArrow_mem_vertexIdeal q.2.2.1 _⟩ : vertexIdeal (k := k) q.1) =
        ⟨(x : pathAlgebra k Q) * ofArrow q.2.2.1, mul_ofArrow_mem_vertexIdeal q.2.2.1 _⟩ +
          ⟨(y : pathAlgebra k Q) * ofArrow q.2.2.1, mul_ofArrow_mem_vertexIdeal q.2.2.1 _⟩ :=
      Subtype.ext (add_mul _ _ _)
    have h2 (β : Module.Basis.ofVectorSpaceIndex k (vertexComponent k M q.2.1)) :
        (⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β •
            ((x + y : vertexIdeal (k := k) q.2.1) : pathAlgebra k Q),
          smul_mem_vertexIdeal q.2.1 _ (x + y).2⟩ : vertexIdeal (k := k) q.2.1) =
        ⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (x : pathAlgebra k Q),
          smul_mem_vertexIdeal q.2.1 _ x.2⟩ +
        ⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (y : pathAlgebra k Q),
          smul_mem_vertexIdeal q.2.1 _ y.2⟩ :=
      Subtype.ext (smul_add _ _ _)
    simp only [h1, map_add, h2, Finset.sum_add_distrib]; abel
  map_smul' r x := by
    have h1 :
        (⟨((r • x : vertexIdeal (k := k) q.2.1) : pathAlgebra k Q) * ofArrow q.2.2.1,
          mul_ofArrow_mem_vertexIdeal q.2.2.1 _⟩ : vertexIdeal (k := k) q.1) =
        r • ⟨(x : pathAlgebra k Q) * ofArrow q.2.2.1, mul_ofArrow_mem_vertexIdeal q.2.2.1 _⟩ :=
      Subtype.ext (mul_assoc _ _ _)
    have h2 (β : Module.Basis.ofVectorSpaceIndex k (vertexComponent k M q.2.1)) :
        (⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β •
            ((r • x : vertexIdeal (k := k) q.2.1) : pathAlgebra k Q),
          smul_mem_vertexIdeal q.2.1 _ (r • x).2⟩ : vertexIdeal (k := k) q.2.1) =
        r • ⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (x : pathAlgebra k Q),
          smul_mem_vertexIdeal q.2.1 _ x.2⟩ :=
      Subtype.ext (mul_smul_comm _ r (x : pathAlgebra k Q)).symm
    simp only [h1, map_smul, h2, ← Finset.smul_sum, RingHom.id_apply, smul_sub]

private noncomputable def stdDifferential :
    StdP1 (k := k) (Q := Q) M →ₗ[pathAlgebra k Q] StdP0 (k := k) (Q := Q) M :=
  DirectSum.toModule (pathAlgebra k Q) (StdP1Idx (k := k) (Q := Q) M)
    (StdP0 (k := k) (Q := Q) M) (stdDifferentialComp (k := k) (Q := Q) M)

private theorem stdDifferential_lof (q : StdP1Idx (k := k) (Q := Q) M)
    (x : vertexIdeal (k := k) q.2.1) :
    stdDifferential (k := k) (Q := Q) M (lofP1 (k := k) (Q := Q) M q x) =
      lofP0 (k := k) (Q := Q) M ⟨q.1, q.2.2.2⟩
          ⟨(x : pathAlgebra k Q) * ofArrow q.2.2.1, mul_ofArrow_mem_vertexIdeal q.2.2.1 _⟩ -
        ∑ β ∈ (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2).support,
          lofP0 (k := k) (Q := Q) M ⟨q.2.1, β⟩
            ⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (x : pathAlgebra k Q),
              smul_mem_vertexIdeal q.2.1 _ x.2⟩ := by
  simp [stdDifferential, stdDifferentialComp, lofP1]

private theorem stdAugmentation_comp_stdDifferential :
    (stdAugmentation (k := k) (Q := Q) M).comp (stdDifferential (k := k) (Q := Q) M) = 0 := by
  apply DirectSum.linearMap_ext
  intro q; ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, stdDifferential_lof, map_sub, map_sum,
    stdAugmentation_lof]
  have hsum :
      ∑ β ∈ (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2).support,
          (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (x : pathAlgebra k Q)) •
            (vertexBasis (k := k) (Q := Q) M q.2.1 β : M) =
        (x : pathAlgebra k Q) •
          ∑ β ∈ (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2).support,
            arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β •
              (vertexBasis (k := k) (Q := Q) M q.2.1 β : M) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [smul_assoc, smul_comm (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β)
      (x : pathAlgebra k Q)]
  rw [hsum, sum_arrowActionCoeff_smul, mul_smul, sub_self]

private theorem stdDifferential_apply_coe [DecidableEq (pathAlgebra k Q)]
    (y : StdP1 (k := k) (Q := Q) M) (p : StdP0Idx (k := k) (Q := Q) M) :
    ((stdDifferential (k := k) (Q := Q) M y p : vertexIdeal (k := k) p.1) : pathAlgebra k Q) =
      ∑ q ∈ y.support,
        ((stdDifferentialComp (k := k) (Q := Q) M q (y q) p : vertexIdeal (k := k) p.1) :
          pathAlgebra k Q) := by
  have hy : y = ∑ q ∈ y.support, lofP1 (k := k) (Q := Q) M q (y q) :=
    (DFinsupp.sum_single (f := y)).symm
  conv_lhs => rw [hy]
  rw [map_sum, directSum_finset_sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [stdDifferential, lofP1]

private theorem stdDifferential_injective :
    Function.Injective (stdDifferential (k := k) (Q := Q) M) := by
  classical
  rw [injective_iff_map_eq_zero]; intro y hy; by_contra hne
  have hsupp_ne : y.support.Nonempty :=
    Finset.nonempty_of_ne_empty fun h ↦ hne (DFinsupp.support_eq_empty.1 h)
  let pairs : Finset (StdP1Idx (k := k) (Q := Q) M × Quiver.TotalPath Q) :=
    y.support.biUnion fun q ↦
      (((pathAlgebraBasis k Q).repr (y q : pathAlgebra k Q)).support).image (fun x ↦ (q, x))
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨q, hq⟩ := hsupp_ne
    have hyq : (y q : pathAlgebra k Q) ≠ 0 := fun h0 ↦
      (DFinsupp.mem_support_iff.1 hq) (Subtype.ext h0)
    have hrepr_ne : ((pathAlgebraBasis k Q).repr (y q : pathAlgebra k Q)).support.Nonempty :=
      Finsupp.support_nonempty_iff.2 fun h0 ↦
        hyq ((pathAlgebraBasis k Q).repr.injective (by simpa using h0))
    obtain ⟨x, hx⟩ := hrepr_ne
    exact ⟨(q, x), Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩
  obtain ⟨⟨q₀, x₀⟩, hmem₀, hmax⟩ := pairs.exists_max_image (fun px ↦ px.2.2.2.length) hpairs_ne
  obtain ⟨q₀', q₀_in, hx₀_img⟩ := Finset.mem_biUnion.1 hmem₀
  obtain ⟨x₀', hx₀'_supp, hpair_eq⟩ := Finset.mem_image.1 hx₀_img
  cases hpair_eq
  obtain ⟨s₀, t₀, r₀⟩ := x₀
  have hcoeff_ne : (pathAlgebraBasis k Q).repr (y q₀ : pathAlgebra k Q) ⟨s₀, t₀, r₀⟩ ≠ 0 :=
    Finsupp.mem_support_iff.1 hx₀'_supp
  have hs₀ : s₀ = q₀.2.1 := by
    have hrep := congrArg (fun F ↦ (pathAlgebraBasis k Q).repr F ⟨s₀, t₀, r₀⟩)
      ((mem_vertexIdeal_iff q₀.2.1).1 (y q₀).2)
    rw [pathAlgebraBasis_repr_mul_vertexIdempotent] at hrep
    by_contra hne_s
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_s] at hrep
    exact hcoeff_ne hrep.symm
  subst hs₀
  let p₀ : StdP0Idx (k := k) (Q := Q) M := ⟨q₀.1, q₀.2.2.2⟩
  let z₀ : Quiver.TotalPath Q := ⟨q₀.1, t₀, q₀.2.2.1.toPath.comp r₀⟩
  have hz₀_len : ∀ q ∈ y.support,
      (pathAlgebraBasis k Q).repr (y q : pathAlgebra k Q) z₀ = 0 := by
    intro q hq; by_contra hnz
    have hle := hmax (q, z₀)
      (Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image.2 ⟨z₀, Finsupp.mem_support_iff.2 hnz, rfl⟩⟩)
    dsimp only at hle
    have hlen_z : z₀.2.2.length = r₀.length + 1 := by
      simp [z₀, _root_.Quiver.Path.length_comp, add_comm]
    omega
  have hcomp_zero :
      (pathAlgebraBasis k Q).repr
        ((stdDifferential (k := k) (Q := Q) M y p₀ : vertexIdeal (k := k) p₀.1) : pathAlgebra k Q)
        z₀ = 0 := by rw [hy]; simp
  rw [stdDifferential_apply_coe, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hcomp_zero
  have hterm (q : StdP1Idx (k := k) (Q := Q) M) (hq : q ∈ y.support) :
      (pathAlgebraBasis k Q).repr
        ((stdDifferentialComp (k := k) (Q := Q) M q (y q) p₀ : vertexIdeal (k := k) p₀.1) :
          pathAlgebra k Q) z₀ =
      if q = q₀ then (pathAlgebraBasis k Q).repr (y q₀ : pathAlgebra k Q) ⟨q₀.2.1, t₀, r₀⟩
      else 0 := by
    have hneg_zero :
        (pathAlgebraBasis k Q).repr
          (((∑ β ∈ (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2).support,
            lofP0 (k := k) (Q := Q) M ⟨q.2.1, β⟩
              ⟨arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (y q : pathAlgebra k Q),
                smul_mem_vertexIdeal q.2.1 _ (y q).2⟩) p₀ : vertexIdeal (k := k) p₀.1) :
            pathAlgebra k Q) z₀ = 0 := by
      rw [directSum_finset_sum_apply, Submodule.coe_sum, map_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      by_cases hpeq : (⟨q.2.1, β⟩ : StdP0Idx (k := k) (Q := Q) M) = p₀
      · rw [← hpeq, lofP0, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        change (pathAlgebraBasis k Q).repr
          (arrowActionCoeff (k := k) (Q := Q) M q.2.2.1 q.2.2.2 β • (y q : pathAlgebra k Q)) z₀ = 0
        rw [map_smul, Finsupp.smul_apply, hz₀_len q hq, smul_zero]
      · rw [lofP0, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpeq)]; simp
    change (pathAlgebraBasis k Q).repr (_ - _) z₀ = _
    rw [map_sub, Finsupp.sub_apply, hneg_zero, sub_zero]
    by_cases hpeq : (⟨q.1, q.2.2.2⟩ : StdP0Idx (k := k) (Q := Q) M) = p₀
    · rcases q with ⟨i, j, a, α⟩; rcases q₀ with ⟨i₀, j₀, a₀, α₀⟩
      dsimp only [p₀] at hpeq ⊢
      have hi : i = i₀ := congrArg Sigma.fst hpeq; subst hi
      have hα : α = α₀ := by simpa using hpeq
      subst hα
      simp only [lofP0, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      by_cases hja : (⟨j, a⟩ : Σ c : Q, i ⟶ c) = ⟨j₀, a₀⟩
      · have hj : j = j₀ := congrArg Sigma.fst hja; subst hj
        have ha : a = a₀ := by simpa using hja
        subst ha
        simp only [↓reduceIte, z₀, pathAlgebraBasis_repr_mul_ofArrow_toPath_comp]
      · have hqne : (⟨i, j, a, α⟩ : StdP1Idx (k := k) (Q := Q) M) ≠ ⟨i, j₀, a₀, α⟩ := by
          intro h; apply hja
          have hj : j = j₀ := by
            simpa using congrArg (fun q : StdP1Idx (k := k) (Q := Q) M ↦ q.2.1) h
          subst hj
          have ha : a = a₀ := by simpa using h
          subst ha; rfl
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqne]
        exact pathAlgebraBasis_repr_mul_ofArrow_toPath_comp_of_ne a₀ a hja r₀ _
    · have hqne : q ≠ q₀ := fun h ↦ hpeq (by subst h; rfl)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqne, lofP0, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpeq)]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd q₀_in h] at hcomp_zero
  exact hcoeff_ne hcomp_zero

private theorem exists_degZero_sub_mem_range_stdDifferential_of_ofPath :
    ∀ (n : ℕ) {v t : Q} (p : _root_.Quiver.Path v t) (_ : p.length = n)
      (α : Module.Basis.ofVectorSpaceIndex k (vertexComponent k M v)),
      ∃ z : StdP0 (k := k) (Q := Q) M, IsDegZero (k := k) (Q := Q) M z ∧
        lofP0 (k := k) (Q := Q) M ⟨v, α⟩ ⟨ofPath ⟨v, t, p⟩, ofPath_mem_vertexIdeal p⟩ - z ∈
          LinearMap.range (stdDifferential (k := k) (Q := Q) M) := by
  intro n; induction n with
  | zero =>
    intro v t p hp α
    cases p with
    | nil =>
      refine ⟨lofP0 (k := k) (Q := Q) M ⟨v, α⟩
          ⟨ofPath ⟨v, v, _root_.Quiver.Path.nil⟩, ofPath_mem_vertexIdeal _⟩, ?_, by simp⟩
      intro u β
      by_cases h : (⟨v, α⟩ : StdP0Idx (k := k) (Q := Q) M) = ⟨u, β⟩
      · cases h
        exact ⟨1, by simp [lofP0, DirectSum.lof_eq_of, DirectSum.of_eq_same,
          vertexIdempotent_eq_ofPath]⟩
      · exact ⟨0, by rw [lofP0, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; simp⟩
    | cons _ _ => simp at hp
  | succ n ih =>
    intro v t p hp α
    cases hs : pathFirstArrowEquiv v t p with
    | inl h =>
      rcases h with ⟨rfl⟩
      have hp_nil : p = _root_.Quiver.Path.nil :=
        (pathFirstArrowEquiv v v).injective (by rw [hs]; exact (pathFirstArrowEquiv_nil v).symm)
      subst hp_nil; simp at hp
    | inr y =>
      rcases y with ⟨j, a, q⟩
      have hp_eq : p = a.toPath.comp q := by
        have := (pathFirstArrowEquiv v t).symm_apply_apply p
        rw [hs, pathFirstArrowEquiv_symm_inr] at this; exact this.symm
      subst hp_eq
      have hq_len : q.length = n := by
        have hlen : (a.toPath.comp q).length = 1 + q.length := by
          simp [_root_.Quiver.Path.length_comp]
        omega
      choose z hz_deg hz_mem using fun β ↦ ih q hq_len β
      let s := (arrowActionCoeff (k := k) (Q := Q) M a α).support
      let z_tot : StdP0 (k := k) (Q := Q) M :=
        ∑ β ∈ s, arrowActionCoeff (k := k) (Q := Q) M a α β • z β
      refine ⟨z_tot, isDegZero_sum_smul (k := k) (Q := Q) M s _ z hz_deg, ?_⟩
      have hstep :
          lofP0 (k := k) (Q := Q) M ⟨v, α⟩
              ⟨ofPath ⟨v, t, a.toPath.comp q⟩, ofPath_mem_vertexIdeal _⟩ -
            ∑ β ∈ s, arrowActionCoeff (k := k) (Q := Q) M a α β •
                lofP0 (k := k) (Q := Q) M ⟨j, β⟩ ⟨ofPath ⟨j, t, q⟩, ofPath_mem_vertexIdeal q⟩ ∈
          LinearMap.range (stdDifferential (k := k) (Q := Q) M) := by
        refine ⟨lofP1 (k := k) (Q := Q) M ⟨v, j, a, α⟩
            ⟨ofPath ⟨j, t, q⟩, ofPath_mem_vertexIdeal q⟩, ?_⟩
        rw [stdDifferential_lof]; congr 1
        · congr 1; ext
          change (ofPath ⟨j, t, q⟩ : pathAlgebra k Q) * ofArrow a = ofPath ⟨v, t, a.toPath.comp q⟩
          rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
        · exact Finset.sum_congr rfl fun β _ ↦
            lofP0_smul_k (k := k) (Q := Q) M ⟨j, β⟩ (arrowActionCoeff (k := k) (Q := Q) M a α β)
              ⟨ofPath ⟨j, t, q⟩, ofPath_mem_vertexIdeal q⟩
      have htail :
          (∑ β ∈ s, arrowActionCoeff (k := k) (Q := Q) M a α β •
              lofP0 (k := k) (Q := Q) M ⟨j, β⟩ ⟨ofPath ⟨j, t, q⟩, ofPath_mem_vertexIdeal q⟩) -
            z_tot ∈ LinearMap.range (stdDifferential (k := k) (Q := Q) M) := by
        have heq :
            (∑ β ∈ s, arrowActionCoeff (k := k) (Q := Q) M a α β •
                lofP0 (k := k) (Q := Q) M ⟨j, β⟩ ⟨ofPath ⟨j, t, q⟩, ofPath_mem_vertexIdeal q⟩) -
              z_tot =
              ∑ β ∈ s, arrowActionCoeff (k := k) (Q := Q) M a α β •
                (lofP0 (k := k) (Q := Q) M ⟨j, β⟩
                  ⟨ofPath ⟨j, t, q⟩, ofPath_mem_vertexIdeal q⟩ - z β) := by
          simp only [z_tot, smul_sub, Finset.sum_sub_distrib]
        rw [heq]
        refine Submodule.sum_mem _ fun β _ ↦ ?_
        rw [← algebraMap_smul (pathAlgebra k Q)]
        exact Submodule.smul_mem _ _ (hz_mem β)
      simpa only [sub_add_sub_cancel] using Submodule.add_mem _ hstep htail

private theorem exists_degZero_sub_mem_range_stdDifferential (w : StdP0 (k := k) (Q := Q) M) :
    ∃ z : StdP0 (k := k) (Q := Q) M, IsDegZero (k := k) (Q := Q) M z ∧
      w - z ∈ LinearMap.range (stdDifferential (k := k) (Q := Q) M) := by
  classical
  have hsingle (p : StdP0Idx (k := k) (Q := Q) M) (x : vertexIdeal (k := k) p.1) :
      ∃ z : StdP0 (k := k) (Q := Q) M, IsDegZero (k := k) (Q := Q) M z ∧
        lofP0 (k := k) (Q := Q) M p x - z ∈
          LinearMap.range (stdDifferential (k := k) (Q := Q) M) := by
    rcases p with ⟨v, α⟩
    let supp := ((pathAlgebraBasis k Q).repr (x : pathAlgebra k Q)).support
    have hstart : ∀ y ∈ supp, y.1 = v := by
      intro y hy
      have hrep := congrArg (fun F ↦ (pathAlgebraBasis k Q).repr F y)
        ((mem_vertexIdeal_iff v).1 x.2)
      rw [pathAlgebraBasis_repr_mul_vertexIdempotent] at hrep
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hrep
      exact (Finsupp.mem_support_iff.1 hy) hrep.symm
    have hx_eq :
        x = ∑ y ∈ supp.attach,
          (pathAlgebraBasis k Q).repr (x : pathAlgebra k Q) y.1 •
            (⟨ofPath y.1, by
              rcases y with ⟨⟨s, t, r⟩, hy⟩
              have hs : s = v := hstart _ hy; subst hs; exact ofPath_mem_vertexIdeal r⟩ :
              vertexIdeal (k := k) v) := by
      ext
      have htot := (pathAlgebraBasis k Q).linearCombination_repr (x : pathAlgebra k Q)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at htot
      conv_lhs => rw [← htot]
      rw [Submodule.coe_sum, ← Finset.sum_attach supp]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [coe_pathAlgebraBasis]
    have hterm (y : {y // y ∈ supp}) :
        ∃ z : StdP0 (k := k) (Q := Q) M, IsDegZero (k := k) (Q := Q) M z ∧
          lofP0 (k := k) (Q := Q) M ⟨v, α⟩
              ⟨ofPath y.1, by
                rcases y with ⟨⟨s, t, r⟩, hy⟩
                have hs : s = v := hstart _ hy; subst hs; exact ofPath_mem_vertexIdeal r⟩ - z ∈
            LinearMap.range (stdDifferential (k := k) (Q := Q) M) := by
      rcases y with ⟨⟨s, t, r⟩, hy⟩
      have hs : s = v := hstart _ hy; subst hs
      exact exists_degZero_sub_mem_range_stdDifferential_of_ofPath (k := k) (Q := Q) M
        r.length r rfl α
    choose z hz_deg hz_mem using hterm
    refine ⟨∑ y ∈ supp.attach, (pathAlgebraBasis k Q).repr (x : pathAlgebra k Q) y.1 • z y,
      isDegZero_sum_smul (k := k) (Q := Q) M supp.attach _ z hz_deg, ?_⟩
    have hrewrite :
        lofP0 (k := k) (Q := Q) M ⟨v, α⟩ x -
          ∑ y ∈ supp.attach, (pathAlgebraBasis k Q).repr (x : pathAlgebra k Q) y.1 • z y =
        ∑ y ∈ supp.attach,
          (pathAlgebraBasis k Q).repr (x : pathAlgebra k Q) y.1 •
            (lofP0 (k := k) (Q := Q) M ⟨v, α⟩
                ⟨ofPath y.1, by
                  rcases y with ⟨⟨s, t, r⟩, hy⟩
                  have hs : s = v := hstart _ hy; subst hs; exact ofPath_mem_vertexIdeal r⟩ -
                z y) := by
      conv_lhs => arg 1; rw [hx_eq]
      rw [map_sum]
      simp only [lofP0_smul_k (k := k) (Q := Q) M ⟨v, α⟩, smul_sub, Finset.sum_sub_distrib]
    rw [hrewrite]
    refine Submodule.sum_mem _ fun y _ ↦ ?_
    rw [← algebraMap_smul (pathAlgebra k Q)]
    exact Submodule.smul_mem _ _ (hz_mem y)
  have hw : w = ∑ p ∈ w.support, lofP0 (k := k) (Q := Q) M p (w p) :=
    (DFinsupp.sum_single (f := w)).symm
  choose z hz_deg hz_mem using fun p : StdP0Idx (k := k) (Q := Q) M ↦ hsingle p (w p)
  refine ⟨∑ p ∈ w.support, z p, ?_, ?_⟩
  · simpa only [one_smul] using isDegZero_sum_smul (k := k) (Q :=
    Q) M w.support (fun _ ↦ 1) z hz_deg
  · have hrewrite :
        w - ∑ p ∈ w.support, z p =
          ∑ p ∈ w.support, (lofP0 (k := k) (Q := Q) M p (w p) - z p) := by
      conv_lhs => arg 1; rw [hw]
      rw [Finset.sum_sub_distrib]
    rw [hrewrite]
    exact Submodule.sum_mem _ fun p _ ↦ hz_mem p

private theorem exact_stdDifferential_stdAugmentation :
    Function.Exact (stdDifferential (k := k) (Q := Q) M)
      (stdAugmentation (k := k) (Q := Q) M) := by
  classical
  intro w; constructor
  · intro hw
    obtain ⟨z, hz_deg, hwz⟩ := exists_degZero_sub_mem_range_stdDifferential (k := k) (Q := Q) M w
    have hgz : stdAugmentation (k := k) (Q := Q) M z = 0 := by
      rcases hwz with ⟨y, hy⟩
      have h0 : stdAugmentation (k := k) (Q := Q) M (w - z) = 0 := by
        rw [← hy]
        exact congrArg (fun φ ↦ φ y) (stdAugmentation_comp_stdDifferential (k := k) (Q := Q) M)
      rw [map_sub, hw, zero_sub, neg_eq_zero] at h0; exact h0
    have hz_zero : z = 0 := by
      choose c hc using hz_deg; ext ⟨u, β⟩
      have hz_sum : z = ∑ p ∈ z.support, lofP0 (k := k) (Q := Q) M p (z p) :=
        (DFinsupp.sum_single (f := z)).symm
      have hval :
          (∑ p ∈ z.support,
              (vertexProjection k M u
                (stdAugmentation (k := k) (Q := Q) M
                  (lofP0 (k := k) (Q := Q) M p (z p))) : M)) = 0 := by
        rw [← Submodule.coe_sum, ← map_sum, ← map_sum, ← hz_sum, hgz, map_zero, Submodule.coe_zero]
      have hlin :
          (∑ p ∈ z.support,
              if p.1 = u then c p.1 p.2 • (vertexBasis (k := k) (Q := Q) M p.1 p.2 : M)
              else 0) = 0 := by
        refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hval
        rw [stdAugmentation_lof, hc p.1 p.2, smul_assoc,
          vertexIdempotent_smul_eq_self_of_mem_vertexComponent
            (vertexBasis (k := k) (Q := Q) M p.1 p.2).2]
        split_ifs with hp
        · subst hp
          exact (coe_vertexProjection_apply_of_mem
            (Submodule.smul_mem _ _ (vertexBasis (k := k) (Q := Q) M p.1 p.2).2)).symm
        · exact (coe_vertexProjection_apply_eq_zero_of_ne (Ne.symm hp)
            (Submodule.smul_mem _ _ (vertexBasis (k := k) (Q := Q) M p.1 p.2).2)).symm
      let P_u : StdP0Idx (k := k) (Q := Q) M → Prop := fun p ↦ p.1 = u
      have hp_eq : ∀ p : {p // p ∈ z.support.filter P_u}, p.1.1 = u :=
        fun p ↦ (Finset.mem_filter.1 p.2).2
      let S_u : Finset (Module.Basis.ofVectorSpaceIndex k (vertexComponent k M u)) :=
        (z.support.filter P_u).attach.image fun p ↦
          cast (congrArg (fun v ↦ ↥(Module.Basis.ofVectorSpaceIndex k (vertexComponent k M v)))
            (hp_eq p)) p.1.2
      have hcomb : ∑ γ ∈ S_u, c u γ • vertexBasis (k := k) (Q := Q) M u γ = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero, ← hlin, ← Finset.sum_filter (p := P_u),
          ← Finset.sum_attach (z.support.filter P_u), Finset.sum_image]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rcases p with ⟨⟨v, γ⟩, hp⟩
          have hv : v = u := (Finset.mem_filter.1 hp).2
          subst hv; rfl
        · intro p₁ _ p₂ _ hcast
          rcases p₁ with ⟨⟨v₁, γ₁⟩, hp₁⟩; rcases p₂ with ⟨⟨v₂, γ₂⟩, hp₂⟩
          have hv₁ : v₁ = u := (Finset.mem_filter.1 hp₁).2
          have hv₂ : v₂ = u := (Finset.mem_filter.1 hp₂).2
          subst hv₁; subst hv₂; simpa using hcast
      have hzero_coeff : ∀ γ ∈ S_u, c u γ = 0 :=
        linearIndependent_iff'.1 (vertexBasis (k := k) (Q := Q) M u).linearIndependent S_u
          (fun γ ↦ c u γ) hcomb
      change ((z ⟨u, β⟩ : vertexIdeal (k := k) u) : pathAlgebra k Q) = 0
      by_cases hmem : (⟨u, β⟩ : StdP0Idx (k := k) (Q := Q) M) ∈ z.support
      · have hβ_in : β ∈ S_u :=
          Finset.mem_image.2 ⟨⟨⟨u, β⟩, Finset.mem_filter.2 ⟨hmem, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [hc u β, hzero_coeff β hβ_in, zero_smul]
      · simp [DFinsupp.notMem_support_iff.1 hmem]
    rw [hz_zero, sub_zero] at hwz; exact hwz
  · rintro ⟨y, rfl⟩
    exact congrArg (fun φ ↦ φ y) (stdAugmentation_comp_stdDifferential (k := k) (Q := Q) M)

end FixedModule

private theorem hasProjectiveDimensionLT_two_pathAlgebra_module
    (M : ModuleCat.{max u v w} (pathAlgebra k Q)) :
    HasProjectiveDimensionLT M 2 := by
  classical
  let _ : Module k M := Module.compHom (M : Type (max u v w)) (algebraMap k (pathAlgebra k Q))
  have _ : IsScalarTower k (pathAlgebra k Q) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.Projective (pathAlgebra k Q) (StdP1 (k := k) (Q := Q) (M : Type (max u v w))) :=
    (Module.Projective.directSum_iff).2 fun _ ↦ inferInstance
  have _ : Module.Projective (pathAlgebra k Q) (StdP0 (k := k) (Q := Q) (M : Type (max u v w))) :=
    (Module.Projective.directSum_iff).2 fun _ ↦ inferInstance
  exact hasProjectiveDimensionLT_two_of_linearMaps (pathAlgebra k Q)
    (stdDifferential (k := k) (Q := Q) (M : Type (max u v w)))
    (stdAugmentation (k := k) (Q := Q) (M : Type (max u v w)))
    (stdAugmentation_comp_stdDifferential (k := k) (Q := Q) (M : Type (max u v w)))
    (stdDifferential_injective (k := k) (Q := Q) (M : Type (max u v w)))
    (exact_stdDifferential_stdAugmentation (k := k) (Q := Q) (M : Type (max u v w)))
    (stdAugmentation_surjective (k := k) (Q := Q) (M : Type (max u v w)))

end ArbitraryModuleResolution

/-- **Heredity of path algebras**: for any finite quiver `Q` over a field `k` (with no acyclicity
or finite-dimensionality assumption on modules), the abelian category of left modules
`ModuleCat (pathAlgebra k Q)` is hereditary (every module has projective dimension at most `1`). -/
theorem pathAlgebra_isHereditary (k : Type w) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Finite Q] :
    CategoryTheory.Abelian.IsHereditary (ModuleCat.{max u v w} (pathAlgebra k Q)) :=
  (CategoryTheory.Abelian.isHereditary_iff _).2 fun M ↦
    hasProjectiveDimensionLT_two_pathAlgebra_module M

/-- For any finite quiver `Q` over a field `k`, `Ext^n_{kQ}(X, Y)` vanishes in all degrees `n ≥ 2`
for arbitrary left `pathAlgebra k Q`-modules `X` and `Y`. -/
theorem pathAlgebra_module_extDim_ge_two_eq_zero (k : Type w) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Finite Q]
    [Linear k (ModuleCat.{max u v w} (pathAlgebra k Q))]
    [HasExt.{max u v w} (ModuleCat.{max u v w} (pathAlgebra k Q))]
    (X Y : ModuleCat.{max u v w} (pathAlgebra k Q)) {n : ℕ} (hn : 2 ≤ n) :
    CategoryTheory.Abelian.extDim.{max u v w} k n X Y = 0 := by
  have _ := pathAlgebra_isHereditary k Q
  exact CategoryTheory.Abelian.extDim_eq_zero_of_isHereditary k X Y hn

end Heredity

/-! ### Section 4: Graded and ungraded vertex-simple projective resolutions -/

section VertexSimpleResolutions

/-- The standard graded first-arrow resolution of `gradedVertexSimple k Q i` is short exact with
projective terms `gradedArrowSum` and `gradedVertexProjective`; consequently `gradedVertexSimple`
is simple and has graded projective dimension strictly less than `2`. -/
theorem gradedSimple_standardProjResolution (k : Type w) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Finite Q] (i : Q) [Finite ((j : Q) × (i ⟶ j))] :
    (gradedVertexSimpleResolution k Q i).ShortExact ∧
      Projective (gradedArrowSum k Q i) ∧
      Projective (gradedVertexProjective k Q i) ∧
      HasProjectiveDimensionLT (gradedVertexSimple k Q i) 2 ∧
      Simple (gradedVertexSimple k Q i) ∧
      gradedVertexSimpleResolution k Q i =
        ShortComplex.mk (gradedArrowSumToVertexProjective k Q i)
          (gradedVertexProjectiveToSimple k Q i)
          (gradedArrowSumToVertexProjective_comp_gradedVertexProjectiveToSimple k Q i) :=
  ⟨shortExact_gradedVertexSimpleResolution k Q i, projective_gradedArrowSum k Q i,
    inferInstance, hasProjectiveDimensionLT_two_gradedVertexSimple k Q i,
    simple_gradedVertexSimple k Q i, gradedVertexSimpleResolution_def k Q i⟩

/-- The ungraded vertex simple module `vertexSimpleModule k Q i` corresponds to `simpleRep k Q i`
under `quiverRepFunctor`, is simple, has a short exact two-term projective resolution
`vertexSimpleModuleResolution k i`, and has projective dimension strictly less than `2`. -/
theorem vertexSimple_standardProjResolution (k : Type (max u v)) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Finite Q] (i : Q) [Finite ((j : Q) × (i ⟶ j))] :
    (vertexSimpleModuleResolution k i).ShortExact ∧
      Projective (vertexSimpleModuleResolution k i).X₁ ∧
      Projective (vertexSimpleModuleResolution k i).X₂ ∧
      HasProjectiveDimensionLT (vertexSimpleModule k Q i) 2 ∧
      Simple (vertexSimpleModule k Q i) ∧
      Nonempty ((quiverRepFunctor k Q).obj (vertexSimpleModule k Q i) ≅ simpleRep k Q i) :=
  ⟨shortExact_vertexSimpleModuleResolution k i, projective_vertexSimpleModuleResolution_X₁ k i,
    projective_vertexSimpleModuleResolution_X₂ k i,
    hasProjectiveDimensionLT_two_vertexSimpleModule k i,
    simple_vertexSimpleModule k Q i, ⟨vertexSimpleModuleIso k Q i⟩⟩

end VertexSimpleResolutions

/-! ### Section 5: Jacobson radical, nilpotency, and admissible-quotient radical layers -/

section JacobsonAndAdmissible

/-- As a `k`-submodule, the `i`-th power of the arrow ideal equals the supremum of all unit-weight
path-length graded pieces `gradeBy k (fun _ ↦ 1) n` of degree `n ≥ i`. -/
theorem arrowIdeal_pow_eq_sup_gradeBy (k : Type w) (Q : Type u)
    [CommSemiring k] [Quiver.{v} Q] [Finite Q] (i : ℕ) :
    (arrowIdeal k Q ^ i : Ideal (pathAlgebra k Q)).restrictScalars k =
      ⨆ (n : ℕ) (_ : i ≤ n), gradeBy k (Q := Q) (fun {_ _} _ ↦ (1 : ℕ)) n := by
  rw [restrictScalars_arrowIdeal_pow]
  apply le_antisymm
  · rw [pathSpan_eq_span_image_basis, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [coe_pathAlgebraBasis]
    refine Submodule.mem_iSup_of_mem x.2.2.length (Submodule.mem_iSup_of_mem hx ?_)
    rw [congrFun (gradeBy_const_one (k := k) (Q := Q)) x.2.2.length]
    exact ofPath_mem_grade x
  · refine iSup_le fun n ↦ iSup_le fun hn ↦ ?_
    rw [congrFun (gradeBy_const_one (k := k) (Q := Q)) n]
    exact (grade_le_pathSpan k Q n).trans (pathSpan_le_pathSpan hn)

/-- For a finite acyclic quiver over a field, the arrow ideal coincides with the Jacobson radical
of `pathAlgebra k Q`, and as a `k`-submodule equals the supremum of all positive-degree unit-weight
graded pieces. -/
theorem arrowIdeal_eq_jacobsonRadical_of_acyclic (k : Type w) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Finite Q] (hQ : Quiver.IsAcyclic Q) :
    arrowIdeal k Q = Ring.jacobson (pathAlgebra k Q) ∧
      (Ring.jacobson (pathAlgebra k Q)).restrictScalars k =
        ⨆ (n : ℕ) (_ : 1 ≤ n), gradeBy k (Q := Q) (fun {_ _} _ ↦ (1 : ℕ)) n := by
  have hjac : arrowIdeal k Q = Ring.jacobson (pathAlgebra k Q) :=
    (jacobson_pathAlgebra_eq_arrowIdeal k Q (IsSemisimpleRing.jacobson_eq_bot k) hQ).symm
  refine ⟨hjac, ?_⟩
  rw [← hjac]
  have hpow1 : (arrowIdeal k Q : Ideal (pathAlgebra k Q)) ^ 1 = arrowIdeal k Q := by
    ext f; simp [mem_arrowIdeal_pow, mem_pathSpan_iff, mem_arrowIdeal_iff, Nat.succ_le_iff]
  rw [← hpow1]; exact arrowIdeal_pow_eq_sup_gradeBy k Q 1

/-- For a finite acyclic quiver over a field, the `|Q|`-th power of the Jacobson radical of
`pathAlgebra k Q` is zero. -/
theorem jacobsonRadical_nilpotent_of_acyclic (k : Type w) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Fintype Q] (hQ : Quiver.IsAcyclic Q) :
    Ring.jacobson (pathAlgebra k Q) ^ Fintype.card Q = ⊥ := by
  rw [← (arrowIdeal_eq_jacobsonRadical_of_acyclic k Q hQ).1, eq_bot_iff]
  intro f hf
  have hmem : f ∈ pathSpan k Q (Nat.card Q) := by
    rw [Nat.card_eq_fintype_card]; exact (mem_arrowIdeal_pow (k := k) (Q := Q)).1 hf
  rwa [pathSpan_eq_bot_of_isAcyclic k Q hQ] at hmem

/-- **Combined heredity and radical nilpotency for acyclic path algebras**: for any finite acyclic
quiver `Q` with finite arrow sets over a field `k` in an arbitrary universe `w`, `pathAlgebra k Q`
is finite-dimensional over `k`, its Jacobson radical satisfies `J ^ |Q| = ⊥`, its module category
`ModuleCat (pathAlgebra k Q)` is hereditary,
  and every left module has projective dimension `< 2`. -/
theorem acyclicPathAlgebra_hereditary_and_nilpotent (k : Type w) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) :
    FiniteDimensional k (pathAlgebra k Q) ∧
      Ring.jacobson (pathAlgebra k Q) ^ Fintype.card Q = ⊥ ∧
      CategoryTheory.Abelian.IsHereditary (ModuleCat.{max u v w} (pathAlgebra k Q)) ∧
      ∀ M : ModuleCat.{max u v w} (pathAlgebra k Q), HasProjectiveDimensionLT M 2 :=
  ⟨((acyclicPathAlgebra_finiteDimensional k Q).2 hQ).1,
    jacobsonRadical_nilpotent_of_acyclic k Q hQ,
    pathAlgebra_isHereditary k Q,
    fun M ↦ (CategoryTheory.Abelian.isHereditary_iff _).1 (pathAlgebra_isHereditary k Q) M⟩

/-- **Admissible-quotient Jacobson radical and first radical layer**: for a finite quiver `Q` with
finite arrow sets and an admissible ideal `I` of `pathAlgebra k Q`, `Ring.jacobson (kQ ⧸ I)` and
its square are the images of `arrowIdeal k Q` and `arrowIdeal k Q ^ 2`, the first radical layer
`J / J²` is `k`-linearly isomorphic to `gradeBy k (fun _ ↦ 1) 1`, and its `k`-dimension equals
`∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) = Nat.card (Σ a b : Q, a ⟶ b)`. -/
theorem admissibleQuotient_radicalLayer_finrank (k : Type w) (Q : Type u)
    [Field k] [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    Ring.jacobson (pathAlgebra k Q ⧸ I) = (arrowIdeal k Q).map (Ideal.Quotient.mk I) ∧
      Ring.jacobson (pathAlgebra k Q ⧸ I) ^ 2 = (arrowIdeal k Q ^ 2).map (Ideal.Quotient.mk I) ∧
      Nonempty
        (gradeBy k (Q := Q) (fun {_ _} _ ↦ (1 : ℕ)) 1 ≃ₗ[k] boundQuiverRadicalLayer k Q I) ∧
      Module.finrank k (boundQuiverRadicalLayer k Q I) = ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) ∧
      Nat.card (Σ a b : Q, a ⟶ b) = ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) := by
  have hcard : Nat.card (Σ a b : Q, a ⟶ b) = ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_sigma]
  refine ⟨hI.jacobson_eq_map_arrowIdeal, hI.jacobson_sq_eq_map_arrowIdeal_sq,
    ⟨(LinearEquiv.ofEq _ _ (congrFun (gradeBy_const_one (k := k) (Q := Q)) 1)).trans
      hI.radicalLayerEquiv⟩,
    hI.finrank_radicalLayer.trans hcard, hcard⟩

end JacobsonAndAdmissible

/-! ### Section 6: Radical layering matches path-length filtration -/

section RadicalLayeringBridge

/-- For any coordinate quiver representation `x : dimensionRepSpace k Q d`, the `i`-th arrow-ideal
power submodule `(arrowIdeal k Q ^ i) • ⊤` of `asModule k Q x.toQuiverRep` decomposes as the
internal supremum over vertices `a : Q` of the images of `radPowSubmodule x i a` under
`QuiverRep.ofVertex`. -/
theorem asModule_radicalPow_eq_sup_radPowSubmodule {k : Type w} {Q : Type u}
    [Field k] [Quiver.{v} Q] [Finite Q] [DecidableEq Q] {d : Q → ℕ}
    (x : dimensionRepSpace k Q d) (i : ℕ) :
    ((arrowIdeal k Q ^ i : Ideal (pathAlgebra k Q)) •
        (⊤ : Submodule (pathAlgebra k Q)
          (QuiverRep.asModule k Q x.toQuiverRep))).restrictScalars k =
      ⨆ a : Q, (radPowSubmodule x i a).map (QuiverRep.ofVertex k Q x.toQuiverRep a) := by
  apply le_antisymm
  · intro m hm; rw [Submodule.restrictScalars_mem] at hm
    refine Submodule.smul_induction_on hm ?_ fun _ _ hm₁ hm₂ ↦ Submodule.add_mem _ hm₁ hm₂
    intro r hr y _
    have hr' : r ∈ pathSpan k Q i := (mem_arrowIdeal_pow (k := k) (Q := Q)).1 hr
    clear hr; rw [pathSpan_eq_span_image_basis] at hr'
    induction hr' using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨⟨b, a, p⟩, hp_len, rfl⟩
      rw [coe_pathAlgebraBasis, QuiverRep.ofPath_smul, RepSpace.mapₗ_toQuiverRep]
      refine Submodule.mem_iSup_of_mem a
        ⟨x.evalPath p (QuiverRep.toVertex k Q x.toQuiverRep b y), ?_, rfl⟩
      have hmem_len :
          x.evalPath p (QuiverRep.toVertex k Q x.toQuiverRep b y) ∈
            radPowSubmodule x p.length a := by
        rw [radPowSubmodule_def]
        exact Submodule.mem_iSup_of_mem b
          (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem rfl ⟨_, rfl⟩))
      exact radPowSubmodule_anti x a hp_len hmem_len
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [add_smul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [smul_assoc]; exact Submodule.smul_mem _ c ih
  · refine iSup_le fun a ↦ ?_
    rintro _ ⟨v, hv, rfl⟩; rw [radPowSubmodule_def] at hv
    induction hv using Submodule.iSup_induction' with
    | mem b _ hw =>
      induction hw using Submodule.iSup_induction' with
      | mem p _ hw =>
        induction hw using Submodule.iSup_induction' with
        | mem hp _ hw =>
          rcases hw with ⟨u, rfl⟩
          let u' : QuiverRep.vertexSpace k Q x.toQuiverRep b := u
          have hsmul :
              (ofPath ⟨b, a, p⟩ : pathAlgebra k Q) • QuiverRep.ofVertex k Q x.toQuiverRep b u' =
                QuiverRep.ofVertex k Q x.toQuiverRep a (x.evalPath p u) :=
            (QuiverRep.ofPath_smul_ofVertex k Q x.toQuiverRep p u').trans
              (congrArg (QuiverRep.ofVertex k Q x.toQuiverRep a)
                (LinearMap.congr_fun (RepSpace.mapₗ_toQuiverRep x p) u))
          rw [Submodule.restrictScalars_mem, ← hsmul]
          refine Submodule.smul_mem_smul ?_ trivial
          rw [← hp]; exact ofPath_mem_arrowIdeal_pow ⟨b, a, p⟩
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂

/-- At each vertex `a : Q` and filtration index `i : ℕ`, a vector `v : Fin (d a) → k` lies in
`radPowSubmodule x i a` if and only if its vertex inclusion `ofVertex a v` lies in
`(arrowIdeal k Q ^ i) • ⊤` inside `asModule k Q x.toQuiverRep`. -/
theorem radPowSubmodule_iff_mem_arrowIdeal_pow_smul {k : Type w} {Q : Type u}
    [Field k] [Quiver.{v} Q] [Finite Q] [DecidableEq Q] {d : Q → ℕ}
    (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) (v : Fin (d a) → k) :
    v ∈ radPowSubmodule x i a ↔
      QuiverRep.ofVertex k Q x.toQuiverRep a v ∈
        (arrowIdeal k Q ^ i : Ideal (pathAlgebra k Q)) •
          (⊤ : Submodule (pathAlgebra k Q) (QuiverRep.asModule k Q x.toQuiverRep)) := by
  constructor
  · intro hv
    have hmem :
        QuiverRep.ofVertex k Q x.toQuiverRep a v ∈
          ⨆ b : Q, (radPowSubmodule x i b).map (QuiverRep.ofVertex k Q x.toQuiverRep b) :=
      Submodule.mem_iSup_of_mem a ⟨v, hv, rfl⟩
    rwa [← asModule_radicalPow_eq_sup_radPowSubmodule x i, Submodule.restrictScalars_mem] at hmem
  · intro hv
    have hv' :
        QuiverRep.ofVertex k Q x.toQuiverRep a v ∈
          ⨆ b : Q, (radPowSubmodule x i b).map (QuiverRep.ofVertex k Q x.toQuiverRep b) := by
      rwa [← asModule_radicalPow_eq_sup_radPowSubmodule x i, Submodule.restrictScalars_mem]
    have hmap :
        (⨆ b : Q, (radPowSubmodule x i b).map (QuiverRep.ofVertex k Q x.toQuiverRep b)).map
            (QuiverRep.toVertex k Q x.toQuiverRep a) ≤
          radPowSubmodule x i a := by
      rw [Submodule.map_iSup]; refine iSup_le fun b ↦ ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      by_cases hba : b = a
      · subst hba; exact (QuiverRep.toVertex_ofVertex k Q x.toQuiverRep b u).symm ▸ hu
      · exact (QuiverRep.toVertex_ofVertex_of_ne k Q x.toQuiverRep (Ne.symm hba) u).symm ▸
          Submodule.zero_mem _
    exact (QuiverRep.toVertex_ofVertex k Q x.toQuiverRep a v) ▸
      hmap ⟨QuiverRep.ofVertex k Q x.toQuiverRep a v, hv', rfl⟩

private theorem radPowSubmodule_eq_blockTail_of_radLayerDim_eq {k : Type w} {Q : Type u}
    [Field k] [Quiver.{v} Q] {d : Q → ℕ} {m : ℕ}
    {dv : Fin m → Q → ℕ} {hd : ∀ a, ∑ i, dv i a = d a}
    {x : dimensionRepSpace k Q d} (hx : IsBlockUpperTriangular dv hd x)
    (hrad : radLayerDim x m = dv) (i : ℕ) (a : Q) :
    radPowSubmodule x i a = blockTailSubmodule (k := k) dv hd i a := by
  cases i with
  | zero => simp
  | succ i =>
    by_cases hi : i < m
    · refine Submodule.eq_of_le_of_finrank_eq
        (radPowSubmodule_le_blockTailSubmodule hx (i + 1) a) ?_
      have hsum := sum_radLayerDim_le x m ⟨i, hi⟩ a
      rw [hrad] at hsum; dsimp only at hsum
      have hcompl :
          (∑ t ∈ Finset.univ.filter (· ≤ (⟨i, hi⟩ : Fin m)), dv t a) +
              blockTailDim dv (i + 1) a = d a := by
        rw [← hd a, blockTailDim_def,
          show Finset.univ.filter (fun t : Fin m ↦ i + 1 ≤ t.1) =
              Finset.univ.filter (fun t : Fin m ↦ ¬ t ≤ ⟨i, hi⟩) from by
            ext t; simp [Fin.le_def, not_le]]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ (⟨i, hi⟩ : Fin m)) _
      have hle := finrank_radPowSubmodule_le_d x (i + 1) a
      rw [finrank_blockTailSubmodule]; omega
    · have hge : m ≤ i + 1 := by omega
      rw [blockTailSubmodule_of_ge (k := k) dv hd hge a]
      exact eq_bot_iff.2 (by
        simpa [blockTailSubmodule_of_ge (k := k) dv hd hge a] using
          radPowSubmodule_le_blockTailSubmodule hx (i + 1) a)

private theorem mem_boundRepVariety_of_isBlockUpperTriangular {k : Type w} {Q : Type u}
    [Field k] [Quiver.{v} Q] [Finite Q] {d : Q → ℕ} {m : ℕ}
    {dv : Fin m → Q → ℕ} {hd : ∀ a, ∑ i, dv i a = d a}
    {x : dimensionRepSpace k Q d} (hx : IsBlockUpperTriangular dv hd x) :
    x ∈ boundRepVariety k Q (arrowIdeal k Q ^ m) d := by
  classical
  rw [mem_boundRepVariety_iff, QuiverRep.annihilatesIdeal_iff_toEnd]
  intro r hr
  have hr' : r ∈ pathSpan k Q m := (mem_arrowIdeal_pow (k := k) (Q := Q)).1 hr
  clear hr; rw [pathSpan_eq_span_image_basis] at hr'
  induction hr' using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨⟨b, a, p⟩, hp_len, rfl⟩
    rw [coe_pathAlgebraBasis, QuiverRep.toEnd_ofPath_mk]
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    let v : Fin (d b) → k := DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) b z
    have heval : x.evalPath p v = 0 := by
      have hmem : x.evalPath p v ∈ radPowSubmodule x p.length a := by
        rw [radPowSubmodule_def]
        exact Submodule.mem_iSup_of_mem b
          (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem rfl ⟨_, rfl⟩))
      have hbot : x.evalPath p v ∈ (⊥ : Submodule k (Fin (d a) → k)) := by
        rw [← blockTailSubmodule_of_ge (k := k) dv hd (le_refl m) a]
        exact radPowSubmodule_le_blockTailSubmodule hx m a (radPowSubmodule_anti x a hp_len hmem)
      exact (Submodule.mem_bot k).1 hbot
    have hmap0 : QuiverRep.mapₗ k Q x.toQuiverRep p v = 0 :=
      (LinearMap.congr_fun (RepSpace.mapₗ_toQuiverRep x p) v).trans heval
    change DirectSum.lof k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a
      (QuiverRep.mapₗ k Q x.toQuiverRep p v) = 0
    rw [hmap0, map_zero]
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul c _ _ ih => rw [map_smul, ih, smul_zero]

/-- **Master radical-layering and path-length grading bridge**:
For an acyclic finite quiver `Q` over a field `k` and a block strictly upper triangular
representation `x : dimensionRepSpace k Q d` whose radical layer dimensions equal `dv`,
1. `x` automatically lies in `boundRepVariety k Q (arrowIdeal k Q ^ m) d`;
2. the `i`-th power of the Jacobson radical coincides as a `k`-submodule with the supremum of all
   unit-weight graded pieces of degree `≥ i`;
3. `radPowSubmodule x i a` coincides identically with `blockTailSubmodule dv hd i a`;
4. membership in `blockTailSubmodule dv hd i a` is equivalent to membership of `ofVertex a v` in
   `(Ring.jacobson (pathAlgebra k Q) ^ i) • ⊤`;
5. the radical filtration `((Ring.jacobson (pathAlgebra k Q) ^ i) • ⊤)` of
   `asModule k Q x.toQuiverRep` equals the vertexwise image supremum of
   `blockTailSubmodule dv hd i a`. -/
theorem radicalLayering_matches_pathLengthGrade {k : Type w} {Q : Type u}
    [Field k] [Quiver.{v} Q] [Finite Q] [DecidableEq Q] (hQ : Quiver.IsAcyclic Q)
    {d : Q → ℕ} {m : ℕ} {dv : Fin m → Q → ℕ} {hd : ∀ a, ∑ i, dv i a = d a}
    {x : dimensionRepSpace k Q d}
    (hx : IsBlockUpperTriangular dv hd x) (hrad : radLayerDim x m = dv) :
    x ∈ boundRepVariety k Q (arrowIdeal k Q ^ m) d ∧
    (∀ i : ℕ,
      (Ring.jacobson (pathAlgebra k Q) ^ i : Ideal (pathAlgebra k Q)).restrictScalars k =
        ⨆ (n : ℕ) (_ : i ≤ n), gradeBy k (Q := Q) (fun {_ _} _ ↦ (1 : ℕ)) n) ∧
    (∀ (i : ℕ) (a : Q), radPowSubmodule x i a = blockTailSubmodule (k := k) dv hd i a) ∧
    (∀ (i : ℕ) (a : Q) (v : Fin (d a) → k),
      v ∈ blockTailSubmodule (k := k) dv hd i a ↔
        QuiverRep.ofVertex k Q x.toQuiverRep a v ∈
          (Ring.jacobson (pathAlgebra k Q) ^ i : Ideal (pathAlgebra k Q)) •
            (⊤ : Submodule (pathAlgebra k Q) (QuiverRep.asModule k Q x.toQuiverRep))) ∧
    (∀ i : ℕ,
      ((Ring.jacobson (pathAlgebra k Q) ^ i : Ideal (pathAlgebra k Q)) •
          (⊤ : Submodule (pathAlgebra k Q)
            (QuiverRep.asModule k Q x.toQuiverRep))).restrictScalars k =
        ⨆ a : Q, (blockTailSubmodule (k := k) dv hd i a).map
          (QuiverRep.ofVertex k Q x.toQuiverRep a)) := by
  have hjac : Ring.jacobson (pathAlgebra k Q) = arrowIdeal k Q :=
    (arrowIdeal_eq_jacobsonRadical_of_acyclic k Q hQ).1.symm
  have hrad_eq : ∀ i a, radPowSubmodule x i a = blockTailSubmodule (k := k) dv hd i a :=
    radPowSubmodule_eq_blockTail_of_radLayerDim_eq hx hrad
  refine ⟨mem_boundRepVariety_of_isBlockUpperTriangular hx, fun i ↦ ?_, hrad_eq, fun i a v ↦ ?_,
    fun i ↦ ?_⟩
  · rw [hjac]; exact arrowIdeal_pow_eq_sup_gradeBy k Q i
  · rw [hjac, ← hrad_eq i a]; exact radPowSubmodule_iff_mem_arrowIdeal_pow_smul x i a v
  · rw [hjac, asModule_radicalPow_eq_sup_radPowSubmodule x i]
    exact iSup_congr fun a ↦ by rw [hrad_eq i a]

end RadicalLayeringBridge

/-! ### Section 7: Concrete witness on `TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)` -/

section OrientedPathA3Witness

/-- The 3-dimensional uniserial representation of the linearly oriented $A_3$ quiver
`TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)` over `ℚ`, placing `ℚ` at each vertex and the
identity linear map on every arrow. -/
@[expose] def a3UniserialRep :
    dimensionRepSpace ℚ (OrientedPathQuiver 2 (fun _ ↦ true)) (fun _ ↦ 1) :=
  fun _ _ _ ↦ LinearMap.id

/-- Unfolded definition of `a3UniserialRep`. -/
theorem a3UniserialRep_def :
    a3UniserialRep =
      (fun _ _ _ ↦ LinearMap.id :
        dimensionRepSpace ℚ (OrientedPathQuiver 2 (fun _ ↦ true)) (fun _ ↦ 1)) := rfl

/-- Evaluation of `a3UniserialRep` on any arrow is the identity map on `Fin 1 → ℚ`. -/
@[simp]
theorem a3UniserialRep_apply (a b : OrientedPathQuiver 2 (fun _ ↦ true)) (e : a ⟶ b) :
    a3UniserialRep a b e = LinearMap.id := rfl

/-- The diagonal radical-layer dimension vector `((1,0,0), (0,1,0), (0,0,1))` for
`a3UniserialRep` on `TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)`. -/
@[expose] def a3UniserialLayerVec (i : Fin 3) (a : OrientedPathQuiver 2 (fun _ ↦ true)) : ℕ :=
  if i = a.val then 1 else 0

/-- Unfolded definition of `a3UniserialLayerVec`. -/
theorem a3UniserialLayerVec_def :
    a3UniserialLayerVec = fun i a ↦ if i = a.val then 1 else 0 := rfl

/-- Evaluation of `a3UniserialLayerVec` at layer `i` and vertex `a`. -/
@[simp]
theorem a3UniserialLayerVec_apply (i : Fin 3) (a : OrientedPathQuiver 2 (fun _ ↦ true)) :
    a3UniserialLayerVec i a = if i = a.val then 1 else 0 := rfl

/-- At every vertex of `OrientedPathQuiver 2 (fun _ ↦ true)`, the layer dimensions
`a3UniserialLayerVec` sum to `1`. -/
theorem sum_a3UniserialLayerVec (a : OrientedPathQuiver 2 (fun _ ↦ true)) :
    ∑ i : Fin 3, a3UniserialLayerVec i a = 1 := by
  simp [a3UniserialLayerVec_apply]

private theorem orientedPath2_val_add_length {a b : OrientedPathQuiver 2 (fun _ ↦ true)}
    (p : _root_.Quiver.Path a b) : a.val.1 + p.length = b.val.1 := by
  induction p with
  | nil => simp
  | cons p e ih =>
    cases e with
    | forward idx _ => simp at ih ⊢; omega
    | backward _ h => cases h

private theorem a3UniserialRep_radPowSubmodule (i : ℕ)
    (a : OrientedPathQuiver 2 (fun _ ↦ true)) :
    radPowSubmodule a3UniserialRep i a = if i ≤ a.val.1 then ⊤ else ⊥ := by
  let a01 : (⟨0⟩ : OrientedPathQuiver 2 (fun _ ↦ true)) ⟶ ⟨1⟩ :=
    OrientedPathQuiver.forwardArrow (N := 2) (dir := fun _ ↦ true) 0 rfl
  let a12 : (⟨1⟩ : OrientedPathQuiver 2 (fun _ ↦ true)) ⟶ ⟨2⟩ :=
    OrientedPathQuiver.forwardArrow (N := 2) (dir := fun _ ↦ true) 1 rfl
  split_ifs with h
  · rw [eq_top_iff]; intro v _; rw [radPowSubmodule_def]
    rcases a with ⟨av⟩
    fin_cases av
    · have hi : i = 0 := by simp at h; omega
      subst hi
      exact Submodule.mem_iSup_of_mem ⟨0⟩
        (Submodule.mem_iSup_of_mem _root_.Quiver.Path.nil (Submodule.mem_iSup_of_mem rfl ⟨v, rfl⟩))
    · change i ≤ 1 at h
      interval_cases i
      · exact Submodule.mem_iSup_of_mem ⟨1⟩
          (Submodule.mem_iSup_of_mem _root_.Quiver.Path.nil
            (Submodule.mem_iSup_of_mem rfl ⟨v, rfl⟩))
      · exact Submodule.mem_iSup_of_mem ⟨0⟩
          (Submodule.mem_iSup_of_mem (_root_.Quiver.Hom.toPath a01)
            (Submodule.mem_iSup_of_mem rfl ⟨v, by simp⟩))
    · change i ≤ 2 at h
      interval_cases i
      · exact Submodule.mem_iSup_of_mem ⟨2⟩
          (Submodule.mem_iSup_of_mem _root_.Quiver.Path.nil
            (Submodule.mem_iSup_of_mem rfl ⟨v, rfl⟩))
      · exact Submodule.mem_iSup_of_mem ⟨1⟩
          (Submodule.mem_iSup_of_mem (_root_.Quiver.Hom.toPath a12)
            (Submodule.mem_iSup_of_mem rfl ⟨v, by simp⟩))
      · exact Submodule.mem_iSup_of_mem ⟨0⟩
          (Submodule.mem_iSup_of_mem ((_root_.Quiver.Hom.toPath a01).cons a12)
            (Submodule.mem_iSup_of_mem rfl ⟨v, by simp⟩))
  · rw [eq_bot_iff, radPowSubmodule_def]
    refine iSup_le fun b ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    have hlen := orientedPath2_val_add_length p; omega

private theorem a3UniserialRep_blockTail (i : ℕ) (a : OrientedPathQuiver 2 (fun _ ↦ true)) :
    blockTailSubmodule (k := ℚ) a3UniserialLayerVec sum_a3UniserialLayerVec i a =
      if i ≤ a.val.1 then ⊤ else ⊥ := by
  have hdim : blockTailDim a3UniserialLayerVec i a = if i ≤ a.val.1 then 1 else 0 := by
    rw [blockTailDim_def]
    simp [a3UniserialLayerVec_apply]
  have hfin := finrank_blockTailSubmodule (k := ℚ) a3UniserialLayerVec sum_a3UniserialLayerVec i a
  split_ifs with h
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn] at hdim
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hfin, hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h] at hdim
    exact Submodule.finrank_eq_zero.1 (hfin.trans hdim)

/-- **Concrete non-degenerate witness on the canonical linearly oriented $A_3$ quiver
`TauCeti.OrientedPathQuiver 2 (fun _ ↦ true)`**: over `ℚ`, the quiver is acyclic with
`Ring.jacobson (pathAlgebra ℚ _) ^ 3 = ⊥`, `a3UniserialRep` lies in
`boundRepVariety ℚ _ (arrowIdeal ^ 3) (fun _ ↦ 1)`, is block strictly upper triangular for
`a3UniserialLayerVec`, achieves `radLayerDim a3UniserialRep 3 = a3UniserialLayerVec`, and its
radical filtration inside `asModule` aligns identically with `blockTailSubmodule` at every step
and vertex. -/
theorem a3UniserialWitness_radicalLayering :
    Quiver.IsAcyclic (OrientedPathQuiver 2 (fun _ ↦ true)) ∧
      Ring.jacobson (pathAlgebra ℚ (OrientedPathQuiver 2 (fun _ ↦ true))) ^ 3 = ⊥ ∧
      a3UniserialRep ∈
        boundRepVariety ℚ (OrientedPathQuiver 2 (fun _ ↦ true))
          (arrowIdeal ℚ (OrientedPathQuiver 2 (fun _ ↦ true)) ^ 3) (fun _ ↦ 1) ∧
      IsBlockUpperTriangular a3UniserialLayerVec sum_a3UniserialLayerVec a3UniserialRep ∧
      radLayerDim a3UniserialRep 3 = a3UniserialLayerVec ∧
      (∀ (i : ℕ) (a : OrientedPathQuiver 2 (fun _ ↦ true)),
        radPowSubmodule a3UniserialRep i a =
          blockTailSubmodule (k := ℚ) a3UniserialLayerVec sum_a3UniserialLayerVec i a) ∧
      (∀ i : ℕ,
        ((Ring.jacobson (pathAlgebra ℚ (OrientedPathQuiver 2 (fun _ ↦ true))) ^ i :
            Ideal (pathAlgebra ℚ (OrientedPathQuiver 2 (fun _ ↦ true)))) •
          (⊤ : Submodule (pathAlgebra ℚ (OrientedPathQuiver 2 (fun _ ↦ true)))
            (QuiverRep.asModule ℚ (OrientedPathQuiver 2 (fun _ ↦ true))
              a3UniserialRep.toQuiverRep))).restrictScalars ℚ =
          ⨆ a : OrientedPathQuiver 2 (fun _ ↦ true),
            (blockTailSubmodule (k := ℚ) a3UniserialLayerVec sum_a3UniserialLayerVec i a).map
              (QuiverRep.ofVertex ℚ (OrientedPathQuiver 2 (fun _ ↦ true))
                a3UniserialRep.toQuiverRep a)) := by
  have hQ : Quiver.IsAcyclic (OrientedPathQuiver 2 (fun _ ↦ true)) :=
    OrientedPathQuiver.isAcyclic 2 (fun _ ↦ true)
  have hjac3 : Ring.jacobson (pathAlgebra ℚ (OrientedPathQuiver 2 (fun _ ↦ true))) ^ 3 = ⊥ := by
    have hcard : Fintype.card (OrientedPathQuiver 2 (fun _ ↦ true)) = 3 := by
      rw [Fintype.card_congr OrientedPathQuiver.valEquiv, Fintype.card_fin]
    rw [← hcard]
    exact jacobsonRadical_nilpotent_of_acyclic ℚ (OrientedPathQuiver 2 (fun _ ↦ true)) hQ
  have htri :
      IsBlockUpperTriangular a3UniserialLayerVec sum_a3UniserialLayerVec a3UniserialRep := by
    rw [isBlockUpperTriangular_def]; intro a b e i
    rw [a3UniserialRep_blockTail, a3UniserialRep_blockTail]
    cases e with
    | forward idx _ =>
      by_cases h : i.1 ≤ idx.1
      · simp [h]
      · simp [h]
    | backward _ h => cases h
  have hrad_eq : ∀ i a,
      radPowSubmodule a3UniserialRep i a =
        blockTailSubmodule (k := ℚ) a3UniserialLayerVec sum_a3UniserialLayerVec i a := fun i a ↦ by
    rw [a3UniserialRep_radPowSubmodule, a3UniserialRep_blockTail]
  have hrad_dim : radLayerDim a3UniserialRep 3 = a3UniserialLayerVec := by
    ext i a
    have hf1 := finrank_blockTailSubmodule (k := ℚ) a3UniserialLayerVec sum_a3UniserialLayerVec
      i.1 a
    have hf2 := finrank_blockTailSubmodule (k := ℚ) a3UniserialLayerVec sum_a3UniserialLayerVec
      (i.1 + 1) a
    rw [radLayerDim_def, hrad_eq, hrad_eq, hf1, hf2,
      blockTailDim_eq_add_succ a3UniserialLayerVec i.2 a, Nat.add_sub_cancel]
  have hbridge := radicalLayering_matches_pathLengthGrade hQ htri hrad_dim
  exact ⟨hQ, hjac3, hbridge.1, htri, hrad_dim, hrad_eq, hbridge.2.2.2.2⟩

end OrientedPathA3Witness

end RepresentationTheory.QuiverPathInterop
