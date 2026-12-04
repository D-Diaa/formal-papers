/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplicial Cochains, Discrete Exterior Derivatives, and DEC Hodge Laplacians

This module develops Discrete Exterior Calculus (DEC) cochain operators on abstract simplicial
complexes `K : AbstractSimplicialComplex ι`: simplicial `k`-cochains over arbitrary coefficient
rings, the alternating discrete exterior derivative `extDeriv` and its duality with ordered
simplicial chains (`TauCeti.OrderedSimplicialChain.boundary`), signed coboundary incidence matrices
and their transposes, primal/dual Hodge cell-volume pairs (`HodgeVolumes`) under strict positivity
and right-triangulation admissibility (`0 ≤ dualVol 1`), diagonal discrete Hodge stars, discrete
codifferentials, the DEC Hodge–de Rham Laplacian `decHodgeLaplacian`, the `0`-form scalar DEC
Laplacian `decScalarLaplacian`, Hodge inner-product self-adjointness and nonnegativity, the
vertex-order-invariant symmetric edge-conductance stencil on `0`-forms, mass conservation, the
discrete Dirichlet energy identity, the constant-function kernel characterization on connected
`1`-skeleta, the Gershgorin / maximum-modulus spectral enclosure, and concrete `Fin 3` positive and
negative benchmark witnesses.

## Main declarations

- `PaperLib.AbstractSimplicialComplex.SimplicialCochain`,
  `PaperLib.AbstractSimplicialComplex.extDeriv`,
  `PaperLib.AbstractSimplicialComplex.incidenceMatrix`,
  `PaperLib.AbstractSimplicialComplex.extDerivTranspose`,
  `PaperLib.AbstractSimplicialComplex.vertexCochainEquiv`: simplicial cochains, discrete exterior
  derivative, signed incidence matrix, matrix transpose operator, and degree-`0` vertex-function
  equivalence.
- `PaperLib.AbstractSimplicialComplex.sum_mul_extDeriv_eq_sum_boundary`,
  `PaperLib.AbstractSimplicialComplex.extDeriv_comp_extDeriv`,
  `PaperLib.AbstractSimplicialComplex.extDeriv_zero_apply`,
  `PaperLib.AbstractSimplicialComplex.extDeriv_eq_transpose_mulVec`: discrete Stokes chain–cochain
  pairing, cochain complex identity `d_{k + 1} ∘ d_k = 0`, oriented edge difference formula, and
  matrix transpose representation.
- `PaperLib.AbstractSimplicialComplex.HodgeVolumes`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.IsPositive`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.IsAdmissible`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeRatio`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeStar`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.invHodgeStar`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.codiff`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.decHodgeLaplacian`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.decScalarLaplacian`: primal/dual volume pairs,
  diagonal Hodge stars, codifferentials, and DEC Hodge and scalar Laplacians.
- `PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeInner`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeInner_extDeriv_eq_codiff`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeInner_decHodgeLaplacian_symm`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeInner_decHodgeLaplacian_self_nonneg`:
  discrete Hodge inner product, `d`/`δ` adjointness, and self-adjoint positive semidefiniteness of
  `Δ_k`.
- `PaperLib.AbstractSimplicialComplex.HodgeVolumes.edgeConductance`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.decScalarLaplacian_apply`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.sum_dualVol_mul_decScalarLaplacian`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.sum_dualVol_mul_neg_decScalarLaplacian`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.decScalarLaplacian_const`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.decScalarLaplacian_eq_zero_iff_const`,
  `PaperLib.AbstractSimplicialComplex.HodgeVolumes.eigenvalue_mem_Icc_of_decScalarLaplacian`:
  unoriented symmetric edge conductances, vertex-order-invariant scalar Laplacian stencil,
  dual-cell mass conservation, Dirichlet energy identity, connected constant kernel
  characterization, and Gershgorin / maximum-modulus spectral interval bound.
- Concrete `Fin 3` cochain-complex, admissibility, eigenvalue, and mass-lumping witnesses in
  `PaperLib.AbstractSimplicialComplex` and `PaperLib.AbstractSimplicialComplex.HodgeVolumes`:
  `nonempty_realizationCell_two_top_fin_three`,
  `extDeriv_comp_extDeriv_zero_and_extDeriv_ne_zero_top_fin_three`,
  `HodgeVolumes.exists_isAdmissible_and_not_isPositive_top_fin_three`,
  `HodgeVolumes.unit_decScalarLaplacian_top_fin_three_apply`,
  `HodgeVolumes.eigenvalues_zero_and_neg_three_unit_top_fin_three`,
  `HodgeVolumes.exists_stiffness_ne_decHodgeLaplacian_top_fin_three`.

## References

- D. N. Arnold, R. S. Falk, and R. Winther, *Finite element exterior calculus, homological
  techniques, and applications*, Acta Numer. 15 (2006), 1–155.
- A. I. Bobenko and Y. B. Suris, *Discrete Differential Geometry: Integrable Structure*,
  Graduate Studies in Mathematics, vol. 98, American Mathematical Society, 2008.
- J. Dodziuk, *Finite-difference approach to the Hodge theory of harmonic forms*,
  Amer. J. Math. 98 (1976), 79–104.
- U. Pinkall and K. Polthier, *Computing discrete minimal surfaces and their conjugates*,
  Experiment. Math. 2 (1993), 15–36.
- H. Whitney, *Geometric Integration Theory*, Princeton University Press, 1957.
-/

public section

open scoped Matrix
open AbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

/-! ### 1. Finite cell instances, simplicial cochains, and vertex equivalences -/

section CochainCarriers

variable {ι : Type*}

/-- Every abstract simplicial complex on a finite vertex type has finitely many `k`-dimensional
realization cells. -/
noncomputable scoped instance instFintypeRealizationCell [Fintype ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) : Fintype (K.RealizationCell k) := by
  have : Finite (Finset ι) :=
    Finite.of_injective (fun s : Finset ι ↦ (s : Set ι)) Finset.coe_injective
  have : Finite (TauCeti.SetLike.Face K) := Subtype.finite
  exact @Fintype.ofFinite _ Subtype.finite

/-- Simplicial `k`-cochains on `K` with values in `R`, represented as functions on the
`k`-dimensional cells `K.RealizationCell k`. -/
abbrev SimplicialCochain (K : AbstractSimplicialComplex ι) (R : Type*) (k : ℕ) : Type _ :=
  K.RealizationCell k → R

/-- The singleton `0`-cell map `RealizationCell.vertex K : ι → K.RealizationCell 0` is bijective. -/
theorem vertex_bijective (K : AbstractSimplicialComplex ι) :
    Function.Bijective (RealizationCell.vertex K) := by
  refine ⟨fun u v huv ↦ ?_, fun c ↦ ?_⟩
  · have hval := congrArg (fun d : K.RealizationCell 0 ↦ d.1.1) huv
    simp only [RealizationCell.vertex_val] at hval
    exact Finset.singleton_injective hval
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp c.2
    refine ⟨v, RealizationCell.ext ?_⟩
    rw [RealizationCell.vertex_val, hv]

/-- Canonical equivalence `ι ≃ K.RealizationCell 0` sending each vertex `v` to its singleton
`0`-cell `RealizationCell.vertex K v`. -/
noncomputable def vertexCellEquiv (K : AbstractSimplicialComplex ι) : ι ≃ K.RealizationCell 0 :=
  Equiv.ofBijective (RealizationCell.vertex K) (vertex_bijective K)

/-- Definitional equation for `PaperLib.AbstractSimplicialComplex.vertexCellEquiv`. -/
theorem vertexCellEquiv_def (K : AbstractSimplicialComplex ι) :
    vertexCellEquiv K = Equiv.ofBijective (RealizationCell.vertex K) (vertex_bijective K) := by rfl

/-- Evaluating `vertexCellEquiv K` at `v` yields `RealizationCell.vertex K v`. -/
@[simp, grind =]
theorem vertexCellEquiv_apply (K : AbstractSimplicialComplex ι) (v : ι) :
    vertexCellEquiv K v = RealizationCell.vertex K v := by rfl

/-- Evaluating `(vertexCellEquiv K).symm` on `RealizationCell.vertex K v` recovers `v`. -/
theorem vertexCellEquiv_symm_vertex (K : AbstractSimplicialComplex ι) (v : ι) :
    (vertexCellEquiv K).symm (RealizationCell.vertex K v) = v :=
  (vertexCellEquiv K).symm_apply_apply v

/-- The singleton `0`-cell of `(vertexCellEquiv K).symm c` is `c`. -/
@[simp]
theorem vertex_vertexCellEquiv_symm (K : AbstractSimplicialComplex ι) (c : K.RealizationCell 0) :
    RealizationCell.vertex K ((vertexCellEquiv K).symm c) = c :=
  (vertexCellEquiv K).apply_symm_apply c

/-- Linear equivalence `(ι → R) ≃ₗ[R] SimplicialCochain K R 0` identifying vertex functions with
simplicial `0`-cochains via `RealizationCell.vertex K`. -/
noncomputable def vertexCochainEquiv (K : AbstractSimplicialComplex ι) (R : Type*) [Semiring R] :
    (ι → R) ≃ₗ[R] SimplicialCochain K R 0 where
  toFun u c := u ((vertexCellEquiv K).symm c)
  invFun ω v := ω (RealizationCell.vertex K v)
  left_inv u := funext fun v ↦ congrArg u (vertexCellEquiv_symm_vertex K v)
  right_inv ω := funext fun c ↦ congrArg ω (vertex_vertexCellEquiv_symm K c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `vertexCochainEquiv K R` on a vertex function `u`. -/
theorem vertexCochainEquiv_def (K : AbstractSimplicialComplex ι) (R : Type*) [Semiring R]
    (u : ι → R) :
    vertexCochainEquiv K R u = fun c ↦ u ((vertexCellEquiv K).symm c) := by rfl

/-- Evaluating `vertexCochainEquiv K R u` at `RealizationCell.vertex K v` yields `u v`. -/
@[simp, grind =]
theorem vertexCochainEquiv_apply_vertex (K : AbstractSimplicialComplex ι) (R : Type*) [Semiring R]
    (u : ι → R) (v : ι) :
    vertexCochainEquiv K R u (RealizationCell.vertex K v) = u v :=
  congrArg u (vertexCellEquiv_symm_vertex K v)

/-- Evaluating `(vertexCochainEquiv K R).symm ω` at `v` yields `ω (RealizationCell.vertex K v)`. -/
@[simp, grind =]
theorem vertexCochainEquiv_symm_apply (K : AbstractSimplicialComplex ι) (R : Type*) [Semiring R]
    (ω : SimplicialCochain K R 0) (v : ι) :
    (vertexCochainEquiv K R).symm ω v = ω (RealizationCell.vertex K v) := by rfl

/-- Over `[LinearOrder ι]`, evaluating `vertexCochainEquiv K R u` on a `0`-cell `c` extracts its
unique vertex `c.vertexEmbedding 0`. -/
theorem vertexCochainEquiv_apply [LinearOrder ι] (K : AbstractSimplicialComplex ι) (R : Type*)
    [Semiring R] (u : ι → R) (c : K.RealizationCell 0) :
    vertexCochainEquiv K R u c = u (c.vertexEmbedding 0) := by
  conv_lhs => rw [c.eq_vertex]
  exact vertexCochainEquiv_apply_vertex K R u (c.vertexEmbedding 0)

end CochainCarriers

/-! ### 2. Discrete exterior derivative, Stokes pairing, and signed incidence matrix -/

section ExtDerivAndIncidence

variable {ι : Type*} [LinearOrder ι]

/-- Discrete exterior derivative `d_k : C^k(K; R) →ₗ[R] C^{k + 1}(K; R)` on ordered simplicial
cochains, sending `ω` to `σ ↦ ∑ j : Fin (k + 2), (-1)^j • ω (σ.face j)`. -/
def extDeriv (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ) :
    SimplicialCochain K R k →ₗ[R] SimplicialCochain K R (k + 1) where
  toFun ω σ := ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) • ω (σ.face j)
  map_add' ω₁ ω₂ := by
    ext σ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r ω := by
    ext σ
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ((Commute.neg_one_right r).pow_right (j : ℕ)).eq]

/-- Definitional formula for `extDeriv K R k` on a `k`-cochain `ω`. -/
theorem extDeriv_def (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ)
    (ω : SimplicialCochain K R k) :
    (extDeriv K R k ω : K.RealizationCell (k + 1) → R) =
      fun σ ↦ ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) • ω (σ.face j) := by rfl

/-- Pointwise alternating-sum formula for `extDeriv K R k ω` at a `(k + 1)`-cell `σ`. -/
@[simp, grind =]
theorem extDeriv_apply (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ)
    (ω : SimplicialCochain K R k) (σ : K.RealizationCell (k + 1)) :
    extDeriv K R k ω σ = ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) • ω (σ.face j) := by rfl

/-- Discrete Stokes / chain–cochain duality identity: pairing `extDeriv K R k ω` against any
ordered `(k + 1)`-chain `c` equals pairing `ω` against
`TauCeti.OrderedSimplicialChain.boundary R k c`. -/
theorem sum_mul_extDeriv_eq_sum_boundary (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R]
    (k : ℕ) (ω : SimplicialCochain K R k) (c : TauCeti.OrderedSimplicialChain K R (k + 1)) :
    c.sum (fun σ r ↦ r * extDeriv K R k ω σ) =
      (TauCeti.OrderedSimplicialChain.boundary R k c).sum (fun τ r ↦ r * ω τ) := by
  let pair : ∀ m, SimplicialCochain K R m → TauCeti.OrderedSimplicialChain K R m →+ R :=
    fun m η ↦
      { toFun := fun x ↦ x.sum fun τ r ↦ r * η τ
        map_zero' := Finsupp.sum_zero_index
        map_add' := fun x y ↦
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _) }
  change pair (k + 1) (extDeriv K R k ω) c =
    pair k ω (TauCeti.OrderedSimplicialChain.boundary R k c)
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single σ r =>
    have hsingle : ∀ (m : ℕ) (η : SimplicialCochain K R m) (τ : K.RealizationCell m) (a : R),
        pair m η (Finsupp.single τ a) = a * η τ := fun m η τ a ↦ by
      change (Finsupp.single τ a).sum (fun ρ s ↦ s * η ρ) = a * η τ
      exact Finsupp.sum_single_index (zero_mul _)
    rw [hsingle, TauCeti.OrderedSimplicialChain.boundary_single, map_sum, extDeriv_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, hsingle, smul_eq_mul, ← mul_assoc,
      ((Commute.neg_one_right r).pow_right (j : ℕ)).eq]

/-- Cochain complex property `d_{k + 1} ∘ d_k = 0` for the discrete exterior derivative, proved
from `TauCeti.OrderedSimplicialChain.boundary_boundary` via chain–cochain duality. -/
theorem extDeriv_comp_extDeriv (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ) :
    (extDeriv K R (k + 1)).comp (extDeriv K R k) = 0 := by
  ext ω σ
  have h1 := sum_mul_extDeriv_eq_sum_boundary K R (k + 1) (extDeriv K R k ω)
    (Finsupp.single σ (1 : R))
  have h2 := sum_mul_extDeriv_eq_sum_boundary K R k ω
    (TauCeti.OrderedSimplicialChain.boundary R (k + 1) (Finsupp.single σ (1 : R)))
  have hbb : TauCeti.OrderedSimplicialChain.boundary R k
      (TauCeti.OrderedSimplicialChain.boundary R (k + 1) (Finsupp.single σ (1 : R))) = 0 :=
    DFunLike.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) R k)
      (Finsupp.single σ (1 : R))
  rw [Finsupp.sum_single_index (zero_mul _), one_mul] at h1
  rw [hbb, Finsupp.sum_zero_index] at h2
  exact h1.trans h2

/-- Applying the discrete exterior derivative twice to any `k`-cochain yields `0`. -/
@[simp, grind =]
theorem extDeriv_extDeriv_apply (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ)
    (ω : SimplicialCochain K R k) :
    extDeriv K R (k + 1) (extDeriv K R k ω) = 0 :=
  DFunLike.congr_fun (extDeriv_comp_extDeriv K R k) ω

private theorem face_zero_eq_vertex (K : AbstractSimplicialComplex ι) (e : K.RealizationCell 1) :
    e.face 0 = RealizationCell.vertex K (e.vertexEmbedding 1) := by
  rw [(e.face 0).eq_vertex, congrFun (e.vertexEmbedding_face 0) 0]
  rfl

private theorem face_one_eq_vertex (K : AbstractSimplicialComplex ι) (e : K.RealizationCell 1) :
    e.face 1 = RealizationCell.vertex K (e.vertexEmbedding 0) := by
  rw [(e.face 1).eq_vertex, congrFun (e.vertexEmbedding_face 1) 0]
  rfl

/-- On `0`-cochains, evaluating `extDeriv K R 0 ω` on an oriented `1`-cell `e = [v₀, v₁]`
(`v₀ < v₁`) gives the endpoint difference `ω([v₁]) - ω([v₀])`. -/
theorem extDeriv_zero_apply (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R]
    (ω : SimplicialCochain K R 0) (e : K.RealizationCell 1) :
    extDeriv K R 0 ω e =
      ω (RealizationCell.vertex K (e.vertexEmbedding 1)) -
        ω (RealizationCell.vertex K (e.vertexEmbedding 0)) := by
  rw [extDeriv_apply, Fin.sum_univ_two, face_zero_eq_vertex, face_one_eq_vertex]
  simp [sub_eq_add_neg]

/-- Constant `0`-cochains have vanishing discrete exterior derivative. -/
@[simp]
theorem extDeriv_zero_vertexCochainEquiv_const (K : AbstractSimplicialComplex ι) (R : Type*)
    [Ring R] (C : R) :
    extDeriv K R 0 (vertexCochainEquiv K R fun _ ↦ C) = 0 := by
  ext e
  rw [extDeriv_zero_apply]
  simp

/-- Signed `(k, k + 1)`-incidence matrix `B_k` of `K`, with entry `B_k(τ, σ)` equal to the
coefficient of `τ` in `TauCeti.OrderedSimplicialChain.boundaryCell R σ`. -/
noncomputable def incidenceMatrix (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell (k + 1)) R :=
  Matrix.of fun τ σ ↦ TauCeti.OrderedSimplicialChain.boundaryCell R σ τ

/-- Definitional equation for `PaperLib.AbstractSimplicialComplex.incidenceMatrix`. -/
theorem incidenceMatrix_def (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ) :
    incidenceMatrix K R k =
      Matrix.of fun τ σ ↦ TauCeti.OrderedSimplicialChain.boundaryCell R σ τ := by rfl

/-- Entry `(τ, σ)` of `incidenceMatrix K R k` is `boundaryCell R σ τ`. -/
@[simp, grind =]
theorem incidenceMatrix_apply (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (k : ℕ)
    (τ : K.RealizationCell k) (σ : K.RealizationCell (k + 1)) :
    incidenceMatrix K R k τ σ = TauCeti.OrderedSimplicialChain.boundaryCell R σ τ := by rfl

/-- Over a finite vertex type, the discrete exterior derivative `extDeriv K R k ω` coincides with
matrix-vector multiplication `(incidenceMatrix K R k)ᵀ *ᵥ ω` by the transpose of the signed
incidence matrix. -/
theorem extDeriv_eq_transpose_mulVec [Fintype ι] (K : AbstractSimplicialComplex ι) (R : Type*)
    [Ring R] (k : ℕ) (ω : SimplicialCochain K R k) :
    (extDeriv K R k ω : K.RealizationCell (k + 1) → R) = (incidenceMatrix K R k)ᵀ *ᵥ ω := by
  classical
  ext σ
  simp only [extDeriv_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    incidenceMatrix_apply, smul_eq_mul]
  have hsub : ∑ τ : K.RealizationCell k,
        TauCeti.OrderedSimplicialChain.boundaryCell R σ τ * ω τ =
      ∑ τ ∈ Finset.univ.image σ.face,
        TauCeti.OrderedSimplicialChain.boundaryCell R σ τ * ω τ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot ↦ ?_
    have hnsub : ¬ τ.1.1 ⊆ σ.1.1 := by
      intro hle
      obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset τ).mpr hle
      exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R σ τ hnsub,
      zero_mul]
  rw [hsub, Finset.sum_image fun i _ j _ hij ↦ σ.face_injective hij]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]

/-- Matrix transpose `d_k^{\mathsf{T}} : C^{k + 1}(K; R) →ₗ[R] C^k(K; R)` of the discrete exterior
derivative, realized as `(incidenceMatrix K R k).mulVecLin`. -/
noncomputable def extDerivTranspose [Fintype ι] (K : AbstractSimplicialComplex ι) (R : Type*)
    [CommRing R] (k : ℕ) :
    SimplicialCochain K R (k + 1) →ₗ[R] SimplicialCochain K R k :=
  (incidenceMatrix K R k).mulVecLin

/-- Definitional equation for `PaperLib.AbstractSimplicialComplex.extDerivTranspose`. -/
theorem extDerivTranspose_def [Fintype ι] (K : AbstractSimplicialComplex ι) (R : Type*)
    [CommRing R] (k : ℕ) :
    extDerivTranspose K R k = (incidenceMatrix K R k).mulVecLin := by rfl

/-- Matrix-vector representation `extDerivTranspose K R k ω = incidenceMatrix K R k *ᵥ ω`. -/
theorem extDerivTranspose_eq_mulVec [Fintype ι] (K : AbstractSimplicialComplex ι) (R : Type*)
    [CommRing R] (k : ℕ) (ω : SimplicialCochain K R (k + 1)) :
    (extDerivTranspose K R k ω : K.RealizationCell k → R) = incidenceMatrix K R k *ᵥ ω := by rfl

/-- Pointwise formula for `extDerivTranspose K R k ω` at a `k`-cell `τ`. -/
@[simp, grind =]
theorem extDerivTranspose_apply [Fintype ι] (K : AbstractSimplicialComplex ι) (R : Type*)
    [CommRing R] (k : ℕ) (ω : SimplicialCochain K R (k + 1)) (τ : K.RealizationCell k) :
    extDerivTranspose K R k ω τ =
      ∑ σ : K.RealizationCell (k + 1),
        TauCeti.OrderedSimplicialChain.boundaryCell R σ τ * ω σ := by rfl

/-- Euclidean dot-product transpose identity between `extDeriv K R k` and
`extDerivTranspose K R k` over any commutative ring. -/
theorem sum_extDeriv_mul_eq_sum_mul_extDerivTranspose [Fintype ι] (K : AbstractSimplicialComplex ι)
    (R : Type*) [CommRing R] (k : ℕ) (α : SimplicialCochain K R k)
    (β : SimplicialCochain K R (k + 1)) :
    ∑ σ : K.RealizationCell (k + 1), extDeriv K R k α σ * β σ =
      ∑ τ : K.RealizationCell k, α τ * extDerivTranspose K R k β τ := by
  simp only [extDeriv_eq_transpose_mulVec K R k α, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, extDerivTranspose_apply, incidenceMatrix_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Transpose cochain complex identity `d_k^{\mathsf{T}} ∘ d_{k + 1}^{\mathsf{T}} = 0`. -/
theorem extDerivTranspose_comp_extDerivTranspose [Fintype ι] (K : AbstractSimplicialComplex ι)
    (R : Type*) [CommRing R] (k : ℕ) :
    (extDerivTranspose K R k).comp (extDerivTranspose K R (k + 1)) = 0 := by
  classical
  refine LinearMap.ext fun ω ↦ funext fun τ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hpair := sum_extDeriv_mul_eq_sum_mul_extDerivTranspose K R k (Pi.single τ 1)
    (extDerivTranspose K R (k + 1) ω)
  have hpair2 := sum_extDeriv_mul_eq_sum_mul_extDerivTranspose K R (k + 1)
    (extDeriv K R k (Pi.single τ 1)) ω
  rw [← hpair2, extDeriv_extDeriv_apply K] at hpair
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hpair
  rw [Finset.sum_eq_single τ] at hpair
  · simpa using hpair.symm
  · intro ρ _ hρτ
    simp [Pi.single_eq_of_ne hρτ]
  · intro hmem
    exact absurd (Finset.mem_univ τ) hmem

end ExtDerivAndIncidence

/-! ### 3. Primal/dual Hodge volumes, discrete Hodge stars, codifferentials, and DEC Laplacians -/

/-- Primal and dual geometric cell-volume assignment on an abstract simplicial complex `K`, giving
each `k`-simplex `σ` a primal `k`-volume `primalVol k σ` and a dual `(n - k)`-cell volume
`dualVol k σ`. -/
@[ext]
structure HodgeVolumes {ι : Type*} (K : AbstractSimplicialComplex ι) where
  /-- Primal `k`-dimensional volume `|σ|` of each `k`-simplex `σ`. -/
  primalVol : ∀ k : ℕ, K.RealizationCell k → ℝ
  /-- Dual cell volume `|⋆σ|` associated to each `k`-simplex `σ`. -/
  dualVol : ∀ k : ℕ, K.RealizationCell k → ℝ

namespace HodgeVolumes

section BasicVolumes

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Unit Hodge volume assignment on `K`, setting all primal and dual cell volumes equal to `1`. -/
def unit (K : AbstractSimplicialComplex ι) : HodgeVolumes K where
  primalVol _ _ := 1
  dualVol _ _ := 1

/-- Definitional equation for `PaperLib.AbstractSimplicialComplex.HodgeVolumes.unit`. -/
theorem unit_def (K : AbstractSimplicialComplex ι) :
    HodgeVolumes.unit K = { primalVol := fun _ _ ↦ 1, dualVol := fun _ _ ↦ 1 } := by rfl

/-- Primal volume of any cell under `HodgeVolumes.unit K` is `1`. -/
@[simp, grind =]
theorem unit_primalVol (K : AbstractSimplicialComplex ι) (k : ℕ) (σ : K.RealizationCell k) :
    (HodgeVolumes.unit K).primalVol k σ = 1 := by rfl

/-- Dual volume of any cell under `HodgeVolumes.unit K` is `1`. -/
@[simp, grind =]
theorem unit_dualVol (K : AbstractSimplicialComplex ι) (k : ℕ) (σ : K.RealizationCell k) :
    (HodgeVolumes.unit K).dualVol k σ = 1 := by rfl

/-- Strict positivity condition for `vol : HodgeVolumes K`: every primal and dual cell volume in
every dimension is strictly positive (as on well-centered triangulations). -/
def IsPositive (vol : HodgeVolumes K) : Prop :=
  ∀ (k : ℕ) (σ : K.RealizationCell k), 0 < vol.primalVol k σ ∧ 0 < vol.dualVol k σ

/-- Definitional equation for `HodgeVolumes.IsPositive`. -/
theorem isPositive_def (vol : HodgeVolumes K) :
    vol.IsPositive =
      ∀ (k : ℕ) (σ : K.RealizationCell k), 0 < vol.primalVol k σ ∧ 0 < vol.dualVol k σ := by rfl

/-- Unfolding characterization of `vol.IsPositive`. -/
@[grind =]
theorem isPositive_iff {vol : HodgeVolumes K} :
    vol.IsPositive ↔
      ∀ (k : ℕ) (σ : K.RealizationCell k), 0 < vol.primalVol k σ ∧ 0 < vol.dualVol k σ := Iff.rfl

/-- Under `vol.IsPositive`, every primal cell volume is strictly positive. -/
theorem IsPositive.primalVol_pos {vol : HodgeVolumes K} (h : vol.IsPositive) (k : ℕ)
    (σ : K.RealizationCell k) : 0 < vol.primalVol k σ :=
  (h k σ).1

/-- Under `vol.IsPositive`, every dual cell volume is strictly positive. -/
theorem IsPositive.dualVol_pos {vol : HodgeVolumes K} (h : vol.IsPositive) (k : ℕ)
    (σ : K.RealizationCell k) : 0 < vol.dualVol k σ :=
  (h k σ).2

/-- Admissibility condition for `vol : HodgeVolumes K`: all primal volumes and degree-`0` dual cell
volumes are strictly positive, while dual volumes in all degrees are nonnegative (permitting zero
dual edge lengths on right-triangulated rectangular grids). -/
def IsAdmissible (vol : HodgeVolumes K) : Prop :=
  (∀ (k : ℕ) (σ : K.RealizationCell k), 0 < vol.primalVol k σ) ∧
    (∀ σ : K.RealizationCell 0, 0 < vol.dualVol 0 σ) ∧
    (∀ (k : ℕ) (σ : K.RealizationCell k), 0 ≤ vol.dualVol k σ)

/-- Definitional equation for `HodgeVolumes.IsAdmissible`. -/
theorem isAdmissible_def (vol : HodgeVolumes K) :
    vol.IsAdmissible =
      ((∀ (k : ℕ) (σ : K.RealizationCell k), 0 < vol.primalVol k σ) ∧
        (∀ σ : K.RealizationCell 0, 0 < vol.dualVol 0 σ) ∧
        (∀ (k : ℕ) (σ : K.RealizationCell k), 0 ≤ vol.dualVol k σ)) := by rfl

/-- Unfolding characterization of `vol.IsAdmissible`. -/
@[grind =]
theorem isAdmissible_iff {vol : HodgeVolumes K} :
    vol.IsAdmissible ↔
      (∀ (k : ℕ) (σ : K.RealizationCell k), 0 < vol.primalVol k σ) ∧
        (∀ σ : K.RealizationCell 0, 0 < vol.dualVol 0 σ) ∧
        (∀ (k : ℕ) (σ : K.RealizationCell k), 0 ≤ vol.dualVol k σ) := Iff.rfl

/-- Under `vol.IsAdmissible`, every primal cell volume is strictly positive. -/
theorem IsAdmissible.primalVol_pos {vol : HodgeVolumes K} (h : vol.IsAdmissible) (k : ℕ)
    (σ : K.RealizationCell k) : 0 < vol.primalVol k σ :=
  h.1 k σ

/-- Under `vol.IsAdmissible`, every degree-`0` dual cell volume is strictly positive. -/
theorem IsAdmissible.dualVol_zero_pos {vol : HodgeVolumes K} (h : vol.IsAdmissible)
    (σ : K.RealizationCell 0) : 0 < vol.dualVol 0 σ :=
  h.2.1 σ

/-- Under `vol.IsAdmissible`, every dual cell volume is nonnegative. -/
theorem IsAdmissible.dualVol_nonneg {vol : HodgeVolumes K} (h : vol.IsAdmissible) (k : ℕ)
    (σ : K.RealizationCell k) : 0 ≤ vol.dualVol k σ :=
  h.2.2 k σ

/-- Every strictly positive `HodgeVolumes` assignment is admissible. -/
theorem IsPositive.isAdmissible {vol : HodgeVolumes K} (h : vol.IsPositive) :
    vol.IsAdmissible :=
  ⟨fun k σ ↦ (h k σ).1, fun σ ↦ (h 0 σ).2, fun k σ ↦ (h k σ).2.le⟩

/-- Unit Hodge volumes on `K` are strictly positive. -/
theorem isPositive_unit (K : AbstractSimplicialComplex ι) : (HodgeVolumes.unit K).IsPositive :=
  fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩

/-- Unit Hodge volumes on `K` are admissible. -/
theorem isAdmissible_unit (K : AbstractSimplicialComplex ι) : (HodgeVolumes.unit K).IsAdmissible :=
  (isPositive_unit K).isAdmissible

/-- Diagonal Hodge star weight `|⋆σ| / |σ|` at a `k`-simplex `σ`. -/
noncomputable def hodgeRatio (vol : HodgeVolumes K) (k : ℕ) (σ : K.RealizationCell k) : ℝ :=
  vol.dualVol k σ / vol.primalVol k σ

/-- Definitional equation for `HodgeVolumes.hodgeRatio`. -/
theorem hodgeRatio_def (vol : HodgeVolumes K) :
    vol.hodgeRatio = fun k σ ↦ vol.dualVol k σ / vol.primalVol k σ := by rfl

/-- Pointwise ratio formula `vol.hodgeRatio k σ = vol.dualVol k σ / vol.primalVol k σ`. -/
@[simp, grind =]
theorem hodgeRatio_apply (vol : HodgeVolumes K) (k : ℕ) (σ : K.RealizationCell k) :
    vol.hodgeRatio k σ = vol.dualVol k σ / vol.primalVol k σ := by rfl

/-- Under `vol.IsAdmissible`, every Hodge ratio `vol.hodgeRatio k σ` is nonnegative. -/
theorem IsAdmissible.hodgeRatio_nonneg {vol : HodgeVolumes K} (h : vol.IsAdmissible) (k : ℕ)
    (σ : K.RealizationCell k) : 0 ≤ vol.hodgeRatio k σ :=
  div_nonneg (h.dualVol_nonneg k σ) (h.primalVol_pos k σ).le

/-- Under `vol.IsAdmissible`, every degree-`0` Hodge ratio `vol.hodgeRatio 0 σ` is strictly
positive. -/
theorem IsAdmissible.hodgeRatio_zero_pos {vol : HodgeVolumes K} (h : vol.IsAdmissible)
    (σ : K.RealizationCell 0) : 0 < vol.hodgeRatio 0 σ :=
  div_pos (h.dualVol_zero_pos σ) (h.primalVol_pos 0 σ)

/-- Under `vol.IsPositive`, every Hodge ratio `vol.hodgeRatio k σ` is strictly positive. -/
theorem IsPositive.hodgeRatio_pos {vol : HodgeVolumes K} (h : vol.IsPositive) (k : ℕ)
    (σ : K.RealizationCell k) : 0 < vol.hodgeRatio k σ :=
  div_pos (h.dualVol_pos k σ) (h.primalVol_pos k σ)

/-- Diagonal discrete Hodge star operator `⋆_k : C^k(K; ℝ) →ₗ[ℝ] C^k(K; ℝ)` multiplying each cell
value `ω σ` by `vol.hodgeRatio k σ = |⋆σ| / |σ|`. -/
noncomputable def hodgeStar (vol : HodgeVolumes K) (k : ℕ) :
    SimplicialCochain K ℝ k →ₗ[ℝ] SimplicialCochain K ℝ k where
  toFun ω σ := vol.hodgeRatio k σ * ω σ
  map_add' ω₁ ω₂ := funext fun σ ↦ mul_add _ (ω₁ σ) (ω₂ σ)
  map_smul' r ω := funext fun σ ↦ by simp [mul_left_comm]

/-- Definitional equation for `HodgeVolumes.hodgeStar`. -/
theorem hodgeStar_def (vol : HodgeVolumes K) (k : ℕ) (ω : SimplicialCochain K ℝ k) :
    (vol.hodgeStar k ω : K.RealizationCell k → ℝ) = fun σ ↦ vol.hodgeRatio k σ * ω σ := by rfl

/-- Pointwise evaluation of `vol.hodgeStar k ω` at a `k`-cell `σ`. -/
@[simp, grind =]
theorem hodgeStar_apply (vol : HodgeVolumes K) (k : ℕ) (ω : SimplicialCochain K ℝ k)
    (σ : K.RealizationCell k) :
    vol.hodgeStar k ω σ = vol.hodgeRatio k σ * ω σ := by rfl

/-- Inverse diagonal discrete Hodge star operator `⋆_k⁻¹ : C^k(K; ℝ) →ₗ[ℝ] C^k(K; ℝ)` multiplying
each cell value `ω σ` by `|σ| / |⋆σ|`. -/
noncomputable def invHodgeStar (vol : HodgeVolumes K) (k : ℕ) :
    SimplicialCochain K ℝ k →ₗ[ℝ] SimplicialCochain K ℝ k where
  toFun ω σ := (vol.primalVol k σ / vol.dualVol k σ) * ω σ
  map_add' ω₁ ω₂ := funext fun σ ↦ mul_add _ (ω₁ σ) (ω₂ σ)
  map_smul' r ω := funext fun σ ↦ by simp [mul_left_comm]

/-- Definitional equation for `HodgeVolumes.invHodgeStar`. -/
theorem invHodgeStar_def (vol : HodgeVolumes K) (k : ℕ) (ω : SimplicialCochain K ℝ k) :
    (vol.invHodgeStar k ω : K.RealizationCell k → ℝ) =
      fun σ ↦ (vol.primalVol k σ / vol.dualVol k σ) * ω σ := by rfl

/-- Pointwise evaluation of `vol.invHodgeStar k ω` at a `k`-cell `σ`. -/
@[simp, grind =]
theorem invHodgeStar_apply (vol : HodgeVolumes K) (k : ℕ) (ω : SimplicialCochain K ℝ k)
    (σ : K.RealizationCell k) :
    vol.invHodgeStar k ω σ = (vol.primalVol k σ / vol.dualVol k σ) * ω σ := by rfl

private theorem div_mul_div_cancel_one {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b) * (b / a) = 1 := by
  rw [div_mul_div_comm, mul_comm a b, div_self (mul_ne_zero hb ha)]

/-- When all primal and dual `k`-cell volumes are strictly positive, `⋆_k⁻¹ ∘ ⋆_k = id`. -/
theorem invHodgeStar_comp_hodgeStar (vol : HodgeVolumes K) {k : ℕ}
    (hvol : ∀ σ : K.RealizationCell k, 0 < vol.primalVol k σ ∧ 0 < vol.dualVol k σ) :
    (vol.invHodgeStar k).comp (vol.hodgeStar k) = LinearMap.id := by
  ext ω σ
  obtain ⟨hp, hd⟩ := hvol σ
  simp only [LinearMap.comp_apply, invHodgeStar_apply, hodgeStar_apply, hodgeRatio_apply,
    LinearMap.id_apply, ← mul_assoc, div_mul_div_cancel_one hp.ne' hd.ne', one_mul]

/-- When all primal and dual `k`-cell volumes are strictly positive, `⋆_k ∘ ⋆_k⁻¹ = id`. -/
theorem hodgeStar_comp_invHodgeStar (vol : HodgeVolumes K) {k : ℕ}
    (hvol : ∀ σ : K.RealizationCell k, 0 < vol.primalVol k σ ∧ 0 < vol.dualVol k σ) :
    (vol.hodgeStar k).comp (vol.invHodgeStar k) = LinearMap.id := by
  ext ω σ
  obtain ⟨hp, hd⟩ := hvol σ
  simp only [LinearMap.comp_apply, invHodgeStar_apply, hodgeStar_apply, hodgeRatio_apply,
    LinearMap.id_apply, ← mul_assoc, div_mul_div_cancel_one hd.ne' hp.ne', one_mul]

end BasicVolumes

section Operators

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι}

/-- Discrete codifferential `δ_k = ⋆_k⁻¹ ∘ d_k^{\mathsf{T}} ∘ ⋆_{k + 1} : C^{k + 1}(K; ℝ) →ₗ[ℝ]
C^k(K; ℝ)`. -/
noncomputable def codiff (vol : HodgeVolumes K) (k : ℕ) :
    SimplicialCochain K ℝ (k + 1) →ₗ[ℝ] SimplicialCochain K ℝ k :=
  (vol.invHodgeStar k).comp ((extDerivTranspose K ℝ k).comp (vol.hodgeStar (k + 1)))

/-- Definitional equation for `HodgeVolumes.codiff`. -/
theorem codiff_def (vol : HodgeVolumes K) (k : ℕ) :
    vol.codiff k =
      (vol.invHodgeStar k).comp ((extDerivTranspose K ℝ k).comp (vol.hodgeStar (k + 1))) := by rfl

/-- Pointwise evaluation of `vol.codiff k ω` at a `k`-cell `τ`. -/
@[simp, grind =]
theorem codiff_apply (vol : HodgeVolumes K) (k : ℕ) (ω : SimplicialCochain K ℝ (k + 1))
    (τ : K.RealizationCell k) :
    vol.codiff k ω τ =
      (vol.primalVol k τ / vol.dualVol k τ) *
        ∑ σ : K.RealizationCell (k + 1),
          TauCeti.OrderedSimplicialChain.boundaryCell ℝ σ τ *
            (vol.hodgeRatio (k + 1) σ * ω σ) := by rfl

/-- When all primal and dual `(k + 1)`-cell volumes are strictly positive, `δ_k ∘ δ_{k + 1} = 0`. -/
theorem codiff_comp_codiff (vol : HodgeVolumes K) {k : ℕ}
    (hvol : ∀ σ : K.RealizationCell (k + 1),
      0 < vol.primalVol (k + 1) σ ∧ 0 < vol.dualVol (k + 1) σ) :
    (vol.codiff k).comp (vol.codiff (k + 1)) = 0 := by
  have hmid : (vol.hodgeStar (k + 1)).comp (vol.invHodgeStar (k + 1)) = LinearMap.id :=
    vol.hodgeStar_comp_invHodgeStar hvol
  calc (vol.codiff k).comp (vol.codiff (k + 1))
      = (vol.invHodgeStar k).comp ((extDerivTranspose K ℝ k).comp
          (((vol.hodgeStar (k + 1)).comp (vol.invHodgeStar (k + 1))).comp
            ((extDerivTranspose K ℝ (k + 1)).comp (vol.hodgeStar (k + 2))))) := by
        simp only [codiff_def, LinearMap.comp_assoc]
    _ = (vol.invHodgeStar k).comp
          (((extDerivTranspose K ℝ k).comp (extDerivTranspose K ℝ (k + 1))).comp
            (vol.hodgeStar (k + 2))) := by
        rw [hmid, LinearMap.id_comp, LinearMap.comp_assoc]
    _ = 0 := by
        rw [extDerivTranspose_comp_extDerivTranspose K ℝ k, LinearMap.zero_comp,
          LinearMap.comp_zero]

/-- Discrete Exterior Calculus Hodge–de Rham Laplacian `Δ_k : C^k(K; ℝ) →ₗ[ℝ] C^k(K; ℝ)`, equal to
`δ_0 ∘ d_0` in degree `0` and `δ_{k + 1} ∘ d_{k + 1} + d_k ∘ δ_k` in degree `k + 1`
(positive-semidefinite geometer's sign convention). -/
noncomputable def decHodgeLaplacian (vol : HodgeVolumes K) :
    (k : ℕ) → SimplicialCochain K ℝ k →ₗ[ℝ] SimplicialCochain K ℝ k
  | 0 => (vol.codiff 0).comp (extDeriv K ℝ 0)
  | k + 1 => (vol.codiff (k + 1)).comp (extDeriv K ℝ (k + 1)) +
      (extDeriv K ℝ k).comp (vol.codiff k)

/-- Definitional equation for `HodgeVolumes.decHodgeLaplacian`. -/
theorem decHodgeLaplacian_def (vol : HodgeVolumes K) (k : ℕ) :
    vol.decHodgeLaplacian k =
      match k with
      | 0 => (vol.codiff 0).comp (extDeriv K ℝ 0)
      | m + 1 => (vol.codiff (m + 1)).comp (extDeriv K ℝ (m + 1)) +
          (extDeriv K ℝ m).comp (vol.codiff m) := by rfl

/-- In degree `0`, `vol.decHodgeLaplacian 0 = (vol.codiff 0).comp (extDeriv K ℝ 0)`. -/
@[simp, grind =]
theorem decHodgeLaplacian_zero (vol : HodgeVolumes K) :
    vol.decHodgeLaplacian 0 = (vol.codiff 0).comp (extDeriv K ℝ 0) := by rfl

/-- In degree `k + 1`, `vol.decHodgeLaplacian (k + 1) = δ_{k + 1} ∘ d_{k + 1} + d_k ∘ δ_k`. -/
@[simp, grind =]
theorem decHodgeLaplacian_succ (vol : HodgeVolumes K) (k : ℕ) :
    vol.decHodgeLaplacian (k + 1) =
      (vol.codiff (k + 1)).comp (extDeriv K ℝ (k + 1)) +
        (extDeriv K ℝ k).comp (vol.codiff k) := by rfl

/-- Scalar DEC Laplacian `Δ_{\mathrm{DEC}} = - ⋆_0⁻¹ d_0^{\mathsf{T}} ⋆_1 d_0 : (ι → ℝ) →ₗ[ℝ]
(ι → ℝ)` on vertex functions (negative-semidefinite PDE diffusion/wave convention). -/
noncomputable def decScalarLaplacian (vol : HodgeVolumes K) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  - ((vertexCochainEquiv K ℝ).symm.toLinearMap.comp
      ((vol.decHodgeLaplacian 0).comp (vertexCochainEquiv K ℝ).toLinearMap))

/-- Definitional equation for `HodgeVolumes.decScalarLaplacian`. -/
theorem decScalarLaplacian_def (vol : HodgeVolumes K) :
    vol.decScalarLaplacian =
      - ((vertexCochainEquiv K ℝ).symm.toLinearMap.comp
          ((vol.decHodgeLaplacian 0).comp (vertexCochainEquiv K ℝ).toLinearMap)) := by rfl

/-- Evaluating `vol.decScalarLaplacian u` at a vertex `v` negates `vol.decHodgeLaplacian 0` at
`RealizationCell.vertex K v`. -/
theorem decScalarLaplacian_eq_neg_decHodgeLaplacian (vol : HodgeVolumes K) (u : ι → ℝ) (v : ι) :
    vol.decScalarLaplacian u v =
      - vol.decHodgeLaplacian 0 (vertexCochainEquiv K ℝ u) (RealizationCell.vertex K v) := by rfl

end Operators

/-! ### 4. Discrete Hodge inner product, adjointness, and positive semidefiniteness -/

section HodgeInner

variable {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}

/-- Discrete Hodge `L²`-inner product `(α, β)_k = ∑ σ, (|⋆σ| / |σ|) α(σ) β(σ)` on real
`k`-cochains. -/
noncomputable def hodgeInner (vol : HodgeVolumes K) (k : ℕ)
    (α β : SimplicialCochain K ℝ k) : ℝ :=
  ∑ σ : K.RealizationCell k, vol.hodgeRatio k σ * α σ * β σ

/-- Definitional equation for `HodgeVolumes.hodgeInner`. -/
theorem hodgeInner_def (vol : HodgeVolumes K) (k : ℕ) (α β : SimplicialCochain K ℝ k) :
    vol.hodgeInner k α β = ∑ σ : K.RealizationCell k, vol.hodgeRatio k σ * α σ * β σ := by rfl

/-- Symmetry of the discrete Hodge bilinear form `vol.hodgeInner k`. -/
theorem hodgeInner_comm (vol : HodgeVolumes K) (k : ℕ) (α β : SimplicialCochain K ℝ k) :
    vol.hodgeInner k α β = vol.hodgeInner k β α := by
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Left additivity of `vol.hodgeInner k`. -/
theorem hodgeInner_add_left (vol : HodgeVolumes K) (k : ℕ)
    (α₁ α₂ β : SimplicialCochain K ℝ k) :
    vol.hodgeInner k (α₁ + α₂) β = vol.hodgeInner k α₁ β + vol.hodgeInner k α₂ β := by
  simp only [hodgeInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Right additivity of `vol.hodgeInner k`. -/
theorem hodgeInner_add_right (vol : HodgeVolumes K) (k : ℕ)
    (α β₁ β₂ : SimplicialCochain K ℝ k) :
    vol.hodgeInner k α (β₁ + β₂) = vol.hodgeInner k α β₁ + vol.hodgeInner k α β₂ := by
  rw [hodgeInner_comm, hodgeInner_add_left, hodgeInner_comm vol k β₁ α, hodgeInner_comm vol k β₂ α]

/-- Under `vol.IsAdmissible`, the Hodge self-pairing `vol.hodgeInner k α α` is nonnegative. -/
theorem IsAdmissible.hodgeInner_self_nonneg {vol : HodgeVolumes K} (hvol : vol.IsAdmissible)
    (k : ℕ) (α : SimplicialCochain K ℝ k) :
    0 ≤ vol.hodgeInner k α α := by
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  have hsq : 0 ≤ α σ * α σ := mul_self_nonneg (α σ)
  have hr : 0 ≤ vol.hodgeRatio k σ := hvol.hodgeRatio_nonneg k σ
  linarith [mul_nonneg hr hsq]

end HodgeInner

section Adjointness

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι}

/-- Adjointness `(d_k α, β)_{k + 1} = (α, δ_k β)_k` between the discrete exterior derivative and
the discrete codifferential whenever all primal and dual `k`-cell volumes are strictly positive. -/
theorem hodgeInner_extDeriv_eq_codiff (vol : HodgeVolumes K) {k : ℕ}
    (hvol : ∀ σ : K.RealizationCell k, 0 < vol.primalVol k σ ∧ 0 < vol.dualVol k σ)
    (α : SimplicialCochain K ℝ k) (β : SimplicialCochain K ℝ (k + 1)) :
    vol.hodgeInner (k + 1) (extDeriv K ℝ k α) β = vol.hodgeInner k α (vol.codiff k β) := by
  have hlhs : vol.hodgeInner (k + 1) (extDeriv K ℝ k α) β =
      ∑ σ : K.RealizationCell (k + 1), extDeriv K ℝ k α σ * vol.hodgeStar (k + 1) β σ := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [hodgeStar_apply, hodgeRatio_apply]
    ring
  rw [hlhs, sum_extDeriv_mul_eq_sum_mul_extDerivTranspose K ℝ k α (vol.hodgeStar (k + 1) β),
    hodgeInner_def]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  obtain ⟨hp, hd⟩ := hvol τ
  have h1 : (vol.dualVol k τ / vol.primalVol k τ) * (vol.primalVol k τ / vol.dualVol k τ) = 1 :=
    div_mul_div_cancel_one hd.ne' hp.ne'
  change α τ * extDerivTranspose K ℝ k (vol.hodgeStar (k + 1) β) τ =
    (vol.dualVol k τ / vol.primalVol k τ) * α τ *
      ((vol.primalVol k τ / vol.dualVol k τ) *
        extDerivTranspose K ℝ k (vol.hodgeStar (k + 1) β) τ)
  calc α τ * extDerivTranspose K ℝ k (vol.hodgeStar (k + 1) β) τ
      = ((vol.dualVol k τ / vol.primalVol k τ) * (vol.primalVol k τ / vol.dualVol k τ)) *
          (α τ * extDerivTranspose K ℝ k (vol.hodgeStar (k + 1) β) τ) := by
        rw [h1, one_mul]
    _ = (vol.dualVol k τ / vol.primalVol k τ) * α τ *
          ((vol.primalVol k τ / vol.dualVol k τ) *
            extDerivTranspose K ℝ k (vol.hodgeStar (k + 1) β) τ) := by
        ring

/-- Degree-`0` Hodge–Dirichlet identity `(α, Δ_0 β)_0 = (d_0 α, d_0 β)_1` under
`vol.IsAdmissible`. -/
theorem IsAdmissible.hodgeInner_decHodgeLaplacian_zero_eq {vol : HodgeVolumes K}
    (hvol : vol.IsAdmissible) (α β : SimplicialCochain K ℝ 0) :
    vol.hodgeInner 0 α (vol.decHodgeLaplacian 0 β) =
      vol.hodgeInner 1 (extDeriv K ℝ 0 α) (extDeriv K ℝ 0 β) :=
  (vol.hodgeInner_extDeriv_eq_codiff
    (fun σ ↦ ⟨hvol.primalVol_pos 0 σ, hvol.dualVol_zero_pos σ⟩) α (extDeriv K ℝ 0 β)).symm

/-- Symmetry `(α, Δ_0 β)_0 = (Δ_0 α, β)_0` in degree `0` under `vol.IsAdmissible` (allowing zero
dual edge lengths). -/
theorem IsAdmissible.hodgeInner_decHodgeLaplacian_zero_symm {vol : HodgeVolumes K}
    (hvol : vol.IsAdmissible) (α β : SimplicialCochain K ℝ 0) :
    vol.hodgeInner 0 α (vol.decHodgeLaplacian 0 β) =
      vol.hodgeInner 0 (vol.decHodgeLaplacian 0 α) β := by
  rw [hvol.hodgeInner_decHodgeLaplacian_zero_eq, hodgeInner_comm vol 0 _ β,
    hvol.hodgeInner_decHodgeLaplacian_zero_eq, hodgeInner_comm]

/-- Positive semidefiniteness `0 ≤ (α, Δ_0 α)_0` in degree `0` under `vol.IsAdmissible`. -/
theorem IsAdmissible.hodgeInner_decHodgeLaplacian_zero_self_nonneg {vol : HodgeVolumes K}
    (hvol : vol.IsAdmissible) (α : SimplicialCochain K ℝ 0) :
    0 ≤ vol.hodgeInner 0 α (vol.decHodgeLaplacian 0 α) := by
  rw [hvol.hodgeInner_decHodgeLaplacian_zero_eq]
  exact hvol.hodgeInner_self_nonneg 1 (extDeriv K ℝ 0 α)

/-- Positive-degree Hodge–Dirichlet identity `(α, Δ_{k + 1} β)_{k + 1} = (d_{k + 1} α, d_{k + 1} β)
+ (δ_k α, δ_k β)` under `vol.IsPositive`. -/
theorem IsPositive.hodgeInner_decHodgeLaplacian_succ_eq {vol : HodgeVolumes K}
    (hvol : vol.IsPositive) (k : ℕ) (α β : SimplicialCochain K ℝ (k + 1)) :
    vol.hodgeInner (k + 1) α (vol.decHodgeLaplacian (k + 1) β) =
      vol.hodgeInner (k + 2) (extDeriv K ℝ (k + 1) α) (extDeriv K ℝ (k + 1) β) +
        vol.hodgeInner k (vol.codiff k α) (vol.codiff k β) := by
  rw [decHodgeLaplacian_succ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hodgeInner_add_right,
    ← vol.hodgeInner_extDeriv_eq_codiff (fun σ ↦ hvol (k + 1) σ) α (extDeriv K ℝ (k + 1) β),
    hodgeInner_comm vol (k + 1) α (extDeriv K ℝ k (vol.codiff k β)),
    vol.hodgeInner_extDeriv_eq_codiff (fun σ ↦ hvol k σ) (vol.codiff k β) α,
    hodgeInner_comm vol k (vol.codiff k β) (vol.codiff k α)]

/-- Self-adjointness `(α, Δ_k β)_k = (Δ_k α, β)_k` of `vol.decHodgeLaplacian k` in every degree `k`
under `vol.IsPositive`. -/
theorem hodgeInner_decHodgeLaplacian_symm {vol : HodgeVolumes K} (hvol : vol.IsPositive) (k : ℕ)
    (α β : SimplicialCochain K ℝ k) :
    vol.hodgeInner k α (vol.decHodgeLaplacian k β) =
      vol.hodgeInner k (vol.decHodgeLaplacian k α) β := by
  cases k with
  | zero => exact hvol.isAdmissible.hodgeInner_decHodgeLaplacian_zero_symm α β
  | succ m =>
    rw [hvol.hodgeInner_decHodgeLaplacian_succ_eq, hodgeInner_comm vol (m + 1) _ β,
      hvol.hodgeInner_decHodgeLaplacian_succ_eq,
      hodgeInner_comm vol (m + 2) (extDeriv K ℝ (m + 1) α) _,
      hodgeInner_comm vol m (vol.codiff m α) _]

/-- Positive semidefiniteness `0 ≤ (α, Δ_k α)_k` of `vol.decHodgeLaplacian k` in every degree `k`
under `vol.IsPositive`. -/
theorem hodgeInner_decHodgeLaplacian_self_nonneg {vol : HodgeVolumes K} (hvol : vol.IsPositive)
    (k : ℕ) (α : SimplicialCochain K ℝ k) :
    0 ≤ vol.hodgeInner k α (vol.decHodgeLaplacian k α) := by
  cases k with
  | zero => exact hvol.isAdmissible.hodgeInner_decHodgeLaplacian_zero_self_nonneg α
  | succ m =>
    rw [hvol.hodgeInner_decHodgeLaplacian_succ_eq]
    exact add_nonneg (hvol.isAdmissible.hodgeInner_self_nonneg (m + 2) _)
      (hvol.isAdmissible.hodgeInner_self_nonneg m _)

end Adjointness

/-! ### 5. Symmetric edge conductance, vertex-order-invariant scalar stencil, and spectrum -/

section EdgeConductance

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Unoriented `1`-cell `{v, w}` associated to an adjacency `hadj : K.oneSkeleton.Adj v w`,
constructed without `DecidableEq ι` or `LinearOrder ι` via `Finset.cons`. -/
def edgeCellOfAdj {v w : ι} (hadj : K.oneSkeleton.Adj v w) : K.RealizationCell 1 :=
  ⟨⟨Finset.cons v {w} (Finset.notMem_singleton.mpr hadj.1), by
      obtain ⟨hne, τ, hτ, hset⟩ := hadj
      have hcoe : ((Finset.cons v {w} (Finset.notMem_singleton.mpr hne) : Finset ι) : Set ι) =
          (τ : Set ι) := by
        simp [hset]
      rw [Finset.coe_inj.mp hcoe]
      exact K.mem_toPreAbstractSimplicialComplex.mp hτ⟩,
    rfl⟩

/-- Definitional underlying set of `edgeCellOfAdj hadj`. -/
@[simp]
theorem coe_edgeCellOfAdj {v w : ι} (hadj : K.oneSkeleton.Adj v w) :
    ((edgeCellOfAdj hadj).1.1 : Set ι) = {v, w} := by
  simp [edgeCellOfAdj]

/-- Reversing the adjacency direction produces the same unoriented `1`-cell `edgeCellOfAdj`. -/
theorem edgeCellOfAdj_symm {v w : ι} (hadj : K.oneSkeleton.Adj v w) :
    edgeCellOfAdj hadj.symm = edgeCellOfAdj hadj := by
  refine RealizationCell.ext (Finset.coe_inj.mp ?_)
  rw [coe_edgeCellOfAdj, coe_edgeCellOfAdj, Set.pair_comm]

/-- Unoriented symmetric edge conductance `w_{vw} = |⋆e| / |e|` for `{v, w} ∈ K_1`, and `0` when
`v` and `w` are not adjacent in `K.oneSkeleton`. -/
noncomputable def edgeConductance (vol : HodgeVolumes K) (v w : ι) : ℝ :=
  @dite ℝ (K.oneSkeleton.Adj v w) (Classical.propDecidable _)
    (fun hadj ↦ vol.hodgeRatio 1 (edgeCellOfAdj hadj))
    (fun _ ↦ 0)

/-- Definitional equation for `HodgeVolumes.edgeConductance`. -/
theorem edgeConductance_def (vol : HodgeVolumes K) (v w : ι) :
    vol.edgeConductance v w =
      @dite ℝ (K.oneSkeleton.Adj v w) (Classical.propDecidable _)
        (fun hadj ↦ vol.hodgeRatio 1 (edgeCellOfAdj hadj))
        (fun _ ↦ 0) := by rfl

/-- On an edge `hadj : K.oneSkeleton.Adj v w`, `vol.edgeConductance v w` equals the Hodge ratio of
`edgeCellOfAdj hadj`. -/
theorem edgeConductance_of_adj (vol : HodgeVolumes K) {v w : ι} (hadj : K.oneSkeleton.Adj v w) :
    vol.edgeConductance v w = vol.hodgeRatio 1 (edgeCellOfAdj hadj) := by
  rw [edgeConductance_def]
  split_ifs
  rfl

/-- When `v` and `w` are not adjacent in `K.oneSkeleton`, `vol.edgeConductance v w = 0`. -/
theorem edgeConductance_eq_zero_of_not_adj (vol : HodgeVolumes K) {v w : ι}
    (h : ¬ K.oneSkeleton.Adj v w) : vol.edgeConductance v w = 0 := by
  rw [edgeConductance_def]
  split_ifs
  rfl

/-- Diagonal edge conductances vanish: `vol.edgeConductance v v = 0`. -/
@[simp, grind =]
theorem edgeConductance_self (vol : HodgeVolumes K) (v : ι) : vol.edgeConductance v v = 0 :=
  vol.edgeConductance_eq_zero_of_not_adj (K.oneSkeleton.loopless.irrefl v)

/-- Symmetry of unoriented edge conductances:
`vol.edgeConductance v w = vol.edgeConductance w v`. -/
theorem edgeConductance_comm (vol : HodgeVolumes K) (v w : ι) :
    vol.edgeConductance v w = vol.edgeConductance w v := by
  by_cases hadj : K.oneSkeleton.Adj v w
  · rw [vol.edgeConductance_of_adj hadj, vol.edgeConductance_of_adj hadj.symm, edgeCellOfAdj_symm]
  · have hadj' : ¬ K.oneSkeleton.Adj w v := fun h ↦ hadj h.symm
    rw [vol.edgeConductance_eq_zero_of_not_adj hadj, vol.edgeConductance_eq_zero_of_not_adj hadj']

/-- Under `vol.IsAdmissible`, all edge conductances `vol.edgeConductance v w` are nonnegative. -/
theorem IsAdmissible.edgeConductance_nonneg {vol : HodgeVolumes K} (hvol : vol.IsAdmissible)
    (v w : ι) : 0 ≤ vol.edgeConductance v w := by
  by_cases hadj : K.oneSkeleton.Adj v w
  · rw [vol.edgeConductance_of_adj hadj]
    exact hvol.hodgeRatio_nonneg 1 (edgeCellOfAdj hadj)
  · rw [vol.edgeConductance_eq_zero_of_not_adj hadj]

/-- Under `vol.IsPositive`, every adjacent pair `K.oneSkeleton.Adj v w` has strictly positive edge
conductance. -/
theorem IsPositive.edgeConductance_pos_of_adj {vol : HodgeVolumes K} (hvol : vol.IsPositive)
    {v w : ι} (hadj : K.oneSkeleton.Adj v w) : 0 < vol.edgeConductance v w := by
  rw [vol.edgeConductance_of_adj hadj]
  exact hvol.hodgeRatio_pos 1 (edgeCellOfAdj hadj)

end EdgeConductance

section OrderedOneCellConductance

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

private theorem coe_oneCell_eq_pair (e : K.RealizationCell 1) :
    (e.1.1 : Set ι) = {e.vertexEmbedding 0, e.vertexEmbedding 1} := by
  rw [← e.image_vertexEmbedding]
  ext x
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

private theorem oneSkeleton_adj_oneCell (e : K.RealizationCell 1) :
    K.oneSkeleton.Adj (e.vertexEmbedding 0) (e.vertexEmbedding 1) :=
  ⟨(e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne,
    e.1.1, e.1.2, coe_oneCell_eq_pair e⟩

private theorem edgeCellOfAdj_oneCell (e : K.RealizationCell 1) :
    edgeCellOfAdj (oneSkeleton_adj_oneCell e) = e := by
  refine RealizationCell.ext (Finset.coe_inj.mp ?_)
  rw [coe_edgeCellOfAdj, coe_oneCell_eq_pair]

/-- On an oriented `1`-cell `e`, the unoriented edge conductance between its two endpoints equals
`vol.hodgeRatio 1 e`. -/
theorem edgeConductance_vertexEmbedding (vol : HodgeVolumes K) (e : K.RealizationCell 1) :
    vol.edgeConductance (e.vertexEmbedding 0) (e.vertexEmbedding 1) = vol.hodgeRatio 1 e := by
  rw [vol.edgeConductance_of_adj (oneSkeleton_adj_oneCell e), edgeCellOfAdj_oneCell]

end OrderedOneCellConductance

section ScalarStencilAndSpectrum

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι}

/-- Vertex-order-invariant graph-Laplacian stencil for `vol.decScalarLaplacian`: whenever all
`0`-cells have unit primal volume `|v| = 1`,
`(Δ_{\mathrm{DEC}} u)(v) = |⋆v|⁻¹ ∑_w w_{vw}(u_w - u_v)`, showing that `decScalarLaplacian` is
completely independent of the vertex `LinearOrder` used to orient `1`-simplices. -/
theorem decScalarLaplacian_apply (vol : HodgeVolumes K)
    (hprimal : ∀ v : ι, vol.primalVol 0 (RealizationCell.vertex K v) = 1)
    (u : ι → ℝ) (v : ι) :
    vol.decScalarLaplacian u v =
      (vol.dualVol 0 (RealizationCell.vertex K v))⁻¹ *
        ∑ w : ι, vol.edgeConductance v w * (u w - u v) := by
  classical
  rw [decScalarLaplacian_eq_neg_decHodgeLaplacian, decHodgeLaplacian_zero, LinearMap.comp_apply,
    codiff_apply, hprimal v, one_div]
  set cv : K.RealizationCell 0 := RealizationCell.vertex K v
  set ω : SimplicialCochain K ℝ 0 := vertexCochainEquiv K ℝ u
  have hneg : - ((vol.dualVol 0 cv)⁻¹ *
        ∑ e : K.RealizationCell 1,
          TauCeti.OrderedSimplicialChain.boundaryCell ℝ e cv *
            (vol.hodgeRatio 1 e * extDeriv K ℝ 0 ω e)) =
      (vol.dualVol 0 cv)⁻¹ *
        ∑ e : K.RealizationCell 1,
          - (TauCeti.OrderedSimplicialChain.boundaryCell ℝ e cv *
              (vol.hodgeRatio 1 e * extDeriv K ℝ 0 ω e)) := by
    rw [Finset.sum_neg_distrib, mul_neg]
  rw [hneg]
  congr 1
  have hlhs : ∑ e : K.RealizationCell 1,
        - (TauCeti.OrderedSimplicialChain.boundaryCell ℝ e cv *
            (vol.hodgeRatio 1 e * extDeriv K ℝ 0 ω e)) =
      ∑ e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦ v ∈ e.1.1),
        - (TauCeti.OrderedSimplicialChain.boundaryCell ℝ e cv *
            (vol.hodgeRatio 1 e * extDeriv K ℝ 0 ω e)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hnot ↦ ?_
    have hv : v ∉ e.1.1 := fun hv ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hv⟩)
    have hnsub : ¬ cv.1.1 ⊆ e.1.1 := by
      intro hle
      have hmem : v ∈ cv.1.1 := by simp [cv]
      exact hv (hle hmem)
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ e cv hnsub]
    ring
  have hrhs : ∑ w : ι, vol.edgeConductance v w * (u w - u v) =
      ∑ w ∈ Finset.univ.filter (K.oneSkeleton.Adj v),
        vol.edgeConductance v w * (u w - u v) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot ↦ ?_
    have hna : ¬ K.oneSkeleton.Adj v w :=
      fun ha ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩)
    rw [vol.edgeConductance_eq_zero_of_not_adj hna, zero_mul]
  rw [hlhs, hrhs]
  symm
  refine Finset.sum_bij (fun w hw ↦ edgeCellOfAdj (Finset.mem_filter.mp hw).2) ?_ ?_ ?_ ?_
  · intro w hw
    have _hadj := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← Finset.mem_coe, coe_edgeCellOfAdj]
    exact Set.mem_insert v {w}
  · intro w₁ hw₁ w₂ hw₂ heq
    have h₁ := (Finset.mem_filter.mp hw₁).2
    have h₂ := (Finset.mem_filter.mp hw₂).2
    have hset : ({v, w₁} : Set ι) = {v, w₂} := by
      rw [← coe_edgeCellOfAdj h₁, ← coe_edgeCellOfAdj h₂, heq]
    have hw₁_mem : w₁ ∈ ({v, w₂} : Set ι) := hset ▸ Set.mem_insert_of_mem v rfl
    rcases Set.mem_insert_iff.mp hw₁_mem with rfl | hw₁₂
    · exact absurd rfl h₁.ne
    · exact Set.mem_singleton_iff.mp hw₁₂
  · intro e he
    have hv : v ∈ (e.1.1 : Set ι) := Finset.mem_coe.mpr (Finset.mem_filter.mp he).2
    rw [coe_oneCell_eq_pair] at hv
    rcases Set.mem_insert_iff.mp hv with hv0 | hv1
    · have hadj : K.oneSkeleton.Adj v (e.vertexEmbedding 1) := hv0 ▸ oneSkeleton_adj_oneCell e
      refine ⟨e.vertexEmbedding 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      refine RealizationCell.ext (Finset.coe_inj.mp ?_)
      rw [coe_edgeCellOfAdj, coe_oneCell_eq_pair, hv0]
    · have hv1' : v = e.vertexEmbedding 1 := Set.mem_singleton_iff.mp hv1
      have hadj : K.oneSkeleton.Adj v (e.vertexEmbedding 0) :=
        hv1' ▸ (oneSkeleton_adj_oneCell e).symm
      refine ⟨e.vertexEmbedding 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      refine RealizationCell.ext (Finset.coe_inj.mp ?_)
      rw [coe_edgeCellOfAdj, coe_oneCell_eq_pair, hv1', Set.pair_comm]
  · intro w hw
    have hadj := (Finset.mem_filter.mp hw).2
    set e := edgeCellOfAdj hadj
    have he_pair : ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) = {v, w} := by
      rw [← coe_oneCell_eq_pair, coe_edgeCellOfAdj]
    have hv_mem : v ∈ ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) := by
      rw [he_pair]; exact Set.mem_insert v {w}
    have hdω : extDeriv K ℝ 0 ω e = u (e.vertexEmbedding 1) - u (e.vertexEmbedding 0) := by
      rw [extDeriv_zero_apply K]
      simp [ω]
    rcases Set.mem_insert_iff.mp hv_mem with hv0 | hv1
    · have hw_mem : w ∈ ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) := by
        rw [he_pair]; exact Set.mem_insert_of_mem v rfl
      have hw1 : w = e.vertexEmbedding 1 := by
        rcases Set.mem_insert_iff.mp hw_mem with hw0 | hw1
        · exact absurd (hv0.trans hw0.symm) hadj.ne
        · exact Set.mem_singleton_iff.mp hw1
      have hcv : cv = e.face 1 := by
        dsimp only [cv]; rw [hv0, face_one_eq_vertex]
      rw [vol.edgeConductance_of_adj hadj, hcv,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hdω]
      change vol.hodgeRatio 1 e * (u w - u v) =
        - ((-1 : ℝ) ^ (1 : ℕ) *
          (vol.hodgeRatio 1 e * (u (e.vertexEmbedding 1) - u (e.vertexEmbedding 0))))
      rw [hv0, hw1]
      ring
    · have hv1' : v = e.vertexEmbedding 1 := Set.mem_singleton_iff.mp hv1
      have hw_mem : w ∈ ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) := by
        rw [he_pair]; exact Set.mem_insert_of_mem v rfl
      have hw0 : w = e.vertexEmbedding 0 := by
        rcases Set.mem_insert_iff.mp hw_mem with hw0 | hw1'
        · exact hw0
        · exact absurd (hv1'.trans (Set.mem_singleton_iff.mp hw1').symm) hadj.ne
      have hcv : cv = e.face 0 := by
        dsimp only [cv]; rw [hv1', face_zero_eq_vertex]
      rw [vol.edgeConductance_of_adj hadj, hcv,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hdω]
      change vol.hodgeRatio 1 e * (u w - u v) =
        - ((-1 : ℝ) ^ (0 : ℕ) *
          (vol.hodgeRatio 1 e * (u (e.vertexEmbedding 1) - u (e.vertexEmbedding 0))))
      rw [hv1', hw0]
      ring

/-- Dual-cell mass conservation `∑_v |⋆v| (Δ_{\mathrm{DEC}} u)(v) = 0` when all `0`-cells have unit
primal volume and strictly positive dual cell volume. -/
theorem sum_dualVol_mul_decScalarLaplacian (vol : HodgeVolumes K)
    (hprimal : ∀ v : ι, vol.primalVol 0 (RealizationCell.vertex K v) = 1)
    (hdual : ∀ v : ι, 0 < vol.dualVol 0 (RealizationCell.vertex K v))
    (u : ι → ℝ) :
    ∑ v : ι, vol.dualVol 0 (RealizationCell.vertex K v) * vol.decScalarLaplacian u v = 0 := by
  have hterm : ∀ v : ι,
      vol.dualVol 0 (RealizationCell.vertex K v) * vol.decScalarLaplacian u v =
        ∑ w : ι, vol.edgeConductance v w * (u w - u v) := fun v ↦ by
    rw [vol.decScalarLaplacian_apply hprimal u v,
      mul_inv_cancel_left₀ (hdual v).ne']
  simp_rw [hterm]
  set S : ℝ := ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (u w - u v)
  have hswap : S = - S := by
    calc S = ∑ w : ι, ∑ v : ι, vol.edgeConductance v w * (u w - u v) := Finset.sum_comm
      _ = ∑ v : ι, ∑ w : ι, vol.edgeConductance w v * (u v - u w) := rfl
      _ = ∑ v : ι, ∑ w : ι, - (vol.edgeConductance v w * (u w - u v)) := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [vol.edgeConductance_comm w v]
          ring
      _ = - S := by simp [S, Finset.sum_neg_distrib]
  linarith

/-- Discrete Dirichlet energy identity `∑_v |⋆v| u_v (- Δ_{\mathrm{DEC}} u)_v =
(1 / 2) ∑_{v, w} w_{vw} (u_w - u_v)^2` when all `0`-cells have unit primal volume and strictly
positive dual cell volume. -/
theorem sum_dualVol_mul_neg_decScalarLaplacian (vol : HodgeVolumes K)
    (hprimal : ∀ v : ι, vol.primalVol 0 (RealizationCell.vertex K v) = 1)
    (hdual : ∀ v : ι, 0 < vol.dualVol 0 (RealizationCell.vertex K v))
    (u : ι → ℝ) :
    ∑ v : ι, vol.dualVol 0 (RealizationCell.vertex K v) * u v * (- vol.decScalarLaplacian u v) =
      (1 / 2) * ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (u w - u v) ^ 2 := by
  have hterm : ∀ v : ι,
      vol.dualVol 0 (RealizationCell.vertex K v) * u v * (- vol.decScalarLaplacian u v) =
        ∑ w : ι, vol.edgeConductance v w * (- u v * (u w - u v)) := fun v ↦ by
    have hd : vol.dualVol 0 (RealizationCell.vertex K v) * vol.decScalarLaplacian u v =
        ∑ w : ι, vol.edgeConductance v w * (u w - u v) := by
      rw [vol.decScalarLaplacian_apply hprimal u v, mul_inv_cancel_left₀ (hdual v).ne']
    calc vol.dualVol 0 (RealizationCell.vertex K v) * u v * (- vol.decScalarLaplacian u v)
        = (- u v) * (vol.dualVol 0 (RealizationCell.vertex K v) * vol.decScalarLaplacian u v) := by
          ring
      _ = (- u v) * ∑ w : ι, vol.edgeConductance v w * (u w - u v) := by rw [hd]
      _ = ∑ w : ι, vol.edgeConductance v w * (- u v * (u w - u v)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          ring
  simp_rw [hterm]
  set E : ℝ := ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (- u v * (u w - u v))
  have hE2 : E = ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (u w * (u w - u v)) := by
    calc E = ∑ w : ι, ∑ v : ι, vol.edgeConductance v w * (- u v * (u w - u v)) := Finset.sum_comm
      _ = ∑ v : ι, ∑ w : ι, vol.edgeConductance w v * (- u w * (u v - u w)) := rfl
      _ = ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (u w * (u w - u v)) := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [vol.edgeConductance_comm w v]
          ring
  have hsum : E + E = ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (u w - u v) ^ 2 := by
    conv_lhs => rhs; rw [hE2]
    simp only [E, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  linarith

/-- Every constant vertex function lies in the kernel of `vol.decScalarLaplacian`. -/
theorem decScalarLaplacian_const (vol : HodgeVolumes K) (C : ℝ) :
    vol.decScalarLaplacian (fun _ ↦ C) = 0 := by
  ext v
  simp [decScalarLaplacian_eq_neg_decHodgeLaplacian]

/-- On a connected `1`-skeleton with unit vertex primal volumes, positive dual vertex volumes, and
strictly positive conductances on all `1`-skeleton edges, `vol.decScalarLaplacian u = 0` holds if
and only if `u` is constant. -/
theorem decScalarLaplacian_eq_zero_iff_const (vol : HodgeVolumes K)
    (hprimal : ∀ v : ι, vol.primalVol 0 (RealizationCell.vertex K v) = 1)
    (hdual : ∀ v : ι, 0 < vol.dualVol 0 (RealizationCell.vertex K v))
    (hcond : ∀ v w : ι, K.oneSkeleton.Adj v w → 0 < vol.edgeConductance v w)
    (hconn : K.oneSkeleton.Connected) (u : ι → ℝ) :
    vol.decScalarLaplacian u = 0 ↔ ∃ C : ℝ, u = fun _ ↦ C := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hw_nonneg : ∀ v w : ι, 0 ≤ vol.edgeConductance v w := fun v w ↦ by
      by_cases hadj : K.oneSkeleton.Adj v w
      · exact (hcond v w hadj).le
      · rw [vol.edgeConductance_eq_zero_of_not_adj hadj]
    have henergy := vol.sum_dualVol_mul_neg_decScalarLaplacian hprimal hdual u
    rw [hu] at henergy
    simp only [Pi.zero_apply, neg_zero, mul_zero, Finset.sum_const_zero] at henergy
    have hsq_zero : ∑ v : ι, ∑ w : ι, vol.edgeConductance v w * (u w - u v) ^ 2 = 0 := by
      linarith
    have hterm_nonneg : ∀ v w : ι, 0 ≤ vol.edgeConductance v w * (u w - u v) ^ 2 :=
      fun v w ↦ mul_nonneg (hw_nonneg v w) (sq_nonneg _)
    have hall_v := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      Finset.sum_nonneg fun w _ ↦ hterm_nonneg v w).mp hsq_zero
    have hadj_eq : ∀ {x y : ι}, K.oneSkeleton.Adj x y → u x = u y := by
      intro x y hadj
      have hx := hall_v x (Finset.mem_univ x)
      have hxy := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm_nonneg x w).mp hx
        y (Finset.mem_univ y)
      rcases mul_eq_zero.mp hxy with hw0 | hsq0
      · exact absurd hw0 (hcond x y hadj).ne'
      · linarith [sq_eq_zero_iff.mp hsq0]
    have hwalk_eq : ∀ {x y : ι}, K.oneSkeleton.Walk x y → u x = u y := by
      intro x y p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq hadj).trans ih
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨u v₀, funext fun v ↦ ?_⟩
    obtain ⟨p⟩ := hconn v₀ v
    exact (hwalk_eq p).symm
  · rintro ⟨C, rfl⟩
    exact vol.decScalarLaplacian_const C

/-- Gershgorin / maximum-modulus spectral interval enclosure for `c ^ 2 • vol.decScalarLaplacian`:
under `vol.IsAdmissible` and unit vertex primal volumes on a nonempty finite vertex set, every
real eigenvalue `Λ` of `c ^ 2 • vol.decScalarLaplacian` satisfies
`- max_v ((2 c^2 / |⋆v|) ∑_w w_{vw}) ≤ Λ ≤ 0`. -/
theorem eigenvalue_mem_Icc_of_decScalarLaplacian [Nonempty ι] (vol : HodgeVolumes K)
    (hvol : vol.IsAdmissible)
    (hprimal : ∀ v : ι, vol.primalVol 0 (RealizationCell.vertex K v) = 1)
    {c Λ : ℝ} {u : ι → ℝ} (hu : u ≠ 0)
    (heig : c ^ 2 • vol.decScalarLaplacian u = Λ • u) :
    Λ ∈ Set.Icc
      (- Finset.univ.sup' Finset.univ_nonempty fun v ↦
        (2 * c ^ 2 / vol.dualVol 0 (RealizationCell.vertex K v)) *
          ∑ w : ι, vol.edgeConductance v w)
      0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x : ι, u x ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨vm, -, hvm_max⟩ :=
    Finset.exists_max_image Finset.univ (fun v : ι ↦ |u v|) Finset.univ_nonempty
  have hvm_pos : 0 < |u vm| :=
    lt_of_lt_of_le (abs_pos.mpr hx₀) (hvm_max x₀ (Finset.mem_univ x₀))
  set u' : ι → ℝ := if 0 ≤ u vm then u else -u
  have hu'_eig : c ^ 2 • vol.decScalarLaplacian u' = Λ • u' := by
    dsimp only [u']
    split_ifs
    · exact heig
    · rw [map_neg, smul_neg, heig, smul_neg]
  have hu'_vm : u' vm = |u vm| := by
    dsimp only [u']
    split_ifs with h
    · exact (abs_of_nonneg h).symm
    · push Not at h
      simp [abs_of_neg h]
  have hu'_pos : 0 < u' vm := hu'_vm ▸ hvm_pos
  have hu'_abs : ∀ w : ι, |u' w| ≤ u' vm := fun w ↦ by
    rw [hu'_vm]
    have habs : |u' w| = |u w| := by
      dsimp only [u']
      split_ifs <;> simp
    rw [habs]
    exact hvm_max w (Finset.mem_univ w)
  have hval := congrFun hu'_eig vm
  simp only [Pi.smul_apply, smul_eq_mul, vol.decScalarLaplacian_apply hprimal] at hval
  set dv : ℝ := vol.dualVol 0 (RealizationCell.vertex K vm)
  have hdv_pos : 0 < dv := hvol.dualVol_zero_pos (RealizationCell.vertex K vm)
  have hc_div_nonneg : 0 ≤ c ^ 2 * dv⁻¹ := mul_nonneg (sq_nonneg c) (inv_pos.mpr hdv_pos).le
  have heq : Λ * u' vm =
      (c ^ 2 * dv⁻¹) * ∑ w : ι, vol.edgeConductance vm w * (u' w - u' vm) := by
    linarith
  have hsum_nonpos : ∑ w : ι, vol.edgeConductance vm w * (u' w - u' vm) ≤ 0 := by
    refine Finset.sum_nonpos fun w _ ↦ ?_
    have hw_le : u' w ≤ u' vm := (abs_le.mp (hu'_abs w)).2
    exact mul_nonpos_of_nonneg_of_nonpos (hvol.edgeConductance_nonneg vm w) (by linarith)
  have hΛ_nonpos : Λ ≤ 0 := by
    have hprod : Λ * u' vm ≤ 0 := by
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos hc_div_nonneg hsum_nonpos
    exact nonpos_of_mul_nonpos_left hprod hu'_pos
  have hsum_ge :
      (-2 * u' vm) * ∑ w : ι, vol.edgeConductance vm w ≤
        ∑ w : ι, vol.edgeConductance vm w * (u' w - u' vm) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hw_ge : - u' vm ≤ u' w := (abs_le.mp (hu'_abs w)).1
    have _hdiff : -2 * u' vm ≤ u' w - u' vm := by linarith
    have hc_nonneg := hvol.edgeConductance_nonneg vm w
    nlinarith
  have hprod_ge :
      - ((2 * c ^ 2 / dv) * ∑ w : ι, vol.edgeConductance vm w) * u' vm ≤ Λ * u' vm := by
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hc_div_nonneg
    have hring : (c ^ 2 * dv⁻¹) * ((-2 * u' vm) * ∑ w : ι, vol.edgeConductance vm w) =
        - ((2 * c ^ 2 / dv) * ∑ w : ι, vol.edgeConductance vm w) * u' vm := by
      rw [div_eq_mul_inv]
      ring
    linarith
  have hΛ_ge_vm : - ((2 * c ^ 2 / dv) * ∑ w : ι, vol.edgeConductance vm w) ≤ Λ :=
    le_of_mul_le_mul_right hprod_ge hu'_pos
  have hle_sup : (2 * c ^ 2 / dv) * ∑ w : ι, vol.edgeConductance vm w ≤
      Finset.univ.sup' Finset.univ_nonempty fun v ↦
        (2 * c ^ 2 / vol.dualVol 0 (RealizationCell.vertex K v)) *
          ∑ w : ι, vol.edgeConductance v w :=
    Finset.le_sup'
      (fun v ↦ (2 * c ^ 2 / vol.dualVol 0 (RealizationCell.vertex K v)) *
        ∑ w : ι, vol.edgeConductance v w)
      (Finset.mem_univ vm)
  exact ⟨(neg_le_neg hle_sup).trans hΛ_ge_vm, hΛ_nonpos⟩

end ScalarStencilAndSpectrum

/-! ### 6. Concrete positive and negative benchmark witnesses on `Fin 3` -/

section FinThreeHodgeWitnesses

private theorem edgeConductance_eq_ite_of_one
    {vol : HodgeVolumes (⊤ : AbstractSimplicialComplex (Fin 3))}
    (h1 : ∀ e : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 1, vol.hodgeRatio 1 e = 1)
    (x y : Fin 3) :
    vol.edgeConductance x y = if x ≠ y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hadj : (⊤ : AbstractSimplicialComplex (Fin 3)).oneSkeleton.Adj x y := by
      rw [oneSkeleton_top]; exact hxy
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hxy hnot, vol.edgeConductance_of_adj hadj, h1]

/-- Right-triangle separation witness on `⊤ : AbstractSimplicialComplex (Fin 3)`: assigning zero
dual length to one edge and `1` elsewhere yields an admissible volume assignment that is not
strictly positive. -/
theorem exists_isAdmissible_and_not_isPositive_top_fin_three :
    ∃ vol : HodgeVolumes (⊤ : AbstractSimplicialComplex (Fin 3)),
      vol.IsAdmissible ∧ ¬ vol.IsPositive := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have hadj : K.oneSkeleton.Adj 0 2 := by rw [oneSkeleton_top]; decide
  let e₀₂ : K.RealizationCell 1 := edgeCellOfAdj hadj
  classical
  refine ⟨{ primalVol := fun _ _ ↦ 1
            dualVol := fun k σ ↦ if k = 1 ∧ σ.1.1 = e₀₂.1.1 then 0 else 1 },
    ⟨fun _ _ ↦ zero_lt_one, fun _ ↦ by simp, fun k σ ↦ by dsimp only; split_ifs <;> norm_num⟩,
    fun hpos ↦ ?_⟩
  have h := (hpos 1 e₀₂).2
  simp at h

/-- Under unit Hodge volumes on `⊤ : AbstractSimplicialComplex (Fin 3)`, the scalar DEC Laplacian
acts by `(Δ_{\mathrm{DEC}} u)(v) = (u 0 + u 1 + u 2) - 3 * u v`. -/
theorem unit_decScalarLaplacian_top_fin_three_apply (u : Fin 3 → ℝ) (v : Fin 3) :
    (HodgeVolumes.unit (⊤ : AbstractSimplicialComplex (Fin 3))).decScalarLaplacian u v =
      (u 0 + u 1 + u 2) - 3 * u v := by
  let vol := HodgeVolumes.unit (⊤ : AbstractSimplicialComplex (Fin 3))
  have hcond := edgeConductance_eq_ite_of_one (vol := vol) (fun _ ↦ by simp [vol])
  rw [vol.decScalarLaplacian_apply (fun _ ↦ rfl) u v]
  simp only [vol, unit_dualVol, inv_one, one_mul, Fin.sum_univ_three, hcond]
  match v with
  | 0 => norm_num; ring
  | 1 => norm_num; ring
  | 2 => norm_num; ring

/-- Benchmark spectrum witness on `⊤ : AbstractSimplicialComplex (Fin 3)` with unit Hodge volumes:
both `0` (on `![1, 1, 1]`) and `-3` (on `![1, -1, 0]`) are eigenvalues of `decScalarLaplacian`. -/
theorem eigenvalues_zero_and_neg_three_unit_top_fin_three :
    (∃ u : Fin 3 → ℝ, u ≠ 0 ∧
      (HodgeVolumes.unit (⊤ : AbstractSimplicialComplex (Fin 3))).decScalarLaplacian u =
        (0 : ℝ) • u) ∧
    (∃ u : Fin 3 → ℝ, u ≠ 0 ∧
      (HodgeVolumes.unit (⊤ : AbstractSimplicialComplex (Fin 3))).decScalarLaplacian u =
        (-3 : ℝ) • u) := by
  refine ⟨⟨fun _ ↦ 1, fun h ↦ by have h0 := congrFun h 0; norm_num at h0, ?_⟩,
    ⟨![1, -1, 0], fun h ↦ by have h0 := congrFun h 0; norm_num at h0, ?_⟩⟩
  · rw [(HodgeVolumes.unit (⊤ : AbstractSimplicialComplex (Fin 3))).decScalarLaplacian_const 1,
      zero_smul]
  · ext v
    rw [unit_decScalarLaplacian_top_fin_three_apply]
    fin_cases v <;> norm_num

/-- Non-unit dual-volume separation witness on `⊤ : AbstractSimplicialComplex (Fin 3)`: when
`dualVol 0 = 2 ≠ 1` while `primalVol = 1` and `dualVol 1 = 1`, the unscaled stiffness operator
`± d_0^{\mathsf{T}} ⋆_1 d_0` differs from `vol.decHodgeLaplacian 0` (which includes `⋆_0⁻¹`). -/
theorem exists_stiffness_ne_decHodgeLaplacian_top_fin_three :
    ∃ vol : HodgeVolumes (⊤ : AbstractSimplicialComplex (Fin 3)),
      vol.IsPositive ∧
      (∀ v : Fin 3, vol.dualVol 0 (RealizationCell.vertex ⊤ v) ≠ 1) ∧
      - (extDerivTranspose (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 0).comp
          ((vol.hodgeStar 1).comp (extDeriv (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 0)) ≠
        vol.decHodgeLaplacian 0 ∧
      (extDerivTranspose (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 0).comp
          ((vol.hodgeStar 1).comp (extDeriv (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 0)) ≠
        vol.decHodgeLaplacian 0 := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let vol : HodgeVolumes K :=
    { primalVol := fun _ _ ↦ 1, dualVol := fun k _ ↦ if k = 0 then 2 else 1 }
  have hpos : vol.IsPositive := fun k _ ↦
    ⟨zero_lt_one, by dsimp only [vol]; split_ifs <;> norm_num⟩
  let u : Fin 3 → ℝ := ![1, -1, 0]
  let ω : SimplicialCochain K ℝ 0 := vertexCochainEquiv K ℝ u
  let c₀ : K.RealizationCell 0 := RealizationCell.vertex K 0
  have hcond := edgeConductance_eq_ite_of_one (vol := vol) (fun _ ↦ by simp [vol])
  have hsc : vol.decScalarLaplacian u 0 = - (3 / 2) := by
    rw [vol.decScalarLaplacian_apply (fun _ ↦ rfl) u 0]
    have hd : vol.dualVol 0 (RealizationCell.vertex K 0) = 2 := rfl
    have hu0 : u 0 = 1 := rfl
    have hu1 : u 1 = -1 := rfl
    have hu2 : u 2 = 0 := rfl
    rw [hd, Fin.sum_univ_three, hcond 0 0, hcond 0 1, hcond 0 2, hu0, hu1, hu2]
    norm_num
  have hdec : vol.decHodgeLaplacian 0 ω c₀ = 3 / 2 := by
    have hneg := vol.decScalarLaplacian_eq_neg_decHodgeLaplacian u 0
    change vol.decScalarLaplacian u 0 = - vol.decHodgeLaplacian 0 ω c₀ at hneg
    linarith
  have hstiff : ((extDerivTranspose K ℝ 0).comp
      ((vol.hodgeStar 1).comp (extDeriv K ℝ 0))) ω c₀ = 3 := by
    have hrel : vol.decHodgeLaplacian 0 ω c₀ =
        (1 / 2 : ℝ) * ((extDerivTranspose K ℝ 0).comp
          ((vol.hodgeStar 1).comp (extDeriv K ℝ 0))) ω c₀ := by
      have hd : vol.primalVol 0 c₀ / vol.dualVol 0 c₀ = 1 / 2 := by
        change (1 : ℝ) / 2 = 1 / 2; rfl
      exact congrArg (· * ((extDerivTranspose K ℝ 0).comp
        ((vol.hodgeStar 1).comp (extDeriv K ℝ 0))) ω c₀) hd
    linarith
  refine ⟨vol, hpos, fun _ ↦ by simp [vol], fun hneg ↦ ?_, fun hplus ↦ ?_⟩
  · have h := congrFun (DFunLike.congr_fun hneg ω) c₀
    rw [LinearMap.neg_apply, Pi.neg_apply, hstiff, hdec] at h
    norm_num at h
  · have h := congrFun (DFunLike.congr_fun hplus ω) c₀
    rw [hstiff, hdec] at h
    norm_num at h

end FinThreeHodgeWitnesses

end HodgeVolumes

section FinThreeCochainWitnesses

/-- The `2`-simplex `⊤ : AbstractSimplicialComplex (Fin 3)` has a nonempty `2`-cell type, witnessing
that `extDeriv_comp_extDeriv` in degree `0` is non-vacuous on `Fin 3`. -/
theorem nonempty_realizationCell_two_top_fin_three :
    Nonempty ((⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2) :=
  ⟨⟨⟨Finset.univ, Finset.univ_nonempty⟩, by decide⟩⟩

/-- Concrete cochain-complex check `(d_1 ∘ d_0) = 0` on `⊤ : AbstractSimplicialComplex (Fin 3)`,
while `d_0 ≠ 0`. -/
theorem extDeriv_comp_extDeriv_zero_and_extDeriv_ne_zero_top_fin_three :
    (extDeriv (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 1).comp
        (extDeriv (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 0) = 0 ∧
      extDeriv (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 0 ≠ 0 := by
  refine ⟨extDeriv_comp_extDeriv (⊤ : AbstractSimplicialComplex (Fin 3)) ℝ 0, fun h0 ↦ ?_⟩
  have hdec := HodgeVolumes.unit_decScalarLaplacian_top_fin_three_apply ![1, -1, 0] 0
  have hz : (HodgeVolumes.unit (⊤ : AbstractSimplicialComplex (Fin 3))).decScalarLaplacian
      ![1, -1, 0] 0 = 0 := by
    rw [HodgeVolumes.decScalarLaplacian_eq_neg_decHodgeLaplacian,
      HodgeVolumes.decHodgeLaplacian_zero, LinearMap.comp_apply, h0, LinearMap.zero_apply, map_zero,
      Pi.zero_apply, neg_zero]
  rw [hz] at hdec
  norm_num at hdec

end FinThreeCochainWitnesses

end PaperLib.AbstractSimplicialComplex
