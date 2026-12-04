module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyPoints
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
public import TauCeti.LinearAlgebra.RootSystem.Height
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Coweight Embedding, Finite Weyl Action, Longest Involution, and Cocharacter Duality

Connects the integral cocharacter lattice `Fin t.rank → ℤ` of a `ChevalleyDatum D` to the
rational root system `P = t.rationalRootSystem ht`, and establishes integer-matrix and Pontryagin
duality properties of the weight and coroot lattices:

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.weightBasisMatrix`,
  `TauCeti.DynkinType.ChevalleyDatum.coweightEmbed`,
  `TauCeti.DynkinType.ChevalleyDatum.simpleCorootCoord`,
  `TauCeti.DynkinType.ChevalleyDatum.simpleReflCoweight`: rational weight-basis matrix,
  cocharacter embedding into `Fin t.rank → ℚ`, simple coroot coordinates, and simple reflections.
* `TauCeti.DynkinType.ChevalleyDatum.ratWeylCoweightHom`,
  `TauCeti.DynkinType.ChevalleyDatum.scToRatWeylEquiv`,
  `TauCeti.DynkinType.ChevalleyDatum.weylActCoweight`: finite Weyl group isomorphism between
  integral and rational root data and its induced action on `Fin t.rank → ℤ`.
* `TauCeti.DynkinType.ChevalleyDatum.longestWeylInvolution`,
  `TauCeti.DynkinType.ChevalleyDatum.posRootFinset`,
  `TauCeti.DynkinType.ChevalleyDatum.twoRhoRat`: longest Weyl involution, positive root set,
  and rational sum of positive roots `2ρ`.
* `AlgebraicGeometry.Parahoric.weightBasisMatrix`, `AlgebraicGeometry.Parahoric.cocharRat`:
  integral weight-basis matrix (transpose of `D.weightBasisMatrix` over `ℤ`) and the `ℤ`-linear
  rational cocharacter embedding.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.weylRep_conj_cocharacter`: conjugation of torus cocharacters
  by `D.weylRep A w` via `D.weylActCoweight`.
* `TauCeti.DynkinType.ChevalleyDatum.longestWeylInvolution_dominant_iff`,
  `TauCeti.DynkinType.ChevalleyDatum.longestWeylInvolution_posCorootCone_iff`,
  `TauCeti.DynkinType.ChevalleyDatum.twoRhoRat_dotProduct_simpleCoroot`,
  `TauCeti.DynkinType.ChevalleyDatum.finite_antiDominant_upperInterval`: dominance-flip and
  order-reversal properties of `w₀`, `⟨2ρ, α_i∨⟩ = 2`, and finiteness of anti-dominant upper
  dominance intervals.
* `AlgebraicGeometry.Parahoric.range_transpose_weightBasisMatrix_eq_weightLattice`,
  `AlgebraicGeometry.Parahoric.weightBasisMatrix_det_ne_zero`,
  `AlgebraicGeometry.Parahoric.cocharRat_mem_coweightLattice`,
  `AlgebraicGeometry.Parahoric.cocharRat_mem_corootSpan_iff`: identification of `D.weightLattice`
  and `P.corootSpan ℤ` via `weightBasisMatrix D` and `cocharRat D`.
* `AlgebraicGeometry.Parahoric.nonempty_coker_transpose_equiv`,
  `AlgebraicGeometry.Parahoric.nontrivial_coker_two_mul_one`: Pontryagin duality equivalence
  between `coker B` and `coker Bᵀ` for nonsingular integer matrices `B`, with a concrete witness.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras: Chapters 4--6*, Springer, 2002
  (DOI: `10.1007/978-3-540-89394-3`).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972
  (DOI: `10.1007/978-1-4612-6398-2`).
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS, 2007
  (DOI: `10.1090/surv/107`).
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser, 1998
  (DOI: `10.1007/978-0-8176-4840-4`).
-/

public section

open scoped Pointwise
open TauCeti

namespace TauCeti.DynkinType.ChevalleyDatum

universe u v

/-! ### Part 1: Coweight Embedding and Finite Weyl Action -/

section CoweightEmbedding

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The `r × r` rational matrix whose `j`-th column is `D.weightLatticeBasis j`. -/
noncomputable def weightBasisMatrix : Matrix (Fin t.rank) (Fin t.rank) ℚ :=
  Matrix.of fun i j => ((D.weightLatticeBasis j : Fin t.rank → ℤ) i : ℚ)

@[simp]
theorem weightBasisMatrix_apply (i j : Fin t.rank) :
    D.weightBasisMatrix i j = ((D.weightLatticeBasis j : Fin t.rank → ℤ) i : ℚ) := (rfl)

theorem weightBasisMatrix_mulVec_coordinateRoot (γ : Fin t.numRoots) :
    D.weightBasisMatrix.mulVec (fun j => (D.coordinateRoot γ j : ℚ)) =
      (t.rationalRootSystem ht).root γ := by
  ext i
  have h := congrFun (D.sum_coordinateRoot_smul γ) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have hq : (∑ j : Fin t.rank, (D.coordinateRoot γ j : ℚ) *
      ((D.weightLatticeBasis j : Fin t.rank → ℤ) i : ℚ)) =
      ((t.simplyConnectedRootDatum ht).root γ i : ℚ) := by
    exact_mod_cast h
  simp only [Matrix.mulVec, dotProduct, weightBasisMatrix_apply, t.root_rationalRootSystem ht]
  rw [← hq]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem isUnit_det_weightBasisMatrix : IsUnit D.weightBasisMatrix.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hsurj : Function.Surjective D.weightBasisMatrix.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← t.span_range_root_rationalRootSystem_eq_top ht,
      Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    exact ⟨fun j => (D.coordinateRoot γ j : ℚ), D.weightBasisMatrix_mulVec_coordinateRoot γ⟩
  have hbij : Function.Bijective D.weightBasisMatrix.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : (Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ) := LinearEquiv.ofBijective _ hbij
  let B : Matrix (Fin t.rank) (Fin t.rank) ℚ := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have hB : ∀ x, B.mulVec x = e.symm x := fun x => by
    have hx : x = ∑ j : Fin t.rank, x j • Pi.single j 1 := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext i
    simp [B, Matrix.mulVec, dotProduct, mul_comm]
  have hmul_eq : ∀ M₁ M₂ : Matrix (Fin t.rank) (Fin t.rank) ℚ,
      (∀ x, M₁.mulVec x = M₂.mulVec x) → M₁ = M₂ := fun M₁ M₂ h => by
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  refine ⟨⟨D.weightBasisMatrix, B, ?_, ?_⟩, rfl⟩
  · refine hmul_eq _ _ fun x => ?_
    rw [← Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
    exact e.apply_symm_apply x
  · refine hmul_eq _ _ fun x => ?_
    rw [← Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
    exact e.symm_apply_apply x

theorem isUnit_det_weightBasisMatrix_transpose : IsUnit D.weightBasisMatrix.transpose.det := by
  rw [Matrix.det_transpose]
  exact D.isUnit_det_weightBasisMatrix

/-- Canonical embedding `X_*(T) = (Fin t.rank → ℤ) →+ (Fin t.rank → ℚ)` into the rational
coweight space of `t.rationalRootSystem ht`, given by `(Mᵀ)⁻¹`. -/
noncomputable def coweightEmbed : (Fin t.rank → ℤ) →+ (Fin t.rank → ℚ) where
  toFun μ := D.weightBasisMatrix.transpose⁻¹.mulVec fun j => (μ j : ℚ)
  map_zero' := by
    have h : (fun j : Fin t.rank => ((0 : Fin t.rank → ℤ) j : ℚ)) = 0 := by ext j; simp
    rw [h, Matrix.mulVec_zero]
  map_add' μ ν := by
    have h : (fun j => ((μ + ν) j : ℚ)) = (fun j => (μ j : ℚ)) + (fun j => (ν j : ℚ)) := by
      ext j; simp
    rw [h, Matrix.mulVec_add]

theorem weightBasisMatrix_transpose_mulVec_coweightEmbed (μ : Fin t.rank → ℤ) :
    D.weightBasisMatrix.transpose.mulVec (D.coweightEmbed μ) = fun j => (μ j : ℚ) := by
  change D.weightBasisMatrix.transpose.mulVec
    (D.weightBasisMatrix.transpose⁻¹.mulVec fun j => (μ j : ℚ)) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ D.isUnit_det_weightBasisMatrix_transpose,
    Matrix.one_mulVec]

theorem coweightEmbed_injective : Function.Injective D.coweightEmbed := by
  intro μ ν h
  have hm := congrArg D.weightBasisMatrix.transpose.mulVec h
  rw [D.weightBasisMatrix_transpose_mulVec_coweightEmbed,
    D.weightBasisMatrix_transpose_mulVec_coweightEmbed] at hm
  ext j
  exact_mod_cast congrFun hm j

theorem root'_coweightEmbed (γ : Fin t.numRoots) (μ : Fin t.rank → ℤ) :
    (t.rationalRootSystem ht).root' γ (D.coweightEmbed μ) =
      ((D.coordinateRoot γ ⬝ᵥ μ : ℤ) : ℚ) := by
  change (t.rationalRootSystem ht).toLinearMap ((t.rationalRootSystem ht).root γ)
    (D.coweightEmbed μ) = _
  rw [t.toLinearMap_rationalRootSystem ht, ← D.weightBasisMatrix_mulVec_coordinateRoot γ,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    D.weightBasisMatrix_transpose_mulVec_coweightEmbed, dotProduct_comm]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]

/-- The `i`-th simple coroot of `D` in the coordinate basis of `Fin t.rank → ℤ`. -/
noncomputable def simpleCorootCoord (i : Fin t.rank) : Fin t.rank → ℤ :=
  fun j => (D.weightLatticeBasis j : Fin t.rank → ℤ) i

@[simp]
theorem simpleCorootCoord_apply (i j : Fin t.rank) :
    D.simpleCorootCoord i j = (D.weightLatticeBasis j : Fin t.rank → ℤ) i := (rfl)

@[simp]
theorem coordinateRoot_dotProduct_simpleCorootCoord (γ : Fin t.numRoots) (i : Fin t.rank) :
    D.coordinateRoot γ ⬝ᵥ D.simpleCorootCoord i =
      (t.simplyConnectedRootDatum ht).root γ i := by
  have h := congrFun (D.sum_coordinateRoot_smul γ) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa [dotProduct, simpleCorootCoord] using h

@[simp]
theorem coweightEmbed_simpleCorootCoord (i : Fin t.rank) :
    D.coweightEmbed (D.simpleCorootCoord i) =
      (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) := by
  let P := t.rationalRootSystem ht
  have hspan := t.span_range_root_rationalRootSystem_eq_top ht
  have heq : ∀ γ : Fin t.numRoots,
      P.root γ ⬝ᵥ D.coweightEmbed (D.simpleCorootCoord i) =
        P.root γ ⬝ᵥ P.coroot (t.simpleIndex ht i) := by
    intro γ
    have h1 : P.root γ ⬝ᵥ D.coweightEmbed (D.simpleCorootCoord i) =
        P.root' γ (D.coweightEmbed (D.simpleCorootCoord i)) := by
      change P.root γ ⬝ᵥ _ = P.toLinearMap (P.root γ) _
      rw [t.toLinearMap_rationalRootSystem ht]
    rw [h1, D.root'_coweightEmbed, D.coordinateRoot_dotProduct_simpleCorootCoord]
    have h2 : P.root γ ⬝ᵥ P.coroot (t.simpleIndex ht i) = P.pairing γ (t.simpleIndex ht i) := by
      change P.root γ ⬝ᵥ _ = P.toLinearMap (P.root γ) _
      rw [t.toLinearMap_rationalRootSystem ht]
    rw [h2, t.pairing_rationalRootSystem ht, ← RootPairing.root_coroot'_eq_pairing,
      t.coroot'_simpleIndex_apply ht]
  let φ : (Fin t.rank → ℚ) → (Fin t.rank → ℚ) →ₗ[ℚ] ℚ := fun v =>
    { toFun := fun x => x ⬝ᵥ v
      map_add' := fun x y => add_dotProduct x y v
      map_smul' := fun c x => by simp [smul_dotProduct] }
  have hlin : φ (D.coweightEmbed (D.simpleCorootCoord i)) = φ (P.coroot (t.simpleIndex ht i)) := by
    refine LinearMap.ext_on_range hspan fun γ => ?_
    exact heq γ
  ext k
  have hk := congrArg (fun f : (Fin t.rank → ℚ) →ₗ[ℚ] ℚ => f (Pi.single k 1)) hlin
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, single_dotProduct, one_mul] at hk
  exact hk

theorem coweightEmbed_mem_coweightLattice (μ : Fin t.rank → ℤ) :
    D.coweightEmbed μ ∈ (t.rationalRootSystem ht).coweightLattice := by
  rw [RootPairing.mem_coweightLattice]
  intro γ
  exact ⟨D.coordinateRoot γ ⬝ᵥ μ, D.root'_coweightEmbed γ μ⟩

/-- Simple reflection `s_i` on the integral cocharacter lattice `Fin t.rank → ℤ`. -/
noncomputable def simpleReflCoweight (i : Fin t.rank) :
    (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ) where
  toFun μ := μ - (D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ) • D.simpleCorootCoord i
  invFun μ := μ - (D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ) • D.simpleCorootCoord i
  left_inv μ := by
    have h2 : D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.simpleCorootCoord i = 2 := by
      rw [D.coordinateRoot_dotProduct_simpleCorootCoord]; simp
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_sub, dotProduct_smul, h2]
    ring
  right_inv μ := by
    have h2 : D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.simpleCorootCoord i = 2 := by
      rw [D.coordinateRoot_dotProduct_simpleCorootCoord]; simp
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_sub, dotProduct_smul, h2]
    ring
  map_add' μ ν := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add]
    ring

@[simp]
theorem coweightEmbed_simpleReflCoweight (i : Fin t.rank) (μ : Fin t.rank → ℤ) :
    D.coweightEmbed (D.simpleReflCoweight i μ) =
      (t.rationalRootSystem ht).coreflection (t.simpleIndex ht i) (D.coweightEmbed μ) := by
  change D.coweightEmbed
    (μ - (D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ) • D.simpleCorootCoord i) = _
  rw [map_sub, map_zsmul, D.coweightEmbed_simpleCorootCoord, RootPairing.coreflection_apply,
    D.root'_coweightEmbed, Int.cast_smul_eq_zsmul]

/-- Left linear action of `(t.rationalRootSystem ht).weylGroup` on `Fin t.rank → ℚ` given by
`w ↦ w.coweightEquiv⁻¹`. -/
noncomputable def ratWeylCoweightHom :
    (t.rationalRootSystem ht).weylGroup →* ((Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ)) where
  toFun w := (w : (t.rationalRootSystem ht).Aut).coweightEquiv.symm
  map_one' := LinearEquiv.ext fun x => (LinearEquiv.symm_apply_eq _).mpr <| by
    have h := congrFun (congrArg DFunLike.coe
      (RootPairing.Equiv.coweightEquiv_one (t.rationalRootSystem ht))) x
    exact h.symm
  map_mul' _ _ := LinearEquiv.ext fun _ => by simp [mul_apply_eq_comp]

@[simp]
theorem ratWeylCoweightHom_ofIdx (γ : Fin t.numRoots) :
    ratWeylCoweightHom (ht := ht) (RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) γ) =
      (t.rationalRootSystem ht).coreflection γ := by
  refine LinearEquiv.ext fun x => ?_
  simp only [ratWeylCoweightHom, MonoidHom.coe_mk, OneHom.coe_mk, RootPairing.weylGroup.coe_ofIdx]
  have h : (RootPairing.Equiv.reflection (t.rationalRootSystem ht) γ).coweightEquiv =
      (t.rationalRootSystem ht).coreflection γ :=
    RootPairing.Equiv.reflection_coweightEquiv (t.rationalRootSystem ht) γ
  rw [h]
  exact (LinearEquiv.symm_apply_eq _).mpr ((t.rationalRootSystem ht).coreflection_same γ x).symm

theorem ratWeylCoweightHom_coroot (w : (t.rationalRootSystem ht).weylGroup) (γ : Fin t.numRoots) :
    ratWeylCoweightHom (ht := ht) w ((t.rationalRootSystem ht).coroot γ) =
      (t.rationalRootSystem ht).coroot ((t.rationalRootSystem ht).weylGroupToPerm w γ) := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
  induction l generalizing γ with
  | nil => simp [TauCeti.wordProd_nil]
  | cons i l ih =>
    rw [TauCeti.wordProd_cons, map_mul, map_mul, mul_apply_eq_comp, Equiv.Perm.mul_apply, ih,
      ratWeylCoweightHom_ofIdx, RootPairing.weylGroupToPerm_ofIdx_apply,
      P.coroot_reflectionPerm]

theorem root'_ratWeylCoweightHom (w : (t.rationalRootSystem ht).weylGroup) (γ : Fin t.numRoots)
    (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).root' γ (ratWeylCoweightHom (ht := ht) w x) =
      (t.rationalRootSystem ht).root' ((t.rationalRootSystem ht).weylGroupToPerm w⁻¹ γ) x := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
  induction l generalizing γ x with
  | nil => simp [TauCeti.wordProd_nil]
  | cons i l ih =>
    rw [TauCeti.wordProd_cons, mul_inv_rev, map_mul, map_mul, mul_apply_eq_comp,
      Equiv.Perm.mul_apply, ratWeylCoweightHom_ofIdx, P.root'_coreflection, ih,
      RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroupToPerm_ofIdx_apply]

theorem ratWeylCoweightHom_mem_closure_coreflection (w : (t.rationalRootSystem ht).weylGroup) :
    ratWeylCoweightHom (ht := ht) w ∈
      Subgroup.closure (Set.range (t.rationalRootSystem ht).coreflection) := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
  induction l with
  | nil => simp [TauCeti.wordProd_nil]
  | cons i l ih =>
    rw [TauCeti.wordProd_cons, map_mul, ratWeylCoweightHom_ofIdx]
    exact mul_mem (Subgroup.subset_closure ⟨i.1, rfl⟩) ih

theorem mem_closure_coreflection_iff_mem_range_ratWeylCoweightHom
    (f : (Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ)) :
    f ∈ Subgroup.closure (Set.range (t.rationalRootSystem ht).coreflection) ↔
      f ∈ (ratWeylCoweightHom (ht := ht)).range := by
  constructor
  · intro hf
    refine Subgroup.closure_induction (fun _ ⟨γ, hγ⟩ => ?_) (one_mem _)
      (fun _ _ _ _ => mul_mem) (fun _ _ => inv_mem) hf
    exact ⟨RootPairing.weylGroup.ofIdx _ γ, hγ ▸ ratWeylCoweightHom_ofIdx γ⟩
  · rintro ⟨w, rfl⟩
    exact ratWeylCoweightHom_mem_closure_coreflection w

theorem ratWeylCoweightHom_injective : Function.Injective (ratWeylCoweightHom (ht := ht)) := by
  intro w₁ w₂ h
  apply RootPairing.weylGroupToPerm_injective (P := t.rationalRootSystem ht)
  refine Equiv.Perm.ext fun γ => ?_
  have hc := congrArg (fun e : (Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ) =>
    e ((t.rationalRootSystem ht).coroot γ)) h
  rw [ratWeylCoweightHom_coroot, ratWeylCoweightHom_coroot] at hc
  exact (t.rationalRootSystem ht).coroot.injective hc

theorem ratWeylCoweightHom_maps_coweightEmbed (w : (t.rationalRootSystem ht).weylGroup)
    (μ : Fin t.rank → ℤ) :
    ∃ ν : Fin t.rank → ℤ,
      D.coweightEmbed ν = ratWeylCoweightHom (ht := ht) w (D.coweightEmbed μ) := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
  induction l generalizing μ with
  | nil => exact ⟨μ, by simp [TauCeti.wordProd_nil]⟩
  | cons i l ih =>
    obtain ⟨ν, hν⟩ := ih μ
    let j : Fin t.rank := (t.simpleSupportEquiv ht).symm i
    have hij : t.simpleIndex ht j = i.1 := by
      have h1 := t.coe_simpleSupportEquiv ht j
      simpa [j] using h1.symm
    refine ⟨D.simpleReflCoweight j ν, ?_⟩
    rw [D.coweightEmbed_simpleReflCoweight, hij, hν, TauCeti.wordProd_cons, map_mul,
      ratWeylCoweightHom_ofIdx, mul_apply_eq_comp]

private theorem sc_weylGroupToPerm_injective :
    Function.Injective (t.simplyConnectedRootDatum ht).weylGroupToPerm :=
  (RootPairing.Equiv.indexHom_injective_of_corootSpan_eq_top
    (t.simplyConnectedRootDatum ht) (t.span_coroot_simplyConnectedRootDatum ht)).comp
    Subtype.val_injective

private noncomputable def ratToScWeylHom :
    (t.rationalRootSystem ht).weylGroup →* (t.simplyConnectedRootDatum ht).weylGroup :=
  (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht)).lift
    ⟨fun i => RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) i.1, fun i j => by
      apply sc_weylGroupToPerm_injective (ht := ht)
      rw [map_pow, map_mul, map_one]
      have hperm_eq :
          (t.simplyConnectedRootDatum ht).weylGroupToPerm
              (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) i.1) *
            (t.simplyConnectedRootDatum ht).weylGroupToPerm
              (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) j.1) =
          (t.rationalRootSystem ht).weylGroupToPerm
              (RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) i.1 *
                RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) j.1) := by
        rw [map_mul]
        refine congrArg₂ (· * ·) (Equiv.Perm.ext fun γ => ?_) (Equiv.Perm.ext fun γ => ?_)
        · rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
            t.reflectionPerm_rationalRootSystem ht]
        · rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
            t.reflectionPerm_rationalRootSystem ht]
      rw [hperm_eq, ← map_pow,
        RootPairing.weylGroup.pow_coxeterMatrixOfBase_ofIdx_mul_ofIdx_eq_one
          (t.rationalRootSystem ht) (t.rationalBase ht) i j, map_one]⟩

private theorem weylGroupToPerm_ratToScWeylHom (w : (t.rationalRootSystem ht).weylGroup) :
    (t.simplyConnectedRootDatum ht).weylGroupToPerm (ratToScWeylHom (ht := ht) w) =
      (t.rationalRootSystem ht).weylGroupToPerm w := by
  let csRat := TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht)
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq
    (t.rationalRootSystem ht) (t.rationalBase ht) w
  induction l with
  | nil => simp [TauCeti.wordProd_nil]
  | cons i l ih =>
    rw [TauCeti.wordProd_cons, map_mul, map_mul, map_mul, ih]
    congr 1
    have hs : RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) i.1 = csRat.simple i :=
      (TauCeti.weylCoxeterSystem_simple _ _ i).symm
    have hval : ratToScWeylHom (ht := ht) (csRat.simple i) =
        RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) i.1 :=
      csRat.lift_apply_simple _ i
    rw [hs, hval, ← hs]
    refine Equiv.Perm.ext fun γ => ?_
    rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
      t.reflectionPerm_rationalRootSystem ht]

/-- Canonical isomorphism between the integral and rational finite Weyl groups via
`weylGroupToPerm`. -/
noncomputable def scToRatWeylEquiv :
    (t.simplyConnectedRootDatum ht).weylGroup ≃* (t.rationalRootSystem ht).weylGroup :=
  (MulEquiv.ofBijective (ratToScWeylHom (ht := ht)) ⟨
    fun w₁ w₂ h => by
      apply RootPairing.weylGroupToPerm_injective (P := t.rationalRootSystem ht)
      rw [← weylGroupToPerm_ratToScWeylHom, ← weylGroupToPerm_ratToScWeylHom, h],
    fun w => by
      obtain ⟨l, rfl⟩ := t.geckWeylWordProd_surjective ht w
      let l' : List (t.rationalBase ht).support := l.map fun k => t.simpleSupportEquiv ht k
      refine ⟨TauCeti.wordProd (t.rationalRootSystem ht) (t.rationalBase ht) l', ?_⟩
      apply sc_weylGroupToPerm_injective (ht := ht)
      rw [weylGroupToPerm_ratToScWeylHom]
      induction l with
      | nil => simp [l', TauCeti.wordProd_nil, t.geckWeylWordProd_nil ht]
      | cons k l ih =>
        simp only [l', List.map_cons, TauCeti.wordProd_cons, t.geckWeylWordProd_cons ht,
          map_mul] at ih ⊢
        rw [ih]; congr 1
        refine Equiv.Perm.ext fun γ => ?_
        rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
          t.coe_simpleSupportEquiv ht, t.reflectionPerm_rationalRootSystem ht]⟩).symm

theorem weylGroupToPerm_scToRatWeylEquiv (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    (t.rationalRootSystem ht).weylGroupToPerm (scToRatWeylEquiv (ht := ht) w) =
      (t.simplyConnectedRootDatum ht).weylGroupToPerm w := by
  have h := weylGroupToPerm_ratToScWeylHom (ht := ht) (scToRatWeylEquiv (ht := ht) w)
  have hinv : ratToScWeylHom (ht := ht) (scToRatWeylEquiv (ht := ht) w) = w :=
    (MulEquiv.ofBijective (ratToScWeylHom (ht := ht)) _).apply_symm_apply w
  rw [hinv] at h
  exact h.symm

@[simp]
theorem scToRatWeylEquiv_ofIdx (γ : Fin t.numRoots) :
    scToRatWeylEquiv (ht := ht) (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ) =
      RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) γ := by
  apply RootPairing.weylGroupToPerm_injective (P := t.rationalRootSystem ht)
  rw [weylGroupToPerm_scToRatWeylEquiv]
  refine Equiv.Perm.ext fun β => ?_
  rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
    t.reflectionPerm_rationalRootSystem ht]

/-- Induced additive action of `(t.rationalRootSystem ht).weylGroup` on `Fin t.rank → ℤ`. -/
noncomputable def weylActCoweight (w : (t.rationalRootSystem ht).weylGroup) :
    (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ) where
  toFun μ := (D.ratWeylCoweightHom_maps_coweightEmbed w μ).choose
  invFun μ := (D.ratWeylCoweightHom_maps_coweightEmbed w⁻¹ μ).choose
  left_inv μ := D.coweightEmbed_injective <| by
    rw [(D.ratWeylCoweightHom_maps_coweightEmbed w⁻¹ _).choose_spec,
      (D.ratWeylCoweightHom_maps_coweightEmbed w μ).choose_spec,
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv μ := D.coweightEmbed_injective <| by
    rw [(D.ratWeylCoweightHom_maps_coweightEmbed w _).choose_spec,
      (D.ratWeylCoweightHom_maps_coweightEmbed w⁻¹ μ).choose_spec,
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' μ ν := D.coweightEmbed_injective <| by
    have h1 := (D.ratWeylCoweightHom_maps_coweightEmbed w (μ + ν)).choose_spec
    have h2 := (D.ratWeylCoweightHom_maps_coweightEmbed w μ).choose_spec
    have h3 := (D.ratWeylCoweightHom_maps_coweightEmbed w ν).choose_spec
    rw [h1, map_add, map_add, map_add, h2, h3]

@[simp]
theorem coweightEmbed_weylActCoweight (w : (t.rationalRootSystem ht).weylGroup)
    (μ : Fin t.rank → ℤ) :
    D.coweightEmbed (D.weylActCoweight w μ) =
      ratWeylCoweightHom (ht := ht) w (D.coweightEmbed μ) :=
  (D.ratWeylCoweightHom_maps_coweightEmbed w μ).choose_spec

@[simp]
theorem weylActCoweight_one (μ : Fin t.rank → ℤ) : D.weylActCoweight 1 μ = μ :=
  D.coweightEmbed_injective (by simp)

theorem weylActCoweight_mul (w₁ w₂ : (t.rationalRootSystem ht).weylGroup) (μ : Fin t.rank → ℤ) :
    D.weylActCoweight (w₁ * w₂) μ = D.weylActCoweight w₁ (D.weylActCoweight w₂ μ) :=
  D.coweightEmbed_injective (by simp [mul_apply_eq_comp])

@[simp]
theorem weylActCoweight_simple (i : Fin t.rank) (μ : Fin t.rank → ℤ) :
    D.weylActCoweight (RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) (t.simpleIndex ht i))
      μ = D.simpleReflCoweight i μ :=
  D.coweightEmbed_injective (by simp)

theorem weylActCoweight_simpleCorootCoord (w : (t.rationalRootSystem ht).weylGroup)
    (i : Fin t.rank) :
    D.coweightEmbed (D.weylActCoweight w (D.simpleCorootCoord i)) =
      (t.rationalRootSystem ht).coroot
        ((t.rationalRootSystem ht).weylGroupToPerm w (t.simpleIndex ht i)) := by
  rw [D.coweightEmbed_weylActCoweight, D.coweightEmbed_simpleCorootCoord, ratWeylCoweightHom_coroot]

theorem coordinateRoot_dotProduct_weylActCoweight (w : (t.rationalRootSystem ht).weylGroup)
    (γ : Fin t.numRoots) (μ : Fin t.rank → ℤ) :
    D.coordinateRoot γ ⬝ᵥ D.weylActCoweight w μ =
      D.coordinateRoot ((t.rationalRootSystem ht).weylGroupToPerm w⁻¹ γ) ⬝ᵥ μ := by
  have hq : ((D.coordinateRoot γ ⬝ᵥ D.weylActCoweight w μ : ℤ) : ℚ) =
      ((D.coordinateRoot ((t.rationalRootSystem ht).weylGroupToPerm w⁻¹ γ) ⬝ᵥ μ : ℤ) : ℚ) := by
    rw [← D.root'_coweightEmbed, D.coweightEmbed_weylActCoweight, root'_ratWeylCoweightHom,
      D.root'_coweightEmbed]
  exact_mod_cast hq

private theorem prod_zpow_eq_zpow_sum {ι : Type*} {G : Type*} [CommGroup G] (s : Finset ι)
    (u : G) (f : ι → ℤ) :
    ∏ k ∈ s, u ^ f k = u ^ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- Conjugating a torus cocharacter `μ(u)` by `D.weylRep A w` yields `(w μ)(u)`. -/
theorem weylRep_conj_cocharacter (A : Type v) [CommRing A]
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (u : Aˣ) (μ : Fin t.rank → ℤ) :
    D.weylRep A w * D.torusPoints A (fun j => u ^ μ j) * (D.weylRep A w)⁻¹ =
      D.torusPoints A (fun j => u ^ (D.weylActCoweight (scToRatWeylEquiv (ht := ht) w) μ j)) := by
  have hstep (i : Fin t.rank) (ν : Fin t.rank → ℤ) :
      D.weylElement (t.simpleIndex ht i) A 1 * D.torusPoints A (fun j => u ^ ν j) *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ =
        D.torusPoints A (fun j => u ^ (D.simpleReflCoweight i ν j)) := by
    rw [D.weylElement_conj_torusPoints]
    congr 1; ext j
    rw [D.simpleReflectionTorusParameter_apply]
    have hch : torusCharacter (fun k => u ^ ν k) (D.coordinateRoot (t.simpleIndex ht i)) =
        u ^ (D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν) := by
      rw [torusCharacter_def, dotProduct, ← prod_zpow_eq_zpow_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_mul, mul_comm]
    rw [hch, ← zpow_mul]
    congr 1
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add]
    rfl
  have hword (l : List (Fin t.rank)) (ν : Fin t.rank → ℤ) :
      D.weylWordRep A l * D.torusPoints A (fun j => u ^ ν j) * (D.weylWordRep A l)⁻¹ =
        D.torusPoints A (fun j =>
          u ^ (D.weylActCoweight (scToRatWeylEquiv (ht := ht) (t.geckWeylWordProd ht l)) ν j)) := by
    induction l with
    | nil =>
      simp [D.weylWordRep_nil, t.geckWeylWordProd_nil ht]
    | cons i l ih =>
      have hre : D.weylWordRep A (i :: l) * D.torusPoints A (fun j => u ^ ν j) *
          (D.weylWordRep A (i :: l))⁻¹ =
          D.weylElement (t.simpleIndex ht i) A 1 *
            (D.weylWordRep A l * D.torusPoints A (fun j => u ^ ν j) * (D.weylWordRep A l)⁻¹) *
            (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by
        rw [D.weylWordRep_cons, mul_inv_rev]; group
      rw [hre, ih, hstep]
      congr 1; ext j; congr 1
      rw [t.geckWeylWordProd_cons ht, map_mul, scToRatWeylEquiv_ofIdx, D.weylActCoweight_mul,
        D.weylActCoweight_simple]
  rw [D.weylRep_def, hword, Function.surjInv_eq (t.geckWeylWordProd_surjective ht)]

/-! ### Part 2: Longest Weyl Involution `w₀` and Upper Intervals -/

/-- The longest Weyl involution `w₀ : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ)` induced by
`TauCeti.longestElement` on `t.rationalRootSystem ht`. -/
noncomputable def longestWeylInvolution : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ) :=
  D.weylActCoweight (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))

/-- The opposition involution `i ↦ i*` on `Fin t.rank` characterized by
`w₀(α_i) = -α_{i*}`. -/
theorem exists_longestElement_simpleIndex_eq_neg (i : Fin t.rank) :
    ∃ j : Fin t.rank,
      (t.rationalRootSystem ht).weylGroupToPerm
        (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))
        (t.simpleIndex ht i) =
      (t.rationalRootSystem ht).reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j) := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let w₀ := TauCeti.longestElement P b
  let k := P.weylGroupToPerm w₀ (t.simpleIndex ht i)
  let mk := P.reflectionPerm k k
  have hht_neg : ∀ γ : Fin t.numRoots, b.height (P.reflectionPerm γ γ) = -b.height γ := fun γ => by
    rw [b.height_reflectionPerm, P.pairingIn_same]; ring
  have hi_mem : t.simpleIndex ht i ∈ b.support := by
    rw [← t.coe_simpleSupportEquiv ht i]; exact (t.simpleSupportEquiv ht i).2
  have hk_neg : k ∈ TauCeti.negRoots P b :=
    TauCeti.mapsTo_posRoots_negRoots_longestElement P b
      ((TauCeti.mem_posRoots P b _).mpr (b.isPos_of_mem_support hi_mem))
  have hmk_pos : b.IsPos mk := by
    have hlt : b.height k < 0 := by
      have hn : ¬ b.IsPos k := (TauCeti.mem_negRoots P b k).mp hk_neg
      rw [b.isPos_iff] at hn
      have hne := b.height_ne_zero k
      omega
    rw [b.isPos_iff, show mk = P.reflectionPerm k k from rfl, hht_neg]
    omega
  have hmk_ht1 : b.height mk = 1 := by
    obtain ⟨f, _, hsum⟩ :=
      TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b _).mpr hmk_pos)
    have hmk_eq : P.root mk = -P.root k := by
      simp [mk, P.root_reflectionPerm, P.reflection_apply_self]
    have himg : P.root (t.simpleIndex ht i) =
        ∑ j ∈ b.support, -(w₀ • (f j • P.root j)) := by
      have h1 := congrArg (fun x => -(w₀ • x)) hsum
      have hw₀k : P.weylGroupToPerm w₀ k = t.simpleIndex ht i := by
        simpa [k] using TauCeti.weylGroupToPerm_longestElement_involutive P b (t.simpleIndex ht i)
      have hlhs : -(w₀ • P.root mk) = P.root (t.simpleIndex ht i) := by
        rw [hmk_eq, smul_neg, neg_neg, P.weylGroup_apply_root, hw₀k]
      have hrhs : -(w₀ • ∑ j ∈ b.support, f j • P.root j) =
          ∑ j ∈ b.support, -(w₀ • (f j • P.root j)) := by
        rw [Finset.smul_sum, Finset.sum_neg_distrib]
      rw [hlhs, hrhs] at h1
      exact h1
    have hht := congrArg (TauCeti.heightLinearMap P b) himg
    rw [TauCeti.heightLinearMap_root, b.height_one_of_mem_support hi_mem, map_sum] at hht
    have hterm : ∀ j ∈ b.support,
        (f j : ℚ) ≤ TauCeti.heightLinearMap P b (-(w₀ • (f j • P.root j))) := by
      intro j hj
      let r := P.reflectionPerm (P.weylGroupToPerm w₀ j) (P.weylGroupToPerm w₀ j)
      have hr_eq : -(w₀ • P.root j) = P.root r := by
        rw [show r = P.reflectionPerm (P.weylGroupToPerm w₀ j) (P.weylGroupToPerm w₀ j) from rfl,
          P.root_reflectionPerm, P.reflection_apply_self, P.weylGroup_apply_root]
      have hr_pos : 1 ≤ b.height r := by
        have hneg : P.weylGroupToPerm w₀ j ∈ TauCeti.negRoots P b :=
          TauCeti.mapsTo_posRoots_negRoots_longestElement P b
            ((TauCeti.mem_posRoots P b _).mpr (b.isPos_of_mem_support hj))
        have hn : ¬ b.IsPos (P.weylGroupToPerm w₀ j) := (TauCeti.mem_negRoots P b _).mp hneg
        rw [b.isPos_iff] at hn
        have hne := b.height_ne_zero (P.weylGroupToPerm w₀ j)
        have hhr : b.height r = -b.height (P.weylGroupToPerm w₀ j) := hht_neg _
        omega
      have hscal : -(w₀ • (f j • P.root j)) = f j • P.root r := by
        rw [smul_comm, ← smul_neg, hr_eq]
      rw [hscal, map_nsmul, TauCeti.heightLinearMap_root, nsmul_eq_mul]
      have hr_q : (1 : ℚ) ≤ (b.height r : ℚ) := by exact_mod_cast hr_pos
      nlinarith [Nat.cast_nonneg (α := ℚ) (f j)]
    have hsum_ht : (b.height mk : ℚ) = ∑ j ∈ b.support, (f j : ℚ) := by
      have h := congrArg (TauCeti.heightLinearMap P b) hsum
      rw [TauCeti.heightLinearMap_root, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_nsmul, TauCeti.heightLinearMap_simpleRoot P b ⟨j, hj⟩, nsmul_eq_mul, mul_one]
    have hle_q : (b.height mk : ℚ) ≤ 1 := by
      rw [hsum_ht]
      calc
        ∑ j ∈ b.support, (f j : ℚ)
            ≤ ∑ j ∈ b.support,
                TauCeti.heightLinearMap P b (-(w₀ • (f j • P.root j))) :=
              Finset.sum_le_sum hterm
        _ = 1 := by simpa using hht.symm
    have hle : b.height mk ≤ 1 := by exact_mod_cast hle_q
    have hpos : 0 < b.height mk := b.isPos_iff.mp hmk_pos
    omega
  have hmk_supp : mk ∈ b.support := b.height_eq_one_iff.mp hmk_ht1
  refine ⟨(t.simpleSupportEquiv ht).symm ⟨mk, hmk_supp⟩, ?_⟩
  have hjeq : t.simpleIndex ht ((t.simpleSupportEquiv ht).symm ⟨mk, hmk_supp⟩) = mk := by
    have h := t.coe_simpleSupportEquiv ht ((t.simpleSupportEquiv ht).symm ⟨mk, hmk_supp⟩)
    simpa using h.symm
  rw [hjeq]
  exact (RootPairing.reflectionPerm_reflectionPerm_self P k).symm

@[simp]
theorem longestWeylInvolution_apply_self (μ : Fin t.rank → ℤ) :
    D.longestWeylInvolution (D.longestWeylInvolution μ) = μ := by
  change D.weylActCoweight _ (D.weylActCoweight _ μ) = μ
  rw [← D.weylActCoweight_mul, ← sq, TauCeti.longestElement_sq, D.weylActCoweight_one]

theorem longestWeylInvolution_trans_self :
    D.longestWeylInvolution.trans D.longestWeylInvolution = AddEquiv.refl (Fin t.rank → ℤ) :=
  AddEquiv.ext fun μ => D.longestWeylInvolution_apply_self μ

theorem longestWeylInvolution_simpleCorootCoord (i : Fin t.rank) :
    ∃ j : Fin t.rank, D.longestWeylInvolution (D.simpleCorootCoord i) = -D.simpleCorootCoord j := by
  obtain ⟨j, hj⟩ := exists_longestElement_simpleIndex_eq_neg (ht := ht) i
  refine ⟨j, D.coweightEmbed_injective ?_⟩
  rw [map_neg, D.coweightEmbed_simpleCorootCoord, longestWeylInvolution,
    D.weylActCoweight_simpleCorootCoord, hj, (t.rationalRootSystem ht).coroot_reflectionPerm,
    (t.rationalRootSystem ht).coreflection_apply_self]

theorem longestWeylInvolution_dominant_iff (μ : Fin t.rank → ℤ) :
    (∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ) ↔
      (∀ i : Fin t.rank,
        D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.longestWeylInvolution μ ≤ 0) := by
  let P := t.rationalRootSystem ht
  have hstep : ∀ ν : Fin t.rank → ℤ,
      (∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν) →
      (∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.longestWeylInvolution ν ≤ 0) := by
    intro ν hν i
    rw [longestWeylInvolution, D.coordinateRoot_dotProduct_weylActCoweight,
      TauCeti.longestElement_inv]
    obtain ⟨j, hj⟩ := exists_longestElement_simpleIndex_eq_neg (ht := ht) i
    rw [hj]
    have hq : ((D.coordinateRoot (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) ⬝ᵥ
        ν : ℤ) : ℚ) = -((D.coordinateRoot (t.simpleIndex ht j) ⬝ᵥ ν : ℤ) : ℚ) := by
      rw [← D.root'_coweightEmbed, ← D.root'_coweightEmbed, RootPairing.root'_reflectionPerm_self,
        LinearMap.neg_apply]
    have hz : D.coordinateRoot (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) ⬝ᵥ ν =
        -(D.coordinateRoot (t.simpleIndex ht j) ⬝ᵥ ν) := by exact_mod_cast hq
    rw [hz]
    linarith [hν j]
  refine ⟨hstep μ, fun h i => ?_⟩
  have h1 := hstep (-D.longestWeylInvolution μ) (fun j => by
    rw [dotProduct_neg]; linarith [h j]) i
  rw [map_neg, dotProduct_neg, D.longestWeylInvolution_apply_self] at h1
  linarith

theorem longestWeylInvolution_posCorootCone_iff (μ lam : Fin t.rank → ℤ) :
    lam - μ ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) ↔
      D.longestWeylInvolution μ - D.longestWeylInvolution lam ∈
        AddSubmonoid.closure (Set.range D.simpleCorootCoord) := by
  have himg : ∀ x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord),
      -D.longestWeylInvolution x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) := by
    intro x hx
    refine AddSubmonoid.closure_induction (fun y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, neg_add]; exact add_mem ha hb) hx
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨j, hj⟩ := D.longestWeylInvolution_simpleCorootCoord i
    rw [hj, neg_neg]
    exact AddSubmonoid.subset_closure ⟨j, rfl⟩
  constructor
  · intro h
    have h' := himg (lam - μ) h
    rwa [map_sub, neg_sub] at h'
  · intro h
    have h' := himg (D.longestWeylInvolution μ - D.longestWeylInvolution lam) h
    rwa [map_sub, D.longestWeylInvolution_apply_self, D.longestWeylInvolution_apply_self,
      neg_sub] at h'

/-- Finset of positive root indices of `t.rationalRootSystem ht`. -/
noncomputable def posRootFinset : Finset (Fin t.numRoots) :=
  Finset.univ.filter fun γ => 0 < (t.rationalBase ht).height γ

theorem mem_posRootFinset_iff (γ : Fin t.numRoots) :
    γ ∈ posRootFinset (ht := ht) ↔ (t.rationalBase ht).IsPos γ := by
  simp [posRootFinset, RootPairing.Base.isPos_iff]

/-- The rational sum of all positive roots `2ρ ∈ Fin t.rank → ℚ`. -/
noncomputable def twoRhoRat : Fin t.rank → ℚ :=
  ∑ γ ∈ posRootFinset (ht := ht), (t.rationalRootSystem ht).root γ

/-- Pairing `2ρ` with the `i`-th simple coroot equals `2`. -/
theorem twoRhoRat_dotProduct_simpleCoroot (i : Fin t.rank) :
    twoRhoRat (ht := ht) ⬝ᵥ (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) = 2 := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let α := t.simpleIndex ht i
  have hα : α ∈ b.support := by
    change t.simpleIndex ht i ∈ b.support
    rw [← t.coe_simpleSupportEquiv ht i]; exact (t.simpleSupportEquiv ht i).2
  have hαpos : b.IsPos α := b.isPos_of_mem_support hα
  let S : Finset (Fin t.numRoots) := posRootFinset (ht := ht)
  have hαS : α ∈ S := (mem_posRootFinset_iff (ht := ht) α).mpr hαpos
  have hdot : twoRhoRat (ht := ht) ⬝ᵥ P.coroot α = ∑ γ ∈ S, P.pairing γ α := by
    simp only [twoRhoRat, S, sum_dotProduct]
    refine Finset.sum_congr rfl fun γ _ => ?_
    change P.root γ ⬝ᵥ P.coroot α = P.toLinearMap (P.root γ) (P.coroot α)
    rw [t.toLinearMap_rationalRootSystem ht]
  rw [hdot, ← Finset.add_sum_erase S _ hαS, P.pairing_same]
  suffices hzero : ∑ γ ∈ S.erase α, P.pairing γ α = 0 by linarith
  have hperm : ∀ γ ∈ S.erase α, P.reflectionPerm α γ ∈ S.erase α := by
    intro γ hγ
    rw [Finset.mem_erase, mem_posRootFinset_iff] at hγ ⊢
    have hγne_neg : γ ≠ P.reflectionPerm α α := by
      intro heq
      have hpos := hγ.2
      have hneg_ht : b.height (P.reflectionPerm α α) = -b.height α := by
        rw [b.height_reflectionPerm, P.pairingIn_same]; ring
      rw [heq, b.isPos_iff, hneg_ht] at hpos
      have h1 := b.isPos_iff.mp hαpos
      omega
    refine ⟨fun heq => hγne_neg ((P.reflectionPerm α).injective
        (by rw [heq, RootPairing.reflectionPerm_self])),
      (RootPairing.Base.isPos_reflectionPerm_iff P b hα hγ.1 hγne_neg).mpr hγ.2⟩
  have hsum_eq : ∑ γ ∈ S.erase α, P.pairing γ α =
      ∑ γ ∈ S.erase α, P.pairing (P.reflectionPerm α γ) α := by
    refine Finset.sum_bij (fun γ _ => P.reflectionPerm α γ) hperm
      (fun _ _ _ _ h => (P.reflectionPerm α).injective h) (fun γ hγ => ?_)
      (fun _ _ => by rw [RootPairing.reflectionPerm_self])
    exact ⟨P.reflectionPerm α γ, hperm γ hγ, by simp⟩
  have hneg : ∀ γ, P.pairing (P.reflectionPerm α γ) α = -P.pairing γ α := fun γ => by
    rw [← P.root_coroot'_eq_pairing, P.root_reflectionPerm, RootPairing.coroot'_reflection_self,
      P.root_coroot'_eq_pairing]
  simp only [hneg, Finset.sum_neg_distrib] at hsum_eq
  linarith

theorem twoRhoRat_dotProduct_coweightEmbed_nonpos_of_antiDominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0) :
    twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed μ ≤ 0 := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  simp only [twoRhoRat, sum_dotProduct]
  refine Finset.sum_nonpos fun γ hγ => ?_
  have hpos : b.IsPos γ := (mem_posRootFinset_iff (ht := ht) γ).mp hγ
  obtain ⟨f, _, hf_sum⟩ :=
    TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b _).mpr hpos)
  rw [hf_sum, sum_dotProduct]
  refine Finset.sum_nonpos fun j hj => ?_
  let k : Fin t.rank := (t.simpleSupportEquiv ht).symm ⟨j, hj⟩
  have hjk : t.simpleIndex ht k = j := by
    have h := t.coe_simpleSupportEquiv ht k; simpa [k] using h.symm
  rw [smul_dotProduct, nsmul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (f j)) ?_
  rw [← hjk]
  have h1 : P.root (t.simpleIndex ht k) ⬝ᵥ D.coweightEmbed μ =
      P.root' (t.simpleIndex ht k) (D.coweightEmbed μ) := by
    change P.root _ ⬝ᵥ _ = P.toLinearMap (P.root _) _
    rw [t.toLinearMap_rationalRootSystem ht]
  rw [h1, D.root'_coweightEmbed]
  exact_mod_cast hμ k

/-- Every element of `AddSubmonoid.closure (Set.range D.simpleCorootCoord)` is a `ℕ`-linear
combination of simple coroots. -/
theorem mem_posCorootCone_iff_exists_nat_sum (x : Fin t.rank → ℤ) :
    x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) ↔
      ∃ c : Fin t.rank → ℕ, x = ∑ i : Fin t.rank, (c i : ℤ) • D.simpleCorootCoord i := by
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction (fun y hy => ?_)
      ⟨0, by simp⟩ (fun a b _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ?_) hx
    · obtain ⟨i, rfl⟩ := hy
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      simp
    · refine ⟨c₁ + c₂, ?_⟩
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [add_smul]
  · rintro ⟨c, rfl⟩
    refine sum_mem fun i _ => ?_
    rw [natCast_zsmul]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) (c i)

/-- The set of anti-dominant coweights dominating a fixed anti-dominant coweight `μ` is finite. -/
theorem finite_antiDominant_upperInterval (μ : Fin t.rank → ℤ) :
    {lam : Fin t.rank → ℤ |
      (∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ lam ≤ 0) ∧
        lam - μ ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord)}.Finite := by
  let N : ℕ := Int.toNat (⌈-(twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed μ)⌉)
  let box : Set (Fin t.rank → ℕ) := Set.univ.pi fun _ => {k : ℕ | k ≤ N}
  have hbox : box.Finite := Set.Finite.pi fun _ => Set.finite_le_nat N
  refine (hbox.image fun c : Fin t.rank → ℕ =>
    μ + ∑ i : Fin t.rank, (c i : ℤ) • D.simpleCorootCoord i).subset ?_
  rintro lam ⟨hlam, hdom⟩
  obtain ⟨c, hc⟩ := (D.mem_posCorootCone_iff_exists_nat_sum (lam - μ)).mp hdom
  refine ⟨c, fun i _ => ?_, by dsimp only; rw [← hc]; abel⟩
  have hsum : twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed (lam - μ) =
      2 * ∑ j : Fin t.rank, (c j : ℚ) := by
    rw [hc, map_sum, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, D.coweightEmbed_simpleCorootCoord, dotProduct_smul, zsmul_eq_mul,
      twoRhoRat_dotProduct_simpleCoroot, mul_comm]
    norm_cast
  have hle : (2 : ℚ) * ∑ j : Fin t.rank, (c j : ℚ) ≤
      -(twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed μ) := by
    rw [← hsum, map_sub, dotProduct_sub]
    linarith [D.twoRhoRat_dotProduct_coweightEmbed_nonpos_of_antiDominant hlam]
  have hci : (c i : ℚ) ≤ -(twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed μ) := by
    have h1 : (c i : ℚ) ≤ ∑ j : Fin t.rank, (c j : ℚ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (c j)) (Finset.mem_univ i)
    have h2 : (0 : ℚ) ≤ ∑ j : Fin t.rank, (c j : ℚ) :=
      Finset.sum_nonneg fun j _ => Nat.cast_nonneg (c j)
    linarith
  have hceil : (c i : ℤ) ≤ ⌈-(twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed μ)⌉ :=
    Int.le_ceil_iff.mpr (by
      have hci' : ((c i : ℤ) : ℚ) ≤ -(twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed μ) := by
        simpa using hci
      exact_mod_cast (show ((c i : ℤ) - 1 : ℚ) < -(twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed μ)
        by linarith))
  have hN : (c i : ℤ) ≤ (N : ℤ) := hceil.trans (Int.self_le_toNat _)
  exact_mod_cast hN

end CoweightEmbedding

end TauCeti.DynkinType.ChevalleyDatum

namespace AlgebraicGeometry.Parahoric

universe u v

/-! ### Weight-Basis Matrix, Rational Cocharacters, and Finite Abelian Duality -/

section CocharLatticeAndDuality

open Multiplicative TauCeti.DynkinType
open scoped Matrix

variable {t : DynkinType} {ht : t.Valid}

/-- The `t.rank × t.rank` integer matrix whose `r`-th row is `D.weightLatticeBasis r`. -/
noncomputable def weightBasisMatrix (D : t.ChevalleyDatum ht) :
    Matrix (Fin t.rank) (Fin t.rank) ℤ :=
  fun r j => (D.weightLatticeBasis r : Fin t.rank → ℤ) j

/-- Entrywise formula for `weightBasisMatrix D`: its `(r, j)` entry is the `j`-th coordinate of
`D.weightLatticeBasis r`. -/
@[simp]
theorem weightBasisMatrix_apply (D : t.ChevalleyDatum ht) (r j : Fin t.rank) :
    weightBasisMatrix D r j = (D.weightLatticeBasis r : Fin t.rank → ℤ) j := by
  rfl

private theorem map_weightBasisMatrix_eq_transpose (D : t.ChevalleyDatum ht) :
    (weightBasisMatrix D).map (Int.castRingHom ℚ) = D.weightBasisMatrixᵀ := by
  ext r j
  rfl

/-- The columns of `weightBasisMatrix D` (i.e. `range (weightBasisMatrix D)ᵀ.mulVecLin`) span
`D.weightLattice`. -/
theorem range_transpose_weightBasisMatrix_eq_weightLattice (D : t.ChevalleyDatum ht) :
    LinearMap.range (weightBasisMatrix D)ᵀ.mulVecLin = D.weightLattice := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨c, rfl⟩
    have hEq : (weightBasisMatrix D)ᵀ *ᵥ c =
        ∑ r : Fin t.rank, c r • (D.weightLatticeBasis r : Fin t.rank → ℤ) := by
      ext j
      simp [weightBasisMatrix, Matrix.mulVec, dotProduct, mul_comm]
    rw [hEq]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (D.weightLatticeBasis r).2
  · intro hv
    refine ⟨D.weightLatticeBasis.repr ⟨v, hv⟩, ?_⟩
    ext j
    have hsum : (D.weightLattice.subtype
        (∑ i, (D.weightLatticeBasis.repr ⟨v, hv⟩) i • D.weightLatticeBasis i)) j = v j := by
      rw [D.weightLatticeBasis.sum_repr ⟨v, hv⟩]; rfl
    rw [map_sum] at hsum
    simpa [weightBasisMatrix, Matrix.mulVec, dotProduct, mul_comm] using hsum

/-- The matrix `weightBasisMatrix D` has nonzero integer determinant. -/
theorem weightBasisMatrix_det_ne_zero (D : t.ChevalleyDatum ht) :
    (weightBasisMatrix D).det ≠ 0 := by
  have hunit : IsUnit ((Int.castRingHom ℚ) (weightBasisMatrix D).det) := by
    rw [RingHom.map_det]
    change IsUnit ((weightBasisMatrix D).map (Int.castRingHom ℚ)).det
    rw [map_weightBasisMatrix_eq_transpose]
    exact D.isUnit_det_weightBasisMatrix_transpose
  intro h0
  rw [h0, map_zero] at hunit
  exact hunit.ne_zero rfl

/-- Rational cocharacter associated to an integer vector `v : Fin t.rank → ℤ` in the basis
dual to `D.weightLatticeBasis`. -/
noncomputable def cocharRat (D : t.ChevalleyDatum ht) :
    (Fin t.rank → ℤ) →ₗ[ℤ] (Fin t.rank → ℚ) where
  toFun := D.coweightEmbed
  map_add' := D.coweightEmbed.map_add
  map_smul' c v := by rw [RingHom.id_apply, map_zsmul]

/-- Pointwise agreement of `cocharRat D` with `D.coweightEmbed`. -/
theorem cocharRat_apply_eq_coweightEmbed (D : t.ChevalleyDatum ht) (v : Fin t.rank → ℤ) :
    cocharRat D v = D.coweightEmbed v := by
  rfl

/-- Pairing the `r`-th basis vector `D.weightLatticeBasis r` with `cocharRat D v` recovers
`(v r : ℚ)`. -/
theorem weightBasisMatrix_mulVec_cocharRat (D : t.ChevalleyDatum ht) (v : Fin t.rank → ℤ)
    (r : Fin t.rank) :
    ∑ j : Fin t.rank, ((D.weightLatticeBasis r : Fin t.rank → ℤ) j : ℚ) * cocharRat D v j =
      (v r : ℚ) := by
  have h := congrFun (D.weightBasisMatrix_transpose_mulVec_coweightEmbed v) r
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    ChevalleyDatum.weightBasisMatrix_apply, cocharRat_apply_eq_coweightEmbed] using h

/-- The rational cocharacter map `cocharRat D : (Fin t.rank → ℤ) →ₗ[ℤ] (Fin t.rank → ℚ)` is
injective. -/
theorem cocharRat_injective (D : t.ChevalleyDatum ht) : Function.Injective (cocharRat D) :=
  fun _ _ h => D.coweightEmbed_injective h

/-- Pairing any weight `μ : D.weightLattice` with `cocharRat D v` equals the dot product of the
`D.weightLatticeBasis`-coordinates of `μ` with `v`. -/
theorem cocharRat_apply_weight (D : t.ChevalleyDatum ht) (v : Fin t.rank → ℤ)
    (μ : D.weightLattice) :
    ∑ j : Fin t.rank, ((μ : Fin t.rank → ℤ) j : ℚ) * cocharRat D v j =
      ∑ r : Fin t.rank, ((D.weightLatticeBasis.repr μ r : ℤ) : ℚ) * (v r : ℚ) := by
  have hrepr : ∀ j : Fin t.rank, ((μ : Fin t.rank → ℤ) j : ℚ) =
      ∑ r : Fin t.rank, ((D.weightLatticeBasis.repr μ r : ℤ) : ℚ) *
        ((D.weightLatticeBasis r : Fin t.rank → ℤ) j : ℚ) := by
    intro j
    have hZ := congrArg (fun x : D.weightLattice => ((x : Fin t.rank → ℤ) j : ℚ))
      (D.weightLatticeBasis.sum_repr μ)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul] using hZ.symm
  calc ∑ j : Fin t.rank, ((μ : Fin t.rank → ℤ) j : ℚ) * cocharRat D v j
      = ∑ j : Fin t.rank, (∑ r : Fin t.rank, ((D.weightLatticeBasis.repr μ r : ℤ) : ℚ) *
          ((D.weightLatticeBasis r : Fin t.rank → ℤ) j : ℚ)) * cocharRat D v j := by
        refine Finset.sum_congr rfl fun j _ => by rw [hrepr j]
    _ = ∑ r : Fin t.rank, ((D.weightLatticeBasis.repr μ r : ℤ) : ℚ) *
          (∑ j : Fin t.rank, ((D.weightLatticeBasis r : Fin t.rank → ℤ) j : ℚ) *
            cocharRat D v j) := by
        simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ r : Fin t.rank, ((D.weightLatticeBasis.repr μ r : ℤ) : ℚ) * (v r : ℚ) := by
        refine Finset.sum_congr rfl fun r _ => by rw [weightBasisMatrix_mulVec_cocharRat]

/-- Evaluating the root functional `(t.rationalRootSystem ht).root' γ` on `cocharRat D v` yields
the integer linear combination `∑ r, D.coordinateRoot γ r * v r` cast to `ℚ`. -/
theorem root'_cocharRat (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) (v : Fin t.rank → ℤ) :
    (t.rationalRootSystem ht).root' γ (cocharRat D v) =
      ((∑ r : Fin t.rank, D.coordinateRoot γ r * v r : ℤ) : ℚ) := by
  rw [cocharRat_apply_eq_coweightEmbed, D.root'_coweightEmbed]
  rfl

/-- Every rational cocharacter `cocharRat D v` lies in the coweight lattice
`(t.rationalRootSystem ht).coweightLattice`. -/
theorem cocharRat_mem_coweightLattice (D : t.ChevalleyDatum ht) (v : Fin t.rank → ℤ) :
    cocharRat D v ∈ (t.rationalRootSystem ht).coweightLattice := by
  rw [cocharRat_apply_eq_coweightEmbed]
  exact D.coweightEmbed_mem_coweightLattice v

/-- In `t.rationalRootSystem ht`, the coroot span `P.corootSpan ℤ` consists exactly of integer
vectors `Fin t.rank → ℤ` embedded into `Fin t.rank → ℚ`. -/
theorem mem_corootSpan_rationalRootSystem_iff (x : Fin t.rank → ℚ) :
    x ∈ (t.rationalRootSystem ht).corootSpan ℤ ↔
      ∃ c : Fin t.rank → ℤ, x = fun j => (c j : ℚ) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨γ, rfl⟩ := hy
      refine ⟨(t.simplyConnectedRootDatum ht).coroot γ, ?_⟩
      ext j; exact coroot_rationalRootSystem t ht γ j
    | zero => exact ⟨0, by ext j; simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨c₁, rfl⟩ := hy; obtain ⟨c₂, rfl⟩ := hz
      exact ⟨c₁ + c₂, by ext j; simp⟩
    | smul a y _ hy =>
      obtain ⟨c, rfl⟩ := hy
      exact ⟨a • c, by ext j; simp⟩
  · rintro ⟨c, rfl⟩
    have hx : (fun j : Fin t.rank => (c j : ℚ)) =
        ∑ i : Fin t.rank, c i • (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) := by
      ext j
      simp [Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t.simpleIndex ht i, rfl⟩)

/-- A rational cocharacter `cocharRat D v` lies in the coroot lattice
`(t.rationalRootSystem ht).corootSpan ℤ` if and only if `v` lies in the range of
`(weightBasisMatrix D).mulVecLin`. -/
theorem cocharRat_mem_corootSpan_iff (D : t.ChevalleyDatum ht) (v : Fin t.rank → ℤ) :
    cocharRat D v ∈ (t.rationalRootSystem ht).corootSpan ℤ ↔
      v ∈ LinearMap.range (weightBasisMatrix D).mulVecLin := by
  rw [mem_corootSpan_rationalRootSystem_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext r
    apply Int.cast_injective (α := ℚ)
    rw [← weightBasisMatrix_mulVec_cocharRat D v r, hc]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, weightBasisMatrix_apply,
      Int.cast_sum, Int.cast_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr D.isUnit_det_weightBasisMatrix_transpose)
    rw [cocharRat_apply_eq_coweightEmbed, D.weightBasisMatrix_transpose_mulVec_coweightEmbed]
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      weightBasisMatrix_apply, ChevalleyDatum.weightBasisMatrix_apply, Int.cast_sum,
      Int.cast_mul]

/-- On a vector `(weightBasisMatrix D) *ᵥ c`, the map `cocharRat D` recovers the cast vector
`fun j => (c j : ℚ)`. -/
theorem cocharRat_mulVec_eq (D : t.ChevalleyDatum ht) (c : Fin t.rank → ℤ) :
    cocharRat D ((weightBasisMatrix D) *ᵥ c) = fun j => (c j : ℚ) := by
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr D.isUnit_det_weightBasisMatrix_transpose)
  rw [cocharRat_apply_eq_coweightEmbed, D.weightBasisMatrix_transpose_mulVec_coweightEmbed]
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBasisMatrix_apply,
    ChevalleyDatum.weightBasisMatrix_apply, Int.cast_sum, Int.cast_mul]

/-- On the scaled `i`-th column of `weightBasisMatrix D`, `cocharRat D` evaluates to `m` times
the `i`-th simple coroot of `t.rationalRootSystem ht`. -/
theorem cocharRat_simpleCoroot_val (D : t.ChevalleyDatum ht) (i : Fin t.rank) (m : ℤ) :
    cocharRat D (fun r => m * (D.weightLatticeBasis r : Fin t.rank → ℤ) i) =
      m • (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) := by
  have hvec : (fun r => m * (D.weightLatticeBasis r : Fin t.rank → ℤ) i) =
      m • D.simpleCorootCoord i := by
    ext r
    simp only [Pi.smul_apply, smul_eq_mul, ChevalleyDatum.simpleCorootCoord_apply]
  rw [hvec, cocharRat_apply_eq_coweightEmbed, map_zsmul, D.coweightEmbed_simpleCorootCoord]

/-! #### Finite Abelian Pontryagin Duality for `coker B` and `coker Bᵀ` -/

private abbrev RatModInt : Type := ℚ ⧸ (Int.castAddHom ℚ).range

private theorem mk_ratModInt_eq_zero_iff (q : ℚ) :
    (QuotientAddGroup.mk q : RatModInt) = 0 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

/-- Explicit Pontryagin self-duality `ZMod n ≃+ (ZMod n →+ ℚ/ℤ)` for `n > 0`. -/
private noncomputable def zmodDualEquiv (n : ℕ) (hn : 0 < n) :
    ZMod n ≃+ (ZMod n →+ RatModInt) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hadd_arg (a : ZMod n) : ∀ b₁ b₂ : ZMod n,
      (QuotientAddGroup.mk ((((b₁ + b₂).val : ℚ) * (a.val : ℚ)) / (n : ℚ)) : RatModInt) =
      QuotientAddGroup.mk (((b₁.val : ℚ) * (a.val : ℚ)) / (n : ℚ)) +
      QuotientAddGroup.mk (((b₂.val : ℚ) * (a.val : ℚ)) / (n : ℚ)) := by
    intro b₁ b₂
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddMonoidHom.mem_range]
    have hmod : (b₁ + b₂).val + n * ((b₁.val + b₂.val) / n) = b₁.val + b₂.val := by
      rw [ZMod.val_add]
      exact Nat.mod_add_div (b₁.val + b₂.val) n
    refine ⟨(((b₁.val + b₂.val) / n : ℕ) : ℤ) * (a.val : ℤ), ?_⟩
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmodQ : ((b₁ + b₂).val : ℚ) + (n : ℚ) * (((b₁.val + b₂.val) / n : ℕ) : ℚ) =
        (b₁.val : ℚ) + (b₂.val : ℚ) := by exact_mod_cast hmod
    change (((((b₁.val + b₂.val) / n : ℕ) : ℤ) * (a.val : ℤ) : ℤ) : ℚ) =
      -((((b₁ + b₂).val : ℚ) * (a.val : ℚ)) / (n : ℚ)) +
        (((b₁.val : ℚ) * (a.val : ℚ)) / (n : ℚ) +
          ((b₂.val : ℚ) * (a.val : ℚ)) / (n : ℚ))
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination (a.val : ℚ) * hmodQ
  let toFun : ZMod n →+ (ZMod n →+ RatModInt) :=
    { toFun := fun a =>
        { toFun := fun b => QuotientAddGroup.mk (((b.val : ℚ) * (a.val : ℚ)) / (n : ℚ))
          map_zero' := by simp
          map_add' := hadd_arg a }
      map_zero' := by ext b; simp
      map_add' := fun a₁ a₂ => by
        ext b
        change (QuotientAddGroup.mk (((b.val : ℚ) * ((a₁ + a₂).val : ℚ)) / (n : ℚ)) :
            RatModInt) =
          QuotientAddGroup.mk (((b.val : ℚ) * (a₁.val : ℚ)) / (n : ℚ)) +
          QuotientAddGroup.mk (((b.val : ℚ) * (a₂.val : ℚ)) / (n : ℚ))
        simpa [mul_comm] using hadd_arg b a₁ a₂ }
  refine AddEquiv.ofBijective toFun ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 := DFunLike.congr_fun ha (1 : ZMod n)
    change (QuotientAddGroup.mk ((((1 : ZMod n).val : ℚ) * (a.val : ℚ)) / (n : ℚ)) :
      RatModInt) = 0 at h1
    rw [mk_ratModInt_eq_zero_iff] at h1
    rcases eq_or_ne n 1 with rfl | hn1
    · exact Subsingleton.elim a 0
    · have hval1 : (1 : ZMod n).val = 1 :=
        ZMod.val_one_eq_one_mod n ▸ Nat.one_mod_eq_one.mpr hn1
      rw [hval1, Nat.cast_one, one_mul] at h1
      obtain ⟨z, hz⟩ := h1
      have hzn : (z : ℚ) * (n : ℚ) = (a.val : ℚ) := by
        rw [hz, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
      have hznZ : z * (n : ℤ) = (a.val : ℤ) := by exact_mod_cast hzn
      have hdvd : n ∣ a.val := by
        have hzd : (n : ℤ) ∣ (a.val : ℤ) := ⟨z, by linarith⟩
        exact Int.ofNat_dvd.mp hzd
      have hzero : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt
      exact (ZMod.val_eq_zero a).mp hzero
  · intro ψ
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (ψ 1)
    have hnq : (QuotientAddGroup.mk ((n : ℚ) * q) : RatModInt) = 0 := by
      have h1 : n • ψ 1 = 0 := by
        rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, mul_one, map_zero]
      rw [← hq, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul] at h1
      exact h1
    obtain ⟨k, hk⟩ := (mk_ratModInt_eq_zero_iff _).mp hnq
    refine ⟨(k : ZMod n), ?_⟩
    ext b
    have h1 : ψ 1 = toFun (k : ZMod n) 1 := by
      rcases eq_or_ne n 1 with rfl | hn1
      · have h0 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
        rw [h0, map_zero, map_zero]
      · rw [← hq]
        have hval1 : (1 : ZMod n).val = 1 :=
          ZMod.val_one_eq_one_mod n ▸ Nat.one_mod_eq_one.mpr hn1
        change (QuotientAddGroup.mk q : RatModInt) =
          QuotientAddGroup.mk
            ((((1 : ZMod n).val : ℚ) * ((k : ZMod n).val : ℚ)) / (n : ℚ))
        rw [hval1, Nat.cast_one, one_mul, QuotientAddGroup.eq, AddMonoidHom.mem_range]
        have hmod : (((k : ZMod n).val : ℤ) : ZMod n) = (k : ZMod n) := by simp
        have hdvd : (n : ℤ) ∣ (((k : ZMod n).val : ℤ) - k) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
        obtain ⟨m, hm⟩ := hdvd
        refine ⟨m, ?_⟩
        have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hmQ : ((k : ZMod n).val : ℚ) - (k : ℚ) = (n : ℚ) * (m : ℚ) := by
          exact_mod_cast hm
        change (m : ℚ) = -q + ((k : ZMod n).val : ℚ) / (n : ℚ)
        field_simp
        linear_combination -hmQ - hk
    have hb : b = b.val • (1 : ZMod n) := by simp [nsmul_eq_mul]
    calc toFun (k : ZMod n) b = b.val • toFun (k : ZMod n) 1 := by
          conv_lhs => rw [hb]; rw [map_nsmul]
      _ = b.val • ψ 1 := by rw [← h1]
      _ = ψ b := by conv_rhs => rw [hb]; rw [map_nsmul]

/-- Every finite abelian group is isomorphic to its Pontryagin dual `Hom(A, ℚ/ℤ)`. -/
private theorem nonempty_addEquiv_dual_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    Nonempty (A ≃+ (A →+ RatModInt)) := by
  classical
  obtain ⟨ι, hι, n, hpos, ⟨e0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let e : A ≃+ (∀ i : ι, ZMod (n i)) :=
    e0.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (n i))).toAddEquiv
  let e1 : (A →+ RatModInt) ≃+ ((∀ i : ι, ZMod (n i)) →+ RatModInt) :=
    { toFun := fun f => f.comp e.symm.toAddMonoidHom
      invFun := fun g => g.comp e.toAddMonoidHom
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp
      map_add' := fun _ _ => by ext x; simp }
  let e2 : ((∀ i : ι, ZMod (n i)) →+ RatModInt) ≃+
      (∀ i : ι, (ZMod (n i) →+ RatModInt)) :=
    { toFun := fun f i => f.comp (AddMonoidHom.single (fun j => ZMod (n j)) i)
      invFun := fun g =>
        { toFun := fun x => ∑ i : ι, g i (x i)
          map_zero' := by simp
          map_add' := fun x y => by simp [Finset.sum_add_distrib] }
      left_inv := fun f => by
        refine AddMonoidHom.ext fun x => ?_
        have hx : x = ∑ i : ι, Pi.single (M := fun j => ZMod (n j)) i (x i) :=
          (Finset.univ_sum_single x).symm
        conv_rhs => rw [hx]
        rw [map_sum]
        rfl
      right_inv := fun g => by
        funext i
        refine AddMonoidHom.ext fun x => ?_
        change ∑ j : ι, g j (Pi.single (M := fun k => ZMod (n k)) i x j) = g i x
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji]) (by simp)]
        simp
      map_add' := fun _ _ => by ext i x; simp }
  let e3 : (∀ i : ι, ZMod (n i)) ≃+ (∀ i : ι, (ZMod (n i) →+ RatModInt)) :=
    AddEquiv.piCongrRight fun i => zmodDualEquiv (n i) (Nat.zero_lt_of_lt (hpos i))
  exact ⟨(e.trans e3).trans (e2.symm.trans e1.symm)⟩

/-- Pontryagin duality between `coker B` and `coker Bᵀ` for any nonsingular integer matrix `B`. -/
theorem nonempty_coker_transpose_equiv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) :
    Nonempty (((Fin n → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) ≃+
      ((Fin n → ℤ) ⧸ (LinearMap.range Bᵀ.mulVecLin).toAddSubgroup)) := by
  let Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
  have hdetq : IsUnit Bq.det := by
    have hm : Bq.det = (Int.castRingHom ℚ) B.det :=
      (RingHom.map_det (Int.castRingHom ℚ) B).symm
    rw [isUnit_iff_ne_zero, hm]
    exact Int.cast_ne_zero.mpr hB
  let LB := (LinearMap.range B.mulVecLin).toAddSubgroup
  let LBT := (LinearMap.range Bᵀ.mulVecLin).toAddSubgroup
  let rawPair : (Fin n → ℤ) →+ ((Fin n → ℤ) →+ RatModInt) :=
    { toFun := fun v =>
        { toFun := fun w =>
            QuotientAddGroup.mk
              ((Bq⁻¹ *ᵥ (fun r => (v r : ℚ))) ⬝ᵥ (fun j => (w j : ℚ)))
          map_zero' := by simp
          map_add' := fun w₁ w₂ => by
            have h : (fun j => ((w₁ + w₂) j : ℚ)) =
                (fun j => (w₁ j : ℚ)) + (fun j => (w₂ j : ℚ)) := by ext j; simp
            rw [h, dotProduct_add, QuotientAddGroup.mk_add] }
      map_zero' := by
        refine AddMonoidHom.ext fun w => ?_
        have h0 : (fun r : Fin n => ((0 : Fin n → ℤ) r : ℚ)) = 0 := by ext r; simp
        change (QuotientAddGroup.mk
          ((Bq⁻¹ *ᵥ (fun r => ((0 : Fin n → ℤ) r : ℚ))) ⬝ᵥ _) : RatModInt) = 0
        rw [h0, Matrix.mulVec_zero, zero_dotProduct, QuotientAddGroup.mk_zero]
      map_add' := fun v₁ v₂ => by
        refine AddMonoidHom.ext fun w => ?_
        have h : (fun r => ((v₁ + v₂) r : ℚ)) =
            (fun r => (v₁ r : ℚ)) + (fun r => (v₂ r : ℚ)) := by ext r; simp
        change (QuotientAddGroup.mk
          ((Bq⁻¹ *ᵥ (fun r => ((v₁ + v₂) r : ℚ))) ⬝ᵥ _) : RatModInt) =
          QuotientAddGroup.mk ((Bq⁻¹ *ᵥ (fun r => (v₁ r : ℚ))) ⬝ᵥ _) +
          QuotientAddGroup.mk ((Bq⁻¹ *ᵥ (fun r => (v₂ r : ℚ))) ⬝ᵥ _)
        rw [h, Matrix.mulVec_add, add_dotProduct, QuotientAddGroup.mk_add] }
  have hright_zero : ∀ v w, w ∈ LBT → rawPair v w = 0 := by
    rintro v _ ⟨d, rfl⟩
    change (QuotientAddGroup.mk _ : RatModInt) = 0
    rw [mk_ratModInt_eq_zero_iff]
    refine ⟨v ⬝ᵥ d, ?_⟩
    have hw : (fun j => (((Bᵀ.mulVecLin d) j : ℤ) : ℚ)) =
        Bqᵀ *ᵥ (fun r => (d r : ℚ)) := by
      ext j
      simp [Bq, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    rw [hw, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetq, Matrix.one_mulVec]
    simp [dotProduct]
  let liftR (v : Fin n → ℤ) : ((Fin n → ℤ) ⧸ LBT) →+ RatModInt :=
    QuotientAddGroup.lift LBT (rawPair v) (fun w hw => hright_zero v w hw)
  let rawDual : (Fin n → ℤ) →+ (((Fin n → ℤ) ⧸ LBT) →+ RatModInt) :=
    { toFun := liftR
      map_zero' := by
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun w => ?_
        change rawPair 0 w = 0; simp
      map_add' := fun v₁ v₂ => by
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun w => ?_
        change rawPair (v₁ + v₂) w = rawPair v₁ w + rawPair v₂ w; simp }
  have hleft_zero : ∀ v, v ∈ LB → rawDual v = 0 := by
    rintro _ ⟨c, rfl⟩
    refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun w => ?_
    change (QuotientAddGroup.mk _ : RatModInt) = 0
    rw [mk_ratModInt_eq_zero_iff]
    refine ⟨c ⬝ᵥ w, ?_⟩
    have hv : (fun r => (((B.mulVecLin c) r : ℤ) : ℚ)) = Bq *ᵥ (fun j => (c j : ℚ)) := by
      ext r; simp [Bq, Matrix.mulVec, dotProduct]
    rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetq, Matrix.one_mulVec]
    simp [dotProduct]
  let Φ : ((Fin n → ℤ) ⧸ LB) →+ (((Fin n → ℤ) ⧸ LBT) →+ RatModInt) :=
    QuotientAddGroup.lift LB rawDual hleft_zero
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H v =>
        intro hv
        rw [QuotientAddGroup.eq_zero_iff]
        have hcoord : ∀ j : Fin n,
            ∃ c : ℤ, (c : ℚ) = (Bq⁻¹ *ᵥ (fun r => (v r : ℚ))) j := by
          intro j
          have hj := DFunLike.congr_fun hv (QuotientAddGroup.mk (Pi.single j 1))
          change (QuotientAddGroup.mk ((Bq⁻¹ *ᵥ (fun r => (v r : ℚ))) ⬝ᵥ
            (fun i => (((Pi.single j (1 : ℤ) : Fin n → ℤ) i : ℤ) : ℚ))) : RatModInt) = 0
            at hj
          have hs : (fun i => (((Pi.single j (1 : ℤ) : Fin n → ℤ) i : ℤ) : ℚ)) =
              Pi.single j 1 := by
            ext i; simp [Pi.single_apply]
          rw [hs, dotProduct_single, mul_one] at hj
          exact (mk_ratModInt_eq_zero_iff _).mp hj
        choose c hc using hcoord
        refine ⟨c, ?_⟩
        ext r
        apply Int.cast_injective (α := ℚ)
        have hmul : Bq *ᵥ (fun j => (c j : ℚ)) = fun r => (v r : ℚ) := by
          have hc' : (fun j => (c j : ℚ)) = Bq⁻¹ *ᵥ (fun r => (v r : ℚ)) := funext hc
          rw [hc', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetq, Matrix.one_mulVec]
        simpa [Bq, Matrix.mulVec, dotProduct] using congrFun hmul r
    · intro ψ
      have hq_ex : ∀ j : Fin n, ∃ q : ℚ,
          (QuotientAddGroup.mk q : RatModInt) = ψ (QuotientAddGroup.mk (Pi.single j 1)) :=
        fun j => QuotientAddGroup.mk_surjective _
      choose q hq using hq_ex
      have hψ_eq : ∀ w : Fin n → ℤ,
          ψ (QuotientAddGroup.mk w) = QuotientAddGroup.mk (q ⬝ᵥ (fun j => (w j : ℚ))) := by
        intro w
        have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℤ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw]
        rw [QuotientAddGroup.mk_sum, map_sum]
        have hsum : ∑ j : Fin n, ψ (QuotientAddGroup.mk (w j • Pi.single j 1)) =
            ∑ j : Fin n, QuotientAddGroup.mk (q j * (w j : ℚ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [QuotientAddGroup.mk_zsmul, map_zsmul, ← hq j, ← QuotientAddGroup.mk_zsmul,
            zsmul_eq_mul, mul_comm]
        rw [hsum, ← QuotientAddGroup.mk_sum]
        rfl
      have hv_ex : ∀ r : Fin n, ∃ z : ℤ, (z : ℚ) = (Bq *ᵥ q) r := by
        intro r
        have hzero : ψ (QuotientAddGroup.mk (Bᵀ.mulVecLin (Pi.single r 1))) = 0 := by
          have hmem : Bᵀ.mulVecLin (Pi.single r 1) ∈ LBT := ⟨Pi.single r 1, rfl⟩
          rw [(QuotientAddGroup.eq_zero_iff _).mpr hmem, map_zero]
        rw [hψ_eq] at hzero
        have hdot :
            q ⬝ᵥ (fun j => ((Bᵀ.mulVecLin (Pi.single r 1) j : ℤ) : ℚ)) =
              (Bq *ᵥ q) r := by
          simp [Bq, Matrix.mulVec, dotProduct, mul_comm]
        rw [hdot] at hzero
        exact (mk_ratModInt_eq_zero_iff _).mp hzero
      choose v hv using hv_ex
      refine ⟨QuotientAddGroup.mk v, ?_⟩
      refine AddMonoidHom.ext fun q' => QuotientAddGroup.induction_on q' fun w => ?_
      change (QuotientAddGroup.mk
        ((Bq⁻¹ *ᵥ (fun r => (v r : ℚ))) ⬝ᵥ (fun j => (w j : ℚ))) : RatModInt) =
        ψ (QuotientAddGroup.mk w)
      rw [hψ_eq]
      have hv' : (fun r => (v r : ℚ)) = Bq *ᵥ q := funext hv
      rw [hv', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetq, Matrix.one_mulVec]
  have hfin : Finite ((Fin n → ℤ) ⧸ LBT) := by
    let d := B.det.natAbs
    have hd : 0 < d := Int.natAbs_pos.mpr hB
    have _ : NeZero d := ⟨hd.ne'⟩
    have hkill : ∀ w : Fin n → ℤ, (d : ℤ) • w ∈ LBT := by
      intro w
      have hdet_eq : (d : ℤ) = B.det ∨ (d : ℤ) = -B.det := by
        rcases le_or_gt 0 B.det with h | h
        · left; exact Int.natAbs_of_nonneg h
        · right; exact Int.ofNat_natAbs_of_nonpos h.le
      rcases hdet_eq with hpos | hneg
      · refine ⟨Bᵀ.adjugate *ᵥ w, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose,
          Matrix.smul_mulVec, Matrix.one_mulVec, hpos]
      · refine ⟨-(Bᵀ.adjugate *ᵥ w), ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec, hneg, neg_smul]
    let f : (Fin n → ZMod d) → ((Fin n → ℤ) ⧸ LBT) :=
      fun x => QuotientAddGroup.mk (fun j => ((x j).val : ℤ))
    have hsurj : Function.Surjective f := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H w =>
        refine ⟨fun j => (w j : ZMod d), ?_⟩
        dsimp only [f]
        rw [QuotientAddGroup.eq]
        have hsub : ∀ j : Fin n,
            ∃ m : ℤ, ((w j : ZMod d).val : ℤ) - w j = (d : ℤ) * m := by
          intro j
          have hdvd : (d : ℤ) ∣ (((w j : ZMod d).val : ℤ) - w j) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
              ZMod.natCast_zmod_val, sub_self]
          exact hdvd
        choose m hm using hsub
        have hEq : -(fun j => ((w j : ZMod d).val : ℤ)) + w = (d : ℤ) • (-m) := by
          ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          linarith [hm j]
        rw [hEq]
        exact hkill (-m)
    exact Finite.of_surjective f hsurj
  obtain ⟨eSelf⟩ := nonempty_addEquiv_dual_of_finite ((Fin n → ℤ) ⧸ LBT)
  exact ⟨(AddEquiv.ofBijective Φ hΦ_bij).trans eSelf.symm⟩

/-- The cokernel of `2 • (1 : Matrix (Fin 1) (Fin 1) ℤ)` is nontrivial, witnessing that
`nonempty_coker_transpose_equiv` applies to nontrivial finite abelian cokernels. -/
theorem nontrivial_coker_two_mul_one :
    Nontrivial
      ((Fin 1 → ℤ) ⧸
        (LinearMap.range (2 • (1 : Matrix (Fin 1) (Fin 1) ℤ)).mulVecLin).toAddSubgroup) := by
  refine ⟨⟨QuotientAddGroup.mk (fun _ => (1 : ℤ)), 0, ?_⟩⟩
  intro h0
  rw [QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨c, hc⟩ := h0
  have hval := congrFun hc 0
  rw [Matrix.mulVecLin_apply, two_smul, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at hval
  omega

end CocharLatticeAndDuality

end AlgebraicGeometry.Parahoric
