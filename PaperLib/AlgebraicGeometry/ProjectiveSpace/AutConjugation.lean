/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.LinearAlgebra.Projectivization.BaseChange
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Field-Automorphism Conjugation of Projective Varieties, Jacobian Smoothness, and Quotient Actions

This module develops the theory of conjugating projective varieties, cone Jacobian matrices,
Jacobian smoothness of prescribed codimension, permutation automorphism subgroups, fixed-point loci,
free group actions (`IsCancelSMul`), and orbit quotients (`MulAction.orbitRel.Quotient`) along
ring/field isomorphisms `τ : K ≃+* L` and field automorphisms `τ : K ≃+* K` (specializing to
`starRingEnd ℂ`). All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Projectivization.mapRingEquiv`: coordinatewise bijection `ℙ K (σ → K) ≃ ℙ L (σ → L)` induced
  by a ring isomorphism `τ : K ≃+* L`.
* `Projectivization.mapRingAutHom`: group homomorphism `RingAut K →* Equiv.Perm (ℙ K (σ → K))`
  sending each ring automorphism to `Projectivization.mapRingEquiv`.
* `Projectivization.projZeroLocusSet`: common projective zero locus `V_+(S) ⊆ ℙ K (σ → K)` of a
  set `S : Set (MvPolynomial σ K)`.
* `Projectivization.projZeroLocusSetConjEquiv`, `Projectivization.zeroLocusConjEquiv`: canonical
  conjugation bijections `V_+(S) ≃ V_+(S^τ)` and `V_+(F) ≃ V_+(F^τ)`.
* `Projectivization.IsJacobianSmoothOfCodim`: Jacobian smoothness of codimension `c` for a family
  of homogeneous polynomials.
* `Equiv.fixedPointsEquivPermCongr`: canonical bijection between `Function.fixedPoints g` and
  `Function.fixedPoints (e.permCongr g)`.
* `Equiv.orbitQuotientConjEquiv`, `Equiv.orbitQuotientEquivOfSMul`: orbit-quotient bijections
  induced by conjugation and equivariant bijections.
* `Projectivization.twistedQuadricComplex`, `Projectivization.singularConeComplex`: complex
  quadric models `X₀² + i X₁² + X₂²` and `X₀² - X₁²` in `ℂ[X₀, X₁, X₂]`.
* `Projectivization.quarterTurnProjPermRat`, `Projectivization.swapProjPermRat`: quarter-turn and
  coordinate-swap projective involutions on `ℙ ℚ (Fin 2 → ℚ)`.

## Main results

* `Matrix.rank_map_ringEquiv`: entrywise application of a ring isomorphism preserves `Matrix.rank`.
* `MvPolynomial.eval_map_ringHom_comp`, `MvPolynomial.eval_map_ringEquiv`,
  `MvPolynomial.isHomogeneous_map_ringEquiv_iff`, `MvPolynomial.jacobiMatrixAt_map_ringHom`,
  `MvPolynomial.jacobiMatrixAt_map_ringEquiv`, `MvPolynomial.rank_jacobiMatrixAt_map_ringEquiv`:
  functoriality of evaluation, homogeneity, and cone Jacobian rank under ring isomorphisms.
* `Projectivization.mapRingEquiv_mk`, `Projectivization.mapRingEquiv_refl`,
  `Projectivization.mapRingEquiv_symm`, `Projectivization.mapRingEquiv_trans`,
  `Projectivization.mk_mem_projZeroLocusSet_iff`,
  `Projectivization.projZeroLocusSet_eq_setOf_eval_rep`,
  `Projectivization.image_mapRingEquiv_projZeroLocusSet`,
  `Projectivization.projZeroLocusSet_image_map_trans`: functoriality of projective conjugation and
  transport of set-indexed projective zero loci.
* `Projectivization.isJacobianSmoothOfCodim_iff_projZeroLocusSet`,
  `Projectivization.isJacobianSmoothOfCodim_card_iff_le`,
  `Projectivization.isJacobianSmoothOfCodim_card_iff_surjective`,
  `Projectivization.isJacobianSmoothOfCodim_one_unique_iff`,
  `Projectivization.isJacobianSmoothOfCodim_map_ringEquiv_iff`: projective, complete-intersection,
  and hypersurface criteria for Jacobian smoothness and its invariance under field isomorphisms.
* `Subgroup.isCancelSMul_perm_iff_fixedPoints_eq_empty`, `Equiv.image_fixedPoints_permCongr`,
  `Equiv.fixedPoints_permCongr_eq_empty_iff`, `Equiv.isCancelSMul_map_permCongrHom_iff`,
  `Equiv.isCancelSMul_iff_of_smul`: fixed-point characterizations and conjugation/equivariance
  invariance of free actions.
* `Projectivization.map_starRingEnd_twistedQuadricComplex_ne_self`,
  `Projectivization.projZeroLocusSet_twistedQuadricComplex_ne_conj`,
  `Projectivization.isJacobianSmoothOfCodim_twistedQuadricComplex`,
  `Projectivization.isJacobianSmoothOfCodim_conj_twistedQuadricComplex`,
  `Projectivization.not_isJacobianSmoothOfCodim_singularConeComplex`,
  `Projectivization.not_isJacobianSmoothOfCodim_conj_singularConeComplex`,
  `Projectivization.exists_free_and_nonfree_perm_subgroup_proj_rat`: separation witnesses over `ℂ`
  and `ℚ`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics, vol. 52, Springer-Verlag,
  New York, 1977, `doi:10.1007/978-1-4757-3849-0`.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics, vol. 133,
  Springer-Verlag, New York, 1992, `doi:10.1007/978-1-4757-2189-8`.
* D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Ergebnisse der
  Mathematik und ihrer Grenzgebiete, Springer-Verlag, Berlin, 1994, `doi:10.1007/978-3-642-57916-5`.
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes with Examples and Exercises*,
  Vieweg+Teubner, Wiesbaden, 2010, `doi:10.1007/978-3-8348-9722-0`.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : II. Étude globale
  élémentaire de quelques classes de morphismes*, Publ. Math. IHÉS **8** (1961), 5–222,
  `doi:10.1007/bf02699291`.

## Tags

projective space, field automorphism, zero locus, Jacobian smoothness, free group action,
orbit quotient
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

/-! ### Part 1: Matrix Rank Invariance under Ring Isomorphisms -/

namespace Matrix

private lemma mulVec_map_ringEquiv {R S m n : Type*} [CommSemiring R] [CommSemiring S] [Fintype n]
    (τ : R ≃+* S) (M : Matrix m n R) (x : n → R) :
    (M.map τ).mulVec (τ ∘ x) = τ ∘ M.mulVec x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, map_mul]

/-- Entrywise application of a ring isomorphism `τ : R ≃+* S` preserves `Matrix.rank`. -/
@[simp]
theorem rank_map_ringEquiv {R S m n : Type*} [CommSemiring R] [CommSemiring S] [Fintype n]
    (τ : R ≃+* S) (M : Matrix m n R) : (M.map τ).rank = M.rank := by
  -- Step 1: Transport the column spaces `range M.mulVecLin` and `range (M.map τ).mulVecLin`.
  have hmem_fwd : ∀ u ∈ LinearMap.range M.mulVecLin,
      (τ ∘ u) ∈ LinearMap.range (M.map τ).mulVecLin := fun _ ⟨x, hx⟩ ↦
    hx ▸ ⟨τ ∘ x, mulVec_map_ringEquiv τ M x⟩
  have hmem_inv : ∀ w ∈ LinearMap.range (M.map τ).mulVecLin,
      (τ.symm ∘ w) ∈ LinearMap.range M.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    have hy : τ ∘ (τ.symm ∘ y) = y := funext fun j ↦ τ.apply_symm_apply (y j)
    have h1 := mulVec_map_ringEquiv τ M (τ.symm ∘ y)
    rw [hy] at h1
    refine ⟨τ.symm ∘ y, funext fun i ↦ ?_⟩
    dsimp only [Matrix.mulVecLin_apply, Function.comp_apply]
    rw [congrFun h1 i, Function.comp_apply, τ.symm_apply_apply]
  -- Step 2: Build a `τ`-semilinear additive equivalence between the two column spaces.
  let e : LinearMap.range M.mulVecLin ≃+ LinearMap.range (M.map τ).mulVecLin :=
    { toFun := fun u ↦ ⟨τ ∘ u.1, hmem_fwd u.1 u.2⟩
      invFun := fun w ↦ ⟨τ.symm ∘ w.1, hmem_inv w.1 w.2⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ τ.symm_apply_apply (u.1 i))
      right_inv := fun w ↦ Subtype.ext (funext fun i ↦ τ.apply_symm_apply (w.1 i))
      map_add' := fun u₁ u₂ ↦ Subtype.ext (funext fun i ↦ map_add τ (u₁.1 i) (u₂.1 i)) }
  -- Step 3: Conclude equality of finite ranks via semilinear invariance of cardinal rank.
  have hcard := lift_rank_eq_of_equiv_equiv τ e τ.bijective fun r u ↦
    Subtype.ext (funext fun i ↦ map_mul τ r (u.1 i))
  have hnat := congrArg Cardinal.toNat hcard
  rw [Matrix.rank, Matrix.rank, Module.finrank, Module.finrank]
  simpa only [Cardinal.toNat_lift] using hnat.symm

end Matrix

/-! ### Part 2: Polynomial Evaluation, Homogeneity, and Cone Jacobians under Ring Isomorphisms -/

namespace MvPolynomial

variable {R S ι σ : Type*} [CommSemiring R] [CommSemiring S]

/-- Evaluating `MvPolynomial.map φ f` at `φ ∘ v` for `φ : R →+* S` equals `φ (eval v f)`. -/
theorem eval_map_ringHom_comp (φ : R →+* S) (v : σ → R) (f : MvPolynomial σ R) :
    eval (φ ∘ v) (map φ f) = φ (eval v f) :=
  DFunLike.congr_fun
    (ringHom_ext
      (fun r ↦ by simp only [RingHom.coe_comp, Function.comp_apply, map_C, eval_C])
      (fun j ↦ by simp only [RingHom.coe_comp, Function.comp_apply, map_X, eval_X]) :
      (eval (φ ∘ v)).comp (map φ) = φ.comp (eval v))
    f

/-- Evaluating `MvPolynomial.map τ.toRingHom f` at `τ ∘ v` for `τ : R ≃+* S` equals
`τ (eval v f)`. -/
theorem eval_map_ringEquiv (τ : R ≃+* S) (v : σ → R) (f : MvPolynomial σ R) :
    eval (τ ∘ v) (map τ.toRingHom f) = τ (eval v f) :=
  eval_map_ringHom_comp τ.toRingHom v f

/-- Mapping coefficients along `τ : R ≃+* S` preserves and reflects `IsHomogeneous d`. -/
@[simp]
theorem isHomogeneous_map_ringEquiv_iff (τ : R ≃+* S) {f : MvPolynomial σ R} {d : ℕ} :
    (map (τ : R →+* S) f).IsHomogeneous d ↔ f.IsHomogeneous d :=
  ⟨fun h ↦ h.of_map τ.injective, fun h ↦ h.map τ.toRingHom⟩

/-- Entrywise functoriality of `TauCeti.jacobiMatrixAt` under any `φ : R →+* S`. -/
theorem jacobiMatrixAt_map_ringHom (φ : R →+* S) (F : ι → MvPolynomial σ R) (v : σ → R) :
    TauCeti.jacobiMatrixAt (fun i ↦ map φ (F i)) (φ ∘ v) = (TauCeti.jacobiMatrixAt F v).map φ := by
  ext i j
  rw [TauCeti.jacobiMatrixAt_apply, Matrix.map_apply, TauCeti.jacobiMatrixAt_apply, pderiv_map,
    eval_map_ringHom_comp]

/-- Entrywise functoriality of `TauCeti.jacobiMatrixAt` under `τ : R ≃+* S`. -/
@[simp]
theorem jacobiMatrixAt_map_ringEquiv (τ : R ≃+* S) (F : ι → MvPolynomial σ R) (v : σ → R) :
    TauCeti.jacobiMatrixAt (fun i ↦ map (τ : R →+* S) (F i)) (τ ∘ v) =
      (TauCeti.jacobiMatrixAt F v).map τ :=
  jacobiMatrixAt_map_ringHom τ.toRingHom F v

/-- Invariance of the rank of `TauCeti.jacobiMatrixAt` under `τ : R ≃+* S`. -/
theorem rank_jacobiMatrixAt_map_ringEquiv [Fintype σ] (τ : R ≃+* S) (F : ι → MvPolynomial σ R)
    (v : σ → R) :
    (TauCeti.jacobiMatrixAt (fun i ↦ map τ.toRingHom (F i)) (τ ∘ v)).rank =
      (TauCeti.jacobiMatrixAt F v).rank := by
  rw [RingEquiv.toRingHom_eq_coe, jacobiMatrixAt_map_ringEquiv, Matrix.rank_map_ringEquiv]

end MvPolynomial

/-! ### Part 3: Field-Isomorphism Action on Projective Space and Set-Indexed Zero Loci -/

namespace Projectivization

/-- Coordinatewise bijection `ℙ K (σ → K) ≃ ℙ L (σ → L)` induced by `τ : K ≃+* L`, bundling
`RingHom.mapProjective`. -/
@[expose] def mapRingEquiv {K L σ : Type*} [DivisionRing K] [DivisionRing L] (τ : K ≃+* L) :
    ℙ K (σ → K) ≃ ℙ L (σ → L) where
  toFun := τ.toRingHom.mapProjective
  invFun := τ.symm.toRingHom.mapProjective
  left_inv p := by
    have hcomp : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id K :=
      RingHom.ext fun x ↦ τ.symm_apply_apply x
    rw [RingHom.mapProjective_mapProjective, hcomp, RingHom.mapProjective_id, id_eq]
  right_inv p := by
    have hcomp : τ.toRingHom.comp τ.symm.toRingHom = RingHom.id L :=
      RingHom.ext fun x ↦ τ.apply_symm_apply x
    rw [RingHom.mapProjective_mapProjective, hcomp, RingHom.mapProjective_id, id_eq]

/-- Evaluation formula for `Projectivization.mapRingEquiv` in terms of `RingHom.mapProjective`. -/
theorem mapRingEquiv_apply {K L σ : Type*} [DivisionRing K] [DivisionRing L] (τ : K ≃+* L)
    (p : ℙ K (σ → K)) : mapRingEquiv τ p = τ.toRingHom.mapProjective p :=
  rfl

/-- Action of `Projectivization.mapRingEquiv` on a homogeneous-coordinate point `mk K v hv`. -/
@[simp]
theorem mapRingEquiv_mk {K L σ : Type*} [DivisionRing K] [DivisionRing L] (τ : K ≃+* L)
    (v : σ → K) (hv : v ≠ 0) :
    mapRingEquiv τ (mk K v hv) =
      mk L (τ ∘ v) (fun h ↦ hv (funext fun i ↦ τ.injective (by simpa using congrFun h i))) :=
  RingHom.mapProjective_mk τ.toRingHom v hv

/-- `Projectivization.mapRingEquiv` sends `RingEquiv.refl K` to `Equiv.refl`. -/
@[simp]
theorem mapRingEquiv_refl {K σ : Type*} [DivisionRing K] :
    mapRingEquiv (RingEquiv.refl K) = Equiv.refl (ℙ K (σ → K)) :=
  Equiv.ext fun p ↦ congrFun RingHom.mapProjective_id p

/-- `Projectivization.mapRingEquiv` commutes with `symm`. -/
@[simp]
theorem mapRingEquiv_symm {K L σ : Type*} [DivisionRing K] [DivisionRing L] (τ : K ≃+* L) :
    (mapRingEquiv (σ := σ) τ).symm = mapRingEquiv τ.symm :=
  rfl

/-- `Projectivization.mapRingEquiv` commutes with `RingEquiv.trans`
(`(σ₁.trans σ₂) x = σ₂ (σ₁ x)`). -/
@[simp]
theorem mapRingEquiv_trans {K L M σ : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
    (σ₁ : K ≃+* L) (σ₂ : L ≃+* M) :
    mapRingEquiv (σ := σ) (σ₁.trans σ₂) = (mapRingEquiv σ₁).trans (mapRingEquiv σ₂) :=
  Equiv.ext fun p ↦ (RingHom.mapProjective_mapProjective σ₁.toRingHom σ₂.toRingHom p).symm

/-- Group homomorphism `RingAut K →* Equiv.Perm (ℙ K (σ → K))` sending `τ` to
`mapRingEquiv τ`. -/
@[expose] def mapRingAutHom (K σ : Type*) [DivisionRing K] :
    RingAut K →* Equiv.Perm (ℙ K (σ → K)) where
  toFun := mapRingEquiv
  map_one' := mapRingEquiv_refl
  map_mul' f g := mapRingEquiv_trans g f

/-- Application of `Projectivization.mapRingAutHom` equals `Projectivization.mapRingEquiv`. -/
@[simp]
theorem mapRingAutHom_apply {K σ : Type*} [DivisionRing K] (τ : RingAut K) :
    mapRingAutHom K σ τ = mapRingEquiv τ :=
  rfl

section ProjZeroLocusSet

variable {K L M ι σ : Type*} [Field K] [Field L] [Field M]

/-- The common projective zero locus `V_+(S) ⊆ ℙ K (σ → K)` of a set `S : Set (MvPolynomial σ K)`
of multivariate polynomials, defined via `Projectivization.zeroLocus` on the subtype `S`. -/
@[expose] def projZeroLocusSet (S : Set (MvPolynomial σ K)) : Set (ℙ K (σ → K)) :=
  zeroLocus (fun f : S ↦ (f : MvPolynomial σ K))

/-- Unfolding identity for `Projectivization.projZeroLocusSet` in terms of
`Projectivization.zeroLocus`. -/
theorem projZeroLocusSet_def (S : Set (MvPolynomial σ K)) :
    projZeroLocusSet S = zeroLocus (fun f : S ↦ (f : MvPolynomial σ K)) :=
  rfl

/-- Membership characterization for `Projectivization.projZeroLocusSet`. -/
@[simp, grind =]
theorem mem_projZeroLocusSet_iff {S : Set (MvPolynomial σ K)} {p : ℙ K (σ → K)} :
    p ∈ projZeroLocusSet S ↔ ∀ f ∈ S, ∀ v ∈ p.submodule, MvPolynomial.eval v f = 0 := by
  simp [projZeroLocusSet_def]

/-- The empty polynomial set cuts out the entire projective space. -/
@[simp]
theorem projZeroLocusSet_empty : projZeroLocusSet (∅ : Set (MvPolynomial σ K)) = Set.univ := by
  ext p
  simp

/-- The projective zero locus of `Set.range F` agrees with `Projectivization.zeroLocus F`. -/
theorem projZeroLocusSet_range (F : ι → MvPolynomial σ K) :
    projZeroLocusSet (Set.range F) = zeroLocus F := by
  ext p
  simp

/-- When every `f ∈ S` is homogeneous, `[v] ∈ projZeroLocusSet S ↔ ∀ f ∈ S, eval v f = 0`. -/
theorem mk_mem_projZeroLocusSet_iff {S : Set (MvPolynomial σ K)}
    (hS : ∀ f ∈ S, ∃ d, f.IsHomogeneous d) {v : σ → K} (hv : v ≠ 0) :
    mk K v hv ∈ projZeroLocusSet S ↔ ∀ f ∈ S, MvPolynomial.eval v f = 0 := by
  choose d hd using fun f : S ↦ hS f.1 f.2
  rw [projZeroLocusSet_def, mk_mem_zeroLocus_iff hd v hv]
  exact Subtype.forall

/-- For homogeneous `S`, `p ∈ projZeroLocusSet S` iff every `f ∈ S` vanishes on `p.rep`. -/
theorem mem_projZeroLocusSet_iff_eval_rep {S : Set (MvPolynomial σ K)}
    (hS : ∀ f ∈ S, ∃ d, f.IsHomogeneous d) (p : ℙ K (σ → K)) :
    p ∈ projZeroLocusSet S ↔ ∀ f ∈ S, MvPolynomial.eval p.rep f = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_projZeroLocusSet_iff hS p.rep_ne_zero

/-- For homogeneous `S`, `projZeroLocusSet S = {p | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0}`. -/
theorem projZeroLocusSet_eq_setOf_eval_rep {S : Set (MvPolynomial σ K)}
    (hS : ∀ f ∈ S, ∃ d, f.IsHomogeneous d) :
    projZeroLocusSet S = {p | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0} :=
  Set.ext (mem_projZeroLocusSet_iff_eval_rep hS)

/-- Conjugation equivariance of membership in `Projectivization.projZeroLocusSet`. -/
theorem mapRingEquiv_mem_projZeroLocusSet_iff (τ : K ≃+* L) (S : Set (MvPolynomial σ K))
    (p : ℙ K (σ → K)) :
    mapRingEquiv τ p ∈ projZeroLocusSet (MvPolynomial.map τ.toRingHom '' S) ↔
      p ∈ projZeroLocusSet S := by
  induction p using Projectivization.ind with | h v hv =>
  rw [mapRingEquiv_mk, projZeroLocusSet_def, projZeroLocusSet_def,
    mk_mem_zeroLocus_iff_forall_smul, mk_mem_zeroLocus_iff_forall_smul]
  simp only [Subtype.forall, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h f hf c ↦ ?_, fun h f hf c' ↦ ?_⟩
  · have hsmul : τ ∘ (c • v) = τ c • (τ ∘ v) := funext fun i ↦ map_mul τ c (v i)
    have h0 := h f hf (τ c)
    rw [← hsmul, MvPolynomial.eval_map_ringEquiv] at h0
    exact (map_eq_zero τ).mp h0
  · have hsmul : τ ∘ (τ.symm c' • v) = c' • (τ ∘ v) :=
      funext fun i ↦ by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, τ.apply_symm_apply]
    rw [← hsmul, MvPolynomial.eval_map_ringEquiv, h f hf (τ.symm c'), map_zero]

/-- `mapRingEquiv τ` maps `projZeroLocusSet S` onto `projZeroLocusSet (map τ.toRingHom '' S)`. -/
@[simp]
theorem image_mapRingEquiv_projZeroLocusSet (τ : K ≃+* L) (S : Set (MvPolynomial σ K)) :
    mapRingEquiv τ '' projZeroLocusSet S =
      projZeroLocusSet (MvPolynomial.map τ.toRingHom '' S) := by
  ext q
  refine ⟨fun ⟨p, hp, hqp⟩ ↦ hqp ▸ (mapRingEquiv_mem_projZeroLocusSet_iff τ S p).mpr hp,
    fun hq ↦ ⟨(mapRingEquiv τ).symm q, ?_, (mapRingEquiv τ).apply_symm_apply q⟩⟩
  exact (mapRingEquiv_mem_projZeroLocusSet_iff τ S ((mapRingEquiv τ).symm q)).mp
    (by rwa [(mapRingEquiv τ).apply_symm_apply])

/-- Iterated coefficient conjugation satisfies `(X^{σ₁})^{σ₂} = X^{σ₁.trans σ₂}`. -/
theorem projZeroLocusSet_image_map_trans (σ₁ : K ≃+* L) (σ₂ : L ≃+* M)
    (S : Set (MvPolynomial σ K)) :
    projZeroLocusSet (MvPolynomial.map (σ₁.trans σ₂).toRingHom '' S) =
      projZeroLocusSet (MvPolynomial.map σ₂.toRingHom '' (MvPolynomial.map σ₁.toRingHom '' S)) := by
  congr 1
  rw [Set.image_image]
  exact Set.image_congr' fun f ↦ (MvPolynomial.map_map σ₁.toRingHom σ₂.toRingHom f).symm

/-- Canonical bijection
`projZeroLocusSet S ≃ projZeroLocusSet (MvPolynomial.map τ.toRingHom '' S)`. -/
@[expose] def projZeroLocusSetConjEquiv (τ : K ≃+* L) (S : Set (MvPolynomial σ K)) :
    projZeroLocusSet S ≃ projZeroLocusSet (MvPolynomial.map (τ : K →+* L) '' S) where
  toFun x := ⟨mapRingEquiv τ x.1, (mapRingEquiv_mem_projZeroLocusSet_iff τ S x.1).mpr x.2⟩
  invFun y := ⟨(mapRingEquiv τ).symm y.1,
    (mapRingEquiv_mem_projZeroLocusSet_iff τ S ((mapRingEquiv τ).symm y.1)).mp
      (by rw [(mapRingEquiv τ).apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((mapRingEquiv τ).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((mapRingEquiv τ).apply_symm_apply y.1)

/-- Coercion formula for `Projectivization.projZeroLocusSetConjEquiv`. -/
@[simp]
theorem coe_projZeroLocusSetConjEquiv_apply (τ : K ≃+* L) (S : Set (MvPolynomial σ K))
    (x : projZeroLocusSet S) :
    (projZeroLocusSetConjEquiv τ S x : ℙ L (σ → L)) = mapRingEquiv τ x.1 :=
  rfl

/-- Coercion formula for the inverse of `Projectivization.projZeroLocusSetConjEquiv`. -/
@[simp]
theorem coe_projZeroLocusSetConjEquiv_symm_apply (τ : K ≃+* L) (S : Set (MvPolynomial σ K))
    (y : projZeroLocusSet (MvPolynomial.map (τ : K →+* L) '' S)) :
    ((projZeroLocusSetConjEquiv τ S).symm y : ℙ K (σ → K)) = mapRingEquiv τ.symm y.1 :=
  rfl

/-- Conjugation equivariance of membership in `Projectivization.zeroLocus`. -/
theorem mapRingEquiv_mem_zeroLocus_iff (τ : K ≃+* L) (F : ι → MvPolynomial σ K)
    (p : ℙ K (σ → K)) :
    mapRingEquiv τ p ∈ zeroLocus (fun i ↦ MvPolynomial.map τ.toRingHom (F i)) ↔
      p ∈ zeroLocus F := by
  rw [← projZeroLocusSet_range, ← projZeroLocusSet_range,
    show (Set.range fun i ↦ MvPolynomial.map τ.toRingHom (F i)) =
      MvPolynomial.map τ.toRingHom '' Set.range F from Set.range_comp _ _]
  exact mapRingEquiv_mem_projZeroLocusSet_iff τ (Set.range F) p

/-- Canonical bijection `zeroLocus F ≃ zeroLocus (fun i ↦ MvPolynomial.map τ.toRingHom (F i))`. -/
@[expose] def zeroLocusConjEquiv (τ : K ≃+* L) (F : ι → MvPolynomial σ K) :
    zeroLocus F ≃ zeroLocus (fun i ↦ MvPolynomial.map (τ : K →+* L) (F i)) where
  toFun x := ⟨mapRingEquiv τ x.1, (mapRingEquiv_mem_zeroLocus_iff τ F x.1).mpr x.2⟩
  invFun y := ⟨(mapRingEquiv τ).symm y.1,
    (mapRingEquiv_mem_zeroLocus_iff τ F ((mapRingEquiv τ).symm y.1)).mp
      (by rw [(mapRingEquiv τ).apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((mapRingEquiv τ).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((mapRingEquiv τ).apply_symm_apply y.1)

/-- Coercion formula for `Projectivization.zeroLocusConjEquiv`. -/
@[simp]
theorem coe_zeroLocusConjEquiv_apply (τ : K ≃+* L) (F : ι → MvPolynomial σ K) (x : zeroLocus F) :
    (zeroLocusConjEquiv τ F x : ℙ L (σ → L)) = mapRingEquiv τ x.1 :=
  rfl

/-- Coercion formula for the inverse of `Projectivization.zeroLocusConjEquiv`. -/
@[simp]
theorem coe_zeroLocusConjEquiv_symm_apply (τ : K ≃+* L) (F : ι → MvPolynomial σ K)
    (y : zeroLocus (fun i ↦ MvPolynomial.map (τ : K →+* L) (F i))) :
    ((zeroLocusConjEquiv τ F).symm y : ℙ K (σ → K)) = mapRingEquiv τ.symm y.1 :=
  rfl

end ProjZeroLocusSet

/-! ### Part 4: Jacobian Smoothness of Prescribed Codimension under Field Isomorphisms -/

section JacobianSmooth

variable {K L ι σ : Type*} [Field K] [Field L] [Fintype σ]

/-- `F` is *Jacobian-smooth of codimension `c`* when every `F i` is homogeneous and at every nonzero
common zero `v : σ → K` of `F`, `(TauCeti.jacobiMatrixAt F v).rank = c`. -/
@[expose] def IsJacobianSmoothOfCodim (F : ι → MvPolynomial σ K) (c : ℕ) : Prop :=
  (∀ i, ∃ d, (F i).IsHomogeneous d) ∧
    ∀ v : σ → K, v ≠ 0 → (∀ i, MvPolynomial.eval v (F i) = 0) →
      (TauCeti.jacobiMatrixAt F v).rank = c

/-- Definitional unfolding of `Projectivization.IsJacobianSmoothOfCodim`. -/
theorem isJacobianSmoothOfCodim_def (F : ι → MvPolynomial σ K) (c : ℕ) :
    IsJacobianSmoothOfCodim F c = ((∀ i, ∃ d, (F i).IsHomogeneous d) ∧
      ∀ v : σ → K, v ≠ 0 → (∀ i, MvPolynomial.eval v (F i) = 0) →
        (TauCeti.jacobiMatrixAt F v).rank = c) :=
  rfl

private lemma rank_jacobiMatrixAt_smul_field {F : ι → MvPolynomial σ K} {d : ι → ℕ}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) {t : K} (ht : t ≠ 0) (v : σ → K) :
    (TauCeti.jacobiMatrixAt F (t • v)).rank = (TauCeti.jacobiMatrixAt F v).rank := by
  let scaleEquiv : (ι → K) ≃ₗ[K] (ι → K) :=
    { toFun := fun y i ↦ t ^ (d i - 1) * y i
      invFun := fun y i ↦ (t ^ (d i - 1))⁻¹ * y i
      left_inv := fun y ↦ funext fun i ↦ inv_mul_cancel_left₀ (pow_ne_zero _ ht) (y i)
      right_inv := fun y ↦ funext fun i ↦ mul_inv_cancel_left₀ (pow_ne_zero _ ht) (y i)
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  have hcomp : (TauCeti.jacobiMatrixAt F (t • v)).mulVecLin =
      scaleEquiv.toLinearMap.comp (TauCeti.jacobiMatrixAt F v).mulVecLin := by
    ext j i
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      TauCeti.jacobiMatrixAt_smul_apply hF, scaleEquiv, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc,
      Finset.mul_sum]
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
  exact scaleEquiv.finrank_map_eq _

/-- Projective-point criterion for `IsJacobianSmoothOfCodim` on `projZeroLocusSet (Set.range F)`. -/
theorem isJacobianSmoothOfCodim_iff_projZeroLocusSet (F : ι → MvPolynomial σ K) (c : ℕ) :
    IsJacobianSmoothOfCodim F c ↔ (∀ i, ∃ d, (F i).IsHomogeneous d) ∧
      ∀ p ∈ projZeroLocusSet (Set.range F), (TauCeti.jacobiMatrixAt F p.rep).rank = c := by
  refine and_congr_right fun hhom ↦ ?_
  choose d hd using hhom
  have hS : ∀ f ∈ Set.range F, ∃ k, f.IsHomogeneous k := by
    rintro _ ⟨i, rfl⟩
    exact ⟨d i, hd i⟩
  refine ⟨fun h p hp ↦ h p.rep p.rep_ne_zero fun i ↦
    (mem_projZeroLocusSet_iff_eval_rep hS p).mp hp (F i) ⟨i, rfl⟩, fun h v hv hFv ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K v hv
  have hmem : mk K v hv ∈ projZeroLocusSet (Set.range F) := by
    rw [mk_mem_projZeroLocusSet_iff hS hv]
    rintro _ ⟨i, rfl⟩
    exact hFv i
  have hrep := h (mk K v hv) hmem
  rwa [← hu, Units.smul_def, rank_jacobiMatrixAt_smul_field hd u.ne_zero v] at hrep

/-- Complete-intersection rank-inequality criterion for `c = Fintype.card ι`. -/
theorem isJacobianSmoothOfCodim_card_iff_le [Fintype ι] (F : ι → MvPolynomial σ K) :
    IsJacobianSmoothOfCodim F (Fintype.card ι) ↔ (∀ i, ∃ d, (F i).IsHomogeneous d) ∧
      ∀ v : σ → K, v ≠ 0 → (∀ i, MvPolynomial.eval v (F i) = 0) →
        Fintype.card ι ≤ (TauCeti.jacobiMatrixAt F v).rank := by
  refine and_congr_right fun _ ↦ forall₃_congr fun v _ _ ↦ ?_
  have hle : (TauCeti.jacobiMatrixAt F v).rank ≤ Fintype.card ι := by
    rw [← Matrix.rank_transpose]
    exact (TauCeti.jacobiMatrixAt F v)ᵀ.rank_le_card_width
  omega

/-- Complete-intersection surjectivity criterion for `c = Fintype.card ι`. -/
theorem isJacobianSmoothOfCodim_card_iff_surjective [Fintype ι] (F : ι → MvPolynomial σ K) :
    IsJacobianSmoothOfCodim F (Fintype.card ι) ↔ (∀ i, ∃ d, (F i).IsHomogeneous d) ∧
      ∀ v : σ → K, v ≠ 0 → (∀ i, MvPolynomial.eval v (F i) = 0) →
        Function.Surjective (TauCeti.jacobiMatrixAt F v).mulVec :=
  and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ Matrix.mulVec_surjective_iff_rank_eq_card.symm

/-- Single-equation hypersurface criterion (`[Unique ι]`, `c = 1`). -/
theorem isJacobianSmoothOfCodim_one_unique_iff [Unique ι] (F : ι → MvPolynomial σ K) :
    IsJacobianSmoothOfCodim F 1 ↔ (∃ d, (F default).IsHomogeneous d) ∧
      ∀ v : σ → K, v ≠ 0 → MvPolynomial.eval v (F default) = 0 →
        ∃ j : σ, MvPolynomial.eval v (MvPolynomial.pderiv j (F default)) ≠ 0 := by
  rw [← Fintype.card_unique (α := ι), isJacobianSmoothOfCodim_card_iff_surjective]
  exact and_congr Unique.forall_iff (forall₂_congr fun _ _ ↦ imp_congr Unique.forall_iff
    TauCeti.mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero)

private lemma isJacobianSmoothOfCodim_of_ringEquiv (τ : K ≃+* L) {F : ι → MvPolynomial σ K}
    {c : ℕ} (hF : IsJacobianSmoothOfCodim (fun i ↦ MvPolynomial.map τ.toRingHom (F i)) c) :
    IsJacobianSmoothOfCodim F c := by
  refine ⟨fun i ↦ ?_, fun v hv hFv ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hF.1 i
    exact ⟨d, (MvPolynomial.isHomogeneous_map_ringEquiv_iff τ).mp hd⟩
  · have hw : τ ∘ v ≠ 0 := fun h0 ↦ hv (funext fun j ↦
      τ.injective (by
        simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun h0 j))
    have hFw : ∀ i, MvPolynomial.eval (τ ∘ v) (MvPolynomial.map τ.toRingHom (F i)) = 0 := fun i ↦ by
      rw [MvPolynomial.eval_map_ringEquiv, hFv i, map_zero]
    rw [← MvPolynomial.rank_jacobiMatrixAt_map_ringEquiv τ F v]
    exact hF.2 (τ ∘ v) hw hFw

/-- Invariance of `IsJacobianSmoothOfCodim` under any field isomorphism `τ : K ≃+* L`. -/
@[simp]
theorem isJacobianSmoothOfCodim_map_ringEquiv_iff (τ : K ≃+* L) (F : ι → MvPolynomial σ K)
    (c : ℕ) :
    IsJacobianSmoothOfCodim (fun i ↦ MvPolynomial.map (τ : K →+* L) (F i)) c ↔
      IsJacobianSmoothOfCodim F c := by
  refine ⟨isJacobianSmoothOfCodim_of_ringEquiv τ, fun hF ↦ isJacobianSmoothOfCodim_of_ringEquiv
    τ.symm ?_⟩
  have hmap : (fun i ↦ MvPolynomial.map τ.symm.toRingHom (MvPolynomial.map (τ : K →+* L) (F i))) =
      F := funext fun i ↦ by
    have hcomp : τ.symm.toRingHom.comp (τ : K →+* L) = RingHom.id K :=
      RingHom.ext fun x ↦ τ.symm_apply_apply x
    rw [MvPolynomial.map_map, hcomp, MvPolynomial.map_id]
  rwa [hmap]

end JacobianSmooth

end Projectivization

/-! ### Part 5: Group Actions, Conjugation of Automorphisms, Fixed Points, and Orbit Quotients -/

namespace Subgroup

/-- A permutation subgroup `G ≤ Equiv.Perm X` acts freely on `X` (`IsCancelSMul G X`) iff every
`g ∈ G` with `g ≠ 1` has `Function.fixedPoints g = ∅`. -/
theorem isCancelSMul_perm_iff_fixedPoints_eq_empty {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    IsCancelSMul G X ↔ ∀ g ∈ G, g ≠ 1 → Function.fixedPoints g = ∅ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  refine ⟨fun h g hg hg1 ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hg1 (congrArg Subtype.val (h ⟨g, hg⟩ x hx)), fun h ⟨g, hg⟩ x hx ↦ ?_⟩
  by_contra hg1
  have hx_mem : x ∈ Function.fixedPoints g := hx
  rw [h g hg (fun heq ↦ hg1 (Subtype.ext heq))] at hx_mem
  exact Set.notMem_empty x hx_mem

end Subgroup

namespace Equiv

variable {X Y : Type*}

private lemma mem_fixedPoints_permCongr_iff (e : X ≃ Y) (g : Equiv.Perm X) (x : X) :
    e x ∈ Function.fixedPoints (e.permCongr g) ↔ x ∈ Function.fixedPoints g := by
  simp [Function.IsFixedPt]

/-- `e : X ≃ Y` maps `Function.fixedPoints g` onto `Function.fixedPoints (e.permCongr g)`. -/
@[simp]
theorem image_fixedPoints_permCongr (e : X ≃ Y) (g : Equiv.Perm X) :
    e '' Function.fixedPoints g = Function.fixedPoints (e.permCongr g) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_fixedPoints_permCongr_iff e g x).mpr hx,
    fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  exact (mem_fixedPoints_permCongr_iff e g (e.symm y)).mp (by rwa [e.apply_symm_apply])

/-- Canonical bijection `Function.fixedPoints g ≃ Function.fixedPoints (e.permCongr g)`. -/
@[expose] def fixedPointsEquivPermCongr (e : X ≃ Y) (g : Equiv.Perm X) :
    Function.fixedPoints g ≃ Function.fixedPoints (e.permCongr g) where
  toFun x := ⟨e x.1, by simp [Function.IsFixedPt, show g x.1 = x.1 from x.2]⟩
  invFun y := ⟨e.symm y.1, e.injective ((y.2 : e (g (e.symm y.1)) = y.1).trans
    (e.apply_symm_apply y.1).symm)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Coercion formula for `Equiv.fixedPointsEquivPermCongr`. -/
@[simp]
theorem coe_fixedPointsEquivPermCongr_apply (e : X ≃ Y) (g : Equiv.Perm X)
    (x : Function.fixedPoints g) : (fixedPointsEquivPermCongr e g x : Y) = e x.1 :=
  rfl

/-- Coercion formula for the inverse of `Equiv.fixedPointsEquivPermCongr`. -/
@[simp]
theorem coe_fixedPointsEquivPermCongr_symm_apply (e : X ≃ Y) (g : Equiv.Perm X)
    (y : Function.fixedPoints (e.permCongr g)) :
    ((fixedPointsEquivPermCongr e g).symm y : X) = e.symm y.1 :=
  rfl

/-- `e.permCongr g` is fixed-point-free if and only if `g` is fixed-point-free. -/
@[simp]
theorem fixedPoints_permCongr_eq_empty_iff (e : X ≃ Y) (g : Equiv.Perm X) :
    Function.fixedPoints (e.permCongr g) = ∅ ↔ Function.fixedPoints g = ∅ := by
  rw [← image_fixedPoints_permCongr, Set.image_eq_empty]

/-- `G ≤ Equiv.Perm X` acts freely on `X` iff `G.map e.permCongrHom.toMonoidHom` acts freely. -/
@[simp]
theorem isCancelSMul_map_permCongrHom_iff (e : X ≃ Y) (G : Subgroup (Equiv.Perm X)) :
    IsCancelSMul (G.map (e.permCongrHom : Equiv.Perm X →* Equiv.Perm Y)) Y ↔ IsCancelSMul G X := by
  rw [Subgroup.isCancelSMul_perm_iff_fixedPoints_eq_empty,
    Subgroup.isCancelSMul_perm_iff_fixedPoints_eq_empty]
  refine ⟨fun h g hg hg1 ↦ ?_, ?_⟩
  · have hne : e.permCongr g ≠ 1 := fun h1 ↦ hg1 <| e.permCongrHom.injective <| by
      rw [map_one, Equiv.permCongrHom_coe, h1]
    exact (fixedPoints_permCongr_eq_empty_iff e g).mp (h (e.permCongr g) ⟨g, hg, rfl⟩ hne)
  · rintro h _ ⟨g, hg, rfl⟩ hne
    exact (fixedPoints_permCongr_eq_empty_iff e g).mpr
      (h g hg fun hg0 ↦ hne (by rw [hg0, map_one]))

/-- Orbit-quotient bijection `X / G ≃ Y / (e G e⁻¹)` induced by `e : X ≃ Y`. -/
@[expose] def orbitQuotientConjEquiv (e : X ≃ Y) (G : Subgroup (Equiv.Perm X)) :
    MulAction.orbitRel.Quotient G X ≃
      MulAction.orbitRel.Quotient (G.map (e.permCongrHom : Equiv.Perm X →* Equiv.Perm Y)) Y where
  toFun := Quotient.map' e fun a b ⟨⟨g, hg⟩, hh⟩ ↦ by
    dsimp at hh
    refine ⟨⟨e.permCongr g, ⟨g, hg, rfl⟩⟩, ?_⟩
    change e.permCongr g (e b) = e a
    rw [Equiv.permCongr_apply, e.symm_apply_apply, ← hh]
  invFun := Quotient.map' e.symm fun a b ⟨⟨_, ⟨g, hg, rfl⟩⟩, hh⟩ ↦ by
    dsimp at hh
    have hh' : e.permCongr g b = a := hh
    rw [Equiv.permCongr_apply] at hh'
    exact ⟨⟨g, hg⟩, e.injective (by change e (g (e.symm b)) = _; rw [hh', e.apply_symm_apply])⟩
  left_inv q := Quotient.inductionOn' q fun x ↦ congrArg Quotient.mk'' (e.symm_apply_apply x)
  right_inv q := Quotient.inductionOn' q fun y ↦ congrArg Quotient.mk'' (e.apply_symm_apply y)

/-- Quotient projection compatibility for `Equiv.orbitQuotientConjEquiv`. -/
@[simp]
theorem orbitQuotientConjEquiv_mk (e : X ≃ Y) (G : Subgroup (Equiv.Perm X)) (x : X) :
    orbitQuotientConjEquiv e G (Quotient.mk'' x) = Quotient.mk'' (e x) :=
  rfl

/-- Quotient projection compatibility for the inverse of `Equiv.orbitQuotientConjEquiv`. -/
@[simp]
theorem orbitQuotientConjEquiv_symm_mk (e : X ≃ Y) (G : Subgroup (Equiv.Perm X)) (y : Y) :
    (orbitQuotientConjEquiv e G).symm (Quotient.mk'' y) = Quotient.mk'' (e.symm y) :=
  rfl

/-- Equivariant invariance of freeness (`IsCancelSMul`) along a bijection `e : X ≃ Y`. -/
theorem isCancelSMul_iff_of_smul {H : Type*} [Group H] [MulAction H X] [MulAction H Y]
    (e : X ≃ Y) (he : ∀ (h : H) (x : X), e (h • x) = h • e x) :
    IsCancelSMul H X ↔ IsCancelSMul H Y := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq, isCancelSMul_iff_eq_one_of_smul_eq]
  refine ⟨fun hX h y hy ↦ hX h (e.symm y) (e.injective (by rw [he, e.apply_symm_apply, hy])),
    fun hY h x hx ↦ hY h (e x) (by rw [← he, hx])⟩

/-- Orbit-quotient bijection `X / H ≃ Y / H` induced by an `H`-equivariant bijection `e : X ≃ Y`. -/
@[expose] def orbitQuotientEquivOfSMul {H : Type*} [Group H] [MulAction H X] [MulAction H Y]
    (e : X ≃ Y) (he : ∀ (h : H) (x : X), e (h • x) = h • e x) :
    MulAction.orbitRel.Quotient H X ≃ MulAction.orbitRel.Quotient H Y where
  toFun := Quotient.map' e fun a b ⟨h, hh⟩ ↦ by
    dsimp at hh
    exact ⟨h, by dsimp; rw [← hh, he]⟩
  invFun := Quotient.map' e.symm fun a b ⟨h, hh⟩ ↦ by
    dsimp at hh
    exact ⟨h, e.injective (by dsimp; rw [he, e.apply_symm_apply, e.apply_symm_apply, hh])⟩
  left_inv q := Quotient.inductionOn' q fun x ↦ congrArg Quotient.mk'' (e.symm_apply_apply x)
  right_inv q := Quotient.inductionOn' q fun y ↦ congrArg Quotient.mk'' (e.apply_symm_apply y)

/-- Quotient projection compatibility for `Equiv.orbitQuotientEquivOfSMul`. -/
@[simp]
theorem orbitQuotientEquivOfSMul_mk {H : Type*} [Group H] [MulAction H X] [MulAction H Y]
    (e : X ≃ Y) (he : ∀ (h : H) (x : X), e (h • x) = h • e x) (x : X) :
    orbitQuotientEquivOfSMul e he (Quotient.mk'' x) = Quotient.mk'' (e x) :=
  rfl

/-- Quotient projection compatibility for the inverse of `Equiv.orbitQuotientEquivOfSMul`. -/
@[simp]
theorem orbitQuotientEquivOfSMul_symm_mk {H : Type*} [Group H] [MulAction H X] [MulAction H Y]
    (e : X ≃ Y) (he : ∀ (h : H) (x : X), e (h • x) = h • e x) (y : Y) :
    (orbitQuotientEquivOfSMul e he).symm (Quotient.mk'' y) = Quotient.mk'' (e.symm y) :=
  rfl

end Equiv

/-! ### Part 6: Concrete `[Nontrivial]` Witnesses over `ℂ` and `ℚ` -/

namespace Projectivization

open MvPolynomial

private lemma toRingHom_starRingAut_complex :
    ((starRingAut : ℂ ≃+* ℂ) : ℂ →+* ℂ) = starRingEnd ℂ :=
  RingHom.ext fun _ ↦ rfl

/-- The twisted Fermat quadric `X₀² + i X₁² + X₂² ∈ ℂ[X₀, X₁, X₂]` in `ℙ²_ℂ`. -/
@[expose] noncomputable def twistedQuadricComplex : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 2 + C Complex.I * X 1 ^ 2 + X 2 ^ 2

/-- Unfolding identity for `Projectivization.twistedQuadricComplex`. -/
theorem twistedQuadricComplex_def :
    twistedQuadricComplex = (X 0 ^ 2 + C Complex.I * X 1 ^ 2 + X 2 ^ 2 : MvPolynomial (Fin 3) ℂ) :=
  rfl

private lemma isHomogeneous_twistedQuadricComplex : twistedQuadricComplex.IsHomogeneous 2 := by
  rw [twistedQuadricComplex_def]
  exact ((isHomogeneous_X_pow (0 : Fin 3) 2).add
    (isHomogeneous_C_mul_X_pow Complex.I (1 : Fin 3) 2)).add (isHomogeneous_X_pow (2 : Fin 3) 2)

/-- Complex conjugation `starRingEnd ℂ` genuinely changes `twistedQuadricComplex`. -/
theorem map_starRingEnd_twistedQuadricComplex_ne_self :
    MvPolynomial.map (starRingEnd ℂ) twistedQuadricComplex ≠ twistedQuadricComplex := fun heq ↦ by
  have hev := congrArg (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)) heq
  have hleft : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)
      (MvPolynomial.map (starRingEnd ℂ) twistedQuadricComplex) = -Complex.I := by
    simp [twistedQuadricComplex_def]
  have hright : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) twistedQuadricComplex = Complex.I := by
    simp [twistedQuadricComplex_def]
  rw [hleft, hright] at hev
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination -hev)

/-- Complex conjugation genuinely moves the projective zero locus of `twistedQuadricComplex` in
`ℙ²_ℂ` (`[1 : 1 + i : 1]` lies on the locus but not on its conjugate). -/
theorem projZeroLocusSet_twistedQuadricComplex_ne_conj :
    projZeroLocusSet ({twistedQuadricComplex} : Set (MvPolynomial (Fin 3) ℂ)) ≠
      projZeroLocusSet (MvPolynomial.map (starRingEnd ℂ) ''
        ({twistedQuadricComplex} : Set (MvPolynomial (Fin 3) ℂ))) := by
  -- Step 1: Verify homogeneity of `{twistedQuadricComplex}` and its conjugate singleton.
  have hv : (![1, 1 + Complex.I, 1] : Fin 3 → ℂ) ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by norm_num⟩
  have hS : ∀ f ∈ ({twistedQuadricComplex} : Set (MvPolynomial (Fin 3) ℂ)),
      ∃ d, f.IsHomogeneous d := fun _ hf ↦
    ⟨2, (Set.mem_singleton_iff.mp hf) ▸ isHomogeneous_twistedQuadricComplex⟩
  have hS_conj : ∀ f ∈ MvPolynomial.map (starRingEnd ℂ) ''
      ({twistedQuadricComplex} : Set (MvPolynomial (Fin 3) ℂ)), ∃ d, f.IsHomogeneous d := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨2, ((Set.mem_singleton_iff.mp hf) ▸ isHomogeneous_twistedQuadricComplex).map _⟩
  -- Step 2: Show `[1 : 1 + i : 1]` lies on the quadric but not on its complex conjugate.
  have h2 : Matrix.vecCons (1 : ℂ) ![1 + Complex.I, 1] 2 = 1 := rfl
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmem : mk ℂ ![1, 1 + Complex.I, 1] hv ∈ projZeroLocusSet {twistedQuadricComplex} := by
    rw [mk_mem_projZeroLocusSet_iff hS hv, Set.forall_mem_singleton, twistedQuadricComplex_def]
    simp only [map_add, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      h2]
    linear_combination (2 + Complex.I) * hi2
  have hnotmem : mk ℂ ![1, 1 + Complex.I, 1] hv ∉
      projZeroLocusSet (MvPolynomial.map (starRingEnd ℂ) '' {twistedQuadricComplex}) := by
    rw [mk_mem_projZeroLocusSet_iff hS_conj hv, Set.forall_mem_image, Set.forall_mem_singleton,
      twistedQuadricComplex_def]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C, Complex.conj_I,
      map_neg, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
    intro h0
    have h4 : (4 : ℂ) = 0 := by linear_combination h0 + (2 + Complex.I) * hi2
    norm_num at h4
  exact fun heq ↦ hnotmem (heq ▸ hmem)

/-- `twistedQuadricComplex` is Jacobian-smooth of codimension `1` in `ℙ²_ℂ`. -/
theorem isJacobianSmoothOfCodim_twistedQuadricComplex :
    IsJacobianSmoothOfCodim (fun _ : Unit ↦ twistedQuadricComplex) 1 := by
  rw [isJacobianSmoothOfCodim_one_unique_iff]
  refine ⟨⟨2, isHomogeneous_twistedQuadricComplex⟩, fun v hv _ ↦ ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  refine ⟨j, ?_⟩
  fin_cases j <;> dsimp at hj ⊢ <;> rw [twistedQuadricComplex_def]
  · simp [pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), hj]
  · simp [pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), hj, Complex.I_ne_zero]
  · simp [pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), hj]

/-- The complex-conjugate quadric is also Jacobian-smooth of codimension `1` in `ℙ²_ℂ`. -/
theorem isJacobianSmoothOfCodim_conj_twistedQuadricComplex :
    IsJacobianSmoothOfCodim
      (fun _ : Unit ↦ MvPolynomial.map (starRingEnd ℂ) twistedQuadricComplex) 1 := by
  rw [← toRingHom_starRingAut_complex, isJacobianSmoothOfCodim_map_ringEquiv_iff]
  exact isJacobianSmoothOfCodim_twistedQuadricComplex

/-- The singular quadric cone `X₀² - X₁² ∈ ℂ[X₀, X₁, X₂]` in `ℙ²_ℂ`. -/
@[expose] noncomputable def singularConeComplex : MvPolynomial (Fin 3) ℂ := X 0 ^ 2 - X 1 ^ 2

/-- Unfolding identity for `Projectivization.singularConeComplex`. -/
theorem singularConeComplex_def :
    singularConeComplex = (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) :=
  rfl

/-- `singularConeComplex` (`X₀² - X₁²`) fails `IsJacobianSmoothOfCodim ... 1` at `[0 : 0 : 1]`. -/
theorem not_isJacobianSmoothOfCodim_singularConeComplex :
    ¬ IsJacobianSmoothOfCodim (fun _ : Unit ↦ singularConeComplex) 1 := by
  rw [isJacobianSmoothOfCodim_one_unique_iff]
  rintro ⟨_, hsm⟩
  have hv : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := Function.ne_iff.mpr ⟨2, by norm_num⟩
  obtain ⟨j, hj⟩ := hsm ![0, 0, 1] hv (by simp [singularConeComplex_def])
  fin_cases j <;> dsimp at hj <;> apply hj <;> rw [singularConeComplex_def]
  · simp [pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  · simp [pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  · simp [pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]

/-- The complex-conjugate singular cone also fails `IsJacobianSmoothOfCodim ... 1`. -/
theorem not_isJacobianSmoothOfCodim_conj_singularConeComplex :
    ¬ IsJacobianSmoothOfCodim
      (fun _ : Unit ↦ MvPolynomial.map (starRingEnd ℂ) singularConeComplex) 1 := by
  rw [← toRingHom_starRingAut_complex, isJacobianSmoothOfCodim_map_ringEquiv_iff]
  exact not_isJacobianSmoothOfCodim_singularConeComplex

/-- Quarter-turn projective involution `[x₀ : x₁] ↦ [-x₁ : x₀]` on `ℙ ℚ (Fin 2 → ℚ)`. -/
@[expose] def quarterTurnProjPermRat : Equiv.Perm (ℙ ℚ (Fin 2 → ℚ)) := by
  let L : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![-v 1, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hL_inv : ∀ v : Fin 2 → ℚ, L (L v) = (-1 : ℚ) • v := fun v ↦ by
    ext i
    fin_cases i <;> simp [L]
  have hL_inj : Function.Injective L := fun _ _ huv ↦ smul_right_injective (Fin 2 → ℚ)
    (by norm_num : (-1 : ℚ) ≠ 0) (by dsimp; rw [← hL_inv, ← hL_inv, huv])
  have hinv : Function.Involutive (Projectivization.map L hL_inj) := fun p ↦ by
    induction p using Projectivization.ind with
    | h v _ =>
      rw [map_mk, map_mk, mk_eq_mk_iff']
      exact ⟨-1, (hL_inv v).symm⟩
  exact ⟨Projectivization.map L hL_inj, Projectivization.map L hL_inj, hinv, hinv⟩

private lemma quarterTurnProjPermRat_mk (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    ∃ h', quarterTurnProjPermRat (mk ℚ v hv) = mk ℚ ![-v 1, v 0] h' :=
  ⟨_, rfl⟩

/-- Coordinate-swap projective involution `[x₀ : x₁] ↦ [x₁ : x₀]` on `ℙ ℚ (Fin 2 → ℚ)`. -/
@[expose] def swapProjPermRat : Equiv.Perm (ℙ ℚ (Fin 2 → ℚ)) := by
  let S : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![v 1, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hS_inv : ∀ v : Fin 2 → ℚ, S (S v) = v := fun v ↦ by
    ext i
    fin_cases i <;> simp [S]
  have hS_inj : Function.Injective S := Function.Involutive.injective hS_inv
  have hinv : Function.Involutive (Projectivization.map S hS_inj) := fun p ↦ by
    induction p using Projectivization.ind with | h v _ => simp [map_mk, hS_inv]
  exact ⟨Projectivization.map S hS_inj, Projectivization.map S hS_inj, hinv, hinv⟩

private lemma swapProjPermRat_mk (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    ∃ h', swapProjPermRat (mk ℚ v hv) = mk ℚ ![v 1, v 0] h' :=
  ⟨_, rfl⟩

/-- Concrete separation witness on `ℙ ℚ (Fin 2 → ℚ)`: nontrivial permutation subgroups acting
freely (`IsCancelSMul`) vs non-freely (`¬ IsCancelSMul`). -/
theorem exists_free_and_nonfree_perm_subgroup_proj_rat :
    ∃ G₁ G₂ : Subgroup (Equiv.Perm (ℙ ℚ (Fin 2 → ℚ))), G₁ ≠ ⊥ ∧ G₂ ≠ ⊥ ∧
      IsCancelSMul G₁ (ℙ ℚ (Fin 2 → ℚ)) ∧ ¬ IsCancelSMul G₂ (ℙ ℚ (Fin 2 → ℚ)) := by
  -- Step 1: Verify nontriviality of both generators by evaluating at `[1 : 0]`.
  have hv10 : (![1, 0] : Fin 2 → ℚ) ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num⟩
  have hq_ne_one : quarterTurnProjPermRat ≠ 1 := fun h1 ↦ by
    have hp : quarterTurnProjPermRat (mk ℚ ![1, 0] hv10) = mk ℚ ![1, 0] hv10 :=
      congrArg (fun g : Equiv.Perm (ℙ ℚ (Fin 2 → ℚ)) ↦ g (mk ℚ ![1, 0] hv10)) h1
    obtain ⟨_, hmk⟩ := quarterTurnProjPermRat_mk ![1, 0] hv10
    rw [hmk, mk_eq_mk_iff'] at hp
    rcases hp with ⟨c, hc⟩
    simpa using congrFun hc (1 : Fin 2)
  have hs_ne_one : swapProjPermRat ≠ 1 := fun h1 ↦ by
    have hp : swapProjPermRat (mk ℚ ![1, 0] hv10) = mk ℚ ![1, 0] hv10 :=
      congrArg (fun g : Equiv.Perm (ℙ ℚ (Fin 2 → ℚ)) ↦ g (mk ℚ ![1, 0] hv10)) h1
    obtain ⟨_, hmk⟩ := swapProjPermRat_mk ![1, 0] hv10
    rw [hmk, mk_eq_mk_iff'] at hp
    rcases hp with ⟨c, hc⟩
    simpa using congrFun hc (1 : Fin 2)
  have hq_sq : quarterTurnProjPermRat ^ (2 : ℤ) = 1 := by
    change quarterTurnProjPermRat ^ (2 : ℕ) = 1
    rw [sq]
    ext p
    exact quarterTurnProjPermRat.left_inv p
  refine ⟨Subgroup.zpowers quarterTurnProjPermRat, Subgroup.zpowers swapProjPermRat,
    fun hbot ↦ hq_ne_one (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers _)),
    fun hbot ↦ hs_ne_one (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers _)), ?_, ?_⟩
  -- Step 2: Prove `zpowers quarterTurnProjPermRat` acts freely since `1 + c ^ 2 > 0` in `ℚ`.
  · rw [Subgroup.isCancelSMul_perm_iff_fixedPoints_eq_empty]
    rintro g ⟨n, hn⟩ hg1
    dsimp at hn
    subst hn
    have hg_eq : quarterTurnProjPermRat ^ n = quarterTurnProjPermRat := by
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact False.elim (hg1 (by rw [zpow_mul, hq_sq, one_zpow]))
      · rw [zpow_add_one, zpow_mul, hq_sq, one_zpow, one_mul]
    rw [hg_eq]
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    induction p using Projectivization.ind with | h v hv =>
    change quarterTurnProjPermRat (mk ℚ v hv) = mk ℚ v hv at hp
    obtain ⟨_, hmk⟩ := quarterTurnProjPermRat_mk v hv
    rw [hmk, mk_eq_mk_iff'] at hp
    rcases hp with ⟨c, hc⟩
    have hc0 : c * v 0 = -v 1 := by simpa using congrFun hc (0 : Fin 2)
    have hc1 : c * v 1 = v 0 := by simpa using congrFun hc (1 : Fin 2)
    have hv0 : (1 + c ^ 2) * v 0 = 0 := by linear_combination c * hc0 - hc1
    have hv0_eq : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left (by positivity)
    rw [hv0_eq, mul_zero] at hc0
    have hv1_eq : v 1 = 0 := neg_eq_zero.mp hc0.symm
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  -- Step 3: Prove `zpowers swapProjPermRat` does not act freely, as it fixes `[1 : 1]`.
  · rw [Subgroup.isCancelSMul_perm_iff_fixedPoints_eq_empty]
    intro hall
    have hv11 : (![1, 1] : Fin 2 → ℚ) ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num⟩
    have hfix : mk ℚ ![1, 1] hv11 ∈ Function.fixedPoints swapProjPermRat := by
      change swapProjPermRat (mk ℚ ![1, 1] hv11) = mk ℚ ![1, 1] hv11
      obtain ⟨_, hmk⟩ := swapProjPermRat_mk ![1, 1] hv11
      rw [hmk, mk_eq_mk_iff']
      exact ⟨1, by ext i; fin_cases i <;> simp⟩
    have hemp := hall swapProjPermRat (Subgroup.mem_zpowers _) hs_ne_one
    rw [hemp] at hfix
    exact Set.notMem_empty _ hfix

end Projectivization
