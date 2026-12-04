module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.LinearAlgebra.GeneralLinearGroup.ParabolicSubgroup
public import PaperLib.NumberTheory.ShimuraVariety.GL2Subgroup
public import TauCeti.GroupTheory.Solvable

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Zariski Closure, Solvability Persistence, Metabelian Borels, and Semisimple Triviality in GL

This module develops the polynomial Zariski closure inside `Matrix.GeneralLinearGroup ι R` and
coordinate-free `LinearMap.GeneralLinearGroup R M` over an arbitrary commutative ring $R$, proves
persistence of commutators, derived series, and solvability under Zariski closure, establishes
metabelianness of upper-triangular Borel subgroups in $\mathrm{GL}_2(R)$, $\mathrm{SL}_2(R)$, and
indexed products $\mathrm{SL}_2(R)^\iota$, and proves solvable-semisimple triviality and
finite-index finiteness corollaries.

## Main declarations

- `Matrix.GeneralLinearGroup.coordEval`, `Matrix.GeneralLinearGroup.vanishingIdeal`,
  `Matrix.GeneralLinearGroup.zariskiClosure`, `Matrix.GeneralLinearGroup.zariskiClosureSubgroup`:
  coordinate-ring evaluation on $\mathrm{GL}_\iota(R)$ (matrix entries and inverse determinant),
  vanishing ideal, Zariski closure operator, and Zariski-closed subgroup construction.
- `Matrix.GeneralLinearGroup.image_zariskiClosure_subset_of_pullback`,
  `Matrix.GeneralLinearGroup.conj_zariskiClosure`,
  `Matrix.GeneralLinearGroup.reindexEquiv_zariskiClosure`: polynomial pullback continuity,
  conjugation equivariance, and coordinate-reindexing equivariance of Zariski closure.
- `Matrix.GeneralLinearGroup.commutator_zariskiClosureSubgroup_le`,
  `Matrix.GeneralLinearGroup.map_derivedSeries_zariskiClosureSubgroup_le`,
  `Matrix.GeneralLinearGroup.derivedSeries_zariskiClosureSubgroup_eq_bot_iff`,
  `Matrix.GeneralLinearGroup.derivedWord_zariskiClosureSubgroup_eq_one`,
  `Matrix.GeneralLinearGroup.isSolvable_zariskiClosureSubgroup_iff`,
  `Matrix.GeneralLinearGroup.isMulCommutative_zariskiClosureSubgroup`: persistence of commutators,
  derived series, derived words, solvability, abelianness, and metabelianness under Zariski closure.
- `LinearMap.GeneralLinearGroup.zariskiClosureOfBasis`,
  `LinearMap.GeneralLinearGroup.zariskiClosureOfBasis_eq`,
  `LinearMap.GeneralLinearGroup.zariskiClosure`,
  `LinearMap.GeneralLinearGroup.zariskiClosureSubgroup`,
  `LinearMap.GeneralLinearGroup.derivedSeries_zariskiClosureSubgroup_eq_bot_iff`,
  `LinearMap.GeneralLinearGroup.isSolvable_zariskiClosureSubgroup_iff`: basis-independent Zariski
  closure and solvability persistence on finitely generated free modules.
- `Matrix.GeneralLinearGroup.derivedSeries_upperTriangularSubgroup_two`,
  `Matrix.GeneralLinearGroup.isSolvable_upperTriangularSubgroup`,
  `Matrix.GeneralLinearGroup.map_toLin_upperTriangularSubgroup`,
  `Matrix.SpecialLinearGroup.upperTriangularSubgroup`,
  `Matrix.SpecialLinearGroup.derivedSeries_upperTriangularSubgroup_two`,
  `Matrix.SpecialLinearGroup.piUpperTriangularSL2`,
  `Matrix.SpecialLinearGroup.derivedSeries_piUpperTriangularSL2_two`: metabelianness and
  solvability of upper-triangular subgroups in $\mathrm{GL}_2(R)$, $\mathrm{SL}_2(R)$, and
  $\mathrm{SL}_2(R)^\iota$, and identification with
  `LinearMap.GeneralLinearGroup.submoduleStabilizer` of the standard line in $R^2$.
- `Group.subsingleton_of_isSolvable_of_derivedSeries_one_eq_top`,
  `Group.subsingleton_of_isSolvable_of_no_nontrivial_abelian_normal`,
  `Group.eq_bot_and_finite_of_isSolvable_of_derivedSeries_one_eq_top`,
  `Group.eq_bot_and_finite_of_isSolvable_of_no_nontrivial_abelian_normal`,
  `Matrix.GeneralLinearGroup.eq_bot_and_finite_of_isSolvable_zariskiClosure`,
  `LinearMap.GeneralLinearGroup.eq_bot_and_finite_of_isSolvable_zariskiClosure`: solvable
  semisimple triviality and finite-index finiteness corollaries for Zariski closures.
- Concrete nontrivial witnesses over $\mathbb{Q}$:
  `Matrix.GeneralLinearGroup.derivedSeries_upperTriangularSubgroup_one_ne_bot_rat`,
  `Matrix.GeneralLinearGroup.strict_lt_zariskiClosureSubgroup_zpowers_shear_rat`, and
  `Matrix.SpecialLinearGroup.isPerfect_and_not_isSolvable_fin_two_rat`.
-/

@[expose] public section

open scoped commutatorElement

/-! ## 1. Polynomial Zariski Closure in `Matrix.GeneralLinearGroup` -/

namespace Matrix.GeneralLinearGroup

section ZariskiClosure

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Evaluation of the affine coordinate ring `MvPolynomial (ι × ι ⊕ Unit) R` of $\mathrm{GL}_\iota$
at a matrix $g \in \mathrm{GL}_\iota(R)$, sending `X (Sum.inl (i, j))` to $g_{i, j}$ and
`X (Sum.inr ())` to $(\det g)^{-1}$. -/
noncomputable def coordEval (g : GL ι R) : MvPolynomial (ι × ι ⊕ Unit) R →+* R :=
  MvPolynomial.eval
    (Sum.elim (fun p : ι × ι ↦ (g : Matrix ι ι R) p.1 p.2) (fun _ ↦ ((g.det⁻¹ : Rˣ) : R)))

theorem coordEval_def (g : GL ι R) :
    coordEval g = MvPolynomial.eval
      (Sum.elim (fun p : ι × ι ↦ (g : Matrix ι ι R) p.1 p.2) (fun _ ↦ ((g.det⁻¹ : Rˣ) : R))) :=
  rfl

@[simp, grind =]
theorem coordEval_X_inl (g : GL ι R) (i j : ι) :
    coordEval g (MvPolynomial.X (Sum.inl (i, j))) = (g : Matrix ι ι R) i j := by
  simp [coordEval]

@[simp, grind =]
theorem coordEval_X_inr (g : GL ι R) :
    coordEval g (MvPolynomial.X (Sum.inr ())) = ((g.det⁻¹ : Rˣ) : R) := by
  simp [coordEval]

@[simp, grind =]
theorem coordEval_C (g : GL ι R) (r : R) :
    coordEval g (MvPolynomial.C r) = r := by
  simp [coordEval]

/-- The ideal of polynomials in `MvPolynomial (ι × ι ⊕ Unit) R` vanishing on every matrix in
`S ⊆ GL ι R`. -/
def vanishingIdeal (S : Set (GL ι R)) : Ideal (MvPolynomial (ι × ι ⊕ Unit) R) where
  carrier := {p | ∀ g ∈ S, coordEval g p = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {p q} hp hq g hg := by
    change coordEval g (p + q) = 0
    rw [map_add, hp g hg, hq g hg, add_zero]
  smul_mem' c {p} hp g hg := by
    change coordEval g (c * p) = 0
    rw [map_mul, hp g hg, mul_zero]

theorem vanishingIdeal_def (S : Set (GL ι R)) :
    (vanishingIdeal S : Set (MvPolynomial (ι × ι ⊕ Unit) R)) =
      {p | ∀ g ∈ S, coordEval g p = 0} :=
  rfl

@[simp, grind =]
theorem mem_vanishingIdeal_iff {S : Set (GL ι R)} {p : MvPolynomial (ι × ι ⊕ Unit) R} :
    p ∈ vanishingIdeal S ↔ ∀ g ∈ S, coordEval g p = 0 :=
  Iff.rfl

/-- `vanishingIdeal` reverses inclusion of subsets of `GL ι R`. -/
theorem vanishingIdeal_antitone {S T : Set (GL ι R)} (hST : S ⊆ T) :
    vanishingIdeal T ≤ vanishingIdeal S :=
  fun _ hp g hg ↦ hp g (hST hg)

/-- The polynomial Zariski closure of a subset `S ⊆ GL ι R`, defined as the common zero locus in
`GL ι R` of `vanishingIdeal S`. -/
def zariskiClosure (S : Set (GL ι R)) : Set (GL ι R) :=
  {g | ∀ p ∈ vanishingIdeal S, coordEval g p = 0}

theorem zariskiClosure_def (S : Set (GL ι R)) :
    zariskiClosure S = {g | ∀ p ∈ vanishingIdeal S, coordEval g p = 0} :=
  rfl

@[simp, grind =]
theorem mem_zariskiClosure_iff {S : Set (GL ι R)} {g : GL ι R} :
    g ∈ zariskiClosure S ↔
      ∀ p : MvPolynomial (ι × ι ⊕ Unit) R, (∀ h ∈ S, coordEval h p = 0) → coordEval g p = 0 :=
  Iff.rfl

/-- Every subset of `GL ι R` is contained in its Zariski closure. -/
theorem subset_zariskiClosure (S : Set (GL ι R)) : S ⊆ zariskiClosure S :=
  fun _ hg _ hp ↦ hp _ hg

/-- The Zariski closure operator is monotone with respect to subset inclusion. -/
theorem zariskiClosure_mono {S T : Set (GL ι R)} (hST : S ⊆ T) :
    zariskiClosure S ⊆ zariskiClosure T :=
  fun _ hg p hp ↦ hg p (vanishingIdeal_antitone hST hp)

/-- Taking the Zariski closure does not change the vanishing ideal. -/
@[simp]
theorem vanishingIdeal_zariskiClosure (S : Set (GL ι R)) :
    vanishingIdeal (zariskiClosure S) = vanishingIdeal S :=
  le_antisymm (vanishingIdeal_antitone (subset_zariskiClosure S)) fun p hp _ hg ↦ hg p hp

/-- The Zariski closure operator is idempotent. -/
@[simp]
theorem zariskiClosure_idem (S : Set (GL ι R)) :
    zariskiClosure (zariskiClosure S) = zariskiClosure S := by
  ext g
  change (∀ p ∈ vanishingIdeal (zariskiClosure S), coordEval g p = 0) ↔
    ∀ p ∈ vanishingIdeal S, coordEval g p = 0
  rw [vanishingIdeal_zariskiClosure]

/-- Over a nontrivial commutative ring, the Zariski closure of the empty set is empty. -/
@[simp]
theorem zariskiClosure_empty [Nontrivial R] :
    zariskiClosure (∅ : Set (GL ι R)) = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  have h1 : coordEval g (1 : MvPolynomial (ι × ι ⊕ Unit) R) = 0 :=
    hg 1 fun _ h ↦ False.elim h
  rw [map_one] at h1
  exact one_ne_zero h1

/-- The Zariski closure of `Set.univ` is `Set.univ`. -/
@[simp]
theorem zariskiClosure_univ :
    zariskiClosure (Set.univ : Set (GL ι R)) = Set.univ :=
  Set.eq_univ_of_subset (subset_zariskiClosure Set.univ) rfl

/-- Every singleton in `GL ι R` is Zariski closed. -/
@[simp]
theorem zariskiClosure_singleton (a : GL ι R) :
    zariskiClosure ({a} : Set (GL ι R)) = {a} := by
  refine Set.Subset.antisymm (fun g hg ↦ ?_) (subset_zariskiClosure {a})
  rw [Set.mem_singleton_iff]
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  have hij : coordEval g
      (MvPolynomial.X (Sum.inl (i, j)) - MvPolynomial.C ((a : Matrix ι ι R) i j)) = 0 := by
    refine hg _ fun h hh ↦ ?_
    rw [Set.mem_singleton_iff.mp hh, map_sub, coordEval_X_inl, coordEval_C, sub_self]
  rw [map_sub, coordEval_X_inl, coordEval_C, sub_eq_zero] at hij
  exact hij

/-- Any map `f : GL ι R → GL κ R` admitting a polynomial pullback `f*` on coordinate rings sends
the Zariski closure of `S` into the Zariski closure of `f '' S`. -/
theorem image_zariskiClosure_subset_of_pullback {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : GL ι R → GL κ R)
    (fstar : MvPolynomial (κ × κ ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R)
    (hpull : ∀ g : GL ι R, (coordEval g).comp fstar = coordEval (f g))
    (S : Set (GL ι R)) :
    f '' zariskiClosure S ⊆ zariskiClosure (f '' S) := by
  rintro _ ⟨g, hg, rfl⟩ p hp
  have hev : coordEval (f g) p = coordEval g (fstar p) := by
    simpa [RingHom.comp_apply] using (RingHom.congr_fun (hpull g) p).symm
  rw [hev]
  refine hg (fstar p) fun h hh ↦ ?_
  have hevh : coordEval (f h) p = coordEval h (fstar p) := by
    simpa [RingHom.comp_apply] using (RingHom.congr_fun (hpull h) p).symm
  rw [← hevh]
  exact hp (f h) ⟨h, hh, rfl⟩

/-- Pointwise consequence of `image_zariskiClosure_subset_of_pullback`. -/
theorem mem_zariskiClosure_of_pullback {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : GL ι R → GL κ R)
    (fstar : MvPolynomial (κ × κ ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R)
    (hpull : ∀ g : GL ι R, (coordEval g).comp fstar = coordEval (f g))
    {S : Set (GL ι R)} {T : Set (GL κ R)} (hST : ∀ h ∈ S, f h ∈ T)
    {g : GL ι R} (hg : g ∈ zariskiClosure S) :
    f g ∈ zariskiClosure T :=
  zariskiClosure_mono (by rintro _ ⟨h, hh, rfl⟩; exact hST h hh)
    (image_zariskiClosure_subset_of_pullback f fstar hpull S ⟨g, hg, rfl⟩)

/-! ### Polynomial Pullbacks for Group Operations and Reindexing -/

private lemma coordEval_comp_eq_of_X {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : GL ι R) (h : GL κ R)
    (φ : MvPolynomial (κ × κ ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R)
    (hC : ∀ r : R, φ (MvPolynomial.C r) = MvPolynomial.C r)
    (hX_inl : ∀ i j, coordEval g (φ (MvPolynomial.X (Sum.inl (i, j)))) = (h : Matrix κ κ R) i j)
    (hX_inr : coordEval g (φ (MvPolynomial.X (Sum.inr ()))) = ((h.det⁻¹ : Rˣ) : R)) :
    (coordEval g).comp φ = coordEval h := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun s ↦ ?_)
  · simp [hC]
  · rcases s with ⟨i, j⟩ | u
    · rw [RingHom.comp_apply, hX_inl, coordEval_X_inl]
    · cases u
      rw [RingHom.comp_apply, hX_inr, coordEval_X_inr]

variable (ι R) in
private noncomputable def genericMatrix :
    Matrix ι ι (MvPolynomial (ι × ι ⊕ Unit) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))

private lemma mapMatrix_coordEval_genericMatrix (g : GL ι R) :
    (coordEval g).mapMatrix (genericMatrix ι R) = (g : Matrix ι ι R) := by
  ext i j
  simp [genericMatrix, RingHom.mapMatrix_apply]

private lemma coe_inv_eq_det_inv_smul_adjugate (g : GL ι R) :
    ((g⁻¹ : GL ι R) : Matrix ι ι R) = ((g.det⁻¹ : Rˣ) : R) • (g : Matrix ι ι R).adjugate := by
  have h1 : ((g⁻¹ : GL ι R) : Matrix ι ι R) * ((g : Matrix ι ι R) * (g : Matrix ι ι R).adjugate) =
      ((g⁻¹ : GL ι R) : Matrix ι ι R) * ((g : Matrix ι ι R).det • (1 : Matrix ι ι R)) :=
    congrArg (((g⁻¹ : GL ι R) : Matrix ι ι R) * ·) (Matrix.mul_adjugate (g : Matrix ι ι R))
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at h1
  have h2 := congrArg (((g.det⁻¹ : Rˣ) : R) • ·) h1
  rw [smul_smul, ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul] at h2
  exact h2.symm

variable (ι R) in
private noncomputable def invPullback :
    MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim
      (fun p : ι × ι ↦ MvPolynomial.X (Sum.inr ()) * (genericMatrix ι R).adjugate p.1 p.2)
      (fun _ ↦ (genericMatrix ι R).det))

private lemma coordEval_comp_invPullback (g : GL ι R) :
    (coordEval g).comp (invPullback ι R) = coordEval g⁻¹ := by
  refine coordEval_comp_eq_of_X g g⁻¹ (invPullback ι R)
    (fun r ↦ MvPolynomial.eval₂Hom_C _ _ r) (fun i j ↦ ?_) ?_
  · simp only [invPullback, MvPolynomial.eval₂Hom_X', Sum.elim_inl, map_mul, coordEval_X_inr]
    have hadj := congrFun (congrFun ((coordEval g).map_adjugate (genericMatrix ι R)) i) j
    rw [mapMatrix_coordEval_genericMatrix, RingHom.mapMatrix_apply, Matrix.map_apply] at hadj
    rw [hadj, coe_inv_eq_det_inv_smul_adjugate, Matrix.smul_apply, smul_eq_mul]
  · simp only [invPullback, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
    have hdet := (coordEval g).map_det (genericMatrix ι R)
    rw [mapMatrix_coordEval_genericMatrix] at hdet
    rw [hdet, map_inv, inv_inv, Matrix.GeneralLinearGroup.val_det_apply]

private noncomputable def mulPullback
    (φ ψ : MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R) :
    MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim
      (fun p : ι × ι ↦
        ∑ k : ι, φ (MvPolynomial.X (Sum.inl (p.1, k))) * ψ (MvPolynomial.X (Sum.inl (k, p.2))))
      (fun _ ↦ φ (MvPolynomial.X (Sum.inr ())) * ψ (MvPolynomial.X (Sum.inr ()))))

private lemma coordEval_comp_mulPullback
    {f₁ f₂ : GL ι R → GL ι R}
    {φ ψ : MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R}
    (h₁ : ∀ g, (coordEval g).comp φ = coordEval (f₁ g))
    (h₂ : ∀ g, (coordEval g).comp ψ = coordEval (f₂ g)) (g : GL ι R) :
    (coordEval g).comp (mulPullback φ ψ) = coordEval (f₁ g * f₂ g) := by
  refine coordEval_comp_eq_of_X g (f₁ g * f₂ g) (mulPullback φ ψ)
    (fun r ↦ MvPolynomial.eval₂Hom_C _ _ r) (fun i j ↦ ?_) ?_
  · simp only [mulPullback, MvPolynomial.eval₂Hom_X', Sum.elim_inl, map_sum, map_mul]
    have e₁ (k : ι) : coordEval g (φ (MvPolynomial.X (Sum.inl (i, k)))) =
        ((f₁ g : Matrix ι ι R) i k) := by
      simpa [RingHom.comp_apply] using RingHom.congr_fun (h₁ g) (MvPolynomial.X (Sum.inl (i, k)))
    have e₂ (k : ι) : coordEval g (ψ (MvPolynomial.X (Sum.inl (k, j)))) =
        ((f₂ g : Matrix ι ι R) k j) := by
      simpa [RingHom.comp_apply] using RingHom.congr_fun (h₂ g) (MvPolynomial.X (Sum.inl (k, j)))
    simp only [e₁, e₂, coe_mul, Matrix.mul_apply]
  · simp only [mulPullback, MvPolynomial.eval₂Hom_X', Sum.elim_inr, map_mul]
    have e₁ : coordEval g (φ (MvPolynomial.X (Sum.inr ()))) = (((f₁ g).det⁻¹ : Rˣ) : R) := by
      simpa [RingHom.comp_apply] using RingHom.congr_fun (h₁ g) (MvPolynomial.X (Sum.inr ()))
    have e₂ : coordEval g (ψ (MvPolynomial.X (Sum.inr ()))) = (((f₂ g).det⁻¹ : Rˣ) : R) := by
      simpa [RingHom.comp_apply] using RingHom.congr_fun (h₂ g) (MvPolynomial.X (Sum.inr ()))
    rw [e₁, e₂, mul_inv, Units.val_mul, mul_comm]

private noncomputable def constPullback (a : GL ι R) :
    MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R :=
  MvPolynomial.C.comp (coordEval a)

private lemma coordEval_comp_constPullback (a g : GL ι R) :
    (coordEval g).comp (constPullback a) = coordEval a := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun s ↦ ?_) <;> simp [constPullback]

private lemma coordEval_comp_leftMul (a g : GL ι R) :
    (coordEval g).comp (mulPullback (constPullback a) (RingHom.id _)) = coordEval (a * g) :=
  coordEval_comp_mulPullback (coordEval_comp_constPullback a) (fun _ ↦ RingHom.comp_id _) g

private lemma coordEval_comp_rightMul (b g : GL ι R) :
    (coordEval g).comp (mulPullback (RingHom.id _) (constPullback b)) = coordEval (g * b) :=
  coordEval_comp_mulPullback (fun _ ↦ RingHom.comp_id _) (coordEval_comp_constPullback b) g

/-- Left multiplication by a fixed element of `GL ι R` sends `zariskiClosure S` into
`zariskiClosure ((a * ·) '' S)`. -/
theorem leftMul_zariskiClosure_subset (a : GL ι R) (S : Set (GL ι R)) :
    (a * ·) '' zariskiClosure S ⊆ zariskiClosure ((a * ·) '' S) :=
  image_zariskiClosure_subset_of_pullback (a * ·) _ (coordEval_comp_leftMul a) S

/-- Right multiplication by a fixed element of `GL ι R` sends `zariskiClosure S` into
`zariskiClosure ((· * b) '' S)`. -/
theorem rightMul_zariskiClosure_subset (b : GL ι R) (S : Set (GL ι R)) :
    (· * b) '' zariskiClosure S ⊆ zariskiClosure ((· * b) '' S) :=
  image_zariskiClosure_subset_of_pullback (· * b) _ (coordEval_comp_rightMul b) S

/-- Matrix inversion sends `zariskiClosure S` into `zariskiClosure (Inv.inv '' S)`. -/
theorem inv_zariskiClosure_subset (S : Set (GL ι R)) :
    Inv.inv '' zariskiClosure S ⊆ zariskiClosure (Inv.inv '' S) :=
  image_zariskiClosure_subset_of_pullback Inv.inv (invPullback ι R)
    coordEval_comp_invPullback S

private lemma image_zariskiClosure_eq_of_equiv_pullback {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : GL ι R ≃* GL κ R)
    (φ : MvPolynomial (κ × κ ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R)
    (ψ : MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (κ × κ ⊕ Unit) R)
    (hφ : ∀ g : GL ι R, (coordEval g).comp φ = coordEval (e g))
    (hψ : ∀ g : GL κ R, (coordEval g).comp ψ = coordEval (e.symm g))
    (S : Set (GL ι R)) :
    e '' zariskiClosure S = zariskiClosure (e '' S) := by
  refine Set.Subset.antisymm (image_zariskiClosure_subset_of_pullback e φ hφ S) fun x hx ↦ ?_
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  have hsub := image_zariskiClosure_subset_of_pullback e.symm ψ hψ (e '' S) ⟨x, hx, rfl⟩
  rwa [Set.image_image, show (fun y ↦ e.symm (e y)) = id from funext e.symm_apply_apply,
    Set.image_id] at hsub

/-- Conjugation by `P : GL ι R` commutes with `zariskiClosure`. -/
theorem conj_zariskiClosure (P : GL ι R) (S : Set (GL ι R)) :
    (MulAut.conj P) '' zariskiClosure S = zariskiClosure ((MulAut.conj P) '' S) := by
  have hpull (Q g : GL ι R) :
      (coordEval g).comp
        (mulPullback (mulPullback (constPullback Q) (RingHom.id _)) (constPullback Q⁻¹)) =
        coordEval (MulAut.conj Q g) := by
    simpa [MulAut.conj_apply] using coordEval_comp_mulPullback
      (coordEval_comp_leftMul Q) (coordEval_comp_constPullback Q⁻¹) g
  exact image_zariskiClosure_eq_of_equiv_pullback (MulAut.conj P) _ _ (hpull P) (hpull P⁻¹) S

/-- Reindexing matrix coordinates along `e : ι ≃ κ` as a group isomorphism `GL ι R ≃* GL κ R`. -/
noncomputable def reindexEquiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    GL ι R ≃* GL κ R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv

@[simp, grind =]
theorem coe_reindexEquiv_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : GL ι R) (i j : κ) :
    (reindexEquiv e g : Matrix κ κ R) i j = (g : Matrix ι ι R) (e.symm i) (e.symm j) :=
  rfl

private lemma coordEval_comp_reindexEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α ≃ β) (g : GL α R) :
    (coordEval g).comp
      ((MvPolynomial.rename (Sum.map (Prod.map f.symm f.symm) id) :
        MvPolynomial (β × β ⊕ Unit) R →ₐ[R] MvPolynomial (α × α ⊕ Unit) R).toRingHom) =
      coordEval (reindexEquiv f g) := by
  refine coordEval_comp_eq_of_X g (reindexEquiv f g) _ (fun r ↦ by simp)
    (fun i j ↦ by simp) ?_
  have hdet : (reindexEquiv f g).det = g.det := Units.ext <|
    Matrix.det_reindex_self f (g : Matrix α α R)
  simp [hdet]

/-- Reindexing matrix coordinates commutes with `zariskiClosure`. -/
theorem reindexEquiv_zariskiClosure {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (S : Set (GL ι R)) :
    (reindexEquiv e) '' zariskiClosure S = zariskiClosure ((reindexEquiv e) '' S) :=
  image_zariskiClosure_eq_of_equiv_pullback (reindexEquiv e) _ _
    (coordEval_comp_reindexEquiv e) (coordEval_comp_reindexEquiv e.symm) S

/-! ### Zariski Closure of a Subgroup -/

/-- The Zariski closure of a subgroup `H ≤ GL ι R`, which is again a subgroup of `GL ι R`. -/
def zariskiClosureSubgroup (H : Subgroup (GL ι R)) : Subgroup (GL ι R) where
  carrier := zariskiClosure (H : Set (GL ι R))
  one_mem' := subset_zariskiClosure (H : Set (GL ι R)) H.one_mem
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    have hright : (g₁ * ·) '' (H : Set (GL ι R)) ⊆ zariskiClosure (H : Set (GL ι R)) := by
      rintro _ ⟨h, hh, rfl⟩
      exact zariskiClosure_mono (by rintro _ ⟨x, hx, rfl⟩; exact H.mul_mem hx hh)
        (rightMul_zariskiClosure_subset h (H : Set (GL ι R)) ⟨g₁, hg₁, rfl⟩)
    have hleft := zariskiClosure_mono hright
      (leftMul_zariskiClosure_subset g₁ (H : Set (GL ι R)) ⟨g₂, hg₂, rfl⟩)
    rwa [zariskiClosure_idem] at hleft
  inv_mem' {g} hg :=
    zariskiClosure_mono (by rintro _ ⟨x, hx, rfl⟩; exact H.inv_mem hx)
      (inv_zariskiClosure_subset (H : Set (GL ι R)) ⟨g, hg, rfl⟩)

theorem zariskiClosureSubgroup_def (H : Subgroup (GL ι R)) :
    (zariskiClosureSubgroup H : Set (GL ι R)) = zariskiClosure (H : Set (GL ι R)) :=
  rfl

@[simp, grind =]
theorem mem_zariskiClosureSubgroup_iff {H : Subgroup (GL ι R)} {g : GL ι R} :
    g ∈ zariskiClosureSubgroup H ↔ g ∈ zariskiClosure (H : Set (GL ι R)) :=
  Iff.rfl

/-- Every subgroup of `GL ι R` is contained in its Zariski closure. -/
theorem le_zariskiClosureSubgroup (H : Subgroup (GL ι R)) :
    H ≤ zariskiClosureSubgroup H :=
  subset_zariskiClosure (H : Set (GL ι R))

/-- `zariskiClosureSubgroup` is monotone. -/
theorem zariskiClosureSubgroup_mono {H K : Subgroup (GL ι R)} (hHK : H ≤ K) :
    zariskiClosureSubgroup H ≤ zariskiClosureSubgroup K :=
  zariskiClosure_mono hHK

/-- `zariskiClosureSubgroup` is idempotent. -/
@[simp]
theorem zariskiClosureSubgroup_idem (H : Subgroup (GL ι R)) :
    zariskiClosureSubgroup (zariskiClosureSubgroup H) = zariskiClosureSubgroup H :=
  SetLike.coe_injective (zariskiClosure_idem (H : Set (GL ι R)))

/-- The trivial subgroup of `GL ι R` is Zariski closed. -/
@[simp]
theorem zariskiClosureSubgroup_bot :
    zariskiClosureSubgroup (⊥ : Subgroup (GL ι R)) = ⊥ := by
  apply SetLike.coe_injective
  rw [zariskiClosureSubgroup_def, Subgroup.coe_bot, zariskiClosure_singleton]

/-- The whole group `GL ι R` is Zariski closed. -/
@[simp]
theorem zariskiClosureSubgroup_top :
    zariskiClosureSubgroup (⊤ : Subgroup (GL ι R)) = ⊤ := by
  apply SetLike.coe_injective
  rw [zariskiClosureSubgroup_def, Subgroup.coe_top, zariskiClosure_univ]

/-- The upper-triangular Borel subgroup of `GL (Fin 2) R` is Zariski closed. -/
@[simp]
theorem zariskiClosureSubgroup_upperTriangularSubgroup :
    zariskiClosureSubgroup (upperTriangularSubgroup R) = upperTriangularSubgroup R := by
  refine le_antisymm (fun g hg ↦ ?_) (le_zariskiClosureSubgroup _)
  rw [mem_upperTriangularSubgroup_iff]
  have h10 : coordEval g (MvPolynomial.X (Sum.inl ((1 : Fin 2), (0 : Fin 2)))) = 0 :=
    hg _ fun h hh ↦ by rw [coordEval_X_inl]; exact mem_upperTriangularSubgroup_iff.mp hh
  simpa using h10

/-! ## 2. Persistence of Commutators, Derived Series, and Solvability -/

private lemma coordEval_comp_commutator_right (a : GL ι R) :
    ∃ φ : MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R,
      ∀ b : GL ι R, (coordEval b).comp φ = coordEval ⁅a, b⁆ := by
  refine ⟨mulPullback
    (mulPullback (mulPullback (constPullback a) (RingHom.id _)) (constPullback a⁻¹))
    (invPullback ι R), fun b ↦ ?_⟩
  rw [commutatorElement_def]
  exact coordEval_comp_mulPullback
    (coordEval_comp_mulPullback (coordEval_comp_leftMul a) (coordEval_comp_constPullback a⁻¹))
    coordEval_comp_invPullback b

private lemma coordEval_comp_commutator_left (b : GL ι R) :
    ∃ φ : MvPolynomial (ι × ι ⊕ Unit) R →+* MvPolynomial (ι × ι ⊕ Unit) R,
      ∀ a : GL ι R, (coordEval a).comp φ = coordEval ⁅a, b⁆ := by
  refine ⟨mulPullback
    (mulPullback (mulPullback (RingHom.id _) (constPullback b)) (invPullback ι R))
    (constPullback b⁻¹), fun a ↦ ?_⟩
  rw [commutatorElement_def]
  exact coordEval_comp_mulPullback
    (coordEval_comp_mulPullback (coordEval_comp_rightMul b) coordEval_comp_invPullback)
    (coordEval_comp_constPullback b⁻¹) a

/-- The commutator of the Zariski closures of two subgroups `A, B ≤ GL ι R` is contained in the
Zariski closure of their commutator `⁅A, B⁆`. -/
theorem commutator_zariskiClosureSubgroup_le (A B : Subgroup (GL ι R)) :
    ⁅zariskiClosureSubgroup A, zariskiClosureSubgroup B⁆ ≤ zariskiClosureSubgroup ⁅A, B⁆ := by
  rw [Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  have hstep1 : ∀ a ∈ A, ⁅a, g₂⁆ ∈ zariskiClosureSubgroup ⁅A, B⁆ := fun a ha ↦ by
    obtain ⟨φ, hφ⟩ := coordEval_comp_commutator_right a
    exact mem_zariskiClosure_of_pullback (fun b ↦ ⁅a, b⁆) φ hφ
      (fun b hb ↦ Subgroup.commutator_mem_commutator ha hb) hg₂
  obtain ⟨ψ, hψ⟩ := coordEval_comp_commutator_left g₂
  have hstep2 : ⁅g₁, g₂⁆ ∈
      zariskiClosure (zariskiClosure ((⁅A, B⁆ : Subgroup (GL ι R)) : Set (GL ι R))) :=
    mem_zariskiClosure_of_pullback (fun a ↦ ⁅a, g₂⁆) ψ hψ hstep1 hg₁
  rwa [zariskiClosure_idem] at hstep2

/-- For every `k : ℕ`, the `k`-th derived subgroup of `zariskiClosureSubgroup H` (viewed inside
`GL ι R`) is contained in the Zariski closure of the `k`-th derived subgroup of `H`. -/
theorem map_derivedSeries_zariskiClosureSubgroup_le (H : Subgroup (GL ι R)) (k : ℕ) :
    (Subgroup.derivedSeries (zariskiClosureSubgroup H) k).map (zariskiClosureSubgroup H).subtype ≤
      zariskiClosureSubgroup ((Subgroup.derivedSeries H k).map H.subtype) := by
  induction k with
  | zero => simp [Subgroup.map_top]
  | succ k ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator,
        Subgroup.map_commutator]
      exact (Subgroup.commutator_mono ih ih).trans (commutator_zariskiClosureSubgroup_le _ _)

/-- The `k`-th derived subgroup of `zariskiClosureSubgroup H` is trivial if and only if the `k`-th
derived subgroup of `H` is trivial. -/
theorem derivedSeries_zariskiClosureSubgroup_eq_bot_iff (H : Subgroup (GL ι R)) (k : ℕ) :
    Subgroup.derivedSeries (zariskiClosureSubgroup H) k = ⊥ ↔ Subgroup.derivedSeries H k = ⊥ := by
  constructor
  · intro hk
    have hmap : (Subgroup.derivedSeries H k).map
        (Subgroup.inclusion (le_zariskiClosureSubgroup H)) = ⊥ :=
      le_bot_iff.mp ((Subgroup.map_derivedSeries_le_derivedSeries _ k).trans hk.le)
    rwa [Subgroup.map_eq_bot_iff_of_injective _
      (Subgroup.inclusion_injective (le_zariskiClosureSubgroup H))] at hmap
  · intro hk
    have hle := map_derivedSeries_zariskiClosureSubgroup_le H k
    rw [hk, Subgroup.map_bot, zariskiClosureSubgroup_bot] at hle
    exact (Subgroup.map_eq_bot_iff_of_injective _ (zariskiClosureSubgroup H).subtype_injective).mp
      (le_bot_iff.mp hle)

/-- Persistence of vanishing of the `k`-th derived subgroup under Zariski closure. -/
theorem derivedSeries_zariskiClosureSubgroup_eq_bot {H : Subgroup (GL ι R)} {k : ℕ}
    (hk : Subgroup.derivedSeries H k = ⊥) :
    Subgroup.derivedSeries (zariskiClosureSubgroup H) k = ⊥ :=
  (derivedSeries_zariskiClosureSubgroup_eq_bot_iff H k).mpr hk

/-- Persistence of derived-word identities under Zariski closure: if the `k`-th iterated commutator
word vanishes on `H`, then it vanishes on `zariskiClosureSubgroup H`. -/
theorem derivedWord_zariskiClosureSubgroup_eq_one {H : Subgroup (GL ι R)} {k : ℕ}
    (h : ∀ x : TauCeti.DerivedWordArgs H k, TauCeti.derivedWord H k x = 1)
    (x : TauCeti.DerivedWordArgs (zariskiClosureSubgroup H) k) :
    TauCeti.derivedWord (zariskiClosureSubgroup H) k x = 1 :=
  (TauCeti.derivedSeries_eq_bot_iff_derivedWord_eq_one _ k).mp
    (derivedSeries_zariskiClosureSubgroup_eq_bot
      ((TauCeti.derivedSeries_eq_bot_iff_derivedWord_eq_one H k).mpr h)) x

/-- A subgroup `H ≤ GL ι R` is solvable if and only if its Zariski closure is solvable. -/
theorem isSolvable_zariskiClosureSubgroup_iff (H : Subgroup (GL ι R)) :
    Group.IsSolvable (zariskiClosureSubgroup H) ↔ Group.IsSolvable H := by
  simp only [Group.isSolvable_def, derivedSeries_zariskiClosureSubgroup_eq_bot_iff]

/-- The Zariski closure of a solvable subgroup of `GL ι R` is solvable. -/
instance isSolvable_zariskiClosureSubgroup (H : Subgroup (GL ι R)) [hH : Group.IsSolvable H] :
    Group.IsSolvable (zariskiClosureSubgroup H) :=
  (isSolvable_zariskiClosureSubgroup_iff H).mpr hH

/-- The Zariski closure of an abelian subgroup of `GL ι R` is abelian. -/
theorem isMulCommutative_zariskiClosureSubgroup (H : Subgroup (GL ι R))
    [hH : IsMulCommutative H] : IsMulCommutative (zariskiClosureSubgroup H) := by
  have h1 : Subgroup.derivedSeries H 1 = ⊥ := by
    rw [Subgroup.derivedSeries_one, commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a _ b _
    exact hH.is_comm.comm b a
  have h1' : Subgroup.derivedSeries (zariskiClosureSubgroup H) 1 = ⊥ :=
    derivedSeries_zariskiClosureSubgroup_eq_bot h1
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  rw [Subgroup.derivedSeries_one, commutator_def,
    Subgroup.commutator_eq_bot_iff_le_centralizer] at h1'
  exact h1' (Subgroup.mem_top b) a (Subgroup.mem_top a)

/-- The Zariski closure of a metabelian subgroup of `GL ι R` is metabelian. -/
theorem derivedSeries_two_zariskiClosureSubgroup_eq_bot {H : Subgroup (GL ι R)}
    (hH : Subgroup.derivedSeries H 2 = ⊥) :
    Subgroup.derivedSeries (zariskiClosureSubgroup H) 2 = ⊥ :=
  derivedSeries_zariskiClosureSubgroup_eq_bot hH

end ZariskiClosure

end Matrix.GeneralLinearGroup

/-! ## 3. Basis-Independent Zariski Closure in `LinearMap.GeneralLinearGroup` -/

namespace LinearMap.GeneralLinearGroup

section BasisZariski

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The Zariski closure of a subset `S ⊆ GL_R(M)` computed with respect to a finite basis `b`. -/
noncomputable def zariskiClosureOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (S : Set (GeneralLinearGroup R M)) :
    Set (GeneralLinearGroup R M) :=
  (Matrix.GeneralLinearGroup.toLin' b) ''
    Matrix.GeneralLinearGroup.zariskiClosure ((Matrix.GeneralLinearGroup.toLin' b).symm '' S)

theorem zariskiClosureOfBasis_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (S : Set (GeneralLinearGroup R M)) :
    zariskiClosureOfBasis b S =
      (Matrix.GeneralLinearGroup.toLin' b) ''
        Matrix.GeneralLinearGroup.zariskiClosure ((Matrix.GeneralLinearGroup.toLin' b).symm '' S) :=
  rfl

@[simp, grind =]
theorem mem_zariskiClosureOfBasis_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) {S : Set (GeneralLinearGroup R M)} {g : GeneralLinearGroup R M} :
    g ∈ zariskiClosureOfBasis b S ↔
      (Matrix.GeneralLinearGroup.toLin' b).symm g ∈
        Matrix.GeneralLinearGroup.zariskiClosure
          ((Matrix.GeneralLinearGroup.toLin' b).symm '' S) :=
  ⟨by rintro ⟨A, hA, rfl⟩; simpa using hA,
    fun hg ↦ ⟨(Matrix.GeneralLinearGroup.toLin' b).symm g, hg,
      (Matrix.GeneralLinearGroup.toLin' b).apply_symm_apply g⟩⟩

/-- The Zariski closure subgroup of `H ≤ GL_R(M)` computed with respect to a finite basis `b`. -/
noncomputable def zariskiClosureSubgroupOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (H : Subgroup (GeneralLinearGroup R M)) :
    Subgroup (GeneralLinearGroup R M) :=
  (Matrix.GeneralLinearGroup.zariskiClosureSubgroup
    (H.comap (Matrix.GeneralLinearGroup.toLin' b).toMonoidHom)).map
    (Matrix.GeneralLinearGroup.toLin' b).toMonoidHom

theorem zariskiClosureSubgroupOfBasis_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (H : Subgroup (GeneralLinearGroup R M)) :
    zariskiClosureSubgroupOfBasis b H =
      (Matrix.GeneralLinearGroup.zariskiClosureSubgroup
        (H.comap (Matrix.GeneralLinearGroup.toLin' b).toMonoidHom)).map
        (Matrix.GeneralLinearGroup.toLin' b).toMonoidHom :=
  rfl

@[simp, grind =]
theorem mem_zariskiClosureSubgroupOfBasis_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) {H : Subgroup (GeneralLinearGroup R M)}
    {g : GeneralLinearGroup R M} :
    g ∈ zariskiClosureSubgroupOfBasis b H ↔ g ∈ zariskiClosureOfBasis b (H : Set _) := by
  rw [zariskiClosureSubgroupOfBasis_def, Subgroup.mem_map, mem_zariskiClosureOfBasis_iff]
  have hcoe : ((H.comap (Matrix.GeneralLinearGroup.toLin' b).toMonoidHom : Subgroup _) :
      Set (Matrix.GeneralLinearGroup ι R)) =
      (Matrix.GeneralLinearGroup.toLin' b).symm '' (H : Set _) := by
    ext A
    simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Set.mem_image]
    exact ⟨fun hA ↦ ⟨Matrix.GeneralLinearGroup.toLin' b A, hA, by simp⟩,
      by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [Matrix.GeneralLinearGroup.mem_zariskiClosureSubgroup_iff, hcoe] at hA
    simpa using hA
  · intro hg
    refine ⟨(Matrix.GeneralLinearGroup.toLin' b).symm g, ?_,
      (Matrix.GeneralLinearGroup.toLin' b).apply_symm_apply g⟩
    rw [Matrix.GeneralLinearGroup.mem_zariskiClosureSubgroup_iff, hcoe]
    exact hg

private lemma toLin'_symm_trans_toLin'_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι R M) :
    ∃ P : Matrix.GeneralLinearGroup ι R,
      ∀ A : Matrix.GeneralLinearGroup ι R,
        (Matrix.GeneralLinearGroup.toLin' b₂).symm (Matrix.GeneralLinearGroup.toLin' b₁ A) =
          MulAut.conj P A := by
  let e : (ι → R) ≃ₗ[R] (ι → R) := b₁.equivFun.symm.trans b₂.equivFun
  let P : Matrix.GeneralLinearGroup ι R :=
    Matrix.GeneralLinearGroup.toLin.symm (ofLinearEquiv e)
  refine ⟨P, fun A ↦ ?_⟩
  apply (Matrix.GeneralLinearGroup.toLin' b₂).injective
  rw [MulEquiv.apply_symm_apply]
  have hconj : Matrix.GeneralLinearGroup.toLin (MulAut.conj P A) =
      ofLinearEquiv e * Matrix.GeneralLinearGroup.toLin A * (ofLinearEquiv e)⁻¹ := by
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
    simp [P]
  apply Units.ext
  ext x
  have h1 : (Matrix.GeneralLinearGroup.toLin' b₁ A : M →ₗ[R] M) x =
      b₁.equivFun.symm ((Matrix.GeneralLinearGroup.toLin A : (ι → R) →ₗ[R] ι → R)
        (b₁.equivFun x)) := rfl
  have h2 : (Matrix.GeneralLinearGroup.toLin' b₂ (MulAut.conj P A) : M →ₗ[R] M) x =
      b₂.equivFun.symm ((Matrix.GeneralLinearGroup.toLin (MulAut.conj P A) : (ι → R) →ₗ[R] ι → R)
        (b₂.equivFun x)) := rfl
  rw [h1, h2, hconj]
  change b₁.equivFun.symm ((Matrix.GeneralLinearGroup.toLin A : (ι → R) →ₗ[R] ι → R)
      (b₁.equivFun x)) =
    b₂.equivFun.symm (e ((Matrix.GeneralLinearGroup.toLin A : (ι → R) →ₗ[R] ι → R)
      (e.symm (b₂.equivFun x))))
  simp [e]

private lemma toLin'_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis ι R M) (e : ι ≃ κ)
    (A : Matrix.GeneralLinearGroup ι R) :
    Matrix.GeneralLinearGroup.toLin' (b.reindex e)
      (Matrix.GeneralLinearGroup.reindexEquiv e A) =
      Matrix.GeneralLinearGroup.toLin' b A := by
  apply (generalLinearEquiv R M).injective
  ext x
  change (Matrix.GeneralLinearGroup.toLin' (b.reindex e)
      (Matrix.GeneralLinearGroup.reindexEquiv e A)).toLinearEquiv x =
    (Matrix.GeneralLinearGroup.toLin' b A).toLinearEquiv x
  rw [Matrix.GeneralLinearGroup.toLin'_apply, Matrix.GeneralLinearGroup.toLin'_apply,
    Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Fintype.sum_equiv e
    (fun j ↦ (A : Matrix ι ι R) i j * (b.repr x) j)
    (fun k ↦ (Matrix.GeneralLinearGroup.reindexEquiv e A : Matrix κ κ R) (e i) k *
      ((b.reindex e).repr x) k)
    fun j ↦ by simp

private lemma zariskiClosureOfBasis_eq_of_intertwine {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b₁ : Module.Basis ι R M) (b₂ : Module.Basis κ R M)
    (f : Matrix.GeneralLinearGroup ι R ≃* Matrix.GeneralLinearGroup κ R)
    (hcomm : ∀ T, f '' Matrix.GeneralLinearGroup.zariskiClosure T =
      Matrix.GeneralLinearGroup.zariskiClosure (f '' T))
    (hinter : ∀ g : GeneralLinearGroup R M,
      (Matrix.GeneralLinearGroup.toLin' b₂).symm g =
        f ((Matrix.GeneralLinearGroup.toLin' b₁).symm g))
    (S : Set (GeneralLinearGroup R M)) :
    zariskiClosureOfBasis b₁ S = zariskiClosureOfBasis b₂ S := by
  have hS : (Matrix.GeneralLinearGroup.toLin' b₂).symm '' S =
      f '' ((Matrix.GeneralLinearGroup.toLin' b₁).symm '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun g _ ↦ hinter g
  ext g
  rw [mem_zariskiClosureOfBasis_iff, mem_zariskiClosureOfBasis_iff, hS, ← hcomm, hinter]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hA, hEq⟩ ↦ f.injective hEq ▸ hA⟩

private lemma zariskiClosureOfBasis_eq_same_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι R M) (S : Set (GeneralLinearGroup R M)) :
    zariskiClosureOfBasis b₁ S = zariskiClosureOfBasis b₂ S := by
  obtain ⟨P, hP⟩ := toLin'_symm_trans_toLin'_eq_conj b₁ b₂
  exact zariskiClosureOfBasis_eq_of_intertwine b₁ b₂ (MulAut.conj P)
    (Matrix.GeneralLinearGroup.conj_zariskiClosure P)
    (fun g ↦ by simpa using hP ((Matrix.GeneralLinearGroup.toLin' b₁).symm g)) S

/-- **Basis Independence**: the Zariski closure of any subset `S ⊆ GL_R(M)` is independent of the
choice of finite $R$-basis of `M` (even across different finite index types). -/
theorem zariskiClosureOfBasis_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b₁ : Module.Basis ι R M) (b₂ : Module.Basis κ R M)
    (S : Set (GeneralLinearGroup R M)) :
    zariskiClosureOfBasis b₁ S = zariskiClosureOfBasis b₂ S := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · ext g
    simp [mem_zariskiClosureOfBasis_iff, Matrix.GeneralLinearGroup.mem_zariskiClosure_iff,
      Subsingleton.elim _ (0 : R)]
  · have hcard : Fintype.card ι = Fintype.card κ := by
      rw [← Module.finrank_eq_card_basis b₁, Module.finrank_eq_card_basis b₂]
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard
    have hreindex : zariskiClosureOfBasis b₁ S = zariskiClosureOfBasis (b₁.reindex e) S :=
      zariskiClosureOfBasis_eq_of_intertwine b₁ (b₁.reindex e)
        (Matrix.GeneralLinearGroup.reindexEquiv e)
        (Matrix.GeneralLinearGroup.reindexEquiv_zariskiClosure e)
        (fun g ↦ (Matrix.GeneralLinearGroup.toLin' (b₁.reindex e)).injective <| by
          rw [toLin'_reindex, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]) S
    exact hreindex.trans (zariskiClosureOfBasis_eq_same_index (b₁.reindex e) b₂ S)

/-- **Basis Independence for Subgroups**: `zariskiClosureSubgroupOfBasis` is independent of the
chosen finite basis. -/
theorem zariskiClosureSubgroupOfBasis_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b₁ : Module.Basis ι R M) (b₂ : Module.Basis κ R M)
    (H : Subgroup (GeneralLinearGroup R M)) :
    zariskiClosureSubgroupOfBasis b₁ H = zariskiClosureSubgroupOfBasis b₂ H := by
  ext g
  rw [mem_zariskiClosureSubgroupOfBasis_iff, mem_zariskiClosureSubgroupOfBasis_iff,
    zariskiClosureOfBasis_eq b₁ b₂]

section FreeFinite

variable [Module.Free R M] [Module.Finite R M]

/-- The basis-independent Zariski closure of a subset `S ⊆ GL_R(M)` on a finitely generated free
$R$-module `M`. -/
noncomputable def zariskiClosure (S : Set (GeneralLinearGroup R M)) :
    Set (GeneralLinearGroup R M) :=
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  zariskiClosureOfBasis (Module.Free.chooseBasis R M) S

/-- The basis-independent Zariski closure of a subgroup `H ≤ GL_R(M)` on a finitely generated free
$R$-module `M`. -/
noncomputable def zariskiClosureSubgroup (H : Subgroup (GeneralLinearGroup R M)) :
    Subgroup (GeneralLinearGroup R M) :=
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  zariskiClosureSubgroupOfBasis (Module.Free.chooseBasis R M) H

/-- `zariskiClosure` agrees with `zariskiClosureOfBasis b` for every finite basis `b` of `M`. -/
theorem zariskiClosure_eq_ofBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (S : Set (GeneralLinearGroup R M)) :
    zariskiClosure S = zariskiClosureOfBasis b S := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  exact zariskiClosureOfBasis_eq (Module.Free.chooseBasis R M) b S

/-- `zariskiClosureSubgroup` agrees with `zariskiClosureSubgroupOfBasis b` for every finite basis
`b` of `M`. -/
theorem zariskiClosureSubgroup_eq_ofBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (H : Subgroup (GeneralLinearGroup R M)) :
    zariskiClosureSubgroup H = zariskiClosureSubgroupOfBasis b H := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  exact zariskiClosureSubgroupOfBasis_eq (Module.Free.chooseBasis R M) b H

@[simp, grind =]
theorem mem_zariskiClosureSubgroup_iff {H : Subgroup (GeneralLinearGroup R M)}
    {g : GeneralLinearGroup R M} :
    g ∈ zariskiClosureSubgroup H ↔ g ∈ zariskiClosure (H : Set (GeneralLinearGroup R M)) := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  exact mem_zariskiClosureSubgroupOfBasis_iff (Module.Free.chooseBasis R M)

/-- Every subset of `GL_R(M)` is contained in its Zariski closure. -/
theorem subset_zariskiClosure (S : Set (GeneralLinearGroup R M)) : S ⊆ zariskiClosure S := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  intro g hg
  rw [zariskiClosure, mem_zariskiClosureOfBasis_iff]
  exact Matrix.GeneralLinearGroup.subset_zariskiClosure _ ⟨g, hg, rfl⟩

/-- `LinearMap.GeneralLinearGroup.zariskiClosure` is monotone. -/
theorem zariskiClosure_mono {S T : Set (GeneralLinearGroup R M)} (hST : S ⊆ T) :
    zariskiClosure S ⊆ zariskiClosure T := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  intro g hg
  rw [zariskiClosure, mem_zariskiClosureOfBasis_iff] at hg ⊢
  exact Matrix.GeneralLinearGroup.zariskiClosure_mono (Set.image_mono hST) hg

/-- `LinearMap.GeneralLinearGroup.zariskiClosure` is idempotent. -/
@[simp]
theorem zariskiClosure_idem (S : Set (GeneralLinearGroup R M)) :
    zariskiClosure (zariskiClosure S) = zariskiClosure S := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  let b := Module.Free.chooseBasis R M
  have himg : (Matrix.GeneralLinearGroup.toLin' b).symm '' zariskiClosureOfBasis b S =
      Matrix.GeneralLinearGroup.zariskiClosure
        ((Matrix.GeneralLinearGroup.toLin' b).symm '' S) := by
    ext A
    simp only [Set.mem_image, mem_zariskiClosureOfBasis_iff]
    exact ⟨by rintro ⟨g, hg, rfl⟩; exact hg,
      fun hA ↦ ⟨Matrix.GeneralLinearGroup.toLin' b A, by simpa using hA, by simp⟩⟩
  ext g
  rw [zariskiClosure, mem_zariskiClosureOfBasis_iff, zariskiClosure, himg,
    Matrix.GeneralLinearGroup.zariskiClosure_idem, ← mem_zariskiClosureOfBasis_iff]

/-- Every subgroup of `GL_R(M)` is contained in its Zariski closure. -/
theorem le_zariskiClosureSubgroup (H : Subgroup (GeneralLinearGroup R M)) :
    H ≤ zariskiClosureSubgroup H :=
  fun _ hg ↦ mem_zariskiClosureSubgroup_iff.mpr
    (subset_zariskiClosure (H : Set (GeneralLinearGroup R M)) hg)

/-- `LinearMap.GeneralLinearGroup.zariskiClosureSubgroup` is monotone. -/
theorem zariskiClosureSubgroup_mono {H K : Subgroup (GeneralLinearGroup R M)} (hHK : H ≤ K) :
    zariskiClosureSubgroup H ≤ zariskiClosureSubgroup K :=
  fun _ hg ↦ mem_zariskiClosureSubgroup_iff.mpr
    (zariskiClosure_mono hHK (mem_zariskiClosureSubgroup_iff.mp hg))

/-- `LinearMap.GeneralLinearGroup.zariskiClosureSubgroup` is idempotent. -/
@[simp]
theorem zariskiClosureSubgroup_idem (H : Subgroup (GeneralLinearGroup R M)) :
    zariskiClosureSubgroup (zariskiClosureSubgroup H) = zariskiClosureSubgroup H := by
  ext g
  rw [mem_zariskiClosureSubgroup_iff, mem_zariskiClosureSubgroup_iff]
  have hcoe : (zariskiClosureSubgroup H : Set (GeneralLinearGroup R M)) =
      zariskiClosure (H : Set (GeneralLinearGroup R M)) := by
    ext x; exact mem_zariskiClosureSubgroup_iff
  rw [hcoe, zariskiClosure_idem]

/-- Transporting along a linear equivalence `e : M ≃ₗ[R] N` commutes with `zariskiClosure`. -/
theorem congrLinearEquiv_zariskiClosure {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] (e : M ≃ₗ[R] N) (S : Set (GeneralLinearGroup R M)) :
    congrLinearEquiv e '' zariskiClosure S = zariskiClosure (congrLinearEquiv e '' S) := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  let b := Module.Free.chooseBasis R M
  rw [zariskiClosure_eq_ofBasis b, zariskiClosure_eq_ofBasis (b.map e)]
  have htoLin (A : Matrix.GeneralLinearGroup (Module.Free.ChooseBasisIndex R M) R) :
      Matrix.GeneralLinearGroup.toLin' (b.map e) A =
        congrLinearEquiv e (Matrix.GeneralLinearGroup.toLin' b A) := by
    rw [Matrix.GeneralLinearGroup.toLin', Matrix.GeneralLinearGroup.toLin',
      MulEquiv.trans_apply, MulEquiv.trans_apply,
      ← MulEquiv.trans_apply (congrLinearEquiv b.equivFun.symm) (congrLinearEquiv e),
      congrLinearEquiv_trans]
    congr 2
  have hsymm (g : GeneralLinearGroup R M) :
      (Matrix.GeneralLinearGroup.toLin' (b.map e)).symm (congrLinearEquiv e g) =
        (Matrix.GeneralLinearGroup.toLin' b).symm g := by
    apply (Matrix.GeneralLinearGroup.toLin' (b.map e)).injective
    rw [MulEquiv.apply_symm_apply, htoLin, MulEquiv.apply_symm_apply]
  have hS : (Matrix.GeneralLinearGroup.toLin' (b.map e)).symm '' (congrLinearEquiv e '' S) =
      (Matrix.GeneralLinearGroup.toLin' b).symm '' S := by
    ext A
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, (hsymm g).symm⟩,
      by rintro ⟨g, hg, rfl⟩; exact ⟨congrLinearEquiv e g, ⟨g, hg, rfl⟩, hsymm g⟩⟩
  ext y
  obtain ⟨g, rfl⟩ := (congrLinearEquiv e).surjective y
  simp only [Set.mem_image, (congrLinearEquiv e).injective.eq_iff, exists_eq_right,
    mem_zariskiClosureOfBasis_iff, hsymm, hS]

private lemma derivedSeries_eq_bot_iff_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ ≃* G₂) (k : ℕ) :
    Subgroup.derivedSeries G₁ k = ⊥ ↔ Subgroup.derivedSeries G₂ k = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (f := f.toMonoidHom) f.surjective k,
    Subgroup.map_eq_bot_iff_of_injective _ f.injective]

/-- Coordinate-free persistence of vanishing of the `k`-th derived subgroup under Zariski
closure. -/
theorem derivedSeries_zariskiClosureSubgroup_eq_bot_iff
    (H : Subgroup (GeneralLinearGroup R M)) (k : ℕ) :
    Subgroup.derivedSeries (zariskiClosureSubgroup H) k = ⊥ ↔ Subgroup.derivedSeries H k = ⊥ := by
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex R M)
  let b := Module.Free.chooseBasis R M
  let e := Matrix.GeneralLinearGroup.toLin' b
  let Hmat := H.comap e.toMonoidHom
  have hH_equiv : Hmat ≃* H :=
    (e.subgroupMap Hmat).trans (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective
      e.surjective H))
  have hZ_equiv : Matrix.GeneralLinearGroup.zariskiClosureSubgroup Hmat ≃*
      zariskiClosureSubgroup H :=
    (e.subgroupMap (Matrix.GeneralLinearGroup.zariskiClosureSubgroup Hmat)).trans
      (MulEquiv.subgroupCongr (zariskiClosureSubgroup_eq_ofBasis b H).symm)
  rw [← derivedSeries_eq_bot_iff_of_mulEquiv hZ_equiv k,
    ← derivedSeries_eq_bot_iff_of_mulEquiv hH_equiv k]
  exact Matrix.GeneralLinearGroup.derivedSeries_zariskiClosureSubgroup_eq_bot_iff Hmat k

/-- Coordinate-free persistence of vanishing of the `k`-th derived subgroup under Zariski
closure. -/
theorem derivedSeries_zariskiClosureSubgroup_eq_bot {H : Subgroup (GeneralLinearGroup R M)}
    {k : ℕ} (hk : Subgroup.derivedSeries H k = ⊥) :
    Subgroup.derivedSeries (zariskiClosureSubgroup H) k = ⊥ :=
  (derivedSeries_zariskiClosureSubgroup_eq_bot_iff H k).mpr hk

/-- A subgroup `H ≤ GL_R(M)` of a finitely generated free module is solvable if and only if its
Zariski closure is solvable. -/
theorem isSolvable_zariskiClosureSubgroup_iff (H : Subgroup (GeneralLinearGroup R M)) :
    Group.IsSolvable (zariskiClosureSubgroup H) ↔ Group.IsSolvable H := by
  simp only [Group.isSolvable_def, derivedSeries_zariskiClosureSubgroup_eq_bot_iff]

/-- The coordinate-free Zariski closure of a solvable subgroup of `GL_R(M)` is solvable. -/
instance isSolvable_zariskiClosureSubgroup (H : Subgroup (GeneralLinearGroup R M))
    [hH : Group.IsSolvable H] : Group.IsSolvable (zariskiClosureSubgroup H) :=
  (isSolvable_zariskiClosureSubgroup_iff H).mpr hH

end FreeFinite

end BasisZariski

end LinearMap.GeneralLinearGroup

/-! ## 4. Metabelianness of Upper-Triangular Parabolic Subgroups -/

namespace Matrix.GeneralLinearGroup

section UpperTriangularMetabelian

variable {R : Type*} [CommRing R]

private lemma upperTriangularSubgroup_eq_gl2Borel :
    upperTriangularSubgroup R = TauCeti.GL2Borel R := by
  ext g
  rw [mem_upperTriangularSubgroup_iff, TauCeti.GL2Borel.mem_iff]

/-- The upper-triangular Borel subgroup of `GL (Fin 2) R` is metabelian: its second derived
subgroup is trivial over every commutative ring `R`. -/
theorem derivedSeries_upperTriangularSubgroup_two :
    Subgroup.derivedSeries (upperTriangularSubgroup R) 2 = ⊥ := by
  let e : upperTriangularSubgroup R ≃* TauCeti.GL2Borel R :=
    MulEquiv.subgroupCongr upperTriangularSubgroup_eq_gl2Borel
  rw [← Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom) _ e.injective,
    Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) e.surjective 2]
  change Subgroup.derivedSeries (TauCeti.GL2Borel R) (1 + 1) = ⊥
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
  have hcomm_le : commutator (TauCeti.GL2Borel R) ≤ (TauCeti.GL2Borel.diag (R := R)).ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  refine le_bot_iff.mp ((Subgroup.commutator_mono hcomm_le hcomm_le).trans ?_)
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := (TauCeti.GL2Borel.mem_ker_diag_iff x).mp hx
  obtain ⟨b, rfl⟩ := (TauCeti.GL2Borel.mem_ker_diag_iff y).mp hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute, commute_iff_eq,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_comm]

/-- The upper-triangular Borel subgroup of `GL (Fin 2) R` is solvable over every commutative ring
`R`. -/
instance isSolvable_upperTriangularSubgroup :
    Group.IsSolvable (upperTriangularSubgroup R) :=
  ⟨⟨2, derivedSeries_upperTriangularSubgroup_two⟩⟩

/-- An invertible $2 \times 2$ matrix $g \in \mathrm{GL}_2(R)$ belongs to
`upperTriangularSubgroup R` if and only if `Matrix.GeneralLinearGroup.toLin g` stabilizes the
standard line `Submodule.span R {![1, 0]}` in `Fin 2 → R`. -/
theorem mem_submoduleStabilizer_stdLine_iff (g : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.toLin g ∈
        LinearMap.GeneralLinearGroup.submoduleStabilizer
          (Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R))) ↔
      g ∈ upperTriangularSubgroup R := by
  constructor
  · intro hg
    rw [mem_upperTriangularSubgroup_iff]
    have hmem : (Matrix.GeneralLinearGroup.toLin g : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) ![1, 0] ∈
        Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R)) :=
      (LinearMap.GeneralLinearGroup.mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo.mp hg).1 _
        (Submodule.subset_span (Set.mem_singleton _))
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congrFun hc 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    exact h1.symm
  · intro hg
    have hmaps : ∀ a : GL (Fin 2) R, a ∈ upperTriangularSubgroup R →
        ∀ x ∈ Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R)),
          (Matrix.GeneralLinearGroup.toLin a : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) x ∈
            Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R)) := by
      intro a ha x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      refine ⟨c * (a : Matrix (Fin 2) (Fin 2) R) 0 0, ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mem_upperTriangularSubgroup_iff.mp ha]
    rw [LinearMap.GeneralLinearGroup.mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo]
    refine ⟨hmaps g hg, ?_⟩
    simpa only [← map_inv] using hmaps g⁻¹ ((upperTriangularSubgroup R).inv_mem hg)

/-- Under `Matrix.GeneralLinearGroup.toLin`, the upper-triangular subgroup of `GL (Fin 2) R` maps
onto the parabolic stabilizer of the standard line `Submodule.span R {![1, 0]}` in `Fin 2 → R`. -/
theorem map_toLin_upperTriangularSubgroup :
    (upperTriangularSubgroup R).map Matrix.GeneralLinearGroup.toLin.toMonoidHom =
      LinearMap.GeneralLinearGroup.submoduleStabilizer
        (Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R))) := by
  ext f
  obtain ⟨g, rfl⟩ := Matrix.GeneralLinearGroup.toLin.surjective f
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    Matrix.GeneralLinearGroup.toLin.injective.eq_iff, exists_eq_right,
    mem_submoduleStabilizer_stdLine_iff]

/-- The parabolic stabilizer of the standard line `Submodule.span R {![1, 0]}` in `Fin 2 → R` is
metabelian. -/
theorem derivedSeries_submoduleStabilizer_stdLine_two :
    Subgroup.derivedSeries
      (LinearMap.GeneralLinearGroup.submoduleStabilizer
        (Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R)))) 2 = ⊥ := by
  let e : upperTriangularSubgroup R ≃*
      LinearMap.GeneralLinearGroup.submoduleStabilizer
        (Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R))) :=
    (Matrix.GeneralLinearGroup.toLin.subgroupMap (upperTriangularSubgroup R)).trans
      (MulEquiv.subgroupCongr map_toLin_upperTriangularSubgroup)
  rw [← Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) e.surjective 2,
    derivedSeries_upperTriangularSubgroup_two, Subgroup.map_bot]

end UpperTriangularMetabelian

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

section UpperTriangularSL2

variable (R : Type*) [CommRing R]

/-- The upper-triangular Borel subgroup of `SL (Fin 2) R`, defined as the preimage of
`Matrix.GeneralLinearGroup.upperTriangularSubgroup R` along `Matrix.SpecialLinearGroup.toGL`. -/
def upperTriangularSubgroup : Subgroup (SpecialLinearGroup (Fin 2) R) :=
  (Matrix.GeneralLinearGroup.upperTriangularSubgroup R).comap SpecialLinearGroup.toGL

theorem upperTriangularSubgroup_def :
    upperTriangularSubgroup R =
      (Matrix.GeneralLinearGroup.upperTriangularSubgroup R).comap SpecialLinearGroup.toGL :=
  rfl

variable {R}

@[simp, grind =]
theorem mem_upperTriangularSubgroup_iff {g : SpecialLinearGroup (Fin 2) R} :
    g ∈ upperTriangularSubgroup R ↔ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  rw [upperTriangularSubgroup_def, Subgroup.mem_comap,
    Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

/-- The upper-triangular subgroup of `SL (Fin 2) R` is metabelian over every commutative ring
`R`. -/
theorem derivedSeries_upperTriangularSubgroup_two :
    Subgroup.derivedSeries (upperTriangularSubgroup R) 2 = ⊥ := by
  let f : upperTriangularSubgroup R →* Matrix.GeneralLinearGroup.upperTriangularSubgroup R :=
    (SpecialLinearGroup.toGL.comp (upperTriangularSubgroup R).subtype).codRestrict _ fun g ↦ g.2
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (SpecialLinearGroup.toGL_injective (congrArg Subtype.val h))
  have hmap : (Subgroup.derivedSeries (upperTriangularSubgroup R) 2).map f = ⊥ :=
    le_bot_iff.mp ((Subgroup.map_derivedSeries_le_derivedSeries f 2).trans
      Matrix.GeneralLinearGroup.derivedSeries_upperTriangularSubgroup_two.le)
  rwa [Subgroup.map_eq_bot_iff_of_injective _ hf_inj] at hmap

/-- The upper-triangular subgroup of `SL (Fin 2) R` is solvable over every commutative ring `R`. -/
instance isSolvable_upperTriangularSubgroup :
    Group.IsSolvable (upperTriangularSubgroup R) :=
  ⟨⟨2, derivedSeries_upperTriangularSubgroup_two⟩⟩

end UpperTriangularSL2

section PiUpperTriangularSL2

variable (ι R : Type*) [CommRing R]

/-- The indexed product upper-triangular subgroup $P_\infty(R) \le \mathrm{SL}_2(R)^\iota$,
consisting of tuples of upper-triangular matrices in `SL (Fin 2) R`. -/
def piUpperTriangularSL2 : Subgroup (ι → SpecialLinearGroup (Fin 2) R) :=
  Subgroup.pi Set.univ fun _ : ι ↦ upperTriangularSubgroup R

theorem piUpperTriangularSL2_def :
    piUpperTriangularSL2 ι R = Subgroup.pi Set.univ fun _ : ι ↦ upperTriangularSubgroup R :=
  rfl

variable {ι R}

@[simp, grind =]
theorem mem_piUpperTriangularSL2_iff {g : ι → SpecialLinearGroup (Fin 2) R} :
    g ∈ piUpperTriangularSL2 ι R ↔ ∀ i : ι, (g i : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  simp [piUpperTriangularSL2_def, Subgroup.mem_pi]

/-- For every index type `ι` and commutative ring `R`, the indexed product upper-triangular
subgroup `piUpperTriangularSL2 ι R` is metabelian (`derivedSeries _ 2 = ⊥`). -/
theorem derivedSeries_piUpperTriangularSL2_two :
    Subgroup.derivedSeries (piUpperTriangularSL2 ι R) 2 = ⊥ := by
  rw [TauCeti.derivedSeries_eq_bot_iff_derivedWord_eq_one]
  intro x
  refine Subtype.ext (funext fun i ↦ ?_)
  let proj : piUpperTriangularSL2 ι R →* upperTriangularSubgroup R :=
    ((Pi.evalMonoidHom (fun _ : ι ↦ SpecialLinearGroup (Fin 2) R) i).comp
      (piUpperTriangularSL2 ι R).subtype).codRestrict (upperTriangularSubgroup R)
      fun g ↦ g.2 i (Set.mem_univ i)
  have hproj : proj (TauCeti.derivedWord (piUpperTriangularSL2 ι R) 2 x) = 1 := by
    rw [TauCeti.map_derivedWord]
    exact (TauCeti.derivedSeries_eq_bot_iff_derivedWord_eq_one
      (upperTriangularSubgroup R) 2).mp derivedSeries_upperTriangularSubgroup_two _
  exact congrArg Subtype.val hproj

/-- For every index type `ι` and commutative ring `R`, `piUpperTriangularSL2 ι R` is solvable. -/
instance isSolvable_piUpperTriangularSL2 :
    Group.IsSolvable (piUpperTriangularSL2 ι R) :=
  ⟨⟨2, derivedSeries_piUpperTriangularSL2_two⟩⟩

end PiUpperTriangularSL2

end Matrix.SpecialLinearGroup

/-! ## 5. Solvable Semisimple Triviality and Finite-Index Finiteness Corollaries -/

namespace Group

section SolvableSemisimple

variable {G : Type*} [Group G]

/-- Every solvable perfect group (`Subgroup.derivedSeries G 1 = ⊤`) is trivial. -/
theorem subsingleton_of_isSolvable_of_derivedSeries_one_eq_top [Group.IsSolvable G]
    (hperf : Subgroup.derivedSeries G 1 = ⊤) : Subsingleton G := by
  have : Group.IsPerfect G := ⟨hperf⟩
  by_contra h
  rw [not_subsingleton_iff_nontrivial] at h
  exact Group.IsPerfect.not_isSolvable G inferInstance

/-- Every solvable group having no nontrivial abelian normal subgroup is trivial. -/
theorem subsingleton_of_isSolvable_of_no_nontrivial_abelian_normal [hsolv : Group.IsSolvable G]
    (hno : ∀ N : Subgroup G, N.Normal → (∀ a ∈ N, ∀ b ∈ N, Commute a b) → N = ⊥) :
    Subsingleton G := by
  classical
  have hex : ∃ n : ℕ, Subgroup.derivedSeries G n = ⊥ := hsolv.solvable
  have hm : Subgroup.derivedSeries G (Nat.find hex) = ⊥ := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
      rw [hfind, Subgroup.derivedSeries_zero] at hm
      refine ⟨fun a b ↦ ?_⟩
      have ha : a = 1 := Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top b)
      rw [ha, hb]
  | succ k =>
      rw [hfind] at hm
      have hcomm : ∀ a ∈ Subgroup.derivedSeries G k, ∀ b ∈ Subgroup.derivedSeries G k,
          Commute a b := fun a ha b hb ↦ by
        have hmem : ⁅a, b⁆ ∈ Subgroup.derivedSeries G (k + 1) :=
          Subgroup.commutator_mem_commutator ha hb
        rw [hm, Subgroup.mem_bot] at hmem
        exact commutatorElement_eq_one_iff_commute.mp hmem
      have hk_bot : Subgroup.derivedSeries G k = ⊥ :=
        hno (Subgroup.derivedSeries G k) (Subgroup.derivedSeries_normal G k) hcomm
      exact absurd hk_bot (Nat.find_min hex (hfind ▸ Nat.lt_succ_self k))

private lemma finite_of_eq_bot_of_finiteIndex {G₀ : Subgroup G} [G₀.FiniteIndex]
    (hbot : G₀ = ⊥) : Finite G := by
  have : Finite (G ⧸ G₀) := Subgroup.finite_quotient_of_finiteIndex
  refine Finite.of_injective (QuotientGroup.mk : G → G ⧸ G₀) fun a b hab ↦ ?_
  rw [QuotientGroup.eq, hbot, Subgroup.mem_bot] at hab
  exact eq_of_inv_mul_eq_one hab

/-- If a solvable group `G` contains a finite-index perfect subgroup `G₀`
(`Subgroup.derivedSeries G₀ 1 = ⊤`), then `G₀ = ⊥` and `G` is finite. -/
theorem eq_bot_and_finite_of_isSolvable_of_derivedSeries_one_eq_top [Group.IsSolvable G]
    {G₀ : Subgroup G} [G₀.FiniteIndex] (hperf : Subgroup.derivedSeries G₀ 1 = ⊤) :
    G₀ = ⊥ ∧ Finite G := by
  have hsub : Subsingleton G₀ := subsingleton_of_isSolvable_of_derivedSeries_one_eq_top hperf
  have hbot : G₀ = ⊥ := le_bot_iff.mp fun g hg ↦
    Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : G₀) 1))
  exact ⟨hbot, finite_of_eq_bot_of_finiteIndex hbot⟩

/-- If a solvable group `G` contains a finite-index subgroup `G₀` having no nontrivial abelian
normal subgroup, then `G₀ = ⊥` and `G` is finite. -/
theorem eq_bot_and_finite_of_isSolvable_of_no_nontrivial_abelian_normal [Group.IsSolvable G]
    {G₀ : Subgroup G} [G₀.FiniteIndex]
    (hno : ∀ N : Subgroup G₀, N.Normal → (∀ a ∈ N, ∀ b ∈ N, Commute a b) → N = ⊥) :
    G₀ = ⊥ ∧ Finite G := by
  have hsub : Subsingleton G₀ := subsingleton_of_isSolvable_of_no_nontrivial_abelian_normal hno
  have hbot : G₀ = ⊥ := le_bot_iff.mp fun g hg ↦
    Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : G₀) 1))
  exact ⟨hbot, finite_of_eq_bot_of_finiteIndex hbot⟩

end SolvableSemisimple

end Group

namespace Matrix.GeneralLinearGroup

section ZariskiFiniteCorollaries

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Combined Zariski-closure finiteness theorem in `GL ι R`: if `H ≤ GL ι R` is solvable and its
Zariski closure `zariskiClosureSubgroup H` contains a finite-index perfect subgroup `G₀`, then
`G₀ = ⊥`, `zariskiClosureSubgroup H` is finite, and `H` is finite. -/
theorem eq_bot_and_finite_of_isSolvable_zariskiClosure {H : Subgroup (GL ι R)}
    [Group.IsSolvable H] {G₀ : Subgroup (zariskiClosureSubgroup H)} [G₀.FiniteIndex]
    (hperf : Subgroup.derivedSeries G₀ 1 = ⊤) :
    G₀ = ⊥ ∧ Finite (zariskiClosureSubgroup H) ∧ Finite H := by
  obtain ⟨hbot, hfinZ⟩ := Group.eq_bot_and_finite_of_isSolvable_of_derivedSeries_one_eq_top hperf
  exact ⟨hbot, hfinZ, Finite.of_injective (Subgroup.inclusion (le_zariskiClosureSubgroup H))
    (Subgroup.inclusion_injective (le_zariskiClosureSubgroup H))⟩

/-- Variant of `eq_bot_and_finite_of_isSolvable_zariskiClosure` where `G₀` has no nontrivial
abelian normal subgroup. -/
theorem eq_bot_and_finite_of_isSolvable_zariskiClosure_of_no_abelian_normal
    {H : Subgroup (GL ι R)} [Group.IsSolvable H]
    {G₀ : Subgroup (zariskiClosureSubgroup H)} [G₀.FiniteIndex]
    (hno : ∀ N : Subgroup G₀, N.Normal → (∀ a ∈ N, ∀ b ∈ N, Commute a b) → N = ⊥) :
    G₀ = ⊥ ∧ Finite (zariskiClosureSubgroup H) ∧ Finite H := by
  obtain ⟨hbot, hfinZ⟩ :=
    Group.eq_bot_and_finite_of_isSolvable_of_no_nontrivial_abelian_normal hno
  exact ⟨hbot, hfinZ, Finite.of_injective (Subgroup.inclusion (le_zariskiClosureSubgroup H))
    (Subgroup.inclusion_injective (le_zariskiClosureSubgroup H))⟩

end ZariskiFiniteCorollaries

end Matrix.GeneralLinearGroup

namespace LinearMap.GeneralLinearGroup

section ZariskiFiniteCorollaries

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Coordinate-free Zariski-closure finiteness theorem on a finitely generated free $R$-module `M`:
if `H ≤ GL_R(M)` is solvable and `zariskiClosureSubgroup H` contains a finite-index perfect
subgroup `G₀`, then `G₀ = ⊥`, `zariskiClosureSubgroup H` is finite, and `H` is finite. -/
theorem eq_bot_and_finite_of_isSolvable_zariskiClosure {H : Subgroup (GeneralLinearGroup R M)}
    [Group.IsSolvable H] {G₀ : Subgroup (zariskiClosureSubgroup H)} [G₀.FiniteIndex]
    (hperf : Subgroup.derivedSeries G₀ 1 = ⊤) :
    G₀ = ⊥ ∧ Finite (zariskiClosureSubgroup H) ∧ Finite H := by
  obtain ⟨hbot, hfinZ⟩ := Group.eq_bot_and_finite_of_isSolvable_of_derivedSeries_one_eq_top hperf
  exact ⟨hbot, hfinZ, Finite.of_injective (Subgroup.inclusion (le_zariskiClosureSubgroup H))
    (Subgroup.inclusion_injective (le_zariskiClosureSubgroup H))⟩

end ZariskiFiniteCorollaries

end LinearMap.GeneralLinearGroup

/-! ## 6. Concrete Nontrivial Witnesses over $\mathbb{Q}$ -/

namespace Matrix.GeneralLinearGroup

section Witnesses

private def ratDiagTwo : upperTriangularSubgroup ℚ :=
  ⟨TauCeti.GL2Borel.mk (Units.mk0 (2 : ℚ) (by norm_num)) 1 0,
    mem_upperTriangularSubgroup_iff.mpr (by simp)⟩

private def ratUnitShear : upperTriangularSubgroup ℚ :=
  ⟨upperRightHom (1 : ℚ), mem_upperTriangularSubgroup_iff.mpr (by simp [upperRightHom])⟩

/-- Non-vacuity and sharpness witness: `upperTriangularSubgroup ℚ` is non-abelian
(`derivedSeries _ 1 ≠ ⊥`) yet metabelian (`derivedSeries _ 2 = ⊥`). -/
theorem derivedSeries_upperTriangularSubgroup_one_ne_bot_rat :
    Subgroup.derivedSeries (upperTriangularSubgroup ℚ) 1 ≠ ⊥ ∧
      Subgroup.derivedSeries (upperTriangularSubgroup ℚ) 2 = ⊥ := by
  refine ⟨fun hbot ↦ ?_, derivedSeries_upperTriangularSubgroup_two⟩
  have hcomm : ⁅ratDiagTwo, ratUnitShear⁆ ∈ Subgroup.derivedSeries (upperTriangularSubgroup ℚ) 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute, commute_iff_eq] at hcomm
  have h01 := congrArg (fun g : upperTriangularSubgroup ℚ ↦
    ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hcomm
  simp [ratDiagTwo, ratUnitShear, TauCeti.GL2Borel.coe_mk, upperRightHom,
    Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma upperRightHom_zpow_rat (n : ℤ) :
    (upperRightHom (1 : ℚ)) ^ n = upperRightHom (n : ℚ) := by
  have h : upperRightHom (n • (1 : ℚ)) = (upperRightHom (1 : ℚ)) ^ n :=
    AddChar.map_zsmul_eq_zpow (upperRightHom (R := ℚ)) n 1
  simpa using h.symm

/-- Concrete nontrivial witness for `zariskiClosureSubgroup` in `GL (Fin 2) ℚ`: for the infinite
cyclic subgroup `H = Subgroup.zpowers (upperRightHom (1 : ℚ))` generated by the unit shear
`[[1, 1], [0, 1]]`, we have strict inclusions `⊥ < H < zariskiClosureSubgroup H < ⊤`, with
`zariskiClosureSubgroup H` solvable (in fact containing `upperRightHom (1 / 2)`). -/
theorem strict_lt_zariskiClosureSubgroup_zpowers_shear_rat :
    let H : Subgroup (GL (Fin 2) ℚ) := Subgroup.zpowers (upperRightHom (1 : ℚ))
    ⊥ < H ∧ H < zariskiClosureSubgroup H ∧ zariskiClosureSubgroup H < ⊤ ∧
      Group.IsSolvable (zariskiClosureSubgroup H) := by
  intro H
  have hH_gt_bot : ⊥ < H := by
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have hmem : upperRightHom (1 : ℚ) ∈ (⊥ : Subgroup (GL (Fin 2) ℚ)) :=
      hEq ▸ Subgroup.mem_zpowers (upperRightHom (1 : ℚ))
    rw [Subgroup.mem_bot] at hmem
    have h01 := congrArg (fun g : GL (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hmem
    simp [upperRightHom] at h01
  have hhalf_mem : upperRightHom (1 / 2 : ℚ) ∈ zariskiClosureSubgroup H := by
    rw [mem_zariskiClosureSubgroup_iff, mem_zariskiClosure_iff]
    intro p hp
    let assign : Fin 2 × Fin 2 ⊕ Unit → Polynomial ℚ :=
      Sum.elim
        (fun idx ↦
          if idx = (0, 0) then 1
          else if idx = (0, 1) then Polynomial.X
          else if idx = (1, 0) then 0
          else 1)
        (fun _ ↦ 1)
    let Q : Polynomial ℚ := MvPolynomial.eval₂Hom Polynomial.C assign p
    have hQ (t : ℚ) : Q.eval t = coordEval (upperRightHom t) p := by
      have hhom : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C assign) =
          coordEval (upperRightHom t) := by
        refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun s ↦ ?_)
        rcases s with ⟨i, j⟩ | u
        · fin_cases i <;> fin_cases j <;> simp [assign, upperRightHom]
        · cases u
          have hdet : (upperRightHom t).det = 1 :=
            Units.ext (by simp [upperRightHom, Matrix.det_fin_two])
          rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', coordEval_X_inr, hdet, inv_one,
            Units.val_one]
          simp [assign]
      have h := RingHom.congr_fun hhom p
      simpa only [Q, RingHom.comp_apply, Polynomial.coe_evalRingHom] using h
    have hQ0 : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q
        ((Set.infinite_range_of_injective (Int.cast_injective (α := ℚ))).mono ?_)
      rintro _ ⟨n, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ, ← upperRightHom_zpow_rat]
      exact hp _ (Subgroup.zpow_mem_zpowers (upperRightHom (1 : ℚ)) n)
    rw [← hQ, hQ0, Polynomial.eval_zero]
  have hhalf_notMem : upperRightHom (1 / 2 : ℚ) ∉ H := by
    rintro ⟨n, hn⟩
    dsimp only at hn
    rw [upperRightHom_zpow_rat] at hn
    have hval : (n : ℚ) = 1 / 2 := injective_upperRightHom hn
    have h2 : (2 * n : ℚ) = 1 := by linarith
    have h2z : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega
  have hH_lt_Z : H < zariskiClosureSubgroup H :=
    lt_of_le_of_ne (le_zariskiClosureSubgroup H) fun hEq ↦ hhalf_notMem (hEq ▸ hhalf_mem)
  have hZ_le_B : zariskiClosureSubgroup H ≤ upperTriangularSubgroup ℚ := by
    rw [← zariskiClosureSubgroup_upperTriangularSubgroup]
    refine zariskiClosureSubgroup_mono ?_
    rw [Subgroup.zpowers_le, mem_upperTriangularSubgroup_iff]
    simp [upperRightHom]
  have hZ_lt_top : zariskiClosureSubgroup H < ⊤ := by
    refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    let swap : GL (Fin 2) ℚ :=
      ⟨Matrix.of fun i j ↦ if i = j then 0 else 1,
        Matrix.of fun i j ↦ if i = j then 0 else 1,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hswap : swap ∈ upperTriangularSubgroup ℚ := hZ_le_B (hEq.symm ▸ Subgroup.mem_top swap)
    rw [mem_upperTriangularSubgroup_iff] at hswap
    simp [swap] at hswap
  exact ⟨hH_gt_bot, hH_lt_Z, hZ_lt_top, inferInstance⟩

end Witnesses

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

/-- Concrete perfect non-solvable witness: `SL (Fin 2) ℚ` is perfect
(`Subgroup.derivedSeries _ 1 = ⊤`), nontrivial, and therefore not solvable. -/
theorem isPerfect_and_not_isSolvable_fin_two_rat :
    Subgroup.derivedSeries (SpecialLinearGroup (Fin 2) ℚ) 1 = ⊤ ∧
      Nontrivial (SpecialLinearGroup (Fin 2) ℚ) ∧
      ¬ Group.IsSolvable (SpecialLinearGroup (Fin 2) ℚ) := by
  have hperf : Subgroup.derivedSeries (SpecialLinearGroup (Fin 2) ℚ) 1 = ⊤ := by
    rw [Subgroup.derivedSeries_one]
    exact Matrix.SpecialLinearGroup.commutator_eq_top (a := (2 : ℚ)) (by norm_num) (by norm_num)
  have hnt : Nontrivial (SpecialLinearGroup (Fin 2) ℚ) := by
    refine ⟨Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) 1, 1,
      fun h ↦ ?_⟩
    have h01 := congrArg (fun g : SpecialLinearGroup (Fin 2) ℚ ↦
      (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
    simp [Matrix.SpecialLinearGroup.transvection_coe] at h01
  refine ⟨hperf, hnt, fun hsolv ↦ ?_⟩
  have hsub := Group.subsingleton_of_isSolvable_of_derivedSeries_one_eq_top hperf
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

end Matrix.SpecialLinearGroup
