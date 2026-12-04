module

public import PaperLib.Algebra.KTheory.Determinant.Basic
public import PaperLib.Algebra.KTheory.Determinant.Morita

import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary

/-!
# Relative Special `K₁` and the Relative Whitehead Lemma

For a commutative ring `R` and an ideal `I : Ideal R`, this module develops under standard Lean
axioms the Bass–Milnor–Serre foundations of relative special `K₁`:

1. **Functoriality and stable quotient presentation of `SK₁(R)`**:
   `PaperLib.Algebra.KTheory.SpecialK1.map`, `PaperLib.Algebra.KTheory.SpecialK1.mapEquiv`,
   finite-rank `SLₙ(R)` generators `PaperLib.Algebra.KTheory.SpecialK1.mkSL` (surjective jointly
   over `n ≥ 2`), `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup`, and
   `PaperLib.Algebra.KTheory.SpecialK1.quotientElementaryEquiv : SL(R) / E(R) ≃* SK₁(R)`.
2. **Relative congruence and relative elementary subgroups**:
   `PaperLib.Algebra.KTheory.relativeSL` (`SLₙ(R, I)`),
   `PaperLib.Algebra.KTheory.relativeElementarySubgroup` (`Eₙ(R, I)`),
   `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.relativeSL` (`SL(R, I)`),
   `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.relativeElementarySubgroup` (`E(R, I)`), the
   4-factor relative Whitehead lemma, normality of `E(R, I)` in `GL(R)`, and centrality of
   `GL(R)`-conjugation on `SL(R, I)` modulo `E(R, I)`.
3. **Relative special Whitehead group `SK₁(R, I)`**:
   `PaperLib.Algebra.KTheory.RelativeSpecialK1 R I` as a commutative group,
   `PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL` with `GLₙ(R)`-conjugation invariance,
   functoriality `PaperLib.Algebra.KTheory.RelativeSpecialK1.map` / `mapEquiv`, subring-ideal
   excision surjectivity `PaperLib.Algebra.KTheory.RelativeSpecialK1.map_surjective_of_comap_eq`,
   `PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1`, `Subsingleton (RelativeSpecialK1 R ⊥)`,
   and `PaperLib.Algebra.KTheory.RelativeSpecialK1.topEquiv`.
## Main declarations

* `PaperLib.Algebra.KTheory.SpecialK1.map`, `PaperLib.Algebra.KTheory.SpecialK1.mapEquiv`,
  `PaperLib.Algebra.KTheory.SpecialK1.mkSL`,
  `PaperLib.Algebra.KTheory.SpecialK1.exists_mkSL_of_two_le`,
  `PaperLib.Algebra.KTheory.SpecialK1.map_surjective_of_forall_specialLinearGroup_surjective`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup`,
  `PaperLib.Algebra.KTheory.SpecialK1.quotientElementaryEquiv`.
* `PaperLib.Algebra.KTheory.relativeSL`, `PaperLib.Algebra.KTheory.mem_relativeSL_iff`,
  `PaperLib.Algebra.KTheory.relativeElementarySubgroup`,
  `PaperLib.Algebra.KTheory.subgroupOf_relativeElementarySubgroup_eq_normalClosure`,
  `PaperLib.Algebra.KTheory.upperBlockGL_mem_relativeElementarySubgroup`,
  `PaperLib.Algebra.KTheory.lowerBlockGL_mem_relativeElementarySubgroup`,
  `PaperLib.Algebra.KTheory.reindexGL_fromBlocksGL_inv_mem_relativeElementarySubgroup`.
* `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.relativeSL`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.relativeElementarySubgroup`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.relativeElementarySubgroup_normal`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.conj_mul_inv_mem_relativeElementarySubgroup`,
  and `StableGeneralLinearGroup.commutator_relativeSL_le_relativeElementarySubgroup`.
* `PaperLib.Algebra.KTheory.RelativeSpecialK1`,
  `PaperLib.Algebra.KTheory.instCommGroupRelativeSpecialK1`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.map`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.mapEquiv`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.map_surjective_of_comap_eq`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1`,
  `PaperLib.Algebra.KTheory.instSubsingletonRelativeSpecialK1Bot`,
  `PaperLib.Algebra.KTheory.RelativeSpecialK1.topEquiv`.

## References

* H. Bass, J. Milnor, and J.-P. Serre, *Solution of the congruence subgroup problem for
  $\mathrm{SL}_n$ ($n \ge 3$) and $\mathrm{Sp}_{2n}$ ($n \ge 2$)*, Publ. Math. IHÉS **33** (1967),
  59–137, DOI `10.1007/BF02684586`.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies **72**,
  Princeton University Press, 1971, ISBN `978-0-691-08101-4`, DOI `10.1515/9781400881796`, §§3–4.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013, ISBN `978-0-8218-9132-2`, Ch. III.
-/

public section
noncomputable section
open Matrix TauCeti
open scoped commutatorElement
namespace PaperLib.Algebra.KTheory

/-! ## 1. Covariant functoriality and quotient presentation of `SpecialK1` -/

section SpecialK1
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
private def toAlgebraicK1Hom (A : Type*) [Ring A] :
    TauCeti.StableGeneralLinearGroup A →* TauCeti.AlgebraicK1 A :=
  TauCeti.StableGeneralLinearGroup.lift (TauCeti.AlgebraicK1.mk A) fun _ _ h u ↦
    TauCeti.AlgebraicK1.mk_stabilizeGL h u

private lemma toAlgebraicK1Hom_of {A : Type*} [Ring A] (n : ℕ) (u : GL (Fin n) A) :
    toAlgebraicK1Hom A (TauCeti.StableGeneralLinearGroup.of A n u) =
      TauCeti.AlgebraicK1.mk A n u :=
  TauCeti.StableGeneralLinearGroup.lift_of ..

private lemma toAlgebraicK1Hom_surjective (A : Type*) [Ring A] :
    Function.Surjective (toAlgebraicK1Hom A) := fun y ↦ by
  obtain ⟨n, u, rfl⟩ := TauCeti.AlgebraicK1.exists_mk y
  exact ⟨TauCeti.StableGeneralLinearGroup.of A n u, toAlgebraicK1Hom_of n u⟩

private lemma ker_toAlgebraicK1Hom (A : Type*) [Ring A] :
    (toAlgebraicK1Hom A).ker = TauCeti.StableGeneralLinearGroup.elementarySubgroup A := by
  ext x; obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x
  rw [MonoidHom.mem_ker, toAlgebraicK1Hom_of, TauCeti.AlgebraicK1.mk_eq_one_iff,
    TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup_iff]

private lemma det_toAlgebraicK1Hom (x : TauCeti.StableGeneralLinearGroup R) :
    AlgebraicK1.det R (toAlgebraicK1Hom R x) = StableGeneralLinearGroup.det R x := by
  obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x
  rw [toAlgebraicK1Hom_of, AlgebraicK1.det_mk, StableGeneralLinearGroup.det_of]

private def slOfGLDetEqOne {n : ℕ} (u : GL (Fin n) R) (hu : Matrix.GeneralLinearGroup.det u = 1) :
    Matrix.SpecialLinearGroup (Fin n) R :=
  ⟨(u : Matrix (Fin n) (Fin n) R),
    by rw [← Matrix.GeneralLinearGroup.val_det_apply, hu, Units.val_one]⟩

private lemma toGL_slOfGLDetEqOne {n : ℕ} (u : GL (Fin n) R)
    (hu : Matrix.GeneralLinearGroup.det u = 1) : (slOfGLDetEqOne u hu).toGL = u := Units.ext rfl

private lemma units_map_mapMatrix_eq_map {n : ℕ} (f : R →+* S) (g : GL (Fin n) R) :
    Units.map (f.mapMatrix (m := Fin n)).toMonoidHom g = Matrix.GeneralLinearGroup.map f g :=
  Units.ext rfl

/-- Entrywise application of a ring homomorphism preserves membership in `SpecialK1`. -/
theorem AlgebraicK1.map_mem_specialK1 (f : R →+* S) {x : TauCeti.AlgebraicK1 R}
    (hx : x ∈ SpecialK1 R) : TauCeti.AlgebraicK1.map f x ∈ SpecialK1 S := by
  rw [mem_specialK1_iff] at hx ⊢; rw [AlgebraicK1.det_map, hx, map_one]

/-- Upper-left stabilization `A ↦ A ⊕ 1` on `Matrix.SpecialLinearGroup` for `m ≤ n`. -/
def stabilizeSL {m n : ℕ} (h : m ≤ n) :
    Matrix.SpecialLinearGroup (Fin m) R →* Matrix.SpecialLinearGroup (Fin n) R where
  toFun A := slOfGLDetEqOne (stabilizeGL R h A.toGL)
    (by rw [det_stabilizeGL, Matrix.SpecialLinearGroup.coeToGL_det])
  map_one' := by ext i j; simp [slOfGLDetEqOne]
  map_mul' A B := Matrix.SpecialLinearGroup.toGL_injective <| by
    rw [toGL_slOfGLDetEqOne, map_mul, map_mul, map_mul, toGL_slOfGLDetEqOne, toGL_slOfGLDetEqOne]

@[simp, grind =] theorem toGL_stabilizeSL {m n : ℕ} (h : m ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin m) R) :
    (stabilizeSL h A).toGL = stabilizeGL R h A.toGL := by exact Units.ext rfl

theorem coe_stabilizeSL_apply {m n : ℕ} (h : m ≤ n) (A : Matrix.SpecialLinearGroup (Fin m) R)
    (i j : Fin n) :
    (stabilizeSL h A : Matrix (Fin n) (Fin n) R) i j =
      if hij : (i : ℕ) < m ∧ (j : ℕ) < m then A ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else (1 : Matrix (Fin n) (Fin n) R) i j := by exact coe_stabilizeGL_apply h A.toGL i j

@[simp] theorem stabilizeSL_refl (n : ℕ) :
    stabilizeSL (R := R) (le_refl n) = MonoidHom.id (Matrix.SpecialLinearGroup (Fin n) R) := by
  ext A i j; simp [coe_stabilizeSL_apply]

@[simp] theorem stabilizeSL_stabilizeSL {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin k) R) :
    stabilizeSL hmn (stabilizeSL hkm A) = stabilizeSL (hkm.trans hmn) A :=
  Matrix.SpecialLinearGroup.toGL_injective (by simp)

/-- Stabilization on `SpecialLinearGroup` commutes with `SpecialLinearGroup.map`. -/
theorem stabilizeSL_map {m n : ℕ} (h : m ≤ n) (f : R →+* S)
    (A : Matrix.SpecialLinearGroup (Fin m) R) :
    stabilizeSL h (Matrix.SpecialLinearGroup.map f A) =
      Matrix.SpecialLinearGroup.map f (stabilizeSL h A) := by
  ext i j; simp [coe_stabilizeSL_apply, apply_dite f, apply_ite f, Matrix.one_apply]

variable (R) in
/-- The stable special linear subgroup `SL(R) = ker(det_R) ≤ GL(R)` over a commutative ring `R`. -/
def StableGeneralLinearGroup.specialSubgroup : Subgroup (TauCeti.StableGeneralLinearGroup R) :=
  (StableGeneralLinearGroup.det R).ker

variable (R) in
/-- `StableGeneralLinearGroup.specialSubgroup R` is the kernel of `StableGeneralLinearGroup.det`. -/
theorem StableGeneralLinearGroup.specialSubgroup_def :
    StableGeneralLinearGroup.specialSubgroup R = (StableGeneralLinearGroup.det R).ker := by rfl

@[simp, grind =] theorem StableGeneralLinearGroup.mem_specialSubgroup_iff
    {x : TauCeti.StableGeneralLinearGroup R} :
    x ∈ StableGeneralLinearGroup.specialSubgroup R ↔ StableGeneralLinearGroup.det R x = 1 := by rfl

variable (R) in
/-- The stable elementary subgroup `E(R)` lies in `StableGeneralLinearGroup.specialSubgroup R`. -/
theorem StableGeneralLinearGroup.elementarySubgroup_le_specialSubgroup :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup R ≤
      StableGeneralLinearGroup.specialSubgroup R := by
  rw [TauCeti.StableGeneralLinearGroup.elementarySubgroup_eq_commutator,
    StableGeneralLinearGroup.specialSubgroup_def]
  change ⁅(⊤ : Subgroup (TauCeti.StableGeneralLinearGroup R)), ⊤⁆ ≤
    (StableGeneralLinearGroup.det R).ker
  rw [Subgroup.commutator_le]; intro x _ y _; rw [MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)

namespace SpecialK1
/-- Covariant functoriality `SK₁(f) : SK₁(R) →* SK₁(S)` restricting `TauCeti.AlgebraicK1.map f`. -/
def map (f : R →+* S) : SpecialK1 R →* SpecialK1 S :=
  ((TauCeti.AlgebraicK1.map f).comp (SpecialK1 R).subtype).codRestrict (SpecialK1 S) fun x ↦
    AlgebraicK1.map_mem_specialK1 f x.2

/-- Explicit `codRestrict` description of `SpecialK1.map`. -/
theorem map_def (f : R →+* S) :
    SpecialK1.map f = ((TauCeti.AlgebraicK1.map f).comp (SpecialK1 R).subtype).codRestrict
      (SpecialK1 S) (fun x ↦ AlgebraicK1.map_mem_specialK1 f x.2) := by rfl

@[simp, grind =] theorem coe_map_apply (f : R →+* S) (x : SpecialK1 R) :
    (SpecialK1.map f x : TauCeti.AlgebraicK1 S) = TauCeti.AlgebraicK1.map f x.1 := by rfl

@[simp] theorem map_id : SpecialK1.map (RingHom.id R) = MonoidHom.id (SpecialK1 R) := by
  ext x; simp

/-- `SpecialK1.map` preserves composition of ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) :
    SpecialK1.map (g.comp f) = (SpecialK1.map g).comp (SpecialK1.map f) := by ext x; simp

@[simp] theorem map_map (f : R →+* S) (g : S →+* T) (x : SpecialK1 R) :
    SpecialK1.map g (SpecialK1.map f x) = SpecialK1.map (g.comp f) x := by
  rw [map_comp, MonoidHom.comp_apply]

/-- Group isomorphism `SK₁(R) ≃* SK₁(S)` induced by a ring isomorphism `e : R ≃+* S`. -/
def mapEquiv (e : R ≃+* S) : SpecialK1 R ≃* SpecialK1 S :=
  MonoidHom.toMulEquiv (SpecialK1.map e.toRingHom) (SpecialK1.map e.symm.toRingHom)
    (by ext x; simp) (by ext y; simp)

@[simp, grind =] theorem mapEquiv_apply (e : R ≃+* S) (x : SpecialK1 R) :
    SpecialK1.mapEquiv e x = SpecialK1.map e.toRingHom x := by rfl

@[simp, grind =] theorem mapEquiv_symm_apply (e : R ≃+* S) (y : SpecialK1 S) :
    (SpecialK1.mapEquiv e).symm y = SpecialK1.map e.symm.toRingHom y := by rfl

/-- Canonical homomorphism `SLₙ(R) →* SK₁(R)` sending `A` to the class of `A.toGL`. -/
def mkSL (n : ℕ) : Matrix.SpecialLinearGroup (Fin n) R →* SpecialK1 R :=
  ((TauCeti.AlgebraicK1.mk R n).comp Matrix.SpecialLinearGroup.toGL).codRestrict (SpecialK1 R)
    fun A ↦ by
      rw [mem_specialK1_iff, MonoidHom.comp_apply, AlgebraicK1.det_mk]
      exact Matrix.SpecialLinearGroup.coeToGL_det A

/-- Explicit `codRestrict` description of `SpecialK1.mkSL`. -/
theorem mkSL_def (n : ℕ) :
    SpecialK1.mkSL (R := R) n =
      ((TauCeti.AlgebraicK1.mk R n).comp Matrix.SpecialLinearGroup.toGL).codRestrict (SpecialK1 R)
        (fun A ↦ by
          rw [mem_specialK1_iff, MonoidHom.comp_apply, AlgebraicK1.det_mk]
          exact Matrix.SpecialLinearGroup.coeToGL_det A) := by rfl

@[simp, grind =] theorem coe_mkSL (n : ℕ) (A : Matrix.SpecialLinearGroup (Fin n) R) :
    (SpecialK1.mkSL n A : TauCeti.AlgebraicK1 R) = TauCeti.AlgebraicK1.mk R n A.toGL := by rfl

@[simp, grind =] theorem mkSL_stabilizeSL {m n : ℕ} (h : m ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin m) R) :
    SpecialK1.mkSL n (stabilizeSL h A) = SpecialK1.mkSL m A := by ext; simp

/-- `SpecialK1.mkSL` is invariant under stabilization in `GL`. -/
theorem mkSL_eq_of_toGL_eq_stabilizeGL {m n : ℕ} (h : m ≤ n)
    {A : Matrix.SpecialLinearGroup (Fin m) R} {B : Matrix.SpecialLinearGroup (Fin n) R}
    (hAB : B.toGL = stabilizeGL R h A.toGL) :
    SpecialK1.mkSL n B = SpecialK1.mkSL m A := by
  ext; rw [coe_mkSL, coe_mkSL, hAB, TauCeti.AlgebraicK1.mk_stabilizeGL]

@[simp, grind =] theorem map_mkSL (f : R →+* S) (n : ℕ) (A : Matrix.SpecialLinearGroup (Fin n) R) :
    SpecialK1.map f (SpecialK1.mkSL n A) =
      SpecialK1.mkSL n (Matrix.SpecialLinearGroup.map f A) := by
  ext; rw [coe_map_apply, coe_mkSL, coe_mkSL, TauCeti.AlgebraicK1.map_mk]
  exact congrArg (TauCeti.AlgebraicK1.mk S n) (Units.ext rfl)

theorem mkSL_eq_one_iff {n : ℕ} {A : Matrix.SpecialLinearGroup (Fin n) R} :
    SpecialK1.mkSL n A = 1 ↔
      ∃ k, ∃ h : n ≤ k, stabilizeGL R h A.toGL ∈ TauCeti.elementarySubgroup (Fin k) R := by
  rw [Subtype.ext_iff, Subgroup.coe_one, coe_mkSL, TauCeti.AlgebraicK1.mk_eq_one_iff]

/-- Every element of `SpecialK1 R` is represented by a special linear matrix of size `n ≥ 2`. -/
theorem exists_mkSL_of_two_le (x : SpecialK1 R) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ A : Matrix.SpecialLinearGroup (Fin n) R, SpecialK1.mkSL n A = x := by
  obtain ⟨m, u, hu⟩ := TauCeti.AlgebraicK1.exists_mk x.1
  let v : GL (Fin (max m 2)) R := stabilizeGL R (le_max_left m 2) u
  have hv_mk : TauCeti.AlgebraicK1.mk R (max m 2) v = x.1 := by
    rw [TauCeti.AlgebraicK1.mk_stabilizeGL, hu]
  have hv_det : Matrix.GeneralLinearGroup.det v = 1 := by
    rw [← AlgebraicK1.det_mk (max m 2) v, hv_mk, mem_specialK1_iff.mp x.2]
  exact ⟨max m 2, le_max_right m 2, slOfGLDetEqOne v hv_det,
    Subtype.ext (by rw [coe_mkSL, toGL_slOfGLDetEqOne, hv_mk])⟩

/-- Every element of `SpecialK1 R` is represented by a special linear matrix of some size. -/
theorem exists_mkSL (x : SpecialK1 R) :
    ∃ (n : ℕ) (A : Matrix.SpecialLinearGroup (Fin n) R), SpecialK1.mkSL n A = x := by
  obtain ⟨n, _, A, hA⟩ := exists_mkSL_of_two_le x; exact ⟨n, A, hA⟩

/-- If `Matrix.SpecialLinearGroup.map f : SLₙ(R) →* SLₙ(S)` is surjective for every `n ≥ 2`, then
`SpecialK1.map f : SK₁(R) →* SK₁(S)` is surjective. -/
theorem map_surjective_of_forall_specialLinearGroup_surjective {f : R →+* S}
    (h : ∀ n : ℕ, 2 ≤ n → Function.Surjective
      (Matrix.SpecialLinearGroup.map f :
        Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin n) S)) :
    Function.Surjective (SpecialK1.map f) := fun y ↦ by
  obtain ⟨n, hn, B, rfl⟩ := exists_mkSL_of_two_le y
  obtain ⟨A, rfl⟩ := h n hn B
  exact ⟨SpecialK1.mkSL n A, map_mkSL f n A⟩

variable (R) in
private def specialSubgroupToSpecialK1 :
    StableGeneralLinearGroup.specialSubgroup R →* SpecialK1 R :=
  ((toAlgebraicK1Hom R).comp (StableGeneralLinearGroup.specialSubgroup R).subtype).codRestrict
    (SpecialK1 R) fun x ↦ by
      rw [mem_specialK1_iff, MonoidHom.comp_apply, Subgroup.coe_subtype, det_toAlgebraicK1Hom]
      exact StableGeneralLinearGroup.mem_specialSubgroup_iff.mp x.2

private lemma specialSubgroupToSpecialK1_surjective :
    Function.Surjective (specialSubgroupToSpecialK1 R) := by
  rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := toAlgebraicK1Hom_surjective R y
  refine ⟨⟨x, ?_⟩, rfl⟩
  rw [StableGeneralLinearGroup.mem_specialSubgroup_iff, ← det_toAlgebraicK1Hom]
  exact mem_specialK1_iff.mp hy

private lemma ker_specialSubgroupToSpecialK1 :
    (specialSubgroupToSpecialK1 R).ker =
      (TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
        (StableGeneralLinearGroup.specialSubgroup R) := by
  ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]
  change toAlgebraicK1Hom R x.1 = 1 ↔ _
  rw [← MonoidHom.mem_ker, ker_toAlgebraicK1Hom, Subgroup.mem_subgroupOf]

variable (R) in
/-- Canonical quotient presentation `SL(R) / E(R) ≃* SK₁(R)` over a commutative ring `R`. -/
def quotientElementaryEquiv :
    (StableGeneralLinearGroup.specialSubgroup R ⧸
      (TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
        (StableGeneralLinearGroup.specialSubgroup R)) ≃* SpecialK1 R :=
  (QuotientGroup.quotientMulEquivOfEq ker_specialSubgroupToSpecialK1.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (specialSubgroupToSpecialK1 R)
      specialSubgroupToSpecialK1_surjective)

private lemma coe_quotientElementaryEquiv_mk (x : StableGeneralLinearGroup.specialSubgroup R) :
    (SpecialK1.quotientElementaryEquiv R
        (QuotientGroup.mk (s :=
          (TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
            (StableGeneralLinearGroup.specialSubgroup R)) x) : TauCeti.AlgebraicK1 R) =
      toAlgebraicK1Hom R x.1 := by rfl

@[simp, grind =] theorem quotientElementaryEquiv_mk_of (n : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin n) R) :
    SpecialK1.quotientElementaryEquiv R
        (QuotientGroup.mk (s :=
          (TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
            (StableGeneralLinearGroup.specialSubgroup R))
          ⟨TauCeti.StableGeneralLinearGroup.of R n A.toGL, by
            rw [StableGeneralLinearGroup.mem_specialSubgroup_iff, StableGeneralLinearGroup.det_of]
            exact Matrix.SpecialLinearGroup.coeToGL_det A⟩) = SpecialK1.mkSL n A := by
  ext; rw [coe_quotientElementaryEquiv_mk, toAlgebraicK1Hom_of, coe_mkSL]

@[simp, grind =] theorem quotientElementaryEquiv_symm_mkSL (n : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin n) R) :
    (SpecialK1.quotientElementaryEquiv R).symm (SpecialK1.mkSL n A) =
      QuotientGroup.mk (s :=
        (TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
          (StableGeneralLinearGroup.specialSubgroup R))
        ⟨TauCeti.StableGeneralLinearGroup.of R n A.toGL, by
          rw [StableGeneralLinearGroup.mem_specialSubgroup_iff, StableGeneralLinearGroup.det_of]
          exact Matrix.SpecialLinearGroup.coeToGL_det A⟩ :=
  (SpecialK1.quotientElementaryEquiv R).symm_apply_eq.mpr (quotientElementaryEquiv_mk_of n A).symm

end SpecialK1
end SpecialK1

/-! ## 2. Unstable and stable relative congruence and relative elementary subgroups -/

section RelativeSubgroups
variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
variable (n R I) in
/-- The unstable relative special linear congruence subgroup `SLₙ(R, I)`. -/
def relativeSL : Subgroup (Matrix.SpecialLinearGroup (Fin n) R) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

variable (n R I) in
/-- `relativeSL n R I` is the kernel of `Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)`. -/
theorem relativeSL_def :
    relativeSL n R I = (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by rfl

theorem mem_relativeSL_iff_map_eq_one {n : ℕ} {A : Matrix.SpecialLinearGroup (Fin n) R} :
    A ∈ relativeSL n R I ↔ Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A = 1 := by rfl

private lemma slOfGLDetEqOne_mem_relativeSL {n : ℕ} {u : GL (Fin n) R}
    (hu : Matrix.GeneralLinearGroup.det u = 1)
    (hmap : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u = 1) :
    slOfGLDetEqOne u hu ∈ relativeSL n R I := by
  rw [mem_relativeSL_iff_map_eq_one]; apply Matrix.SpecialLinearGroup.toGL_injective
  have h : (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) (slOfGLDetEqOne u hu)).toGL =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u := Units.ext rfl
  rw [h, hmap, map_one]

/-- Entrywise criterion: `A ∈ relativeSL n R I` iff all entries of `A - 1` lie in `I`. -/
@[grind =] theorem mem_relativeSL_iff {n : ℕ} {A : Matrix.SpecialLinearGroup (Fin n) R} :
    A ∈ relativeSL n R I ↔
      ∀ i j : Fin n,
        (A : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
  rw [mem_relativeSL_iff_map_eq_one, Matrix.SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  change (Ideal.Quotient.mk I) ((A : Matrix (Fin n) (Fin n) R) i j) =
      (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j ↔ _
  have hone : (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j =
      Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) R) i j) := by
    simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk I)]
  rw [hone, Ideal.Quotient.eq]

/-- `stabilizeSL h` maps `relativeSL m R I` into `relativeSL n R I`. -/
theorem stabilizeSL_mem_relativeSL {m n : ℕ} (h : m ≤ n)
    {A : Matrix.SpecialLinearGroup (Fin m) R} (hA : A ∈ relativeSL m R I) :
    stabilizeSL h A ∈ relativeSL n R I := by
  rw [mem_relativeSL_iff_map_eq_one, ← stabilizeSL_map, mem_relativeSL_iff_map_eq_one.mp hA,
    map_one]

/-- Stabilization homomorphism `SLₘ(R, I) →* SLₙ(R, I)` for `m ≤ n`. -/
def stabilizeRelativeSL {m n : ℕ} (h : m ≤ n) : relativeSL m R I →* relativeSL n R I :=
  ((stabilizeSL h).comp (relativeSL m R I).subtype).codRestrict (relativeSL n R I) fun A ↦
    stabilizeSL_mem_relativeSL h A.2

@[simp, grind =] theorem coe_stabilizeRelativeSL {m n : ℕ} (h : m ≤ n) (A : relativeSL m R I) :
    (stabilizeRelativeSL h A : Matrix.SpecialLinearGroup (Fin n) R) = stabilizeSL h A.1 := by rfl

/-- Conjugation of `A : relativeSL n R I` by `g : GL (Fin n) R` inside `relativeSL n R I`. -/
def conjRelativeSL {n : ℕ} (g : GL (Fin n) R) (A : relativeSL n R I) : relativeSL n R I :=
  ⟨slOfGLDetEqOne (g * A.1.toGL * g⁻¹)
      (by rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coeToGL_det, mul_one,
        mul_inv_cancel]),
    slOfGLDetEqOne_mem_relativeSL _ <| by
      have hA : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) A.1.toGL = 1 := by
        have h1 : (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A.1).toGL =
            Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) A.1.toGL := Units.ext rfl
        rw [← h1, mem_relativeSL_iff_map_eq_one.mp A.2, map_one]
      rw [map_mul, map_mul, map_inv, hA, mul_one, mul_inv_cancel]⟩

@[simp, grind =] theorem toGL_coe_conjRelativeSL {n : ℕ} (g : GL (Fin n) R)
    (A : relativeSL n R I) :
    (conjRelativeSL g A).1.toGL = g * A.1.toGL * g⁻¹ := by exact Units.ext rfl

/-- Functoriality of `relativeSL` on matrix entries when `I.map f ≤ J`. -/
theorem map_mem_relativeSL (f : R →+* S) (hIJ : I.map f ≤ J) {n : ℕ}
    {A : Matrix.SpecialLinearGroup (Fin n) R} (hA : A ∈ relativeSL n R I) :
    Matrix.SpecialLinearGroup.map f A ∈ relativeSL n S J := by
  rw [mem_relativeSL_iff] at hA ⊢; intro i j
  have h1 : (1 : Matrix (Fin n) (Fin n) S) i j = f ((1 : Matrix (Fin n) (Fin n) R) i j) := by
    simp [Matrix.one_apply, apply_ite f]
  change f ((A : Matrix (Fin n) (Fin n) R) i j) - (1 : Matrix (Fin n) (Fin n) S) i j ∈ J
  rw [h1, ← map_sub]; exact hIJ (Ideal.mem_map_of_mem f (hA i j))

/-- Induced homomorphism `SLₙ(R, I) →* SLₙ(S, J)` for `f : R →+* S` with `I.map f ≤ J`. -/
def mapRelativeSL (n : ℕ) (f : R →+* S) (hIJ : I.map f ≤ J) :
    relativeSL n R I →* relativeSL n S J :=
  ((Matrix.SpecialLinearGroup.map f).comp (relativeSL n R I).subtype).codRestrict
    (relativeSL n S J) fun A ↦ map_mem_relativeSL f hIJ A.2

@[simp, grind =] theorem coe_mapRelativeSL (n : ℕ) (f : R →+* S) (hIJ : I.map f ≤ J)
    (A : relativeSL n R I) :
    (mapRelativeSL n f hIJ A : Matrix.SpecialLinearGroup (Fin n) S) =
      Matrix.SpecialLinearGroup.map f A.1 := by rfl

variable (n R I) in
/-- The **unstable relative elementary subgroup** `Eₙ(R, I) ≤ GLₙ(R)`, generated by all
`Eₙ(R)`-conjugates `e * transvectionUnit hij a * e⁻¹` with `i ≠ j` and `a ∈ I`. -/
def relativeElementarySubgroup : Subgroup (GL (Fin n) R) :=
  Subgroup.closure {g | ∃ e ∈ elementarySubgroup (Fin n) R,
    ∃ (i j : Fin n) (hij : i ≠ j) (a : R), a ∈ I ∧ e * transvectionUnit hij a * e⁻¹ = g}

variable (n R I) in
/-- Explicit closure description of `relativeElementarySubgroup`. -/
theorem relativeElementarySubgroup_def :
    relativeElementarySubgroup n R I =
      Subgroup.closure {g | ∃ e ∈ elementarySubgroup (Fin n) R, ∃ (i j : Fin n) (hij : i ≠ j)
        (a : R), a ∈ I ∧ e * transvectionUnit hij a * e⁻¹ = g} := by rfl

theorem relativeElementarySubgroup_le_iff {H : Subgroup (GL (Fin n) R)} :
    relativeElementarySubgroup n R I ≤ H ↔
      ∀ e ∈ elementarySubgroup (Fin n) R, ∀ (i j : Fin n) (hij : i ≠ j) {a : R},
        a ∈ I → e * transvectionUnit hij a * e⁻¹ ∈ H := by
  rw [relativeElementarySubgroup_def, Subgroup.closure_le]
  refine ⟨fun h e he i j hij _ ha ↦ h ⟨e, he, i, j, hij, _, ha, rfl⟩, ?_⟩
  rintro h _ ⟨e, he, i, j, hij, a, ha, rfl⟩; exact h e he i j hij ha

variable (n R I) in
/-- `relativeElementarySubgroup n R I` is contained in `elementarySubgroup (Fin n) R`. -/
theorem relativeElementarySubgroup_le_elementarySubgroup :
    relativeElementarySubgroup n R I ≤ elementarySubgroup (Fin n) R :=
  relativeElementarySubgroup_le_iff.mpr fun _ he _ _ hij _ _ ↦
    mul_mem (mul_mem he (transvectionUnit_mem_elementarySubgroup hij _)) (inv_mem he)

/-- Elementary transvections with parameter in `I` belong to `relativeElementarySubgroup n R I`. -/
theorem transvectionUnit_mem_relativeElementarySubgroup {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a : R} (ha : a ∈ I) : transvectionUnit hij a ∈ relativeElementarySubgroup n R I := by
  rw [relativeElementarySubgroup_def]
  exact Subgroup.subset_closure ⟨1, one_mem _, i, j, hij, a, ha, by simp⟩

/-- `relativeElementarySubgroup n R I` is closed under conjugation by `elementarySubgroup`. -/
theorem conj_mem_relativeElementarySubgroup {n : ℕ} {e g : GL (Fin n) R}
    (he : e ∈ elementarySubgroup (Fin n) R) (hg : g ∈ relativeElementarySubgroup n R I) :
    e * g * e⁻¹ ∈ relativeElementarySubgroup n R I := by
  rw [relativeElementarySubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨e', he', i, j, hij, a, ha, rfl⟩
    rw [show e * (e' * transvectionUnit hij a * e'⁻¹) * e⁻¹ =
      (e * e') * transvectionUnit hij a * (e * e')⁻¹ by group, relativeElementarySubgroup_def]
    exact Subgroup.subset_closure ⟨e * e', mul_mem he he', i, j, hij, a, ha, rfl⟩
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [show e * (x * y) * e⁻¹ = (e * x * e⁻¹) * (e * y * e⁻¹) by group]; exact mul_mem ihx ihy
  | inv x _ ihx => rw [show e * x⁻¹ * e⁻¹ = (e * x * e⁻¹)⁻¹ by group]; exact inv_mem ihx

variable (n R I) in
/-- `Eₙ(R, I)` is a normal subgroup of `Eₙ(R)`. -/
instance instNormalRelativeElementarySubgroupOfElementary :
    ((relativeElementarySubgroup n R I).subgroupOf (elementarySubgroup (Fin n) R)).Normal where
  conj_mem _ hx e := conj_mem_relativeElementarySubgroup e.2 hx

variable (n R I) in
/-- Inside `elementarySubgroup (Fin n) R`, `relativeElementarySubgroup n R I` coincides with the
normal closure of the elementary transvections with parameter in `I`. -/
theorem subgroupOf_relativeElementarySubgroup_eq_normalClosure :
    (relativeElementarySubgroup n R I).subgroupOf (elementarySubgroup (Fin n) R) =
      Subgroup.normalClosure {x : elementarySubgroup (Fin n) R |
        ∃ (i j : Fin n) (hij : i ≠ j) (a : R), a ∈ I ∧ transvectionUnit hij a = x.1} := by
  set S : Set (elementarySubgroup (Fin n) R) :=
    {x | ∃ (i j : Fin n) (hij : i ≠ j) (a : R), a ∈ I ∧ transvectionUnit hij a = x.1}
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · have hle : relativeElementarySubgroup n R I ≤
        (Subgroup.normalClosure S).map (elementarySubgroup (Fin n) R).subtype := by
      refine relativeElementarySubgroup_le_iff.mpr fun e he i j hij {a} ha ↦ ?_
      let e' : elementarySubgroup (Fin n) R := ⟨e, he⟩
      let t' : elementarySubgroup (Fin n) R :=
        ⟨transvectionUnit hij a, transvectionUnit_mem_elementarySubgroup hij a⟩
      exact ⟨e' * t' * e'⁻¹, Subgroup.normalClosure_normal.conj_mem t'
        (Subgroup.subset_normalClosure (s := S) ⟨i, j, hij, a, ha, rfl⟩) e', rfl⟩
    intro x hx; obtain ⟨y, hy, hyx⟩ := hle hx; exact Subtype.ext hyx ▸ hy
  · rintro x ⟨i, j, hij, a, ha, hx⟩
    change x.1 ∈ relativeElementarySubgroup n R I; rw [← hx]
    exact transvectionUnit_mem_relativeElementarySubgroup hij ha

/-- Every matrix in `relativeElementarySubgroup n R I` has determinant `1`. -/
theorem det_eq_one_of_mem_relativeElementarySubgroup {n : ℕ} {g : GL (Fin n) R}
    (hg : g ∈ relativeElementarySubgroup n R I) : Matrix.GeneralLinearGroup.det g = 1 := by
  refine (relativeElementarySubgroup_le_iff (H := Matrix.GeneralLinearGroup.det.ker)).mpr
    (fun e _ i j hij {_} _ ↦ ?_) hg
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, det_transvectionUnit, mul_one, mul_inv_cancel]

/-- Every matrix in `relativeElementarySubgroup n R I` maps to `1` in `GL (Fin n) (R ⧸ I)`. -/
theorem map_mk_eq_one_of_mem_relativeElementarySubgroup {n : ℕ} {g : GL (Fin n) R}
    (hg : g ∈ relativeElementarySubgroup n R I) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1 := by
  refine (relativeElementarySubgroup_le_iff
    (H := (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker)).mpr
    (fun e _ i j hij {a} ha ↦ ?_) hg
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_transvectionUnit,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha, transvectionUnit_zero, mul_one, mul_inv_cancel]

/-- Functoriality of `relativeElementarySubgroup` along `f : R →+* S` with `I.map f ≤ J`. -/
theorem map_relativeElementarySubgroup_le {n : ℕ} (f : R →+* S) (hIJ : I.map f ≤ J) :
    (relativeElementarySubgroup n R I).map (Matrix.GeneralLinearGroup.map f) ≤
      relativeElementarySubgroup n S J := by
  refine Subgroup.map_le_iff_le_comap.mpr
    (relativeElementarySubgroup_le_iff.mpr fun e he i j hij {a} ha ↦ ?_)
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, map_transvectionUnit]
  exact conj_mem_relativeElementarySubgroup (map_elementarySubgroup_le f ⟨e, he, rfl⟩)
    (transvectionUnit_mem_relativeElementarySubgroup hij (hIJ (Ideal.mem_map_of_mem f ha)))

/-- Stabilization maps `relativeElementarySubgroup m R I` into
`relativeElementarySubgroup n R I`. -/
theorem map_stabilizeGL_relativeElementarySubgroup_le {m n : ℕ} (h : m ≤ n) :
    (relativeElementarySubgroup m R I).map (stabilizeGL R h) ≤
      relativeElementarySubgroup n R I := by
  refine Subgroup.map_le_iff_le_comap.mpr
    (relativeElementarySubgroup_le_iff.mpr fun e he i j hij {a} ha ↦ ?_)
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, stabilizeGL_transvectionUnit]
  exact conj_mem_relativeElementarySubgroup
    (map_stabilizeGL_elementarySubgroup_le h ⟨e, he, rfl⟩)
    (transvectionUnit_mem_relativeElementarySubgroup _ ha)

private lemma reindexGL_blockHom_mem_relativeElementarySubgroup {a b m k : ℕ}
    (F : Matrix (Fin a) (Fin b) R → GL (Fin m ⊕ Fin k) R) (hF0 : F 0 = 1)
    (hFadd : ∀ M N, F (M + N) = F M * F N)
    (hFsingle : ∀ (i : Fin a) (j : Fin b) {c : R}, c ∈ I →
      finSumFinEquiv.reindexGL R (F (Matrix.single i j c)) ∈
        relativeElementarySubgroup (m + k) R I)
    {M : Matrix (Fin a) (Fin b) R} (hM : ∀ i j, M i j ∈ I) :
    finSumFinEquiv.reindexGL R (F M) ∈ relativeElementarySubgroup (m + k) R I := by
  classical
  have hsum_eq : M = ∑ p : Fin a × Fin b, Matrix.single p.1 p.2 (M p.1 p.2) := by
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp; rw [Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext h.1 h.2) hp
    · exact fun hij ↦ absurd (Finset.mem_univ (i, j)) hij
  suffices ∀ s : Finset (Fin a × Fin b),
      finSumFinEquiv.reindexGL R (F (∑ p ∈ s, Matrix.single p.1 p.2 (M p.1 p.2))) ∈
        relativeElementarySubgroup (m + k) R I by rw [hsum_eq]; exact this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [hF0]
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, hFadd, map_mul]; exact mul_mem (hFsingle p.1 p.2 (hM p.1 p.2)) ih

/-- An upper block unipotent matrix `upperBlockGL X` with entries of `X` in `I` belongs (after
`finSumFinEquiv` reindexing) to `relativeElementarySubgroup (m + k) R I`. -/
theorem upperBlockGL_mem_relativeElementarySubgroup {m k : ℕ} {X : Matrix (Fin m) (Fin k) R}
    (hX : ∀ i j, X i j ∈ I) :
    finSumFinEquiv.reindexGL R (upperBlockGL X) ∈ relativeElementarySubgroup (m + k) R I :=
  reindexGL_blockHom_mem_relativeElementarySubgroup upperBlockGL upperBlockGL_zero
    upperBlockGL_add (fun i j {c} hc ↦ by
      have hs : upperBlockGL (Matrix.single i j c) =
          transvectionUnit (Sum.inl_ne_inr (a := i) (b := j)) c := by
        ext (p | p) (q | q) <;>
          simp [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply, Matrix.one_apply]
      rw [hs, finSumFinEquiv.reindexGL_transvectionUnit]
      exact transvectionUnit_mem_relativeElementarySubgroup _ hc) hX

/-- A lower block unipotent matrix `lowerBlockGL Y` with entries of `Y` in `I` belongs (after
`finSumFinEquiv` reindexing) to `relativeElementarySubgroup (m + k) R I`. -/
theorem lowerBlockGL_mem_relativeElementarySubgroup {m k : ℕ} {Y : Matrix (Fin k) (Fin m) R}
    (hY : ∀ i j, Y i j ∈ I) :
    finSumFinEquiv.reindexGL R (lowerBlockGL Y) ∈ relativeElementarySubgroup (m + k) R I :=
  reindexGL_blockHom_mem_relativeElementarySubgroup lowerBlockGL lowerBlockGL_zero
    lowerBlockGL_add (fun i j {c} hc ↦ by
      have hs : lowerBlockGL (Matrix.single i j c) =
          transvectionUnit (Sum.inr_ne_inl (a := j) (b := i)) c := by
        ext (p | p) (q | q) <;>
          simp [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply, Matrix.one_apply]
      rw [hs, finSumFinEquiv.reindexGL_transvectionUnit]
      exact transvectionUnit_mem_relativeElementarySubgroup _ hc) hY

private lemma sub_one_apply_mem_of_map_mk_eq_one {m : ℕ} {u : GL (Fin m) R}
    (hu : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u = 1) (i j : Fin m) :
    ((u : Matrix (Fin m) (Fin m) R) - 1) i j ∈ I := by
  have hij : ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u : GL (Fin m) (R ⧸ I)) :
      Matrix (Fin m) (Fin m) (R ⧸ I)) i j = (1 : Matrix (Fin m) (Fin m) (R ⧸ I)) i j := by
    rw [hu, Units.val_one]
  change Ideal.Quotient.mk I ((u : Matrix (Fin m) (Fin m) R) i j) =
    (1 : Matrix (Fin m) (Fin m) (R ⧸ I)) i j at hij
  have hone : (1 : Matrix (Fin m) (Fin m) (R ⧸ I)) i j =
      Ideal.Quotient.mk I ((1 : Matrix (Fin m) (Fin m) R) i j) := by
    simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk I)]
  rw [hone, Ideal.Quotient.eq] at hij; simpa only [Matrix.sub_apply] using hij

private lemma fromBlocks_relative_whitehead_id {m : ℕ} (U V : Matrix (Fin m) (Fin m) R)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    fromBlocks U 0 0 V =
      fromBlocks 1 (U - 1) 0 1 * (fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 1 1 *
        fromBlocks 1 (V - 1) 0 1 * fromBlocks 1 0 (-1) 1) * fromBlocks 1 0 (1 - U) 1 := by
  have hmid₁ : fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 1 1 * fromBlocks 1 (V - 1) 0 1 =
      fromBlocks 1 (V - 1) 1 V := by simp [fromBlocks_multiply]
  have hmid₂ : fromBlocks 1 (V - 1) 1 V * fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 (-1) 1 =
      fromBlocks (1 - (V - 1)) (V - 1) (1 - V) V := by simp [fromBlocks_multiply, sub_eq_add_neg]
  have hleft : fromBlocks 1 (U - 1) 0 1 * fromBlocks (1 - (V - 1)) (V - 1) (1 - V) V =
      fromBlocks U 0 (1 - V) V := by
    have h11 : (1 - (V - 1)) + (U - 1) * (1 - V) = U := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hUV]; abel
    have h12 : (V - 1) + (U - 1) * V = 0 := by rw [sub_mul, one_mul, hUV]; abel
    simp [fromBlocks_multiply, h11, h12]
  have hright : fromBlocks U 0 (1 - V) V * fromBlocks 1 0 (1 - U) 1 = fromBlocks U 0 0 V := by
    have h21 : (1 - V) + V * (1 - U) = 0 := by rw [mul_sub, mul_one, hVU]; abel
    simp [fromBlocks_multiply, h21]
  rw [hmid₁, hmid₂, hleft, hright]

/-- **Relative Whitehead Lemma**: if `u ∈ GL (Fin m) R` reduces to `1` modulo `I`, then `u ⊕ u⁻¹`
(reindexed to `Fin (m + m)`) belongs to `relativeElementarySubgroup (m + m) R I`. -/
theorem reindexGL_fromBlocksGL_inv_mem_relativeElementarySubgroup {m : ℕ} {u : GL (Fin m) R}
    (hu : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u = 1) :
    finSumFinEquiv.reindexGL R (fromBlocksGL (u, u⁻¹)) ∈
      relativeElementarySubgroup (m + m) R I := by
  let U : Matrix (Fin m) (Fin m) R := u
  let V : Matrix (Fin m) (Fin m) R := (u⁻¹ : GL (Fin m) R)
  have hu_inv : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u⁻¹ = 1 := by
    rw [map_inv, hu, inv_one]
  have hfac : fromBlocksGL (u, u⁻¹) = upperBlockGL (U - 1) *
      (lowerBlockGL (1 : Matrix (Fin m) (Fin m) R) * upperBlockGL (V - 1) *
        (lowerBlockGL (1 : Matrix (Fin m) (Fin m) R))⁻¹) * lowerBlockGL (1 - U) := Units.ext <| by
    simp only [Units.val_mul, lowerBlockGL_inv, coe_fromBlocksGL, coe_upperBlockGL,
      coe_lowerBlockGL]
    exact fromBlocks_relative_whitehead_id U V u.val_inv u.inv_val
  rw [hfac, map_mul, map_mul, map_mul, map_mul, map_inv]
  have h1 := upperBlockGL_mem_relativeElementarySubgroup (sub_one_apply_mem_of_map_mk_eq_one hu)
  have h2_in := upperBlockGL_mem_relativeElementarySubgroup
    (sub_one_apply_mem_of_map_mk_eq_one hu_inv)
  have hL1 : finSumFinEquiv.reindexGL R (lowerBlockGL (1 : Matrix (Fin m) (Fin m) R)) ∈
      elementarySubgroup (Fin (m + m)) R := by
    rw [← finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R)]
    exact ⟨_, lowerBlockGL_mem_elementarySubgroup 1, rfl⟩
  have h3 : finSumFinEquiv.reindexGL R (lowerBlockGL (1 - U)) ∈
      relativeElementarySubgroup (m + m) R I :=
    lowerBlockGL_mem_relativeElementarySubgroup fun i j ↦ by
      rw [show (1 - U) i j = -((U - 1) i j) by simp]
      exact I.neg_mem (sub_one_apply_mem_of_map_mk_eq_one hu i j)
  exact mul_mem (mul_mem h1 (conj_mem_relativeElementarySubgroup hL1 h2_in)) h3

/-- Stabilizing `g * h * g⁻¹` to size `m + m` lands in `relativeElementarySubgroup (m + m) R I`
for every `g : GL (Fin m) R` and `h ∈ relativeElementarySubgroup m R I`. -/
theorem stabilizeGL_conj_mem_relativeElementarySubgroup {m : ℕ} (g : GL (Fin m) R)
    {h : GL (Fin m) R} (hh : h ∈ relativeElementarySubgroup m R I) :
    stabilizeGL R (Nat.le_add_right m m) (g * h * g⁻¹) ∈
      relativeElementarySubgroup (m + m) R I := by
  rw [stabilizeGL_eq_reindexGL_fromBlocksGL]
  have hsplit : fromBlocksGL (g * h * g⁻¹, (1 : GL (Fin m) R)) =
      fromBlocksGL (g, g⁻¹) * fromBlocksGL (h, 1) * (fromBlocksGL (g, g⁻¹))⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]; simp
  rw [hsplit, map_mul, map_mul, map_inv, ← stabilizeGL_eq_reindexGL_fromBlocksGL]
  have hw : finSumFinEquiv.reindexGL R (fromBlocksGL (g, g⁻¹)) ∈
      elementarySubgroup (Fin (m + m)) R := by
    rw [← finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R)]
    exact ⟨_, fromBlocksGL_inv_mem_elementarySubgroup g, rfl⟩
  exact conj_mem_relativeElementarySubgroup hw
    (map_stabilizeGL_relativeElementarySubgroup_le (Nat.le_add_right m m) ⟨h, hh, rfl⟩)

end RelativeSubgroups

section StableRelativeSubgroups
variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
variable (R I) in
/-- The **stable relative special linear subgroup** `SL(R, I) = ker(GL(R) → GL(R/I)) ⊓ SL(R)`. -/
def StableGeneralLinearGroup.relativeSL : Subgroup (TauCeti.StableGeneralLinearGroup R) :=
  (StableGeneralLinearGroup.map (Ideal.Quotient.mk I)).ker ⊓
    StableGeneralLinearGroup.specialSubgroup R

variable (R I) in
/-- Explicit intersection formula for `StableGeneralLinearGroup.relativeSL`. -/
theorem StableGeneralLinearGroup.relativeSL_def :
    StableGeneralLinearGroup.relativeSL R I =
      (StableGeneralLinearGroup.map (Ideal.Quotient.mk I)).ker ⊓
        StableGeneralLinearGroup.specialSubgroup R := by rfl

/-- Every element of `StableGeneralLinearGroup.relativeSL R I` reduces to `1` in `GL(R/I)`. -/
theorem StableGeneralLinearGroup.map_quotientMk_eq_one_of_mem_relativeSL
    {x : TauCeti.StableGeneralLinearGroup R} (hx : x ∈ StableGeneralLinearGroup.relativeSL R I) :
    StableGeneralLinearGroup.map (Ideal.Quotient.mk I) x = 1 := by
  rw [StableGeneralLinearGroup.relativeSL_def, Subgroup.mem_inf] at hx
  exact MonoidHom.mem_ker.mp hx.1

variable (R I) in
/-- `StableGeneralLinearGroup.relativeSL R I` lies in `StableGeneralLinearGroup.specialSubgroup`. -/
theorem StableGeneralLinearGroup.relativeSL_le_specialSubgroup :
    StableGeneralLinearGroup.relativeSL R I ≤ StableGeneralLinearGroup.specialSubgroup R :=
  inf_le_right

variable (R I) in
private def StableGeneralLinearGroup.ofRelativeSL (n : ℕ) :
    PaperLib.Algebra.KTheory.relativeSL n R I →* StableGeneralLinearGroup.relativeSL R I :=
  (((TauCeti.StableGeneralLinearGroup.of R n).comp Matrix.SpecialLinearGroup.toGL).comp
      (PaperLib.Algebra.KTheory.relativeSL n R I).subtype).codRestrict
    (StableGeneralLinearGroup.relativeSL R I) fun A ↦ by
    rw [StableGeneralLinearGroup.relativeSL_def, Subgroup.mem_inf]; refine ⟨?_, ?_⟩
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        StableGeneralLinearGroup.map_of]
      have hmap : Units.map ((Ideal.Quotient.mk I).mapMatrix (m := Fin n)).toMonoidHom A.1.toGL =
          (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) A.1).toGL := Units.ext rfl
      rw [hmap, mem_relativeSL_iff_map_eq_one.mp A.2, map_one, map_one]
    · rw [StableGeneralLinearGroup.mem_specialSubgroup_iff, MonoidHom.comp_apply,
        MonoidHom.comp_apply, Subgroup.coe_subtype, StableGeneralLinearGroup.det_of]
      exact Matrix.SpecialLinearGroup.coeToGL_det A.1

private lemma StableGeneralLinearGroup.ofRelativeSL_stabilizeRelativeSL {m n : ℕ} (h : m ≤ n)
    (A : PaperLib.Algebra.KTheory.relativeSL m R I) :
    StableGeneralLinearGroup.ofRelativeSL R I n (stabilizeRelativeSL h A) =
      StableGeneralLinearGroup.ofRelativeSL R I m A :=
  Subtype.ext <| by
    change TauCeti.StableGeneralLinearGroup.of R n (stabilizeRelativeSL h A).1.toGL =
      TauCeti.StableGeneralLinearGroup.of R m A.1.toGL; simp

theorem StableGeneralLinearGroup.mem_relativeSL_iff {x : TauCeti.StableGeneralLinearGroup R} :
    x ∈ StableGeneralLinearGroup.relativeSL R I ↔
      ∃ (n : ℕ) (A : PaperLib.Algebra.KTheory.relativeSL n R I),
        TauCeti.StableGeneralLinearGroup.of R n A.1.toGL = x := by
  refine ⟨fun hx ↦ ?_,
    fun ⟨n, A, hA⟩ ↦ hA ▸ (StableGeneralLinearGroup.ofRelativeSL R I n A).2⟩
  have hker := StableGeneralLinearGroup.map_quotientMk_eq_one_of_mem_relativeSL hx
  have hdet := StableGeneralLinearGroup.relativeSL_le_specialSubgroup R I hx
  obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x
  have hd : Matrix.GeneralLinearGroup.det u = 1 := by
    rwa [StableGeneralLinearGroup.mem_specialSubgroup_iff, StableGeneralLinearGroup.det_of] at hdet
  have hu_map : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u = 1 := by
    rw [StableGeneralLinearGroup.map_of, units_map_mapMatrix_eq_map] at hker
    exact TauCeti.StableGeneralLinearGroup.of_injective n (hker.trans (map_one _).symm)
  exact ⟨n, ⟨slOfGLDetEqOne u hd, slOfGLDetEqOne_mem_relativeSL hd hu_map⟩,
    by rw [toGL_slOfGLDetEqOne]⟩

/-- Functoriality of `StableGeneralLinearGroup.relativeSL` along `(f, hIJ)`. -/
theorem StableGeneralLinearGroup.map_mem_relativeSL (f : R →+* S) (hIJ : I.map f ≤ J)
    {x : TauCeti.StableGeneralLinearGroup R} (hx : x ∈ StableGeneralLinearGroup.relativeSL R I) :
    StableGeneralLinearGroup.map f x ∈ StableGeneralLinearGroup.relativeSL S J := by
  obtain ⟨n, A, rfl⟩ := StableGeneralLinearGroup.mem_relativeSL_iff.mp hx
  rw [StableGeneralLinearGroup.map_of, StableGeneralLinearGroup.mem_relativeSL_iff]
  exact ⟨n, mapRelativeSL n f hIJ A,
    congrArg (TauCeti.StableGeneralLinearGroup.of S n) (Units.ext rfl)⟩

variable (R I) in
/-- The **stable relative elementary subgroup** `E(R, I) ≤ GL(R)`. -/
def StableGeneralLinearGroup.relativeElementarySubgroup :
    Subgroup (TauCeti.StableGeneralLinearGroup R) :=
  ⨆ n : ℕ, (PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I).map
    (TauCeti.StableGeneralLinearGroup.of R n)

variable (R I) in
/-- Explicit `iSup` description of `StableGeneralLinearGroup.relativeElementarySubgroup`. -/
theorem StableGeneralLinearGroup.relativeElementarySubgroup_def :
    StableGeneralLinearGroup.relativeElementarySubgroup R I =
      ⨆ n : ℕ,
        (PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I).map
          (TauCeti.StableGeneralLinearGroup.of R n) := by rfl

private theorem StableGeneralLinearGroup.monotone_map_relativeElementarySubgroup :
    Monotone fun n : ℕ ↦
      (PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I).map
        (TauCeti.StableGeneralLinearGroup.of R n) := by
  intro m n h; dsimp only
  rw [← TauCeti.StableGeneralLinearGroup.of_comp_stabilizeGL h, ← Subgroup.map_map]
  exact Subgroup.map_mono (map_stabilizeGL_relativeElementarySubgroup_le h)

theorem StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff
    {x : TauCeti.StableGeneralLinearGroup R} :
    x ∈ StableGeneralLinearGroup.relativeElementarySubgroup R I ↔
      ∃ n : ℕ, ∃ g ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I,
        TauCeti.StableGeneralLinearGroup.of R n g = x := by
  rw [StableGeneralLinearGroup.relativeElementarySubgroup_def, Subgroup.mem_iSup_of_directed
    StableGeneralLinearGroup.monotone_map_relativeElementarySubgroup.directed_le]
  simp only [Subgroup.mem_map]

/-- Finite-size relative elementary matrices map into `relativeElementarySubgroup R I`. -/
theorem StableGeneralLinearGroup.of_mem_relativeElementarySubgroup {n : ℕ} {g : GL (Fin n) R}
    (hg : g ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I) :
    TauCeti.StableGeneralLinearGroup.of R n g ∈
      StableGeneralLinearGroup.relativeElementarySubgroup R I :=
  StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff.mpr ⟨n, g, hg, rfl⟩

theorem StableGeneralLinearGroup.of_mem_relativeElementarySubgroup_iff {n : ℕ}
    {u : GL (Fin n) R} :
    TauCeti.StableGeneralLinearGroup.of R n u ∈
        StableGeneralLinearGroup.relativeElementarySubgroup R I ↔
      ∃ k : ℕ, ∃ h : n ≤ k,
        stabilizeGL R h u ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup k R I := by
  refine ⟨fun hu ↦ ?_,
    fun ⟨k, h, hu⟩ ↦ TauCeti.StableGeneralLinearGroup.of_stabilizeGL h u ▸
      StableGeneralLinearGroup.of_mem_relativeElementarySubgroup hu⟩
  obtain ⟨m, v, hv, hvu⟩ := StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff.mp hu
  obtain ⟨k, hmk, hnk⟩ := exists_ge_ge m n
  rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hmk,
    ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hnk] at hvu
  exact ⟨k, hnk, TauCeti.StableGeneralLinearGroup.of_injective k hvu ▸
    map_stabilizeGL_relativeElementarySubgroup_le hmk ⟨v, hv, rfl⟩⟩

/-- Functoriality of `StableGeneralLinearGroup.relativeElementarySubgroup` along `(f, hIJ)`. -/
theorem StableGeneralLinearGroup.map_mem_relativeElementarySubgroup (f : R →+* S)
    (hIJ : I.map f ≤ J) {x : TauCeti.StableGeneralLinearGroup R}
    (hx : x ∈ StableGeneralLinearGroup.relativeElementarySubgroup R I) :
    StableGeneralLinearGroup.map f x ∈
      StableGeneralLinearGroup.relativeElementarySubgroup S J := by
  obtain ⟨n, g, hg, rfl⟩ := StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff.mp hx
  rw [StableGeneralLinearGroup.map_of, units_map_mapMatrix_eq_map]
  exact StableGeneralLinearGroup.of_mem_relativeElementarySubgroup
    (map_relativeElementarySubgroup_le f hIJ ⟨g, hg, rfl⟩)

variable (R I) in
/-- `StableGeneralLinearGroup.relativeElementarySubgroup R I` lies in `elementarySubgroup R`. -/
theorem StableGeneralLinearGroup.relativeElementarySubgroup_le_elementarySubgroup :
    StableGeneralLinearGroup.relativeElementarySubgroup R I ≤
      TauCeti.StableGeneralLinearGroup.elementarySubgroup R := fun _ hx ↦ by
  obtain ⟨n, g, hg, rfl⟩ := StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff.mp hx
  exact TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup
    (PaperLib.Algebra.KTheory.relativeElementarySubgroup_le_elementarySubgroup n R I hg)

variable (R I) in
/-- `StableGeneralLinearGroup.relativeElementarySubgroup R I` lies in `relativeSL R I`. -/
theorem StableGeneralLinearGroup.relativeElementarySubgroup_le_relativeSL :
    StableGeneralLinearGroup.relativeElementarySubgroup R I ≤
      StableGeneralLinearGroup.relativeSL R I := fun _ hx ↦ by
  obtain ⟨n, g, hg, rfl⟩ := StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff.mp hx
  rw [StableGeneralLinearGroup.relativeSL_def, Subgroup.mem_inf]; refine ⟨?_, ?_⟩
  · rw [MonoidHom.mem_ker, StableGeneralLinearGroup.map_of, units_map_mapMatrix_eq_map,
      map_mk_eq_one_of_mem_relativeElementarySubgroup hg, map_one]
  · rw [StableGeneralLinearGroup.mem_specialSubgroup_iff, StableGeneralLinearGroup.det_of]
    exact det_eq_one_of_mem_relativeElementarySubgroup hg

/-- **Normality of `E(R, I)` in `GL(R)`**: the stable relative elementary subgroup is normal in the
entire stable general linear group `TauCeti.StableGeneralLinearGroup R`. -/
instance StableGeneralLinearGroup.relativeElementarySubgroup_normal :
    (StableGeneralLinearGroup.relativeElementarySubgroup R I).Normal where
  conj_mem x hx g := by
    obtain ⟨m, h, hh, rfl⟩ := StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff.mp hx
    obtain ⟨n, v, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of g
    obtain ⟨k, hmk, hnk⟩ := exists_ge_ge m n
    rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hmk h,
      ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hnk v, ← map_inv, ← map_mul, ← map_mul,
      ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.le_add_right k k)]
    exact StableGeneralLinearGroup.of_mem_relativeElementarySubgroup
      (stabilizeGL_conj_mem_relativeElementarySubgroup (stabilizeGL R hnk v)
        (map_stabilizeGL_relativeElementarySubgroup_le hmk ⟨h, hh, rfl⟩))

/-- **Centrality of `GL(R)`-conjugation modulo `E(R, I)`**: for any `x ∈ ker(GL(R) → GL(R/I))` and
`g : TauCeti.StableGeneralLinearGroup R`, `g * x * g⁻¹ * x⁻¹ ∈ relativeElementarySubgroup R I`. -/
theorem StableGeneralLinearGroup.conj_mul_inv_mem_relativeElementarySubgroup_of_mem_ker
    {x : TauCeti.StableGeneralLinearGroup R}
    (hx : x ∈ (StableGeneralLinearGroup.map (Ideal.Quotient.mk I)).ker)
    (g : TauCeti.StableGeneralLinearGroup R) :
    g * x * g⁻¹ * x⁻¹ ∈ StableGeneralLinearGroup.relativeElementarySubgroup R I := by
  obtain ⟨m, v, u, rfl, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of₂ g x
  have hu : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u = 1 := by
    rw [MonoidHom.mem_ker, StableGeneralLinearGroup.map_of, units_map_mapMatrix_eq_map] at hx
    exact TauCeti.StableGeneralLinearGroup.of_injective m (hx.trans (map_one _).symm)
  let w : GL (Fin (m + m)) R := finSumFinEquiv.reindexGL R (fromBlocksGL (u, u⁻¹))
  have hw := StableGeneralLinearGroup.of_mem_relativeElementarySubgroup
    (reindexGL_fromBlocksGL_inv_mem_relativeElementarySubgroup hu)
  have hstab : stabilizeGL R (Nat.le_add_right m m) (v * u * v⁻¹ * u⁻¹) =
      stabilizeGL R (Nat.le_add_right m m) v * w *
        (stabilizeGL R (Nat.le_add_right m m) v)⁻¹ * w⁻¹ := by
    rw [stabilizeGL_eq_reindexGL_fromBlocksGL, stabilizeGL_eq_reindexGL_fromBlocksGL]
    have hprod : fromBlocksGL (v * u * v⁻¹ * u⁻¹, (1 : GL (Fin m) R)) =
        fromBlocksGL (v, (1 : GL (Fin m) R)) * fromBlocksGL (u, u⁻¹) *
          (fromBlocksGL (v, (1 : GL (Fin m) R)))⁻¹ * (fromBlocksGL (u, u⁻¹))⁻¹ := by
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]; simp
    rw [hprod, map_mul, map_mul, map_mul, map_inv, map_inv]
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.le_add_right m m), hstab,
    map_mul, map_mul, map_mul, map_inv, map_inv, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
  exact mul_mem (StableGeneralLinearGroup.relativeElementarySubgroup_normal.conj_mem _ hw
    (TauCeti.StableGeneralLinearGroup.of R m v)) (inv_mem hw)

/-- For any `x ∈ StableGeneralLinearGroup.relativeSL R I` and
`g : TauCeti.StableGeneralLinearGroup R`, `g * x * g⁻¹ * x⁻¹` lies in
`StableGeneralLinearGroup.relativeElementarySubgroup R I`. -/
theorem StableGeneralLinearGroup.conj_mul_inv_mem_relativeElementarySubgroup
    {x : TauCeti.StableGeneralLinearGroup R} (hx : x ∈ StableGeneralLinearGroup.relativeSL R I)
    (g : TauCeti.StableGeneralLinearGroup R) :
    g * x * g⁻¹ * x⁻¹ ∈ StableGeneralLinearGroup.relativeElementarySubgroup R I :=
  StableGeneralLinearGroup.conj_mul_inv_mem_relativeElementarySubgroup_of_mem_ker
    (MonoidHom.mem_ker.mpr
      (StableGeneralLinearGroup.map_quotientMk_eq_one_of_mem_relativeSL hx)) g

variable (R I) in
/-- The commutator subgroup of `relativeSL R I` lies in `relativeElementarySubgroup R I`. -/
theorem StableGeneralLinearGroup.commutator_relativeSL_le_relativeElementarySubgroup :
    commutator (StableGeneralLinearGroup.relativeSL R I) ≤
      (StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
        (StableGeneralLinearGroup.relativeSL R I) := by
  change ⁅(⊤ : Subgroup (StableGeneralLinearGroup.relativeSL R I)), ⊤⁆ ≤ _
  rw [Subgroup.commutator_le]; intro a _ b _; rw [Subgroup.mem_subgroupOf]
  have hcoe : ((⁅a, b⁆ : StableGeneralLinearGroup.relativeSL R I) :
      TauCeti.StableGeneralLinearGroup R) = a.1 * b.1 * a.1⁻¹ * b.1⁻¹ := by
    rw [commutatorElement_def]; simp
  rw [hcoe]; exact StableGeneralLinearGroup.conj_mul_inv_mem_relativeElementarySubgroup b.2 a.1

end StableRelativeSubgroups

/-! ## 3. The relative special Whitehead group `SK₁(R, I)` -/

section RelativeSpecialK1
/-- The **relative special `K₁`-group** `SK₁(R, I) = SL(R, I) / E(R, I)`. -/
@[expose] def RelativeSpecialK1 (R : Type*) [CommRing R] (I : Ideal R) : Type _ :=
  StableGeneralLinearGroup.relativeSL R I ⧸
    (StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
      (StableGeneralLinearGroup.relativeSL R I)

private lemma mul_comm_quotient_relativeSL (R : Type*) [CommRing R] (I : Ideal R)
    (x y : StableGeneralLinearGroup.relativeSL R I ⧸
      (StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
        (StableGeneralLinearGroup.relativeSL R I)) : x * y = y * x := by
  let N := (StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
    (StableGeneralLinearGroup.relativeSL R I)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
  apply eq_of_mul_inv_eq_one
  have hcomm : QuotientGroup.mk' N a * QuotientGroup.mk' N b *
      (QuotientGroup.mk' N b * QuotientGroup.mk' N a)⁻¹ = QuotientGroup.mk' N ⁅a, b⁆ := by
    rw [commutatorElement_def]; simp only [← map_inv, ← map_mul]; congr 1; group
  rw [hcomm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact StableGeneralLinearGroup.commutator_relativeSL_le_relativeElementarySubgroup R I
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

/-- By the relative Whitehead lemma, `RelativeSpecialK1 R I` is a commutative group. -/
instance instCommGroupRelativeSpecialK1 (R : Type*) [CommRing R] (I : Ideal R) :
    CommGroup (RelativeSpecialK1 R I) :=
  { QuotientGroup.Quotient.group
      ((StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
        (StableGeneralLinearGroup.relativeSL R I)) with
    mul_comm := by exact mul_comm_quotient_relativeSL R I }

namespace RelativeSpecialK1
section BasicAPI
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {I : Ideal R} {J : Ideal S} {K : Ideal T}

variable (R I) in
/-- Canonical quotient projection `SL(R, I) →* SK₁(R, I)`. -/
def mk : StableGeneralLinearGroup.relativeSL R I →* RelativeSpecialK1 R I :=
  QuotientGroup.mk'
    ((StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
      (StableGeneralLinearGroup.relativeSL R I))

variable (R I) in
/-- Explicit `QuotientGroup.mk'` formula for `RelativeSpecialK1.mk`. -/
theorem mk_def :
    RelativeSpecialK1.mk R I =
      QuotientGroup.mk'
        ((StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
          (StableGeneralLinearGroup.relativeSL R I)) := by rfl

theorem mk_apply (x : StableGeneralLinearGroup.relativeSL R I) :
    RelativeSpecialK1.mk R I x =
      QuotientGroup.mk
        (s := (StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
          (StableGeneralLinearGroup.relativeSL R I)) x := by rfl

variable (R I) in
/-- `RelativeSpecialK1.mk R I` is surjective. -/
theorem mk_surjective :
    Function.Surjective (RelativeSpecialK1.mk R I) := by exact QuotientGroup.mk'_surjective _

theorem mk_eq_one_iff {x : StableGeneralLinearGroup.relativeSL R I} :
    RelativeSpecialK1.mk R I x = 1 ↔
      x.1 ∈ StableGeneralLinearGroup.relativeElementarySubgroup R I := QuotientGroup.eq_one_iff x

/-- Homomorphisms out of `RelativeSpecialK1 R I` agree when their composites with `mk R I` agree. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] {f g : RelativeSpecialK1 R I →* M}
    (h : f.comp (RelativeSpecialK1.mk R I) = g.comp (RelativeSpecialK1.mk R I)) : f = g := by
  ext y; obtain ⟨x, rfl⟩ := mk_surjective R I y; exact DFunLike.congr_fun h x

/-- Universal property of `RelativeSpecialK1 R I` as a quotient of `relativeSL R I`. -/
def lift {G : Type*} [Group G] (φ : StableGeneralLinearGroup.relativeSL R I →* G)
    (hφ : ∀ x : StableGeneralLinearGroup.relativeSL R I,
      x.1 ∈ StableGeneralLinearGroup.relativeElementarySubgroup R I → φ x = 1) :
    RelativeSpecialK1 R I →* G :=
  QuotientGroup.lift
    ((StableGeneralLinearGroup.relativeElementarySubgroup R I).subgroupOf
      (StableGeneralLinearGroup.relativeSL R I)) φ fun x hx ↦ hφ x hx

@[simp, grind =] theorem lift_mk {G : Type*} [Group G]
    (φ : StableGeneralLinearGroup.relativeSL R I →* G)
    (hφ : ∀ x : StableGeneralLinearGroup.relativeSL R I,
      x.1 ∈ StableGeneralLinearGroup.relativeElementarySubgroup R I → φ x = 1)
    (x : StableGeneralLinearGroup.relativeSL R I) :
    RelativeSpecialK1.lift φ hφ (RelativeSpecialK1.mk R I x) = φ x := by rfl

/-- Canonical finite-size homomorphism `SLₙ(R, I) →* SK₁(R, I)`. -/
def mkSL (n : ℕ) : relativeSL n R I →* RelativeSpecialK1 R I :=
  (RelativeSpecialK1.mk R I).comp (StableGeneralLinearGroup.ofRelativeSL R I n)

theorem mkSL_apply (n : ℕ) (A : relativeSL n R I) :
    RelativeSpecialK1.mkSL n A =
      RelativeSpecialK1.mk R I
        ⟨TauCeti.StableGeneralLinearGroup.of R n A.1.toGL,
          StableGeneralLinearGroup.mem_relativeSL_iff.mpr ⟨n, A, rfl⟩⟩ := by rfl

@[simp, grind =] theorem mkSL_stabilizeRelativeSL {m n : ℕ} (h : m ≤ n)
    (A : relativeSL m R I) :
    RelativeSpecialK1.mkSL n (stabilizeRelativeSL h A) = RelativeSpecialK1.mkSL m A := by
  change RelativeSpecialK1.mk R I
      (StableGeneralLinearGroup.ofRelativeSL R I n (stabilizeRelativeSL h A)) =
    RelativeSpecialK1.mk R I (StableGeneralLinearGroup.ofRelativeSL R I m A)
  rw [StableGeneralLinearGroup.ofRelativeSL_stabilizeRelativeSL]

/-- `RelativeSpecialK1.mkSL` is invariant under stabilization in `GL`. -/
theorem mkSL_eq_of_toGL_eq_stabilizeGL {m n : ℕ} (h : m ≤ n)
    {A : relativeSL m R I} {B : relativeSL n R I}
    (hAB : B.1.toGL = stabilizeGL R h A.1.toGL) :
    RelativeSpecialK1.mkSL n B = RelativeSpecialK1.mkSL m A := by
  rw [show B = stabilizeRelativeSL h A from Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective
    (by rw [coe_stabilizeRelativeSL, toGL_stabilizeSL, hAB])), mkSL_stabilizeRelativeSL]

/-- Every element of `RelativeSpecialK1 R I` comes from `relativeSL n R I`. -/
theorem exists_mkSL (x : RelativeSpecialK1 R I) :
    ∃ (n : ℕ) (A : relativeSL n R I), RelativeSpecialK1.mkSL n A = x := by
  obtain ⟨s, rfl⟩ := mk_surjective R I x
  obtain ⟨n, A, hA⟩ := StableGeneralLinearGroup.mem_relativeSL_iff.mp s.2
  exact ⟨n, A, by rw [mkSL_apply, show (⟨TauCeti.StableGeneralLinearGroup.of R n A.1.toGL, _⟩ :
    StableGeneralLinearGroup.relativeSL R I) = s from Subtype.ext hA]⟩

/-- Every element of `RelativeSpecialK1 R I` comes from `relativeSL n R I` with `n ≥ 2`. -/
theorem exists_mkSL_of_two_le (x : RelativeSpecialK1 R I) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ A : relativeSL n R I, RelativeSpecialK1.mkSL n A = x := by
  obtain ⟨m, A, rfl⟩ := exists_mkSL x
  exact ⟨max m 2, le_max_right m 2, stabilizeRelativeSL (le_max_left m 2) A,
    mkSL_stabilizeRelativeSL _ A⟩

theorem mkSL_eq_one_iff {n : ℕ} {A : relativeSL n R I} :
    RelativeSpecialK1.mkSL n A = 1 ↔
      ∃ k : ℕ, ∃ h : n ≤ k,
        stabilizeGL R h A.1.toGL ∈ relativeElementarySubgroup k R I := by
  rw [mkSL_apply, mk_eq_one_iff, StableGeneralLinearGroup.of_mem_relativeElementarySubgroup_iff]

@[simp, grind =] theorem mkSL_conjRelativeSL (n : ℕ) (g : GL (Fin n) R)
    (A : relativeSL n R I) :
    RelativeSpecialK1.mkSL n (conjRelativeSL g A) = RelativeSpecialK1.mkSL n A := by
  apply eq_of_mul_inv_eq_one
  rw [mkSL_apply, mkSL_apply, ← map_inv, ← map_mul, mk_eq_one_iff]
  change TauCeti.StableGeneralLinearGroup.of R n (conjRelativeSL g A).1.toGL *
      (TauCeti.StableGeneralLinearGroup.of R n A.1.toGL)⁻¹ ∈
    StableGeneralLinearGroup.relativeElementarySubgroup R I
  rw [toGL_coe_conjRelativeSL, map_mul, map_mul, map_inv]
  exact StableGeneralLinearGroup.conj_mul_inv_mem_relativeElementarySubgroup
    (StableGeneralLinearGroup.mem_relativeSL_iff.mpr ⟨n, A, rfl⟩)
    (TauCeti.StableGeneralLinearGroup.of R n g)

/-- Two elements of `relativeSL n R I` that are conjugate in `GL (Fin n) R` represent the
same class in `RelativeSpecialK1 R I`. -/
theorem mkSL_eq_of_toGL_conj {n : ℕ} (g : GL (Fin n) R) {A B : relativeSL n R I}
    (hB : B.1.toGL = g * A.1.toGL * g⁻¹) :
    RelativeSpecialK1.mkSL n B = RelativeSpecialK1.mkSL n A := by
  rw [show B = conjRelativeSL g A from Subtype.ext
    (Matrix.SpecialLinearGroup.toGL_injective (by rw [hB, toGL_coe_conjRelativeSL])),
    mkSL_conjRelativeSL]

private def mapStableRelativeSL (f : R →+* S) (hIJ : I.map f ≤ J) :
    StableGeneralLinearGroup.relativeSL R I →* StableGeneralLinearGroup.relativeSL S J :=
  ((StableGeneralLinearGroup.map f).comp
      (StableGeneralLinearGroup.relativeSL R I).subtype).codRestrict
    (StableGeneralLinearGroup.relativeSL S J) fun x ↦
      StableGeneralLinearGroup.map_mem_relativeSL f hIJ x.2

/-- Covariant functoriality `SK₁(f) : SK₁(R, I) →* SK₁(S, J)` along `f : R →+* S`
with `I.map f ≤ J`. -/
def map (f : R →+* S) (hIJ : I.map f ≤ J) : RelativeSpecialK1 R I →* RelativeSpecialK1 S J :=
  RelativeSpecialK1.lift ((RelativeSpecialK1.mk S J).comp (mapStableRelativeSL f hIJ)) fun _ hx ↦ by
    rw [MonoidHom.comp_apply, mk_eq_one_iff]
    exact StableGeneralLinearGroup.map_mem_relativeElementarySubgroup f hIJ hx

/-- Explicit `lift` description of `RelativeSpecialK1.map`. -/
theorem map_def (f : R →+* S) (hIJ : I.map f ≤ J) :
    RelativeSpecialK1.map f hIJ =
      RelativeSpecialK1.lift
        ((RelativeSpecialK1.mk S J).comp
          (((StableGeneralLinearGroup.map f).comp
              (StableGeneralLinearGroup.relativeSL R I).subtype).codRestrict
            (StableGeneralLinearGroup.relativeSL S J) fun x ↦
              StableGeneralLinearGroup.map_mem_relativeSL f hIJ x.2))
        (fun _ hx ↦ by
          rw [MonoidHom.comp_apply, mk_eq_one_iff]
          exact StableGeneralLinearGroup.map_mem_relativeElementarySubgroup f hIJ hx) := by rfl

@[simp, grind =] theorem map_mk (f : R →+* S) (hIJ : I.map f ≤ J)
    (x : StableGeneralLinearGroup.relativeSL R I) :
    RelativeSpecialK1.map f hIJ (RelativeSpecialK1.mk R I x) =
      RelativeSpecialK1.mk S J
        ⟨StableGeneralLinearGroup.map f x.1,
          StableGeneralLinearGroup.map_mem_relativeSL f hIJ x.2⟩ := by rfl

@[simp, grind =] theorem map_mkSL (f : R →+* S) (hIJ : I.map f ≤ J) (n : ℕ)
    (A : relativeSL n R I) :
    RelativeSpecialK1.map f hIJ (RelativeSpecialK1.mkSL n A) =
      RelativeSpecialK1.mkSL n (mapRelativeSL n f hIJ A) := by
  rw [mkSL_apply, map_mk, mkSL_apply]
  refine congrArg (RelativeSpecialK1.mk S J) (Subtype.ext ?_)
  change StableGeneralLinearGroup.map f (TauCeti.StableGeneralLinearGroup.of R n A.1.toGL) =
    TauCeti.StableGeneralLinearGroup.of S n (mapRelativeSL n f hIJ A).1.toGL
  rw [StableGeneralLinearGroup.map_of]
  exact congrArg (TauCeti.StableGeneralLinearGroup.of S n) (Units.ext rfl)

@[simp] theorem map_id (hII : I.map (RingHom.id R) ≤ I) :
    RelativeSpecialK1.map (RingHom.id R) hII = MonoidHom.id (RelativeSpecialK1 R I) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_); simp

/-- `RelativeSpecialK1.map` preserves composition of ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) (hIJ : I.map f ≤ J) (hJK : J.map g ≤ K)
    (hIK : I.map (g.comp f) ≤ K) :
    RelativeSpecialK1.map (g.comp f) hIK =
      (RelativeSpecialK1.map g hJK).comp (RelativeSpecialK1.map f hIJ) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_); simp

@[simp] theorem map_map (f : R →+* S) (g : S →+* T) (hIJ : I.map f ≤ J) (hJK : J.map g ≤ K)
    (x : RelativeSpecialK1 R I) :
    RelativeSpecialK1.map g hJK (RelativeSpecialK1.map f hIJ x) =
      RelativeSpecialK1.map (g.comp f)
        ((Ideal.map_map f g).symm.trans_le ((Ideal.map_mono hIJ).trans hJK)) x := by
  rw [map_comp f g hIJ hJK, MonoidHom.comp_apply]

/-- Group isomorphism `SK₁(R, I) ≃* SK₁(S, J)` induced by `e : R ≃+* S` with `I.map e = J`. -/
def mapEquiv (e : R ≃+* S) (hIJ : I.map e.toRingHom = J) :
    RelativeSpecialK1 R I ≃* RelativeSpecialK1 S J :=
  have hJI : J.map e.symm.toRingHom ≤ I := by
    rw [← hIJ, Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id R from
      e.symm_comp, Ideal.map_id]
  MonoidHom.toMulEquiv (RelativeSpecialK1.map e.toRingHom hIJ.le)
    (RelativeSpecialK1.map e.symm.toRingHom hJI)
    (hom_ext (MonoidHom.ext fun x ↦ by simp)) (hom_ext (MonoidHom.ext fun y ↦ by simp))

@[simp, grind =] theorem mapEquiv_apply (e : R ≃+* S) (hIJ : I.map e.toRingHom = J)
    (x : RelativeSpecialK1 R I) :
    RelativeSpecialK1.mapEquiv e hIJ x = RelativeSpecialK1.map e.toRingHom hIJ.le x := by rfl

@[simp, grind =] theorem mapEquiv_symm_apply (e : R ≃+* S) (hIJ : I.map e.toRingHom = J)
    (y : RelativeSpecialK1 S J) :
    (RelativeSpecialK1.mapEquiv e hIJ).symm y =
      RelativeSpecialK1.map e.symm.toRingHom
        (by rw [← hIJ, Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id R from
          e.symm_comp, Ideal.map_id]) y := by rfl

/-- **Excision / subring-ideal surjectivity for `SK₁`**: if `f : R →+* S` is injective and maps
`I` onto `J`, then `RelativeSpecialK1.map f hIJ : SK₁(R, I) →* SK₁(S, J)` is surjective. -/
theorem map_surjective_of_comap_eq (f : R →+* S) (hf_inj : Function.Injective f)
    (hIJ : I.map f ≤ J) (hsurjJ : ∀ b ∈ J, ∃ a ∈ I, f a = b) :
    Function.Surjective (RelativeSpecialK1.map f hIJ) := fun y ↦ by
  obtain ⟨n, B, rfl⟩ := exists_mkSL y
  choose d hd_mem hd_eq using fun i j : Fin n ↦ hsurjJ _ (mem_relativeSL_iff.mp B.2 i j)
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ (1 : Matrix (Fin n) (Fin n) R) i j + d i j
  have hM_map : f.mapMatrix M = (B.1 : Matrix (Fin n) (Fin n) S) := by
    ext i j
    have h1 : f ((1 : Matrix (Fin n) (Fin n) R) i j) = (1 : Matrix (Fin n) (Fin n) S) i j := by
      simp [Matrix.one_apply, apply_ite f]
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, h1,
      hd_eq i j, add_sub_cancel]
  have hM_det : M.det = 1 := hf_inj (by rw [f.map_det M, hM_map, B.1.prop, map_one])
  have hA₀_mem : (⟨M, hM_det⟩ : Matrix.SpecialLinearGroup (Fin n) R) ∈ relativeSL n R I :=
    mem_relativeSL_iff.mpr fun i j ↦ by simpa [M] using hd_mem i j
  have hmap_eq : mapRelativeSL n f hIJ ⟨⟨M, hM_det⟩, hA₀_mem⟩ = B := by
    ext i j; exact congr_fun (congr_fun hM_map i) j
  exact ⟨RelativeSpecialK1.mkSL n ⟨⟨M, hM_det⟩, hA₀_mem⟩, by rw [map_mkSL, hmap_eq]⟩

variable (R I) in
/-- Canonical homomorphism `SK₁(R, I) →* SK₁(R)` induced by `SL(R, I) ≤ SL(R)`. -/
def toSpecialK1 : RelativeSpecialK1 R I →* SpecialK1 R :=
  RelativeSpecialK1.lift
    ((SpecialK1.quotientElementaryEquiv R).toMonoidHom.comp
      ((QuotientGroup.mk'
          ((TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
            (StableGeneralLinearGroup.specialSubgroup R))).comp
        (Subgroup.inclusion (StableGeneralLinearGroup.relativeSL_le_specialSubgroup R I))))
    fun x hx ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact StableGeneralLinearGroup.relativeElementarySubgroup_le_elementarySubgroup R I hx

variable (R I) in
/-- Explicit quotient-lift description of `RelativeSpecialK1.toSpecialK1`. -/
theorem toSpecialK1_def :
    RelativeSpecialK1.toSpecialK1 R I =
      RelativeSpecialK1.lift
        ((SpecialK1.quotientElementaryEquiv R).toMonoidHom.comp
          ((QuotientGroup.mk'
              ((TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
                (StableGeneralLinearGroup.specialSubgroup R))).comp
            (Subgroup.inclusion (StableGeneralLinearGroup.relativeSL_le_specialSubgroup R I))))
        (fun x hx ↦ by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          rw [MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact StableGeneralLinearGroup.relativeElementarySubgroup_le_elementarySubgroup
            R I hx) := by rfl

private lemma coe_toSpecialK1_mk (x : StableGeneralLinearGroup.relativeSL R I) :
    (RelativeSpecialK1.toSpecialK1 R I (RelativeSpecialK1.mk R I x) : TauCeti.AlgebraicK1 R) =
      toAlgebraicK1Hom R x.1 := by rfl

@[simp, grind =] theorem toSpecialK1_mkSL (n : ℕ) (A : relativeSL n R I) :
    RelativeSpecialK1.toSpecialK1 R I (RelativeSpecialK1.mkSL n A) = SpecialK1.mkSL n A.1 := by
  ext; rw [mkSL_apply, coe_toSpecialK1_mk, toAlgebraicK1Hom_of, SpecialK1.coe_mkSL]

/-- Naturality of `RelativeSpecialK1.toSpecialK1` with respect to `(f, hIJ)`. -/
theorem map_toSpecialK1 (f : R →+* S) (hIJ : I.map f ≤ J) (x : RelativeSpecialK1 R I) :
    SpecialK1.map f (RelativeSpecialK1.toSpecialK1 R I x) =
      RelativeSpecialK1.toSpecialK1 S J (RelativeSpecialK1.map f hIJ x) := by
  obtain ⟨n, A, rfl⟩ := exists_mkSL x
  rw [toSpecialK1_mkSL, SpecialK1.map_mkSL, map_mkSL, toSpecialK1_mkSL, coe_mapRelativeSL]

end BasicAPI
end RelativeSpecialK1

/-- For the zero ideal `⊥`, the relative special Whitehead group `SK₁(R, ⊥)` is trivial. -/
instance instSubsingletonRelativeSpecialK1Bot (R : Type*) [CommRing R] :
    Subsingleton (RelativeSpecialK1 R ⊥) := by
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  obtain ⟨n, A, rfl⟩ := RelativeSpecialK1.exists_mkSL x
  have hA1 : A = 1 := by
    ext i j; have hij := (mem_relativeSL_iff.mp A.2) i j
    rwa [Ideal.mem_bot, sub_eq_zero] at hij
  rw [hA1, map_one]

namespace RelativeSpecialK1
section Top
variable {R : Type*} [CommRing R]
private lemma specialSubgroup_le_relativeSL_top :
    StableGeneralLinearGroup.specialSubgroup R ≤ StableGeneralLinearGroup.relativeSL R ⊤ :=
  fun x hx ↦ by
    rw [StableGeneralLinearGroup.relativeSL_def, Subgroup.mem_inf]; refine ⟨?_, hx⟩
    obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x
    rw [MonoidHom.mem_ker, StableGeneralLinearGroup.map_of]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    have hu1 :
        Units.map ((Ideal.Quotient.mk (⊤ : Ideal R)).mapMatrix (m := Fin n)).toMonoidHom u = 1 :=
      Units.ext (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _)
    rw [hu1, map_one]

private lemma elementarySubgroup_le_relativeElementarySubgroup_top :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup R ≤
      StableGeneralLinearGroup.relativeElementarySubgroup R ⊤ := fun _ hx ↦ by
  obtain ⟨n, u, hu, rfl⟩ := TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.mp hx
  have hle : TauCeti.elementarySubgroup (Fin n) R ≤ relativeElementarySubgroup n R ⊤ :=
    elementarySubgroup_le_iff.mpr fun _ _ hij _ ↦
      transvectionUnit_mem_relativeElementarySubgroup hij Submodule.mem_top
  exact StableGeneralLinearGroup.of_mem_relativeElementarySubgroup (hle hu)

variable (R) in
/-- For the unit ideal `⊤`, `toSpecialK1 R ⊤` is an isomorphism `SK₁(R, ⊤) ≃* SK₁(R)`. -/
def topEquiv : RelativeSpecialK1 R ⊤ ≃* SpecialK1 R :=
  let invQuot :
      (StableGeneralLinearGroup.specialSubgroup R ⧸
        (TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subgroupOf
          (StableGeneralLinearGroup.specialSubgroup R)) →* RelativeSpecialK1 R ⊤ :=
    QuotientGroup.lift _
      ((RelativeSpecialK1.mk R ⊤).comp (Subgroup.inclusion specialSubgroup_le_relativeSL_top))
      fun _ hx ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff]
        exact elementarySubgroup_le_relativeElementarySubgroup_top hx
  MonoidHom.toMulEquiv (RelativeSpecialK1.toSpecialK1 R ⊤)
    (invQuot.comp (SpecialK1.quotientElementaryEquiv R).symm.toMonoidHom)
    (hom_ext <| MonoidHom.ext fun x ↦ by
      let s : StableGeneralLinearGroup.specialSubgroup R :=
        ⟨x.1, StableGeneralLinearGroup.relativeSL_le_specialSubgroup R ⊤ x.2⟩
      have hq : SpecialK1.quotientElementaryEquiv R (QuotientGroup.mk' _ s) =
          RelativeSpecialK1.toSpecialK1 R ⊤ (RelativeSpecialK1.mk R ⊤ x) := by rfl
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom, ← hq,
        MulEquiv.symm_apply_apply]
      exact congrArg (RelativeSpecialK1.mk R ⊤) (Subtype.ext rfl))
    (MonoidHom.ext fun y ↦ by
      obtain ⟨q, rfl⟩ := (SpecialK1.quotientElementaryEquiv R).surjective y
      obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ q
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]; rfl)

@[simp, grind =] theorem topEquiv_apply (x : RelativeSpecialK1 R ⊤) :
    RelativeSpecialK1.topEquiv R x = RelativeSpecialK1.toSpecialK1 R ⊤ x := by rfl

@[simp, grind =] theorem topEquiv_symm_mkSL (n : ℕ) (A : Matrix.SpecialLinearGroup (Fin n) R) :
    (RelativeSpecialK1.topEquiv R).symm (SpecialK1.mkSL n A) =
      RelativeSpecialK1.mkSL n ⟨A, mem_relativeSL_iff.mpr fun _ _ ↦ Submodule.mem_top⟩ := by
  rw [MulEquiv.symm_apply_eq, topEquiv_apply, toSpecialK1_mkSL]

end Top
end RelativeSpecialK1
end RelativeSpecialK1

end PaperLib.Algebra.KTheory
end
