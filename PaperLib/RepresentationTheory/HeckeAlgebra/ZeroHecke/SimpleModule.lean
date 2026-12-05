module

public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.Algebra
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Subset Characters, Nilpotency of the Commutator Ideal, and Simple Modules

Each subset `I : Set B` defines a character `PaperLib.ZeroHeckeAlgebra.subsetChar M R I` (`χ_I`),
the rank-`1` module `PaperLib.ZeroHeckeAlgebra.SubsetModule M R I` (`C_I(R)`), and
`PaperLib.ZeroHeckeAlgebra.jointCharEval M R` (`ev_R`). Over a commutative ring `R`,
`ker (jointCharEval M R)`, `PaperLib.ZeroHeckeAlgebra.supportDiffSubmodule cs R`, and
`PaperLib.ZeroHeckeAlgebra.commutatorIdeal M R` coincide and obey
`PaperLib.ZeroHeckeAlgebra.lengthFiltration cs R`; for `[Finite W]`, `commutatorIdeal M R` is
nilpotent and lies in `Ring.jacobson`, with split quotient `Set B → K` over fields classifying
semisimplicity and simple modules.

## Main definitions

* `PaperLib.ZeroHeckeAlgebra.subsetChar`, `PaperLib.ZeroHeckeAlgebra.SubsetModule`,
  `PaperLib.ZeroHeckeAlgebra.SubsetModule.ofScalarLinearEquiv`,
  `PaperLib.ZeroHeckeAlgebra.jointCharEval`, `PaperLib.ZeroHeckeAlgebra.commutatorIdeal`,
  `PaperLib.ZeroHeckeAlgebra.supportDiffSubmodule`,
  `PaperLib.ZeroHeckeAlgebra.jointCharSection`, `PaperLib.ZeroHeckeAlgebra.lengthFiltration`:
  subset characters, rank-one simple modules, joint character evaluation, commutator ideal,
  support-difference submodule, splitting section, and length filtration.
* `PaperLib.ZeroHeckeAlgebra.quotientCommutatorIdealAlgEquiv`,
  `PaperLib.ZeroHeckeAlgebra.quotientJacobsonAlgEquiv`,
  `PaperLib.ZeroHeckeAlgebra.coxeterMatrixAOneAlgEquivProd`:
  split quotients modulo the commutator ideal and Jacobson radical, and rank-one isomorphism.

## Main results

* `PaperLib.ZeroHeckeAlgebra.subsetChar_piW_of_support_subset`,
  `PaperLib.ZeroHeckeAlgebra.subsetChar_piW_of_not_support_subset`,
  `PaperLib.ZeroHeckeAlgebra.subsetChar_comp_complementEquiv`,
  `PaperLib.ZeroHeckeAlgebra.subsetChar_eq_iff`,
  `PaperLib.ZeroHeckeAlgebra.mem_ker_jointCharEval_tfae`,
  `PaperLib.ZeroHeckeAlgebra.ker_jointCharEval_eq_commutatorIdeal`,
  `PaperLib.ZeroHeckeAlgebra.restrictScalars_commutatorIdeal_eq_supportDiffSubmodule`,
  `PaperLib.ZeroHeckeAlgebra.jointCharEval_surjective`:
  character values on Demazure and dual bases, separation, and kernel characterization.
* `PaperLib.ZeroHeckeAlgebra.two_le_length_of_support_eq_of_ne`,
  `PaperLib.ZeroHeckeAlgebra.commutatorIdeal_le_lengthFiltration_two`,
  `PaperLib.ZeroHeckeAlgebra.lengthFiltration_mul_commutatorIdeal_le`,
  `PaperLib.ZeroHeckeAlgebra.commutatorIdeal_pow_le_lengthFiltration`,
  `PaperLib.ZeroHeckeAlgebra.commutatorIdeal_pow_length_longestElement_succ_eq_bot`,
  `PaperLib.ZeroHeckeAlgebra.isNilpotent_commutatorIdeal`,
  `PaperLib.ZeroHeckeAlgebra.commutatorIdeal_le_jacobson`:
  length filtration bounds, nilpotency of the commutator ideal, and inclusion in the Jacobson
  radical.
* `PaperLib.ZeroHeckeAlgebra.jacobson_eq_commutatorIdeal`,
  `PaperLib.ZeroHeckeAlgebra.finrank_jacobson`,
  `PaperLib.ZeroHeckeAlgebra.isSemisimpleRing_tfae`,
  `PaperLib.ZeroHeckeAlgebra.SubsetModule.instIsSimpleModule`,
  `PaperLib.ZeroHeckeAlgebra.nonempty_subsetModule_linearEquiv_iff`,
  `PaperLib.ZeroHeckeAlgebra.existsUnique_subsetModule_linearEquiv`,
  `PaperLib.ZeroHeckeAlgebra.finrank_eq_one_of_isSimpleModule`:
  Jacobson radical identification, semisimplicity criterion, and classification of simple modules.

## References

* P. N. Norton, *0-Hecke algebras*, J. Austral. Math. Soc. Ser. A **27** (1979), 337–357,
  doi:10.1017/s1446788700012453.
* R. W. Carter, *Representation theory of the 0-Hecke algebra*, J. Algebra **104** (1986),
  89–103, doi:10.1016/0021-8693(86)90238-3.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511623608.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  Oxford University Press, 2000, doi:10.1093/oso/9780198502500.001.0001.

## Tags

zero-Hecke algebra, subset character, commutator ideal, Jacobson radical, simple module
-/

public section

namespace PaperLib

open _root_.CoxeterSystem

namespace ZeroHeckeAlgebra
section SubsetCharacters
variable {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommSemiring R]
/-- `{0, 1}`-indicator `I.indicator 1` satisfies the Coxeter braid relations of `M` in `R`. -/
theorem prod_map_indicator_one_braidWord (I : Set B) (i j : B) :
    ((braidWord M i j).map (I.indicator (1 : B → R))).prod =
      ((braidWord M j i).map (I.indicator (1 : B → R))).prod := by
  classical
  have hprod (ω : List B) :
      (ω.map (I.indicator (1 : B → R))).prod = if ∀ k ∈ ω, k ∈ I then 1 else 0 := by
    induction ω with
    | nil => simp
    | cons a ω ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases ha : a ∈ I <;> by_cases hω : ∀ k ∈ ω, k ∈ I <;> simp [ha, hω]
  rw [hprod, hprod]; let cs := M.toCoxeterSystem
  simp only [← cs.mem_support_iff_of_isReduced (cs.isReduced_braidWord i j),
    ← cs.mem_support_iff_of_isReduced (cs.isReduced_braidWord j i), cs.wordProd_braidWord_eq]

/-- **Subset character** `χ_I : ZeroHeckeAlgebra M R →ₐ[R] R` (`pi M i ↦ 1` on `I`, `0` outside). -/
noncomputable def subsetChar (I : Set B) : ZeroHeckeAlgebra M R →ₐ[R] R :=
  lift M (I.indicator (1 : B → R)) (fun i ↦ by classical by_cases hi : i ∈ I <;> simp [hi])
    (prod_map_indicator_one_braidWord M R I)

/-- Definitional unfolding of `subsetChar M R I` as `ZeroHeckeAlgebra.lift` of `I.indicator 1`. -/
theorem subsetChar_def (I : Set B) : subsetChar M R I = lift M (I.indicator (1 : B → R))
    (fun i ↦ by classical by_cases hi : i ∈ I <;> simp [hi])
    (prod_map_indicator_one_braidWord M R I) := (rfl)
variable {M R}
/-- Evaluating `subsetChar M R I` on `pi M i` yields `1` when `i ∈ I`. -/
@[simp, grind =] theorem subsetChar_pi_of_mem {I : Set B} {i : B} (hi : i ∈ I) :
    subsetChar M R I (pi M i) = 1 := by classical simp [subsetChar, hi]

/-- Evaluating `subsetChar M R I` on `pi M i` yields `0` when `i ∉ I`. -/
@[simp, grind =] theorem subsetChar_pi_of_notMem {I : Set B} {i : B} (hi : i ∉ I) :
    subsetChar M R I (pi M i) = 0 := by classical simp [subsetChar, hi]

/-- Evaluating `subsetChar M R I` on `pi M i` yields `I.indicator 1 i`. -/
theorem subsetChar_pi (I : Set B) (i : B) :
    subsetChar M R I (pi M i) = I.indicator (1 : B → R) i := lift_pi _ _ _ i

variable (M R) in
/-- Joint character evaluation `ev_R : ZeroHeckeAlgebra M R →ₐ[R] (Set B → R)`. -/
noncomputable def jointCharEval : ZeroHeckeAlgebra M R →ₐ[R] (Set B → R) :=
  AlgHom.pi (subsetChar M R)

variable (M R) in
/-- Definitional unfolding of `jointCharEval M R` as `AlgHom.pi (subsetChar M R)`. -/
theorem jointCharEval_def : jointCharEval M R = AlgHom.pi (subsetChar M R) := (rfl)

/-- Evaluating `jointCharEval M R h` at `I` gives `subsetChar M R I h`. -/
@[simp, grind =] theorem jointCharEval_apply (h : ZeroHeckeAlgebra M R) (I : Set B) :
    jointCharEval M R h I = subsetChar M R I h := (rfl)
end SubsetCharacters
/-- Rank-`1` free `R`-module `C_I(R)` with `h • x := ⟨subsetChar M R I h * x.toScalar⟩`. -/
@[ext] structure SubsetModule {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommSemiring R]
    (I : Set B) where
  /-- Construct an element of `SubsetModule M R I` from `r : R`. -/
  ofScalar ::
  /-- Underlying scalar in `R`. -/
  toScalar : R
namespace SubsetModule
section CommSemiring
variable {B : Type*} {M : CoxeterMatrix B} {R : Type*} [CommSemiring R] {I : Set B}
/-- Additive commutative monoid structure on `SubsetModule M R I`. -/
instance instAddCommMonoid : AddCommMonoid (SubsetModule M R I) :=
  { zero := ⟨0⟩, add := fun x y ↦ ⟨x.toScalar + y.toScalar⟩, nsmul := fun n x ↦ ⟨n • x.toScalar⟩,
    add_assoc := fun _ _ _ ↦ SubsetModule.ext (add_assoc _ _ _),
    add_comm := fun _ _ ↦ SubsetModule.ext (add_comm _ _),
    zero_add := fun _ ↦ SubsetModule.ext (zero_add _),
    add_zero := fun _ ↦ SubsetModule.ext (add_zero _),
    nsmul_zero := fun _ ↦ SubsetModule.ext (zero_nsmul _),
    nsmul_succ := fun n x ↦ SubsetModule.ext (succ_nsmul x.toScalar n) }

/-- Default `Inhabited` instance on `SubsetModule M R I`. -/
instance instInhabited : Inhabited (SubsetModule M R I) := ⟨0⟩

/-- Base `R`-module structure on `SubsetModule M R I`. -/
instance instModuleScalar : Module R (SubsetModule M R I) :=
  { smul := fun r x ↦ ⟨r * x.toScalar⟩, one_smul := fun _ ↦ SubsetModule.ext (one_mul _),
    mul_smul := fun _ _ _ ↦ SubsetModule.ext (mul_assoc _ _ _),
    smul_zero := fun _ ↦ SubsetModule.ext (mul_zero _),
    smul_add := fun _ _ _ ↦ SubsetModule.ext (mul_add _ _ _),
    add_smul := fun _ _ _ ↦ SubsetModule.ext (add_mul _ _ _),
    zero_smul := fun _ ↦ SubsetModule.ext (zero_mul _) }

/-- Left `ZeroHeckeAlgebra M R`-action on `SubsetModule M R I` via `subsetChar M R I`. -/
noncomputable instance instSMul : SMul (ZeroHeckeAlgebra M R) (SubsetModule M R I) :=
  ⟨fun h x ↦ ⟨subsetChar M R I h * x.toScalar⟩⟩

/-- The underlying scalar of `0 : SubsetModule M R I` is `0`. -/
@[simp, grind =] theorem zero_toScalar : (0 : SubsetModule M R I).toScalar = 0 := (rfl)

/-- The underlying scalar of a sum in `SubsetModule M R I` is the sum of the scalars. -/
@[simp, grind =] theorem add_toScalar (x y : SubsetModule M R I) :
    (x + y).toScalar = x.toScalar + y.toScalar := (rfl)

/-- The underlying scalar of `r • x` in `SubsetModule M R I` is `r * x.toScalar`. -/
@[simp, grind =] theorem scalar_smul_toScalar (r : R) (x : SubsetModule M R I) :
    (r • x).toScalar = r * x.toScalar := (rfl)

/-- The scalar of `h • x` in `SubsetModule M R I` is `subsetChar M R I h * x.toScalar`. -/
@[simp, grind =] theorem smul_toScalar (h : ZeroHeckeAlgebra M R) (x : SubsetModule M R I) :
    (h • x).toScalar = subsetChar M R I h * x.toScalar := (rfl)

/-- Reconstructing an element of `SubsetModule M R I` from its underlying scalar yields itself. -/
@[simp, grind =] theorem ofScalar_toScalar (x : SubsetModule M R I) : ofScalar x.toScalar = x :=
  (rfl)

/-- Left `ZeroHeckeAlgebra M R`-module structure on `SubsetModule M R I`. -/
noncomputable instance instModule : Module (ZeroHeckeAlgebra M R) (SubsetModule M R I) :=
  { one_smul := fun _ ↦ SubsetModule.ext <| by simp [smul_toScalar],
    mul_smul := fun _ _ _ ↦ SubsetModule.ext <| by simp [smul_toScalar, mul_assoc],
    smul_zero := fun _ ↦ SubsetModule.ext <| by simp [smul_toScalar],
    smul_add := fun _ _ _ ↦ SubsetModule.ext <| by simp [smul_toScalar, mul_add],
    add_smul := fun _ _ _ ↦ SubsetModule.ext <| by simp [smul_toScalar, add_mul],
    zero_smul := fun _ ↦ SubsetModule.ext <| by simp [smul_toScalar] }

/-- Scalar tower compatibility between `R` and `ZeroHeckeAlgebra M R` on `SubsetModule M R I`. -/
instance instIsScalarTower : IsScalarTower R (ZeroHeckeAlgebra M R) (SubsetModule M R I) where
  smul_assoc r h x := SubsetModule.ext <| by simp [smul_toScalar, scalar_smul_toScalar, mul_assoc]

/-- Commutativity between the `R`- and `ZeroHeckeAlgebra M R`-actions on `SubsetModule M R I`. -/
instance instSMulCommClass : SMulCommClass R (ZeroHeckeAlgebra M R) (SubsetModule M R I) where
  smul_comm r h x := SubsetModule.ext <| by
    simp [smul_toScalar, scalar_smul_toScalar, mul_left_comm]

variable (M R I) in
/-- Canonical `R`-linear equivalence `R ≃ₗ[R] SubsetModule M R I` packaging scalars. -/
@[expose] def ofScalarLinearEquiv : R ≃ₗ[R] SubsetModule M R I :=
  { toFun := ofScalar, invFun := toScalar, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Applying `ofScalarLinearEquiv M R I` to `r` yields `ofScalar r`. -/
@[simp, grind =] theorem ofScalarLinearEquiv_apply (r : R) :
    ofScalarLinearEquiv M R I r = ofScalar r := (rfl)

/-- Applying `(ofScalarLinearEquiv M R I).symm` to `x` yields `x.toScalar`. -/
@[simp, grind =] theorem ofScalarLinearEquiv_symm_apply (x : SubsetModule M R I) :
    (ofScalarLinearEquiv M R I).symm x = x.toScalar := (rfl)

/-- `SubsetModule M R I` is a free `R`-module of rank `1`. -/
instance instModuleFree : Module.Free R (SubsetModule M R I) :=
  Module.Free.of_equiv (ofScalarLinearEquiv M R I)

/-- `SubsetModule M R I` is finitely generated over `R`. -/
instance instModuleFinite : Module.Finite R (SubsetModule M R I) :=
  Module.Finite.equiv (ofScalarLinearEquiv M R I)

/-- `SubsetModule M R I` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SubsetModule M R I) :=
  (ofScalarLinearEquiv M R I).symm.toEquiv.nontrivial

/-- `SubsetModule M R I` is a subsingleton whenever `R` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (SubsetModule M R I) :=
  (ofScalarLinearEquiv M R I).symm.toEquiv.subsingleton
end CommSemiring
section CommRing
variable {B : Type*} {M : CoxeterMatrix B} {R : Type*} [CommRing R] {I : Set B}
/-- Additive commutative group structure on `SubsetModule M R I` over a commutative ring `R`. -/
instance instAddCommGroup : AddCommGroup (SubsetModule M R I) :=
  { neg := fun x ↦ ⟨-x.toScalar⟩, sub := fun x y ↦ ⟨x.toScalar - y.toScalar⟩,
    neg_add_cancel := fun _ ↦ SubsetModule.ext (neg_add_cancel _),
    zsmul := fun n x ↦ ⟨n • x.toScalar⟩, zsmul_zero' := fun _ ↦ SubsetModule.ext (zero_zsmul _),
    zsmul_succ' := fun n x ↦ SubsetModule.ext (SubNegMonoid.zsmul_succ' n x.toScalar),
    zsmul_neg' := fun n x ↦ SubsetModule.ext (SubNegMonoid.zsmul_neg' n x.toScalar),
    sub_eq_add_neg := fun _ _ ↦ SubsetModule.ext (sub_eq_add_neg _ _) }

/-- The underlying scalar of `-x` in `SubsetModule M R I` is `-x.toScalar`. -/
@[simp, grind =] theorem neg_toScalar (x : SubsetModule M R I) :
    (-x).toScalar = -x.toScalar := (rfl)

/-- The underlying scalar of `x - y` in `SubsetModule M R I` is `x.toScalar - y.toScalar`. -/
@[simp, grind =] theorem sub_toScalar (x y : SubsetModule M R I) :
    (x - y).toScalar = x.toScalar - y.toScalar := (rfl)
end CommRing
end SubsetModule
/-- Over `R` with `StrongRankCondition`, `SubsetModule M R I` has `R`-finrank `1`. -/
@[simp, grind =] theorem finrank_subsetModule {B : Type*} (M : CoxeterMatrix B) (R : Type*)
    [CommSemiring R] [StrongRankCondition R] (I : Set B) :
    Module.finrank R (SubsetModule M R I) = 1 :=
  ((SubsetModule.ofScalarLinearEquiv M R I).symm.finrank_eq).trans (Module.finrank_self R)
section CommutatorIdeal
variable {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommRing R]
/-- Two-sided **commutator ideal** `𝔑_R(M)` generated by `{x * y - y * x}`. -/
noncomputable def commutatorIdeal : Ideal (ZeroHeckeAlgebra M R) :=
  Ideal.span {z | ∃ x y b : ZeroHeckeAlgebra M R, (x * y - y * x) * b = z}

/-- Definitional unfolding of `commutatorIdeal M R` via products `(x * y - y * x) * b`. -/
theorem commutatorIdeal_def : commutatorIdeal M R =
    Ideal.span {z | ∃ x y b : ZeroHeckeAlgebra M R, (x * y - y * x) * b = z} := (rfl)

/-- `commutatorIdeal M R` is a two-sided ideal of `ZeroHeckeAlgebra M R`. -/
instance instIsTwoSidedCommutatorIdeal : (commutatorIdeal M R).IsTwoSided where
  mul_mem_of_left c hz := Submodule.span_induction
    (fun _ ⟨x, y, b, hxyb⟩ ↦ hxyb ▸ Submodule.subset_span ⟨x, y, b * c, (mul_assoc _ b c).symm⟩)
    (by rw [zero_mul]; exact zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
    (fun a _ _ hw ↦ by rw [smul_eq_mul, mul_assoc]; exact (commutatorIdeal M R).mul_mem_left a hw)
    hz
variable {M R}
/-- Every commutator `x * y - y * x` belongs to `commutatorIdeal M R`. -/
theorem mul_sub_mul_mem_commutatorIdeal (x y : ZeroHeckeAlgebra M R) :
    x * y - y * x ∈ commutatorIdeal M R := Submodule.subset_span ⟨x, y, 1, mul_one _⟩

/-- Universal characterization of `commutatorIdeal M R` among two-sided ideals. -/
theorem commutatorIdeal_le_iff {I : Ideal (ZeroHeckeAlgebra M R)} [I.IsTwoSided] :
    commutatorIdeal M R ≤ I ↔ ∀ x y : ZeroHeckeAlgebra M R, x * y - y * x ∈ I :=
  ⟨fun h x y ↦ h (mul_sub_mul_mem_commutatorIdeal x y), fun h ↦ Ideal.span_le.mpr
    fun _ ⟨x, y, b, hxy⟩ ↦ hxy ▸ I.mul_mem_right b (h x y)⟩

/-- Multiplication in `ZeroHeckeAlgebra M R ⧸ commutatorIdeal M R` is commutative. -/
noncomputable instance instCommRingQuotientCommutatorIdeal :
    CommRing (ZeroHeckeAlgebra M R ⧸ commutatorIdeal M R) where
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact mul_sub_mul_mem_commutatorIdeal x y
end CommutatorIdeal
section CharacterSupportSemiring
variable {B W R : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [CommSemiring R]
private lemma prod_map_subsetChar_pi (I : Set B) (ω : List B) :
    (ω.map fun i ↦ subsetChar M R I (pi M i)).prod =
      by classical exact if ∀ i ∈ ω, i ∈ I then 1 else 0 := by
  classical
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases ha : a ∈ I
    · rw [subsetChar_pi_of_mem ha]; by_cases hω : ∀ i ∈ ω, i ∈ I <;> simp [ha, hω]
    · rw [subsetChar_pi_of_notMem ha]; simp [ha]

/-- `subsetChar M R I (piW cs w) = 1` when `cs.support w ⊆ I`. -/
@[simp, grind =] theorem subsetChar_piW_of_support_subset {I : Set B} {w : W}
    (h : cs.support w ⊆ I) : subsetChar M R I (piW cs w) = 1 := by
  classical obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hall : ∀ i ∈ ω, i ∈ I := fun i hi ↦ h ((cs.mem_support_iff_of_isReduced hω).mpr hi)
  rw [piW_wordProd cs hω, map_list_prod, List.map_map, Function.comp_def, prod_map_subsetChar_pi]
  split_ifs; rfl

/-- `subsetChar M R I (piW cs w) = 0` when `¬ cs.support w ⊆ I`. -/
@[simp, grind =] theorem subsetChar_piW_of_not_support_subset {I : Set B} {w : W}
    (h : ¬ cs.support w ⊆ I) : subsetChar M R I (piW cs w) = 0 := by
  classical obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hnot : ¬ ∀ i ∈ ω, i ∈ I := fun hall ↦
    h fun i hi ↦ hall i ((cs.mem_support_iff_of_isReduced hω).mp hi)
  rw [piW_wordProd cs hω, map_list_prod, List.map_map, Function.comp_def, prod_map_subsetChar_pi]
  split_ifs; rfl

/-- `subsetChar M R I (piW cs w) = 1` when `w ∈ cs.parabolic I`. -/
theorem subsetChar_piW_of_mem_parabolic {I : Set B} {w : W} (h : w ∈ cs.parabolic I) :
    subsetChar M R I (piW cs w) = 1 :=
  subsetChar_piW_of_support_subset cs (cs.mem_parabolic_iff_support_subset.mp h)

/-- `subsetChar M R I (piW cs w) = 0` when `w ∉ cs.parabolic I`. -/
theorem subsetChar_piW_of_notMem_parabolic {I : Set B} {w : W} (h : w ∉ cs.parabolic I) :
    subsetChar M R I (piW cs w) = 0 :=
  subsetChar_piW_of_not_support_subset cs (mt cs.mem_parabolic_iff_support_subset.mpr h)
end CharacterSupportSemiring
section CharacterSupportSeparation
variable {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommSemiring R] [Nontrivial R]
/-- Over nontrivial `R`, `subsetChar M R I = subsetChar M R J ↔ I = J`. -/
@[simp, grind =] theorem subsetChar_eq_iff {I J : Set B} :
    subsetChar M R I = subsetChar M R J ↔ I = J := by
  refine ⟨fun h ↦ Set.ext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi := DFunLike.congr_fun h (pi M i)
  refine ⟨fun hiI ↦ by_contra fun hiJ ↦ ?_, fun hiJ ↦ by_contra fun hiI ↦ ?_⟩
  · rw [subsetChar_pi_of_mem hiI, subsetChar_pi_of_notMem hiJ] at hi; exact one_ne_zero hi
  · rw [subsetChar_pi_of_notMem hiI, subsetChar_pi_of_mem hiJ] at hi; exact zero_ne_one hi

/-- Over a nontrivial commutative semiring `R`, `subsetChar M R` is injective. -/
theorem subsetChar_injective : Function.Injective (subsetChar M R) :=
  fun _ _ ↦ (subsetChar_eq_iff M R).mp
end CharacterSupportSeparation
section CharacterSupportRing
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R]
variable (R) in
/-- **Support-difference submodule** `𝒦_R(M)` spanned by equal-support `piW` differences. -/
noncomputable def supportDiffSubmodule : Submodule R (ZeroHeckeAlgebra M R) :=
  Submodule.span R {z | ∃ u v : W, cs.support u = cs.support v ∧ piW cs u - piW cs v = z}

variable (R) in
/-- Definitional unfolding of `supportDiffSubmodule cs R` via equal-support `piW` differences. -/
theorem supportDiffSubmodule_def : supportDiffSubmodule cs R =
    Submodule.span R {z | ∃ u v : W, cs.support u = cs.support v ∧ piW cs u - piW cs v = z} := (rfl)

/-- When `cs.support u = cs.support v`, `piW cs u - piW cs v ∈ supportDiffSubmodule cs R`. -/
theorem piW_sub_piW_mem_supportDiffSubmodule {u v : W} (hsupp : cs.support u = cs.support v) :
    piW (R := R) cs u - piW cs v ∈ supportDiffSubmodule cs R :=
  Submodule.subset_span ⟨u, v, hsupp, rfl⟩

/-- `subsetChar M R I (hatPi M i) = 0` when `i ∈ I`. -/
@[simp, grind =] theorem subsetChar_hatPi_of_mem {I : Set B} {i : B} (hi : i ∈ I) :
    subsetChar M R I (hatPi M i) = 0 := by
  rw [hatPi_def, map_sub, map_one, subsetChar_pi_of_mem hi, sub_self]

/-- `subsetChar M R I (hatPi M i) = 1` when `i ∉ I`. -/
@[simp, grind =] theorem subsetChar_hatPi_of_notMem {I : Set B} {i : B} (hi : i ∉ I) :
    subsetChar M R I (hatPi M i) = 1 := by
  rw [hatPi_def, map_sub, map_one, subsetChar_pi_of_notMem hi, sub_zero]

/-- Precomposing `subsetChar M R I` with `complementEquiv M R` yields `subsetChar M R Iᶜ`. -/
@[simp, grind =] theorem subsetChar_comp_complementEquiv (I : Set B) :
    (subsetChar M R I).comp (complementEquiv M R).toAlgHom = subsetChar M R Iᶜ := hom_ext fun i ↦ by
    by_cases hi : i ∈ I
    · simp [hi, Set.notMem_compl_iff.mpr hi]
    · have hci : i ∈ Iᶜ := hi; simp [hi, hci]

/-- Evaluating `subsetChar M R I` on `complementEquiv M R x` gives `subsetChar M R Iᶜ x`. -/
@[simp, grind =] theorem subsetChar_complementEquiv_apply (I : Set B) (x : ZeroHeckeAlgebra M R) :
    subsetChar M R I (complementEquiv M R x) = subsetChar M R Iᶜ x :=
  DFunLike.congr_fun (subsetChar_comp_complementEquiv (M := M) (R := R) I) x

/-- `subsetChar M R I (hatPiW cs w) = 1` when `Disjoint (cs.support w) I`. -/
@[simp, grind =] theorem subsetChar_hatPiW_of_disjoint {I : Set B} {w : W}
    (h : Disjoint (cs.support w) I) : subsetChar M R I (hatPiW cs w) = 1 := by
  rw [hatPiW_def, subsetChar_complementEquiv_apply,
    subsetChar_piW_of_support_subset cs (Set.subset_compl_iff_disjoint_right.mpr h)]

/-- `subsetChar M R I (hatPiW cs w) = 0` when `¬ Disjoint (cs.support w) I`. -/
@[simp, grind =] theorem subsetChar_hatPiW_of_not_disjoint {I : Set B} {w : W}
    (h : ¬ Disjoint (cs.support w) I) : subsetChar M R I (hatPiW cs w) = 0 := by
  rw [hatPiW_def, subsetChar_complementEquiv_apply,
    subsetChar_piW_of_not_support_subset cs (mt Set.subset_compl_iff_disjoint_right.mp h)]

/-- `subsetChar M R I (barPiW cs w) = (-1 : R) ^ cs.length w` when `Disjoint (cs.support w) I`. -/
@[simp, grind =] theorem subsetChar_barPiW_of_disjoint {I : Set B} {w : W}
    (h : Disjoint (cs.support w) I) : subsetChar M R I (barPiW cs w) = (-1 : R) ^ cs.length w := by
  rw [barPiW_def, map_smul, subsetChar_hatPiW_of_disjoint cs h, smul_eq_mul, mul_one]

/-- `subsetChar M R I (barPiW cs w) = 0` when `¬ Disjoint (cs.support w) I`. -/
@[simp, grind =] theorem subsetChar_barPiW_of_not_disjoint {I : Set B} {w : W}
    (h : ¬ Disjoint (cs.support w) I) : subsetChar M R I (barPiW cs w) = 0 := by
  rw [barPiW_def, map_smul, subsetChar_hatPiW_of_not_disjoint cs h, smul_zero]

private lemma exists_support_eq_of_finite (cs : CoxeterSystem M W) {S : Set B} (hS : S.Finite) :
    ∃ w : W, cs.support w = S := by
  classical refine ⟨cs.demazureProd hS.toFinset.toList, ?_⟩
  have h (ω : List B) : cs.support (cs.demazureProd ω) = {i : B | i ∈ ω} := by
    induction ω with
    | nil => simp
    | cons a ω ih =>
      rw [← List.singleton_append, cs.demazureProd_append, CoxeterSystem.support_demazureMul cs,
        cs.demazureProd_singleton, cs.support_simple, ih]; ext i; simp
  rw [h]; ext i; simp

private lemma piW_sub_piW_mem_commutatorIdeal {u v : W} (hsupp : cs.support u = cs.support v) :
    piW (R := R) cs u - piW cs v ∈ commutatorIdeal M R := by
  classical
  let q := Ideal.Quotient.mk (commutatorIdeal M R)
  have hmk (w : W) : q (piW cs w) = ∏ i ∈ (cs.finite_support w).toFinset, q (pi M i) := by
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have hfin : (cs.finite_support (cs.wordProd ω)).toFinset = ω.toFinset := by
      ext i; simp [cs.mem_support_iff_of_isReduced hω]
    rw [piW_wordProd cs hω, map_list_prod, List.map_map, Function.comp_def, hfin]
    clear hω hfin; induction ω with
    | nil => simp
    | cons a ω ih =>
      rw [List.map_cons, List.prod_cons, ih, List.toFinset_cons]
      by_cases ha : a ∈ ω.toFinset
      · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase ω.toFinset (fun i ↦ q (pi M i)) ha,
          ← mul_assoc, ← map_mul, pi_mul_self]
      · rw [Finset.prod_insert ha]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk u, hmk v,
    show (cs.finite_support u).toFinset = (cs.finite_support v).toFinset by ext i; simp [hsupp],
    sub_self]

/-- `commutatorIdeal M R` is contained in the kernel of `jointCharEval M R`. -/
theorem commutatorIdeal_le_ker_jointCharEval :
    commutatorIdeal M R ≤ RingHom.ker (jointCharEval M R).toRingHom :=
  commutatorIdeal_le_iff.mpr fun _ _ ↦ by rw [RingHom.mem_ker]; ext I; simp [mul_comm]

/-- `supportDiffSubmodule cs R` is contained in `commutatorIdeal M R`. -/
theorem supportDiffSubmodule_le_commutatorIdeal :
    supportDiffSubmodule cs R ≤ (commutatorIdeal M R).restrictScalars R :=
  Submodule.span_le.mpr fun _ ⟨_, _, hsupp, hxy⟩ ↦ hxy ▸ piW_sub_piW_mem_commutatorIdeal cs hsupp

private lemma sum_repr_eq_zero_of_mem_ker_jointCharEval {x : ZeroHeckeAlgebra M R}
    (hx : x ∈ RingHom.ker (jointCharEval M R).toRingHom) (S : Set B) : (by classical exact
      (∑ w ∈ ((basisPiW (R := R) cs).repr x).support with cs.support w = S,
        (basisPiW (R := R) cs).repr x w) = 0) := by
  classical
  set r := (basisPiW (R := R) cs).repr x; set F := r.support
  set c : Set B → R := fun T ↦ ∑ w ∈ F with cs.support w = T, r w; change c S = 0
  by_contra hcS
  obtain ⟨wS, hwS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcS
  set ℱ₀ : Finset (Set B) := (F.image cs.support).filter fun T ↦ c T ≠ 0
  have hS_mem : S ∈ ℱ₀ := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨wS, (Finset.mem_filter.mp hwS.1).1, (Finset.mem_filter.mp hwS.1).2⟩, hcS⟩
  obtain ⟨S₀, hS₀_min⟩ := Finset.exists_minimal ⟨S, hS_mem⟩
  have hev : subsetChar M R S₀ x = 0 := congrFun (RingHom.mem_ker.mp hx) S₀
  conv_lhs at hev =>
    rw [← (basisPiW (R := R) cs).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum]
  rw [map_sum, ← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image cs.support)
    (g := cs.support) (fun w hw ↦ Finset.mem_image_of_mem _ hw)] at hev
  have hterm (T : Set B) (hT : T ∈ F.image cs.support) :
      (∑ w ∈ F with cs.support w = T, subsetChar M R S₀ (r w • basisPiW cs w)) =
        if T = S₀ then c S₀ else 0 := by
    by_cases hTS₀ : T ⊆ S₀
    · have hv : ∀ w ∈ F.filter (fun w ↦ cs.support w = T),
          subsetChar M R S₀ (r w • basisPiW cs w) = r w := fun w hw ↦ by
        rw [coe_basisPiW, map_smul, smul_eq_mul,
          subsetChar_piW_of_support_subset cs ((Finset.mem_filter.mp hw).2 ▸ hTS₀), mul_one]
      rw [Finset.sum_congr rfl hv]; change c T = if T = S₀ then c S₀ else 0
      split_ifs with heq
      · exact congrArg c heq
      · by_contra hcT; exact heq (Set.Subset.antisymm hTS₀
          (hS₀_min.le_of_le (Finset.mem_filter.mpr ⟨hT, hcT⟩) hTS₀))
    · have hv : ∀ w ∈ F.filter (fun w ↦ cs.support w = T),
          subsetChar M R S₀ (r w • basisPiW cs w) = 0 := fun w hw ↦ by
        rw [coe_basisPiW, map_smul, smul_eq_mul,
          subsetChar_piW_of_not_support_subset cs ((Finset.mem_filter.mp hw).2 ▸ hTS₀), mul_zero]
      rw [Finset.sum_congr rfl hv, Finset.sum_const_zero]
      simp [show T ≠ S₀ from fun heq ↦ hTS₀ heq.le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hev
  simp only [(Finset.mem_filter.mp hS₀_min.prop).1, ↓reduceIte] at hev
  exact (Finset.mem_filter.mp hS₀_min.prop).2 hev

private lemma mem_supportDiffSubmodule_of_sum_repr_eq_zero {x : ZeroHeckeAlgebra M R}
    (hsum : ∀ S : Set B, S.Finite →
      (by classical exact
        (∑ w ∈ ((basisPiW (R := R) cs).repr x).support with cs.support w = S,
          (basisPiW (R := R) cs).repr x w) = 0)) : x ∈ supportDiffSubmodule cs R := by
  classical
  set r := (basisPiW (R := R) cs).repr x; set F := r.support
  rw [← (basisPiW (R := R) cs).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image cs.support)
      (g := cs.support) (fun w hw ↦ Finset.mem_image_of_mem _ hw)]
  refine sum_mem fun S hS ↦ ?_; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
  have hc : (∑ w ∈ F with cs.support w = cs.support u, r w) = 0 :=
    hsum (cs.support u) (cs.finite_support u)
  have hrewrite : (∑ w ∈ F with cs.support w = cs.support u, r w • basisPiW (R := R) cs w) =
        ∑ w ∈ F with cs.support w = cs.support u, r w • (piW cs w - piW cs u) := by
    simp only [coe_basisPiW, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, zero_smul,
      sub_zero]
  rw [hrewrite]; exact sum_mem fun w hw ↦ Submodule.smul_mem _ (r w)
    (piW_sub_piW_mem_supportDiffSubmodule cs (Finset.mem_filter.mp hw).2)

/-- Four-way characterization of the support-equivalence kernel: membership in
`ker (jointCharEval M R)`, vanishing equal-support coordinate sums in `basisPiW cs`, membership in
`supportDiffSubmodule cs R`, and membership in `commutatorIdeal M R` are equivalent. -/
theorem mem_ker_jointCharEval_tfae (x : ZeroHeckeAlgebra M R) :
    [x ∈ RingHom.ker (jointCharEval M R).toRingHom,
     ∀ S : Set B, S.Finite → (by classical exact
       (∑ w ∈ ((basisPiW (R := R) cs).repr x).support with cs.support w = S,
         (basisPiW (R := R) cs).repr x w) = 0),
     x ∈ supportDiffSubmodule cs R, x ∈ commutatorIdeal M R].TFAE := by
  tfae_have 1 → 2 := fun h S _ ↦ sum_repr_eq_zero_of_mem_ker_jointCharEval cs h S
  tfae_have 2 → 3 := mem_supportDiffSubmodule_of_sum_repr_eq_zero cs
  tfae_have 3 → 4 := fun h ↦ supportDiffSubmodule_le_commutatorIdeal cs h
  tfae_have 4 → 1 := fun h ↦ commutatorIdeal_le_ker_jointCharEval h
  tfae_finish

variable (M R) in
/-- The kernel of `jointCharEval M R` coincides with `commutatorIdeal M R`. -/
theorem ker_jointCharEval_eq_commutatorIdeal :
    RingHom.ker (jointCharEval M R).toRingHom = commutatorIdeal M R :=
  SetLike.ext fun x ↦ (mem_ker_jointCharEval_tfae M.toCoxeterSystem x).out 1 4

variable (R) in
/-- As an `R`-submodule, `commutatorIdeal M R` equals `supportDiffSubmodule cs R`. -/
theorem restrictScalars_commutatorIdeal_eq_supportDiffSubmodule :
    (commutatorIdeal M R).restrictScalars R = supportDiffSubmodule cs R :=
  SetLike.ext fun x ↦ (mem_ker_jointCharEval_tfae cs x).out 4 3

/-- Membership in `commutatorIdeal M R` iff every subset character `subsetChar M R I` vanishes. -/
theorem mem_commutatorIdeal_iff_forall_subsetChar_eq_zero {x : ZeroHeckeAlgebra M R} :
    x ∈ commutatorIdeal M R ↔ ∀ I : Set B, subsetChar M R I x = 0 := by
  rw [← ker_jointCharEval_eq_commutatorIdeal, RingHom.mem_ker, funext_iff]; rfl

/-- Membership in `commutatorIdeal M R` iff `x ∈ supportDiffSubmodule cs R`. -/
theorem mem_commutatorIdeal_iff_mem_supportDiffSubmodule {x : ZeroHeckeAlgebra M R} :
    x ∈ commutatorIdeal M R ↔ x ∈ supportDiffSubmodule cs R :=
  (mem_ker_jointCharEval_tfae cs x).out 4 3
end CharacterSupportRing
section FiniteQuotientCommutator
variable {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommRing R] [Finite B]
private noncomputable def subsetIdempotentLift (J : Set B) : ZeroHeckeAlgebra M R :=
  let cs := M.toCoxeterSystem
  piW cs (exists_support_eq_of_finite cs J.toFinite).choose *
    hatPiW cs (exists_support_eq_of_finite cs Jᶜ.toFinite).choose

private lemma subsetChar_subsetIdempotentLift (I J : Set B) :
    subsetChar M R I (subsetIdempotentLift M R J) =
      by classical exact if I = J then 1 else 0 := by
  classical let cs := M.toCoxeterSystem
  have hu := (exists_support_eq_of_finite cs J.toFinite).choose_spec
  have hv := (exists_support_eq_of_finite cs Jᶜ.toFinite).choose_spec
  rw [subsetIdempotentLift, map_mul]
  by_cases hJI : J ⊆ I
  · rw [subsetChar_piW_of_support_subset cs (hu.symm ▸ hJI), one_mul]
    by_cases hIJ : I ⊆ J
    · rw [subsetChar_hatPiW_of_disjoint cs (hv.symm ▸ Set.disjoint_compl_left_iff_subset.mpr hIJ)]
      simp [Set.Subset.antisymm hIJ hJI]
    · rw [subsetChar_hatPiW_of_not_disjoint cs
        (hv.symm ▸ mt Set.disjoint_compl_left_iff_subset.mp hIJ)]
      simp [show I ≠ J from fun h ↦ hIJ h.le]
  · rw [subsetChar_piW_of_not_support_subset cs (hu.symm ▸ hJI), zero_mul]
    simp [show I ≠ J from fun h ↦ hJI h.ge]

/-- Explicit preimage section `(Set B → R) → ZeroHeckeAlgebra M R` of `jointCharEval M R`. -/
noncomputable def jointCharSection (f : Set B → R) : ZeroHeckeAlgebra M R := by
  classical let _ := Fintype.ofFinite (Set B); exact ∑ J : Set B, f J • subsetIdempotentLift M R J

/-- `jointCharSection M R` is a right inverse to `jointCharEval M R` when `B` is finite. -/
@[simp, grind =] theorem jointCharEval_jointCharSection (f : Set B → R) :
    jointCharEval M R (jointCharSection M R f) = f := by
  classical let _ := Fintype.ofFinite (Set B); ext I
  simp [jointCharSection, subsetChar_subsetIdempotentLift]

/-- When `B` is finite and `R` is a commutative ring, `jointCharEval M R` is surjective. -/
theorem jointCharEval_surjective : Function.Surjective (jointCharEval M R) :=
  fun f ↦ ⟨jointCharSection M R f, jointCharEval_jointCharSection M R f⟩

/-- Canonical `R`-algebra isomorphism `(ℋ₀(M, R) ⧸ commutatorIdeal M R) ≃ₐ[R] (Set B → R)`. -/
noncomputable def quotientCommutatorIdealAlgEquiv :
    (ZeroHeckeAlgebra M R ⧸ commutatorIdeal M R) ≃ₐ[R] (Set B → R) :=
  (Ideal.quotientEquivAlgOfEq R (ker_jointCharEval_eq_commutatorIdeal M R).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (jointCharEval_jointCharSection M R))

/-- On quotient classes, `quotientCommutatorIdealAlgEquiv M R` agrees with `jointCharEval M R`. -/
@[simp, grind =] theorem quotientCommutatorIdealAlgEquiv_mk (x : ZeroHeckeAlgebra M R) :
    quotientCommutatorIdealAlgEquiv M R (Ideal.Quotient.mk (commutatorIdeal M R) x) =
      jointCharEval M R x := (rfl)

/-- The inverse of `quotientCommutatorIdealAlgEquiv M R` maps `f` to the quotient class of
`jointCharSection M R f`. -/
@[simp, grind =] theorem quotientCommutatorIdealAlgEquiv_symm_apply (f : Set B → R) :
    (quotientCommutatorIdealAlgEquiv M R).symm f =
      Ideal.Quotient.mk (commutatorIdeal M R) (jointCharSection M R f) := (rfl)
end FiniteQuotientCommutator
section LengthFiltration
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Distinct `u ≠ v` in `W` with `cs.support u = cs.support v` satisfy `2 ≤ cs.length u`. -/
theorem two_le_length_of_support_eq_of_ne {u v : W} (hsupp : cs.support u = cs.support v)
    (hne : u ≠ v) : 2 ≤ cs.length u := by
  by_contra hlt; interval_cases hlu : cs.length u
  · rcases cs.length_eq_zero_iff.mp hlu with rfl
    exact hne (cs.support_eq_empty_iff.mp (hsupp.symm.trans cs.support_one)).symm
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (hω.eq.symm.trans hlu)
    rw [cs.wordProd_singleton, cs.support_simple] at hsupp
    obtain ⟨σ, hσ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic
      (cs.mem_parabolic_iff_support_subset.mpr hsupp.symm.le)
    have hv : cs.wordProd σ = 1 ∨ cs.wordProd σ = cs.simple i := by
      clear hsupp hne hlu hω; induction σ with
      | nil => exact .inl cs.wordProd_nil
      | cons a τ ih =>
        rcases Set.mem_singleton_iff.mp (hσ a List.mem_cons_self) with rfl
        rcases ih (fun b hb ↦ hσ b (List.mem_cons_of_mem a hb)) with h1 | hs
        · exact .inr (by rw [cs.wordProd_cons, h1, mul_one])
        · exact .inl (by rw [cs.wordProd_cons, hs, cs.simple_mul_simple_self])
    rcases hv with h1 | hs
    · exact Set.singleton_ne_empty i (hsupp.trans (h1 ▸ cs.support_one))
    · exact hne (cs.wordProd_singleton i |>.trans hs.symm)

/-- Equal-support `u, v` with `z ⋆ u ≠ z ⋆ v` satisfy `cs.length z < cs.length (z ⋆ u)`. -/
theorem length_lt_length_demazureMul_of_support_eq_of_ne {z u v : W}
    (hsupp : cs.support u = cs.support v) (hne : cs.demazureMul z u ≠ cs.demazureMul z v) :
    cs.length z < cs.length (cs.demazureMul z u) := by
  refine (CoxeterSystem.bruhatLE_demazureMul_left cs z u).length_lt_of_ne fun hzu ↦ hne ?_
  exact hzu.symm.trans ((CoxeterSystem.demazureMul_eq_left_iff cs).mpr
    (hsupp ▸ (CoxeterSystem.demazureMul_eq_left_iff cs).mp hzu.symm)).symm

variable (R : Type*) [CommRing R]
private lemma mem_span_range_piW (a : ZeroHeckeAlgebra M R) :
    a ∈ Submodule.span R (Set.range (piW (R := R) cs)) := by rw [span_range_piW]; trivial

/-- Demazure length-filtration ideal `F^{≥ d}` spanned by `{piW cs w | d ≤ cs.length w}`. -/
noncomputable def lengthFiltration (d : ℕ) : Ideal (ZeroHeckeAlgebra M R) :=
  { carrier := Submodule.span R (piW (R := R) cs '' {w : W | d ≤ cs.length w}),
    add_mem' := add_mem, zero_mem' := zero_mem _,
    smul_mem' := fun a _ hx ↦ by
      have hmul := Submodule.mul_mem_mul (mem_span_range_piW cs R a) hx
      rw [Submodule.span_mul_span] at hmul
      refine Submodule.span_le.mpr ?_ hmul
      rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩; dsimp only; rw [piW_mul_piW]
      exact Submodule.subset_span
        ⟨_, le_trans hv (CoxeterSystem.length_le_length_demazureMul_right cs u v), rfl⟩ }

/-- Every `lengthFiltration cs R d` is a two-sided ideal of `ZeroHeckeAlgebra M R`. -/
instance instIsTwoSidedLengthFiltration (d : ℕ) : (lengthFiltration cs R d).IsTwoSided where
  mul_mem_of_left b hx := by
    have hmul := Submodule.mul_mem_mul (M := Submodule.span R _) hx (mem_span_range_piW cs R b)
    rw [Submodule.span_mul_span] at hmul
    refine Submodule.span_le (p := (lengthFiltration cs R d).restrictScalars R).mpr ?_ hmul
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, rfl⟩, rfl⟩; dsimp only; rw [piW_mul_piW]
    exact Submodule.subset_span
      ⟨_, le_trans hu (CoxeterSystem.length_le_length_demazureMul_left cs u v), rfl⟩

/-- Scalar restriction of `lengthFiltration cs R d` is `span R {piW cs w | d ≤ cs.length w}`. -/
theorem restrictScalars_lengthFiltration (d : ℕ) : (lengthFiltration cs R d).restrictScalars R =
      Submodule.span R (piW (R := R) cs '' {w : W | d ≤ cs.length w}) := SetLike.ext fun _ ↦ Iff.rfl

variable {R} in
/-- For `d ≤ cs.length w`, `piW cs w` belongs to `lengthFiltration cs R d`. -/
theorem piW_mem_lengthFiltration {d : ℕ} {w : W} (hw : d ≤ cs.length w) :
    piW (R := R) cs w ∈ lengthFiltration cs R d := Submodule.subset_span ⟨w, hw, rfl⟩

variable {R} in
/-- Coordinate characterization of `lengthFiltration cs R d` in `basisPiW cs`. -/
theorem mem_lengthFiltration_iff {d : ℕ} {x : ZeroHeckeAlgebra M R} :
    x ∈ lengthFiltration cs R d ↔ ∀ w, (basisPiW cs).repr x w ≠ 0 → d ≤ cs.length w := by
  change x ∈ (lengthFiltration cs R d).restrictScalars R ↔ _
  rw [restrictScalars_lengthFiltration, ← coe_basisPiW cs, (basisPiW cs).mem_span_image]
  simp [Set.subset_def]

/-- The degree-`0` length filtration `lengthFiltration cs R 0` is the whole algebra `⊤`. -/
@[simp, grind =] theorem lengthFiltration_zero : lengthFiltration cs R 0 = ⊤ := by
  rw [eq_top_iff]; intro x _; exact (mem_lengthFiltration_iff cs).mpr fun _ _ ↦ Nat.zero_le _

/-- `lengthFiltration cs R` is antitone in `d`. -/
theorem lengthFiltration_anti : Antitone (lengthFiltration cs R) :=
  fun _ _ h _ hx ↦ (mem_lengthFiltration_iff cs).mpr fun w hw ↦
    le_trans h ((mem_lengthFiltration_iff cs).mp hx w hw)

/-- `commutatorIdeal M R` is contained in `lengthFiltration cs R 2`. -/
theorem commutatorIdeal_le_lengthFiltration_two :
    commutatorIdeal M R ≤ lengthFiltration cs R 2 := by
  change (commutatorIdeal M R).restrictScalars R ≤ (lengthFiltration cs R 2).restrictScalars R
  rw [restrictScalars_commutatorIdeal_eq_supportDiffSubmodule cs R]
  refine Submodule.span_le.mpr fun _ ⟨u, v, hsupp, hxy⟩ ↦ hxy ▸ ?_
  by_cases huv : u = v
  · rw [huv, sub_self]; exact zero_mem _
  · exact sub_mem (piW_mem_lengthFiltration cs (two_le_length_of_support_eq_of_ne cs hsupp huv))
      (piW_mem_lengthFiltration cs (two_le_length_of_support_eq_of_ne cs hsupp.symm (Ne.symm huv)))

/-- `lengthFiltration cs R d * commutatorIdeal M R ≤ lengthFiltration cs R (d + 1)`. -/
theorem lengthFiltration_mul_commutatorIdeal_le (d : ℕ) :
    lengthFiltration cs R d * commutatorIdeal M R ≤ lengthFiltration cs R (d + 1) := by
  rw [Ideal.mul_le]; intro x hx y hy; change x ∈ (lengthFiltration cs R d).restrictScalars R at hx
  change y ∈ (commutatorIdeal M R).restrictScalars R at hy
  rw [restrictScalars_lengthFiltration] at hx
  rw [restrictScalars_commutatorIdeal_eq_supportDiffSubmodule cs R, supportDiffSubmodule_def] at hy
  have hmul := Submodule.mul_mem_mul hx hy; rw [Submodule.span_mul_span] at hmul
  refine Submodule.span_le (p := (lengthFiltration cs R (d + 1)).restrictScalars R).mpr ?_ hmul
  rintro _ ⟨_, ⟨z, hz, rfl⟩, _, ⟨u, v, hsupp, rfl⟩, rfl⟩
  dsimp only; rw [mul_sub, piW_mul_piW, piW_mul_piW]
  by_cases hne : cs.demazureMul z u = cs.demazureMul z v
  · rw [hne, sub_self]; exact zero_mem _
  · exact sub_mem
      (piW_mem_lengthFiltration cs (Nat.succ_le_of_lt (lt_of_le_of_lt hz
        (length_lt_length_demazureMul_of_support_eq_of_ne cs hsupp hne))))
      (piW_mem_lengthFiltration cs (Nat.succ_le_of_lt (lt_of_le_of_lt hz
        (length_lt_length_demazureMul_of_support_eq_of_ne cs hsupp.symm (Ne.symm hne)))))

/-- For every `m ≥ 1`, `(commutatorIdeal M R) ^ m ≤ lengthFiltration cs R (m + 1)`. -/
theorem commutatorIdeal_pow_le_lengthFiltration {m : ℕ} (hm : 1 ≤ m) :
    commutatorIdeal M R ^ m ≤ lengthFiltration cs R (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; induction k with
  | zero => rw [add_zero, Submodule.pow_one]; exact commutatorIdeal_le_lengthFiltration_two cs R
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Submodule.pow_succ]
    exact (Ideal.mul_mono (ih (Nat.le_add_right 1 k)) le_rfl).trans
      (lengthFiltration_mul_commutatorIdeal_le cs R (1 + k + 1))
variable [Finite W]
/-- When `W` is finite, `lengthFiltration cs R (cs.length cs.longestElement + 1) = ⊥`. -/
@[simp, grind =] theorem lengthFiltration_longestElement_succ :
    lengthFiltration cs R (cs.length cs.longestElement + 1) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  apply (basisPiW (R := R) cs).repr.injective; ext w; simp only [map_zero, Finsupp.zero_apply]
  by_contra hne; have := (mem_lengthFiltration_iff cs).mp hx w hne
  have := cs.length_le_length_longestElement w; omega

/-- For `[Finite W]` and `1 ≤ ℓ(w₀)`, `commutatorIdeal M R ^ ℓ(w₀) = ⊥`. -/
theorem commutatorIdeal_pow_length_longestElement_eq_bot (h : 1 ≤ cs.length cs.longestElement) :
    commutatorIdeal M R ^ cs.length cs.longestElement = ⊥ :=
  le_bot_iff.mp <| (commutatorIdeal_pow_le_lengthFiltration cs R h).trans
    (lengthFiltration_longestElement_succ cs R).le

/-- When `W` is finite, `commutatorIdeal M R ^ (cs.length cs.longestElement + 1) = ⊥`. -/
theorem commutatorIdeal_pow_length_longestElement_succ_eq_bot :
    commutatorIdeal M R ^ (cs.length cs.longestElement + 1) = ⊥ := by
  by_cases h : 1 ≤ cs.length cs.longestElement
  · rw [Submodule.pow_succ, commutatorIdeal_pow_length_longestElement_eq_bot cs R h,
      Submodule.bot_mul]
  · have h0 : cs.length cs.longestElement = 0 := by omega
    rw [h0, zero_add, Submodule.pow_one]
    exact le_bot_iff.mp <| (commutatorIdeal_le_lengthFiltration_two cs R).trans <|
      (lengthFiltration_anti cs R (by decide : 0 + 1 ≤ 2)).trans
        (h0 ▸ (lengthFiltration_longestElement_succ cs R).le)
include cs
/-- When `W` is finite, `commutatorIdeal M R` is a nilpotent ideal of `ZeroHeckeAlgebra M R`. -/
theorem isNilpotent_commutatorIdeal : IsNilpotent (commutatorIdeal M R) :=
  ⟨cs.length cs.longestElement + 1, commutatorIdeal_pow_length_longestElement_succ_eq_bot cs R⟩

/-- When `W` is finite, `commutatorIdeal M R ≤ Ring.jacobson (ZeroHeckeAlgebra M R)`. -/
theorem commutatorIdeal_le_jacobson :
    commutatorIdeal M R ≤ Ring.jacobson (ZeroHeckeAlgebra M R) := fun x hx ↦
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨cs.length cs.longestElement + 1, by
    have hmem := Ideal.pow_mem_pow ((commutatorIdeal M R).mul_mem_left y hx)
      (cs.length cs.longestElement + 1)
    rwa [commutatorIdeal_pow_length_longestElement_succ_eq_bot cs R, Submodule.mem_bot] at hmem⟩
end LengthFiltration
section JacobsonAndSemisimplicity
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
/-- In any finite Coxeter system `cs`, `2 ^ Nat.card B ≤ Nat.card W`. -/
theorem two_pow_natCard_le_natCard (cs : CoxeterSystem M W) [Finite W] :
    2 ^ Nat.card B ≤ Nat.card W := by
  classical have : Finite B := CoxeterSystem.finite_index cs
  let _ := Fintype.ofFinite B; let _ := Fintype.ofFinite W
  simpa only [Fintype.card_set, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective cs.support fun S ↦ exists_support_eq_of_finite cs S.toFinite

private lemma natCard_eq_two_pow_iff (cs : CoxeterSystem M W) [Finite W] :
    Nat.card W = 2 ^ Nat.card B ↔ ∀ i j : B, i ≠ j → M i j = 2 := by
  classical have : Finite B := CoxeterSystem.finite_index cs
  let _ := Fintype.ofFinite B; let _ := Fintype.ofFinite W
  have hsurj : Function.Surjective cs.support := fun S ↦ exists_support_eq_of_finite cs S.toFinite
  have hbij_iff : Nat.card W = 2 ^ Nat.card B ↔ Function.Injective cs.support := by
    simp only [Nat.card_eq_fintype_card, ← Fintype.card_set]
    exact ⟨fun hcard ↦ ((Fintype.bijective_iff_surjective_and_card cs.support).mpr
      ⟨hsurj, hcard⟩).1, fun hinj ↦ Fintype.card_of_bijective ⟨hinj, hsurj⟩⟩
  rw [hbij_iff]; refine ⟨fun hinj i j hij ↦ ?_, fun hcomm u v huv ↦ ?_⟩
  · by_contra hm2
    have hpos : 0 < M i j :=
      cs.orderOf_simple_mul_simple i j ▸ orderOf_pos (cs.simple i * cs.simple j)
    have hm1 : M i j ≠ 1 := M.off_diagonal i j hij; have hm3 : 3 ≤ M i j := by omega
    have hne : cs.simple i * cs.simple j ≠ cs.simple j * cs.simple i := fun heq ↦ by
      have hsq : (cs.simple i * cs.simple j) ^ 2 = 1 := by
        rw [sq, mul_assoc, ← mul_assoc (cs.simple j), ← heq, mul_assoc,
          cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
      have hdvd := cs.orderOf_simple_mul_simple i j ▸ orderOf_dvd_of_pow_eq_one hsq
      have := Nat.le_of_dvd (by decide) hdvd; omega
    have hsupp2 (a b : B) (hab : 3 ≤ M a b) : cs.support (cs.simple a * cs.simple b) = {a, b} := by
      have hw : alternatingWord a b 2 = [a, b] := rfl; have hred : cs.IsReduced [a, b] :=
        hw ▸ cs.isReduced_alternatingWord (i := a) (i' := b) (m := 2) (.inl (by omega))
      have hwp : cs.wordProd [a, b] = cs.simple a * cs.simple b := by
        rw [cs.wordProd_cons, cs.wordProd_singleton]
      rw [← hwp, cs.support_eq_setOf_mem_of_isReduced hred]; ext x; simp
    exact hne <| hinj <| (hsupp2 i j hm3).trans <|
      (Set.pair_comm j i).symm.trans (hsupp2 j i (M.symmetric j i ▸ hm3)).symm
  · have hsc (i j : B) : Commute (cs.simple i) (cs.simple j) := by
      by_cases hij : i = j
      · subst hij; rfl
      · exact cs.commute_simple_of_not_adj
          (by rw [CoxeterMatrix.graph_adj]; push Not; intro _; exact hcomm i j hij)
    have hdesc {w : W} {i : B} (hi : i ∈ cs.support w) : cs.IsLeftDescent w i := by
      obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
      obtain ⟨ω₁, ω₂, rfl⟩ := List.append_of_mem ((cs.mem_support_iff_of_isReduced hω).mp hi)
      have hc : Commute (cs.simple i) (cs.wordProd ω₁) := by
        clear hω hi; induction ω₁ with
        | nil => simp
        | cons a l ih => rw [cs.wordProd_cons]; exact (hsc i a).mul_right ih
      have hmul : cs.simple i * cs.wordProd (ω₁ ++ i :: ω₂) = cs.wordProd (ω₁ ++ ω₂) := by
        rw [cs.wordProd_append, cs.wordProd_cons, ← mul_assoc, hc.eq, mul_assoc,
          cs.simple_mul_simple_cancel_left, ← cs.wordProd_append]
      by_contra hni; have hlen := cs.not_isLeftDescent_iff.mp hni
      have h1 := cs.length_wordProd_le (ω₁ ++ ω₂); have h2 := hω.eq
      rw [hmul] at hlen; simp only [List.length_append, List.length_cons] at h1 h2; omega
    have hsub_u : cs.support v ⊆ CoxeterSystem.rightDescentSet cs u := fun _ hi ↦
      (CoxeterSystem.mem_rightDescentSet cs).mpr
        (cs.isLeftDescent_inv_iff.mp (hdesc (by rwa [cs.support_inv, huv])))
    have hsub_v : cs.support u ⊆ CoxeterSystem.leftDescentSet cs v := fun _ hi ↦
      (CoxeterSystem.mem_leftDescentSet cs).mpr (hdesc (huv ▸ hi))
    exact ((CoxeterSystem.demazureMul_eq_left_iff cs).mpr hsub_u).symm.trans
      ((CoxeterSystem.demazureMul_eq_right_iff cs).mpr hsub_v)
section FieldFiniteW
variable (cs : CoxeterSystem M W) [Finite W] (K : Type*) [Field K]
include cs
/-- Over a field `K` with `[Finite W]`, `Ring.jacobson = commutatorIdeal M K`. -/
theorem jacobson_eq_commutatorIdeal :
    Ring.jacobson (ZeroHeckeAlgebra M K) = commutatorIdeal M K := by
  have : Finite B := CoxeterSystem.finite_index cs
  refine le_antisymm (Ring.jacobson_le_of_eq_bot ?_) (commutatorIdeal_le_jacobson cs K)
  have : IsSemisimpleRing (ZeroHeckeAlgebra M K ⧸ commutatorIdeal M K) :=
    (quotientCommutatorIdealAlgEquiv M K).symm.toRingEquiv.isSemisimpleRing
  exact IsSemisimpleRing.jacobson_eq_bot _

/-- Over a field `K` with `[Finite W]`, `Ring.jacobson = ker (jointCharEval M K)`. -/
theorem jacobson_eq_ker_jointCharEval :
    Ring.jacobson (ZeroHeckeAlgebra M K) = RingHom.ker (jointCharEval M K).toRingHom :=
  (jacobson_eq_commutatorIdeal cs K).trans (ker_jointCharEval_eq_commutatorIdeal M K).symm

/-- Canonical `K`-algebra isomorphism `(ℋ₀(M, K) ⧸ J(ℋ₀(M, K))) ≃ₐ[K] (Set B → K)`. -/
noncomputable def quotientJacobsonAlgEquiv :
    (ZeroHeckeAlgebra M K ⧸ Ring.jacobson (ZeroHeckeAlgebra M K)) ≃ₐ[K] (Set B → K) :=
  have : Finite B := CoxeterSystem.finite_index cs
  (Ideal.quotientEquivAlgOfEq K (jacobson_eq_ker_jointCharEval cs K)).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (jointCharEval_jointCharSection M K))

/-- On quotient classes modulo the Jacobson radical, `quotientJacobsonAlgEquiv cs K` agrees with
`jointCharEval M K`. -/
@[simp, grind =] theorem quotientJacobsonAlgEquiv_mk (x : ZeroHeckeAlgebra M K) :
    quotientJacobsonAlgEquiv cs K
      (Ideal.Quotient.mk (Ring.jacobson (ZeroHeckeAlgebra M K)) x) = jointCharEval M K x := (rfl)

/-- The inverse of `quotientJacobsonAlgEquiv cs K` maps `f` to the quotient class of
`jointCharSection M K f`. -/
@[simp, grind =] theorem quotientJacobsonAlgEquiv_symm_apply (f : Set B → K) :
    (quotientJacobsonAlgEquiv cs K).symm f =
      Ideal.Quotient.mk (Ring.jacobson (ZeroHeckeAlgebra M K))
        (@jointCharSection B M K _ (CoxeterSystem.finite_index cs) f) := (rfl)

/-- Rank-nullity identity `finrank K J(ℋ₀(M, K)) + 2 ^ |B| = |W|` over `K` for `[Finite W]`. -/
theorem finrank_jacobson_add_two_pow :
    Module.finrank K (Ring.jacobson (ZeroHeckeAlgebra M K)) + 2 ^ Nat.card B = Nat.card W := by
  classical have : Finite B := CoxeterSystem.finite_index cs
  let _ := Fintype.ofFinite B
  let _ : Module.Finite K (ZeroHeckeAlgebra M K) := moduleFinite_of_finite cs
  have hker : LinearMap.ker (jointCharEval M K).toLinearMap =
      (Ring.jacobson (ZeroHeckeAlgebra M K)).restrictScalars K :=
    SetLike.ext fun x ↦ by simp [jacobson_eq_ker_jointCharEval cs K, RingHom.mem_ker]
  have hrn := LinearMap.finrank_range_add_finrank_ker (jointCharEval M K).toLinearMap
  rw [LinearMap.range_eq_top.mpr (jointCharEval_surjective M K), hker, finrank_top,
    Module.finrank_pi, Fintype.card_set, ← Nat.card_eq_fintype_card, finrank_eq_natCard cs] at hrn
  change Module.finrank K ((Ring.jacobson (ZeroHeckeAlgebra M K)).restrictScalars K) +
    2 ^ Nat.card B = Nat.card W
  omega

/-- Over a field `K` with `[Finite W]`, `finrank K J(ℋ₀(M, K)) = Nat.card W - 2 ^ Nat.card B`. -/
theorem finrank_jacobson :
    Module.finrank K (Ring.jacobson (ZeroHeckeAlgebra M K)) = Nat.card W - 2 ^ Nat.card B := by
  have h := finrank_jacobson_add_two_pow cs K; omega

/-- Over a field `K` with `[Finite W]`, semisimplicity of `ZeroHeckeAlgebra M K`,
`Ring.jacobson (ZeroHeckeAlgebra M K) = ⊥`, `Nat.card W = 2 ^ Nat.card B`, and
`∀ i j, i ≠ j → M i j = 2` are equivalent. -/
theorem isSemisimpleRing_tfae :
    [IsSemisimpleRing (ZeroHeckeAlgebra M K), Ring.jacobson (ZeroHeckeAlgebra M K) = ⊥,
     Nat.card W = 2 ^ Nat.card B, ∀ i j : B, i ≠ j → M i j = 2].TFAE := by
  tfae_have 1 → 2 := fun _ ↦ IsSemisimpleRing.jacobson_eq_bot _
  tfae_have 2 → 3 := fun hbot ↦ by
    have hdim := finrank_jacobson_add_two_pow cs K
    have hzero : Module.finrank K (Ring.jacobson (ZeroHeckeAlgebra M K)) = 0 := by
      rw [hbot]; exact finrank_bot K (ZeroHeckeAlgebra M K)
    omega
  tfae_have 3 → 4 := (natCard_eq_two_pow_iff cs).mp
  tfae_have 4 → 2 := fun hcomm ↦ by
    have hcard : Nat.card W = 2 ^ Nat.card B := (natCard_eq_two_pow_iff cs).mpr hcomm
    have hdim := finrank_jacobson_add_two_pow cs K
    have hzero : Module.finrank K ((Ring.jacobson (ZeroHeckeAlgebra M K)).restrictScalars K) = 0 :=
      by change Module.finrank K (Ring.jacobson (ZeroHeckeAlgebra M K)) = 0; omega
    let _ : Module.Finite K (ZeroHeckeAlgebra M K) := moduleFinite_of_finite cs
    have hsub := Submodule.finrank_eq_zero.mp hzero
    exact SetLike.ext fun x ↦ SetLike.ext_iff.mp hsub x
  tfae_have 2 → 1 := fun hbot ↦ by
    have : Finite B := CoxeterSystem.finite_index cs
    let e := (RingEquiv.ofBijective _ ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr hbot)).trans
      (quotientJacobsonAlgEquiv cs K).toRingEquiv
    exact e.symm.isSemisimpleRing
  tfae_finish

/-- Over `K` with `[Finite W]`, `ZeroHeckeAlgebra M K` is semisimple iff `Ring.jacobson = ⊥`. -/
theorem isSemisimpleRing_iff_jacobson_eq_bot :
    IsSemisimpleRing (ZeroHeckeAlgebra M K) ↔ Ring.jacobson (ZeroHeckeAlgebra M K) = ⊥ :=
  (isSemisimpleRing_tfae cs K).out 1 2

/-- Over `K` with `[Finite W]`, `ZeroHeckeAlgebra M K` is semisimple iff `|W| = 2 ^ |B|`. -/
theorem isSemisimpleRing_iff_natCard_eq_two_pow :
    IsSemisimpleRing (ZeroHeckeAlgebra M K) ↔ Nat.card W = 2 ^ Nat.card B :=
  (isSemisimpleRing_tfae cs K).out 1 3

/-- Over `K` with `[Finite W]`, `ZeroHeckeAlgebra M K` is semisimple iff `∀ i ≠ j, M i j = 2`. -/
theorem isSemisimpleRing_iff_forall_ne_eq_two :
    IsSemisimpleRing (ZeroHeckeAlgebra M K) ↔ ∀ i j : B, i ≠ j → M i j = 2 :=
  (isSemisimpleRing_tfae cs K).out 1 4
end FieldFiniteW
end JacobsonAndSemisimplicity
section SemisimplicityWitnesses
private noncomputable def coxeterMatrixAOneToProd (R : Type*) [CommSemiring R] :
    ZeroHeckeAlgebra (CoxeterMatrix.A 1) R →ₐ[R] R × R :=
  lift (CoxeterMatrix.A 1) (fun _ ↦ (0, 1)) (fun _ ↦ by ext <;> simp)
    (fun i j ↦ by rw [Subsingleton.elim i j])

private noncomputable def coxeterMatrixAOneFromProd (R : Type*) [CommRing R] :
    R × R →ₐ[R] ZeroHeckeAlgebra (CoxeterMatrix.A 1) R :=
  { toFun := fun p ↦ p.1 • hatPi (CoxeterMatrix.A 1) 0 + p.2 • pi (CoxeterMatrix.A 1) 0,
    map_one' := by simp, map_zero' := by simp,
    map_mul' := fun _ _ ↦ by simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add,
      smul_mul_smul_comm, hatPi_mul_self, hatPi_mul_pi, pi_mul_hatPi, pi_mul_self, smul_zero,
      add_zero, zero_add],
    map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel,
    commutes' := fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one, ← smul_add] }

/-- Explicit `R`-algebra isomorphism `ZeroHeckeAlgebra (CoxeterMatrix.A 1) R ≃ₐ[R] R × R`. -/
noncomputable def coxeterMatrixAOneAlgEquivProd (R : Type*) [CommRing R] :
    ZeroHeckeAlgebra (CoxeterMatrix.A 1) R ≃ₐ[R] R × R :=
  AlgEquiv.ofAlgHom (coxeterMatrixAOneToProd R) (coxeterMatrixAOneFromProd R)
    (AlgHom.ext fun _ ↦ by
      ext <;> simp [coxeterMatrixAOneToProd, coxeterMatrixAOneFromProd, hatPi_def])
    (hom_ext fun i ↦ by
      rw [Subsingleton.elim i 0]; simp [coxeterMatrixAOneToProd, coxeterMatrixAOneFromProd])

/-- Under `coxeterMatrixAOneAlgEquivProd R`, the generator `pi (CoxeterMatrix.A 1) i` maps to
`(0, 1)`. -/
@[simp, grind =] theorem coxeterMatrixAOneAlgEquivProd_pi (R : Type*) [CommRing R] (i : Fin 1) :
    coxeterMatrixAOneAlgEquivProd R (pi (CoxeterMatrix.A 1) i) = (0, 1) := by
  exact lift_pi _ _ _ i

/-- The inverse of `coxeterMatrixAOneAlgEquivProd R` sends `p` to
`p.1 • hatPi (CoxeterMatrix.A 1) 0 + p.2 • pi (CoxeterMatrix.A 1) 0`. -/
@[simp, grind =] theorem coxeterMatrixAOneAlgEquivProd_symm_apply (R : Type*) [CommRing R]
    (p : R × R) : (coxeterMatrixAOneAlgEquivProd R).symm p =
      p.1 • hatPi (CoxeterMatrix.A 1) 0 + p.2 • pi (CoxeterMatrix.A 1) 0 := (rfl)

/-- Positive witness: `ZeroHeckeAlgebra (CoxeterMatrix.A 1) K` is semisimple over any field `K`. -/
scoped instance instIsSemisimpleRingCoxeterMatrixAOne (K : Type*) [Field K] :
    IsSemisimpleRing (ZeroHeckeAlgebra (CoxeterMatrix.A 1) K) :=
  (coxeterMatrixAOneAlgEquivProd K).symm.toRingEquiv.isSemisimpleRing

/-- Negative witness: `ZeroHeckeAlgebra (CoxeterMatrix.A 2) K` is not semisimple over `K`. -/
theorem not_isSemisimpleRing_coxeterMatrixA_two (K : Type*) [Field K] :
    ¬ IsSemisimpleRing (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) := by
  let cs : CoxeterSystem (CoxeterMatrix.A 2) (Equiv.Perm (Fin 3)) := TauCeti.permCoxeterSystem 3
  rw [isSemisimpleRing_iff_forall_ne_eq_two cs K]; intro hall; have h01 := hall 0 1 (by decide)
  rw [TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)] at h01; exact absurd h01 (by decide)
end SemisimplicityWitnesses
section SimpleModules
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
namespace SubsetModule
/-- Over any field `K`, every `SubsetModule M K I` is a simple `ZeroHeckeAlgebra M K`-module. -/
instance instIsSimpleModule (K : Type*) [Field K] (I : Set B) :
    IsSimpleModule (ZeroHeckeAlgebra M K) (SubsetModule M K I) := by
  have : IsSimpleModule K (SubsetModule M K I) :=
    IsSimpleModule.congr (SubsetModule.ofScalarLinearEquiv M K I).symm
  have hinj := Submodule.restrictScalars_injective K (ZeroHeckeAlgebra M K) (SubsetModule M K I)
  have hnt : Nontrivial (Submodule (ZeroHeckeAlgebra M K) (SubsetModule M K I)) :=
    ⟨⊥, ⊤, fun h ↦ @bot_ne_top (Submodule K (SubsetModule M K I)) _ _ _
      (congrArg (Submodule.restrictScalars K) h)⟩
  exact (isSimpleModule_iff _ _).mpr (@IsSimpleOrder.mk _ _ _ hnt fun N ↦
    (eq_bot_or_eq_top (N.restrictScalars K)).imp (fun h ↦ hinj h) (fun h ↦ hinj h))
end SubsetModule
/-- Over nontrivial `R`, `SubsetModule M R I ≃ₗ SubsetModule M R J` iff `I = J`. -/
@[grind =] theorem nonempty_subsetModule_linearEquiv_iff (R : Type*) [CommSemiring R]
    [Nontrivial R] {I J : Set B} :
    Nonempty (SubsetModule M R I ≃ₗ[ZeroHeckeAlgebra M R] SubsetModule M R J) ↔ I = J := by
  refine ⟨fun ⟨e⟩ ↦ (subsetChar_eq_iff M R).mp (hom_ext fun i ↦ ?_), fun h ↦ h ▸ ⟨.refl _ _⟩⟩
  set x := e.symm (SubsetModule.ofScalar 1)
  have hpi : e (pi M (R := R) i • x) = pi M (R := R) i • e x := e.map_smul _ _
  have hx : pi M (R := R) i • x =
      algebraMap R (ZeroHeckeAlgebra M R) (subsetChar M R I (pi M i)) • x :=
    SubsetModule.ext (by simp)
  rw [hx, e.map_smul, e.apply_symm_apply] at hpi
  simpa using congrArg SubsetModule.toScalar hpi

/-- Over a field `K` with `[Finite W]`, every simple `ZeroHeckeAlgebra M K`-module is isomorphic
to `SubsetModule M K I` for a unique subset `I : Set B`. -/
theorem existsUnique_subsetModule_linearEquiv (cs : CoxeterSystem M W) [Finite W]
    (K V : Type*) [Field K] [AddCommGroup V] [Module (ZeroHeckeAlgebra M K) V]
    [IsSimpleModule (ZeroHeckeAlgebra M K) V] :
    ∃! I : Set B, Nonempty (V ≃ₗ[ZeroHeckeAlgebra M K] SubsetModule M K I) := by
  classical have : Finite B := CoxeterSystem.finite_index cs
  let _ := Fintype.ofFinite B; let _ := Fintype.ofFinite (Set B)
  have hann : ∀ x ∈ commutatorIdeal M K, ∀ v : V, x • v = 0 := by
    rw [← jacobson_eq_commutatorIdeal cs K]
    have hle := IsSemisimpleModule.jacobson_le_annihilator (ZeroHeckeAlgebra M K) V
    exact fun j hj v ↦ Module.mem_annihilator.mp (hle hj) v
  set eLift : Set B → ZeroHeckeAlgebra M K := subsetIdempotentLift M K
  have he1 : (1 : ZeroHeckeAlgebra M K) - ∑ I : Set B, eLift I ∈ commutatorIdeal M K := by
    rw [mem_commutatorIdeal_iff_forall_subsetChar_eq_zero]; intro J
    simp [eLift, subsetChar_subsetIdempotentLift]
  have : Nontrivial V := IsSimpleModule.nontrivial (ZeroHeckeAlgebra M K) V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V); have hsum_v₀ : (∑ I : Set B, eLift I • v₀) = v₀ := by
    have h0 := hann _ he1 v₀; rwa [sub_smul, one_smul, Finset.sum_smul, sub_eq_zero, eq_comm] at h0
  obtain ⟨I, -, hIv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum_v₀ ▸ hv₀)
  set w₀ : V := eLift I • v₀; have hact (h : ZeroHeckeAlgebra M K) :
      h • w₀ = algebraMap K (ZeroHeckeAlgebra M K) (subsetChar M K I h) • w₀ := by
    rw [← sub_eq_zero, ← mul_smul, ← mul_smul, ← sub_smul]
    refine hann _ (mem_commutatorIdeal_iff_forall_subsetChar_eq_zero.mpr fun J ↦ ?_) v₀
    simp only [map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      eLift, subsetChar_subsetIdempotentLift]
    split_ifs with hJI <;> simp [hJI]
  let φ : SubsetModule M K I →ₗ[ZeroHeckeAlgebra M K] V :=
    { toFun := fun x ↦ algebraMap K (ZeroHeckeAlgebra M K) x.toScalar • w₀
      map_add' := fun x y ↦ by simp [map_add, add_smul]
      map_smul' := fun h x ↦ by
        simp only [SubsetModule.smul_toScalar, RingHom.id_apply]
        rw [mul_comm, map_mul, mul_smul, ← hact h, ← mul_smul, Algebra.commutes, mul_smul] }
  have hφ_bij : Function.Bijective φ := LinearMap.bijective_of_ne_zero fun h0 ↦ hIv₀ <| by
    have h1 := DFunLike.congr_fun h0 (SubsetModule.ofScalar 1)
    change algebraMap K (ZeroHeckeAlgebra M K) 1 • w₀ = 0 at h1; rwa [map_one, one_smul] at h1
  refine ⟨I, ⟨(LinearEquiv.ofBijective φ hφ_bij).symm⟩, fun J ⟨eJ⟩ ↦ ?_⟩
  exact ((nonempty_subsetModule_linearEquiv_iff K).mp
    ⟨(LinearEquiv.ofBijective φ hφ_bij).trans eJ⟩).symm

/-- Over `K` with `[Finite W]`, every simple `ZeroHeckeAlgebra M K`-module has `K`-finrank `1`. -/
theorem finrank_eq_one_of_isSimpleModule (cs : CoxeterSystem M W) [Finite W]
    (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Module (ZeroHeckeAlgebra M K) V]
    [IsScalarTower K (ZeroHeckeAlgebra M K) V] [IsSimpleModule (ZeroHeckeAlgebra M K) V] :
    Module.finrank K V = 1 := by
  obtain ⟨I, ⟨e⟩, -⟩ := existsUnique_subsetModule_linearEquiv cs K V
  let eK : V ≃ₗ[K] SubsetModule M K I :=
    { e with
      map_smul' := fun c v ↦ by
        change e (c • v) = c • e v
        rw [← algebraMap_smul (ZeroHeckeAlgebra M K) c v, e.map_smul, algebraMap_smul] }
  rw [eK.finrank_eq, finrank_subsetModule]
end SimpleModules
end ZeroHeckeAlgebra

end PaperLib
