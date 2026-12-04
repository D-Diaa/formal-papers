module

public import PaperLib.RingTheory.Localization.AmalgamatedAlgebra.Ideal
public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Radicals, Units, and Module Duplication Along an Ideal

Given a ring homomorphism `f : A →+* B` and a two-sided ideal `J : Ideal B`, this module first
establishes how radicals of lifted ideals and invertible elements behave in the amalgamated algebra
`PaperLib.RingHom.amalgamatedSubring f J` ($A \bowtie^f J$) and in D'Anna–Fontana's amalgamated
duplication `PaperLib.Ideal.amalgamatedDuplication I` ($R \bowtie I$), including the local-ring
unit criterion.

In the second part, following Bouba, Mahdou, and Tamekkante (2017/2018), we construct the
*duplication of a module along an ideal* `PaperLib.Ideal.moduleDuplicationSubmodule I M`
($M \bowtie I$), consisting of pairs `(m, m') ∈ M × M` with `m - m' ∈ I • ⊤`, equip it with its
canonical module structure over `PaperLib.Ideal.amalgamatedDuplication I` compatible with the base
`R`-action via `IsScalarTower`, and develop the lifted submodules
`PaperLib.Submodule.amalgamatedDuplication N I` ($N \bowtie I$) and
`PaperLib.Submodule.amalgamatedDuplicationSnd N I` ($\overline{N}$). We compute the full-module
colon ideal `(PaperLib.Submodule.amalgamatedDuplication N I).colon Set.univ`, prove the equivalence
`(PaperLib.Submodule.amalgamatedDuplication N I).IsPrime ↔ N.IsPrime`, classify all submodules
containing `PaperLib.Submodule.amalgamatedDuplication (⊥ : Submodule R M) I` ($\{0\} \times IM$)
together with all prime submodules containing `PaperLib.Submodule.amalgamatedDuplication N I`, and
provide concrete prime and non-prime benchmark witnesses over `ℤ`.

## Main definitions

- `PaperLib.Ideal.diagAmalgamatedDuplication`: diagonal ring homomorphism
  `R →+* PaperLib.Ideal.amalgamatedDuplication I`.
- `PaperLib.Ideal.instSMulAmalgamatedDuplication`,
  `PaperLib.Ideal.instAlgebraAmalgamatedDuplication`,
  `PaperLib.Ideal.moduleDuplicationSubmodule`, `PaperLib.Ideal.mkModuleDuplication`,
  `PaperLib.Ideal.diagModuleDuplication`, `PaperLib.Ideal.instSMulModuleDuplicationSubmodule`,
  `PaperLib.Ideal.instModuleModuleDuplicationSubmodule`,
  `PaperLib.Ideal.instIsScalarTowerModuleDuplicationSubmodule`: the module duplication $M \bowtie I$
  and its compatible $(R \bowtie I)$-module and `IsScalarTower` structures.
- `PaperLib.Submodule.amalgamatedDuplication`, `PaperLib.Submodule.amalgamatedDuplicationSnd`,
  `PaperLib.Submodule.comapDiagModuleDuplication`: lifted submodules $N \bowtie I$ and
  $\overline{N}$, and diagonal contraction.
- `PaperLib.Ideal.threeOneModuleDuplicationIntTwoSpan`: off-diagonal element `(3, 1)` in
  $\mathbb{Z} \bowtie 2\mathbb{Z}$.

## Main results

- `PaperLib.Ideal.radical_amalgamatedFst`, `PaperLib.Ideal.radical_amalgamatedSnd`: compatibility
  of `Ideal.radical` with the lifted ideals $I \bowtie^f J$ and $\overline{K}^f$.
- `PaperLib.RingHom.isUnit_amalgamatedSubring_iff`, `PaperLib.RingHom.isUnit_amalgamatedDiag_iff`,
  `PaperLib.Ideal.isUnit_diagAmalgamatedDuplication_iff`,
  `PaperLib.Ideal.isUnit_amalgamatedDuplication_iff`,
  `PaperLib.Ideal.isUnit_amalgamatedDuplication_iff_fst`: characterizations of units in
  $A \bowtie^f J$, along the diagonal embedding, in $R \bowtie I$, and over a local ring.
- `PaperLib.Ideal.diagAmalgamatedDuplication_smul_moduleDuplication`,
  `PaperLib.Submodule.amalgamatedDuplication_le_iff`,
  `PaperLib.Submodule.amalgamatedDuplication_injective`,
  `PaperLib.Submodule.iInf_amalgamatedDuplication`: compatibility, order reflection, injectivity,
  and arbitrary intersections for lifted submodules.
- `PaperLib.Submodule.colon_univ_amalgamatedDuplication`,
  `PaperLib.Submodule.eq_amalgamatedDuplication_of_bot_le`,
  `PaperLib.Submodule.bot_amalgamatedDuplication_le_iff`,
  `PaperLib.Submodule.isPrime_amalgamatedDuplication_iff`,
  `PaperLib.Submodule.isPrime_and_amalgamatedDuplication_le_iff`: full-module colon ideal formula,
  classification of submodules above $\{0\} \bowtie I$, primality equivalence, and classification
  of prime submodules above $N \bowtie I$.
- `PaperLib.Submodule.threeOne_mem_span_three_amalgamatedDuplication_intTwoSpan`,
  `PaperLib.Submodule.isPrime_span_three_amalgamatedDuplication_intTwoSpan`,
  `PaperLib.Submodule.not_isPrime_span_six_amalgamatedDuplication_intTwoSpan`: concrete
  off-diagonal, prime, and non-prime benchmark witnesses in $\mathbb{Z} \bowtie 2\mathbb{Z}$.

## References

- El Mehdi Bouba, Najib Mahdou, and Mohammed Tamekkante, *Duplication of a module along an ideal*,
  Acta Mathematica Academiae Scientiarum Hungaricae (2017), DOI `10.1007/s10474-017-0775-6`.
- Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009, pp. 155–172,
  DOI `10.1515/9783110213188.155`.
-/

public section

namespace PaperLib

namespace Ideal

section Radicals

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The radical of the lifted ideal `amalgamatedFst I f J` ($I \bowtie^f J$) in
`PaperLib.RingHom.amalgamatedSubring f J` equals `amalgamatedFst I.radical f J`
($\sqrt{I} \bowtie^f J$). -/
@[simp]
theorem radical_amalgamatedFst (I : _root_.Ideal A) (f : A →+* B) (J : _root_.Ideal B) :
    (amalgamatedFst I f J).radical = amalgamatedFst I.radical f J := by
  rw [amalgamatedFst_def, amalgamatedFst_def, _root_.Ideal.comap_radical]

/-- The radical of the codomain-lifted ideal `amalgamatedSnd f J K` ($\overline{K}^f$) in
`PaperLib.RingHom.amalgamatedSubring f J` equals `amalgamatedSnd f J K.radical`
($\overline{\sqrt{K}}^f$). -/
@[simp]
theorem radical_amalgamatedSnd (f : A →+* B) (J : _root_.Ideal B)
    (K : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)) :
    (amalgamatedSnd f J K).radical = amalgamatedSnd f J K.radical := by
  rw [amalgamatedSnd_def, amalgamatedSnd_def, _root_.Ideal.comap_radical]

end Radicals

end Ideal

namespace RingHom

section Units

variable {A B : Type*} [Ring A] [Ring B] {f : A →+* B} {J : _root_.Ideal B} [J.IsTwoSided]

/-- An element `x` of `amalgamatedSubring f J` ($A \bowtie^f J$) is a unit if and only if its first
projection `amalgamatedFst f J x` is a unit in `A` and its second projection `amalgamatedSnd f J x`
is a unit in `amalgamatedCodomain f J` ($f(A) + J$). -/
theorem isUnit_amalgamatedSubring_iff {x : amalgamatedSubring f J} :
    IsUnit x ↔ IsUnit (amalgamatedFst f J x) ∧ IsUnit (amalgamatedSnd f J x) := by
  refine ⟨fun hx ↦ ⟨hx.map (amalgamatedFst f J), hx.map (amalgamatedSnd f J)⟩, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  let a : A := (x : A × B).1
  let y : B := (x : A × B).2
  let b : A := (u⁻¹ : Units A)
  let c : B := ((v⁻¹ : Units (amalgamatedCodomain f J)) : amalgamatedCodomain f J)
  have hua : (u : A) = a := hu
  have hvy : ((v : amalgamatedCodomain f J) : B) = y := by
    simpa only [coe_amalgamatedSnd] using congrArg Subtype.val hv
  have hab : a * b = 1 := by
    rw [← hua]
    exact Units.mul_inv u
  have hba : b * a = 1 := by
    rw [← hua]
    exact Units.inv_mul u
  have hyc : y * c = 1 := by
    rw [← hvy]
    exact congrArg Subtype.val (Units.mul_inv v)
  have hcy : c * y = 1 := by
    rw [← hvy]
    exact congrArg Subtype.val (Units.inv_mul v)
  have hx_mem : y - f a ∈ J := mem_amalgamatedSubring_iff_sub.mp x.2
  have hcf_mem : c - f b ∈ J := by
    have hmem : c * (-(y - f a) * f b) ∈ J :=
      J.mul_mem_left c (J.mul_mem_right (f b) (J.neg_mem hx_mem))
    have hid : c * (-(y - f a) * f b) = c - f b := by
      have hfab : f a * f b = 1 := by rw [← map_mul, hab, map_one]
      calc
        c * (-(y - f a) * f b) = c * ((f a - y) * f b) := by
          congr 2
          abel
        _ = c * (f a * f b - y * f b) := by rw [sub_mul]
        _ = c * (1 - y * f b) := by rw [hfab]
        _ = c * 1 - c * (y * f b) := by rw [mul_sub]
        _ = c - (c * y) * f b := by rw [mul_one, mul_assoc]
        _ = c - f b := by rw [hcy, one_mul]
    rwa [hid] at hmem
  let xInv : amalgamatedSubring f J := ⟨(b, c), mem_amalgamatedSubring_iff_sub.mpr hcf_mem⟩
  exact ⟨⟨x, xInv, Subtype.ext (Prod.ext hab hyc), Subtype.ext (Prod.ext hba hcy)⟩, rfl⟩

/-- The diagonal image `amalgamatedDiag f J a` is a unit in `amalgamatedSubring f J` if and only if
`a` is a unit in `A`. -/
@[simp]
theorem isUnit_amalgamatedDiag_iff {a : A} :
    IsUnit (amalgamatedDiag f J a) ↔ IsUnit a :=
  ⟨fun h ↦ amalgamatedFst_amalgamatedDiag f J a ▸ h.map (amalgamatedFst f J),
    fun h ↦ h.map (amalgamatedDiag f J)⟩

end Units

end RingHom

namespace Ideal

section DuplicationUnits

/-- Over a ring `R` and a two-sided ideal `I`, the diagonal ring homomorphism
`R →+* amalgamatedDuplication I` sending `r ↦ (r, r)`. -/
@[expose] def diagAmalgamatedDuplication {R : Type*} [Ring R] (I : _root_.Ideal R) [I.IsTwoSided] :
    R →+* amalgamatedDuplication I :=
  PaperLib.RingHom.amalgamatedDiag (_root_.RingHom.id R) I

/-- Definitional unfolding of `PaperLib.Ideal.diagAmalgamatedDuplication`. -/
theorem diagAmalgamatedDuplication_def {R : Type*} [Ring R] (I : _root_.Ideal R) [I.IsTwoSided] :
    diagAmalgamatedDuplication I = PaperLib.RingHom.amalgamatedDiag (_root_.RingHom.id R) I :=
  rfl

/-- Coercing `diagAmalgamatedDuplication I r` to `R × R` yields `(r, r)`. -/
@[simp, grind =]
theorem coe_diagAmalgamatedDuplication {R : Type*} [Ring R] (I : _root_.Ideal R) [I.IsTwoSided]
    (r : R) :
    ((diagAmalgamatedDuplication I r : amalgamatedDuplication I) : R × R) = (r, r) :=
  rfl

/-- `diagAmalgamatedDuplication I r` is a unit in `amalgamatedDuplication I` if and only if `r` is
a unit in `R`. -/
@[simp]
theorem isUnit_diagAmalgamatedDuplication_iff {R : Type*} [Ring R] {I : _root_.Ideal R}
    [I.IsTwoSided] {r : R} :
    IsUnit (diagAmalgamatedDuplication I r) ↔ IsUnit r :=
  PaperLib.RingHom.isUnit_amalgamatedDiag_iff (f := _root_.RingHom.id R) (J := I)

/-- An element `x` of D'Anna–Fontana's amalgamated duplication `amalgamatedDuplication I`
($R \bowtie I$) is a unit if and only if both coordinates `(x : R × R).1` and `(x : R × R).2` are
units in `R`. -/
theorem isUnit_amalgamatedDuplication_iff {R : Type*} [Ring R] {I : _root_.Ideal R}
    [I.IsTwoSided] {x : amalgamatedDuplication I} :
    IsUnit x ↔ IsUnit (x : R × R).1 ∧ IsUnit (x : R × R).2 := by
  let x' : PaperLib.RingHom.amalgamatedSubring (_root_.RingHom.id R) I := x
  have hx : IsUnit x ↔ IsUnit x' := Iff.rfl
  rw [hx, PaperLib.RingHom.isUnit_amalgamatedSubring_iff, PaperLib.RingHom.amalgamatedFst_apply]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Subring.coe_subtype, PaperLib.RingHom.coe_amalgamatedSnd] using
      h.map (PaperLib.RingHom.amalgamatedCodomain (_root_.RingHom.id R) I).subtype
  · have hz :
        PaperLib.RingHom.amalgamatedCodomainRestrict (_root_.RingHom.id R) I (x' : R × R).2 =
          PaperLib.RingHom.amalgamatedSnd (_root_.RingHom.id R) I x' :=
      Subtype.ext rfl
    exact hz ▸ h.map (PaperLib.RingHom.amalgamatedCodomainRestrict (_root_.RingHom.id R) I)

/-- Over a commutative local ring `R`, for any proper ideal `I ≠ ⊤`, an element `x` of
`amalgamatedDuplication I` ($R \bowtie I$) is a unit if and only if its first coordinate
`(x : R × R).1` is a unit in `R`. -/
theorem isUnit_amalgamatedDuplication_iff_fst {R : Type*} [CommRing R] [IsLocalRing R]
    {I : _root_.Ideal R} (hI : I ≠ ⊤) {x : amalgamatedDuplication I} :
    IsUnit x ↔ IsUnit (x : R × R).1 := by
  rw [isUnit_amalgamatedDuplication_iff]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
  obtain ⟨i, hi, hx2⟩ := mem_amalgamatedDuplication_iff.mp x.2
  rw [← IsLocalRing.notMem_maximalIdeal] at h1 ⊢
  intro hsum
  apply h1
  have hi_max : i ∈ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI hi
  have hsub := (IsLocalRing.maximalIdeal R).sub_mem hsum hi_max
  rwa [hx2, add_sub_cancel_right] at hsub

end DuplicationUnits

section ModuleDuplication

variable {R : Type*} [CommRing R]

/-- Base-ring scalar multiplication of `R` on `amalgamatedDuplication I` ($R \bowtie I$), acting
coordinatewise on `R × R`. -/
instance instSMulAmalgamatedDuplication (I : _root_.Ideal R) :
    SMul R (amalgamatedDuplication I) where
  smul r x := ⟨r • (x : R × R), by
    obtain ⟨i, hi, hx⟩ := mem_amalgamatedDuplication_iff.mp x.2
    exact mem_amalgamatedDuplication_iff.mpr ⟨r • i, I.smul_mem r hi, by simp [hx, mul_add]⟩⟩

/-- Coercing `r • x` in `amalgamatedDuplication I` to `R × R` yields `r • (x : R × R)`. -/
@[simp, grind =]
theorem coe_smul_amalgamatedDuplication (I : _root_.Ideal R) (r : R)
    (x : amalgamatedDuplication I) :
    ((r • x : amalgamatedDuplication I) : R × R) = r • (x : R × R) :=
  rfl

/-- Canonical `R`-algebra structure on `amalgamatedDuplication I` ($R \bowtie I$) given by the
diagonal embedding `diagAmalgamatedDuplication I : r ↦ (r, r)`. -/
instance instAlgebraAmalgamatedDuplication (I : _root_.Ideal R) :
    Algebra R (amalgamatedDuplication I) where
  algebraMap := diagAmalgamatedDuplication I
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := Subtype.ext (Prod.ext (smul_eq_mul _ _) (smul_eq_mul _ _))

/-- The structure map `algebraMap R (amalgamatedDuplication I)` coincides with
`diagAmalgamatedDuplication I`. -/
theorem algebraMap_amalgamatedDuplication_eq (I : _root_.Ideal R) :
    algebraMap R (amalgamatedDuplication I) = diagAmalgamatedDuplication I :=
  rfl

/-- Coercing `algebraMap R (amalgamatedDuplication I) r` to `R × R` yields `(r, r)`. -/
theorem coe_algebraMap_amalgamatedDuplication (I : _root_.Ideal R) (r : R) :
    ((algebraMap R (amalgamatedDuplication I) r : amalgamatedDuplication I) : R × R) = (r, r) :=
  rfl

/-- Bouba–Mahdou–Tamekkante's duplication $M \bowtie I$ of an `R`-module `M` along an ideal
`I : Ideal R`, realized as the `R`-submodule `{p : M × M | p.1 - p.2 ∈ I • (⊤ : Submodule R M)}`
of `M × M`. -/
@[expose] def moduleDuplicationSubmodule (I : _root_.Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] :
    _root_.Submodule R (M × M) where
  carrier := {p : M × M | p.1 - p.2 ∈ I • (⊤ : _root_.Submodule R M)}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change (p.1 + q.1) - (p.2 + q.2) ∈ I • (⊤ : _root_.Submodule R M)
    rw [add_sub_add_comm]
    exact (I • (⊤ : _root_.Submodule R M)).add_mem hp hq
  smul_mem' r p hp := by
    change r • p.1 - r • p.2 ∈ I • (⊤ : _root_.Submodule R M)
    rw [← smul_sub]
    exact (I • (⊤ : _root_.Submodule R M)).smul_mem r hp

/-- Carrier characterization of `PaperLib.Ideal.moduleDuplicationSubmodule`. -/
theorem moduleDuplicationSubmodule_def (I : _root_.Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] :
    (moduleDuplicationSubmodule I M : Set (M × M)) =
      {p : M × M | p.1 - p.2 ∈ I • (⊤ : _root_.Submodule R M)} :=
  rfl

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A pair `p : M × M` belongs to `moduleDuplicationSubmodule I M` if and only if
`p.1 - p.2 ∈ I • (⊤ : Submodule R M)`. -/
@[simp, grind =]
theorem mem_moduleDuplicationSubmodule_iff {I : _root_.Ideal R} {p : M × M} :
    p ∈ moduleDuplicationSubmodule I M ↔ p.1 - p.2 ∈ I • (⊤ : _root_.Submodule R M) :=
  Iff.rfl

/-- Constructor for elements `(m, m')` of `moduleDuplicationSubmodule I M` from
`h : m - m' ∈ I • (⊤ : Submodule R M)`. -/
@[expose] def mkModuleDuplication (I : _root_.Ideal R) (m m' : M)
    (h : m - m' ∈ I • (⊤ : _root_.Submodule R M)) : moduleDuplicationSubmodule I M :=
  ⟨(m, m'), h⟩

/-- Definitional unfolding of `PaperLib.Ideal.mkModuleDuplication`. -/
theorem mkModuleDuplication_def (I : _root_.Ideal R) (m m' : M)
    (h : m - m' ∈ I • (⊤ : _root_.Submodule R M)) :
    mkModuleDuplication I m m' h = ⟨(m, m'), h⟩ :=
  rfl

/-- Coercing `mkModuleDuplication I m m' h` to `M × M` yields `(m, m')`. -/
@[simp, grind =]
theorem coe_mkModuleDuplication (I : _root_.Ideal R) (m m' : M)
    (h : m - m' ∈ I • (⊤ : _root_.Submodule R M)) :
    (mkModuleDuplication I m m' h : M × M) = (m, m') :=
  rfl

/-- Diagonal constructor sending `m : M` to `(m, m)` in `moduleDuplicationSubmodule I M`. -/
@[expose] def diagModuleDuplication (I : _root_.Ideal R) (m : M) :
    moduleDuplicationSubmodule I M :=
  ⟨(m, m), by simp⟩

/-- Definitional unfolding of `PaperLib.Ideal.diagModuleDuplication`. -/
theorem diagModuleDuplication_def (I : _root_.Ideal R) (m : M) :
    diagModuleDuplication I m = ⟨(m, m), by simp⟩ :=
  rfl

/-- Coercing `diagModuleDuplication I m` to `M × M` yields `(m, m)`. -/
@[simp, grind =]
theorem coe_diagModuleDuplication (I : _root_.Ideal R) (m : M) :
    (diagModuleDuplication I m : M × M) = (m, m) :=
  rfl

/-- `diagModuleDuplication I 0` is `0`. -/
@[simp, grind =]
theorem diagModuleDuplication_zero (I : _root_.Ideal R) :
    diagModuleDuplication I (0 : M) = 0 :=
  rfl

/-- `diagModuleDuplication I` preserves addition. -/
@[simp, grind =]
theorem diagModuleDuplication_add (I : _root_.Ideal R) (m₁ m₂ : M) :
    diagModuleDuplication I (m₁ + m₂) =
      diagModuleDuplication I m₁ + diagModuleDuplication I m₂ :=
  rfl

/-- `diagModuleDuplication I` preserves `R`-scalar multiplication. -/
@[simp, grind =]
theorem diagModuleDuplication_smul (I : _root_.Ideal R) (r : R) (m : M) :
    diagModuleDuplication I (r • m) = r • diagModuleDuplication I m :=
  rfl

/-- The diagonal embedding `diagModuleDuplication I : M → moduleDuplicationSubmodule I M` is
injective. -/
theorem diagModuleDuplication_injective (I : _root_.Ideal R) :
    Function.Injective (diagModuleDuplication I : M → moduleDuplicationSubmodule I M) :=
  fun _ _ h ↦ congrArg (fun y : moduleDuplicationSubmodule I M ↦ (y : M × M).1) h

/-- Whenever `M` is nontrivial, the module duplication `moduleDuplicationSubmodule I M` is
nontrivial. -/
instance instNontrivialModuleDuplicationSubmodule (I : _root_.Ideal R) [Nontrivial M] :
    Nontrivial (moduleDuplicationSubmodule I M) :=
  (diagModuleDuplication_injective (M := M) I).nontrivial

/-- Coordinatewise scalar action of `amalgamatedDuplication I` ($R \bowtie I$) on
`moduleDuplicationSubmodule I M` ($M \bowtie I$). -/
instance instSMulModuleDuplicationSubmodule (I : _root_.Ideal R) :
    SMul (amalgamatedDuplication I) (moduleDuplicationSubmodule I M) where
  smul x y := ⟨((x : R × R).1 • (y : M × M).1, (x : R × R).2 • (y : M × M).2), by
    obtain ⟨i, hi, hx⟩ := mem_amalgamatedDuplication_iff.mp x.2
    change (x : R × R).1 • (y : M × M).1 - (x : R × R).2 • (y : M × M).2 ∈
      I • (⊤ : _root_.Submodule R M)
    have hsplit :
        (x : R × R).1 • (y : M × M).1 - (x : R × R).2 • (y : M × M).2 =
          (x : R × R).1 • ((y : M × M).1 - (y : M × M).2) - i • (y : M × M).2 := by
      rw [hx, add_smul, smul_sub]
      abel
    rw [hsplit]
    exact (I • (⊤ : _root_.Submodule R M)).sub_mem
      ((I • (⊤ : _root_.Submodule R M)).smul_mem (x : R × R).1 y.2)
      (_root_.Submodule.smul_mem_smul hi _root_.Submodule.mem_top)⟩

/-- Coercing `x • y` in `moduleDuplicationSubmodule I M` to `M × M` yields
`((x : R × R).1 • (y : M × M).1, (x : R × R).2 • (y : M × M).2)`. -/
@[simp, grind =]
theorem coe_smul_moduleDuplicationSubmodule (I : _root_.Ideal R) (x : amalgamatedDuplication I)
    (y : moduleDuplicationSubmodule I M) :
    ((x • y : moduleDuplicationSubmodule I M) : M × M) =
      ((x : R × R).1 • (y : M × M).1, (x : R × R).2 • (y : M × M).2) :=
  rfl

/-- Canonical `amalgamatedDuplication I`-module structure on `moduleDuplicationSubmodule I M`
($M \bowtie I$). -/
instance instModuleModuleDuplicationSubmodule (I : _root_.Ideal R) :
    Module (amalgamatedDuplication I) (moduleDuplicationSubmodule I M) where
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))
  smul_zero _ := Subtype.ext (Prod.ext (smul_zero _) (smul_zero _))
  smul_add _ _ _ := Subtype.ext (Prod.ext (smul_add _ _ _) (smul_add _ _ _))
  add_smul _ _ _ := Subtype.ext (Prod.ext (add_smul _ _ _) (add_smul _ _ _))
  zero_smul _ := Subtype.ext (Prod.ext (zero_smul _ _) (zero_smul _ _))

/-- Scalar-tower compatibility between the base `R`-module structure on
`moduleDuplicationSubmodule I M` and its `amalgamatedDuplication I`-module structure. -/
instance instIsScalarTowerModuleDuplicationSubmodule (I : _root_.Ideal R) :
    IsScalarTower R (amalgamatedDuplication I) (moduleDuplicationSubmodule I M) where
  smul_assoc r _ _ := Subtype.ext (Prod.ext (mul_smul r _ _) (mul_smul r _ _))

/-- Acting on `y : moduleDuplicationSubmodule I M` via the diagonal ring element
`diagAmalgamatedDuplication I r` agrees with the base `R`-action `r • y`. -/
@[simp, grind =]
theorem diagAmalgamatedDuplication_smul_moduleDuplication (I : _root_.Ideal R) (r : R)
    (y : moduleDuplicationSubmodule I M) :
    diagAmalgamatedDuplication I r • y = r • y :=
  algebraMap_smul (amalgamatedDuplication I) r y

end ModuleDuplication

end Ideal

namespace Submodule

section ModuleDuplicationSubmodules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The first-coordinate lifted submodule $N \bowtie I$ of
`PaperLib.Ideal.moduleDuplicationSubmodule I M` over `PaperLib.Ideal.amalgamatedDuplication I`,
consisting of pairs `(n, m) ∈ M ⋈ I` with `n ∈ N`. -/
@[expose] def amalgamatedDuplication (N : _root_.Submodule R M) (I : _root_.Ideal R) :
    _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M) where
  carrier := {y : PaperLib.Ideal.moduleDuplicationSubmodule I M | (y : M × M).1 ∈ N}
  zero_mem' := N.zero_mem
  add_mem' hy₁ hy₂ := N.add_mem hy₁ hy₂
  smul_mem' x _ hy := N.smul_mem (x : R × R).1 hy

/-- Carrier characterization of `PaperLib.Submodule.amalgamatedDuplication`. -/
theorem amalgamatedDuplication_def (N : _root_.Submodule R M) (I : _root_.Ideal R) :
    (amalgamatedDuplication N I : Set (PaperLib.Ideal.moduleDuplicationSubmodule I M)) =
      {y : PaperLib.Ideal.moduleDuplicationSubmodule I M | (y : M × M).1 ∈ N} :=
  rfl

/-- An element `y : PaperLib.Ideal.moduleDuplicationSubmodule I M` belongs to
`amalgamatedDuplication N I` if and only if its first coordinate `(y : M × M).1` belongs to `N`. -/
@[simp, grind =]
theorem mem_amalgamatedDuplication_iff {N : _root_.Submodule R M} {I : _root_.Ideal R}
    {y : PaperLib.Ideal.moduleDuplicationSubmodule I M} :
    y ∈ amalgamatedDuplication N I ↔ (y : M × M).1 ∈ N :=
  Iff.rfl

/-- `PaperLib.Submodule.amalgamatedDuplication` is monotone in `N`. -/
@[gcongr, mono]
theorem amalgamatedDuplication_mono {N₁ N₂ : _root_.Submodule R M} (h : N₁ ≤ N₂)
    (I : _root_.Ideal R) :
    amalgamatedDuplication N₁ I ≤ amalgamatedDuplication N₂ I :=
  fun _ hy ↦ h hy

/-- `amalgamatedDuplication N₁ I ≤ amalgamatedDuplication N₂ I` holds if and only if `N₁ ≤ N₂`. -/
@[simp]
theorem amalgamatedDuplication_le_iff {N₁ N₂ : _root_.Submodule R M} {I : _root_.Ideal R} :
    amalgamatedDuplication N₁ I ≤ amalgamatedDuplication N₂ I ↔ N₁ ≤ N₂ :=
  ⟨fun h m hm ↦ h (show PaperLib.Ideal.diagModuleDuplication I m ∈ amalgamatedDuplication N₁ I from
      hm),
    fun h ↦ amalgamatedDuplication_mono h I⟩

/-- Lifting `R`-submodules of `M` via `N ↦ amalgamatedDuplication N I` is injective. -/
theorem amalgamatedDuplication_injective (I : _root_.Ideal R) :
    Function.Injective (fun N : _root_.Submodule R M ↦ amalgamatedDuplication N I) :=
  fun _ _ h ↦ le_antisymm (amalgamatedDuplication_le_iff.mp h.le)
    (amalgamatedDuplication_le_iff.mp h.ge)

/-- `amalgamatedDuplication N₁ I = amalgamatedDuplication N₂ I` if and only if `N₁ = N₂`. -/
@[simp]
theorem amalgamatedDuplication_inj {N₁ N₂ : _root_.Submodule R M} {I : _root_.Ideal R} :
    amalgamatedDuplication N₁ I = amalgamatedDuplication N₂ I ↔ N₁ = N₂ :=
  (amalgamatedDuplication_injective I).eq_iff

/-- The lifted submodule `amalgamatedDuplication N I` equals `⊤` if and only if `N = ⊤`. -/
@[simp]
theorem amalgamatedDuplication_eq_top_iff {N : _root_.Submodule R M} {I : _root_.Ideal R} :
    amalgamatedDuplication N I = ⊤ ↔ N = ⊤ := by
  refine ⟨fun h ↦ _root_.Submodule.eq_top_iff'.mpr fun m ↦ ?_, fun h ↦ by ext; simp [h]⟩
  have hmem : PaperLib.Ideal.diagModuleDuplication I m ∈ amalgamatedDuplication N I :=
    h.symm ▸ _root_.Submodule.mem_top
  exact hmem

/-- `PaperLib.Submodule.amalgamatedDuplication` commutes with arbitrary indexed infima. -/
@[simp]
theorem iInf_amalgamatedDuplication {ι : Sort*} (N : ι → _root_.Submodule R M)
    (I : _root_.Ideal R) :
    (⨅ i, amalgamatedDuplication (N i) I) = amalgamatedDuplication (⨅ i, N i) I := by
  ext y
  simp

/-- The second-coordinate lifted submodule $\overline{N}$ of
`PaperLib.Ideal.moduleDuplicationSubmodule I M` over `PaperLib.Ideal.amalgamatedDuplication I`,
consisting of pairs `(m, n) ∈ M ⋈ I` with `n ∈ N`. -/
@[expose] def amalgamatedDuplicationSnd (N : _root_.Submodule R M) (I : _root_.Ideal R) :
    _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M) where
  carrier := {y : PaperLib.Ideal.moduleDuplicationSubmodule I M | (y : M × M).2 ∈ N}
  zero_mem' := N.zero_mem
  add_mem' hy₁ hy₂ := N.add_mem hy₁ hy₂
  smul_mem' x _ hy := N.smul_mem (x : R × R).2 hy

/-- Carrier characterization of `PaperLib.Submodule.amalgamatedDuplicationSnd`. -/
theorem amalgamatedDuplicationSnd_def (N : _root_.Submodule R M) (I : _root_.Ideal R) :
    (amalgamatedDuplicationSnd N I : Set (PaperLib.Ideal.moduleDuplicationSubmodule I M)) =
      {y : PaperLib.Ideal.moduleDuplicationSubmodule I M | (y : M × M).2 ∈ N} :=
  rfl

/-- An element `y : PaperLib.Ideal.moduleDuplicationSubmodule I M` belongs to
`amalgamatedDuplicationSnd N I` if and only if its second coordinate `(y : M × M).2` belongs to
`N`. -/
@[simp, grind =]
theorem mem_amalgamatedDuplicationSnd_iff {N : _root_.Submodule R M} {I : _root_.Ideal R}
    {y : PaperLib.Ideal.moduleDuplicationSubmodule I M} :
    y ∈ amalgamatedDuplicationSnd N I ↔ (y : M × M).2 ∈ N :=
  Iff.rfl

/-- `PaperLib.Submodule.amalgamatedDuplicationSnd` is monotone in `N`. -/
@[gcongr, mono]
theorem amalgamatedDuplicationSnd_mono {N₁ N₂ : _root_.Submodule R M} (h : N₁ ≤ N₂)
    (I : _root_.Ideal R) :
    amalgamatedDuplicationSnd N₁ I ≤ amalgamatedDuplicationSnd N₂ I :=
  fun _ hy ↦ h hy

/-- The second-coordinate lifted submodule `amalgamatedDuplicationSnd N I` equals `⊤` if and only
if `N = ⊤`. -/
@[simp]
theorem amalgamatedDuplicationSnd_eq_top_iff {N : _root_.Submodule R M} {I : _root_.Ideal R} :
    amalgamatedDuplicationSnd N I = ⊤ ↔ N = ⊤ := by
  refine ⟨fun h ↦ _root_.Submodule.eq_top_iff'.mpr fun m ↦ ?_, fun h ↦ by ext; simp [h]⟩
  have hmem : PaperLib.Ideal.diagModuleDuplication I m ∈ amalgamatedDuplicationSnd N I :=
    h.symm ▸ _root_.Submodule.mem_top
  exact hmem

/-- An element `x : PaperLib.Ideal.amalgamatedDuplication I` belongs to the colon ideal
`(amalgamatedDuplication N I).colon Set.univ` if and only if
`(x : R × R).1 ∈ N.colon Set.univ`. -/
theorem mem_colon_univ_amalgamatedDuplication_iff {N : _root_.Submodule R M} {I : _root_.Ideal R}
    {x : PaperLib.Ideal.amalgamatedDuplication I} :
    x ∈ (amalgamatedDuplication N I).colon Set.univ ↔ (x : R × R).1 ∈ N.colon Set.univ := by
  simp only [_root_.Submodule.mem_colon_univ_iff, mem_amalgamatedDuplication_iff,
    PaperLib.Ideal.coe_smul_moduleDuplicationSubmodule]
  exact ⟨fun h m ↦ h (PaperLib.Ideal.diagModuleDuplication I m), fun h y ↦ h (y : M × M).1⟩

/-- Full-module colon ideal identity for module duplications:
$(N \bowtie I :_{R \bowtie I} M \bowtie I) = (N :_R M) \bowtie I$. -/
@[simp]
theorem colon_univ_amalgamatedDuplication (N : _root_.Submodule R M) (I : _root_.Ideal R) :
    (amalgamatedDuplication N I).colon Set.univ =
      PaperLib.Ideal.amalgamatedFst (N.colon Set.univ) (_root_.RingHom.id R) I :=
  SetLike.ext fun _ ↦ mem_colon_univ_amalgamatedDuplication_iff

/-- The lifted submodule `amalgamatedDuplication N I` ($N \bowtie I$) is prime in
`PaperLib.Ideal.moduleDuplicationSubmodule I M` ($M \bowtie I$) if and only if `N` is a prime
submodule of `M`. -/
@[simp]
theorem isPrime_amalgamatedDuplication_iff {N : _root_.Submodule R M} {I : _root_.Ideal R} :
    (amalgamatedDuplication N I).IsPrime ↔ N.IsPrime := by
  rw [_root_.Submodule.isPrime_iff, _root_.Submodule.isPrime_iff]
  refine and_congr amalgamatedDuplication_eq_top_iff.not ⟨fun h r m hrm ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hsmul :
        PaperLib.Ideal.diagAmalgamatedDuplication I r • PaperLib.Ideal.diagModuleDuplication I m ∈
          amalgamatedDuplication N I := hrm
    rcases h hsmul with hm | hr
    · exact Or.inl hm
    · exact Or.inr (mem_colon_univ_amalgamatedDuplication_iff.mp hr)
  · rcases h hxy with hy | hx
    · exact Or.inl hy
    · exact Or.inr (mem_colon_univ_amalgamatedDuplication_iff.mpr hx)

/-- Diagonal contraction `{m : M | PaperLib.Ideal.diagModuleDuplication I m ∈ L}` of an
`PaperLib.Ideal.amalgamatedDuplication I`-submodule `L` of
`PaperLib.Ideal.moduleDuplicationSubmodule I M` as an `R`-submodule of `M`. -/
@[expose] def comapDiagModuleDuplication {I : _root_.Ideal R}
    (L : _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M)) : _root_.Submodule R M where
  carrier := {m : M | PaperLib.Ideal.diagModuleDuplication I m ∈ L}
  zero_mem' := by simp
  add_mem' hm₁ hm₂ := by simpa using L.add_mem hm₁ hm₂
  smul_mem' r m hm := by
    change PaperLib.Ideal.diagModuleDuplication I (r • m) ∈ L
    rw [PaperLib.Ideal.diagModuleDuplication_smul,
      ← PaperLib.Ideal.diagAmalgamatedDuplication_smul_moduleDuplication]
    exact L.smul_mem (PaperLib.Ideal.diagAmalgamatedDuplication I r) hm

/-- Carrier characterization of `PaperLib.Submodule.comapDiagModuleDuplication`. -/
theorem comapDiagModuleDuplication_def {I : _root_.Ideal R}
    (L : _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M)) :
    (comapDiagModuleDuplication L : Set M) =
      {m : M | PaperLib.Ideal.diagModuleDuplication I m ∈ L} :=
  rfl

/-- An element `m : M` belongs to `comapDiagModuleDuplication L` if and only if
`PaperLib.Ideal.diagModuleDuplication I m ∈ L`. -/
@[simp, grind =]
theorem mem_comapDiagModuleDuplication_iff {I : _root_.Ideal R}
    {L : _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M)} {m : M} :
    m ∈ comapDiagModuleDuplication L ↔ PaperLib.Ideal.diagModuleDuplication I m ∈ L :=
  Iff.rfl

/-- Contracting `amalgamatedDuplication N I` along `PaperLib.Ideal.diagModuleDuplication I`
recovers `N`. -/
@[simp]
theorem comapDiagModuleDuplication_amalgamatedDuplication (N : _root_.Submodule R M)
    (I : _root_.Ideal R) :
    comapDiagModuleDuplication (amalgamatedDuplication N I) = N := by
  ext m
  simp

/-- Every submodule `L` of `PaperLib.Ideal.moduleDuplicationSubmodule I M` containing
`amalgamatedDuplication (⊥ : Submodule R M) I` ($\{0\} \times IM$) is lifted from its diagonal
contraction `comapDiagModuleDuplication L`. -/
theorem eq_amalgamatedDuplication_of_bot_le {I : _root_.Ideal R}
    {L : _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M)}
    (hL : amalgamatedDuplication (⊥ : _root_.Submodule R M) I ≤ L) :
    L = amalgamatedDuplication (comapDiagModuleDuplication L) I := by
  ext y
  have hd_bot :
      y - PaperLib.Ideal.diagModuleDuplication I (y : M × M).1 ∈
        amalgamatedDuplication (⊥ : _root_.Submodule R M) I := by
    simp
  have hd : y - PaperLib.Ideal.diagModuleDuplication I (y : M × M).1 ∈ L := hL hd_bot
  simp only [mem_amalgamatedDuplication_iff, mem_comapDiagModuleDuplication_iff]
  exact ⟨fun hy ↦ by simpa using L.sub_mem hy hd, fun hz ↦ by simpa using L.add_mem hd hz⟩

/-- A submodule `L` of `PaperLib.Ideal.moduleDuplicationSubmodule I M` contains
`amalgamatedDuplication (⊥ : Submodule R M) I` ($\{0\} \times IM$) if and only if
`L = amalgamatedDuplication K I` for some `R`-submodule `K` of `M`. -/
theorem bot_amalgamatedDuplication_le_iff {I : _root_.Ideal R}
    {L : _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M)} :
    amalgamatedDuplication (⊥ : _root_.Submodule R M) I ≤ L ↔
      ∃ K : _root_.Submodule R M, L = amalgamatedDuplication K I :=
  ⟨fun hL ↦ ⟨comapDiagModuleDuplication L, eq_amalgamatedDuplication_of_bot_le hL⟩,
    fun ⟨_, hLK⟩ ↦ hLK ▸ amalgamatedDuplication_mono bot_le I⟩

/-- Classification of prime submodules containing `amalgamatedDuplication N I`: an
`PaperLib.Ideal.amalgamatedDuplication I`-submodule `L` of
`PaperLib.Ideal.moduleDuplicationSubmodule I M` is prime and contains `amalgamatedDuplication N I`
if and only if `L = amalgamatedDuplication K I` for some prime `R`-submodule `K` of `M` satisfying
`N ≤ K`. -/
theorem isPrime_and_amalgamatedDuplication_le_iff {N : _root_.Submodule R M} {I : _root_.Ideal R}
    {L : _root_.Submodule (PaperLib.Ideal.amalgamatedDuplication I)
      (PaperLib.Ideal.moduleDuplicationSubmodule I M)} :
    L.IsPrime ∧ amalgamatedDuplication N I ≤ L ↔
      ∃ K : _root_.Submodule R M, K.IsPrime ∧ N ≤ K ∧ L = amalgamatedDuplication K I := by
  constructor
  · rintro ⟨hL_prime, hNL⟩
    have hbot : amalgamatedDuplication (⊥ : _root_.Submodule R M) I ≤ L :=
      (amalgamatedDuplication_mono bot_le I).trans hNL
    have hLK : L = amalgamatedDuplication (comapDiagModuleDuplication L) I :=
      eq_amalgamatedDuplication_of_bot_le hbot
    refine ⟨comapDiagModuleDuplication L, ?_, ?_, hLK⟩
    · exact isPrime_amalgamatedDuplication_iff.mp (hLK ▸ hL_prime)
    · exact amalgamatedDuplication_le_iff.mp (hLK ▸ hNL)
  · rintro ⟨K, hK_prime, hNK, rfl⟩
    exact ⟨isPrime_amalgamatedDuplication_iff.mpr hK_prime, amalgamatedDuplication_mono hNK I⟩

end ModuleDuplicationSubmodules

end Submodule

section IntModuleDuplicationWitness

/-- The off-diagonal pair `(3, 1)` in `PaperLib.Ideal.moduleDuplicationSubmodule intTwoSpan ℤ`
($\mathbb{Z} \bowtie 2\mathbb{Z}$). -/
@[expose] def Ideal.threeOneModuleDuplicationIntTwoSpan :
    Ideal.moduleDuplicationSubmodule Ideal.intTwoSpan ℤ :=
  Ideal.mkModuleDuplication Ideal.intTwoSpan 3 1 (by
    change (2 : ℤ) ∈ Ideal.intTwoSpan • (⊤ : _root_.Submodule ℤ ℤ)
    simpa only [smul_eq_mul, _root_.Ideal.mul_top] using Ideal.two_mem_intTwoSpan)

/-- Coercing `PaperLib.Ideal.threeOneModuleDuplicationIntTwoSpan` to `ℤ × ℤ` yields `(3, 1)`. -/
@[simp, grind =]
theorem Ideal.coe_threeOneModuleDuplicationIntTwoSpan :
    (Ideal.threeOneModuleDuplicationIntTwoSpan : ℤ × ℤ) = (3, 1) :=
  rfl

/-- The off-diagonal element `(3, 1)` belongs to
`PaperLib.Submodule.amalgamatedDuplication (Ideal.span {(3 : ℤ)}) PaperLib.Ideal.intTwoSpan`. -/
theorem Submodule.threeOne_mem_span_three_amalgamatedDuplication_intTwoSpan :
    Ideal.threeOneModuleDuplicationIntTwoSpan ∈
      Submodule.amalgamatedDuplication (_root_.Ideal.span {(3 : ℤ)}) Ideal.intTwoSpan :=
  _root_.Ideal.mem_span_singleton_self 3

/-- Concrete positive benchmark witness: `3ℤ ⋈ 2ℤ` is a prime submodule of the module duplication
`ℤ ⋈ 2ℤ` over the non-domain ring `ℤ ⋈ 2ℤ`. -/
theorem Submodule.isPrime_span_three_amalgamatedDuplication_intTwoSpan :
    (Submodule.amalgamatedDuplication (_root_.Ideal.span {(3 : ℤ)}) Ideal.intTwoSpan).IsPrime := by
  rw [Submodule.isPrime_amalgamatedDuplication_iff, _root_.Submodule.isPrime_iff_idealIsPrime]
  exact (_root_.Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr Int.prime_three

/-- Concrete negative benchmark witness: `6ℤ ⋈ 2ℤ` is a proper non-prime submodule of the module
duplication `ℤ ⋈ 2ℤ`. -/
theorem Submodule.not_isPrime_span_six_amalgamatedDuplication_intTwoSpan :
    ¬ (Submodule.amalgamatedDuplication (_root_.Ideal.span {(6 : ℤ)})
        Ideal.intTwoSpan).IsPrime := by
  rw [Submodule.isPrime_amalgamatedDuplication_iff, _root_.Submodule.isPrime_iff_idealIsPrime]
  intro h6
  have hmul : (2 : ℤ) * 3 ∈ _root_.Ideal.span {(6 : ℤ)} := _root_.Ideal.mem_span_singleton_self 6
  rcases h6.mem_or_mem hmul with h2 | h3
  · exact absurd (_root_.Ideal.mem_span_singleton.mp h2) (by decide)
  · exact absurd (_root_.Ideal.mem_span_singleton.mp h3) (by decide)

end IntModuleDuplicationWitness

end PaperLib
