module

public import PaperLib.CategoryTheory.Linear.Graded.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.CategoryTheory.DG.HomotopyCategory

import TauCeti.Algebra.DirectSum.Internal

/-!
# The Graded Cohomology Category and Degree-Zero Homotopy Embedding

For a differential graded category `C` over a commutative ring `R`, this module defines degree-`n`
cocycles `TauCeti.dgCyclesDeg`, coboundaries `TauCeti.dgBoundariesDeg`, cohomology `R`-modules
`TauCeti.DGCohomology R n X Y`, bilinear graded cohomology composition `TauCeti.dgCohomologyComp`,
and the total internally `ℤ`-graded `R`-linear cohomology category
`TauCeti.DGCohomologyCategory R C` (`H*(C)`), together with the faithful degree-zero `R`-linear
embedding `TauCeti.dgHomotopyToCohomology : DGHomotopyCategory R C ⥤ DGCohomologyCategory R C`.

## Main declarations

* `TauCeti.dgCyclesDeg`, `TauCeti.dgBoundariesDeg`, `TauCeti.dgBoundariesDeg_le_dgCyclesDeg`,
  `TauCeti.DGCohomology`, `TauCeti.dgCohomologyClassLinearMap`, `TauCeti.dgCohomologyClass`,
  `TauCeti.exists_dgCohomologyClass_eq`, `TauCeti.dgCohomologyClass_eq_zero_iff`,
  `TauCeti.dgCohomologyClass_eq_iff`
* `TauCeti.dgCohomologyComp`, `TauCeti.dgCohomologyComp_assoc`, `TauCeti.dgCohomologyId`,
  `TauCeti.dgCohomologyId_dgCohomologyComp`, `TauCeti.dgCohomologyComp_dgCohomologyId`,
  `TauCeti.dgTotalCohomologyComp`
* `TauCeti.DGCohomologyCategory`, `TauCeti.DGCohomologyCategory.of`,
  `TauCeti.DGCohomologyCategory.underlying`, `TauCeti.DGCohomologyCategory.homLof`,
  `TauCeti.DGCohomologyCategory.instGradedLinear`,
  `TauCeti.DGCohomologyCategory.cohomologyHomPieceEquiv`
* `TauCeti.dgHomotopyToCohomology`, `TauCeti.dgHomotopyToCohomologyHomEquiv`,
  `TauCeti.dgHomotopyIsoEquivDegZeroIso`,
  `TauCeti.isEquivalence_dgHomotopyToCohomology_of_subsingleton`
-/

public section
open CategoryTheory HomologicalComplex
open scoped DirectSum BigOperators
universe v u

namespace TauCeti
noncomputable section
section CohomologyCategory
variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]
/-- The `R`-submodule of degree-`n` cocycles in the Hom complex from `X` to `Y`. -/
@[expose] def dgCyclesDeg (n : ℤ) (X Y : C) : Submodule R (DGHom R n X Y) :=
  LinearMap.ker (dgDifferential R n)

/-- Definitional unfolding of `dgCyclesDeg`. -/
theorem dgCyclesDeg_def (n : ℤ) (X Y : C) :
    dgCyclesDeg R n X Y = LinearMap.ker (dgDifferential R n) := rfl

/-- A degree-`n` morphism lies in `dgCyclesDeg` iff its differential vanishes. -/
@[simp, grind =] theorem mem_dgCyclesDeg {n : ℤ} {X Y : C} {f : DGHom R n X Y} :
    f ∈ dgCyclesDeg R n X Y ↔ dgDifferential R n f = 0 := LinearMap.mem_ker

/-- Degree-zero cocycles `dgCyclesDeg R 0` coincide with `dgCycles R`. -/
@[simp] theorem dgCyclesDeg_zero (X Y : C) : dgCyclesDeg R 0 X Y = dgCycles R X Y := by ext; simp

/-- The `R`-submodule of degree-`n` coboundaries in the Hom complex from `X` to `Y`. -/
@[expose] def dgBoundariesDeg (n : ℤ) (X Y : C) : Submodule R (DGHom R n X Y) :=
  LinearMap.range (((dgHomComplex R X Y).d (n - 1) n).hom)

/-- Definitional unfolding of `dgBoundariesDeg`. -/
theorem dgBoundariesDeg_def (n : ℤ) (X Y : C) :
    dgBoundariesDeg R n X Y = LinearMap.range (((dgHomComplex R X Y).d (n - 1) n).hom) := rfl

/-- A degree-`n` morphism is a coboundary iff it lies in the image of `d (n - 1) n`. -/
@[grind =] theorem mem_dgBoundariesDeg {n : ℤ} {X Y : C} {f : DGHom R n X Y} :
    f ∈ dgBoundariesDeg R n X Y ↔
      ∃ h : DGHom R (n - 1) X Y, ((dgHomComplex R X Y).d (n - 1) n).hom h = f := LinearMap.mem_range

/-- Characterization of degree-`n` coboundaries via `castDeg` and `dgDifferential R (n - 1)`. -/
theorem mem_dgBoundariesDeg_iff_castDeg {n : ℤ} {X Y : C} {f : DGHom R n X Y} :
    f ∈ dgBoundariesDeg R n X Y ↔ ∃ h : DGHom R (n - 1) X Y,
      castDeg R (sub_add_cancel n 1) (dgDifferential R (n - 1) h) = f := by
  rw [mem_dgBoundariesDeg]; refine exists_congr fun h ↦ ?_
  have hd := d_castDeg R (X := X) (Y := Y) (rfl : n - 1 = n - 1) (sub_add_cancel n 1) h
  rw [castDeg_self] at hd; rw [← hd]

/-- Membership in `dgBoundariesDeg R n X Y` along `p + 1 = n`. -/
theorem mem_dgBoundariesDeg_of_add_one_eq {p n : ℤ} (hp : p + 1 = n) {X Y : C} {f : DGHom R n X Y} :
    f ∈ dgBoundariesDeg R n X Y ↔ ∃ h : DGHom R p X Y, castDeg R hp (dgDifferential R p h) = f := by
  subst hp; rw [mem_dgBoundariesDeg]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨castDeg R (add_sub_cancel_right p 1) h, by
      rw [← hh, castDeg_self, d_castDeg R (add_sub_cancel_right p 1) rfl h, castDeg_self]⟩,
    fun ⟨h, hh⟩ ↦ ⟨castDeg R (add_sub_cancel_right p 1).symm h, by
      rw [← hh, castDeg_self, d_castDeg R (add_sub_cancel_right p 1).symm rfl h, castDeg_self]⟩⟩

/-- A degree-`(p + 1)` morphism is a coboundary iff it equals `dgDifferential R p h`. -/
theorem mem_dgBoundariesDeg_add_one {p : ℤ} {X Y : C} {f : DGHom R (p + 1) X Y} :
    f ∈ dgBoundariesDeg R (p + 1) X Y ↔ ∃ h : DGHom R p X Y, dgDifferential R p h = f := by
  simpa using mem_dgBoundariesDeg_of_add_one_eq R (rfl : p + 1 = p + 1) (f := f)

/-- Degree-zero coboundaries `dgBoundariesDeg R 0` coincide with `dgBoundaries R`. -/
@[simp] theorem dgBoundariesDeg_zero (X Y : C) : dgBoundariesDeg R 0 X Y = dgBoundaries R X Y := by
  ext f; rw [mem_dgBoundariesDeg_of_add_one_eq R (neg_add_cancel 1), mem_dgBoundaries]
  refine exists_congr fun h ↦ ?_
  have hd := d_castDeg R (X := X) (Y := Y) (rfl : (-1 : ℤ) = -1) (neg_add_cancel 1) h
  rw [castDeg_self] at hd; rw [← hd]; rfl

/-- Every degree-`n` coboundary is a degree-`n` cocycle. -/
theorem dgBoundariesDeg_le_dgCyclesDeg (n : ℤ) (X Y : C) :
    dgBoundariesDeg R n X Y ≤ dgCyclesDeg R n X Y :=
  (dgHomComplex R X Y).range_d_le_ker_d n (n - 1) (n + 1)

/-- The `n`-th cohomology `R`-module of the Hom complex from `X` to `Y`. -/
abbrev DGCohomology (n : ℤ) (X Y : C) : Type v := (dgHomComplex R X Y).homology n

/-- The canonical surjective `R`-linear map sending a degree-`n` cocycle to its cohomology class. -/
def dgCohomologyClassLinearMap (n : ℤ) (X Y : C) :
    dgCyclesDeg R n X Y →ₗ[R] DGCohomology R n X Y :=
  (dgHomComplex R X Y).moduleCatKerHomologyClass (CochainComplex.next ℤ n)

/-- Definitional unfolding of `dgCohomologyClassLinearMap`. -/
theorem dgCohomologyClassLinearMap_def (n : ℤ) (X Y : C) : dgCohomologyClassLinearMap R n X Y =
    (dgHomComplex R X Y).moduleCatKerHomologyClass (CochainComplex.next ℤ n) := (rfl)

/-- The degree-`n` cohomology class represented by `f ∈ dgCyclesDeg R n X Y`. -/
def dgCohomologyClass (n : ℤ) {X Y : C} (f : DGHom R n X Y) (hf : f ∈ dgCyclesDeg R n X Y) :
    DGCohomology R n X Y := dgCohomologyClassLinearMap R n X Y ⟨f, hf⟩

/-- Definitional unfolding of `dgCohomologyClass`. -/
theorem dgCohomologyClass_def (n : ℤ) {X Y : C} (f : DGHom R n X Y) (hf : f ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n f hf = dgCohomologyClassLinearMap R n X Y ⟨f, hf⟩ := (rfl)

/-- The cohomology class of the zero cocycle is `0`. -/
@[simp] theorem dgCohomologyClass_zero (n : ℤ) (X Y : C) :
    dgCohomologyClass R n 0 (dgCyclesDeg R n X Y).zero_mem = 0 := map_zero _

/-- Taking cohomology classes preserves addition of cocycles. -/
@[simp] theorem dgCohomologyClass_add (n : ℤ) {X Y : C} (f g : DGHom R n X Y)
    (hf : f ∈ dgCyclesDeg R n X Y) (hg : g ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n (f + g) ((dgCyclesDeg R n X Y).add_mem hf hg) =
      dgCohomologyClass R n f hf + dgCohomologyClass R n g hg :=
  (dgCohomologyClassLinearMap R n X Y).map_add ⟨f, hf⟩ ⟨g, hg⟩

/-- Taking cohomology classes preserves negation of cocycles. -/
@[simp] theorem dgCohomologyClass_neg (n : ℤ) {X Y : C} (f : DGHom R n X Y)
    (hf : f ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n (-f) ((dgCyclesDeg R n X Y).neg_mem hf) = -dgCohomologyClass R n f hf :=
  map_neg (dgCohomologyClassLinearMap R n X Y) ⟨f, hf⟩

/-- Taking cohomology classes preserves subtraction of cocycles. -/
@[simp] theorem dgCohomologyClass_sub (n : ℤ) {X Y : C} (f g : DGHom R n X Y)
    (hf : f ∈ dgCyclesDeg R n X Y) (hg : g ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n (f - g) ((dgCyclesDeg R n X Y).sub_mem hf hg) =
      dgCohomologyClass R n f hf - dgCohomologyClass R n g hg :=
  (dgCohomologyClassLinearMap R n X Y).map_sub ⟨f, hf⟩ ⟨g, hg⟩

/-- Taking cohomology classes preserves `R`-scalar multiplication of cocycles. -/
@[simp] theorem dgCohomologyClass_smul (n : ℤ) {X Y : C} (r : R) (f : DGHom R n X Y)
    (hf : f ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n (r • f) ((dgCyclesDeg R n X Y).smul_mem r hf) =
      r • dgCohomologyClass R n f hf := (dgCohomologyClassLinearMap R n X Y).map_smul r ⟨f, hf⟩

/-- Taking cohomology classes preserves `ℤˣ`-scalar multiplication (Koszul signs). -/
@[simp] theorem dgCohomologyClass_units_smul (n : ℤ) {X Y : C} (u : ℤˣ) (f : DGHom R n X Y)
    (hf : f ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n (u • f) ((dgCyclesDeg R n X Y).toAddSubgroup.zsmul_mem hf (u : ℤ)) =
      u • dgCohomologyClass R n f hf :=
  map_zsmul_unit (dgCohomologyClassLinearMap R n X Y) u ⟨f, hf⟩

/-- Surjectivity of `dgCohomologyClassLinearMap`. -/
theorem dgCohomologyClassLinearMap_surjective (n : ℤ) (X Y : C) :
    Function.Surjective (dgCohomologyClassLinearMap R n X Y) :=
  (dgHomComplex R X Y).moduleCatKerHomologyClass_surjective _

/-- Every degree-`n` cohomology class admits a closed degree-`n` representative. -/
theorem exists_dgCohomologyClass_eq {n : ℤ} {X Y : C} (c : DGCohomology R n X Y) :
    ∃ (f : DGHom R n X Y) (hf : f ∈ dgCyclesDeg R n X Y), dgCohomologyClass R n f hf = c := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := dgCohomologyClassLinearMap_surjective R n X Y c; exact ⟨f, hf, rfl⟩

/-- A degree-`n` cocycle has zero cohomology class iff it is a degree-`n` coboundary. -/
@[simp, grind =] theorem dgCohomologyClass_eq_zero_iff {n : ℤ} {X Y : C} {f : DGHom R n X Y}
    (hf : f ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n f hf = 0 ↔ f ∈ dgBoundariesDeg R n X Y := by
  refine ((dgHomComplex R X Y).exact_inclusion_moduleCatKerHomologyClass
    (CochainComplex.next ℤ n) (CochainComplex.prev ℤ n) ⟨f, hf⟩).trans ⟨?_, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩
  rintro ⟨g, hg⟩; have hval : (g : DGHom R n X Y) = f := congrArg Subtype.val hg; exact hval ▸ g.2

/-- Two cocycles have equal cohomology class iff their difference is a coboundary. -/
@[simp, grind =] theorem dgCohomologyClass_eq_iff {n : ℤ} {X Y : C} {f g : DGHom R n X Y}
    (hf : f ∈ dgCyclesDeg R n X Y) (hg : g ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n f hf = dgCohomologyClass R n g hg ↔ f - g ∈ dgBoundariesDeg R n X Y := by
  rw [← sub_eq_zero, ← dgCohomologyClass_sub, dgCohomologyClass_eq_zero_iff]

/-- The kernel of `dgCohomologyClassLinearMap` is the coboundary submodule in cocycles. -/
theorem ker_dgCohomologyClassLinearMap (n : ℤ) (X Y : C) :
    LinearMap.ker (dgCohomologyClassLinearMap R n X Y) =
      (dgBoundariesDeg R n X Y).comap (dgCyclesDeg R n X Y).subtype := by
  ext ⟨f, hf⟩; exact dgCohomologyClass_eq_zero_iff R hf

/-- In degree `0`, `dgCohomologyClass` coincides with `dgHomotopyClass`. -/
@[simp] theorem dgCohomologyClass_zero_deg {X Y : C} (f : DGHom R 0 X Y)
    (hf : f ∈ dgCyclesDeg R 0 X Y) : dgCohomologyClass R 0 f hf =
      dgHomotopyClass R f ((mem_dgCycles R).mpr ((mem_dgCyclesDeg R).mp hf)) := by
  let z := (dgHomComplex R X Y).moduleCatCyclesMk f (0 + 1) (CochainComplex.next ℤ 0) hf
  have hz : ((dgHomComplex R X Y).iCycles 0).hom z = f :=
    (dgHomComplex R X Y).iCycles_moduleCatCyclesMk 0 f (0 + 1) (CochainComplex.next ℤ 0) hf
  refine Eq.trans ?_ (dgHomotopyClass_eq_homologyπ R _ z hz).symm
  rw [dgCohomologyClass_def, dgCohomologyClassLinearMap_def,
    ← (dgHomComplex R X Y).moduleCatKerHomologyClass_moduleCatCyclesToKer
      (CochainComplex.next ℤ 0) z]
  exact congrArg _ (Subtype.ext
    (hz.symm.trans ((dgHomComplex R X Y).coe_moduleCatCyclesToKer 0 (0 + 1) z).symm))

/-- Every chain map of Hom complexes preserves degree-`n` cocycles. -/
theorem map_mem_dgCyclesDeg {C' : Type*} [DGCategory R C'] {n : ℤ} {X Y : C} {X' Y' : C'}
    (φ : dgHomComplex R X Y ⟶ dgHomComplex R X' Y') {f : DGHom R n X Y}
    (hf : f ∈ dgCyclesDeg R n X Y) : (φ.f n).hom f ∈ dgCyclesDeg R n X' Y' :=
  HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero φ n (n + 1) f hf

/-- Induced map in cohomology evaluates on `dgCohomologyClass` by applying `φ.f n`. -/
@[simp] theorem homologyMap_dgCohomologyClass {C' : Type*} [DGCategory R C'] {n : ℤ}
    {X Y : C} {X' Y' : C'} (φ : dgHomComplex R X Y ⟶ dgHomComplex R X' Y') {f : DGHom R n X Y}
    (hf : f ∈ dgCyclesDeg R n X Y) :
    (HomologicalComplex.homologyMap φ n).hom (dgCohomologyClass R n f hf) =
      dgCohomologyClass R n ((φ.f n).hom f) (map_mem_dgCyclesDeg R φ hf) :=
  HomologicalComplex.homologyMap_moduleCatKerHomologyClass (CochainComplex.next ℤ n) φ ⟨f, hf⟩

/-- Homogeneous composition preserves cocycles. -/
theorem dgComp_mem_dgCyclesDeg {X Y Z : C} {p q n : ℤ} {f : DGHom R p X Y} {g : DGHom R q Y Z}
    (hf : f ∈ dgCyclesDeg R p X Y) (hg : g ∈ dgCyclesDeg R q Y Z) (h : p + q = n) :
    dgComp R f g h ∈ dgCyclesDeg R n X Z := by
  rw [mem_dgCyclesDeg, dgDifferential_dgComp, (mem_dgCyclesDeg R).mp hf,
    (mem_dgCyclesDeg R).mp hg]; simp

private lemma dgComp_mem_dgBoundariesDeg_left {X Y Z : C} {p q n : ℤ}
    {f : DGHom R p X Y} {g : DGHom R q Y Z}
    (hf : f ∈ dgBoundariesDeg R p X Y) (hg : g ∈ dgCyclesDeg R q Y Z) (h : p + q = n) :
    dgComp R f g h ∈ dgBoundariesDeg R n X Z := by
  obtain ⟨u, rfl⟩ := (mem_dgBoundariesDeg_iff_castDeg R).mp hf
  rw [mem_dgBoundariesDeg_of_add_one_eq R (show (p - 1 + q) + 1 = n by omega)]
  exact ⟨dgComp R u g rfl, by
    rw [dgDifferential_dgComp, (mem_dgCyclesDeg R).mp hg, dgComp_zero, smul_zero, add_zero,
      castDeg_dgComp_eq_castDeg, dgComp_eq_castDeg_dgComp R (dgDifferential R (p - 1) u) g _,
      castDeg_castDeg]⟩

private lemma dgComp_mem_dgBoundariesDeg_right {X Y Z : C} {p q n : ℤ}
    {f : DGHom R p X Y} {g : DGHom R q Y Z}
    (hf : f ∈ dgCyclesDeg R p X Y) (hg : g ∈ dgBoundariesDeg R q Y Z) (h : p + q = n) :
    dgComp R f g h ∈ dgBoundariesDeg R n X Z := by
  obtain ⟨v, rfl⟩ := (mem_dgBoundariesDeg_iff_castDeg R).mp hg
  rw [mem_dgBoundariesDeg_of_add_one_eq R (show (p + (q - 1)) + 1 = n by omega)]
  exact ⟨p.negOnePow • dgComp R f v rfl, by
    rw [map_zsmul_unit, map_zsmul_unit, dgDifferential_dgComp, (mem_dgCyclesDeg R).mp hf,
      zero_dgComp, zero_add, map_zsmul_unit, smul_smul, Int.units_mul_self, one_smul,
      dgComp_castDeg_eq_castDeg, dgComp_eq_castDeg_dgComp R f (dgDifferential R (q - 1) v) _,
      castDeg_castDeg]⟩

/-- Canonical `R`-bilinear graded cohomology composition for `p + q = n`. -/
def dgCohomologyComp (p q n : ℤ) (h : p + q = n) {X Y Z : C} :
    DGCohomology R p X Y →ₗ[R] DGCohomology R q Y Z →ₗ[R] DGCohomology R n X Z :=
  let cComp : dgCyclesDeg R p X Y →ₗ[R] dgCyclesDeg R q Y Z →ₗ[R] dgCyclesDeg R n X Z :=
    LinearMap.mk₂ R (fun f g ↦ ⟨dgComp R f.1 g.1 h, dgComp_mem_dgCyclesDeg R f.2 g.2 h⟩)
      (fun f f' g ↦ Subtype.ext (add_dgComp R f.1 f'.1 g.1 h))
      (fun r f g ↦ Subtype.ext (smul_dgComp R r f.1 g.1 h))
      (fun f g g' ↦ Subtype.ext (dgComp_add R f.1 g.1 g'.1 h))
      (fun r f g ↦ Subtype.ext (dgComp_smul R r f.1 g.1 h))
  let ep := (dgCohomologyClassLinearMap R p X Y).quotKerEquivOfSurjective
    (dgCohomologyClassLinearMap_surjective R p X Y)
  let eq := (dgCohomologyClassLinearMap R q Y Z).quotKerEquivOfSurjective
    (dgCohomologyClassLinearMap_surjective R q Y Z)
  ((cComp.compr₂ (dgCohomologyClassLinearMap R n X Z)).liftQ₂
    (LinearMap.ker (dgCohomologyClassLinearMap R p X Y))
    (LinearMap.ker (dgCohomologyClassLinearMap R q Y Z))
    (fun f hf ↦ LinearMap.ext fun g ↦
      (dgCohomologyClass_eq_zero_iff R (dgComp_mem_dgCyclesDeg R f.2 g.2 h)).mpr
        (dgComp_mem_dgBoundariesDeg_left R ((dgCohomologyClass_eq_zero_iff R f.2).mp hf) g.2 h))
    (fun g hg ↦ LinearMap.ext fun f ↦
      (dgCohomologyClass_eq_zero_iff R (dgComp_mem_dgCyclesDeg R f.2 g.2 h)).mpr
        (dgComp_mem_dgBoundariesDeg_right R f.2
          ((dgCohomologyClass_eq_zero_iff R g.2).mp hg) h))).compl₁₂
    ep.symm.toLinearMap eq.symm.toLinearMap

/-- Graded cohomology composition evaluates on cocycle classes via `dgComp`. -/
@[simp, grind =] theorem dgCohomologyComp_dgCohomologyClass {p q n : ℤ} (h : p + q = n) {X Y Z : C}
    (f : DGHom R p X Y) (g : DGHom R q Y Z)
    (hf : f ∈ dgCyclesDeg R p X Y) (hg : g ∈ dgCyclesDeg R q Y Z) :
    dgCohomologyComp R p q n h (dgCohomologyClass R p f hf) (dgCohomologyClass R q g hg) =
      dgCohomologyClass R n (dgComp R f g h) (dgComp_mem_dgCyclesDeg R hf hg h) := by
  simp only [dgCohomologyComp, dgCohomologyClass_def, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]; rfl

/-- Associativity of bilinear graded cohomology composition. -/
theorem dgCohomologyComp_assoc {W X Y Z : C} {p q r pq qr n : ℤ}
    (hpq : p + q = pq) (hqr : q + r = qr) (hn : p + q + r = n)
    (u : DGCohomology R p W X) (v : DGCohomology R q X Y) (w : DGCohomology R r Y Z) :
    dgCohomologyComp R pq r n (by omega) (dgCohomologyComp R p q pq hpq u v) w =
      dgCohomologyComp R p qr n (by omega) u (dgCohomologyComp R q r qr hqr v w) := by
  obtain ⟨f, hf, rfl⟩ := exists_dgCohomologyClass_eq R u
  obtain ⟨g, hg, rfl⟩ := exists_dgCohomologyClass_eq R v
  obtain ⟨k, hk, rfl⟩ := exists_dgCohomologyClass_eq R w
  simp only [dgCohomologyComp_dgCohomologyClass]
  exact congrArg (dgCohomologyClassLinearMap R n W Z)
    (Subtype.ext (dgComp_assoc R f g k hpq hqr hn))

/-- The degree-`0` identity cohomology class `[dgId R X]_0 ∈ DGCohomology R 0 X X`. -/
def dgCohomologyId (X : C) : DGCohomology R 0 X X :=
  dgCohomologyClass R 0 (dgId R X) ((mem_dgCyclesDeg R).mpr (dgDifferential_dgId R X))

/-- Definitional unfolding of `dgCohomologyId`. -/
theorem dgCohomologyId_def (X : C) : dgCohomologyId R X =
    dgCohomologyClass R 0 (dgId R X) ((mem_dgCyclesDeg R).mpr (dgDifferential_dgId R X)) := (rfl)

/-- Left unit law for `dgCohomologyId` under graded cohomology composition. -/
@[simp] theorem dgCohomologyId_dgCohomologyComp {X Y : C} {q : ℤ} (v : DGCohomology R q X Y) :
    dgCohomologyComp R 0 q q (zero_add q) (dgCohomologyId R X) v = v := by
  obtain ⟨g, hg, rfl⟩ := exists_dgCohomologyClass_eq R v
  rw [dgCohomologyId_def, dgCohomologyComp_dgCohomologyClass]
  exact congrArg (dgCohomologyClassLinearMap R q X Y) (Subtype.ext (dgId_dgComp R g))

/-- Right unit law for `dgCohomologyId` under graded cohomology composition. -/
@[simp] theorem dgCohomologyComp_dgCohomologyId {X Y : C} {p : ℤ} (u : DGCohomology R p X Y) :
    dgCohomologyComp R p 0 p (add_zero p) u (dgCohomologyId R Y) = u := by
  obtain ⟨f, hf, rfl⟩ := exists_dgCohomologyClass_eq R u
  rw [dgCohomologyId_def, dgCohomologyComp_dgCohomologyClass]
  exact congrArg (dgCohomologyClassLinearMap R p X Y) (Subtype.ext (dgComp_dgId R f))

/-- In degree `0`, `dgCohomologyComp` agrees with `dgHomotopyComp`. -/
@[simp] theorem dgCohomologyComp_zero_deg (X Y Z : C) :
    dgCohomologyComp R 0 0 0 (zero_add 0) (X := X) (Y := Y) (Z := Z) = dgHomotopyComp R X Y Z := by
  ext u v; obtain ⟨f, hf, rfl⟩ := exists_dgCohomologyClass_eq R u
  obtain ⟨g, hg, rfl⟩ := exists_dgCohomologyClass_eq R v
  rw [dgCohomologyComp_dgCohomologyClass, dgCohomologyClass_zero_deg, dgCohomologyClass_zero_deg,
    dgCohomologyClass_zero_deg, dgHomotopyComp_dgHomotopyClass]; simp [dgCompZero_def]

/-- Bilinear categorical composition on external direct sums of cohomology modules. -/
def dgTotalCohomologyComp (X Y Z : C) :
    (⨁ p : ℤ, DGCohomology R p X Y) →ₗ[R] (⨁ q : ℤ, DGCohomology R q Y Z) →ₗ[R]
      (⨁ n : ℤ, DGCohomology R n X Z) :=
  DirectSum.toModule R ℤ _ fun p ↦ LinearMap.flip <| DirectSum.toModule R ℤ _ fun q ↦
    LinearMap.flip <| (dgCohomologyComp R p q (p + q) rfl (X := X) (Y := Y) (Z := Z)).compr₂
      (DirectSum.lof R ℤ (fun n ↦ DGCohomology R n X Z) (p + q))

/-- Evaluation of `dgTotalCohomologyComp` on homogeneous summands. -/
theorem dgTotalCohomologyComp_lof {X Y Z : C} {p q n : ℤ} (h : p + q = n)
    (u : DGCohomology R p X Y) (v : DGCohomology R q Y Z) :
    dgTotalCohomologyComp R X Y Z (DirectSum.lof R ℤ (fun i ↦ DGCohomology R i X Y) p u)
        (DirectSum.lof R ℤ (fun j ↦ DGCohomology R j Y Z) q v) =
      DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Z) n (dgCohomologyComp R p q n h u v) := by
  subst h; simp [dgTotalCohomologyComp]

/-- Evaluation of `dgTotalCohomologyComp` on homogeneous summands in degree `p + q`. -/
@[simp, grind =] theorem dgTotalCohomologyComp_lof_self {X Y Z : C} (p q : ℤ)
    (u : DGCohomology R p X Y) (v : DGCohomology R q Y Z) :
    dgTotalCohomologyComp R X Y Z (DirectSum.lof R ℤ (fun i ↦ DGCohomology R i X Y) p u)
        (DirectSum.lof R ℤ (fun j ↦ DGCohomology R j Y Z) q v) =
      DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Z) (p + q)
        (dgCohomologyComp R p q (p + q) rfl u v) := dgTotalCohomologyComp_lof R rfl u v

/-- Associativity of `dgTotalCohomologyComp`. -/
theorem dgTotalCohomologyComp_assoc {W X Y Z : C} (a : ⨁ p : ℤ, DGCohomology R p W X)
    (b : ⨁ q : ℤ, DGCohomology R q X Y) (c : ⨁ r : ℤ, DGCohomology R r Y Z) :
    dgTotalCohomologyComp R W Y Z (dgTotalCohomologyComp R W X Y a b) c =
      dgTotalCohomologyComp R W X Z a (dgTotalCohomologyComp R X Y Z b c) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of p u =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | of q v =>
      induction c using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | of r w =>
        simp only [← DirectSum.lof_eq_of R]
        rw [dgTotalCohomologyComp_lof R rfl, dgTotalCohomologyComp_lof R rfl,
          dgTotalCohomologyComp_lof R rfl, dgTotalCohomologyComp_lof R (add_assoc p q r).symm,
          dgCohomologyComp_assoc R rfl rfl rfl]

/-- The total graded cohomology category `H*(C)` with Hom `⨁ n : ℤ, DGCohomology R n X Y`. -/
structure DGCohomologyCategory (R : Type v) (C : Type u) where
  /-- The underlying object of the differential graded category. -/
  obj : C
namespace DGCohomologyCategory
/-- Regard an object of `C` as an object of `DGCohomologyCategory R C`. -/
@[expose] def of (X : C) : DGCohomologyCategory R C := ⟨X⟩

/-- Extract the underlying object of `C` from an object of `DGCohomologyCategory R C`. -/
@[expose] def underlying (X : DGCohomologyCategory R C) : C := X.obj

omit [CommRing R] [DGCategory R C] in
/-- Extracting the underlying object of `of R X` recovers `X`. -/
@[simp] theorem underlying_of (X : C) : underlying R (of R X) = X := rfl

omit [CommRing R] [DGCategory R C] in
/-- Wrapping `underlying R X` in `of R` recovers `X`. -/
@[simp] theorem of_underlying (X : DGCohomologyCategory R C) : of R (underlying R X) = X := by
  cases X; rfl

omit [CommRing R] [DGCategory R C] in
/-- Surjectivity of `DGCohomologyCategory.of`. -/
theorem of_surjective : Function.Surjective (of R : C → DGCohomologyCategory R C) :=
  fun X ↦ ⟨underlying R X, of_underlying R X⟩

omit [CommRing R] [DGCategory R C] in
/-- Two objects of `DGCohomologyCategory R C` are equal iff their underlying objects agree. -/
@[ext] theorem ext {X Y : DGCohomologyCategory R C} (h : underlying R X = underlying R Y) :
    X = Y := by rw [← of_underlying R X, ← of_underlying R Y, h]

/-- Quiver instance on `DGCohomologyCategory R C`. -/
@[instance_reducible]
instance instQuiver : Quiver (DGCohomologyCategory R C) where
  Hom X Y := ⨁ n : ℤ, DGCohomology R n (underlying R X) (underlying R Y)

/-- Category instance on `DGCohomologyCategory R C` via direct-sum cohomology composition. -/
instance instCategory : Category.{v} (DGCohomologyCategory R C) where
  id X := DirectSum.lof R ℤ (fun n ↦ DGCohomology R n (underlying R X) (underlying R X)) 0
    (dgCohomologyId R (underlying R X))
  comp {X Y Z} f g :=
    dgTotalCohomologyComp R (underlying R X) (underlying R Y) (underlying R Z) f g
  id_comp {X Y} f := by
    have hcomp : ∀ g : ⨁ n : ℤ, DGCohomology R n (underlying R X) (underlying R Y),
        dgTotalCohomologyComp R (underlying R X) (underlying R X) (underlying R Y)
          (DirectSum.lof R ℤ (fun n ↦ DGCohomology R n (underlying R X) (underlying R X)) 0
            (dgCohomologyId R (underlying R X))) g = g := fun g ↦ by
      induction g using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | of q v => rw [← DirectSum.lof_eq_of R, dgTotalCohomologyComp_lof R (zero_add q),
          dgCohomologyId_dgCohomologyComp]
    exact hcomp f
  comp_id {X Y} f := by
    have hcomp : ∀ g : ⨁ n : ℤ, DGCohomology R n (underlying R X) (underlying R Y),
        dgTotalCohomologyComp R (underlying R X) (underlying R Y) (underlying R Y) g
          (DirectSum.lof R ℤ (fun n ↦ DGCohomology R n (underlying R Y) (underlying R Y)) 0
            (dgCohomologyId R (underlying R Y))) = g := fun g ↦ by
      induction g using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | of p u => rw [← DirectSum.lof_eq_of R, dgTotalCohomologyComp_lof R (add_zero p),
          dgCohomologyComp_dgCohomologyId]
    exact hcomp f
  assoc {W X Y Z} f g h := dgTotalCohomologyComp_assoc R f g h

/-- Preadditive structure on `DGCohomologyCategory R C`. -/
instance instPreadditive : Preadditive (DGCohomologyCategory R C) where
  homGroup X Y := inferInstanceAs
    (AddCommGroup (⨁ n : ℤ, DGCohomology R n (underlying R X) (underlying R Y)))
  add_comp X Y Z f f' g :=
    (dgTotalCohomologyComp R (underlying R X) (underlying R Y) (underlying R Z)).map_add₂ f f' g
  comp_add X Y Z f g g' :=
    (dgTotalCohomologyComp R (underlying R X) (underlying R Y) (underlying R Z) f).map_add g g'

/-- `R`-linear structure on `DGCohomologyCategory R C`. -/
instance instLinear : CategoryTheory.Linear R (DGCohomologyCategory R C) where
  homModule X Y := inferInstanceAs
    (Module R (⨁ n : ℤ, DGCohomology R n (underlying R X) (underlying R Y)))
  smul_comp X Y Z r f g :=
    (dgTotalCohomologyComp R (underlying R X) (underlying R Y) (underlying R Z)).map_smul₂ r f g
  comp_smul X Y Z f r g :=
    (dgTotalCohomologyComp R (underlying R X) (underlying R Y) (underlying R Z) f).map_smul r g

/-- Definitional formula for the identity morphism in `DGCohomologyCategory R C`. -/
theorem id_def (X : DGCohomologyCategory R C) :
    𝟙 X = DirectSum.lof R ℤ (fun n ↦ DGCohomology R n (underlying R X) (underlying R X)) 0
      (dgCohomologyId R (underlying R X)) := (rfl)

/-- Definitional formula for composition of morphisms in `DGCohomologyCategory R C`. -/
theorem comp_def {X Y Z : DGCohomologyCategory R C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = dgTotalCohomologyComp R (underlying R X) (underlying R Y) (underlying R Z) f g := (rfl)

/-- Homogeneous inclusion `DGCohomology R n X Y →ₗ[R] (of R X ⟶ of R Y)` in degree `n`. -/
@[expose] def homLof (X Y : C) (n : ℤ) : DGCohomology R n X Y →ₗ[R] (of R X ⟶ of R Y) :=
  DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n

/-- Definitional unfolding of `homLof`. -/
theorem homLof_def (X Y : C) (n : ℤ) :
    homLof R X Y n = DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n := rfl

/-- Including `dgCohomologyId R X` in degree `0` gives `𝟙 (of R X)`. -/
@[simp] theorem homLof_dgCohomologyId (X : C) : homLof R X X 0 (dgCohomologyId R X) = 𝟙 (of R X) :=
  (rfl)

/-- Categorical composition of homogeneous cohomology inclusions along `p + q = n`. -/
theorem homLof_comp {X Y Z : C} {p q n : ℤ} (h : p + q = n)
    (u : DGCohomology R p X Y) (v : DGCohomology R q Y Z) :
    homLof R X Y p u ≫ homLof R Y Z q v = homLof R X Z n (dgCohomologyComp R p q n h u v) :=
  dgTotalCohomologyComp_lof R h u v

/-- Categorical composition of homogeneous cohomology inclusions in degree `p + q`. -/
@[simp] theorem homLof_comp_self {X Y Z : C} (p q : ℤ)
    (u : DGCohomology R p X Y) (v : DGCohomology R q Y Z) :
    homLof R X Y p u ≫ homLof R Y Z q v =
      homLof R X Z (p + q) (dgCohomologyComp R p q (p + q) rfl u v) :=
  dgTotalCohomologyComp_lof R rfl u v

/-- Canonical internal `ℤ`-grading on `DGCohomologyCategory R C` by `DirectSum.lof` ranges. -/
@[instance_reducible]
instance instGradedLinear :
    PaperLib.CategoryTheory.GradedLinear R ℤ (DGCohomologyCategory R C) where
  grading X Y :=
    { piece n := LinearMap.range
        (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k (underlying R X) (underlying R Y)) n)
      isInternal := by
        have heq : (fun n ↦ LinearMap.range
            (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k (underlying R X) (underlying R Y)) n)) =
          DirectSum.summand R (fun k ↦ DGCohomology R k (underlying R X) (underlying R Y)) :=
          funext fun n ↦ (DirectSum.summand_def R _ n).symm
        rw [heq]; exact DirectSum.isInternal_summand }
  id_mem X := LinearMap.mem_range_self _ (dgCohomologyId R (underlying R X))
  comp_mem := by
    rintro X Y Z p q _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    rw [comp_def, dgTotalCohomologyComp_lof R rfl]; exact LinearMap.mem_range_self _ _

/-- The degree-`n` morphism piece of `DGCohomologyCategory R C` is the range of `DirectSum.lof`. -/
theorem homPiece_eq_range_lof (X Y : DGCohomologyCategory R C) (n : ℤ) :
    PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ X Y n = LinearMap.range
      (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k (underlying R X) (underlying R Y)) n) := rfl

/-- A morphism in `DGCohomologyCategory R C` has degree `n` iff it is a `DirectSum.lof` image. -/
@[grind =] theorem mem_homPiece_iff {X Y : DGCohomologyCategory R C} {n : ℤ} {f : X ⟶ Y} :
    f ∈ PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ X Y n ↔
      ∃ u : DGCohomology R n (underlying R X) (underlying R Y),
        DirectSum.lof R ℤ (fun k ↦ DGCohomology R k (underlying R X) (underlying R Y)) n u = f :=
  LinearMap.mem_range

/-- Every `homLof R X Y n u` lies in the degree-`n` morphism piece. -/
theorem homLof_mem_homPiece (X Y : C) (n : ℤ) (u : DGCohomology R n X Y) :
    homLof R X Y n u ∈ PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ (of R X) (of R Y) n :=
  LinearMap.mem_range_self _ u

/-- Linear isomorphism between `DGCohomology R n X Y` and `homPiece R ℤ (of R X) (of R Y) n`. -/
def cohomologyHomPieceEquiv (X Y : C) (n : ℤ) :
    DGCohomology R n X Y ≃ₗ[R]
      PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ (of R X) (of R Y) n :=
  LinearEquiv.ofInjective (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n)
    (DirectSum.of_injective n)

/-- Underlying morphism of `cohomologyHomPieceEquiv R X Y n u` is `homLof R X Y n u`. -/
@[simp] theorem coe_cohomologyHomPieceEquiv_apply (X Y : C) (n : ℤ) (u : DGCohomology R n X Y) :
    (cohomologyHomPieceEquiv R X Y n u : of R X ⟶ of R Y) = homLof R X Y n u :=
  LinearEquiv.ofInjective_apply _ u

/-- Applying `(cohomologyHomPieceEquiv R X Y n).symm` to `homLof R X Y n u` recovers `u`. -/
@[simp] theorem cohomologyHomPieceEquiv_symm_homLof (X Y : C) (n : ℤ) (u : DGCohomology R n X Y) :
    (cohomologyHomPieceEquiv R X Y n).symm ⟨homLof R X Y n u, homLof_mem_homPiece R X Y n u⟩ = u :=
  (cohomologyHomPieceEquiv R X Y n).injective <| Subtype.ext <| by
    rw [LinearEquiv.apply_symm_apply, coe_cohomologyHomPieceEquiv_apply]
end DGCohomologyCategory
/-- Degree-zero `R`-linear embedding `H⁰(C) ⥤ H*(C)` via `homLof R X Y 0`. -/
@[expose] def dgHomotopyToCohomology : DGHomotopyCategory R C ⥤ DGCohomologyCategory R C where
  obj X := DGCohomologyCategory.of R (DGHomotopyCategory.underlying R X)
  map {X Y} φ := DGCohomologyCategory.homLof R
    (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y) 0 φ
  map_id X := by rw [DGHomotopyCategory.id_def, ← DGCohomologyCategory.homLof_dgCohomologyId,
      dgCohomologyId_def, dgCohomologyClass_zero_deg]
  map_comp {X Y Z} f g := by rw [DGHomotopyCategory.comp_def,
      DGCohomologyCategory.homLof_comp R (zero_add 0), dgCohomologyComp_zero_deg]

/-- Object action of `dgHomotopyToCohomology` on `DGHomotopyCategory.of R X`. -/
@[simp] theorem dgHomotopyToCohomology_obj_of (X : C) :
    (dgHomotopyToCohomology R).obj (DGHomotopyCategory.of R X) = DGCohomologyCategory.of R X := rfl

/-- Morphism action of `dgHomotopyToCohomology` is degree-zero `homLof`. -/
theorem dgHomotopyToCohomology_map {X Y : DGHomotopyCategory R C} (φ : X ⟶ Y) :
    (dgHomotopyToCohomology R).map φ = DGCohomologyCategory.homLof R
      (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y) 0 φ := rfl

/-- Action of `dgHomotopyToCohomology` on a homotopy class `DGHomotopyCategory.homOf`. -/
@[simp] theorem dgHomotopyToCohomology_map_homOf {X Y : C} (f : DGHom R 0 X Y)
    (hf : f ∈ dgCycles R X Y) : (dgHomotopyToCohomology R).map (DGHomotopyCategory.homOf R f hf) =
      DGCohomologyCategory.homLof R X Y 0
        (dgCohomologyClass R 0 f ((mem_dgCyclesDeg R).mpr ((mem_dgCycles R).mp hf))) := by
  rw [dgHomotopyToCohomology_map, DGHomotopyCategory.homOf_def, DGCohomologyCategory.homLof_def,
    dgCohomologyClass_zero_deg]; rfl

/-- `dgHomotopyToCohomology R` is an additive functor. -/
instance instAdditiveDgHomotopyToCohomology : (dgHomotopyToCohomology (C := C) R).Additive where
  map_add {X Y} f g := map_add (DGCohomologyCategory.homLof R
    (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y) 0) f g

/-- `dgHomotopyToCohomology R` is an `R`-linear functor. -/
instance instLinearDgHomotopyToCohomology : (dgHomotopyToCohomology (C := C) R).Linear R where
  map_smul {X Y} f r := map_smul (DGCohomologyCategory.homLof R
    (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y) 0) r f

/-- `dgHomotopyToCohomology R` is faithful since `DirectSum.lof` is injective. -/
instance instFaithfulDgHomotopyToCohomology : (dgHomotopyToCohomology (C := C) R).Faithful where
  map_injective {_ _} _ _ h := DirectSum.of_injective 0 h

/-- Every morphism in the image of `dgHomotopyToCohomology R` lies in degree `0`. -/
theorem dgHomotopyToCohomology_map_mem_homPiece {X Y : DGHomotopyCategory R C} (φ : X ⟶ Y) :
    (dgHomotopyToCohomology R).map φ ∈ PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ
      ((dgHomotopyToCohomology R).obj X) ((dgHomotopyToCohomology R).obj Y) 0 :=
  DGCohomologyCategory.homLof_mem_homPiece R _ _ 0 φ

/-- Linear equivalence between `H⁰(C)(X, Y)` and `homPiece R ℤ (of R X) (of R Y) 0`. -/
def dgHomotopyToCohomologyHomEquiv (X Y : C) :
    (DGHomotopyCategory.of R X ⟶ DGHomotopyCategory.of R Y) ≃ₗ[R]
      PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ
        (DGCohomologyCategory.of R X) (DGCohomologyCategory.of R Y) 0 :=
  DGCohomologyCategory.cohomologyHomPieceEquiv R X Y 0

/-- Underlying morphism of `dgHomotopyToCohomologyHomEquiv R X Y φ`. -/
@[simp] theorem coe_dgHomotopyToCohomologyHomEquiv_apply (X Y : C)
    (φ : DGHomotopyCategory.of R X ⟶ DGHomotopyCategory.of R Y) :
    (dgHomotopyToCohomologyHomEquiv R X Y φ :
      DGCohomologyCategory.of R X ⟶ DGCohomologyCategory.of R Y) =
        (dgHomotopyToCohomology R).map φ :=
  DGCohomologyCategory.coe_cohomologyHomPieceEquiv_apply R X Y 0 φ

/-- Equivalence between `H⁰(C)`-isomorphisms and degree-`0` isomorphisms in `H*(C)`. -/
def dgHomotopyIsoEquivDegZeroIso (X Y : C) :
    (DGHomotopyCategory.of R X ≅ DGHomotopyCategory.of R Y) ≃
      {e : DGCohomologyCategory.of R X ≅ DGCohomologyCategory.of R Y //
        e.hom ∈ PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ
          (DGCohomologyCategory.of R X) (DGCohomologyCategory.of R Y) 0} where
  toFun e := ⟨(dgHomotopyToCohomology R).mapIso e, dgHomotopyToCohomology_map_mem_homPiece R e.hom⟩
  invFun e :=
    let φ := (dgHomotopyToCohomologyHomEquiv R X Y).symm ⟨e.1.hom, e.2⟩
    have hinv0 : e.1.inv ∈ PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ
        (DGCohomologyCategory.of R Y) (DGCohomologyCategory.of R X) 0 := by
      simpa using PaperLib.CategoryTheory.inv_mem_neg_of_hom_mem e.1 e.2
    let ψ := (dgHomotopyToCohomologyHomEquiv R Y X).symm ⟨e.1.inv, hinv0⟩
    { hom := φ, inv := ψ
      hom_inv_id := (dgHomotopyToCohomology R).map_injective <| by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          ← coe_dgHomotopyToCohomologyHomEquiv_apply R X Y φ,
          ← coe_dgHomotopyToCohomologyHomEquiv_apply R Y X ψ]
        simp only [φ, ψ, LinearEquiv.apply_symm_apply]; exact e.1.hom_inv_id
      inv_hom_id := (dgHomotopyToCohomology R).map_injective <| by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          ← coe_dgHomotopyToCohomologyHomEquiv_apply R Y X ψ,
          ← coe_dgHomotopyToCohomologyHomEquiv_apply R X Y φ]
        simp only [φ, ψ, LinearEquiv.apply_symm_apply]; exact e.1.inv_hom_id }
  left_inv e := by
    ext; apply (dgHomotopyToCohomology R).map_injective
    rw [← coe_dgHomotopyToCohomologyHomEquiv_apply R X Y, LinearEquiv.apply_symm_apply]; rfl
  right_inv e := by
    ext1; ext1; change (dgHomotopyToCohomology R).map
      ((dgHomotopyToCohomologyHomEquiv R X Y).symm ⟨e.1.hom, e.2⟩) = e.1.hom
    rw [← coe_dgHomotopyToCohomologyHomEquiv_apply R X Y, LinearEquiv.apply_symm_apply]

/-- Equivalence of `H⁰(C) ⥤ H*(C)` when `DGCohomology R n X Y` vanishes for `n ≠ 0`. -/
theorem isEquivalence_dgHomotopyToCohomology_of_subsingleton
    (h : ∀ (X Y : C) (n : ℤ), n ≠ 0 → Subsingleton (DGCohomology R n X Y)) :
    (dgHomotopyToCohomology (C := C) R).IsEquivalence where
  faithful := inferInstance
  full := ⟨fun {X Y} f ↦ by
    let M : ℤ → Type v := fun n ↦
      DGCohomology R n (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y)
    let g : ⨁ n : ℤ, M n := f
    refine ⟨g 0, ?_⟩; change DirectSum.lof R ℤ M 0 (g 0) = g; apply DirectSum.ext; intro n
    by_cases hn : n = 0
    · subst hn; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · have := h (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y) n hn
      exact Subsingleton.elim _ _⟩
  essSurj := ⟨fun Y ↦ ⟨DGHomotopyCategory.of R (DGCohomologyCategory.underlying R Y),
    ⟨eqToIso (DGCohomologyCategory.of_underlying R Y)⟩⟩⟩
end CohomologyCategory
end
end TauCeti
