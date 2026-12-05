module

public import PaperLib.CategoryTheory.DG.Cohomology.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.CategoryTheory.DG.EndAlgebra

/-!
# The Graded Endomorphism Cohomology Algebra of a DG Object

For an object `X` of a differential graded category `C` over a commutative ring `R`, this module
equips the graded endomorphism cohomology `TauCeti.DGCohomologyEnd R X = ⨁ n : ℤ, H^n(C)(X, X)`
with its Keller-signed `ℤ`-graded `R`-algebra structure (`GradedMonoid.GMonoid`, `DirectSum.GRing`,
`DirectSum.GAlgebra`, `GradedAlgebra`), compares its multiplication with categorical composition in
`End (DGCohomologyCategory.of R X)` via the Koszul sign, and establishes the graded `R`-algebra
isomorphism `TauCeti.DGCohomologyEnd.endCohomologyAlgEquiv` with the cohomology algebra
`(DGEnd.isDGAlgebra X).Cohomology` of the endomorphism DG algebra `TauCeti.DGEnd R X`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `TauCeti.DGCohomologyEnd.gOne`, `TauCeti.DGCohomologyEnd.gMul`,
  `TauCeti.DGCohomologyEnd.gOne_def`, `TauCeti.DGCohomologyEnd.gMul_def`,
  `TauCeti.DGCohomologyEnd.gMonoid`, `TauCeti.DGCohomologyEnd.gRing`,
  `TauCeti.DGCohomologyEnd.gAlgebra`
* `TauCeti.DGCohomologyEnd`, `TauCeti.DGCohomologyEnd.lof`,
  `TauCeti.DGCohomologyEnd.lof_mul_lof`, `TauCeti.DGCohomologyEnd.lof_mul_lof_self`,
  `TauCeti.DGCohomologyEnd.one_def`, `TauCeti.DGCohomologyEnd.algebraMap_apply`,
  `TauCeti.DGCohomologyEnd.grading`, `TauCeti.DGCohomologyEnd.lof_mem_grading`,
  `TauCeti.DGCohomologyEnd.mem_grading_iff`, `TauCeti.DGCohomologyEnd.instGradedMonoidGrading`,
  `TauCeti.DGCohomologyEnd.instGradedAlgebra`
* `TauCeti.DGCohomologyEnd.toCatEndLinearEquiv`,
  `TauCeti.DGCohomologyEnd.toCatEndLinearEquiv_lof_asHom`,
  `TauCeti.DGCohomologyEnd.toCatEndLinearEquiv_one`,
  `TauCeti.DGCohomologyEnd.toCatEndLinearEquiv_lof_mul_lof`,
  `TauCeti.DGCohomologyEnd.catEnd_of_homLof_mul`
* `TauCeti.DGCohomologyEnd.lof_mem_dgEnd_cycles_iff`,
  `TauCeti.DGCohomologyEnd.endCohomologyAlgEquiv`,
  `TauCeti.DGCohomologyEnd.endCohomologyAlgEquiv_mk_lof`,
  `TauCeti.DGCohomologyEnd.endCohomologyAlgEquiv_mem_grading_iff`,
  `TauCeti.DGCohomologyEnd.map_cohomologyGrading_endCohomologyAlgEquiv`
-/

public section
open CategoryTheory
open scoped DirectSum BigOperators
universe v u

namespace TauCeti
noncomputable section
section CohomologyEnd
variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]
namespace DGCohomologyEnd
section GAlgebra
variable {R} (X : C)
/-- Unit of the graded endomorphism cohomology monoid of `X`: `dgCohomologyId R X`. -/
instance gOne : GradedMonoid.GOne fun n : ℤ ↦ DGCohomology R n X X where one := dgCohomologyId R X

/-- Keller-signed graded multiplication `[g]_q * [f]_p = (-1)^(q * p) • [dgComp f g]`. -/
instance gMul : GradedMonoid.GMul fun n : ℤ ↦ DGCohomology R n X X where
  mul {q p} g f := (q * p).negOnePow • dgCohomologyComp R p q (q + p) (add_comm p q) f g

/-- Definitional formula for `GradedMonoid.GOne.one` on `DGCohomology R _ X X`. -/
theorem gOne_def :
    (GradedMonoid.GOne.one (A := fun n : ℤ ↦ DGCohomology R n X X)) = dgCohomologyId R X := (rfl)

/-- Definitional formula for Keller-signed graded multiplication on `DGCohomology R _ X X`. -/
theorem gMul_def {q p : ℤ} (g : DGCohomology R q X X) (f : DGCohomology R p X X) :
    (GradedMonoid.GMul.mul (A := fun n : ℤ ↦ DGCohomology R n X X) g f) =
      (q * p).negOnePow • dgCohomologyComp R p q (q + p) (add_comm p q) f g := (rfl)

private theorem mk_zsmul_dgCohomologyComp {p q n n' : ℤ} {s s' : ℤ} (hs : s = s')
    (u : DGCohomology R p X X) (v : DGCohomology R q X X) (h : p + q = n) (h' : p + q = n') :
    GradedMonoid.mk (A := fun k : ℤ ↦ DGCohomology R k X X) n (s • dgCohomologyComp R p q n h u v) =
      GradedMonoid.mk n' (s' • dgCohomologyComp R p q n' h' u v) := by subst hs h h'; rfl

private theorem mk_smul_dgCohomologyId_mul_mk (c : R) {i : ℤ} (x : DGCohomology R i X X) :
    GradedMonoid.mk (A := fun n : ℤ ↦ DGCohomology R n X X) 0 (c • dgCohomologyId R X) *
        GradedMonoid.mk i x = GradedMonoid.mk i (c • x) := by
  rw [GradedMonoid.mk_mul_mk, gMul_def, Units.smul_def, map_smul, ← LinearMap.map_smul₂,
    mk_zsmul_dgCohomologyComp X (s' := 1) (by simp) _ _ _ (add_zero i),
    one_smul, dgCohomologyComp_dgCohomologyId]

private theorem mk_mul_mk_smul_dgCohomologyId (c : R) {i : ℤ} (x : DGCohomology R i X X) :
    GradedMonoid.mk (A := fun n : ℤ ↦ DGCohomology R n X X) i x *
        GradedMonoid.mk 0 (c • dgCohomologyId R X) = GradedMonoid.mk i (c • x) := by
  rw [GradedMonoid.mk_mul_mk, gMul_def, Units.smul_def, LinearMap.map_smul₂, ← map_smul,
    mk_zsmul_dgCohomologyComp X (s' := 1) (by simp) _ _ _ (zero_add i),
    one_smul, dgCohomologyId_dgCohomologyComp]

private theorem mk_mul_mk_mul_mk {i j k : ℤ} (a : DGCohomology R i X X)
    (b : DGCohomology R j X X) (c : DGCohomology R k X X) :
    GradedMonoid.mk (A := fun n : ℤ ↦ DGCohomology R n X X) i a *
        GradedMonoid.mk j b * GradedMonoid.mk k c =
      GradedMonoid.mk i a * (GradedMonoid.mk j b * GradedMonoid.mk k c) := by
  obtain ⟨fa, hfa, rfl⟩ := exists_dgCohomologyClass_eq R a
  obtain ⟨fb, hfb, rfl⟩ := exists_dgCohomologyClass_eq R b
  obtain ⟨fc, hfc, rfl⟩ := exists_dgCohomologyClass_eq R c
  simp only [GradedMonoid.mk_mul_mk, gMul_def, dgCohomologyComp_dgCohomologyClass,
    ← dgCohomologyClass_units_smul]
  have hcast : ∀ {n n' : ℤ} (hn : n = n') (f : DGHom R n X X) (hf : f ∈ dgCyclesDeg R n X X)
      (f' : DGHom R n' X X) (hf' : f' ∈ dgCyclesDeg R n' X X), castDeg R hn f = f' →
      GradedMonoid.mk (A := fun m : ℤ ↦ DGCohomology R m X X) n (dgCohomologyClass R n f hf) =
        GradedMonoid.mk (A := fun m : ℤ ↦ DGCohomology R m X X) n'
          (dgCohomologyClass R n' f' hf') := by
    intro n n' hn f hf f' hf' heq; subst hn; rw [castDeg_self] at heq; subst heq; rfl
  refine hcast (n := (i + j) + k) (n' := i + (j + k)) (by omega) _ _ _ _ ?_
  have hassoc := negOnePow_smul_dgComp_assoc R (X := X) (Y := X) (Z := X)
    (n := (i + j) + k) fc fb fa (add_comm k j) (add_comm j i) (by omega)
  rw [mul_comm i (j + k), mul_comm j k, mul_comm (i + j) k, mul_comm i j, ← hassoc,
    map_zsmul_unit, dgComp_eq_castDeg_dgComp R (X := X) (Y := X) (Z := X) _ fa (add_comm (j + k) i),
    dgComp_eq_castDeg_dgComp R (X := X) (Y := X) (Z := X) _ fa (by omega), castDeg_castDeg]

/-- `GradedMonoid.GMonoid` structure on `fun n ↦ DGCohomology R n X X`. -/
instance gMonoid : GradedMonoid.GMonoid fun n : ℤ ↦ DGCohomology R n X X :=
  { gOne X, gMul X with
    one_mul := fun x ↦ by
      have h := mk_smul_dgCohomologyId_mul_mk X (1 : R) x.2; rwa [one_smul, one_smul] at h
    mul_one := fun x ↦ by
      have h := mk_mul_mk_smul_dgCohomologyId X (1 : R) x.2; rwa [one_smul, one_smul] at h
    mul_assoc := fun a b c ↦ by exact mk_mul_mk_mul_mk X a.2 b.2 c.2 }

/-- `DirectSum.GRing` structure on `fun n ↦ DGCohomology R n X X`. -/
instance gRing : DirectSum.GRing fun n : ℤ ↦ DGCohomology R n X X :=
  { gMonoid X with
    mul_zero := fun _ ↦ by simp [gMul_def]
    zero_mul := fun _ ↦ by simp [gMul_def]
    mul_add := fun _ _ _ ↦ by simp [gMul_def]
    add_mul := fun _ _ _ ↦ by simp [gMul_def]
    natCast := fun n ↦ n • dgCohomologyId R X, natCast_zero := zero_smul _ _
    natCast_succ := fun n ↦ succ_nsmul _ n, intCast := fun n ↦ n • dgCohomologyId R X
    intCast_ofNat := fun n ↦ natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n ↦ negSucc_zsmul _ n }

/-- `DirectSum.GAlgebra` structure on `fun n ↦ DGCohomology R n X X`. -/
instance gAlgebra : DirectSum.GAlgebra R fun n : ℤ ↦ DGCohomology R n X X where
  toFun := (LinearMap.toSpanSingleton R _ (dgCohomologyId R X)).toAddMonoidHom
  map_one := one_smul R (dgCohomologyId R X)
  map_mul r s := by
    exact (congrArg (GradedMonoid.mk 0) (mul_smul r s (dgCohomologyId R X))).trans
      (mk_smul_dgCohomologyId_mul_mk X r (s • dgCohomologyId R X)).symm
  commutes r x := by
    exact (mk_smul_dgCohomologyId_mul_mk X r x.2).trans
      (mk_mul_mk_smul_dgCohomologyId X r x.2).symm
  smul_def r x := by
    exact (mk_smul_dgCohomologyId_mul_mk X r x.2).symm
end GAlgebra
end DGCohomologyEnd
/-- Graded endomorphism cohomology algebra `⨁ n : ℤ, H^n(C)(X, X)` with Keller product. -/
abbrev DGCohomologyEnd (X : C) : Type v := ⨁ n : ℤ, DGCohomology R n X X
namespace DGCohomologyEnd
/-- Direct-sum `R`-linear inclusion of `DGCohomology R n X X` into `DGCohomologyEnd R X`. -/
abbrev lof (X : C) (n : ℤ) : DGCohomology R n X X →ₗ[R] DGCohomologyEnd R X :=
  DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X X) n

/-- Multiplication of homogeneous summands in `DGCohomologyEnd R X` along `p + q = n`. -/
theorem lof_mul_lof {X : C} {p q n : ℤ} (g : DGCohomology R q X X) (f : DGCohomology R p X X)
    (h : p + q = n) : lof R X q g * lof R X p f =
      lof R X n ((p * q).negOnePow • dgCohomologyComp R p q n h f g) := by
  subst h; rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of,
    gMul_def, mul_comm q p, Units.smul_def, Units.smul_def]
  exact DirectSum.of_eq_of_gradedMonoid_eq (mk_zsmul_dgCohomologyComp X rfl f g (add_comm p q) rfl)

/-- Multiplication of homogeneous summands in `DGCohomologyEnd R X` in degree `p + q`. -/
@[simp] theorem lof_mul_lof_self {X : C} (p q : ℤ) (g : DGCohomology R q X X)
    (f : DGCohomology R p X X) : lof R X q g * lof R X p f =
      lof R X (p + q) ((p * q).negOnePow • dgCohomologyComp R p q (p + q) rfl f g) :=
  lof_mul_lof R g f rfl

/-- Definitional formula for the multiplicative identity of `DGCohomologyEnd R X`. -/
theorem one_def (X : C) : (1 : DGCohomologyEnd R X) = lof R X 0 (dgCohomologyId R X) := (rfl)

/-- Formula for `algebraMap R (DGCohomologyEnd R X)` via `lof R X 0`. -/
theorem algebraMap_apply (X : C) (r : R) :
    algebraMap R (DGCohomologyEnd R X) r = lof R X 0 (r • dgCohomologyId R X) := (rfl)

/-- The `ℤ`-grading of `DGCohomologyEnd R X` by its degree-`n` cohomology summands. -/
abbrev grading (X : C) (n : ℤ) : Submodule R (DGCohomologyEnd R X) := LinearMap.range (lof R X n)

/-- Every homogeneous summand `lof R X n u` belongs to `grading R X n`. -/
theorem lof_mem_grading {X : C} {n : ℤ} (u : DGCohomology R n X X) :
    lof R X n u ∈ grading R X n := LinearMap.mem_range_self _ u

/-- An element of `DGCohomologyEnd R X` lies in `grading R X n` iff it is a `lof R X n` image. -/
theorem mem_grading_iff {X : C} {n : ℤ} {a : DGCohomologyEnd R X} :
    a ∈ grading R X n ↔ ∃ u : DGCohomology R n X X, lof R X n u = a := LinearMap.mem_range

/-- `SetLike.GradedMonoid` instance on `DGCohomologyEnd.grading R X`. -/
instance instGradedMonoidGrading (X : C) : SetLike.GradedMonoid (grading R X) where
  one_mem := lof_mem_grading R (dgCohomologyId R X)
  mul_mem := by
    rintro q p _ _ ⟨g, rfl⟩ ⟨f, rfl⟩
    rw [lof_mul_lof R g f (add_comm p q)]; exact lof_mem_grading R _

/-- `GradedAlgebra` instance on `DGCohomologyEnd.grading R X`. -/
instance instGradedAlgebra (X : C) : GradedAlgebra (grading R X) :=
  DirectSum.IsInternal.gradedAlgebra (M := grading R X) <| by
    have heq : grading R X = DirectSum.summand R (fun n : ℤ ↦ DGCohomology R n X X) :=
      funext fun n ↦ (DirectSum.summand_def R _ n).symm
    rw [heq]; exact DirectSum.isInternal_summand

/-- Linear equivalence between `DGCohomologyEnd R X` and `End (DGCohomologyCategory.of R X)`. -/
def toCatEndLinearEquiv (X : C) :
    DGCohomologyEnd R X ≃ₗ[R] End (DGCohomologyCategory.of R X) :=
  (End.linearEquiv (R := R) (X := DGCohomologyCategory.of R X)).symm

/-- Underlying morphism of `toCatEndLinearEquiv R X (lof R X n u)` is `homLof R X X n u`. -/
@[simp] theorem toCatEndLinearEquiv_lof_asHom (X : C) (n : ℤ) (u : DGCohomology R n X X) :
    (toCatEndLinearEquiv R X (lof R X n u)).asHom = DGCohomologyCategory.homLof R X X n u := (rfl)

/-- `toCatEndLinearEquiv R X` sends `1` to `1`. -/
@[simp] theorem toCatEndLinearEquiv_one (X : C) : toCatEndLinearEquiv R X 1 = 1 :=
  CategoryTheory.End.ext (DGCohomologyCategory.homLof_dgCohomologyId R X)

/-- Koszul sign comparison between `DGCohomologyEnd R X` and `End (of R X)`. -/
theorem toCatEndLinearEquiv_lof_mul_lof (X : C) {p q : ℤ}
    (g : DGCohomology R q X X) (f : DGCohomology R p X X) :
    toCatEndLinearEquiv R X (lof R X q g * lof R X p f) =
      (p * q).negOnePow •
        (toCatEndLinearEquiv R X (lof R X q g) * toCatEndLinearEquiv R X (lof R X p f)) := by
  rw [lof_mul_lof_self, map_zsmul_unit (lof R X (p + q)),
    map_zsmul_unit (toCatEndLinearEquiv R X)]
  congr 1; apply CategoryTheory.End.ext
  rw [toCatEndLinearEquiv_lof_asHom, End.mul_asHom, toCatEndLinearEquiv_lof_asHom,
    toCatEndLinearEquiv_lof_asHom, DGCohomologyCategory.homLof_comp_self]

/-- Categorical multiplication of homogeneous summands in `End (DGCohomologyCategory.of R X)`. -/
theorem catEnd_of_homLof_mul (X : C) {p q n : ℤ} (h : p + q = n)
    (g : DGCohomology R q X X) (f : DGCohomology R p X X) :
    End.of (DGCohomologyCategory.homLof R X X q g) *
        End.of (DGCohomologyCategory.homLof R X X p f) =
      End.of (DGCohomologyCategory.homLof R X X n (dgCohomologyComp R p q n h f g)) :=
  CategoryTheory.End.ext (DGCohomologyCategory.homLof_comp R h f g)

/-- A homogeneous endomorphism `lof n f` is a cycle in `DGEnd R X` iff `f ∈ dgCyclesDeg`. -/
theorem lof_mem_dgEnd_cycles_iff {X : C} {n : ℤ} {f : DGHom R n X X} :
    DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f ∈
        (DGEnd.isDGAlgebra (R := R) (X := X)).cycles ↔ f ∈ dgCyclesDeg R n X X := by
  rw [IsDGAlgebra.mem_cycles, DGEnd.differential_lof, mem_dgCyclesDeg]
  exact ⟨fun h ↦ DirectSum.of_injective (n + 1) (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

private lemma component_mem_dgCyclesDeg (X : C)
    (z : (DGEnd.isDGAlgebra (R := R) (X := X)).cycles) (n : ℤ) :
    (z : DGEnd R X) n ∈ dgCyclesDeg R n X X := by
  have h0 : DGEnd.differential R X (z : DGEnd R X) (n + 1) = 0 := by
    rw [(IsDGAlgebra.mem_cycles _).mp z.2]; rfl
  have hcomp : ∀ a : DGEnd R X,
      DGEnd.differential R X a (n + 1) = dgDifferential R n (a n) := fun a ↦ by
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | of k f =>
      rw [← DirectSum.lof_eq_of R, DGEnd.differential_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      by_cases hkn : k = n
      · subst hkn; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn),
          map_zero]
  exact (mem_dgCyclesDeg R).mpr ((hcomp (z : DGEnd R X)).symm.trans h0)

private noncomputable def dgEndCyclesLinearEquiv (X : C) :
    (DGEnd.isDGAlgebra (R := R) (X := X)).cycles ≃ₗ[R] ⨁ n : ℤ, dgCyclesDeg R n X X where
  toFun z := (TauCeti.DirectSum.piSubmoduleEquiv (R := R) (ι := ℤ)
      (M := fun k ↦ DGHom R k X X) (fun n ↦ dgCyclesDeg R n X X)).symm
    ⟨(z : DGEnd R X), (TauCeti.DirectSum.mem_piSubmodule_iff _ _).mpr
      (component_mem_dgCyclesDeg R X z)⟩
  invFun w := ⟨TauCeti.DirectSum.piInclusion (R := R) (ι := ℤ)
      (M := fun k ↦ DGHom R k X X) (fun n ↦ dgCyclesDeg R n X X) w, by
    rw [IsDGAlgebra.mem_cycles]; induction w using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | of n f => rw [← DirectSum.lof_eq_of R, TauCeti.DirectSum.piInclusion_lof,
        DGEnd.differential_lof, (mem_dgCyclesDeg R).mp f.2, map_zero]⟩
  left_inv z := Subtype.ext <| (TauCeti.DirectSum.piSubmoduleEquiv_apply (R := R) (ι := ℤ)
      (M := fun k ↦ DGHom R k X X) (fun n ↦ dgCyclesDeg R n X X) _).symm.trans
    (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))
  right_inv w := by
    let e := TauCeti.DirectSum.piSubmoduleEquiv (R := R) (ι := ℤ)
      (M := fun k ↦ DGHom R k X X) (fun n ↦ dgCyclesDeg R n X X)
    exact e.injective <| Subtype.ext <| (congrArg Subtype.val (e.apply_symm_apply _)).trans
      (TauCeti.DirectSum.piSubmoduleEquiv_apply (R := R) (ι := ℤ)
        (M := fun k ↦ DGHom R k X X) (fun n ↦ dgCyclesDeg R n X X) w).symm
  map_add' x y := by
    apply (TauCeti.DirectSum.piSubmoduleEquiv (R := R) (ι := ℤ)
      (M := fun k ↦ DGHom R k X X) (fun n ↦ dgCyclesDeg R n X X)).injective
    ext1; rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]; rfl
  map_smul' r x := by
    apply (TauCeti.DirectSum.piSubmoduleEquiv (R := R) (ι := ℤ)
      (M := fun k ↦ DGHom R k X X) (fun n ↦ dgCyclesDeg R n X X)).injective
    ext1; rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl

private theorem dgEndCyclesLinearEquiv_symm_lof (X : C) (n : ℤ) (f : dgCyclesDeg R n X X) :
    ((dgEndCyclesLinearEquiv R X).symm
      (DirectSum.lof R ℤ (fun k ↦ dgCyclesDeg R k X X) n f) : DGEnd R X) =
        DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f.1 :=
  TauCeti.DirectSum.piInclusion_lof (R := R) (ι := ℤ) (M := fun k ↦ DGHom R k X X)
    (fun k ↦ dgCyclesDeg R k X X) n f

private theorem dgEndCyclesLinearEquiv_lof (X : C) (n : ℤ) (f : dgCyclesDeg R n X X) :
    dgEndCyclesLinearEquiv R X
      ⟨DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f.1, (lof_mem_dgEnd_cycles_iff R).mpr f.2⟩ =
      DirectSum.lof R ℤ (fun k ↦ dgCyclesDeg R k X X) n f := by
  apply (dgEndCyclesLinearEquiv R X).symm.injective
  rw [LinearEquiv.symm_apply_apply]; ext1; exact (dgEndCyclesLinearEquiv_symm_lof R X n f).symm

private noncomputable def cyclesToCohomologyEndAlgHom (X : C) :
    (DGEnd.isDGAlgebra (R := R) (X := X)).cycles →ₐ[R] DGCohomologyEnd R X :=
  let φ : (DGEnd.isDGAlgebra (R := R) (X := X)).cycles →ₗ[R] DGCohomologyEnd R X :=
    (DirectSum.lmap fun n ↦ dgCohomologyClassLinearMap R n X X).comp
      (dgEndCyclesLinearEquiv R X).toLinearMap
  AlgHom.ofLinearMap φ
    (by
      have hone : (1 : (DGEnd.isDGAlgebra (R := R) (X := X)).cycles) =
          (dgEndCyclesLinearEquiv R X).symm (DirectSum.lof R ℤ (fun k ↦ dgCyclesDeg R k X X) 0
            ⟨dgId R X, (mem_dgCyclesDeg R).mpr (dgDifferential_dgId R X)⟩) :=
        Subtype.ext <| DGEnd.one_def.trans (dgEndCyclesLinearEquiv_symm_lof R X 0
          ⟨dgId R X, (mem_dgCyclesDeg R).mpr (dgDifferential_dgId R X)⟩).symm
      rw [hone]; simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, DirectSum.lmap_lof]
      rw [← dgCohomologyClass_def, ← dgCohomologyId_def, one_def])
    (fun z w ↦ by
      obtain ⟨uz, rfl⟩ := (dgEndCyclesLinearEquiv R X).symm.surjective z
      obtain ⟨uw, rfl⟩ := (dgEndCyclesLinearEquiv R X).symm.surjective w
      induction uz using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, add_mul, ha, hb]
      | of q g =>
        induction uw using DirectSum.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, mul_add, ha, hb]
        | of p f =>
          simp only [← DirectSum.lof_eq_of R]
          have hprod : (dgEndCyclesLinearEquiv R X).symm
                (DirectSum.lof R ℤ (fun k ↦ dgCyclesDeg R k X X) q g) *
              (dgEndCyclesLinearEquiv R X).symm
                (DirectSum.lof R ℤ (fun k ↦ dgCyclesDeg R k X X) p f) =
            (dgEndCyclesLinearEquiv R X).symm
              (DirectSum.lof R ℤ (fun k ↦ dgCyclesDeg R k X X) (p + q)
                ⟨(p * q).negOnePow • dgComp R f.1 g.1 rfl,
                  (dgCyclesDeg R (p + q) X X).toAddSubgroup.zsmul_mem
                    (dgComp_mem_dgCyclesDeg R f.2 g.2 rfl) _⟩) := by
            ext1; rw [Subalgebra.coe_mul, dgEndCyclesLinearEquiv_symm_lof,
              dgEndCyclesLinearEquiv_symm_lof, dgEndCyclesLinearEquiv_symm_lof,
              DGEnd.lof_mul_lof g.1 f.1 rfl]
          rw [hprod]; simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply, DirectSum.lmap_lof, lof_mul_lof_self]
          rw [← dgCohomologyClass_def R p f.1 f.2, ← dgCohomologyClass_def R q g.1 g.2,
            dgCohomologyComp_dgCohomologyClass, ← dgCohomologyClass_units_smul,
            dgCohomologyClass_def])

private theorem cyclesToCohomologyEndAlgHom_lof (X : C) (n : ℤ) (f : DGHom R n X X)
    (hf : f ∈ dgCyclesDeg R n X X) :
    cyclesToCohomologyEndAlgHom R X
      ⟨DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f, (lof_mem_dgEnd_cycles_iff R).mpr hf⟩ =
      lof R X n (dgCohomologyClass R n f hf) := by
  change DirectSum.lmap _ (dgEndCyclesLinearEquiv R X ⟨DirectSum.lof R ℤ _ n f, _⟩) = _
  rw [dgEndCyclesLinearEquiv_lof R X n ⟨f, hf⟩, DirectSum.lmap_lof, ← dgCohomologyClass_def]

private theorem cyclesToCohomologyEndAlgHom_surjective (X : C) :
    Function.Surjective (cyclesToCohomologyEndAlgHom R X) := fun y ↦ by
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨za, rfl⟩ := ha; obtain ⟨zb, rfl⟩ := hb; exact ⟨za + zb, map_add _ _ _⟩
  | of n u =>
    obtain ⟨f, hf, hclass⟩ := exists_dgCohomologyClass_eq R u
    exact ⟨⟨DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f, (lof_mem_dgEnd_cycles_iff R).mpr hf⟩,
      by rw [cyclesToCohomologyEndAlgHom_lof R X n f hf, hclass, DirectSum.lof_eq_of]⟩

private theorem ker_cyclesToCohomologyEndAlgHom (X : C) :
    RingHom.ker (cyclesToCohomologyEndAlgHom R X) =
      (DGEnd.isDGAlgebra (R := R) (X := X)).boundaries.asIdeal := by
  ext z; rw [RingHom.mem_ker, TwoSidedIdeal.mem_asIdeal, IsDGAlgebra.mem_boundaries]
  change DirectSum.lmap _ (dgEndCyclesLinearEquiv R X z) = 0 ↔ _
  rw [DirectSum.ext_iff]; simp only [DirectSum.lmap_apply, DirectSum.zero_apply]
  have hzero_iff :
      (∀ n : ℤ, dgCohomologyClassLinearMap R n X X (dgEndCyclesLinearEquiv R X z n) = 0) ↔
        ∀ n : ℤ, (z : DGEnd R X) n ∈ dgBoundariesDeg R n X X := forall_congr' fun n ↦ by
    let fn := dgEndCyclesLinearEquiv R X z n
    have hfn : (fn : DGHom R n X X) = (z : DGEnd R X) n :=
      TauCeti.DirectSum.piSubmoduleEquiv_symm_apply (R := R) (ι := ℤ)
        (M := fun k ↦ DGHom R k X X) (fun k ↦ dgCyclesDeg R k X X) _ n
    rw [← dgCohomologyClass_def R n fn.1 fn.2, dgCohomologyClass_eq_zero_iff, hfn]
  rw [hzero_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · classical
    rw [← DirectSum.sum_support_of (z : DGEnd R X)]
    refine Submodule.sum_mem (LinearMap.range (DGEnd.differential R X)) fun n _ ↦ ?_
    obtain ⟨b, hb⟩ := (mem_dgBoundariesDeg_iff_castDeg R).mp (h n)
    refine ⟨DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) (n - 1) b, ?_⟩
    rw [DGEnd.differential_lof, ← DirectSum.lof_eq_of R, ← hb]
    have hcast : ∀ {p q : ℤ} (hpq : p = q) (w : DGHom R p X X),
        DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) q (castDeg R hpq w) =
          DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) p w := fun hpq w ↦ by
      subst hpq; rw [castDeg_self]
    exact (hcast (sub_add_cancel n 1) (dgDifferential R (n - 1) b)).symm
  · rintro ⟨a, ha⟩ n; rw [← ha]; clear ha z hzero_iff
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, DirectSum.add_apply]; exact (dgBoundariesDeg R n X X).add_mem hx hy
    | of k b =>
      rw [← DirectSum.lof_eq_of R, DGEnd.differential_lof, DirectSum.lof_eq_of]
      by_cases hkn : k + 1 = n
      · subst hkn; rw [DirectSum.of_eq_same, mem_dgBoundariesDeg_add_one]; exact ⟨b, rfl⟩
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]; exact (dgBoundariesDeg R n X X).zero_mem

/-- Graded `R`-algebra isomorphism `(DGEnd.isDGAlgebra X).Cohomology ≃ₐ[R] DGCohomologyEnd R X`. -/
def endCohomologyAlgEquiv (X : C) :
    (DGEnd.isDGAlgebra (R := R) (X := X)).Cohomology ≃ₐ[R] DGCohomologyEnd R X :=
  (Ideal.quotientEquivAlgOfEq R (ker_cyclesToCohomologyEndAlgHom R X).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (cyclesToCohomologyEndAlgHom_surjective R X))

/-- Evaluation of `endCohomologyAlgEquiv R X` on the class of a homogeneous cycle `lof n f`. -/
@[simp] theorem endCohomologyAlgEquiv_mk_lof (X : C) (n : ℤ) (f : DGHom R n X X)
    (hf : f ∈ dgCyclesDeg R n X X) :
    endCohomologyAlgEquiv R X
      (Ideal.Quotient.mk (DGEnd.isDGAlgebra (R := R) (X := X)).boundaries.asIdeal
        ⟨DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f, (lof_mem_dgEnd_cycles_iff R).mpr hf⟩) =
      lof R X n (dgCohomologyClass R n f hf) := by
  rw [endCohomologyAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk, cyclesToCohomologyEndAlgHom_lof]

/-- `endCohomologyAlgEquiv R X` matches `cohomologyGrading n` with `grading R X n` pointwise. -/
theorem endCohomologyAlgEquiv_mem_grading_iff (X : C) (n : ℤ)
    (x : (DGEnd.isDGAlgebra (R := R) (X := X)).Cohomology) :
    endCohomologyAlgEquiv R X x ∈ grading R X n ↔
      x ∈ (DGEnd.isDGAlgebra (R := R) (X := X)).cohomologyGrading n := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨u, hu⟩ := (mem_grading_iff R).mp hx
    obtain ⟨f, hf, rfl⟩ := exists_dgCohomologyClass_eq R u
    rw [← endCohomologyAlgEquiv_mk_lof R X n f hf] at hu
    have hxeq := (endCohomologyAlgEquiv R X).injective hu; subst hxeq
    exact (DGEnd.isDGAlgebra (R := R) (X := X)).mem_cohomologyGrading.mpr
      ⟨⟨DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f, (lof_mem_dgEnd_cycles_iff R).mpr hf⟩,
        DGEnd.lof_mem_grading f, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := (DGEnd.isDGAlgebra (R := R) (X := X)).mem_cohomologyGrading.mp hx
    obtain ⟨f, hf⟩ := DGEnd.mem_grading_iff.mp hz
    have hfc : f ∈ dgCyclesDeg R n X X := (lof_mem_dgEnd_cycles_iff R).mp (hf.symm ▸ z.2)
    have hzeq : z = ⟨DirectSum.lof R ℤ (fun k ↦ DGHom R k X X) n f,
        (lof_mem_dgEnd_cycles_iff R).mpr hfc⟩ := Subtype.ext hf.symm
    rw [hzeq, endCohomologyAlgEquiv_mk_lof R X n f hfc]; exact lof_mem_grading R _

/-- `endCohomologyAlgEquiv R X` identifies `cohomologyGrading n` with `grading R X n`. -/
theorem map_cohomologyGrading_endCohomologyAlgEquiv (X : C) (n : ℤ) :
    ((DGEnd.isDGAlgebra (R := R) (X := X)).cohomologyGrading n).map
        (endCohomologyAlgEquiv R X).toLinearMap = grading R X n := by
  ext y; rw [Submodule.mem_map]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (endCohomologyAlgEquiv_mem_grading_iff R X n x).mpr hx,
    fun hy ↦ ⟨(endCohomologyAlgEquiv R X).symm y, ?_,
      (endCohomologyAlgEquiv R X).apply_symm_apply y⟩⟩
  rwa [← endCohomologyAlgEquiv_mem_grading_iff R X n, (endCohomologyAlgEquiv R X).apply_symm_apply]
end DGCohomologyEnd
end CohomologyEnd
end
end TauCeti
