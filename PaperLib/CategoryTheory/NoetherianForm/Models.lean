module

public import PaperLib.CategoryTheory.NoetherianForm.Consequences
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Concrete Models and Separating Witnesses for Noetherian Forms

This module constructs the canonical Goswami--Janelidze Noetherian forms
(`CategoryTheory.NoetherianForm`) on the category of groups `GrpCat`, the category of left
`R`-modules `ModuleCat R`, the category of additive commutative groups `AddCommGrpCat`, and the
opposite category `(GrpCat)ᵒᵖ`, and exhibits the symmetric group `Equiv.Perm (Fin 3)` as a
non-abelian separating witness distinguishing normality from conormality.

In `GrpCat`, every subgroup is conormal while normal subgroups in the form sense coincide with
classically normal subgroups (`Subgroup.Normal`), and relative normality agrees with normality in
the ambient subgroup (`(B.subgroupOf A).Normal`). Dually, in `(GrpCat)ᵒᵖ`, every subgroup is
normal while conormal subgroups coincide with classically normal subgroups. In `ModuleCat R` and
`AddCommGrpCat`, every substructure is both normal and conormal. The two-element subgroup generated
by the transposition `(0 1)` in `Equiv.Perm (Fin 3)` separates all three regimes.

## Main declarations

- `GrpCat.subgroupForm`, `GrpCat.noetherianForm`: the canonical subgroup form and Noetherian form
  on `GrpCat.{u}` via `Subgroup`, direct image `Subgroup.map`, and preimage `Subgroup.comap`.
- `GrpCat.noetherianForm_isConormal`, `GrpCat.noetherianForm_isNormal_iff`,
  `GrpCat.noetherianForm_normalTo_iff`, `GrpCat.noetherianForm_isTrivial_iff`,
  `GrpCat.noetherianForm_exact_iff`: concrete characterizations in `GrpCat`.
- `ModuleCat.subgroupForm`, `ModuleCat.noetherianForm`: the canonical subgroup form and
  Noetherian form on `ModuleCat.{v} R` for any unital associative ring `R`, with
  `ModuleCat.noetherianForm_isConormal`, `ModuleCat.noetherianForm_isNormal`, and
  `ModuleCat.noetherianForm_normalTo_iff`.
- `AddCommGrpCat.subgroupForm`, `AddCommGrpCat.noetherianForm`: the canonical subgroup form and
  Noetherian form on `AddCommGrpCat.{u}`.
- `GrpCat.opNoetherianForm`, `GrpCat.opNoetherianForm_isNormal`,
  `GrpCat.opNoetherianForm_isConormal_iff`: the dual Noetherian form on `(GrpCat.{u})ᵒᵖ`.
- `GrpCat.swap01Subgroup`, `GrpCat.isConormal_swap01Subgroup`,
  `GrpCat.not_isNormal_swap01Subgroup`, `GrpCat.op_isNormal_swap01Subgroup`,
  `GrpCat.op_not_isConormal_swap01Subgroup`: separating witness on `Equiv.Perm (Fin 3)`.

## References

- A. Goswami and Z. Janelidze, *Duality in non-abelian algebra IV. Duality for groups and a
  universal isomorphism theorem*, Adv. Math. 349 (2019), 781--812.
- A. Goswami, *Salamander lemma for non-abelian group-like structures*, J. Algebra Appl. 19 (2)
  (2020), 2050022.
-/

@[expose] public section

open CategoryTheory

universe v u

/-! ### The Noetherian form on `GrpCat` -/

namespace GrpCat

/-- The canonical subgroup form on `GrpCat`, equipping each group with its lattice of subgroups and
each homomorphism with direct image `Subgroup.map` and inverse image `Subgroup.comap`. -/
def subgroupForm : SubgroupForm.{u} GrpCat.{u} where
  Sub G := Subgroup G
  instLattice _ := inferInstance
  instBoundedOrder _ := inferInstance
  dir f S := S.map f.hom
  inv f T := T.comap f.hom
  gc f := Subgroup.gc_map_comap f.hom
  dir_id _ S := Subgroup.map_id S
  dir_comp f g S := (S.map_map g.hom f.hom).symm

@[simp]
lemma subgroupForm_sub (G : GrpCat.{u}) : subgroupForm.Sub G = Subgroup G :=
  rfl

@[simp]
lemma subgroupForm_dir {G H : GrpCat.{u}} (f : G ⟶ H) (S : Subgroup G) :
    subgroupForm.dir f S = S.map f.hom :=
  rfl

@[simp]
lemma subgroupForm_inv {G H : GrpCat.{u}} (f : G ⟶ H) (T : Subgroup H) :
    subgroupForm.inv f T = T.comap f.hom :=
  rfl

@[simp]
lemma subgroupForm_im {G H : GrpCat.{u}} (f : G ⟶ H) :
    subgroupForm.im f = f.hom.range := by
  change Subgroup.map f.hom ⊤ = f.hom.range
  exact (MonoidHom.range_eq_map f.hom).symm

@[simp]
lemma subgroupForm_ker {G H : GrpCat.{u}} (f : G ⟶ H) :
    subgroupForm.ker f = f.hom.ker :=
  rfl

/-- Every subgroup inclusion `S.subtype` is an embedding of `S` in `GrpCat.subgroupForm`. -/
lemma isEmbeddingOf_subtype {G : GrpCat.{u}} (S : Subgroup G) :
    subgroupForm.IsEmbeddingOf (GrpCat.ofHom S.subtype) S := by
  refine ⟨?_, fun {U} f hf ↦ ?_⟩
  · change Subgroup.map (GrpCat.ofHom S.subtype).hom ⊤ ≤ S
    rw [← MonoidHom.range_eq_map, hom_ofHom, Subgroup.range_subtype]
  · change Subgroup.map f.hom ⊤ ≤ S at hf
    rw [← MonoidHom.range_eq_map] at hf
    refine ⟨GrpCat.ofHom (f.hom.codRestrict S (fun x ↦ hf ⟨x, rfl⟩)), ?_, ?_⟩
    · ext x
      rfl
    · intro u hu
      ext x
      exact congrArg (fun k : U ⟶ G ↦ k x) hu

/-- Every subgroup of a group is conormal in `GrpCat.subgroupForm`. -/
lemma isConormal_of_subgroup {G : GrpCat.{u}} (S : Subgroup G) :
    subgroupForm.IsConormal S :=
  ⟨GrpCat.of S, GrpCat.ofHom S.subtype, by
    change S = Subgroup.map (GrpCat.ofHom S.subtype).hom ⊤
    rw [← MonoidHom.range_eq_map, hom_ofHom, Subgroup.range_subtype]⟩

/-- A subgroup of `G` is normal in `GrpCat.subgroupForm` if and only if it is `Subgroup.Normal`. -/
lemma isNormal_iff_subgroupNormal {G : GrpCat.{u}} (S : Subgroup G) :
    subgroupForm.IsNormal S ↔ S.Normal := by
  constructor
  · rintro ⟨H, f, rfl⟩
    rw [subgroupForm_ker]
    infer_instance
  · intro hS
    exact ⟨GrpCat.of (G ⧸ S), GrpCat.ofHom (QuotientGroup.mk' S),
      by rw [subgroupForm_ker, hom_ofHom, QuotientGroup.ker_mk']⟩

/-- The quotient homomorphism `QuotientGroup.mk' S` is a projection of a normal subgroup `S` in
`GrpCat.subgroupForm`. -/
lemma isProjectionOf_mk' {G : GrpCat.{u}} (S : Subgroup G) [S.Normal] :
    subgroupForm.IsProjectionOf (GrpCat.ofHom (QuotientGroup.mk' S)) S := by
  refine ⟨?_, fun {V} g hg ↦ ?_⟩
  · change S ≤ (GrpCat.ofHom (QuotientGroup.mk' S)).hom.ker
    rw [hom_ofHom, QuotientGroup.ker_mk']
  · change S ≤ g.hom.ker at hg
    refine ⟨GrpCat.ofHom (QuotientGroup.lift S g.hom (fun x hx ↦ hg hx)), ?_, ?_⟩
    · ext x
      rfl
    · intro v hv
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro q
      induction q using QuotientGroup.induction_on with
      | H x => exact congrArg (fun k : G ⟶ V ↦ k x) hv

/-- The canonical Goswami--Janelidze Noetherian form on the category of groups `GrpCat`. -/
noncomputable def noetherianForm : NoetherianForm.{u} GrpCat.{u} :=
  NoetherianForm.mkOfSomeFactorization subgroupForm
    (fun {G H} f B ↦ by
      let B' : Subgroup H := B
      change (B'.comap f.hom).map f.hom = B' ⊓ Subgroup.map f.hom ⊤
      rw [← MonoidHom.range_eq_map, Subgroup.map_comap_eq, inf_comm])
    (fun {G H} f A ↦ by
      let A' : Subgroup G := A
      change (A'.map f.hom).comap f.hom = A' ⊔ f.hom.ker
      exact Subgroup.comap_map_eq f.hom A')
    (fun {G} {S} _ ↦ by
      let S' : Subgroup G := S
      exact ⟨GrpCat.of S', GrpCat.ofHom S'.subtype, isEmbeddingOf_subtype S'⟩)
    (fun {G} {S} hS ↦ by
      let S' : Subgroup G := S
      have hN : S'.Normal := (isNormal_iff_subgroupNormal S').mp hS
      exact ⟨GrpCat.of (G ⧸ S'), GrpCat.ofHom (QuotientGroup.mk' S'),
        isProjectionOf_mk' S'⟩)
    (fun {G H} f ↦ by
      let h : GrpCat.of (G ⧸ f.hom.ker) ≅ GrpCat.of f.hom.range :=
        (QuotientGroup.quotientKerEquivRange f.hom).toGrpIso
      refine ⟨GrpCat.of f.hom.range, GrpCat.of (G ⧸ f.hom.ker),
        GrpCat.ofHom f.hom.range.subtype, GrpCat.ofHom (QuotientGroup.mk' f.hom.ker), h,
        ?_, ?_, ?_⟩
      · simpa [subgroupForm_im] using isEmbeddingOf_subtype f.hom.range
      · simpa [subgroupForm_ker] using isProjectionOf_mk' f.hom.ker
      · ext x
        rfl)
    (fun {G} {A B} hA hB ↦ by
      let A' : Subgroup G := A
      let B' : Subgroup G := B
      have hA' : A'.Normal := (isNormal_iff_subgroupNormal A').mp hA
      have hB' : B'.Normal := (isNormal_iff_subgroupNormal B').mp hB
      exact (isNormal_iff_subgroupNormal (A' ⊔ B')).mpr inferInstance)
    (fun {G} {A B} _ _ ↦ by
      let A' : Subgroup G := A
      let B' : Subgroup G := B
      exact isConormal_of_subgroup (A' ⊓ B'))

lemma noetherianForm_toSubgroupForm :
    noetherianForm.{u}.toSubgroupForm = subgroupForm.{u} :=
  rfl

@[simp]
lemma noetherianForm_im {G H : GrpCat.{u}} (f : G ⟶ H) :
    noetherianForm.im f = f.hom.range :=
  subgroupForm_im f

@[simp]
lemma noetherianForm_ker {G H : GrpCat.{u}} (f : G ⟶ H) :
    noetherianForm.ker f = f.hom.ker :=
  subgroupForm_ker f

/-- Every subgroup is conormal in `GrpCat.noetherianForm`. -/
@[simp]
lemma noetherianForm_isConormal {G : GrpCat.{u}} (S : Subgroup G) :
    noetherianForm.IsConormal S :=
  isConormal_of_subgroup S

/-- Normality in `GrpCat.noetherianForm` is equivalent to `Subgroup.Normal`. -/
@[simp]
lemma noetherianForm_isNormal_iff {G : GrpCat.{u}} (S : Subgroup G) :
    noetherianForm.IsNormal S ↔ S.Normal :=
  isNormal_iff_subgroupNormal S

/-- Every subgroup inclusion `S.subtype` is an embedding of `S` in `GrpCat.noetherianForm`. -/
lemma noetherianForm_isEmbeddingOf_subtype {G : GrpCat.{u}} (S : Subgroup G) :
    noetherianForm.IsEmbeddingOf (GrpCat.ofHom S.subtype) S :=
  isEmbeddingOf_subtype S

/-- Every quotient map `QuotientGroup.mk' S` is a projection of `S` in `GrpCat.noetherianForm`. -/
lemma noetherianForm_isProjectionOf_mk' {G : GrpCat.{u}} (S : Subgroup G) [S.Normal] :
    noetherianForm.IsProjectionOf (GrpCat.ofHom (QuotientGroup.mk' S)) S :=
  isProjectionOf_mk' S

/-- Relative normality `B ◁ A` in `GrpCat.noetherianForm` coincides with `B ≤ A` and classical
normality of `B` inside `A`. -/
@[simp]
lemma noetherianForm_normalTo_iff {G : GrpCat.{u}} (B A : Subgroup G) :
    noetherianForm.NormalTo B A ↔ B ≤ A ∧ (B.subgroupOf A).Normal := by
  refine (noetherianForm.normalTo_iff_of_isEmbeddingOf (B := B) (noetherianForm_isConormal A)
    (noetherianForm_isEmbeddingOf_subtype A)).trans ?_
  exact and_congr_right (fun _ ↦ noetherianForm_isNormal_iff (G := GrpCat.of A) (B.subgroupOf A))

/-- Trivial objects in `GrpCat.noetherianForm` are precisely subsingleton groups. -/
@[simp]
lemma noetherianForm_isTrivial_iff (G : GrpCat.{u}) :
    noetherianForm.IsTrivial G ↔ Subsingleton G := by
  refine (SubgroupForm.isTrivial_iff (F := noetherianForm.toSubgroupForm) G).trans ?_
  change (⊥ : Subgroup G) = ⊤ ↔ Subsingleton G
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    have hab : a * b⁻¹ ∈ (⊥ : Subgroup G) := by
      rw [h]
      trivial
    exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp hab)
  · intro _
    exact Subsingleton.elim _ _

/-- Exactness in `GrpCat.noetherianForm` is equality of `MonoidHom.range` and `MonoidHom.ker`. -/
@[simp]
lemma noetherianForm_exact_iff {G H I : GrpCat.{u}} (f : G ⟶ H) (g : H ⟶ I) :
    noetherianForm.Exact f g ↔ f.hom.range = g.hom.ker := by
  refine (SubgroupForm.exact_iff (F := noetherianForm.toSubgroupForm) f g).trans ?_
  rw [noetherianForm_im, noetherianForm_ker]
  rfl

/-- The dual Noetherian form on `(GrpCat.{u})ᵒᵖ`. -/
noncomputable def opNoetherianForm : NoetherianForm.{u} (GrpCat.{u})ᵒᵖ :=
  noetherianForm.op

/-- Definitional unfolding of `GrpCat.opNoetherianForm`. -/
lemma opNoetherianForm_def : opNoetherianForm.{u} = noetherianForm.{u}.op :=
  rfl

/-- Every subgroup is normal in `GrpCat.opNoetherianForm`. -/
@[simp]
lemma opNoetherianForm_isNormal {X : (GrpCat.{u})ᵒᵖ} (S : Subgroup X.unop) :
    opNoetherianForm.IsNormal (G := X) (OrderDual.toDual S) :=
  (SubgroupForm.op_isNormal_iff (F := noetherianForm.toSubgroupForm) (S := S)).mpr
    (noetherianForm_isConormal S)

/-- A subgroup is conormal in `GrpCat.opNoetherianForm` if and only if its underlying subgroup is
`Subgroup.Normal`. -/
@[simp]
lemma opNoetherianForm_isConormal_iff {X : (GrpCat.{u})ᵒᵖ} (S : Subgroup X.unop) :
    opNoetherianForm.IsConormal (G := X) (OrderDual.toDual S) ↔ S.Normal :=
  (SubgroupForm.op_isConormal_iff (F := noetherianForm.toSubgroupForm) (S := S)).trans
    (noetherianForm_isNormal_iff S)

/-- The two-element subgroup `⟨(0 1)⟩` of the symmetric group `Equiv.Perm (Fin 3)`. -/
def swap01Subgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

/-- In `GrpCat.noetherianForm`, `swap01Subgroup` is conormal. -/
theorem isConormal_swap01Subgroup :
    noetherianForm.IsConormal (G := GrpCat.of (Equiv.Perm (Fin 3))) swap01Subgroup :=
  noetherianForm_isConormal (G := GrpCat.of (Equiv.Perm (Fin 3))) swap01Subgroup

/-- In `GrpCat.noetherianForm`, `swap01Subgroup` is not normal, separating conormality from
normality in `GrpCat`. -/
theorem not_isNormal_swap01Subgroup :
    ¬ noetherianForm.IsNormal (G := GrpCat.of (Equiv.Perm (Fin 3))) swap01Subgroup := by
  rw [noetherianForm_isNormal_iff (G := GrpCat.of (Equiv.Perm (Fin 3)))]
  intro hN
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ swap01Subgroup :=
    Subgroup.mem_zpowers (Equiv.swap (0 : Fin 3) 1)
  have hconj :
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∈
        swap01Subgroup :=
    hN.conj_mem _ hmem (Equiv.swap (0 : Fin 3) 2)
  have hnot :
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∉
        swap01Subgroup := by
    rw [swap01Subgroup, Subgroup.mem_zpowers_iff]
    rintro ⟨k, hk⟩
    have h2 :
        (Equiv.swap (0 : Fin 3) 1 ^ k) 2 = 2 := by
      have hfix : ∀ n : ℕ, (Equiv.swap (0 : Fin 3) 1 ^ n) 2 = 2 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.swap_apply_of_ne_of_ne] <;> decide
      cases k with
      | ofNat n => exact hfix n
      | negSucc n =>
        rw [zpow_negSucc]
        exact (Equiv.Perm.eq_inv_iff_eq.mpr (hfix (n + 1))).symm
    have hlhs :
        (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
          (Equiv.swap (0 : Fin 3) 2)⁻¹) 2 = 1 := by
      decide
    rw [← hk, h2] at hlhs
    exact absurd hlhs (by decide)
  exact hnot hconj

/-- In `GrpCat.opNoetherianForm`, `swap01Subgroup` is normal. -/
theorem op_isNormal_swap01Subgroup :
    opNoetherianForm.IsNormal (G := Opposite.op (GrpCat.of (Equiv.Perm (Fin 3))))
      (OrderDual.toDual swap01Subgroup) :=
  opNoetherianForm_isNormal (X := Opposite.op (GrpCat.of (Equiv.Perm (Fin 3)))) swap01Subgroup

/-- In `GrpCat.opNoetherianForm`, `swap01Subgroup` is not conormal, separating normality from
conormality in `(GrpCat)ᵒᵖ`. -/
theorem op_not_isConormal_swap01Subgroup :
    ¬ opNoetherianForm.IsConormal (G := Opposite.op (GrpCat.of (Equiv.Perm (Fin 3))))
      (OrderDual.toDual swap01Subgroup) := by
  rw [opNoetherianForm_isConormal_iff (X := Opposite.op (GrpCat.of (Equiv.Perm (Fin 3))))]
  intro hN
  exact not_isNormal_swap01Subgroup
    ((noetherianForm_isNormal_iff (G := GrpCat.of (Equiv.Perm (Fin 3))) swap01Subgroup).mpr hN)

end GrpCat

/-! ### The Noetherian form on `ModuleCat R` -/

namespace ModuleCat

section

variable (R : Type u) [Ring R]

/-- The canonical subgroup form on `ModuleCat.{v} R`, equipping each module with its lattice of
`R`-submodules and each `R`-linear map with direct image `Submodule.map` and preimage
`Submodule.comap`. -/
def subgroupForm : SubgroupForm.{v} (ModuleCat.{v} R) where
  Sub M := Submodule R M
  instLattice _ := inferInstance
  instBoundedOrder _ := inferInstance
  dir f S := S.map f.hom
  inv f T := T.comap f.hom
  gc f := Submodule.gc_map_comap f.hom
  dir_id _ S := Submodule.map_id S
  dir_comp f g S := Submodule.map_comp f.hom g.hom S

@[simp]
lemma subgroupForm_sub (M : ModuleCat.{v} R) : (subgroupForm.{v} R).Sub M = Submodule R M :=
  rfl

@[simp]
lemma subgroupForm_dir {M N : ModuleCat.{v} R} (f : M ⟶ N) (S : Submodule R M) :
    (subgroupForm.{v} R).dir f S = S.map f.hom :=
  rfl

@[simp]
lemma subgroupForm_inv {M N : ModuleCat.{v} R} (f : M ⟶ N) (T : Submodule R N) :
    (subgroupForm.{v} R).inv f T = T.comap f.hom :=
  rfl

@[simp]
lemma subgroupForm_im {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    (subgroupForm.{v} R).im f = LinearMap.range f.hom := by
  change Submodule.map f.hom ⊤ = LinearMap.range f.hom
  exact (LinearMap.range_eq_map f.hom).symm

@[simp]
lemma subgroupForm_ker {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    (subgroupForm.{v} R).ker f = LinearMap.ker f.hom :=
  rfl

/-- Every submodule inclusion `S.subtype` is an embedding of `S` in `ModuleCat.subgroupForm R`. -/
lemma isEmbeddingOf_subtype {M : ModuleCat.{v} R} (S : Submodule R M) :
    (subgroupForm.{v} R).IsEmbeddingOf (ModuleCat.ofHom S.subtype) S := by
  refine ⟨?_, fun {U} f hf ↦ ?_⟩
  · change Submodule.map (ModuleCat.ofHom S.subtype).hom ⊤ ≤ S
    rw [← LinearMap.range_eq_map, hom_ofHom, Submodule.range_subtype]
  · change Submodule.map f.hom ⊤ ≤ S at hf
    rw [← LinearMap.range_eq_map] at hf
    refine ⟨ModuleCat.ofHom (f.hom.codRestrict S (fun x ↦ hf ⟨x, rfl⟩)), ?_, ?_⟩
    · ext x
      rfl
    · intro u hu
      ext x
      exact congrArg (fun k : U ⟶ M ↦ k x) hu

/-- Every quotient map `S.mkQ` is a projection of `S` in `ModuleCat.subgroupForm R`. -/
lemma isProjectionOf_mkQ {M : ModuleCat.{v} R} (S : Submodule R M) :
    (subgroupForm.{v} R).IsProjectionOf (ModuleCat.ofHom S.mkQ) S := by
  refine ⟨?_, fun {V} g hg ↦ ?_⟩
  · change S ≤ LinearMap.ker (ModuleCat.ofHom S.mkQ).hom
    rw [hom_ofHom, Submodule.ker_mkQ]
  · change S ≤ LinearMap.ker g.hom at hg
    refine ⟨ModuleCat.ofHom (S.liftQ g.hom hg), ?_, ?_⟩
    · ext x
      rfl
    · intro v hv
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x => exact congrArg (fun k : M ⟶ V ↦ k x) hv

/-- The canonical Goswami--Janelidze Noetherian form on `ModuleCat.{v} R`. -/
noncomputable def noetherianForm : NoetherianForm.{v} (ModuleCat.{v} R) :=
  NoetherianForm.mkOfSomeFactorization (subgroupForm.{v} R)
    (fun {M N} f B ↦ by
      let B' : Submodule R N := B
      change (B'.comap f.hom).map f.hom = B' ⊓ Submodule.map f.hom ⊤
      rw [← LinearMap.range_eq_map, Submodule.map_comap_eq, inf_comm])
    (fun {M N} f A ↦ by
      let A' : Submodule R M := A
      change (A'.map f.hom).comap f.hom = A' ⊔ LinearMap.ker f.hom
      exact Submodule.comap_map_eq f.hom A')
    (fun {M} {S} _ ↦ by
      let S' : Submodule R M := S
      exact ⟨ModuleCat.of R S', ModuleCat.ofHom S'.subtype, isEmbeddingOf_subtype R S'⟩)
    (fun {M} {S} _ ↦ by
      let S' : Submodule R M := S
      exact ⟨ModuleCat.of R (M ⧸ S'), ModuleCat.ofHom S'.mkQ, isProjectionOf_mkQ R S'⟩)
    (fun {M N} f ↦ by
      let h : ModuleCat.of R (M ⧸ LinearMap.ker f.hom) ≅
          ModuleCat.of R (LinearMap.range f.hom) :=
        f.hom.quotKerEquivRange.toModuleIso
      refine ⟨ModuleCat.of R (LinearMap.range f.hom),
        ModuleCat.of R (M ⧸ LinearMap.ker f.hom),
        ModuleCat.ofHom (LinearMap.range f.hom).subtype,
        ModuleCat.ofHom (LinearMap.ker f.hom).mkQ, h, ?_, ?_, ?_⟩
      · simpa [subgroupForm_im] using isEmbeddingOf_subtype R (LinearMap.range f.hom)
      · simpa [subgroupForm_ker] using isProjectionOf_mkQ R (LinearMap.ker f.hom)
      · ext x
        rfl)
    (fun {M} {A B} _ _ ↦ by
      let A' : Submodule R M := A
      let B' : Submodule R M := B
      exact ⟨ModuleCat.of R (M ⧸ (A' ⊔ B')), ModuleCat.ofHom (A' ⊔ B').mkQ, by
        change A' ⊔ B' = LinearMap.ker (ModuleCat.ofHom (A' ⊔ B').mkQ).hom
        rw [hom_ofHom, Submodule.ker_mkQ]⟩)
    (fun {M} {A B} _ _ ↦ by
      let A' : Submodule R M := A
      let B' : Submodule R M := B
      exact ⟨ModuleCat.of R (↥(A' ⊓ B')), ModuleCat.ofHom (A' ⊓ B').subtype, by
        change A' ⊓ B' = Submodule.map (ModuleCat.ofHom (A' ⊓ B').subtype).hom ⊤
        rw [← LinearMap.range_eq_map, hom_ofHom, Submodule.range_subtype]⟩)

variable {R}

lemma noetherianForm_toSubgroupForm :
    (noetherianForm.{v} R).toSubgroupForm = subgroupForm.{v} R :=
  rfl

@[simp]
lemma noetherianForm_im {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    (noetherianForm.{v} R).im f = LinearMap.range f.hom :=
  subgroupForm_im R f

@[simp]
lemma noetherianForm_ker {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    (noetherianForm.{v} R).ker f = LinearMap.ker f.hom :=
  subgroupForm_ker R f

/-- Every submodule is conormal in `ModuleCat.noetherianForm R`. -/
@[simp]
lemma noetherianForm_isConormal {M : ModuleCat.{v} R} (S : Submodule R M) :
    (noetherianForm.{v} R).IsConormal S :=
  ⟨ModuleCat.of R S, ModuleCat.ofHom S.subtype, by
    change S = Submodule.map (ModuleCat.ofHom S.subtype).hom ⊤
    rw [← LinearMap.range_eq_map, hom_ofHom, Submodule.range_subtype]⟩

/-- Every submodule is normal in `ModuleCat.noetherianForm R`. -/
@[simp]
lemma noetherianForm_isNormal {M : ModuleCat.{v} R} (S : Submodule R M) :
    (noetherianForm.{v} R).IsNormal S :=
  ⟨ModuleCat.of R (M ⧸ S), ModuleCat.ofHom S.mkQ,
    by rw [noetherianForm_ker, hom_ofHom, Submodule.ker_mkQ]⟩

/-- Every submodule inclusion `S.subtype` is an embedding of `S` in `ModuleCat.noetherianForm R`. -/
lemma noetherianForm_isEmbeddingOf_subtype {M : ModuleCat.{v} R} (S : Submodule R M) :
    (noetherianForm.{v} R).IsEmbeddingOf (ModuleCat.ofHom S.subtype) S :=
  isEmbeddingOf_subtype R S

/-- Every quotient map `S.mkQ` is a projection of `S` in `ModuleCat.noetherianForm R`. -/
lemma noetherianForm_isProjectionOf_mkQ {M : ModuleCat.{v} R} (S : Submodule R M) :
    (noetherianForm.{v} R).IsProjectionOf (ModuleCat.ofHom S.mkQ) S :=
  isProjectionOf_mkQ R S

/-- Relative normality `B ◁ A` in `ModuleCat.noetherianForm R` holds if and only if `B ≤ A`. -/
@[simp]
lemma noetherianForm_normalTo_iff {M : ModuleCat.{v} R} (B A : Submodule R M) :
    (noetherianForm.{v} R).NormalTo B A ↔ B ≤ A := by
  refine ((noetherianForm.{v} R).normalTo_iff_of_isEmbeddingOf (B := B)
    (noetherianForm_isConormal A) (noetherianForm_isEmbeddingOf_subtype A)).trans ?_
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, noetherianForm_isNormal _⟩⟩

/-- Trivial objects in `ModuleCat.noetherianForm R` are precisely subsingleton modules. -/
@[simp]
lemma noetherianForm_isTrivial_iff (M : ModuleCat.{v} R) :
    (noetherianForm.{v} R).IsTrivial M ↔ Subsingleton M := by
  refine (SubgroupForm.isTrivial_iff (F := (noetherianForm.{v} R).toSubgroupForm) M).trans ?_
  change (⊥ : Submodule R M) = ⊤ ↔ Subsingleton M
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    have hab : a - b ∈ (⊥ : Submodule R M) := by
      rw [h]
      trivial
    exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hab)
  · intro _
    exact Subsingleton.elim _ _

/-- Exactness in `ModuleCat.noetherianForm R` is equality of `LinearMap.range` and
`LinearMap.ker`. -/
@[simp]
lemma noetherianForm_exact_iff {M N P : ModuleCat.{v} R} (f : M ⟶ N) (g : N ⟶ P) :
    (noetherianForm.{v} R).Exact f g ↔ LinearMap.range f.hom = LinearMap.ker g.hom := by
  refine (SubgroupForm.exact_iff (F := (noetherianForm.{v} R).toSubgroupForm) f g).trans ?_
  rw [noetherianForm_im, noetherianForm_ker]
  rfl

end

end ModuleCat

/-! ### The Noetherian form on `AddCommGrpCat` -/

namespace AddCommGrpCat

/-- The canonical subgroup form on `AddCommGrpCat`. -/
def subgroupForm : SubgroupForm.{u} AddCommGrpCat.{u} where
  Sub G := AddSubgroup G
  instLattice _ := inferInstance
  instBoundedOrder _ := inferInstance
  dir f S := S.map f.hom
  inv f T := T.comap f.hom
  gc f := AddSubgroup.gc_map_comap f.hom
  dir_id _ S := AddSubgroup.map_id S
  dir_comp f g S := (S.map_map g.hom f.hom).symm

@[simp]
lemma subgroupForm_sub (G : AddCommGrpCat.{u}) : subgroupForm.Sub G = AddSubgroup G :=
  rfl

@[simp]
lemma subgroupForm_dir {G H : AddCommGrpCat.{u}} (f : G ⟶ H) (S : AddSubgroup G) :
    subgroupForm.dir f S = S.map f.hom :=
  rfl

@[simp]
lemma subgroupForm_inv {G H : AddCommGrpCat.{u}} (f : G ⟶ H) (T : AddSubgroup H) :
    subgroupForm.inv f T = T.comap f.hom :=
  rfl

@[simp]
lemma subgroupForm_im {G H : AddCommGrpCat.{u}} (f : G ⟶ H) :
    subgroupForm.im f = f.hom.range := by
  change AddSubgroup.map f.hom ⊤ = f.hom.range
  exact (AddMonoidHom.range_eq_map f.hom).symm

@[simp]
lemma subgroupForm_ker {G H : AddCommGrpCat.{u}} (f : G ⟶ H) :
    subgroupForm.ker f = f.hom.ker :=
  rfl

/-- Every subgroup inclusion `S.subtype` is an embedding of `S` in `AddCommGrpCat.subgroupForm`. -/
lemma isEmbeddingOf_subtype {G : AddCommGrpCat.{u}} (S : AddSubgroup G) :
    subgroupForm.IsEmbeddingOf (AddCommGrpCat.ofHom S.subtype) S := by
  refine ⟨?_, fun {U} f hf ↦ ?_⟩
  · change AddSubgroup.map (AddCommGrpCat.ofHom S.subtype).hom ⊤ ≤ S
    rw [← AddMonoidHom.range_eq_map, hom_ofHom, AddSubgroup.range_subtype]
  · change AddSubgroup.map f.hom ⊤ ≤ S at hf
    rw [← AddMonoidHom.range_eq_map] at hf
    refine ⟨AddCommGrpCat.ofHom (f.hom.codRestrict S (fun x ↦ hf ⟨x, rfl⟩)), ?_, ?_⟩
    · ext x
      rfl
    · intro u hu
      ext x
      exact congrArg (fun k : U ⟶ G ↦ k x) hu

/-- Every quotient map `QuotientAddGroup.mk' S` is a projection of `S` in
`AddCommGrpCat.subgroupForm`. -/
lemma isProjectionOf_mk' {G : AddCommGrpCat.{u}} (S : AddSubgroup G) :
    subgroupForm.IsProjectionOf (AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)) S := by
  refine ⟨?_, fun {V} g hg ↦ ?_⟩
  · change S ≤ (AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)).hom.ker
    rw [hom_ofHom, QuotientAddGroup.ker_mk']
  · change S ≤ g.hom.ker at hg
    refine ⟨AddCommGrpCat.ofHom (QuotientAddGroup.lift S g.hom (fun x hx ↦ hg hx)), ?_, ?_⟩
    · ext x
      rfl
    · intro v hv
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x => exact congrArg (fun k : G ⟶ V ↦ k x) hv

/-- The canonical Goswami--Janelidze Noetherian form on `AddCommGrpCat`. -/
noncomputable def noetherianForm : NoetherianForm.{u} AddCommGrpCat.{u} :=
  NoetherianForm.mkOfSomeFactorization subgroupForm
    (fun {G H} f B ↦ by
      let B' : AddSubgroup H := B
      change (B'.comap f.hom).map f.hom = B' ⊓ AddSubgroup.map f.hom ⊤
      rw [← AddMonoidHom.range_eq_map, AddSubgroup.map_comap_eq, inf_comm])
    (fun {G H} f A ↦ by
      let A' : AddSubgroup G := A
      change (A'.map f.hom).comap f.hom = A' ⊔ f.hom.ker
      exact AddSubgroup.comap_map_eq f.hom A')
    (fun {G} {S} _ ↦ by
      let S' : AddSubgroup G := S
      exact ⟨AddCommGrpCat.of S', AddCommGrpCat.ofHom S'.subtype, isEmbeddingOf_subtype S'⟩)
    (fun {G} {S} _ ↦ by
      let S' : AddSubgroup G := S
      exact ⟨AddCommGrpCat.of (G ⧸ S'), AddCommGrpCat.ofHom (QuotientAddGroup.mk' S'),
        isProjectionOf_mk' S'⟩)
    (fun {G H} f ↦ by
      let h : AddCommGrpCat.of (G ⧸ f.hom.ker) ≅ AddCommGrpCat.of f.hom.range :=
        (QuotientAddGroup.quotientKerEquivRange f.hom).toAddCommGrpIso
      refine ⟨AddCommGrpCat.of f.hom.range, AddCommGrpCat.of (G ⧸ f.hom.ker),
        AddCommGrpCat.ofHom f.hom.range.subtype,
        AddCommGrpCat.ofHom (QuotientAddGroup.mk' f.hom.ker), h, ?_, ?_, ?_⟩
      · simpa [subgroupForm_im] using isEmbeddingOf_subtype f.hom.range
      · simpa [subgroupForm_ker] using isProjectionOf_mk' f.hom.ker
      · ext x
        rfl)
    (fun {G} {A B} _ _ ↦ by
      let A' : AddSubgroup G := A
      let B' : AddSubgroup G := B
      exact ⟨AddCommGrpCat.of (G ⧸ (A' ⊔ B')),
        AddCommGrpCat.ofHom (QuotientAddGroup.mk' (A' ⊔ B')), by
          change A' ⊔ B' = (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (A' ⊔ B'))).hom.ker
          rw [hom_ofHom, QuotientAddGroup.ker_mk']⟩)
    (fun {G} {A B} _ _ ↦ by
      let A' : AddSubgroup G := A
      let B' : AddSubgroup G := B
      exact ⟨AddCommGrpCat.of (↥(A' ⊓ B')), AddCommGrpCat.ofHom (A' ⊓ B').subtype, by
        change A' ⊓ B' = AddSubgroup.map (AddCommGrpCat.ofHom (A' ⊓ B').subtype).hom ⊤
        rw [← AddMonoidHom.range_eq_map, hom_ofHom, AddSubgroup.range_subtype]⟩)

lemma noetherianForm_toSubgroupForm :
    noetherianForm.{u}.toSubgroupForm = subgroupForm.{u} :=
  rfl

@[simp]
lemma noetherianForm_im {G H : AddCommGrpCat.{u}} (f : G ⟶ H) :
    noetherianForm.im f = f.hom.range :=
  subgroupForm_im f

@[simp]
lemma noetherianForm_ker {G H : AddCommGrpCat.{u}} (f : G ⟶ H) :
    noetherianForm.ker f = f.hom.ker :=
  subgroupForm_ker f

/-- Every additive subgroup is conormal in `AddCommGrpCat.noetherianForm`. -/
@[simp]
lemma noetherianForm_isConormal {G : AddCommGrpCat.{u}} (S : AddSubgroup G) :
    noetherianForm.IsConormal S :=
  ⟨AddCommGrpCat.of S, AddCommGrpCat.ofHom S.subtype, by
    change S = AddSubgroup.map (AddCommGrpCat.ofHom S.subtype).hom ⊤
    rw [← AddMonoidHom.range_eq_map, hom_ofHom, AddSubgroup.range_subtype]⟩

/-- Every additive subgroup is normal in `AddCommGrpCat.noetherianForm`. -/
@[simp]
lemma noetherianForm_isNormal {G : AddCommGrpCat.{u}} (S : AddSubgroup G) :
    noetherianForm.IsNormal S :=
  ⟨AddCommGrpCat.of (G ⧸ S), AddCommGrpCat.ofHom (QuotientAddGroup.mk' S),
    by rw [noetherianForm_ker, hom_ofHom, QuotientAddGroup.ker_mk']⟩

/-- Every additive subgroup inclusion `S.subtype` is an embedding in
`AddCommGrpCat.noetherianForm`. -/
lemma noetherianForm_isEmbeddingOf_subtype {G : AddCommGrpCat.{u}} (S : AddSubgroup G) :
    noetherianForm.IsEmbeddingOf (AddCommGrpCat.ofHom S.subtype) S :=
  isEmbeddingOf_subtype S

/-- Every quotient map `QuotientAddGroup.mk' S` is a projection in
`AddCommGrpCat.noetherianForm`. -/
lemma noetherianForm_isProjectionOf_mk' {G : AddCommGrpCat.{u}} (S : AddSubgroup G) :
    noetherianForm.IsProjectionOf (AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)) S :=
  isProjectionOf_mk' S

/-- Relative normality `B ◁ A` in `AddCommGrpCat.noetherianForm` holds if and only if `B ≤ A`. -/
@[simp]
lemma noetherianForm_normalTo_iff {G : AddCommGrpCat.{u}} (B A : AddSubgroup G) :
    noetherianForm.NormalTo B A ↔ B ≤ A := by
  refine (noetherianForm.normalTo_iff_of_isEmbeddingOf (B := B) (noetherianForm_isConormal A)
    (noetherianForm_isEmbeddingOf_subtype A)).trans ?_
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, noetherianForm_isNormal _⟩⟩

/-- Trivial objects in `AddCommGrpCat.noetherianForm` are precisely subsingleton abelian groups. -/
@[simp]
lemma noetherianForm_isTrivial_iff (G : AddCommGrpCat.{u}) :
    noetherianForm.IsTrivial G ↔ Subsingleton G := by
  refine (SubgroupForm.isTrivial_iff (F := noetherianForm.toSubgroupForm) G).trans ?_
  change (⊥ : AddSubgroup G) = ⊤ ↔ Subsingleton G
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    have hab : a - b ∈ (⊥ : AddSubgroup G) := by
      rw [h]
      trivial
    exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hab)
  · intro _
    exact Subsingleton.elim _ _

/-- Exactness in `AddCommGrpCat.noetherianForm` is equality of `AddMonoidHom.range` and
`AddMonoidHom.ker`. -/
@[simp]
lemma noetherianForm_exact_iff {G H I : AddCommGrpCat.{u}} (f : G ⟶ H) (g : H ⟶ I) :
    noetherianForm.Exact f g ↔ f.hom.range = g.hom.ker := by
  refine (SubgroupForm.exact_iff (F := noetherianForm.toSubgroupForm) f g).trans ?_
  rw [noetherianForm_im, noetherianForm_ker]
  rfl

end AddCommGrpCat
