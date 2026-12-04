module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Free-Group Conjugation Quotients, Subgroup Conjugacy Fibers, and Boundary Coset Loci

This module establishes:
1. the target-conjugation `MulAction` of `ConjAct G` on monoid homomorphisms `H →* G`, the
   `ConjAct G`-equivariance of `FreeGroup.lift` and `FreeGroup.lift.symm`, and the resulting
   canonical bijection `PaperLib.FreeGroup.homConjOrbitEquiv` between conjugation orbit quotients
   of `FreeGroup ι →* G` and diagonal conjugation orbit quotients of `ι → G`;
2. the triviality characterization `PaperLib.ConjClasses.map_subtype_eq_one_iff` and `Unique`
   instance on `{ c : ConjClasses H // ConjClasses.map H.subtype c = 1 }`;
3. the dichotomy for boundary-constrained coset sections
   `{ σ : C → G ⧸ H // ∀ c, B c → σ c = QuotientGroup.mk 1 }` between uniqueness when every
   component has nonempty boundary (`PaperLib.Subgroup.uniqueBoundaryCosetSection`,
   `PaperLib.Subgroup.eq_mk_one_of_locallyConstant_of_nonempty_boundary`) and the `G ⧸ H` fiber
   when a closed component is adjoined (`PaperLib.Subgroup.mixedBoundaryCosetSectionEquiv`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MonoidHom.instSMulConjAct`, `PaperLib.MonoidHom.instMulActionConjAct`: scoped
  target-conjugation action of `ConjAct G` on `H →* G` via
  `(g • φ) x = ConjAct.ofConjAct g * φ x * (ConjAct.ofConjAct g)⁻¹` (activated by
  `open PaperLib`).
* `PaperLib.FreeGroup.homConjOrbitEquiv`: canonical bijection between conjugation orbit quotients
  of `FreeGroup ι →* G` and diagonal conjugation orbit quotients of `ι → G`.
* `PaperLib.ConjClasses.instUniqueMapSubtypeEqOne`: scoped `Unique` instance on the fiber of
  `ConjClasses.map H.subtype` over `1` (with `PaperLib.ConjClasses.coe_default_mapSubtypeEqOne`).
* `PaperLib.Subgroup.uniqueBoundaryCosetSection`,
  `PaperLib.Subgroup.mixedBoundaryCosetSectionEquiv`: uniqueness for everywhere-bounded coset
  sections and canonical identification with `G ⧸ H` when one closed component is adjoined.

## Main results

* `PaperLib.MonoidHom.conjAct_smul_def`, `PaperLib.MonoidHom.conjAct_smul_apply`,
  `PaperLib.MonoidHom.toConjAct_smul_apply`, `PaperLib.MonoidHom.conjAct_smul_one`,
  `PaperLib.MonoidHom.conjAct_smul_comp`, `PaperLib.MonoidHom.comp_conjAct_smul`,
  `PaperLib.MonoidHom.toConjAct_smul_eq_self_iff`: algebraic laws for target conjugation.
* `PaperLib.FreeGroup.lift_smul`, `PaperLib.FreeGroup.lift_symm_smul`,
  `PaperLib.FreeGroup.orbitRel_conjAct_iff`,
  `PaperLib.FreeGroup.nontrivial_homConjOrbit_of_nonempty`,
  `PaperLib.FreeGroup.nontrivial_homConjOrbit_iff`: equivariance of generator evaluation
  and nontriviality of the homomorphism conjugation orbit quotient.
* `PaperLib.ConjClasses.map_eq_one_iff_of_injective`,
  `PaperLib.ConjClasses.map_subtype_eq_one_iff`: characterization of the identity fiber under
  injective monoid homomorphisms and subgroup inclusions.
* `PaperLib.Subgroup.eq_mk_one_of_boundaryCosetSection`,
  `PaperLib.Subgroup.eq_mk_one_of_locallyConstant_of_nonempty_boundary`,
  `PaperLib.Subgroup.nontrivial_mixedBoundaryCosetSection_iff`,
  `PaperLib.Subgroup.nontrivial_mixedBoundaryCosetSection_of_ne_top`,
  `PaperLib.Subgroup.card_mixedBoundaryCosetSection`: uniqueness under nonempty boundaries and
  nontriviality / index cardinality for mixed closed-and-bounded coset sections.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5, 12,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3, ISBN 1-85233-587-4, Zbl 1003.00001.
-/

public section

namespace PaperLib

section FreeGroupConjugation

namespace MonoidHom

variable {H G : Type*} [MulOneClass H] [Group G]

/-- Scalar multiplication of `ConjAct G` on monoid homomorphisms `H →* G` by target conjugation
`(g • φ) x = ConjAct.ofConjAct g * φ x * (ConjAct.ofConjAct g)⁻¹`. -/
@[expose, instance_reducible]
def instSMulConjAct : SMul (ConjAct G) (H →* G) where
  smul g φ := (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom.comp φ

scoped[PaperLib] attribute [instance] PaperLib.MonoidHom.instSMulConjAct

section
open scoped PaperLib

/-- Definitional unfolding of the target-conjugation action of `ConjAct G` on `H →* G`. -/
lemma conjAct_smul_def (g : ConjAct G) (φ : H →* G) :
    g • φ = (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom.comp φ := rfl

/-- Evaluation of `(g • φ) x` under the target-conjugation action of `ConjAct G` on `H →* G`. -/
lemma conjAct_smul_apply (g : ConjAct G) (φ : H →* G) (x : H) :
    (g • φ) x = ConjAct.ofConjAct g * φ x * (ConjAct.ofConjAct g)⁻¹ := rfl

scoped[PaperLib] attribute [simp, grind =] PaperLib.MonoidHom.conjAct_smul_apply

/-- Evaluation of `(ConjAct.toConjAct g • φ) x` as target conjugation `g * φ x * g⁻¹`. -/
lemma toConjAct_smul_apply (g : G) (φ : H →* G) (x : H) :
    (ConjAct.toConjAct g • φ) x = g * φ x * g⁻¹ := rfl

scoped[PaperLib] attribute [simp, grind =] PaperLib.MonoidHom.toConjAct_smul_apply

/-- Target conjugation `MulAction` of `ConjAct G` on monoid homomorphisms `H →* G`. -/
@[expose, instance_reducible]
def instMulActionConjAct : MulAction (ConjAct G) (H →* G) where
  one_smul φ := by ext x; simp
  mul_smul g₁ g₂ φ := by ext x; simp [mul_assoc]

scoped[PaperLib] attribute [instance] PaperLib.MonoidHom.instMulActionConjAct

/-- Target conjugation fixes the trivial homomorphism `1 : H →* G`. -/
theorem conjAct_smul_one (g : ConjAct G) : g • (1 : H →* G) = 1 := by
  ext x
  simp

scoped[PaperLib] attribute [simp, grind =] PaperLib.MonoidHom.conjAct_smul_one

/-- Target conjugation commutes with precomposition of monoid homomorphisms. -/
theorem conjAct_smul_comp {K : Type*} [MulOneClass K] (g : ConjAct G)
    (φ : H →* G) (ψ : K →* H) :
    (g • φ).comp ψ = g • (φ.comp ψ) := by
  ext x
  simp

scoped[PaperLib] attribute [simp, grind =] PaperLib.MonoidHom.conjAct_smul_comp

/-- Postcomposition by a group homomorphism is equivariant with respect to target conjugation. -/
theorem comp_conjAct_smul {K : Type*} [Group K] (g : ConjAct G)
    (φ : H →* G) (f : G →* K) :
    f.comp (g • φ) = ConjAct.toConjAct (f (ConjAct.ofConjAct g)) • f.comp φ := by
  ext x
  simp [map_mul, map_inv]

/-- A homomorphism `φ : H →* G` is fixed by target conjugation by `g : G` if and only if `g`
commutes with every value `φ x`. -/
theorem toConjAct_smul_eq_self_iff (g : G) (φ : H →* G) :
    ConjAct.toConjAct g • φ = φ ↔ ∀ x, Commute g (φ x) := by
  simp only [DFunLike.ext_iff, toConjAct_smul_apply, Commute, SemiconjBy, mul_inv_eq_iff_eq_mul]

end

end MonoidHom

namespace FreeGroup

open scoped PaperLib

variable {ι G : Type*} [Group G]

/-- `FreeGroup.lift` is `ConjAct G`-equivariant from diagonal conjugation on `ι → G` to target
conjugation on `FreeGroup ι →* G`. -/
theorem lift_smul (g : ConjAct G) (u : ι → G) :
    FreeGroup.lift (g • u) = g • FreeGroup.lift u := by
  ext i
  simp [ConjAct.smul_def]

scoped[PaperLib] attribute [simp, grind =] PaperLib.FreeGroup.lift_smul

/-- `FreeGroup.lift.symm` is `ConjAct G`-equivariant from target conjugation on
`FreeGroup ι →* G` to diagonal conjugation on `ι → G`. -/
theorem lift_symm_smul (g : ConjAct G) (φ : FreeGroup ι →* G) :
    FreeGroup.lift.symm (g • φ) = g • FreeGroup.lift.symm φ := rfl

scoped[PaperLib] attribute [simp, grind =] PaperLib.FreeGroup.lift_symm_smul

/-- Two homomorphisms `φ₁, φ₂ : FreeGroup ι →* G` lie in the same `ConjAct G`-orbit if and only if
their generator tuples lie in the same diagonal `ConjAct G`-orbit. -/
theorem orbitRel_conjAct_iff (φ₁ φ₂ : FreeGroup ι →* G) :
    MulAction.orbitRel (ConjAct G) (FreeGroup ι →* G) φ₁ φ₂ ↔
      MulAction.orbitRel (ConjAct G) (ι → G)
        (FreeGroup.lift.symm φ₁) (FreeGroup.lift.symm φ₂) :=
  exists_congr fun g ↦ by
    change g • φ₂ = φ₁ ↔ g • FreeGroup.lift.symm φ₂ = FreeGroup.lift.symm φ₁
    rw [← FreeGroup.lift.symm.apply_eq_iff_eq, lift_symm_smul]

variable (ι G) in
/-- Canonical bijection between conjugation orbits of group homomorphisms `FreeGroup ι →* G` and
diagonal conjugation orbits of generator tuples `ι → G`. -/
def homConjOrbitEquiv :
    MulAction.orbitRel.Quotient (ConjAct G) (FreeGroup ι →* G) ≃
      MulAction.orbitRel.Quotient (ConjAct G) (ι → G) :=
  TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl (ConjAct G))
    FreeGroup.lift.symm lift_symm_smul

/-- Evaluation of `PaperLib.FreeGroup.homConjOrbitEquiv` on an orbit class `Quotient.mk'' φ`. -/
@[simp, grind =]
lemma homConjOrbitEquiv_mk (φ : FreeGroup ι →* G) :
    homConjOrbitEquiv ι G (Quotient.mk'' φ) = Quotient.mk'' (FreeGroup.lift.symm φ) := by
  unfold homConjOrbitEquiv
  exact TauCeti.MulAction.orbitRelQuotientCongr_mk (MulEquiv.refl (ConjAct G))
    FreeGroup.lift.symm lift_symm_smul φ

/-- Evaluation of `(PaperLib.FreeGroup.homConjOrbitEquiv ι G).symm` on a tuple orbit class
`Quotient.mk'' u`. -/
@[simp, grind =]
lemma homConjOrbitEquiv_symm_mk (u : ι → G) :
    (homConjOrbitEquiv ι G).symm (Quotient.mk'' u) = Quotient.mk'' (FreeGroup.lift u) := by
  unfold homConjOrbitEquiv
  exact TauCeti.MulAction.orbitRelQuotientCongr_symm_mk (MulEquiv.refl (ConjAct G))
    FreeGroup.lift.symm lift_symm_smul u

/-- Over a nonempty generator set `ι` and nontrivial target group `G`, the conjugation orbit
quotient of `FreeGroup ι →* G` is nontrivial. -/
theorem nontrivial_homConjOrbit_of_nonempty [Nonempty ι] [Nontrivial G] :
    Nontrivial (MulAction.orbitRel.Quotient (ConjAct G) (FreeGroup ι →* G)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  refine ⟨⟨Quotient.mk'' (FreeGroup.lift fun _ ↦ g₀), Quotient.mk'' 1, fun heq ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := Quotient.exact' heq
  have hval := DFunLike.congr_fun hc (FreeGroup.of i₀)
  simp only [MonoidHom.conjAct_smul_apply, MonoidHom.one_apply, mul_one, mul_inv_cancel,
    FreeGroup.lift_apply_of] at hval
  exact hg₀ hval.symm

/-- Over a nonempty generator set `ι`, the conjugation orbit quotient of `FreeGroup ι →* G` is
nontrivial if and only if `G` is nontrivial. -/
theorem nontrivial_homConjOrbit_iff [Nonempty ι] :
    Nontrivial (MulAction.orbitRel.Quotient (ConjAct G) (FreeGroup ι →* G)) ↔ Nontrivial G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ nontrivial_homConjOrbit_of_nonempty⟩
  by_contra hG
  rw [not_nontrivial_iff_subsingleton] at hG
  have : Subsingleton (MulAction.orbitRel.Quotient (ConjAct G) (FreeGroup ι →* G)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂' a b fun φ₁ φ₂ ↦
      congrArg (Quotient.mk'' : (FreeGroup ι →* G) → _)
        (DFunLike.ext φ₁ φ₂ fun _ ↦ Subsingleton.elim _ _)⟩
  exact false_of_nontrivial_of_subsingleton
    (MulAction.orbitRel.Quotient (ConjAct G) (FreeGroup ι →* G))

end FreeGroup

end FreeGroupConjugation

section SubgroupConjugacyFibers

namespace ConjClasses

/-- Under an injective monoid homomorphism `f : H →* G`, a conjugacy class `c : ConjClasses H`
maps to `1 : ConjClasses G` if and only if `c = 1`. -/
theorem map_eq_one_iff_of_injective {H G : Type*} [Monoid H] [Monoid G] {f : H →* G}
    (hf : Function.Injective f) {c : ConjClasses H} :
    ConjClasses.map f c = 1 ↔ c = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rw [ConjClasses.map_mk, ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at h
    have hx : x = 1 := hf ((isConj_one_left.mp h).trans f.map_one.symm)
    subst hx
    rfl
  · subst h
    simp only [ConjClasses.one_eq_mk_one, ConjClasses.map_mk, map_one]

/-- For a subgroup `H ≤ G`, a conjugacy class `c : ConjClasses H` maps to `1 : ConjClasses G`
along `H.subtype` if and only if `c = 1`. -/
theorem map_subtype_eq_one_iff {G : Type*} [Group G] {H : Subgroup G} {c : ConjClasses H} :
    ConjClasses.map H.subtype c = 1 ↔ c = 1 :=
  map_eq_one_iff_of_injective H.subtype_injective

scoped[PaperLib] attribute [simp, grind =] PaperLib.ConjClasses.map_subtype_eq_one_iff

/-- The fiber of `ConjClasses.map H.subtype` over `1 : ConjClasses G` has a unique element `1`. -/
@[expose, instance_reducible]
def instUniqueMapSubtypeEqOne {G : Type*} [Group G] (H : Subgroup G) :
    Unique { c : ConjClasses H // ConjClasses.map H.subtype c = 1 } where
  default := ⟨1, by simp only [ConjClasses.one_eq_mk_one, ConjClasses.map_mk, map_one]⟩
  uniq p := Subtype.ext (map_subtype_eq_one_iff.mp p.2)

scoped[PaperLib] attribute [instance] PaperLib.ConjClasses.instUniqueMapSubtypeEqOne

section
open scoped PaperLib

/-- The underlying conjugacy class of `default` in the trivial subgroup conjugacy fiber is `1`. -/
lemma coe_default_mapSubtypeEqOne {G : Type*} [Group G] (H : Subgroup G) :
    ((default : { c : ConjClasses H // ConjClasses.map H.subtype c = 1 }) : ConjClasses H) = 1 :=
  rfl

scoped[PaperLib] attribute [simp] PaperLib.ConjClasses.coe_default_mapSubtypeEqOne

end

end ConjClasses

end SubgroupConjugacyFibers

section BoundaryCosetSections

namespace Subgroup

variable {G : Type*} [Group G]

/-- Every boundary-constrained coset section `σ : C → G ⧸ H` equals `QuotientGroup.mk 1` on each
component when every boundary `B c` is nonempty. -/
theorem eq_mk_one_of_boundaryCosetSection {C : Type*} {H : Subgroup G}
    {B : C → Type*} (hB : ∀ c, Nonempty (B c))
    (σ : { σ : C → G ⧸ H // ∀ c, B c → σ c = QuotientGroup.mk 1 }) (c : C) :
    σ.1 c = QuotientGroup.mk 1 :=
  let ⟨b⟩ := hB c
  σ.2 c b

/-- When every component boundary `B c` is nonempty, the type of boundary-constrained coset
sections `{ σ : C → G ⧸ H // ∀ c, B c → σ c = QuotientGroup.mk 1 }` has a unique element given by
the constant `QuotientGroup.mk 1` section. -/
@[expose, instance_reducible]
def uniqueBoundaryCosetSection {C : Type*} (H : Subgroup G)
    {B : C → Type*} (hB : ∀ c, Nonempty (B c)) :
    Unique { σ : C → G ⧸ H // ∀ c, B c → σ c = QuotientGroup.mk 1 } where
  default := ⟨fun _ ↦ QuotientGroup.mk 1, fun _ _ ↦ rfl⟩
  uniq σ := Subtype.ext (funext fun c ↦ eq_mk_one_of_boundaryCosetSection hB σ c)

/-- The default boundary-constrained coset section evaluates to `QuotientGroup.mk 1` on every
component. -/
@[simp]
lemma uniqueBoundaryCosetSection_default_apply {C : Type*} (H : Subgroup G)
    {B : C → Type*} (hB : ∀ c, Nonempty (B c)) (c : C) :
    (uniqueBoundaryCosetSection H hB).default.1 c = QuotientGroup.mk 1 := rfl

/-- Any map `τ : (Σ c, M c) → G ⧸ H` that is constant on each component `M c` and equals
`QuotientGroup.mk 1` along `inc c : B c → M c` with nonempty `B c` equals `QuotientGroup.mk 1`
everywhere. -/
theorem eq_mk_one_of_locallyConstant_of_nonempty_boundary {C : Type*} {H : Subgroup G}
    {M : C → Type*} {B : C → Type*} (inc : ∀ c, B c → M c) (hB : ∀ c, Nonempty (B c))
    (τ : (Σ c, M c) → G ⧸ H)
    (hconst : ∀ c (x y : M c), τ ⟨c, x⟩ = τ ⟨c, y⟩)
    (htriv : ∀ c (b : B c), τ ⟨c, inc c b⟩ = QuotientGroup.mk 1) (p : Σ c, M c) :
    τ p = QuotientGroup.mk 1 := by
  rcases p with ⟨c, x⟩
  obtain ⟨b⟩ := hB c
  rw [hconst c x (inc c b), htriv c b]

/-- Canonical bijection identifying two-component mixed closed/bounded coset sections
`{ σ : Bool → G ⧸ H // ∀ b, (bif b then Unit else Empty) → σ b = QuotientGroup.mk 1 }` with
`G ⧸ H` via evaluation at the closed component `false`. -/
def mixedBoundaryCosetSectionEquiv (H : Subgroup G) :
    { σ : Bool → G ⧸ H //
        ∀ b, (bif b then Unit else Empty) → σ b = QuotientGroup.mk 1 } ≃ (G ⧸ H) where
  toFun σ := σ.1 false
  invFun q := ⟨fun b ↦ bif b then QuotientGroup.mk 1 else q, fun
    | false, e => Empty.elim e
    | true, _ => rfl⟩
  left_inv σ := Subtype.ext (funext fun
    | false => rfl
    | true => (σ.2 true ()).symm)
  right_inv _ := rfl

/-- Evaluation of `PaperLib.Subgroup.mixedBoundaryCosetSectionEquiv` at the closed component
`false`. -/
@[simp, grind =]
lemma mixedBoundaryCosetSectionEquiv_apply {H : Subgroup G}
    (σ : { σ : Bool → G ⧸ H //
      ∀ b, (bif b then Unit else Empty) → σ b = QuotientGroup.mk 1 }) :
    mixedBoundaryCosetSectionEquiv H σ = σ.1 false := by
  unfold mixedBoundaryCosetSectionEquiv
  rfl

/-- The inverse of `PaperLib.Subgroup.mixedBoundaryCosetSectionEquiv` evaluates to `q` at the
closed component `false`. -/
@[simp, grind =]
lemma mixedBoundaryCosetSectionEquiv_symm_val_false {H : Subgroup G} (q : G ⧸ H) :
    ((mixedBoundaryCosetSectionEquiv H).symm q).1 false = q := by
  unfold mixedBoundaryCosetSectionEquiv
  rfl

/-- The inverse of `PaperLib.Subgroup.mixedBoundaryCosetSectionEquiv` evaluates to
`QuotientGroup.mk 1` at the bounded component `true`. -/
@[simp, grind =]
lemma mixedBoundaryCosetSectionEquiv_symm_val_true {H : Subgroup G} (q : G ⧸ H) :
    ((mixedBoundaryCosetSectionEquiv H).symm q).1 true = QuotientGroup.mk 1 := by
  unfold mixedBoundaryCosetSectionEquiv
  rfl

/-- The mixed closed/bounded coset section locus is nontrivial if and only if `H ≠ ⊤`. -/
theorem nontrivial_mixedBoundaryCosetSection_iff {H : Subgroup G} :
    Nontrivial { σ : Bool → G ⧸ H //
      ∀ b, (bif b then Unit else Empty) → σ b = QuotientGroup.mk 1 } ↔ H ≠ ⊤ :=
  (mixedBoundaryCosetSectionEquiv H).nontrivial_congr.trans QuotientGroup.nontrivial_iff

/-- Whenever `H ≠ ⊤`, the mixed closed/bounded coset section locus is nontrivial. -/
theorem nontrivial_mixedBoundaryCosetSection_of_ne_top {H : Subgroup G} (hH : H ≠ ⊤) :
    Nontrivial { σ : Bool → G ⧸ H //
      ∀ b, (bif b then Unit else Empty) → σ b = QuotientGroup.mk 1 } :=
  nontrivial_mixedBoundaryCosetSection_iff.mpr hH

/-- The mixed closed/bounded coset section locus has cardinality equal to the subgroup index
`H.index`. -/
theorem card_mixedBoundaryCosetSection (H : Subgroup G) :
    Nat.card { σ : Bool → G ⧸ H //
      ∀ b, (bif b then Unit else Empty) → σ b = QuotientGroup.mk 1 } = H.index := by
  rw [Nat.card_congr (mixedBoundaryCosetSectionEquiv H), Subgroup.index_eq_card]

example :
    Nat.card { σ : Bool → Equiv.Perm (Fin 2) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 2))) //
      ∀ b, (bif b then Unit else Empty) → σ b = QuotientGroup.mk 1 } = 2 := by
  rw [card_mixedBoundaryCosetSection, Subgroup.index_bot, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

end Subgroup

end BoundaryCosetSections

end PaperLib
