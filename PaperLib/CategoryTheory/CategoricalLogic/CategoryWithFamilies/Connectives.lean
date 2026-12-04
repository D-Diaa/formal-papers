module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.Basic

/-!
# Type-Theoretic Connectives in Categories with Families

This module formalizes dependent product (`Π`-type), dependent sum (`Σ`-type), extensional
identity (`Id`-type), base (`Empty`, `Unit`, `Bool`, `Nat`), and Tarski-style universe
(`UnivStructure`) structures on a category with families (`CategoryWithFamilies`), matching the
extensional type theory (ETT) connectives of Hofmann (1997) and Gratzer–Gylterud–Mörtberg–Stenholm
(2024), together with their canonical realizations on `typesCwF`.

## Main declarations

* `PaperLib.CategoryTheory.CategoryWithFamilies.PiStructure`: dependent product type former with
  natural type formation, currying equivalence `Tm Γ (pi A B) ≃ Tm (Γ.A) B`, and substitution
  naturality.
* `PaperLib.CategoryTheory.CategoryWithFamilies.SigmaStructure`: dependent sum type former with
  natural type formation, pairing equivalence `Tm Γ (sigma A B) ≃ Σ a : Tm Γ A, Tm Γ (B[id.a])`,
  and substitution naturality.
* `PaperLib.CategoryTheory.CategoryWithFamilies.ExtIdStructure`: extensional identity type former
  with natural type formation, reflexivity, uniqueness (`K` / h-propositionality), and equality
  reflection (`Tm Γ (eq a b) → a = b`).
* `PaperLib.CategoryTheory.CategoryWithFamilies.BoolStructure`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.NatStructure`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.UnitStructure`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.EmptyStructure`: base type formers on a CwF.
* `PaperLib.CategoryTheory.CategoryWithFamilies.UnivStructure`: Tarski-style subuniverse inside a
  CwF with small type codes and decoding.
* `PaperLib.CategoryTheory.CategoryWithFamilies.ExtensionalTypeTheoryCwF`: bundled structure
  witnessing a model of extensional Martin-Löf type theory (`Π`, `Σ`, extensional `Id`, `Empty`,
  `Unit`, `Bool`, `Nat`, and a Tarski universe).
* `PaperLib.CategoryTheory.typesETTCwF`: instantiation of `ExtensionalTypeTheoryCwF` on `typesCwF`.

## References

* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Cambridge University Press, 1997, pp. 79–130.
* B. Jacobs, *Categorical Logic and Type Theory*, Studies in Logic and the Foundations of
  Mathematics **141**, Elsevier, Amsterdam, 1999, ISBN 978-0-444-50170-7.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

namespace CategoryWithFamilies

universe w₁ w₂ v u

section PiSigmaId

variable {C : Type u} [Category.{v} C] (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)

/-- A `Π`-structure on a category with families `cwf`, consisting of natural dependent product
formation `Π A B : Ty Γ` and natural currying isomorphisms `Tm Γ (Π A B) ≃ Tm (Γ.A) B`. -/
structure PiStructure where
  /-- Type formation `pi A B : Ty Γ` for `A : Ty Γ` and `B : Ty (Γ.A)`. -/
  pi {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) : cwf.Ty Γ
  /-- Naturality of `pi` under context substitution `γ : Δ ⟶ Γ`. -/
  pi_subst {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) :
    cwf.substTy (pi A B) γ = pi (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
  /-- Currying equivalence `Tm Γ (pi A B) ≃ Tm (Γ.A) B`. -/
  equiv {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) :
    cwf.Tm Γ (pi A B) ≃ cwf.Tm (cwf.extObj Γ A) B
  /-- Naturality of `equiv` with respect to context substitution `γ : Δ ⟶ Γ`. -/
  equiv_naturality {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A))
      (f : cwf.Tm Γ (pi A B)) :
    equiv (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
        (cwf.castTm (pi_subst γ A B) (cwf.substTm f γ)) =
      cwf.substTm (equiv A B f) (cwf.liftSub γ A)

section PiAPI

variable {cwf}

/-- Application of a semantic `Π`-term via uncurrying. -/
@[expose] def PiStructure.app (π : cwf.PiStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (f : cwf.Tm Γ (π.pi A B)) : cwf.Tm (cwf.extObj Γ A) B :=
  π.equiv A B f

/-- Abstraction (`λ`) of a semantic `Π`-term via currying. -/
@[expose] def PiStructure.lam (π : cwf.PiStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (b : cwf.Tm (cwf.extObj Γ A) B) : cwf.Tm Γ (π.pi A B) :=
  (π.equiv A B).symm b

@[simp, grind =]
lemma PiStructure.app_lam (π : cwf.PiStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (b : cwf.Tm (cwf.extObj Γ A) B) :
    π.app (π.lam b) = b :=
  (π.equiv A B).apply_symm_apply b

@[simp, grind =]
lemma PiStructure.lam_app (π : cwf.PiStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (f : cwf.Tm Γ (π.pi A B)) :
    π.lam (π.app f) = f :=
  (π.equiv A B).symm_apply_apply f

end PiAPI

/-- Helper expressing the substituted section `B[(𝟙.a)]` after substituting `γ : Δ ⟶ Γ`. -/
lemma substTy_secSub_comp {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A))
    (a : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.substTy (cwf.substTy B (cwf.liftSub γ A)) (cwf.secSub a) =
      cwf.substTy B (cwf.secSub a ≫ cwf.liftSub γ A) := by
  rw [cwf.substTy_comp]

/-- A `Σ`-structure on a category with families `cwf`, consisting of natural dependent sum
formation `Σ A B : Ty Γ` and natural pairing isomorphisms
`Tm Γ (Σ A B) ≃ Σ a : Tm Γ A, Tm Γ (B[id.a])`. -/
structure SigmaStructure where
  /-- Type formation `sigma A B : Ty Γ` for `A : Ty Γ` and `B : Ty (Γ.A)`. -/
  sigma {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) : cwf.Ty Γ
  /-- Naturality of `sigma` under context substitution `γ : Δ ⟶ Γ`. -/
  sigma_subst {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) :
    cwf.substTy (sigma A B) γ = sigma (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
  /-- Pairing equivalence `Tm Γ (sigma A B) ≃ Σ a : Tm Γ A, Tm Γ (B[id.a])`. -/
  equiv {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) :
    cwf.Tm Γ (sigma A B) ≃ Σ a : cwf.Tm Γ A, cwf.Tm Γ (cwf.substTy B (cwf.secSub a))
  /-- Naturality of `equiv` in the first projection under `γ : Δ ⟶ Γ`. -/
  equiv_naturality_fst {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A))
      (p : cwf.Tm Γ (sigma A B)) :
    (equiv (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
      (cwf.castTm (sigma_subst γ A B) (cwf.substTm p γ))).1 =
      cwf.substTm (equiv A B p).1 γ
  /-- Coherence between lifting `liftSub` and section substitution `secSub` used to state
  second-projection naturality. -/
  liftSub_secSub_comm {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ)
      (a : cwf.Tm Γ A) :
    cwf.secSub (cwf.substTm a γ) ≫ cwf.liftSub γ A = γ ≫ cwf.secSub a
  /-- Naturality of `equiv` in the second projection under `γ : Δ ⟶ Γ`. -/
  equiv_naturality_snd {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A))
      (p : cwf.Tm Γ (sigma A B)) :
    HEq
      (equiv (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
        (cwf.castTm (sigma_subst γ A B) (cwf.substTm p γ))).2
      (cwf.substTm (equiv A B p).2 γ)

section SigmaAPI

variable {cwf}

/-- First projection of a semantic `Σ`-term. -/
@[expose] def SigmaStructure.fst (σ : cwf.SigmaStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (p : cwf.Tm Γ (σ.sigma A B)) : cwf.Tm Γ A :=
  (σ.equiv A B p).1

/-- Second projection of a semantic `Σ`-term. -/
@[expose] def SigmaStructure.snd (σ : cwf.SigmaStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (p : cwf.Tm Γ (σ.sigma A B)) :
    cwf.Tm Γ (cwf.substTy B (cwf.secSub (σ.fst p))) :=
  (σ.equiv A B p).2

/-- Dependent pairing constructor for a semantic `Σ`-term. -/
@[expose] def SigmaStructure.pair (σ : cwf.SigmaStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (a : cwf.Tm Γ A)
    (b : cwf.Tm Γ (cwf.substTy B (cwf.secSub a))) : cwf.Tm Γ (σ.sigma A B) :=
  (σ.equiv A B).symm ⟨a, b⟩

@[simp, grind =]
lemma SigmaStructure.fst_pair (σ : cwf.SigmaStructure) {Γ : C} {A : cwf.Ty Γ}
    {B : cwf.Ty (cwf.extObj Γ A)} (a : cwf.Tm Γ A)
    (b : cwf.Tm Γ (cwf.substTy B (cwf.secSub a))) :
    σ.fst (σ.pair a b) = a :=
  congrArg Sigma.fst ((σ.equiv A B).apply_symm_apply ⟨a, b⟩)

end SigmaAPI

/-- Extensional identity type structure on a category with families `cwf`, featuring natural
identity type formation, reflexivity, proof irrelevance (UIP), and equality reflection. -/
structure ExtIdStructure where
  /-- Identity type formation `eq A a a' : Ty Γ` for `a, a' : Tm Γ A`. -/
  idTy {Γ : C} (A : cwf.Ty Γ) (a a' : cwf.Tm Γ A) : cwf.Ty Γ
  /-- Substitution law for `idTy`. -/
  idTy_subst {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) (a a' : cwf.Tm Γ A) :
    cwf.substTy (idTy A a a') γ = idTy (cwf.substTy A γ) (cwf.substTm a γ) (cwf.substTm a' γ)
  /-- Reflexivity constructor `refl : Tm Γ (idTy A a a)`. -/
  refl {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) : cwf.Tm Γ (idTy A a a)
  /-- Substitution preserves `refl`. -/
  refl_subst {Δ Γ : C} (γ : Δ ⟶ Γ) {A : cwf.Ty Γ} (a : cwf.Tm Γ A) :
    cwf.castTm (idTy_subst γ A a a) (cwf.substTm (refl a) γ) = refl (cwf.substTm a γ)
  /-- Equality reflection: any semantic proof `p : Tm Γ (idTy A a a')` yields `a = a'`. -/
  reflect {Γ : C} {A : cwf.Ty Γ} {a a' : cwf.Tm Γ A} (p : cwf.Tm Γ (idTy A a a')) : a = a'
  /-- Proof irrelevance (UIP / h-propositionality) of semantic identity types. -/
  subsingleton_tm {Γ : C} (A : cwf.Ty Γ) (a a' : cwf.Tm Γ A) : Subsingleton (cwf.Tm Γ (idTy A a a'))

/-- Boolean type structure on a category with families `cwf`. -/
structure BoolStructure where
  /-- Boolean semantic type `bool Γ : Ty Γ`. -/
  boolTy (Γ : C) : cwf.Ty Γ
  /-- Substitution stability of `boolTy`. -/
  boolTy_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.substTy (boolTy Γ) γ = boolTy Δ
  /-- Semantic boolean constant `tt`. -/
  tt (Γ : C) : cwf.Tm Γ (boolTy Γ)
  /-- Semantic boolean constant `ff`. -/
  ff (Γ : C) : cwf.Tm Γ (boolTy Γ)
  /-- Substitution preserves `tt`. -/
  tt_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.castTm (boolTy_subst γ) (cwf.substTm (tt Γ) γ) = tt Δ
  /-- Substitution preserves `ff`. -/
  ff_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.castTm (boolTy_subst γ) (cwf.substTm (ff Γ) γ) = ff Δ
  /-- Eliminator for semantic booleans into an arbitrary dependent family over `Γ.(bool Γ)`. -/
  elim {Γ : C} (P : cwf.Ty (cwf.extObj Γ (boolTy Γ)))
      (ptt : cwf.Tm Γ (cwf.substTy P (cwf.secSub (tt Γ))))
      (pff : cwf.Tm Γ (cwf.substTy P (cwf.secSub (ff Γ))))
      (b : cwf.Tm Γ (boolTy Γ)) :
    cwf.Tm Γ (cwf.substTy P (cwf.secSub b))
  /-- `β`-reduction at `tt`. -/
  elim_tt {Γ : C} (P : cwf.Ty (cwf.extObj Γ (boolTy Γ)))
      (ptt : cwf.Tm Γ (cwf.substTy P (cwf.secSub (tt Γ))))
      (pff : cwf.Tm Γ (cwf.substTy P (cwf.secSub (ff Γ)))) :
    elim P ptt pff (tt Γ) = ptt
  /-- `β`-reduction at `ff`. -/
  elim_ff {Γ : C} (P : cwf.Ty (cwf.extObj Γ (boolTy Γ)))
      (ptt : cwf.Tm Γ (cwf.substTy P (cwf.secSub (tt Γ))))
      (pff : cwf.Tm Γ (cwf.substTy P (cwf.secSub (ff Γ)))) :
    elim P ptt pff (ff Γ) = pff
  /-- Distinctness property `tt ≠ ff` on a nonempty context. -/
  tt_ne_ff_of_nonempty {Γ : C} : Nonempty (cwf.emptyCtx ⟶ Γ) → tt Γ ≠ ff Γ

/-- Natural numbers type structure on a category with families `cwf`. -/
structure NatStructure where
  /-- Natural numbers semantic type `nat Γ : Ty Γ`. -/
  natTy (Γ : C) : cwf.Ty Γ
  /-- Substitution stability of `natTy`. -/
  natTy_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.substTy (natTy Γ) γ = natTy Δ
  /-- Semantic zero `zero : Tm Γ (natTy Γ)`. -/
  zero (Γ : C) : cwf.Tm Γ (natTy Γ)
  /-- Semantic successor `succ : Tm Γ (natTy Γ) → Tm Γ (natTy Γ)`. -/
  succ {Γ : C} (n : cwf.Tm Γ (natTy Γ)) : cwf.Tm Γ (natTy Γ)
  /-- Substitution preserves `zero`. -/
  zero_subst {Δ Γ : C} (γ : Δ ⟶ Γ) :
    cwf.castTm (natTy_subst γ) (cwf.substTm (zero Γ) γ) = zero Δ
  /-- Substitution preserves `succ`. -/
  succ_subst {Δ Γ : C} (γ : Δ ⟶ Γ) (n : cwf.Tm Γ (natTy Γ)) :
    cwf.castTm (natTy_subst γ) (cwf.substTm (succ n) γ) =
      succ (cwf.castTm (natTy_subst γ) (cwf.substTm n γ))
  /-- Non-dependent recursor (iteration / primitive recursion) for `natTy`. -/
  natRec {Γ : C} (P : cwf.Ty Γ) (z : cwf.Tm Γ P)
      (s : cwf.Tm (cwf.extObj Γ P) (cwf.substTy P (cwf.proj Γ P)))
      (n : cwf.Tm Γ (natTy Γ)) : cwf.Tm Γ P
  /-- `β`-reduction at `zero`. -/
  natRec_zero {Γ : C} (P : cwf.Ty Γ) (z : cwf.Tm Γ P)
      (s : cwf.Tm (cwf.extObj Γ P) (cwf.substTy P (cwf.proj Γ P))) :
    natRec P z s (zero Γ) = z
  /-- `β`-reduction at `succ n`. -/
  natRec_succ {Γ : C} (P : cwf.Ty Γ) (z : cwf.Tm Γ P)
      (s : cwf.Tm (cwf.extObj Γ P) (cwf.substTy P (cwf.proj Γ P)))
      (n : cwf.Tm Γ (natTy Γ)) :
    natRec P z s (succ n) =
      cwf.castTm (by rw [← cwf.substTy_comp, cwf.secSub_proj, cwf.substTy_id])
        (cwf.substTm s (cwf.secSub (natRec P z s n)))

/-- Unit type structure on a category with families `cwf`. -/
structure UnitStructure where
  /-- Unit semantic type `unit Γ : Ty Γ`. -/
  unitTy (Γ : C) : cwf.Ty Γ
  /-- Substitution stability of `unitTy`. -/
  unitTy_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.substTy (unitTy Γ) γ = unitTy Δ
  /-- Unique semantic element `star : Tm Γ (unitTy Γ)`. -/
  star (Γ : C) : cwf.Tm Γ (unitTy Γ)
  /-- `η`-uniqueness of terms of `unitTy`. -/
  uniqueTm (Γ : C) : Unique (cwf.Tm Γ (unitTy Γ))

/-- Empty type structure on a category with families `cwf`. -/
structure EmptyStructure where
  /-- Empty semantic type `empty Γ : Ty Γ`. -/
  emptyTy (Γ : C) : cwf.Ty Γ
  /-- Substitution stability of `emptyTy`. -/
  emptyTy_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.substTy (emptyTy Γ) γ = emptyTy Δ
  /-- Ex falso eliminator out of `emptyTy`. -/
  elim {Γ : C} (P : cwf.Ty Γ) (e : cwf.Tm Γ (emptyTy Γ)) : cwf.Tm Γ P

/-- Tarski-style universe structure internal to a category with families `cwf` (representing a
subuniverse of small types). -/
structure UnivStructure where
  /-- Universe type `univ Γ : Ty Γ`. -/
  univTy (Γ : C) : cwf.Ty Γ
  /-- Substitution stability of `univTy`. -/
  univTy_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.substTy (univTy Γ) γ = univTy Δ
  /-- Tarski decoding `el a : Ty Γ` of a code `a : Tm Γ (univTy Γ)`. -/
  el {Γ : C} (a : cwf.Tm Γ (univTy Γ)) : cwf.Ty Γ
  /-- Substitution commutes with Tarski decoding. -/
  el_subst {Δ Γ : C} (γ : Δ ⟶ Γ) (a : cwf.Tm Γ (univTy Γ)) :
    cwf.substTy (el a) γ = el (cwf.castTm (univTy_subst γ) (cwf.substTm a γ))

/-- Bundled model of extensional Martin-Löf type theory (ETT) on a category with families `cwf`,
comprising dependent products `Π`, dependent sums `Σ`, extensional identity `Id`, `Empty`, `Unit`,
`Bool`, `Nat`, and a Tarski universe. -/
structure ExtensionalTypeTheoryCwF where
  /-- Dependent product structure. -/
  pi : cwf.PiStructure
  /-- Dependent sum structure. -/
  sigma : cwf.SigmaStructure
  /-- Extensional identity type structure. -/
  id : cwf.ExtIdStructure
  /-- Empty type structure. -/
  empty : cwf.EmptyStructure
  /-- Unit type structure. -/
  unit : cwf.UnitStructure
  /-- Boolean type structure. -/
  bool : cwf.BoolStructure
  /-- Natural numbers type structure. -/
  nat : cwf.NatStructure
  /-- Tarski universe structure. -/
  univ : cwf.UnivStructure

end PiSigmaId

end CategoryWithFamilies

section TypeModelConnectives

universe u

/-- `Π`-structure on `typesCwF.{u}`. -/
@[expose] def typesPiStructure : CategoryWithFamilies.PiStructure typesCwF.{u} where
  pi A B x := ∀ a : A x, B ⟨x, a⟩
  pi_subst _ _ _ := rfl
  equiv _ _ :=
    { toFun := fun f p ↦ f p.1 p.2
      invFun := fun b x a ↦ b ⟨x, a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  equiv_naturality _ _ _ _ := rfl

/-- `Σ`-structure on `typesCwF.{u}`. -/
@[expose] def typesSigmaStructure : CategoryWithFamilies.SigmaStructure typesCwF.{u} where
  sigma A B x := Σ a : A x, B ⟨x, a⟩
  sigma_subst _ _ _ := rfl
  equiv _ _ :=
    { toFun := fun p ↦ ⟨fun x ↦ (p x).1, fun x ↦ (p x).2⟩
      invFun := fun p x ↦ ⟨p.1 x, p.2 x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  equiv_naturality_fst _ _ _ _ := rfl
  liftSub_secSub_comm _ _ _ := rfl
  equiv_naturality_snd _ _ _ _ := HEq.rfl

/-- Extensional identity structure on `typesCwF.{u}`. -/
@[expose] def typesExtIdStructure : CategoryWithFamilies.ExtIdStructure typesCwF.{u} where
  idTy _ a a' x := ULift.{u} (PLift (a x = a' x))
  idTy_subst _ _ _ _ := rfl
  refl _ _ := ⟨⟨rfl⟩⟩
  refl_subst _ _ a := funext fun _ ↦ rfl
  reflect p := funext fun x ↦ (p x).down.down
  subsingleton_tm _ _ _ := ⟨fun p q ↦ funext fun x ↦ by
    obtain ⟨⟨hp⟩⟩ := p x
    obtain ⟨⟨_hq⟩⟩ := q x
    rfl⟩

/-- Empty type structure on `typesCwF.{u}`. -/
@[expose] def typesEmptyStructure : CategoryWithFamilies.EmptyStructure typesCwF.{u} where
  emptyTy _ _ := PEmpty
  emptyTy_subst _ := rfl
  elim _ e x := PEmpty.elim (e x)

/-- Unit type structure on `typesCwF.{u}`. -/
@[expose] def typesUnitStructure : CategoryWithFamilies.UnitStructure typesCwF.{u} where
  unitTy _ _ := PUnit
  unitTy_subst _ := rfl
  star _ _ := PUnit.unit
  uniqueTm _ :=
    { default := fun _ ↦ PUnit.unit
      uniq := fun _ ↦ rfl }

/-- Helper for dependent elimination out of `ULift Bool` in `typesBoolStructure`. -/
@[expose] def typesBoolElimAux {Γ : Type u} (P : (Σ _x : Γ, ULift.{u} Bool) → Type u)
    (ptt : ∀ x, P ⟨x, ⟨true⟩⟩) (pff : ∀ x, P ⟨x, ⟨false⟩⟩)
    (x : Γ) : ∀ b : ULift.{u} Bool, P ⟨x, b⟩
  | ⟨true⟩ => ptt x
  | ⟨false⟩ => pff x

/-- Boolean type structure on `typesCwF.{u}`. -/
@[expose] def typesBoolStructure : CategoryWithFamilies.BoolStructure typesCwF.{u} where
  boolTy _ _ := ULift Bool
  boolTy_subst _ := rfl
  tt _ _ := ⟨true⟩
  ff _ _ := ⟨false⟩
  tt_subst _ := rfl
  ff_subst _ := rfl
  elim P ptt pff b x := typesBoolElimAux P ptt pff x (b x)
  elim_tt _ _ _ := rfl
  elim_ff _ _ _ := rfl
  tt_ne_ff_of_nonempty := fun ⟨g⟩ h ↦
    Bool.noConfusion (congrArg ULift.down (congrFun h (g PUnit.unit)))

/-- Natural numbers type structure on `typesCwF.{u}`. -/
@[expose] def typesNatStructure : CategoryWithFamilies.NatStructure typesCwF.{u} where
  natTy _ _ := ULift ℕ
  natTy_subst _ := rfl
  zero _ _ := ⟨0⟩
  succ n x := ⟨(n x).down + 1⟩
  zero_subst _ := rfl
  succ_subst _ _ := rfl
  natRec _ z s n x := Nat.recOn (n x).down (z x) (fun _ ih ↦ s ⟨x, ih⟩)
  natRec_zero _ _ _ := rfl
  natRec_succ _ _ _ _ := rfl

/-- Tarski universe structure on `typesCwF.{u + 1}` internalizing `Type u`. -/
@[expose] def typesUnivStructure : CategoryWithFamilies.UnivStructure typesCwF.{u + 1} where
  univTy _ _ := ULift.{u + 1} (Type u)
  univTy_subst _ := rfl
  el a x := ULift.{u + 1} (a x).down
  el_subst _ _ := rfl

/-- Canonical model of extensional type theory on `typesCwF.{u + 1}`, demonstrating joint
inhabitation of all connective structures (`Π`, `Σ`, extensional `Id`, `Empty`, `Unit`, `Bool`,
`Nat`, and a Tarski universe of `Type u`-small types). -/
@[expose] def typesETTCwF : CategoryWithFamilies.ExtensionalTypeTheoryCwF typesCwF.{u + 1} where
  pi := typesPiStructure.{u + 1}
  sigma := typesSigmaStructure.{u + 1}
  id := typesExtIdStructure.{u + 1}
  empty := typesEmptyStructure.{u + 1}
  unit := typesUnitStructure.{u + 1}
  bool := typesBoolStructure.{u + 1}
  nat := typesNatStructure.{u + 1}
  univ := typesUnivStructure.{u}

end TypeModelConnectives

end PaperLib.CategoryTheory
