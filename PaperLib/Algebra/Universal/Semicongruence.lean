module

public import PaperLib.Algebra.Universal.Polynomial

/-!
# Semicongruences, Relational Algebra, Alternating Chains, and Mal'cev Collapse

Theory of `L`-semicongruences (reflexive binary relations compatible with all function symbols of
`L`) over an arbitrary first-order language `L`:

- **Core structure and subalgebra / congruence correspondence**: `Semicongruence`, `FunLike`
  coercion, `Semicongruence.realize_term`, subalgebra view `Semicongruence.toSubstructure` and
  `Semicongruence.ofSubstructure`, forgetful map `Congruence.toSemicongruence`, and symmetric
  transitive upgrade `Semicongruence.toCongruence`.
- **Complete lattice structure**: `CompleteLattice (L.Semicongruence M)` via `completeLatticeOfInf`,
  directed union formulas `Semicongruence.mem_iSup_of_directed` and
  `Semicongruence.mem_sSup_of_directedOn`, and nontriviality characterizations.
- **Relational algebra and set actions**: converse `Semicongruence.opposite` (`R°`), relational
  composition `Semicongruence.comp` (forming a monoid with unit `⊥` and involution `°`), relational
  powers `Semicongruence.relPow`, and set actions `Semicongruence.leftSet` and
  `Semicongruence.rightSet`.
- **Inductive and syntactic term generation**: `Semicongruence.SemiGenRel`,
  `Semicongruence.semiGen`, `Semicongruence.semiGenSet`, subalgebra closure identification
  `Semicongruence.toSubstructure_semiGenSet`, and syntactic term characterizations
  `Semicongruence.mem_semiGen_iff_exists_term` and
  `Semicongruence.mem_semiGenSet_prod_singleton_iff_exists_term`.
- **Alternating chains and Mal'cev collapse**: `Semicongruence.altRel`, Chajda's alternating-chain
  congruence formula `Semicongruence.conGen_toSemicongruence_eq_iSup_altRel` and
  `Semicongruence.conGen_semiGen_iff_exists_altRel` together with zigzag set-action formulas, and
  the Mal'cev semicongruence-to-congruence collapse theorem (`IsMalcevTermOn`).
- **Concrete Boolean separation models**: non-symmetric `boolAndLeSemicongruence` on `BoolAnd`
  (`not_exists_congruence_toSemicongruence_boolAndLe`) vs. Mal'cev collapse on `BoolXor`
  (`boolXor_semicongruence_isCongruence`).

## Main declarations

- `FirstOrder.Language.Semicongruence`, `FirstOrder.Language.Semicongruence.realize_term`,
  `FirstOrder.Language.Semicongruence.toSubstructure`,
  `FirstOrder.Language.Semicongruence.ofSubstructure`,
  `FirstOrder.Language.Congruence.toSemicongruence`,
  `FirstOrder.Language.Semicongruence.toCongruence`.
- `FirstOrder.Language.Semicongruence.instCompleteLattice`,
  `FirstOrder.Language.Semicongruence.mem_iSup_of_directed`,
  `FirstOrder.Language.Semicongruence.mem_sSup_of_directedOn`,
  `FirstOrder.Language.Semicongruence.nontrivial_iff`.
- `FirstOrder.Language.Semicongruence.opposite`, `FirstOrder.Language.Semicongruence.comp`,
  `FirstOrder.Language.Semicongruence.relPow`, `FirstOrder.Language.Semicongruence.leftSet`,
  `FirstOrder.Language.Semicongruence.rightSet`.
- `FirstOrder.Language.Semicongruence.SemiGenRel`,
  `FirstOrder.Language.Semicongruence.semiGen`, `FirstOrder.Language.Semicongruence.semiGenSet`,
  `FirstOrder.Language.Semicongruence.toSubstructure_semiGenSet`,
  `FirstOrder.Language.Semicongruence.mem_semiGen_iff_exists_term`,
  `FirstOrder.Language.Semicongruence.mem_semiGenSet_prod_singleton_iff_exists_term`.
- `FirstOrder.Language.Semicongruence.altRel`,
  `FirstOrder.Language.Semicongruence.conGen_toSemicongruence_eq_iSup_altRel`,
  `FirstOrder.Language.Semicongruence.conGen_semiGen_iff_exists_altRel`,
  `FirstOrder.Language.IsMalcevTermOn`,
  `FirstOrder.Language.IsMalcevTermOn.symmetric_of_semicongruence`,
  `FirstOrder.Language.IsMalcevTermOn.transitive_of_semicongruence`,
  `FirstOrder.Language.IsMalcevTermOn.conGen_toSemicongruence_eq`.
- `FirstOrder.Language.boolAndLeSemicongruence`,
  `FirstOrder.Language.not_exists_congruence_toSemicongruence_boolAndLe`,
  `FirstOrder.Language.boolXorMalcevTerm`,
  `FirstOrder.Language.boolXor_semicongruence_isCongruence`.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

/-- An `L`-semicongruence on an `L`-structure `M` is a reflexive binary relation on `M`
compatible coordinatewise with every function symbol of `L`. -/
structure Semicongruence (L : Language.{u, v}) (M : Type w) [L.Structure M] where
  /-- Underlying binary relation of the semicongruence. -/
  r : M → M → Prop
  /-- Reflexivity: every element of `M` is related to itself. -/
  refl' : ∀ x : M, r x x
  /-- Function interpretations preserve the relation coordinatewise. -/
  fun_equiv' : ∀ {n : ℕ} (f : L.Functions n) {x y : Fin n → M},
    (∀ i, r (x i) (y i)) → r (Structure.funMap f x) (Structure.funMap f y)

namespace Semicongruence

/-! ### Core `FunLike` API and Substructure / Congruence Conversions -/

section Core

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Coercion from an `L`-semicongruence to its underlying binary relation. -/
instance instFunLike : FunLike (L.Semicongruence M) M (M → Prop) where
  coe R := R.r
  coe_injective := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    cases h
    rfl

/-- The underlying relation `R.r` of an `L`-semicongruence equals its function coercion `⇑R`. -/
@[simp] theorem rel_eq_coe (R : L.Semicongruence M) : R.r = ⇑R := rfl

/-- Two `L`-semicongruences on `M` are equal iff they relate the same pairs of elements. -/
@[ext] theorem ext {R S : L.Semicongruence M} (h : ∀ x y, R x y ↔ S x y) : R = S :=
  DFunLike.coe_injective (funext₂ fun x y ↦ propext (h x y))

/-- Every `L`-semicongruence is reflexive. -/
protected theorem refl (R : L.Semicongruence M) (x : M) : R x x := R.refl' x

/-- Typeclass instance witnessing reflexivity `Std.Refl` of every `L`-semicongruence. -/
instance instRefl (R : L.Semicongruence M) : Std.Refl R := ⟨R.refl⟩

/-- Every `L`-semicongruence is preserved coordinatewise by every function symbol of `L`. -/
protected theorem fun_equiv (R : L.Semicongruence M) {n : ℕ} (f : L.Functions n)
    {x y : Fin n → M} (h : ∀ i, R (x i) (y i)) :
    R (Structure.funMap f x) (Structure.funMap f y) := R.fun_equiv' f h

/-- Term realization respects `L`-semicongruences under coordinatewise related variable
assignments. -/
theorem realize_term {α : Type*} (R : L.Semicongruence M) (t : L.Term α) {v₁ v₂ : α → M}
    (hv : ∀ a, R (v₁ a) (v₂ a)) : R (t.realize v₁) (t.realize v₂) := by
  induction t with
  | var a => exact hv a
  | func f _ ih => exact R.fun_equiv f ih

/-- View an `L`-semicongruence `R` on `M` as an `L`-substructure of `M × M` containing the
diagonal. -/
def toSubstructure (R : L.Semicongruence M) : L.Substructure (M × M) where
  carrier := {p : M × M | R p.1 p.2}
  fun_mem {_} f {_} hx := R.fun_equiv f hx

/-- Definitional unfolding of `Semicongruence.toSubstructure`. -/
theorem toSubstructure_def (R : L.Semicongruence M) :
    R.toSubstructure = ⟨{p : M × M | R p.1 p.2}, fun {_} f {_} hx ↦ R.fun_equiv f hx⟩ := rfl

/-- A pair `p : M × M` lies in `R.toSubstructure` iff `R p.1 p.2`. -/
@[simp, grind =] theorem mem_toSubstructure (R : L.Semicongruence M) (p : M × M) :
    p ∈ R.toSubstructure ↔ R p.1 p.2 := Iff.rfl

/-- Every diagonal pair `(x, x)` belongs to `R.toSubstructure`. -/
theorem mem_toSubstructure_diag (R : L.Semicongruence M) (x : M) :
    (x, x) ∈ R.toSubstructure := R.refl x

/-- Construct an `L`-semicongruence on `M` from an `L`-substructure `S` of `M × M` containing
the diagonal `{(x, x) | x : M}`. -/
def ofSubstructure (S : L.Substructure (M × M)) (hdiag : ∀ x : M, (x, x) ∈ S) :
    L.Semicongruence M where
  r x y := (x, y) ∈ S
  refl' := hdiag
  fun_equiv' {_} f {x y} h := S.fun_mem f (x := fun i ↦ (x i, y i)) h

/-- Definitional unfolding of `Semicongruence.ofSubstructure`. -/
theorem ofSubstructure_def (S : L.Substructure (M × M)) (hdiag : ∀ x : M, (x, x) ∈ S) :
    ofSubstructure S hdiag =
      ⟨fun x y ↦ (x, y) ∈ S, hdiag, fun {_} f {x y} h ↦
        S.fun_mem f (x := fun i ↦ (x i, y i)) h⟩ := rfl

/-- Two elements `x, y` are related by `ofSubstructure S hdiag` iff `(x, y) ∈ S`. -/
@[simp, grind =] theorem ofSubstructure_rel (S : L.Substructure (M × M))
    (hdiag : ∀ x : M, (x, x) ∈ S) (x y : M) : ofSubstructure S hdiag x y ↔ (x, y) ∈ S := Iff.rfl

/-- Converting `ofSubstructure S hdiag` back to a substructure of `M × M` recovers `S`. -/
@[simp] theorem toSubstructure_ofSubstructure (S : L.Substructure (M × M))
    (hdiag : ∀ x : M, (x, x) ∈ S) : (ofSubstructure S hdiag).toSubstructure = S :=
  Substructure.ext fun _ ↦ Iff.rfl

/-- Converting `R.toSubstructure` back to a semicongruence recovers `R`. -/
@[simp] theorem ofSubstructure_toSubstructure (R : L.Semicongruence M) :
    ofSubstructure R.toSubstructure R.mem_toSubstructure_diag = R := ext fun _ _ ↦ Iff.rfl

/-- Upgrade a symmetric and transitive `L`-semicongruence `R` on `M` to an `L`-congruence. -/
def toCongruence (R : L.Semicongruence M) (hsymm : Std.Symm R) (htrans : IsTrans M R) :
    L.Congruence M where
  toSetoid := ⟨R, ⟨R.refl, fun h ↦ hsymm.symm _ _ h, fun h₁ h₂ ↦ htrans.trans _ _ _ h₁ h₂⟩⟩
  fun_equiv' {_} f {_ _} h := R.fun_equiv f h

/-- Definitional unfolding of `Semicongruence.toCongruence`. -/
theorem toCongruence_def (R : L.Semicongruence M) (hsymm : Std.Symm R) (htrans : IsTrans M R) :
    R.toCongruence hsymm htrans =
      ⟨⟨R, ⟨R.refl, fun h ↦ hsymm.symm _ _ h, fun h₁ h₂ ↦ htrans.trans _ _ _ h₁ h₂⟩⟩,
        fun {_} f {_ _} h ↦ R.fun_equiv f h⟩ := rfl

/-- Two elements `x, y` are related by `R.toCongruence hsymm htrans` iff `R x y`. -/
@[simp, grind =] theorem toCongruence_apply (R : L.Semicongruence M) (hsymm : Std.Symm R)
    (htrans : IsTrans M R) (x y : M) : R.toCongruence hsymm htrans x y ↔ R x y := Iff.rfl

end Core

end Semicongruence

namespace Congruence

section ToSemicongruence

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- View an `L`-congruence `c` on `M` as an `L`-semicongruence by forgetting symmetry and
transitivity. -/
def toSemicongruence (c : L.Congruence M) : L.Semicongruence M where
  r := c
  refl' := c.refl
  fun_equiv' {_} f {_ _} h := c.fun_equiv f h

/-- Definitional unfolding of `Congruence.toSemicongruence`. -/
theorem toSemicongruence_def (c : L.Congruence M) :
    c.toSemicongruence = ⟨c, c.refl, fun {_} f {_ _} h ↦ c.fun_equiv f h⟩ := rfl

/-- Two elements `x, y` are related by `c.toSemicongruence` iff `c x y`. -/
@[simp, grind =] theorem toSemicongruence_apply (c : L.Congruence M) (x y : M) :
    c.toSemicongruence x y ↔ c x y := Iff.rfl

/-- The forgetful map `Congruence.toSemicongruence` is injective. -/
theorem toSemicongruence_injective :
    Function.Injective (toSemicongruence (L := L) (M := M)) :=
  fun c d h ↦ ext fun x y ↦ by rw [← toSemicongruence_apply c, ← toSemicongruence_apply d, h]

/-- Two `L`-congruences have equal underlying semicongruences iff they are equal. -/
@[simp] theorem toSemicongruence_inj {c d : L.Congruence M} :
    c.toSemicongruence = d.toSemicongruence ↔ c = d :=
  toSemicongruence_injective.eq_iff

end ToSemicongruence

end Congruence

namespace Semicongruence

section RoundTrip

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Forgetting equivalence properties from `R.toCongruence hsymm htrans` recovers `R`. -/
@[simp] theorem toSemicongruence_toCongruence (R : L.Semicongruence M) (hsymm : Std.Symm R)
    (htrans : IsTrans M R) : (R.toCongruence hsymm htrans).toSemicongruence = R :=
  ext fun _ _ ↦ Iff.rfl

/-- Upgrading `c.toSemicongruence` back to a congruence recovers `c`. -/
@[simp] theorem toCongruence_toSemicongruence (c : L.Congruence M) :
    c.toSemicongruence.toCongruence ⟨fun _ _ h ↦ c.symm h⟩
      ⟨fun _ _ _ h₁ h₂ ↦ c.trans h₁ h₂⟩ = c :=
  Congruence.ext fun _ _ ↦ Iff.rfl

end RoundTrip

/-! ### Complete Lattice Structure and Directed Unions -/

section Lattice

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Inclusion order on `L`-semicongruences: `R ≤ S` iff every `R`-related pair is `S`-related. -/
instance instLE : LE (L.Semicongruence M) := ⟨fun R S ↦ ∀ ⦃x y : M⦄, R x y → S x y⟩

/-- Definitional characterization of inclusion `R ≤ S` on `L`-semicongruences. -/
theorem le_def {R S : L.Semicongruence M} : R ≤ S ↔ ∀ ⦃x y : M⦄, R x y → S x y := Iff.rfl

/-- Partial order on `L`-semicongruences by relation inclusion. -/
instance instPartialOrder : PartialOrder (L.Semicongruence M) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Greatest `L`-semicongruence `⊤`, relating all pairs in `M`. -/
instance instTop : Top (L.Semicongruence M) :=
  ⟨⟨fun _ _ ↦ True, fun _ ↦ trivial, fun {_} _ {_ _} _ ↦ trivial⟩⟩

/-- The top semicongruence `⊤` relates every pair of elements in `M`. -/
@[simp] theorem top_rel (x y : M) : (⊤ : L.Semicongruence M) x y := trivial

/-- Least `L`-semicongruence `⊥`, given by equality on `M`. -/
instance instBot : Bot (L.Semicongruence M) :=
  ⟨⟨(· = ·), fun _ ↦ rfl, fun {_} f {_ _} h ↦ congrArg (Structure.funMap f) (funext h)⟩⟩

/-- The bottom semicongruence `⊥` relates two elements iff they are equal. -/
@[simp, grind =] theorem bot_rel {x y : M} : (⊥ : L.Semicongruence M) x y ↔ x = y := Iff.rfl

/-- `L.Semicongruence M` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (L.Semicongruence M) := ⟨⊥⟩

/-- Binary infimum of `L`-semicongruences, given by pointwise conjunction. -/
instance instMin : Min (L.Semicongruence M) :=
  ⟨fun R S ↦ ⟨fun x y ↦ R x y ∧ S x y, fun x ↦ ⟨R.refl x, S.refl x⟩,
    fun {_} f {_ _} h ↦ ⟨R.fun_equiv f fun i ↦ (h i).1, S.fun_equiv f fun i ↦ (h i).2⟩⟩⟩

/-- Binary infimum `R ⊓ S` relates two elements iff both `R` and `S` relate them. -/
@[simp, grind =] theorem inf_rel {R S : L.Semicongruence M} {x y : M} :
    (R ⊓ S) x y ↔ R x y ∧ S x y := Iff.rfl

/-- Arbitrary infimum of a set of `L`-semicongruences, given by relation intersection. -/
instance instInfSet : InfSet (L.Semicongruence M) where
  sInf S :=
    { r := fun x y ↦ ∀ R ∈ S, R x y
      refl' := fun x R _ ↦ R.refl x
      fun_equiv' := fun {_} f {_ _} h R hR ↦ R.fun_equiv f fun i ↦ h i R hR }

/-- Arbitrary infimum `sInf S` relates two elements iff every `R ∈ S` relates them. -/
@[simp, grind =] theorem sInf_rel {S : Set (L.Semicongruence M)} {x y : M} :
    sInf S x y ↔ ∀ R ∈ S, R x y := Iff.rfl

/-- Complete lattice structure on `L.Semicongruence M`. -/
instance instCompleteLattice : CompleteLattice (L.Semicongruence M) where
  __ := completeLatticeOfInf (L.Semicongruence M) fun _ ↦
    ⟨fun R hR _ _ h ↦ h R hR, fun _ hS _ _ h _ hR ↦ hS hR h⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le R x _ h := (bot_rel.mp h) ▸ R.refl x

/-- Indexed infimum `⨅ i, R i` relates two elements iff every `R i` relates them. -/
@[simp, grind =] theorem iInf_rel {ι : Sort*} {R : ι → L.Semicongruence M} {x y : M} :
    (⨅ i, R i) x y ↔ ∀ i, R i x y := by simp [iInf]

/-- Supremum of a nonempty directed indexed family of `L`-semicongruences is given by the
set-theoretic union of the underlying binary relations. -/
theorem mem_iSup_of_directed {ι : Type*} [Nonempty ι] {R : ι → L.Semicongruence M}
    (hR : Directed (· ≤ ·) R) {x y : M} : (⨆ i, R i) x y ↔ ∃ i, R i x y := by
  let u : L.Semicongruence M :=
    { r := fun a b ↦ ∃ i, R i a b
      refl' := fun a ↦ let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (R i₀).refl a⟩
      fun_equiv' := fun {_} f {_ _} h ↦ by
        choose idx hidx using h
        obtain ⟨k, hk⟩ := hR.finite_le idx
        exact ⟨k, (R k).fun_equiv f fun j ↦ hk j (hidx j)⟩ }
  have hu : (⨆ i, R i) = u :=
    le_antisymm (iSup_le fun i _ _ hab ↦ ⟨i, hab⟩) fun _ _ ⟨i, hab⟩ ↦ le_iSup R i hab
  rw [hu]; rfl

/-- Supremum of a nonempty directed set of `L`-semicongruences is given by set-theoretic union. -/
theorem mem_sSup_of_directedOn {S : Set (L.Semicongruence M)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x y : M} : sSup S x y ↔ ∃ R ∈ S, R x y := by
  have : Nonempty S := hne.to_subtype
  rw [sSup_eq_iSup', mem_iSup_of_directed hS.directed_val]; simp

/-- `L.Semicongruence M` is a subsingleton iff the carrier `M` is a subsingleton. -/
theorem subsingleton_iff : Subsingleton (L.Semicongruence M) ↔ Subsingleton M := by
  refine ⟨fun _ ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ⟨fun R S ↦ ext fun x y ↦ ?_⟩⟩
  · have hbt : (⊥ : L.Semicongruence M) = ⊤ := Subsingleton.elim _ _
    exact bot_rel.mp (hbt.symm ▸ top_rel x y)
  · obtain rfl : x = y := Subsingleton.elim x y
    exact ⟨fun _ ↦ S.refl x, fun _ ↦ R.refl x⟩

/-- `L.Semicongruence M` is nontrivial iff the carrier `M` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (L.Semicongruence M) ↔ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_subsingleton_iff_nontrivial]

/-- On a subsingleton carrier, `L.Semicongruence M` is a subsingleton. -/
instance instSubsingleton [Subsingleton M] : Subsingleton (L.Semicongruence M) :=
  subsingleton_iff.mpr inferInstance

/-- On a nontrivial carrier, `L.Semicongruence M` is nontrivial. -/
instance instNontrivial [Nontrivial M] : Nontrivial (L.Semicongruence M) :=
  nontrivial_iff.mpr inferInstance

/-- `⊥ = ⊤` in `L.Semicongruence M` iff `M` is a subsingleton. -/
theorem bot_eq_top_iff : (⊥ : L.Semicongruence M) = ⊤ ↔ Subsingleton M := by
  rw [← subsingleton_iff (L := L), subsingleton_iff_bot_eq_top]

/-- `⊥ ≠ ⊤` in `L.Semicongruence M` iff `M` is nontrivial. -/
theorem bot_ne_top_iff : (⊥ : L.Semicongruence M) ≠ ⊤ ↔ Nontrivial M := by
  rw [ne_eq, bot_eq_top_iff, not_subsingleton_iff_nontrivial]

/-- Embedding `Semicongruence` into `Substructure (M × M)` preserves and reflects `≤`. -/
@[simp] theorem toSubstructure_le_toSubstructure_iff {R S : L.Semicongruence M} :
    R.toSubstructure ≤ S.toSubstructure ↔ R ≤ S :=
  ⟨fun h x y hxy ↦ h ((R.mem_toSubstructure (x, y)).mpr hxy), fun h _ hp ↦ h hp⟩

end Lattice

end Semicongruence

namespace Congruence

section LatticeBridge

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- `Congruence.toSemicongruence` preserves and reflects `≤`. -/
@[simp] theorem toSemicongruence_le_iff {c d : L.Congruence M} :
    c.toSemicongruence ≤ d.toSemicongruence ↔ c ≤ d := Iff.rfl

/-- `Congruence.toSemicongruence` sends `⊥` to `⊥`. -/
@[simp] theorem toSemicongruence_bot :
    (⊥ : L.Congruence M).toSemicongruence = ⊥ :=
  Semicongruence.ext fun _ _ ↦ bot_rel.trans Semicongruence.bot_rel.symm

/-- `Congruence.toSemicongruence` sends `⊤` to `⊤`. -/
@[simp] theorem toSemicongruence_top :
    (⊤ : L.Congruence M).toSemicongruence = ⊤ :=
  Semicongruence.ext fun x y ↦ ⟨fun _ ↦ Semicongruence.top_rel x y, fun _ ↦ top_rel x y⟩

/-- `Congruence.toSemicongruence` preserves binary meets `⊓`. -/
@[simp] theorem toSemicongruence_inf (c d : L.Congruence M) :
    (c ⊓ d).toSemicongruence = c.toSemicongruence ⊓ d.toSemicongruence :=
  Semicongruence.ext fun _ _ ↦ by simp

/-- `Congruence.toSemicongruence` preserves arbitrary meets `sInf`. -/
@[simp] theorem toSemicongruence_sInf (S : Set (L.Congruence M)) :
    (sInf S).toSemicongruence = sInf (toSemicongruence '' S) :=
  Semicongruence.ext fun _ _ ↦ by simp

/-- `Congruence.toSemicongruence` preserves indexed meets `⨅`. -/
@[simp] theorem toSemicongruence_iInf {ι : Sort*} (c : ι → L.Congruence M) :
    (⨅ i, c i).toSemicongruence = ⨅ i, (c i).toSemicongruence :=
  Semicongruence.ext fun _ _ ↦ by simp

end LatticeBridge

end Congruence

namespace Semicongruence

/-! ### Relational Algebra: Converse, Composition, Powers, and Set Actions -/

section RelationalAlgebra

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The opposite (converse) semicongruence `R°`, defined by `R° x y ↔ R y x`. -/
def opposite (R : L.Semicongruence M) : L.Semicongruence M where
  r x y := R y x
  refl' := R.refl
  fun_equiv' {_} f {_ _} h := R.fun_equiv f h

/-- Scoped postfix notation `R°` for `Semicongruence.opposite R`. -/
scoped postfix:max "°" => Semicongruence.opposite

/-- Definitional unfolding of `Semicongruence.opposite`. -/
theorem opposite_def (R : L.Semicongruence M) :
    R.opposite = ⟨fun x y ↦ R y x, R.refl, fun {_} f {_ _} h ↦ R.fun_equiv f h⟩ := rfl

/-- `R°` relates `x` and `y` iff `R` relates `y` and `x`. -/
@[simp, grind =] theorem opposite_rel {R : L.Semicongruence M} {x y : M} :
    R° x y ↔ R y x := Iff.rfl

/-- Taking the opposite semicongruence twice recovers `R`. -/
@[simp] theorem opposite_opposite (R : L.Semicongruence M) : R°° = R := ext fun _ _ ↦ Iff.rfl

/-- The opposite of `⊥` is `⊥`. -/
@[simp] theorem opposite_bot : (⊥ : L.Semicongruence M)° = ⊥ := ext fun _ _ ↦ eq_comm

/-- The opposite of `⊤` is `⊤`. -/
@[simp] theorem opposite_top : (⊤ : L.Semicongruence M)° = ⊤ := ext fun _ _ ↦ Iff.rfl

/-- `R° ≤ S°` iff `R ≤ S`. -/
@[simp] theorem opposite_le_opposite_iff {R S : L.Semicongruence M} : R° ≤ S° ↔ R ≤ S :=
  ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hxy ↦ h hxy⟩

/-- Taking opposite semicongruences is monotone. -/
theorem opposite_mono {R S : L.Semicongruence M} (h : R ≤ S) : R° ≤ S° :=
  opposite_le_opposite_iff.mpr h

/-- A semicongruence `R` is symmetric iff `R° = R`. -/
theorem symmetric_iff_opposite_eq {R : L.Semicongruence M} : Std.Symm R ↔ R° = R :=
  ⟨fun h ↦ ext fun _ _ ↦ ⟨fun hxy ↦ h.symm _ _ hxy, fun hxy ↦ h.symm _ _ hxy⟩,
    fun h ↦ ⟨fun _ _ hxy ↦ h ▸ hxy⟩⟩

/-- Relational composition `R.comp S` of two `L`-semicongruences `R` and `S`, relating `x` and
`z` whenever `∃ y, R x y ∧ S y z`. -/
def comp (R S : L.Semicongruence M) : L.Semicongruence M where
  r x z := ∃ y : M, R x y ∧ S y z
  refl' x := ⟨x, R.refl x, S.refl x⟩
  fun_equiv' {_} f {_ _} h := by
    choose w hw using h
    exact ⟨Structure.funMap f w, R.fun_equiv f fun i ↦ (hw i).1, S.fun_equiv f fun i ↦ (hw i).2⟩

/-- Definitional unfolding of `Semicongruence.comp`. -/
theorem comp_def (R S : L.Semicongruence M) :
    R.comp S = ⟨fun x z ↦ ∃ y : M, R x y ∧ S y z, fun x ↦ ⟨x, R.refl x, S.refl x⟩,
      fun {_} f {_ _} h ↦ by
        choose w hw using h
        exact ⟨Structure.funMap f w, R.fun_equiv f fun i ↦ (hw i).1,
          S.fun_equiv f fun i ↦ (hw i).2⟩⟩ := rfl

/-- `R.comp S` relates `x` and `z` iff `∃ y, R x y ∧ S y z`. -/
@[simp, grind =] theorem comp_rel {R S : L.Semicongruence M} {x z : M} :
    R.comp S x z ↔ ∃ y : M, R x y ∧ S y z := Iff.rfl

/-- Relational composition of semicongruences is associative. -/
theorem comp_assoc (R S T : L.Semicongruence M) :
    (R.comp S).comp T = R.comp (S.comp T) := by
  ext x w
  exact ⟨fun ⟨z, ⟨y, hxy, hyz⟩, hzw⟩ ↦ ⟨y, hxy, z, hyz, hzw⟩,
    fun ⟨y, hxy, z, hyz, hzw⟩ ↦ ⟨z, ⟨y, hxy, hyz⟩, hzw⟩⟩

/-- `⊥` is a left identity for relational composition `comp`. -/
@[simp] theorem bot_comp (R : L.Semicongruence M) : (⊥ : L.Semicongruence M).comp R = R := by
  ext x y; exact ⟨fun ⟨z, hxz, hzy⟩ ↦ (bot_rel.mp hxz) ▸ hzy, fun h ↦ ⟨x, bot_rel.mpr rfl, h⟩⟩

/-- `⊥` is a right identity for relational composition `comp`. -/
@[simp] theorem comp_bot (R : L.Semicongruence M) : R.comp ⊥ = R := by
  ext x y; exact ⟨fun ⟨z, hxz, hzy⟩ ↦ (bot_rel.mp hzy) ▸ hxz, fun h ↦ ⟨y, h, bot_rel.mpr rfl⟩⟩

/-- `⊤` absorbs any semicongruence on the left under `comp`. -/
@[simp] theorem top_comp (R : L.Semicongruence M) : (⊤ : L.Semicongruence M).comp R = ⊤ :=
  le_antisymm le_top fun _ z _ ↦ ⟨z, trivial, R.refl z⟩

/-- `⊤` absorbs any semicongruence on the right under `comp`. -/
@[simp] theorem comp_top (R : L.Semicongruence M) : R.comp ⊤ = ⊤ :=
  le_antisymm le_top fun x _ _ ↦ ⟨x, R.refl x, trivial⟩

/-- Relational composition is monotone in both arguments. -/
theorem comp_mono {R₁ R₂ S₁ S₂ : L.Semicongruence M} (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) :
    R₁.comp S₁ ≤ R₂.comp S₂ := fun _ _ ⟨y, h₁, h₂⟩ ↦ ⟨y, hR h₁, hS h₂⟩

/-- Any semicongruence `R` is contained in `R.comp S`. -/
theorem le_comp_left (R S : L.Semicongruence M) : R ≤ R.comp S :=
  fun _ y hxy ↦ ⟨y, hxy, S.refl y⟩

/-- Any semicongruence `S` is contained in `R.comp S`. -/
theorem le_comp_right (R S : L.Semicongruence M) : S ≤ R.comp S :=
  fun x _ hxy ↦ ⟨x, R.refl x, hxy⟩

/-- Opposite reverses relational composition: `(R.comp S)° = S°.comp R°`. -/
theorem opposite_comp (R S : L.Semicongruence M) : (R.comp S)° = S°.comp R° := by
  ext x z; exact ⟨fun ⟨y, hzy, hyx⟩ ↦ ⟨y, hyx, hzy⟩, fun ⟨y, hxy, hyz⟩ ↦ ⟨y, hyz, hxy⟩⟩

/-- `n`-fold relational power `R.relPow n` of an `L`-semicongruence `R`, defined recursively by
`R.relPow 0 = ⊥` and `R.relPow (n + 1) = (R.relPow n).comp R`. -/
def relPow (R : L.Semicongruence M) : ℕ → L.Semicongruence M
  | 0 => ⊥
  | n + 1 => (relPow R n).comp R

/-- Zero-th relational power `R.relPow 0` equals `⊥`. -/
@[simp] theorem relPow_zero (R : L.Semicongruence M) : R.relPow 0 = ⊥ := rfl

/-- Successor relational power `R.relPow (n + 1)` equals `(R.relPow n).comp R`. -/
@[simp] theorem relPow_succ (R : L.Semicongruence M) (n : ℕ) :
    R.relPow (n + 1) = (R.relPow n).comp R := rfl

/-- First relational power `R.relPow 1` equals `R`. -/
theorem relPow_one (R : L.Semicongruence M) : R.relPow 1 = R := bot_comp R

/-- `R` commutes with every relational power `R.relPow n` under composition. -/
theorem comp_relPow_comm (R : L.Semicongruence M) (n : ℕ) :
    R.comp (R.relPow n) = (R.relPow n).comp R := by
  induction n with
  | zero => simp
  | succ n ih => rw [relPow_succ, ← comp_assoc, ih, comp_assoc]

/-- Additive law for relational powers:
`R.relPow (m + n) = (R.relPow m).comp (R.relPow n)`. -/
theorem relPow_add (R : L.Semicongruence M) (m n : ℕ) :
    R.relPow (m + n) = (R.relPow m).comp (R.relPow n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, relPow_succ, ih, relPow_succ, comp_assoc]

/-- Relational power `relPow` is monotone in its base semicongruence. -/
theorem relPow_mono {R S : L.Semicongruence M} (h : R ≤ S) (n : ℕ) : R.relPow n ≤ S.relPow n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact comp_mono ih h

/-- Relational powers are monotone in the exponent: `m ≤ n → R.relPow m ≤ R.relPow n`. -/
theorem relPow_le_relPow (R : L.Semicongruence M) {m n : ℕ} (h : m ≤ n) :
    R.relPow m ≤ R.relPow n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_comp_left _ _)

/-- Opposite commutes with relational powers: `(R.relPow n)° = R°.relPow n`. -/
theorem opposite_relPow (R : L.Semicongruence M) (n : ℕ) : (R.relPow n)° = R°.relPow n := by
  induction n with
  | zero => simp
  | succ n ih => rw [relPow_succ, opposite_comp, ih, comp_relPow_comm, relPow_succ]

/-- Every relational power of a transitive semicongruence `R` is bounded above by `R`. -/
theorem relPow_le_of_transitive {R : L.Semicongruence M} (ht : IsTrans M R) (n : ℕ) :
    R.relPow n ≤ R := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro x z ⟨y, hxy, hyz⟩
    exact ht.trans x y z (ih hxy) hyz

/-- Left relational image `leftSet R I = {x | ∃ y ∈ I, R x y}` of a set `I` under `R`. -/
def leftSet {α : Type*} (R : α → α → Prop) (I : Set α) : Set α := {x | ∃ y ∈ I, R x y}

/-- Definitional unfolding of `Semicongruence.leftSet`. -/
theorem leftSet_def {α : Type*} (R : α → α → Prop) (I : Set α) :
    leftSet R I = {x | ∃ y ∈ I, R x y} := rfl

/-- Membership characterization for `leftSet R I`. -/
@[simp, grind =] theorem mem_leftSet_iff {α : Type*} (R : α → α → Prop) (I : Set α) (x : α) :
    x ∈ leftSet R I ↔ ∃ y ∈ I, R x y := Iff.rfl

/-- Right relational image `rightSet I R = {x | ∃ y ∈ I, R y x}` of a set `I` under `R`. -/
def rightSet {α : Type*} (I : Set α) (R : α → α → Prop) : Set α := {x | ∃ y ∈ I, R y x}

/-- Definitional unfolding of `Semicongruence.rightSet`. -/
theorem rightSet_def {α : Type*} (I : Set α) (R : α → α → Prop) :
    rightSet I R = {x | ∃ y ∈ I, R y x} := rfl

/-- Membership characterization for `rightSet I R`. -/
@[simp, grind =] theorem mem_rightSet_iff {α : Type*} (I : Set α) (R : α → α → Prop) (x : α) :
    x ∈ rightSet I R ↔ ∃ y ∈ I, R y x := Iff.rfl

/-- Left set action by `⊥` is the identity on subsets. -/
theorem leftSet_bot (I : Set M) : leftSet (⊥ : L.Semicongruence M) I = I := by
  ext x; simp

/-- Right set action by `⊥` is the identity on subsets. -/
theorem rightSet_bot (I : Set M) : rightSet I (⊥ : L.Semicongruence M) = I := by
  ext x; simp

/-- Left set action turns relational composition into function composition. -/
theorem leftSet_comp (R S : L.Semicongruence M) (I : Set M) :
    leftSet (R.comp S) I = leftSet R (leftSet S I) := by
  ext x
  refine ⟨fun ⟨z, hz, y, hxy, hyz⟩ ↦ ⟨y, ⟨z, hz, hyz⟩, hxy⟩,
    fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ ↦ ⟨z, hz, y, hxy, hyz⟩⟩

/-- Right set action turns relational composition into sequential application. -/
theorem rightSet_comp (I : Set M) (R S : L.Semicongruence M) :
    rightSet I (R.comp S) = rightSet (rightSet I R) S := by
  ext z
  refine ⟨fun ⟨x, hx, y, hxy, hyz⟩ ↦ ⟨y, ⟨x, hx, hxy⟩, hyz⟩,
    fun ⟨y, ⟨x, hx, hxy⟩, hyz⟩ ↦ ⟨x, hx, y, hxy, hyz⟩⟩

/-- Monotonicity of `leftSet` in both the relation and the subset. -/
theorem leftSet_mono {α : Type*} {R₁ R₂ : α → α → Prop} (hR : ∀ ⦃x y⦄, R₁ x y → R₂ x y)
    {I₁ I₂ : Set α} (hI : I₁ ⊆ I₂) : leftSet R₁ I₁ ⊆ leftSet R₂ I₂ :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, hI hy, hR hxy⟩

/-- Monotonicity of `rightSet` in both the subset and the relation. -/
theorem rightSet_mono {α : Type*} {I₁ I₂ : Set α} (hI : I₁ ⊆ I₂) {R₁ R₂ : α → α → Prop}
    (hR : ∀ ⦃x y⦄, R₁ x y → R₂ x y) : rightSet I₁ R₁ ⊆ rightSet I₂ R₂ :=
  fun _ ⟨y, hy, hyx⟩ ↦ ⟨y, hI hy, hR hyx⟩

/-- Any reflexive relation satisfies `I ⊆ leftSet R I`. -/
theorem subset_leftSet_of_refl {α : Type*} {R : α → α → Prop} (hR : Std.Refl R)
    (I : Set α) : I ⊆ leftSet R I :=
  fun x hx ↦ ⟨x, hx, hR.refl x⟩

/-- Any reflexive relation satisfies `I ⊆ rightSet I R`. -/
theorem subset_rightSet_of_refl {α : Type*} (I : Set α) {R : α → α → Prop}
    (hR : Std.Refl R) : I ⊆ rightSet I R :=
  fun x hx ↦ ⟨x, hx, hR.refl x⟩

/-- Left set action of `R°` equals right set action of `R`. -/
theorem leftSet_opposite (R : L.Semicongruence M) (I : Set M) :
    leftSet R° I = rightSet I R := by
  ext x; simp

/-- Right set action of `R°` equals left set action of `R`. -/
theorem rightSet_opposite (I : Set M) (R : L.Semicongruence M) :
    rightSet I R° = leftSet R I := by
  ext x; simp

end RelationalAlgebra

/-! ### Inductive and Syntactic Term Generation -/

section Generation

/-- Inductively generated `L`-semicongruence relation containing a binary relation `R` on `M`. -/
inductive SemiGenRel (L : Language.{u, v}) {M : Type w} [L.Structure M] (R : M → M → Prop) :
    M → M → Prop
  /-- Every pair related by `R` belongs to `SemiGenRel L R`. -/
  | of {x y : M} : R x y → SemiGenRel L R x y
  /-- Reflexivity of `SemiGenRel L R`. -/
  | refl (x : M) : SemiGenRel L R x x
  /-- Compatibility of `SemiGenRel L R` with every `n`-ary function symbol of `L`. -/
  | fun_equiv {n : ℕ} (f : L.Functions n) {x y : Fin n → M} :
      (∀ i, SemiGenRel L R (x i) (y i)) →
      SemiGenRel L R (Structure.funMap f x) (Structure.funMap f y)

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The least `L`-semicongruence on `M` containing a binary relation `R : M → M → Prop`. -/
def semiGen (R : M → M → Prop) : L.Semicongruence M where
  r := SemiGenRel L R
  refl' := SemiGenRel.refl
  fun_equiv' {_} f {_ _} h := SemiGenRel.fun_equiv f h

/-- Definitional unfolding of `semiGen R` in terms of `SemiGenRel L R`. -/
theorem semiGen_def (R : M → M → Prop) :
    semiGen (L := L) R =
      ⟨SemiGenRel L R, SemiGenRel.refl, fun {_} f {_ _} h ↦ SemiGenRel.fun_equiv f h⟩ := rfl

/-- Two elements are related by `semiGen R` iff they are related by `SemiGenRel L R`. -/
theorem semiGen_rel_iff_semiGenRel {R : M → M → Prop} {x y : M} :
    semiGen (L := L) R x y ↔ SemiGenRel L R x y := Iff.rfl

/-- Every pair related by `R` is related by `semiGen R`. -/
theorem le_semiGen_of_rel {R : M → M → Prop} {x y : M} (h : R x y) :
    semiGen (L := L) R x y := SemiGenRel.of h

/-- `semiGen R ≤ S` iff `S` contains every pair related by `R`. -/
@[simp, grind =] theorem semiGen_le_iff {R : M → M → Prop} {S : L.Semicongruence M} :
    semiGen R ≤ S ↔ ∀ x y, R x y → S x y := by
  refine ⟨fun h x y hxy ↦ h (SemiGenRel.of hxy), fun h x y hxy ↦ ?_⟩
  replace hxy : SemiGenRel L R x y := hxy
  induction hxy with
  | of hr => exact h _ _ hr
  | refl z => exact S.refl z
  | fun_equiv f _ ih => exact S.fun_equiv f ih

/-- `semiGen R` equals the infimum of all `L`-semicongruences containing `R`. -/
theorem semiGen_eq_sInf (R : M → M → Prop) :
    semiGen (L := L) R = sInf {S : L.Semicongruence M | ∀ x y, R x y → S x y} :=
  le_antisymm (le_sInf fun _ hS ↦ semiGen_le_iff.mpr hS) (sInf_le fun _ _ h ↦ SemiGenRel.of h)

/-- Monotonicity of `semiGen` with respect to pointwise implication of binary relations. -/
theorem semiGen_mono {R₁ R₂ : M → M → Prop} (h : ∀ x y, R₁ x y → R₂ x y) :
    semiGen (L := L) R₁ ≤ semiGen (L := L) R₂ :=
  semiGen_le_iff.mpr fun x y hxy ↦ SemiGenRel.of (h x y hxy)

/-- Generating an `L`-semicongruence from an existing semicongruence `R` recovers `R`. -/
@[simp] theorem semiGen_coe (R : L.Semicongruence M) : semiGen (L := L) R = R :=
  le_antisymm (semiGen_le_iff.mpr fun _ _ h ↦ h) fun _ _ h ↦ SemiGenRel.of h

/-- Galois insertion between semicongruence generation `semiGen` and the forgetful coercion to
binary relations `M → M → Prop`. -/
def giSemiGen : GaloisInsertion (@semiGen L M _) (fun S x y ↦ S x y) :=
  ⟨fun R _ ↦ semiGen R, fun _ _ ↦ semiGen_le_iff, fun _ _ _ h ↦ SemiGenRel.of h, fun _ _ ↦ rfl⟩

/-- The `L`-semicongruence on `M` generated by a set of ordered pairs `F : Set (M × M)`. -/
def semiGenSet (F : Set (M × M)) : L.Semicongruence M := semiGen fun x y ↦ (x, y) ∈ F

/-- Definitional unfolding of `semiGenSet F` via `semiGen`. -/
theorem semiGenSet_def (F : Set (M × M)) :
    semiGenSet (L := L) F = semiGen fun x y ↦ (x, y) ∈ F := rfl

/-- `semiGenSet F ≤ S` iff `S` relates every pair in `F`. -/
@[simp, grind =] theorem semiGenSet_le_iff {F : Set (M × M)} {S : L.Semicongruence M} :
    semiGenSet F ≤ S ↔ ∀ p ∈ F, S p.1 p.2 := by
  rw [semiGenSet_def, semiGen_le_iff]
  exact ⟨fun h p hp ↦ h p.1 p.2 hp, fun h x y hxy ↦ h (x, y) hxy⟩

/-- Every pair `(x, y) ∈ F` is related by `semiGenSet F`. -/
theorem le_semiGenSet_of_mem {F : Set (M × M)} {x y : M} (h : (x, y) ∈ F) :
    semiGenSet (L := L) F x y := le_semiGen_of_rel h

/-- Set-based semicongruence generation is monotone with respect to subset inclusion. -/
theorem semiGenSet_mono {F₁ F₂ : Set (M × M)} (h : F₁ ⊆ F₂) :
    semiGenSet (L := L) F₁ ≤ semiGenSet (L := L) F₂ := semiGen_mono fun _ _ hxy ↦ h hxy

/-- The semicongruence generated by the empty set of pairs is `⊥`. -/
@[simp] theorem semiGenSet_empty : semiGenSet (L := L) (∅ : Set (M × M)) = ⊥ :=
  eq_bot_iff.mpr (semiGenSet_le_iff.mpr fun _ hp ↦ False.elim hp)

/-- As an `L`-substructure of `M × M`, `semiGenSet F` is generated by `F` together with the
diagonal `{(x, x) | x : M}`. -/
theorem toSubstructure_semiGenSet (F : Set (M × M)) :
    (semiGenSet (L := L) F).toSubstructure =
      Substructure.closure L (F ∪ Set.range fun x : M ↦ (x, x)) := by
  refine le_antisymm ?_ (Substructure.closure_le.mpr ?_)
  · rw [← toSubstructure_ofSubstructure
      (Substructure.closure L (F ∪ Set.range fun x : M ↦ (x, x)))
      (fun x ↦ Substructure.subset_closure (.inr ⟨x, rfl⟩))]
    exact toSubstructure_le_toSubstructure_iff.mpr
      (semiGenSet_le_iff.mpr fun p hp ↦ Substructure.subset_closure (.inl hp))
  · rintro ⟨x, y⟩ (hp | ⟨z, hzx⟩)
    · exact le_semiGenSet_of_mem hp
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hzx
      exact (semiGenSet F).refl z

/-- **Syntactic Term Characterization of `semiGen`**: `a` and `b` are related by `semiGen R` iff
they are obtained by evaluating a term `t : L.Term (Fin n ⊕ Fin m)` at identical parameters
`x : Fin n → M` and `R`-related pairs `y : Fin m → M × M`. -/
theorem mem_semiGen_iff_exists_term {R : M → M → Prop} {a b : M} :
    semiGen (L := L) R a b ↔
      ∃ (n m : ℕ) (t : L.Term (Fin n ⊕ Fin m)) (x : Fin n → M) (y : Fin m → M × M),
        (∀ j, R (y j).1 (y j).2) ∧
        a = t.realize (Sum.elim x fun j ↦ (y j).1) ∧
        b = t.realize (Sum.elim x fun j ↦ (y j).2) := by
  classical
  refine ⟨fun hab ↦ ?_, ?_⟩
  · replace hab : SemiGenRel L R a b := hab
    induction hab with
    | @of u v huv =>
      exact ⟨0, 1, Term.var (.inr 0), Fin.elim0, fun _ ↦ (u, v), fun _ ↦ huv, rfl, rfl⟩
    | refl z =>
      exact ⟨1, 0, Term.var (.inl 0), fun _ ↦ z, fun j ↦ j.elim0, fun j ↦ j.elim0, rfl, rfl⟩
    | @fun_equiv k f u v _ ih =>
      choose nr mr tr xr yr hyr hur hvr using ih
      let eN := Fintype.equivFin (Σ i : Fin k, Fin (nr i))
      let eM := Fintype.equivFin (Σ i : Fin k, Fin (mr i))
      let x' : Fin (Fintype.card (Σ i : Fin k, Fin (nr i))) → M :=
        fun p ↦ xr (eN.symm p).1 (eN.symm p).2
      let y' : Fin (Fintype.card (Σ i : Fin k, Fin (mr i))) → M × M :=
        fun q ↦ yr (eM.symm q).1 (eM.symm q).2
      refine ⟨_, _, Term.func f fun i ↦ (tr i).relabel (Sum.map (fun a ↦ eN ⟨i, a⟩)
        (fun b ↦ eM ⟨i, b⟩)), x', y', fun q ↦ hyr (eM.symm q).1 (eM.symm q).2, ?_, ?_⟩
      · rw [Term.realize_func]
        refine congrArg (Structure.funMap f) (funext fun i ↦ ?_)
        rw [hur i, Term.realize_relabel]
        refine congrArg (tr i).realize (funext fun s ↦ ?_)
        cases s with
        | inl a => exact congrArg (fun p ↦ xr p.1 p.2) (eN.symm_apply_apply ⟨i, a⟩).symm
        | inr b => exact congrArg (fun q ↦ (yr q.1 q.2).1) (eM.symm_apply_apply ⟨i, b⟩).symm
      · rw [Term.realize_func]
        refine congrArg (Structure.funMap f) (funext fun i ↦ ?_)
        rw [hvr i, Term.realize_relabel]
        refine congrArg (tr i).realize (funext fun s ↦ ?_)
        cases s with
        | inl a => exact congrArg (fun p ↦ xr p.1 p.2) (eN.symm_apply_apply ⟨i, a⟩).symm
        | inr b => exact congrArg (fun q ↦ (yr q.1 q.2).2) (eM.symm_apply_apply ⟨i, b⟩).symm
  · rintro ⟨n, m, t, x, y, hy, rfl, rfl⟩
    refine (semiGen (L := L) R).realize_term t fun s ↦ ?_
    cases s with
    | inl i => exact (semiGen (L := L) R).refl (x i)
    | inr j => exact le_semiGen_of_rel (hy j)

/-- **Syntactic Term Characterization of `semiGenSet`**: `a` and `b` are related by `semiGenSet F`
iff they arise from evaluating a term at identical parameters and pairs in `F`. -/
theorem mem_semiGenSet_iff_exists_term {F : Set (M × M)} {a b : M} :
    semiGenSet (L := L) F a b ↔
      ∃ (n m : ℕ) (t : L.Term (Fin n ⊕ Fin m)) (x : Fin n → M) (y : Fin m → M × M),
        (∀ j, y j ∈ F) ∧
        a = t.realize (Sum.elim x fun j ↦ (y j).1) ∧
        b = t.realize (Sum.elim x fun j ↦ (y j).2) := by
  rw [semiGenSet_def]
  exact mem_semiGen_iff_exists_term

/-- **Product-Singleton Specialization of Term Generation**: `a` and `b` are related by
`semiGenSet (I ×ˢ {c})` iff `a = t(x, y)` and `b = t(x, c, ..., c)` for some term `t`,
parameters `x : Fin n → M`, and tuple `y : Fin m → M` with `y j ∈ I`. -/
theorem mem_semiGenSet_prod_singleton_iff_exists_term {I : Set M} {c a b : M} :
    semiGenSet (L := L) (I ×ˢ {c}) a b ↔
      ∃ (n m : ℕ) (t : L.Term (Fin n ⊕ Fin m)) (x : Fin n → M) (y : Fin m → M),
        (∀ j, y j ∈ I) ∧
        a = t.realize (Sum.elim x y) ∧
        b = t.realize (Sum.elim x fun _ ↦ c) := by
  rw [mem_semiGenSet_iff_exists_term]
  constructor
  · rintro ⟨n, m, t, x, y, hy, rfl, rfl⟩
    have hyI : ∀ j, (y j).1 ∈ I := fun j ↦ (Set.mem_prod.mp (hy j)).1
    have hyc : (fun j ↦ (y j).2) = fun _ ↦ c :=
      funext fun j ↦ Set.mem_singleton_iff.mp (Set.mem_prod.mp (hy j)).2
    exact ⟨n, m, t, x, fun j ↦ (y j).1, hyI, rfl, by rw [hyc]⟩
  · rintro ⟨n, m, t, x, y, hy, rfl, rfl⟩
    exact ⟨n, m, t, x, fun j ↦ (y j, c), fun j ↦ Set.mk_mem_prod (hy j) rfl, rfl, rfl⟩

end Generation

/-! ### Alternating Chain Decomposition and Mal'cev Collapse -/

section AlternatingChains

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- `n`-step alternating semicongruence chain `altRel R n`, recursively defined by `altRel R 0 = ⊥`
and `altRel R (n + 1) = if Even n then R.comp (altRel R n) else R°.comp (altRel R n)`. -/
def altRel (R : L.Semicongruence M) : ℕ → L.Semicongruence M
  | 0 => ⊥
  | n + 1 => if Even n then R.comp (altRel R n) else R°.comp (altRel R n)

/-- Zero-th alternating chain `altRel R 0` equals `⊥`. -/
@[simp] theorem altRel_zero (R : L.Semicongruence M) : altRel R 0 = ⊥ := rfl

/-- Step-one alternating chain `altRel R 1` equals `R`. -/
@[simp] theorem altRel_one (R : L.Semicongruence M) : altRel R 1 = R := by
  simp [altRel]

/-- Even-step recursion: `altRel R (n + 1) = R.comp (altRel R n)` when `Even n`. -/
theorem altRel_succ_even (R : L.Semicongruence M) {n : ℕ} (hn : Even n) :
    altRel R (n + 1) = R.comp (altRel R n) := by simp [altRel, hn]

/-- Odd-step recursion: `altRel R (n + 1) = R°.comp (altRel R n)` when `Odd n`. -/
theorem altRel_succ_odd (R : L.Semicongruence M) {n : ℕ} (hn : Odd n) :
    altRel R (n + 1) = R°.comp (altRel R n) := by simp [altRel, Nat.not_even_iff_odd.mpr hn]

/-- Step-two alternating chain `altRel R 2` equals `R°.comp R`. -/
theorem altRel_two (R : L.Semicongruence M) : altRel R 2 = R°.comp R := by
  rw [altRel_succ_odd R odd_one, altRel_one]

/-- Step-three alternating chain `altRel R 3` equals `R.comp (R°.comp R)`. -/
theorem altRel_three (R : L.Semicongruence M) : altRel R 3 = R.comp (R°.comp R) := by
  rw [altRel_succ_even R even_two, altRel_two]

/-- `altRel` is monotone in its base semicongruence `R`. -/
theorem altRel_mono {R S : L.Semicongruence M} (h : R ≤ S) (n : ℕ) :
    altRel R n ≤ altRel S n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases Nat.even_or_odd n with hn | hn
    · rw [altRel_succ_even R hn, altRel_succ_even S hn]
      exact comp_mono h ih
    · rw [altRel_succ_odd R hn, altRel_succ_odd S hn]
      exact comp_mono (opposite_mono h) ih

/-- Each alternating chain is contained in the next step: `altRel R n ≤ altRel R (n + 1)`. -/
theorem altRel_le_succ (R : L.Semicongruence M) (n : ℕ) : altRel R n ≤ altRel R (n + 1) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [altRel_succ_even R hn]; exact le_comp_right _ _
  · rw [altRel_succ_odd R hn]; exact le_comp_right _ _

/-- Alternating chains are monotone in the step count: `m ≤ n → altRel R m ≤ altRel R n`. -/
theorem altRel_le_altRel (R : L.Semicongruence M) {m n : ℕ} (h : m ≤ n) :
    altRel R m ≤ altRel R n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (altRel_le_succ R (m + k))

/-- The sequence `altRel R` is directed in `L.Semicongruence M`. -/
theorem altRel_directed (R : L.Semicongruence M) : Directed (· ≤ ·) (altRel R) :=
  fun m n ↦ ⟨max m n, altRel_le_altRel R (le_max_left m n), altRel_le_altRel R (le_max_right m n)⟩

/-- Even alternating chains equal powers of `R°.comp R`:
`altRel R (2 * k) = (R°.comp R).relPow k`. -/
theorem altRel_even_eq_relPow (R : L.Semicongruence M) (k : ℕ) :
    altRel R (2 * k) = (R°.comp R).relPow k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : Even (2 * k) := ⟨k, two_mul k⟩
    have hod : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 from rfl, altRel_succ_odd R hod,
      altRel_succ_even R hev, ih, ← comp_assoc, comp_relPow_comm, relPow_succ]

/-- Odd alternating chains satisfy `altRel R (2 * k + 1) = R.comp ((R°.comp R).relPow k)`. -/
theorem altRel_odd_eq_comp_relPow (R : L.Semicongruence M) (k : ℕ) :
    altRel R (2 * k + 1) = R.comp ((R°.comp R).relPow k) := by
  rw [altRel_succ_even R ⟨k, two_mul k⟩, altRel_even_eq_relPow]

/-- Every alternating chain `altRel R n` lies below
`(Congruence.conGen (L := L) R).toSemicongruence`. -/
theorem altRel_le_conGen (R : L.Semicongruence M) (n : ℕ) :
    altRel R n ≤ (Congruence.conGen (L := L) R).toSemicongruence := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rcases Nat.even_or_odd n with hn | hn
    · rw [altRel_succ_even R hn]
      intro x z ⟨y, hxy, hyz⟩
      exact (Congruence.conGen (L := L) R).trans
        (Congruence.le_conGen_of_rel (L := L) hxy) (ih hyz)
    · rw [altRel_succ_odd R hn]
      intro x z ⟨y, hxy, hyz⟩
      exact (Congruence.conGen (L := L) R).trans
        ((Congruence.conGen (L := L) R).symm
          (Congruence.le_conGen_of_rel (L := L) (opposite_rel.mp hxy))) (ih hyz)

/-- **Alternating-Chain Congruence Collapse**: in `L.Semicongruence M`, the congruence
`Congruence.conGen (L := L) R` generated by any semicongruence `R` equals the supremum
`⨆ n : ℕ, altRel R n` (`R ∪ R° R ∪ R R° R ∪ ...`). -/
theorem conGen_toSemicongruence_eq_iSup_altRel (R : L.Semicongruence M) :
    (Congruence.conGen (L := L) R).toSemicongruence = ⨆ n : ℕ, altRel R n := by
  let U : L.Semicongruence M := ⨆ n : ℕ, altRel R n
  let T : L.Semicongruence M := R°.comp R
  have hT_symm : T° = T := by rw [opposite_comp, opposite_opposite]
  have hmem_T : ∀ {x y : M}, U x y ↔ ∃ k : ℕ, T.relPow k x y := fun {x y} ↦ by
    rw [mem_iSup_of_directed (altRel_directed R)]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨2 * k, (altRel_even_eq_relPow R k).symm ▸ hk⟩⟩
    rintro ⟨n, hn⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact ⟨k, (altRel_even_eq_relPow R k) ▸ hn⟩
    · refine ⟨k + 1, ?_⟩
      rw [altRel_odd_eq_comp_relPow] at hn
      rw [relPow_succ, ← comp_relPow_comm]
      exact comp_mono (le_comp_right R° R) le_rfl hn
  have hsymm : Std.Symm U := ⟨fun _ _ h ↦ by
    obtain ⟨k, hk⟩ := hmem_T.mp h
    refine hmem_T.mpr ⟨k, ?_⟩
    have hTk : (T.relPow k)° = T.relPow k := by rw [opposite_relPow, hT_symm]
    exact hTk ▸ hk⟩
  have htrans : IsTrans M U := ⟨fun _ _ _ h₁ h₂ ↦ by
    obtain ⟨k₁, hk₁⟩ := hmem_T.mp h₁
    obtain ⟨k₂, hk₂⟩ := hmem_T.mp h₂
    exact hmem_T.mpr ⟨k₁ + k₂, (relPow_add T k₁ k₂).symm ▸ ⟨_, hk₁, hk₂⟩⟩⟩
  refine le_antisymm ?_ (iSup_le fun n ↦ altRel_le_conGen R n)
  have hle_U : R ≤ U := (altRel_one R) ▸ le_iSup (altRel R) 1
  have hcon : Congruence.conGen (L := L) R ≤ U.toCongruence hsymm htrans :=
    Congruence.conGen_le_iff.mpr fun _ _ h ↦ hle_U h
  exact fun _ _ h ↦ hcon h

/-- Generating a congruence from `semiGen R` yields the same congruence as generating directly
from `R`. -/
@[simp] theorem conGen_semiGen_eq (R : M → M → Prop) :
    Congruence.conGen (L := L) (semiGen (L := L) R) = Congruence.conGen (L := L) R :=
  le_antisymm
    (Congruence.conGen_le_iff.mpr fun _ _ h ↦
      (semiGen_le_iff (S := (Congruence.conGen (L := L) R).toSemicongruence)).mpr
        (fun _ _ hr ↦ Congruence.le_conGen_of_rel (L := L) hr) h)
    (Congruence.conGen_mono fun _ _ hr ↦ le_semiGen_of_rel hr)

/-- Generating a congruence from `semiGenSet F` yields `Congruence.conGenSet F`. -/
@[simp] theorem conGen_semiGenSet_eq (F : Set (M × M)) :
    Congruence.conGen (L := L) (semiGenSet (L := L) F) = Congruence.conGenSet (L := L) F := by
  rw [semiGenSet_def, conGen_semiGen_eq, Congruence.conGenSet_def]

/-- Pairwise alternating-chain characterization of `Congruence.conGen` for a semicongruence
`R : L.Semicongruence M`. -/
theorem conGen_rel_iff_exists_altRel (R : L.Semicongruence M) {x y : M} :
    Congruence.conGen (L := L) R x y ↔ ∃ n : ℕ, altRel R n x y := by
  rw [← Congruence.toSemicongruence_apply, conGen_toSemicongruence_eq_iSup_altRel,
    mem_iSup_of_directed (altRel_directed R)]

/-- Positive-step alternating-chain characterization of `Congruence.conGen` for
`R : L.Semicongruence M`. -/
theorem conGen_rel_iff_exists_one_le_altRel (R : L.Semicongruence M) {x y : M} :
    Congruence.conGen (L := L) R x y ↔ ∃ n : ℕ, 1 ≤ n ∧ altRel R n x y := by
  rw [conGen_rel_iff_exists_altRel]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  cases n with
  | zero => exact ⟨1, le_rfl, altRel_le_succ R 0 hn⟩
  | succ k => exact ⟨k + 1, Nat.succ_pos k, hn⟩

/-- **Chajda's Alternating-Chain Congruence Formula**: `Congruence.conGen (semiGenSet F)` relates
`x` and `y` iff `altRel (semiGenSet F) n x y` for some `n : ℕ`. -/
theorem conGen_semiGen_iff_exists_altRel (F : Set (M × M)) {x y : M} :
    Congruence.conGen (L := L) (semiGenSet (L := L) F) x y ↔
      ∃ n : ℕ, altRel (semiGenSet (L := L) F) n x y :=
  conGen_rel_iff_exists_altRel (semiGenSet F)

/-- Positive-step version of `conGen_semiGen_iff_exists_altRel`: `Congruence.conGen (semiGenSet F)`
relates `x` and `y` iff `altRel (semiGenSet F) n x y` for some `n ≥ 1`. -/
theorem conGen_semiGen_iff_exists_one_le_altRel (F : Set (M × M)) {x y : M} :
    Congruence.conGen (L := L) (semiGenSet (L := L) F) x y ↔
      ∃ n : ℕ, 1 ≤ n ∧ altRel (semiGenSet (L := L) F) n x y :=
  conGen_rel_iff_exists_one_le_altRel (semiGenSet F)

/-- Alternating-chain characterization of `Congruence.conGenSet F`. -/
theorem conGenSet_iff_exists_altRel {F : Set (M × M)} {x y : M} :
    Congruence.conGenSet (L := L) F x y ↔
      ∃ n : ℕ, altRel (semiGenSet (L := L) F) n x y := by
  rw [← conGen_semiGenSet_eq, conGen_semiGen_iff_exists_altRel]

/-- Positive-step alternating-chain characterization of `Congruence.conGenSet F`. -/
theorem conGenSet_iff_exists_one_le_altRel {F : Set (M × M)} {x y : M} :
    Congruence.conGenSet (L := L) F x y ↔
      ∃ n : ℕ, 1 ≤ n ∧ altRel (semiGenSet (L := L) F) n x y := by
  rw [← conGen_semiGenSet_eq, conGen_rel_iff_exists_one_le_altRel]

/-- Alternating-chain recursion under left set action for even step `n`. -/
theorem leftSet_altRel_succ_even (R : L.Semicongruence M) {n : ℕ} (hn : Even n) (J : Set M) :
    leftSet (altRel R (n + 1)) J = leftSet R (leftSet (altRel R n) J) := by
  rw [altRel_succ_even R hn, leftSet_comp]

/-- Alternating-chain zigzag recursion under left set action for odd step `n`. -/
theorem leftSet_altRel_succ_odd (R : L.Semicongruence M) {n : ℕ} (hn : Odd n) (J : Set M) :
    leftSet (altRel R (n + 1)) J = rightSet (leftSet (altRel R n) J) R := by
  rw [altRel_succ_odd R hn, leftSet_comp, leftSet_opposite]

/-- **Left Zigzag Set-Action Formula**: `leftSet (Congruence.conGen R) J` equals the union of the
alternating left set actions `⋃ n : ℕ, leftSet (altRel R n) J`. -/
theorem leftSet_conGen_eq_iUnion_altRel (R : L.Semicongruence M) (J : Set M) :
    leftSet (Congruence.conGen (L := L) R) J = ⋃ n : ℕ, leftSet (altRel R n) J := by
  ext x
  simp only [mem_leftSet_iff, Set.mem_iUnion, conGen_rel_iff_exists_altRel]
  exact ⟨fun ⟨y, hy, n, hn⟩ ↦ ⟨n, y, hy, hn⟩, fun ⟨n, y, hy, hn⟩ ↦ ⟨y, hy, n, hn⟩⟩

/-- **Right Zigzag Set-Action Formula**: `rightSet J (Congruence.conGen R)` equals the union
`⋃ n : ℕ, rightSet J (altRel R n)`. -/
theorem rightSet_conGen_eq_iUnion_altRel (J : Set M) (R : L.Semicongruence M) :
    rightSet J (Congruence.conGen (L := L) R) = ⋃ n : ℕ, rightSet J (altRel R n) := by
  ext x
  simp only [mem_rightSet_iff, Set.mem_iUnion, conGen_rel_iff_exists_altRel]
  exact ⟨fun ⟨y, hy, n, hn⟩ ↦ ⟨n, y, hy, hn⟩, fun ⟨n, y, hy, hn⟩ ↦ ⟨y, hy, n, hn⟩⟩

end AlternatingChains

end Semicongruence

/-! ### Mal'cev Semicongruence-to-Congruence Collapse -/

section MalcevCollapse

/-- A ternary term `p : L.Term (Fin 3)` is a *Mal'cev term* on an `L`-structure `M` if it
satisfies `p(x, y, y) = x` and `p(x, x, y) = y` for all `x, y : M`. -/
def IsMalcevTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) : Prop :=
  ∀ x y : M, p.realize ![x, y, y] = x ∧ p.realize ![x, x, y] = y

/-- Definitional unfolding of `IsMalcevTermOn L M p`. -/
theorem isMalcevTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) :
    IsMalcevTermOn L M p =
      ∀ x y : M, p.realize ![x, y, y] = x ∧ p.realize ![x, x, y] = y := rfl

/-- Equational characterization of a Mal'cev term `IsMalcevTermOn L M p`. -/
@[simp, grind =] theorem isMalcevTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p : L.Term (Fin 3)} :
    IsMalcevTermOn L M p ↔
      ∀ x y : M, p.realize ![x, y, y] = x ∧ p.realize ![x, x, y] = y := Iff.rfl

namespace IsMalcevTermOn

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {p : L.Term (Fin 3)}

/-- First Mal'cev identity: `p.realize ![x, y, y] = x`. -/
theorem apply_self_right (hp : IsMalcevTermOn L M p) (x y : M) : p.realize ![x, y, y] = x :=
  (hp x y).1

/-- Second Mal'cev identity: `p.realize ![x, x, y] = y`. -/
theorem apply_self_left (hp : IsMalcevTermOn L M p) (x y : M) : p.realize ![x, x, y] = y :=
  (hp x y).2

/-- **Mal'cev Symmetry Theorem**: if `M` admits a Mal'cev term `p`, every `L`-semicongruence
`R` on `M` is symmetric. -/
theorem symmetric_of_semicongruence (hp : IsMalcevTermOn L M p) (R : L.Semicongruence M) :
    Std.Symm R := ⟨fun x y hxy ↦ by
  have hrel := R.realize_term p (v₁ := ![x, x, y]) (v₂ := ![x, y, y]) fun i ↦ by
    fin_cases i
    · exact R.refl x
    · exact hxy
    · exact R.refl y
  simpa only [hp.apply_self_left x y, hp.apply_self_right x y] using hrel⟩

/-- **Mal'cev Transitivity Theorem**: if `M` admits a Mal'cev term `p`, every `L`-semicongruence
`R` on `M` is transitive. -/
theorem transitive_of_semicongruence (hp : IsMalcevTermOn L M p) (R : L.Semicongruence M) :
    IsTrans M R := ⟨fun x y z hxy hyz ↦ by
  have hrel := R.realize_term p (v₁ := ![x, y, y]) (v₂ := ![y, y, z]) fun i ↦ by
    fin_cases i
    · exact hxy
    · exact R.refl y
    · exact hyz
  simpa only [hp.apply_self_right x y, hp.apply_self_left y z] using hrel⟩

/-- **Mal'cev Semicongruence-to-Congruence Collapse**: under a Mal'cev term on `M`, every
semicongruence `R` upgrades to a congruence whose underlying semicongruence is `R`. -/
theorem toCongruence_toSemicongruence (hp : IsMalcevTermOn L M p) (R : L.Semicongruence M) :
    (R.toCongruence (hp.symmetric_of_semicongruence R)
      (hp.transitive_of_semicongruence R)).toSemicongruence = R :=
  Semicongruence.toSemicongruence_toCongruence R _ _

/-- Under a Mal'cev term on `M`, `Congruence.conGen (L := L) R` adds no pairs to `R`. -/
theorem conGen_toSemicongruence_eq (hp : IsMalcevTermOn L M p) (R : L.Semicongruence M) :
    (Congruence.conGen (L := L) R).toSemicongruence = R := by
  let c := R.toCongruence (hp.symmetric_of_semicongruence R) (hp.transitive_of_semicongruence R)
  have hc : Congruence.conGen (L := L) R = c :=
    le_antisymm (Congruence.conGen_le_iff.mpr fun _ _ h ↦ h) fun _ _ h ↦
      Congruence.le_conGen_of_rel (L := L) h
  rw [hc]
  exact hp.toCongruence_toSemicongruence R

/-- Under a Mal'cev term on `M`, the forgetful map `Congruence.toSemicongruence` is surjective. -/
theorem toSemicongruence_surjective (hp : IsMalcevTermOn L M p) :
    Function.Surjective (Congruence.toSemicongruence (L := L) (M := M)) := fun R ↦
  ⟨R.toCongruence (hp.symmetric_of_semicongruence R) (hp.transitive_of_semicongruence R),
    hp.toCongruence_toSemicongruence R⟩

/-- Under a Mal'cev term on `M`, `L.Congruence M` and `L.Semicongruence M` are order-isomorphic
via `Congruence.toSemicongruence`. -/
def congruenceOrderIsoSemicongruence (hp : IsMalcevTermOn L M p) :
    L.Congruence M ≃o L.Semicongruence M where
  toFun := Congruence.toSemicongruence
  invFun R := R.toCongruence (hp.symmetric_of_semicongruence R) (hp.transitive_of_semicongruence R)
  left_inv _ := Semicongruence.toCongruence_toSemicongruence _
  right_inv R := hp.toCongruence_toSemicongruence R
  map_rel_iff' := Congruence.toSemicongruence_le_iff

end IsMalcevTermOn

end MalcevCollapse

/-! ### Concrete Boolean Separation Witnesses (`BoolAnd` vs. `BoolXor`) -/

section SeparationWitnesses

/-- The standard Boolean order `x.toBool ≤ y.toBool` as a `binLanguage`-semicongruence on
`BoolAnd`. -/
def boolAndLeSemicongruence : binLanguage.Semicongruence BoolAnd where
  r x y := x.toBool ≤ y.toBool
  refl' _ := le_rfl
  fun_equiv' {n} f {x y} h :=
    match n, f with
    | 2, PUnit.unit => by
      change (Structure.funMap binOp x).toBool ≤ (Structure.funMap binOp y).toBool
      rw [BoolAnd.funMap_binOp, BoolAnd.funMap_binOp]
      exact (by decide : ∀ a₁ a₂ b₁ b₂ : Bool, a₁ ≤ b₁ → a₂ ≤ b₂ → (a₁ && a₂) ≤ (b₁ && b₂))
        (x 0).toBool (x 1).toBool (y 0).toBool (y 1).toBool (h 0) (h 1)

/-- `boolAndLeSemicongruence` relates `x` and `y` iff `x.toBool ≤ y.toBool`. -/
@[simp, grind =] theorem boolAndLeSemicongruence_rel (x y : BoolAnd) :
    boolAndLeSemicongruence x y ↔ x.toBool ≤ y.toBool := Iff.rfl

/-- `boolAndLeSemicongruence` is strictly between `⊥` and `⊤` in
`binLanguage.Semicongruence BoolAnd`. -/
theorem boolAndLeSemicongruence_ne_bot_and_ne_top :
    boolAndLeSemicongruence ≠ ⊥ ∧ boolAndLeSemicongruence ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h01 : boolAndLeSemicongruence ⟨false⟩ ⟨true⟩ := Bool.false_le true
    rw [h, Semicongruence.bot_rel] at h01
    exact absurd h01 (by decide)
  · have h10 : ¬ boolAndLeSemicongruence ⟨true⟩ ⟨false⟩ := by
      rw [boolAndLeSemicongruence_rel]
      decide
    exact h10 (h ▸ Semicongruence.top_rel (⟨true⟩ : BoolAnd) ⟨false⟩)

/-- `boolAndLeSemicongruence` on `BoolAnd` is not symmetric. -/
theorem not_symmetric_boolAndLeSemicongruence : ¬ Std.Symm boolAndLeSemicongruence := by
  intro hs
  have h10 : boolAndLeSemicongruence ⟨true⟩ ⟨false⟩ := hs.symm ⟨false⟩ ⟨true⟩ (Bool.false_le true)
  rw [boolAndLeSemicongruence_rel] at h10
  revert h10
  decide

/-- Negative separation witness: `boolAndLeSemicongruence` on `BoolAnd` does not arise from any
`binLanguage`-congruence. -/
theorem not_exists_congruence_toSemicongruence_boolAndLe :
    ¬ ∃ c : binLanguage.Congruence BoolAnd, c.toSemicongruence = boolAndLeSemicongruence := by
  rintro ⟨c, hc⟩
  apply not_symmetric_boolAndLeSemicongruence
  rw [← hc]
  exact ⟨fun _ _ hxy ↦ c.symm hxy⟩

/-- Strict growth of alternating chains on `BoolAnd`: `altRel boolAndLeSemicongruence 2 = ⊤`,
whereas `altRel boolAndLeSemicongruence 1 = boolAndLeSemicongruence ≠ ⊤`. -/
theorem altRel_two_boolAndLeSemicongruence :
    Semicongruence.altRel boolAndLeSemicongruence 2 = ⊤ := by
  rw [Semicongruence.altRel_two]
  refine le_antisymm le_top fun x y _ ↦ ⟨⟨false⟩, ?_, ?_⟩
  · exact Bool.false_le x.toBool
  · exact Bool.false_le y.toBool

/-- Ternary exclusive-or Mal'cev term `x₀ ⊕ (x₁ ⊕ x₂)` in `binLanguage.Term (Fin 3)`. -/
def boolXorMalcevTerm : binLanguage.Term (Fin 3) :=
  Term.func binOp ![Term.var 0, (Term.func binOp ![Term.var 1, Term.var 2])]

/-- `boolXorMalcevTerm` satisfies the Mal'cev identities on `BoolXor`. -/
theorem isMalcevTermOn_boolXorMalcevTerm :
    IsMalcevTermOn binLanguage BoolXor boolXorMalcevTerm := by
  intro x y
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;>
    simp [boolXorMalcevTerm, BoolXor.funMap_binOp]

/-- Every `binLanguage`-semicongruence on `BoolXor` is automatically symmetric and transitive. -/
theorem boolXor_semicongruence_isCongruence (R : binLanguage.Semicongruence BoolXor) :
    Std.Symm R ∧ IsTrans BoolXor R :=
  ⟨isMalcevTermOn_boolXorMalcevTerm.symmetric_of_semicongruence R,
   isMalcevTermOn_boolXorMalcevTerm.transitive_of_semicongruence R⟩

/-- Positive witness: every `binLanguage`-semicongruence on `BoolXor` arises from a congruence. -/
theorem exists_congruence_toSemicongruence_boolXor (R : binLanguage.Semicongruence BoolXor) :
    ∃ c : binLanguage.Congruence BoolXor, c.toSemicongruence = R :=
  isMalcevTermOn_boolXorMalcevTerm.toSemicongruence_surjective R

/-- Proper nontrivial congruence/semicongruence witness on `BoolXor × BoolXor`: `ker Hom.fst`
yields a semicongruence satisfying `⊥ < R < ⊤` on a Mal'cev algebra. -/
theorem exists_nontrivial_semicongruence_boolXor_prod :
    ∃ R : binLanguage.Semicongruence (BoolXor × BoolXor), R ≠ ⊥ ∧ R ≠ ⊤ := by
  let k := Congruence.ker (Hom.fst (L := binLanguage) (M := BoolXor) (N := BoolXor))
  refine ⟨k.toSemicongruence, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h01 : k.toSemicongruence (⟨false⟩, ⟨false⟩) (⟨false⟩, ⟨true⟩) := rfl
    rw [h, Semicongruence.bot_rel] at h01
    exact absurd (congrArg (fun p ↦ p.2.toBool) h01) (by decide)
  · have h10 : ¬ k.toSemicongruence (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨false⟩) := by
      intro hker
      exact absurd (congrArg BoolXor.toBool hker) (by decide)
    exact h10 (h ▸ Semicongruence.top_rel
      (BoolXor.ofBool false, BoolXor.ofBool false) (BoolXor.ofBool true, BoolXor.ofBool false))

end SeparationWitnesses

end FirstOrder.Language
