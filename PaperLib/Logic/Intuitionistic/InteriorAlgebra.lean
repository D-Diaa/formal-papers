module

public import PaperLib.Logic.NonClassical.EsakiaDuality

/-!
# Interior ($\mathbf{S4}$) Modal Algebras and McKinsey–Tarski Open Elements

This module develops the algebraic theory of interior ($\mathbf{S4}$) modal algebras and their
McKinsey–Tarski Heyting algebras of $\Box$-open elements: deflationary and idempotent interior
modalities on normal modal algebras, the possibility closure operator on `A` and dual necessity
closure operator on `Aᵒᵈ`, relational frame correspondence and nontrivial separation witnesses on
Kripke complex algebras, the Heyting algebra `ModalAlgebra.OpenElem A` of $\Box$-fixed elements
together with its interior Galois coinsertion and order isomorphism onto dual closed elements of
`ModalAlgebra.boxDualClosureOperator A`, covariant functoriality along modal homomorphisms and modal
isomorphisms, the order isomorphism between open elements of a preorder complex algebra and dual
upper sets `OrderDual (UpperSet W)`, and the injective McKinsey–Tarski representation of any Heyting
algebra into the open elements of the complex algebra over its prime filter spectrum
`HeytingSpectrum H`.

## Main declarations

- `ModalAlgebra.IsInteriorAlgebra`, `ModalAlgebra.box_bot`, `ModalAlgebra.box_box`,
  `ModalAlgebra.le_diamond`, `ModalAlgebra.diamond_diamond`,
  `ModalAlgebra.diamondClosureOperator`, `ModalAlgebra.boxDualClosureOperator`,
  `ModalEquiv.isInteriorAlgebra_iff`: interior ($\mathbf{S4}$) modal algebras, idempotence of
  $\Box$ and $\Diamond$, closure operator of $\Diamond$ on `A` and dual closure operator of $\Box$
  on `Aᵒᵈ`, and invariance across modal isomorphisms.
- `KripkeFrame.ComplexAlgebra.instIsInteriorAlgebraPreorder`,
  `KripkeFrame.isInteriorAlgebra_complexAlgebra_iff`,
  `ModalAlgebra.exists_nontrivial_isInteriorAlgebra`,
  `ModalAlgebra.exists_nontrivial_not_isInteriorAlgebra`: preorder complex interior algebras,
  reflexive-transitive frame correspondence, and nontrivial positive and negative witnesses.
- `ModalAlgebra.IsOpenElem`, `ModalAlgebra.OpenElem`, `ModalAlgebra.OpenElem.instHeytingAlgebra`,
  `ModalAlgebra.toOpenElem`, `ModalAlgebra.OpenElem.gci`,
  `ModalAlgebra.OpenElem.orderIsoDualCloseds`: $\Box$-open elements, their induced Heyting algebra
  structure, the interior projection Galois coinsertion, and the order isomorphism onto
  `((boxDualClosureOperator A).Closeds)ᵒᵈ`.
- `ModalHom.openElemHom`, `ModalEquiv.openElemOrderIso`: covariant functoriality of open elements
  along modal homomorphisms and modal isomorphisms.
- `KripkeFrame.ComplexAlgebra.isOpenElem_preorder_iff`,
  `KripkeFrame.ComplexAlgebra.openElemOrderIsoUpperSetDual`: identification of $\Box_{\le}$-open
  subsets of a preorder with upper sets and order isomorphism onto `OrderDual (UpperSet W)`.
- `HeytingAlgebra.toComplexOpenElemHom`, `HeytingAlgebra.toComplexOpenElemHom_injective`:
  McKinsey–Tarski algebraic representation of any Heyting algebra into the open elements of the
  complex interior algebra over `HeytingSpectrum H`.
-/

@[expose] public section

/-! ### Interior ($\mathbf{S4}$) modal algebras and dual closure operators -/

namespace ModalAlgebra

/-- An interior algebra (or $\mathbf{S4}$-algebra) is a normal modal algebra whose necessity
operator $\Box$ is deflationary ($\Box a \le a$) and transitive ($\Box a \le \Box \Box a$, hence
idempotent). -/
class IsInteriorAlgebra (A : Type*) [ModalAlgebra A] : Prop where
  /-- Necessity is deflationary ($\mathbf{T}$ axiom): $\Box a \le a$. -/
  box_le (a : A) : box a ≤ a
  /-- Necessity is transitive ($\mathbf{4}$ axiom): $\Box a \le \Box (\Box a)$. -/
  box_le_box_box (a : A) : box a ≤ box (box a)

/-- Characterization of `ModalAlgebra.IsInteriorAlgebra` via $\mathbf{T}$ and $\mathbf{4}$. -/
@[grind =] theorem isInteriorAlgebra_iff {A : Type*} [ModalAlgebra A] :
    IsInteriorAlgebra A ↔ (∀ a : A, box a ≤ a) ∧ (∀ a : A, box a ≤ box (box a)) :=
  ⟨fun h ↦ ⟨h.box_le, h.box_le_box_box⟩, fun ⟨hT, h4⟩ ↦ ⟨hT, h4⟩⟩

section InteriorBasic

variable {A : Type*} [ModalAlgebra A] [IsInteriorAlgebra A]

export IsInteriorAlgebra (box_le box_le_box_box)

/-- In an interior algebra, necessity preserves the bottom element: $\Box \bot = \bot$. -/
@[simp, grind =] theorem box_bot : box (⊥ : A) = ⊥ := le_bot_iff.mp (box_le ⊥)

/-- In an interior algebra, necessity is idempotent: $\Box (\Box a) = \Box a$. -/
@[simp, grind =] theorem box_box (a : A) : box (box a) = box a :=
  le_antisymm (box_le (box a)) (box_le_box_box a)

/-- Dual extensivity of possibility in an interior algebra: $a \le \Diamond a$. -/
theorem le_diamond (a : A) : a ≤ diamond a := le_diamond_iff_box_compl_le_compl.mpr (box_le aᶜ)

/-- Dual transitivity of possibility: $\Diamond (\Diamond a) \le \Diamond a$. -/
theorem diamond_diamond_le (a : A) : diamond (diamond a) ≤ diamond a := by
  rw [← compl_le_compl_iff_le, compl_diamond (diamond a), compl_diamond a]; exact box_le_box_box aᶜ

/-- In an interior algebra, possibility is idempotent: $\Diamond (\Diamond a) = \Diamond a$. -/
@[simp, grind =] theorem diamond_diamond (a : A) : diamond (diamond a) = diamond a :=
  le_antisymm (diamond_diamond_le a) (le_diamond (diamond a))

/-- Possibility preserves the top element in an interior algebra: $\Diamond \top = \top$. -/
@[simp, grind =] theorem diamond_top : diamond (⊤ : A) = ⊤ := top_le_iff.mp (le_diamond ⊤)

variable (A) in
/-- Order closure operator on an interior algebra `A` induced by `ModalAlgebra.diamond`. -/
def diamondClosureOperator : ClosureOperator A where
  toFun := diamond
  monotone' := diamond_mono
  le_closure' := le_diamond
  idempotent' := diamond_diamond

/-- Pointwise action of `ModalAlgebra.diamondClosureOperator A` is `ModalAlgebra.diamond`. -/
@[simp, grind =] lemma diamondClosureOperator_apply (a : A) :
    diamondClosureOperator A a = diamond a := rfl

/-- An element `a : A` is closed for `diamondClosureOperator A` iff `diamond a = a`. -/
@[simp, grind =] lemma diamondClosureOperator_isClosed_iff {a : A} :
    (diamondClosureOperator A).IsClosed a ↔ diamond a = a :=
  (diamondClosureOperator A).isClosed_iff

variable (A) in
/-- Order closure operator on the order dual `Aᵒᵈ` of an interior algebra `A` induced by
`ModalAlgebra.box`, sending `x ↦ OrderDual.toDual (box (OrderDual.ofDual x))`. -/
def boxDualClosureOperator : ClosureOperator Aᵒᵈ where
  toFun x := OrderDual.toDual (box (OrderDual.ofDual x))
  monotone' _ _ h := OrderDual.toDual_le_toDual.mpr (box_mono (OrderDual.ofDual_le_ofDual.mpr h))
  le_closure' x := OrderDual.le_toDual.mpr (box_le (OrderDual.ofDual x))
  idempotent' x := congrArg OrderDual.toDual (box_box (OrderDual.ofDual x))

/-- Pointwise action of `ModalAlgebra.boxDualClosureOperator A`. -/
@[simp, grind =] lemma boxDualClosureOperator_apply (a : Aᵒᵈ) :
    boxDualClosureOperator A a = OrderDual.toDual (box (OrderDual.ofDual a)) := rfl

end InteriorBasic

end ModalAlgebra

private lemma isInteriorAlgebra_of_modalEquiv {A B : Type*} [ModalAlgebra A] [ModalAlgebra B]
    (e : ModalEquiv A B) [ModalAlgebra.IsInteriorAlgebra A] :
    ModalAlgebra.IsInteriorAlgebra B where
  box_le b := by rw [← map_le_map_iff e.symm, map_box]; exact ModalAlgebra.box_le (e.symm b)
  box_le_box_box b := by
    rw [← map_le_map_iff e.symm, map_box, map_box, map_box]
    exact ModalAlgebra.box_le_box_box (e.symm b)

/-- `ModalAlgebra.IsInteriorAlgebra` is invariant across modal algebra isomorphisms. -/
theorem ModalEquiv.isInteriorAlgebra_iff {A B : Type*} [ModalAlgebra A] [ModalAlgebra B]
    (e : ModalEquiv A B) :
    ModalAlgebra.IsInteriorAlgebra A ↔ ModalAlgebra.IsInteriorAlgebra B :=
  ⟨fun _ ↦ isInteriorAlgebra_of_modalEquiv e, fun _ ↦ isInteriorAlgebra_of_modalEquiv e.symm⟩

/-! ### Complex-algebra frame correspondence and nontrivial witnesses -/

namespace KripkeFrame

/-- The full complex algebra `KripkeFrame.ComplexAlgebra R` of a Kripke frame `(W, R)` is an
interior algebra if and only if `R` is both reflexive and transitive. -/
theorem isInteriorAlgebra_complexAlgebra_iff {W : Type*} {R : W → W → Prop} :
    ModalAlgebra.IsInteriorAlgebra (ComplexAlgebra R) ↔
      (∀ w, R w w) ∧ (∀ w u v, R w u → R u v → R w v) := by
  rw [ModalAlgebra.isInteriorAlgebra_iff, refl_iff_forall_boxRel_subset (R := R),
    trans_iff_forall_boxRel_subset_boxRel (R := R)]
  refine ⟨fun ⟨hT, h4⟩ ↦ ⟨fun X ↦ ?_, fun X ↦ ?_⟩, fun ⟨hT, h4⟩ ↦ ⟨fun X ↦ ?_, fun X ↦ ?_⟩⟩
  · simpa only [ComplexAlgebra.box_ofSet, ComplexAlgebra.ofSet_le_ofSet] using
      hT (ComplexAlgebra.ofSet X)
  · simpa only [ComplexAlgebra.box_ofSet, ComplexAlgebra.ofSet_le_ofSet] using
      h4 (ComplexAlgebra.ofSet X)
  · rw [← ComplexAlgebra.ofSet_symm_le_ofSet_symm, ComplexAlgebra.ofSet_symm_box]
    exact hT (ComplexAlgebra.ofSet.symm X)
  · rw [← ComplexAlgebra.ofSet_symm_le_ofSet_symm, ComplexAlgebra.ofSet_symm_box,
      ComplexAlgebra.ofSet_symm_box]
    exact h4 (ComplexAlgebra.ofSet.symm X)

namespace ComplexAlgebra

/-- For any preorder `(W, ≤)`, `ComplexAlgebra (· ≤ ·)` is an interior modal algebra. -/
instance instIsInteriorAlgebraPreorder (W : Type*) [Preorder W] :
    ModalAlgebra.IsInteriorAlgebra (ComplexAlgebra ((· ≤ ·) : W → W → Prop)) :=
  isInteriorAlgebra_complexAlgebra_iff.mpr ⟨le_refl, fun _ _ _ ↦ le_trans⟩

end ComplexAlgebra

end KripkeFrame

namespace ModalAlgebra

section Witnesses

/-- On the two-element chain `Fin 2`, `ComplexAlgebra (· ≤ ·)` has a non-open element
(`box {0} = ∅ ≠ {0}`). -/
theorem exists_box_ne_self_complexAlgebra_fin2_le :
    ∃ a : KripkeFrame.ComplexAlgebra ((· ≤ ·) : Fin 2 → Fin 2 → Prop), box a ≠ a := by
  refine ⟨KripkeFrame.ComplexAlgebra.ofSet {(0 : Fin 2)}, fun h ↦ ?_⟩
  have hmem : (0 : Fin 2) ∈
      box (KripkeFrame.ComplexAlgebra.ofSet (R := ((· ≤ ·) : Fin 2 → Fin 2 → Prop))
        {(0 : Fin 2)}) := by rw [h]; exact Set.mem_singleton 0
  have h10 : (1 : Fin 2) = 0 := hmem 1 (by decide)
  exact absurd h10 (by decide)

/-- Positive non-vacuity witness: `ComplexAlgebra (· ≤ ·)` on `Fin 2` is a nontrivial modal
algebra satisfying `IsInteriorAlgebra` in which necessity is not the identity. -/
theorem exists_nontrivial_isInteriorAlgebra :
    ∃ (A : Type) (_ : ModalAlgebra A) (_ : Nontrivial A),
      IsInteriorAlgebra A ∧ ∃ a : A, box a ≠ a :=
  ⟨KripkeFrame.ComplexAlgebra ((· ≤ ·) : Fin 2 → Fin 2 → Prop), inferInstance, inferInstance,
    inferInstance, exists_box_ne_self_complexAlgebra_fin2_le⟩

/-- On the strict two-element Kripke frame `(Fin 2, <)`, `ComplexAlgebra (· < ·)` fails
`IsInteriorAlgebra` because `<` is irreflexive. -/
theorem not_isInteriorAlgebra_complexAlgebra_fin2_lt :
    ¬ IsInteriorAlgebra (KripkeFrame.ComplexAlgebra ((· < ·) : Fin 2 → Fin 2 → Prop)) := by
  rw [KripkeFrame.isInteriorAlgebra_complexAlgebra_iff]
  rintro ⟨hrefl, -⟩; exact lt_irrefl (0 : Fin 2) (hrefl 0)

/-- Negative non-tautology witness: `ComplexAlgebra (· < ·)` on `Fin 2` is a nontrivial modal
algebra failing `IsInteriorAlgebra`. -/
theorem exists_nontrivial_not_isInteriorAlgebra :
    ∃ (A : Type) (_ : ModalAlgebra A) (_ : Nontrivial A), ¬ IsInteriorAlgebra A :=
  ⟨KripkeFrame.ComplexAlgebra ((· < ·) : Fin 2 → Fin 2 → Prop), inferInstance, inferInstance,
    not_isInteriorAlgebra_complexAlgebra_fin2_lt⟩

end Witnesses

/-! ### $\Box$-open elements and McKinsey–Tarski Heyting algebra -/

section IsOpenElem

variable {A : Type*} [ModalAlgebra A]

/-- An element `a` of a modal algebra is $\Box$-open if it is fixed by necessity (`box a = a`). -/
def IsOpenElem (a : A) : Prop := box a = a

/-- Definitional unfolding of `ModalAlgebra.IsOpenElem`. -/
theorem isOpenElem_def (a : A) : IsOpenElem a = (box a = a) := rfl

/-- Characterization of `ModalAlgebra.IsOpenElem a` as the fixed-point equation `box a = a`. -/
@[simp, grind =] lemma isOpenElem_iff {a : A} : IsOpenElem a ↔ box a = a := Iff.rfl

/-- Fixed-point equation `box a = a` extracted from `IsOpenElem a`. -/
theorem IsOpenElem.box_eq {a : A} (ha : IsOpenElem a) : box a = a := ha

/-- In any modal algebra, the top element `⊤` is $\Box$-open. -/
theorem isOpenElem_top : IsOpenElem (⊤ : A) := box_top

/-- Binary meets of $\Box$-open elements are $\Box$-open in any modal algebra. -/
theorem IsOpenElem.inf {a b : A} (ha : IsOpenElem a) (hb : IsOpenElem b) : IsOpenElem (a ⊓ b) := by
  rw [isOpenElem_iff, box_inf, ha.box_eq, hb.box_eq]

section InteriorClosure

variable [IsInteriorAlgebra A]

/-- In an interior algebra, the bottom element `⊥` is $\Box$-open. -/
theorem isOpenElem_bot : IsOpenElem (⊥ : A) := box_bot

/-- In an interior algebra, every element of the form `box a` is $\Box$-open. -/
theorem isOpenElem_box (a : A) : IsOpenElem (box a) := box_box a

/-- In an interior algebra, `a` is $\Box$-open if and only if `a ≤ box a`. -/
theorem isOpenElem_iff_le_box {a : A} : IsOpenElem a ↔ a ≤ box a :=
  ⟨fun ha ↦ ha.box_eq.symm.le, fun ha ↦ le_antisymm (box_le a) ha⟩

/-- Binary joins of $\Box$-open elements in an interior algebra are $\Box$-open. -/
theorem IsOpenElem.sup {a b : A} (ha : IsOpenElem a) (hb : IsOpenElem b) : IsOpenElem (a ⊔ b) :=
  isOpenElem_iff_le_box.mpr <| sup_le (ha.box_eq.symm.le.trans (box_mono le_sup_left))
    (hb.box_eq.symm.le.trans (box_mono le_sup_right))

/-- Closed elements of `boxDualClosureOperator A` correspond to $\Box$-open elements of `A`. -/
@[simp, grind =] lemma boxDualClosureOperator_isClosed_iff {a : Aᵒᵈ} :
    (boxDualClosureOperator A).IsClosed a ↔ IsOpenElem (OrderDual.ofDual a) :=
  (boxDualClosureOperator A).isClosed_iff.trans
    ⟨fun h ↦ congrArg OrderDual.ofDual h, fun h ↦ congrArg OrderDual.toDual h⟩

end InteriorClosure

/-- Negative witness on the nontrivial interior algebra `ComplexAlgebra (· ≤ ·)` over `Fin 2`:
there exists an element failing `ModalAlgebra.IsOpenElem`. -/
theorem exists_not_isOpenElem_complexAlgebra_fin2_le :
    ∃ a : KripkeFrame.ComplexAlgebra ((· ≤ ·) : Fin 2 → Fin 2 → Prop), ¬ IsOpenElem a :=
  exists_box_ne_self_complexAlgebra_fin2_le

/-- Positive and negative `[Nontrivial]` witnesses for `ModalAlgebra.IsOpenElem` on a nontrivial
interior algebra (`ComplexAlgebra (· ≤ ·)` over `Fin 2`). -/
theorem exists_nontrivial_isOpenElem_and_not_isOpenElem :
    ∃ (A : Type) (_ : ModalAlgebra A) (_ : IsInteriorAlgebra A) (_ : Nontrivial A),
      (∃ a : A, IsOpenElem a) ∧ (∃ a : A, ¬ IsOpenElem a) :=
  ⟨KripkeFrame.ComplexAlgebra ((· ≤ ·) : Fin 2 → Fin 2 → Prop), inferInstance, inferInstance,
    inferInstance, ⟨⊤, isOpenElem_top⟩, exists_not_isOpenElem_complexAlgebra_fin2_le⟩

end IsOpenElem

/-- Bundled carrier $\mathcal{O}(A) = \{a \in A \mid \Box a = a\}$ of $\Box$-open elements of a
modal algebra `A`. -/
def OpenElem (A : Type*) [ModalAlgebra A] : Type _ := { a : A // IsOpenElem a }

namespace OpenElem

section Basic

variable {A : Type*} [ModalAlgebra A]

/-- Construct a $\Box$-open element of `A` from an element `a : A` satisfying `IsOpenElem a`. -/
def mk (a : A) (ha : IsOpenElem a) : OpenElem A := ⟨a, ha⟩

/-- Canonical coercion `ModalAlgebra.OpenElem A → A`. -/
@[coe] def val : OpenElem A → A := Subtype.val

/-- Every `a : OpenElem A` satisfies `IsOpenElem a.val`. -/
theorem prop (a : OpenElem A) : IsOpenElem a.val := Subtype.prop a

/-- Canonical coercion from `ModalAlgebra.OpenElem A` to `A`. -/
instance instCoeOut : CoeOut (OpenElem A) A := ⟨OpenElem.val⟩

/-- `OpenElem.val` is injective. -/
theorem val_injective : Function.Injective (val : OpenElem A → A) := Subtype.coe_injective

/-- Two $\Box$-open elements are equal iff their underlying elements in `A` coincide. -/
@[ext] theorem ext {a b : OpenElem A} (h : (a : A) = b) : a = b := Subtype.ext h

/-- Every `a : OpenElem A` satisfies `IsOpenElem (a : A)`. -/
theorem isOpenElem (a : OpenElem A) : IsOpenElem (a : A) := a.prop

/-- Necessity fixes the underlying element of every `a : OpenElem A`. -/
@[simp, grind =] lemma box_coe (a : OpenElem A) : box (a : A) = a := a.prop

/-- Coercing `OpenElem.mk a ha` back to `A` returns `a`. -/
@[simp, norm_cast] lemma coe_mk (a : A) (ha : IsOpenElem a) : (mk a ha : A) = a := rfl

/-- Reconstructing an `OpenElem A` from its underlying value and proof yields itself. -/
@[simp] lemma mk_coe (a : OpenElem A) : mk (a : A) a.prop = a := rfl

/-- Injectivity of the coercion `OpenElem A → A` in `↔` form. -/
@[simp, norm_cast, grind =] lemma coe_inj {a b : OpenElem A} : (a : A) = b ↔ a = b :=
  val_injective.eq_iff

/-- Induced partial order on `ModalAlgebra.OpenElem A` lifted from `A`. -/
instance instPartialOrder : PartialOrder (OpenElem A) := PartialOrder.lift val val_injective

/-- Order on `ModalAlgebra.OpenElem A` is inherited from `A`. -/
@[simp, norm_cast, grind =] lemma coe_le_coe {a b : OpenElem A} : (a : A) ≤ b ↔ a ≤ b := Iff.rfl

/-- Strict order on `ModalAlgebra.OpenElem A` is inherited from `A`. -/
@[simp, norm_cast, grind =] lemma coe_lt_coe {a b : OpenElem A} : (a : A) < b ↔ a < b := Iff.rfl

/-- Top element `⊤` of `ModalAlgebra.OpenElem A`. -/
instance instTop : Top (OpenElem A) where top := mk ⊤ isOpenElem_top

/-- Default `Inhabited` instance on `ModalAlgebra.OpenElem A` via `⊤`. -/
instance instInhabited : Inhabited (OpenElem A) := ⟨⊤⟩

/-- Binary meet `a ⊓ b` on `ModalAlgebra.OpenElem A`. -/
instance instInf : Min (OpenElem A) where
  min a b := mk ((a : A) ⊓ b) (a.isOpenElem.inf b.isOpenElem)

/-- Coercion of `⊤ : OpenElem A` to `A` is `⊤`. -/
@[simp, norm_cast, grind =] lemma coe_top : ((⊤ : OpenElem A) : A) = ⊤ := rfl

/-- Coercion of `a ⊓ b : OpenElem A` to `A` is `(a : A) ⊓ b`. -/
@[simp, norm_cast, grind =] lemma coe_inf (a b : OpenElem A) :
    ((a ⊓ b : OpenElem A) : A) = (a : A) ⊓ b := rfl

end Basic

section InteriorHeyting

variable {A : Type*} [ModalAlgebra A] [IsInteriorAlgebra A]

/-- Bottom element `⊥` of `ModalAlgebra.OpenElem A` in an interior algebra. -/
instance instBot : Bot (OpenElem A) where bot := mk ⊥ isOpenElem_bot

/-- Binary join `a ⊔ b` on `ModalAlgebra.OpenElem A` in an interior algebra. -/
instance instSup : Max (OpenElem A) where
  max a b := mk ((a : A) ⊔ b) (a.isOpenElem.sup b.isOpenElem)

/-- McKinsey–Tarski Heyting implication $a \Rightarrow_{\mathcal{O}(A)} b \coloneqq
\Box(a^{\mathrm{c}} \sqcup b)$ on `ModalAlgebra.OpenElem A`. -/
instance instHImp : HImp (OpenElem A) where
  himp a b := mk (box ((a : A)ᶜ ⊔ b)) (isOpenElem_box _)

/-- Pseudocomplement $\neg_{\mathcal{O}(A)} a \coloneqq \Box(a^{\mathrm{c}})$ on
`ModalAlgebra.OpenElem A`. -/
instance instCompl : Compl (OpenElem A) where
  compl a := mk (box (a : A)ᶜ) (isOpenElem_box (a : A)ᶜ)

/-- Coercion of `⊥ : OpenElem A` to `A` is `⊥`. -/
@[simp, norm_cast, grind =] lemma coe_bot : ((⊥ : OpenElem A) : A) = ⊥ := rfl

/-- Coercion of `a ⊔ b : OpenElem A` to `A` is `(a : A) ⊔ b`. -/
@[simp, norm_cast, grind =] lemma coe_sup (a b : OpenElem A) :
    ((a ⊔ b : OpenElem A) : A) = (a : A) ⊔ b := rfl

/-- Coercion of Heyting implication `a ⇨ b : OpenElem A` to `A` is `box ((a : A)ᶜ ⊔ b)`. -/
@[simp, norm_cast, grind =] lemma coe_himp (a b : OpenElem A) :
    ((a ⇨ b : OpenElem A) : A) = box ((a : A)ᶜ ⊔ b) := rfl

/-- Equivalent expression of `OpenElem` Heyting implication via Boolean `⇨` on `A`. -/
theorem coe_himp_eq_box_himp (a b : OpenElem A) :
    ((a ⇨ b : OpenElem A) : A) = box ((a : A) ⇨ b) := by rw [coe_himp, himp_eq, sup_comm]

/-- Coercion of pseudocomplement `aᶜ : OpenElem A` to `A` is `box (a : A)ᶜ`. -/
@[simp, norm_cast, grind =] lemma coe_compl (a : OpenElem A) :
    ((aᶜ : OpenElem A) : A) = box (a : A)ᶜ := rfl

/-- Bounded order structure on `ModalAlgebra.OpenElem A` in an interior algebra. -/
instance instBoundedOrder : BoundedOrder (OpenElem A) :=
  BoundedOrder.lift val (fun _ _ ↦ id) coe_top coe_bot

/-- Distributive lattice structure on `ModalAlgebra.OpenElem A` inherited as a sublattice of `A`. -/
instance instDistribLattice : DistribLattice (OpenElem A) :=
  val_injective.distribLattice val .rfl .rfl coe_sup coe_inf

/-- McKinsey–Tarski theorem: the $\Box$-open elements `ModalAlgebra.OpenElem A` of an interior
algebra form a Heyting algebra with $a \Rightarrow_{\mathcal{O}(A)} b = \Box(a^{\mathrm{c}} \sqcup
b)$ and $\neg_{\mathcal{O}(A)} a = \Box(a^{\mathrm{c}})$. -/
instance instHeytingAlgebra : HeytingAlgebra (OpenElem A) :=
  { HeytingAlgebra.ofHImp (· ⇨ ·) fun c a b ↦ by
      change (c : A) ≤ box ((a : A)ᶜ ⊔ b) ↔ (c : A) ⊓ a ≤ b
      rw [sup_comm, ← himp_eq, ← le_himp_iff]
      exact ⟨fun h ↦ h.trans (box_le _), fun h ↦ c.box_coe ▸ box_mono h⟩ with
    compl := Compl.compl
    himp_bot a := ext <| by change box ((a : A)ᶜ ⊔ ⊥) = box (a : A)ᶜ; rw [sup_bot_eq] }

/-- Nontriviality transfers from an interior algebra `A` to `ModalAlgebra.OpenElem A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (OpenElem A) :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg val h : (⊥ : A) = ⊤)⟩⟩

end InteriorHeyting

end OpenElem

section InteriorProjection

variable {A : Type*} [ModalAlgebra A] [IsInteriorAlgebra A]

/-- Monotone interior projection `A →o ModalAlgebra.OpenElem A` sending `a` to
`OpenElem.mk (box a) _`. -/
def toOpenElem : A →o OpenElem A where
  toFun a := OpenElem.mk (box a) (isOpenElem_box a)
  monotone' _ _ h := OpenElem.coe_le_coe.mp (box_mono h)

/-- Definitional unfolding of `ModalAlgebra.toOpenElem`. -/
theorem toOpenElem_def (a : A) : toOpenElem a = OpenElem.mk (box a) (isOpenElem_box a) := rfl

/-- Underlying element of `ModalAlgebra.toOpenElem a` in `A` is `box a`. -/
@[simp, norm_cast, grind =] lemma coe_toOpenElem (a : A) :
    ((toOpenElem a : OpenElem A) : A) = box a := rfl

/-- Applying `ModalAlgebra.toOpenElem` to a coerced `a : OpenElem A` returns `a`. -/
@[simp, grind =] lemma toOpenElem_coe (a : OpenElem A) : toOpenElem (a : A) = a :=
  OpenElem.ext a.box_coe

/-- `ModalAlgebra.toOpenElem` sends `⊤` to `⊤`. -/
@[simp, grind =] lemma toOpenElem_top : toOpenElem (⊤ : A) = ⊤ := OpenElem.ext box_top

/-- `ModalAlgebra.toOpenElem` sends `⊥` to `⊥`. -/
@[simp, grind =] lemma toOpenElem_bot : toOpenElem (⊥ : A) = ⊥ := OpenElem.ext box_bot

/-- `ModalAlgebra.toOpenElem` preserves binary meets `⊓`. -/
@[simp, grind =] lemma toOpenElem_inf (a b : A) :
    toOpenElem (a ⊓ b) = toOpenElem a ⊓ toOpenElem b := OpenElem.ext (box_inf a b)

/-- `ModalAlgebra.toOpenElem` absorbs an outer `box`. -/
@[simp, grind =] lemma toOpenElem_box (a : A) : toOpenElem (box a) = toOpenElem a :=
  OpenElem.ext (box_box a)

/-- The interior projection `ModalAlgebra.toOpenElem` is surjective onto `OpenElem A`. -/
theorem toOpenElem_surjective : Function.Surjective (toOpenElem : A → OpenElem A) :=
  fun a ↦ ⟨(a : A), toOpenElem_coe a⟩

/-- Galois coinsertion between the coercion `(↑) : OpenElem A → A` (left adjoint) and the interior
projection `toOpenElem : A → OpenElem A` (right adjoint). -/
def OpenElem.gci : GaloisCoinsertion ((↑) : OpenElem A → A) toOpenElem :=
  GaloisCoinsertion.monotoneIntro toOpenElem.monotone (fun _ _ h ↦ h) box_le toOpenElem_coe

/-- Order isomorphism identifying `ModalAlgebra.OpenElem A` with the order dual of the closed
elements `(boxDualClosureOperator A).Closeds` of the dual necessity closure operator on `Aᵒᵈ`. -/
def OpenElem.orderIsoDualCloseds :
    OpenElem A ≃o ((boxDualClosureOperator A).Closeds)ᵒᵈ where
  toFun a := OrderDual.toDual
    ⟨OrderDual.toDual (a : A), boxDualClosureOperator_isClosed_iff.mpr a.isOpenElem⟩
  invFun x :=
    OpenElem.mk (OrderDual.ofDual ((OrderDual.ofDual x : (boxDualClosureOperator A).Closeds) : Aᵒᵈ))
      (boxDualClosureOperator_isClosed_iff.mp (OrderDual.ofDual x).prop)
  left_inv _ := OpenElem.ext rfl
  right_inv _ := OrderDual.ofDual.injective (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

/-- Underlying element in `Aᵒᵈ` of `OpenElem.orderIsoDualCloseds a`. -/
@[simp, grind =] lemma OpenElem.ofDual_orderIsoDualCloseds_apply (a : OpenElem A) :
    ((OrderDual.ofDual (OpenElem.orderIsoDualCloseds a) :
        (boxDualClosureOperator A).Closeds) : Aᵒᵈ) = OrderDual.toDual (a : A) := rfl

/-- Underlying element in `A` of `OpenElem.orderIsoDualCloseds.symm x`. -/
@[simp, grind =] lemma OpenElem.coe_orderIsoDualCloseds_symm_apply
    (x : ((boxDualClosureOperator A).Closeds)ᵒᵈ) :
    ((OpenElem.orderIsoDualCloseds.symm x : OpenElem A) : A) =
      OrderDual.ofDual ((OrderDual.ofDual x : (boxDualClosureOperator A).Closeds) : Aᵒᵈ) := rfl

/-- Under `OpenElem.orderIsoDualCloseds`, the interior projection `toOpenElem` corresponds to
`ClosureOperator.toCloseds` for `boxDualClosureOperator A`. -/
theorem OpenElem.orderIsoDualCloseds_toOpenElem (a : A) :
    OpenElem.orderIsoDualCloseds (toOpenElem a) =
      OrderDual.toDual ((boxDualClosureOperator A).toCloseds (OrderDual.toDual a)) := rfl

end InteriorProjection

end ModalAlgebra

/-! ### Functoriality of open elements along modal morphisms -/

namespace ModalAlgebra

/-- Every `ModalHomClass` morphism preserves $\Box$-open elements. -/
theorem IsOpenElem.map {F A B : Type*} [ModalAlgebra A] [ModalAlgebra B] [FunLike F A B]
    [ModalHomClass F A B] (f : F) {a : A} (ha : IsOpenElem a) : IsOpenElem (f a) := by
  rw [isOpenElem_iff, ← map_box f a, ha.box_eq]

end ModalAlgebra

namespace ModalHom

section OpenElemFunctor

variable {A B C : Type*} [ModalAlgebra A] [ModalAlgebra B] [ModalAlgebra C]
  [ModalAlgebra.IsInteriorAlgebra A] [ModalAlgebra.IsInteriorAlgebra B]
  [ModalAlgebra.IsInteriorAlgebra C]

/-- Covariant Heyting algebra homomorphism $\mathcal{O}(f) : \mathcal{O}(A) \to \mathcal{O}(B)$
induced by restricting a modal homomorphism `f : ModalHom A B` to $\Box$-open elements. -/
def openElemHom (f : ModalHom A B) :
    HeytingHom (ModalAlgebra.OpenElem A) (ModalAlgebra.OpenElem B) where
  toFun a := ModalAlgebra.OpenElem.mk (f (a : A)) (a.isOpenElem.map f)
  map_sup' a b := ModalAlgebra.OpenElem.ext (map_sup f (a : A) (b : A))
  map_inf' a b := ModalAlgebra.OpenElem.ext (map_inf f (a : A) (b : A))
  map_bot' := ModalAlgebra.OpenElem.ext (map_bot f)
  map_himp' a b := ModalAlgebra.OpenElem.ext <| by
    change f (ModalAlgebra.box ((a : A)ᶜ ⊔ b)) = ModalAlgebra.box ((f (a : A))ᶜ ⊔ f (b : A))
    rw [map_box, map_sup, map_compl]

/-- Explicit definition of `ModalHom.openElemHom`. -/
theorem openElemHom_def (f : ModalHom A B) (a : ModalAlgebra.OpenElem A) :
    f.openElemHom a = ModalAlgebra.OpenElem.mk (f (a : A)) (a.isOpenElem.map f) := rfl

/-- Underlying element of `f.openElemHom a` in `B` is `f (a : A)`. -/
@[simp, norm_cast, grind =] lemma coe_openElemHom_apply (f : ModalHom A B)
    (a : ModalAlgebra.OpenElem A) :
    ((f.openElemHom a : ModalAlgebra.OpenElem B) : B) = f (a : A) := rfl

/-- `ModalHom.openElemHom` sends `ModalHom.id` to `HeytingHom.id`. -/
@[simp, grind =] theorem openElemHom_id :
    (ModalHom.id A).openElemHom = HeytingHom.id (ModalAlgebra.OpenElem A) := by ext a; simp

/-- `ModalHom.openElemHom` preserves composition of modal homomorphisms. -/
@[simp, grind =] theorem openElemHom_comp (g : ModalHom B C) (f : ModalHom A B) :
    (g.comp f).openElemHom = g.openElemHom.comp f.openElemHom := by ext a; simp

/-- `ModalHom.openElemHom` intertwines the interior projection `ModalAlgebra.toOpenElem`. -/
@[simp, grind =] theorem openElemHom_toOpenElem (f : ModalHom A B) (a : A) :
    f.openElemHom (ModalAlgebra.toOpenElem a) = ModalAlgebra.toOpenElem (f a) := by ext; simp

end OpenElemFunctor

end ModalHom

namespace ModalEquiv

section OpenElemIso

variable {A B C : Type*} [ModalAlgebra A] [ModalAlgebra B] [ModalAlgebra C]

/-- Any modal isomorphism `e : ModalEquiv A B` restricts to an order isomorphism between the posets
of $\Box$-open elements `ModalAlgebra.OpenElem A` and `ModalAlgebra.OpenElem B`. -/
def openElemOrderIso (e : ModalEquiv A B) :
    ModalAlgebra.OpenElem A ≃o ModalAlgebra.OpenElem B where
  toFun a := ModalAlgebra.OpenElem.mk (e (a : A)) (a.isOpenElem.map e)
  invFun b := ModalAlgebra.OpenElem.mk (e.symm (b : B)) (b.isOpenElem.map e.symm)
  left_inv a := ModalAlgebra.OpenElem.ext (e.symm_apply_apply (a : A))
  right_inv b := ModalAlgebra.OpenElem.ext (e.apply_symm_apply (b : B))
  map_rel_iff' {a b} := by
    change e (a : A) ≤ e (b : A) ↔ a ≤ b
    rw [map_le_map_iff e, ModalAlgebra.OpenElem.coe_le_coe]

/-- Underlying element of `e.openElemOrderIso a` in `B` is `e (a : A)`. -/
@[simp, norm_cast, grind =] lemma coe_openElemOrderIso_apply (e : ModalEquiv A B)
    (a : ModalAlgebra.OpenElem A) :
    ((e.openElemOrderIso a : ModalAlgebra.OpenElem B) : B) = e (a : A) := rfl

/-- `ModalEquiv.openElemOrderIso` commutes with `symm`. -/
@[simp, grind =] lemma openElemOrderIso_symm (e : ModalEquiv A B) :
    e.openElemOrderIso.symm = e.symm.openElemOrderIso := rfl

/-- Underlying element of `e.openElemOrderIso.symm b` in `A` is `e.symm (b : B)`. -/
@[norm_cast, grind =] lemma coe_openElemOrderIso_symm_apply (e : ModalEquiv A B)
    (b : ModalAlgebra.OpenElem B) :
    ((e.openElemOrderIso.symm b : ModalAlgebra.OpenElem A) : A) = e.symm (b : B) := rfl

/-- `ModalEquiv.openElemOrderIso` sends `ModalEquiv.refl A` to `OrderIso.refl`. -/
@[simp, grind =] lemma openElemOrderIso_refl :
    (ModalEquiv.refl A).openElemOrderIso = OrderIso.refl (ModalAlgebra.OpenElem A) := rfl

/-- `ModalEquiv.openElemOrderIso` preserves composition `ModalEquiv.trans`. -/
@[simp, grind =] lemma openElemOrderIso_trans (e₁ : ModalEquiv A B) (e₂ : ModalEquiv B C) :
    (e₁.trans e₂).openElemOrderIso = e₁.openElemOrderIso.trans e₂.openElemOrderIso := rfl

end OpenElemIso

end ModalEquiv

/-! ### Complex-algebra upset isomorphism and McKinsey–Tarski representation -/

namespace KripkeFrame

/-- On a preorder `(W, ≤)`, `boxRel (· ≤ ·) s = s` holds if and only if `s` is an upper set. -/
@[simp] theorem boxRel_preorder_eq_self_iff {W : Type*} [Preorder W] {s : Set W} :
    boxRel ((· ≤ ·) : W → W → Prop) s = s ↔ IsUpperSet s := by
  refine ⟨fun h w u hwu hw ↦ ?_, fun h ↦ Set.Subset.antisymm (fun w hw ↦ hw w le_rfl)
    (fun w hw u hwu ↦ h hwu hw)⟩
  rw [← h] at hw; exact hw u hwu

namespace ComplexAlgebra

section PreorderOpen

variable {W : Type*} [Preorder W]

/-- On a preorder `(W, ≤)`, a subset `s : Set W` is $\Box_{\le}$-open in `ComplexAlgebra (· ≤ ·)`
if and only if `s` is an upper set. -/
theorem isOpenElem_ofSet_preorder_iff {s : Set W} :
    ModalAlgebra.IsOpenElem (ofSet (R := ((· ≤ ·) : W → W → Prop)) s) ↔ IsUpperSet s := by simp

/-- An element `X` of the preorder complex algebra `ComplexAlgebra (· ≤ ·)` is $\Box_{\le}$-open
if and only if its underlying set `ofSet.symm X` is an upper set. -/
theorem isOpenElem_preorder_iff {X : ComplexAlgebra ((· ≤ ·) : W → W → Prop)} :
    ModalAlgebra.IsOpenElem X ↔ IsUpperSet (ofSet.symm X) := by
  simpa only [Equiv.apply_symm_apply] using
    (isOpenElem_ofSet_preorder_iff (W := W) (s := ofSet.symm X))

variable (W) in
/-- Order isomorphism (and hence Heyting algebra isomorphism) identifying the $\Box_{\le}$-open
elements of the preorder complex algebra `ComplexAlgebra (· ≤ ·)` with the dual upper-set Heyting
algebra `OrderDual (UpperSet W)` ordered by set inclusion. -/
def openElemOrderIsoUpperSetDual :
    ModalAlgebra.OpenElem (ComplexAlgebra ((· ≤ ·) : W → W → Prop)) ≃o
      OrderDual (UpperSet W) where
  toFun X := OrderDual.toDual ⟨ofSet.symm (X : ComplexAlgebra ((· ≤ ·) : W → W → Prop)),
    isOpenElem_preorder_iff.mp X.isOpenElem⟩
  invFun U := ModalAlgebra.OpenElem.mk (ofSet ((OrderDual.ofDual U : UpperSet W) : Set W))
    (isOpenElem_ofSet_preorder_iff.mpr (OrderDual.ofDual U).upper)
  left_inv X := ModalAlgebra.OpenElem.ext (ofSet.apply_symm_apply _)
  right_inv U := OrderDual.ofDual.injective <| UpperSet.ext (ofSet.symm_apply_apply _)
  map_rel_iff' {X Y} := by
    change OrderDual.toDual (⟨ofSet.symm (X : ComplexAlgebra ((· ≤ ·) : W → W → Prop)), _⟩ :
        UpperSet W) ≤
      OrderDual.toDual (⟨ofSet.symm (Y : ComplexAlgebra ((· ≤ ·) : W → W → Prop)), _⟩ :
        UpperSet W) ↔ X ≤ Y
    rw [OrderDual.toDual_le_toDual, ← UpperSet.coe_subset_coe, UpperSet.coe_mk, UpperSet.coe_mk,
      ofSet_symm_le_ofSet_symm, ModalAlgebra.OpenElem.coe_le_coe]

/-- Underlying carrier set of `openElemOrderIsoUpperSetDual W X`. -/
@[simp, grind =] lemma ofDual_openElemOrderIsoUpperSetDual_apply
    (X : ModalAlgebra.OpenElem (ComplexAlgebra ((· ≤ ·) : W → W → Prop))) :
    ((OrderDual.ofDual (openElemOrderIsoUpperSetDual W X) : UpperSet W) : Set W) =
      ofSet.symm (X : ComplexAlgebra ((· ≤ ·) : W → W → Prop)) := rfl

/-- Membership in `openElemOrderIsoUpperSetDual W X` coincides with membership in `X`. -/
@[simp, grind =] lemma mem_ofDual_openElemOrderIsoUpperSetDual_iff
    {X : ModalAlgebra.OpenElem (ComplexAlgebra ((· ≤ ·) : W → W → Prop))} {w : W} :
    w ∈ (OrderDual.ofDual (openElemOrderIsoUpperSetDual W X) : UpperSet W) ↔
      w ∈ (X : ComplexAlgebra ((· ≤ ·) : W → W → Prop)) := Iff.rfl

/-- Underlying complex-algebra element of `(openElemOrderIsoUpperSetDual W).symm U`. -/
@[simp, grind =] lemma coe_openElemOrderIsoUpperSetDual_symm_apply (U : OrderDual (UpperSet W)) :
    (((openElemOrderIsoUpperSetDual W).symm U :
        ModalAlgebra.OpenElem (ComplexAlgebra ((· ≤ ·) : W → W → Prop))) :
        ComplexAlgebra ((· ≤ ·) : W → W → Prop)) =
      ofSet ((OrderDual.ofDual U : UpperSet W) : Set W) := rfl

/-- Membership in `(openElemOrderIsoUpperSetDual W).symm U` coincides with membership in `U`. -/
@[grind =] lemma mem_openElemOrderIsoUpperSetDual_symm_iff {U : OrderDual (UpperSet W)} {w : W} :
    w ∈ (((openElemOrderIsoUpperSetDual W).symm U :
        ModalAlgebra.OpenElem (ComplexAlgebra ((· ≤ ·) : W → W → Prop))) :
        ComplexAlgebra ((· ≤ ·) : W → W → Prop)) ↔
      w ∈ (OrderDual.ofDual U : UpperSet W) := Iff.rfl

end PreorderOpen

end ComplexAlgebra

end KripkeFrame

namespace HeytingAlgebra

section McKinseyTarskiRepresentation

variable {H : Type*} [HeytingAlgebra H]

variable (H) in
/-- McKinsey–Tarski algebraic representation homomorphism embedding any Heyting algebra `H` into
the Heyting algebra of $\Box_{\le}$-open elements of the full complex algebra over its prime filter
spectrum `HeytingSpectrum H`, sending `a` to
`OpenElem.mk (ofSet {P : HeytingSpectrum H | a ∈ P}) _`. -/
def toComplexOpenElemHom :
    HeytingHom H
      (ModalAlgebra.OpenElem
        (KripkeFrame.ComplexAlgebra ((· ≤ ·) : HeytingSpectrum H → HeytingSpectrum H → Prop))) where
  toFun a := ModalAlgebra.OpenElem.mk
    (KripkeFrame.ComplexAlgebra.ofSet (HeytingSpectrum.basicOpen a))
    (KripkeFrame.ComplexAlgebra.isOpenElem_ofSet_preorder_iff.mpr
      (HeytingSpectrum.isUpperSet_basicOpen a))
  map_sup' a b := ModalAlgebra.OpenElem.ext <| by ext P; simp
  map_inf' a b := ModalAlgebra.OpenElem.ext <| by ext P; simp
  map_bot' := ModalAlgebra.OpenElem.ext <| by ext P; simp
  map_himp' a b := ModalAlgebra.OpenElem.ext <| by
    ext P; simp [HeytingSpectrum.himp_mem_iff, or_iff_not_imp_left]

/-- Explicit set formula for `HeytingAlgebra.toComplexOpenElemHom`. -/
theorem toComplexOpenElemHom_apply (a : H) :
    ((toComplexOpenElemHom H a : ModalAlgebra.OpenElem _) :
        KripkeFrame.ComplexAlgebra ((· ≤ ·) : HeytingSpectrum H → HeytingSpectrum H → Prop)) =
      KripkeFrame.ComplexAlgebra.ofSet {P : HeytingSpectrum H | a ∈ P} := rfl

/-- Underlying spectrum subset of `HeytingAlgebra.toComplexOpenElemHom H a` is `basicOpen a`. -/
@[simp, grind =] lemma ofSet_symm_coe_toComplexOpenElemHom (a : H) :
    KripkeFrame.ComplexAlgebra.ofSet.symm ((toComplexOpenElemHom H a : ModalAlgebra.OpenElem _) :
        KripkeFrame.ComplexAlgebra ((· ≤ ·) : HeytingSpectrum H → HeytingSpectrum H → Prop)) =
      HeytingSpectrum.basicOpen a := rfl

/-- Membership of `P : HeytingSpectrum H` in `toComplexOpenElemHom H a` is `a ∈ P`. -/
@[simp, grind =] lemma mem_coe_toComplexOpenElemHom_iff {a : H} {P : HeytingSpectrum H} :
    P ∈ ((toComplexOpenElemHom H a : ModalAlgebra.OpenElem _) :
        KripkeFrame.ComplexAlgebra ((· ≤ ·) : HeytingSpectrum H → HeytingSpectrum H → Prop)) ↔
      a ∈ P := Iff.rfl

/-- `HeytingAlgebra.toComplexOpenElemHom H` reflects and preserves the order on `H`. -/
@[simp, grind =] theorem toComplexOpenElemHom_le_iff {a b : H} :
    toComplexOpenElemHom H a ≤ toComplexOpenElemHom H b ↔ a ≤ b := by
  refine ⟨fun hab ↦ Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ ?_,
    fun hab ↦ OrderHomClass.mono (toComplexOpenElemHom H) hab⟩
  have hle : ((toComplexOpenElemHom H a : ModalAlgebra.OpenElem _) :
      KripkeFrame.ComplexAlgebra ((· ≤ ·) : HeytingSpectrum H → HeytingSpectrum H → Prop)) ≤
    toComplexOpenElemHom H b := hab
  exact @hle ⟨P, hP⟩ ha

variable (H) in
/-- McKinsey–Tarski representation theorem: every Heyting algebra `H` embeds injectively via
`HeytingAlgebra.toComplexOpenElemHom H` into the Heyting algebra of $\Box$-open elements of an
interior ($\mathbf{S4}$) modal algebra. -/
theorem toComplexOpenElemHom_injective : Function.Injective (toComplexOpenElemHom H) :=
  fun _ _ h ↦ le_antisymm (toComplexOpenElemHom_le_iff.mp h.le)
    (toComplexOpenElemHom_le_iff.mp h.ge)

end McKinseyTarskiRepresentation

end HeytingAlgebra
