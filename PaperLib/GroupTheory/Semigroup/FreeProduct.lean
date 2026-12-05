module

public import PaperLib.GroupTheory.Semigroup.Presentation
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Operations
import Mathlib.Data.List.Chain

/-!
# Semigroup Free Products and Alternating Normal Forms

This module constructs the binary **semigroup free product** $U \ast V$ of two semigroups $U$ and
$V$ as a positive semigroup presentation on the disjoint union $U \oplus V$ modulo the internal
multiplication tables of $U$ and $V$ separately, establishes its universal property and structural
isomorphisms, and proves the reduced alternating-word normal form theorem via Van der Waerden's
left-action method.

Crucially, $U \ast V$ is the coproduct in the category of *semigroups* rather than monoids: even
when $U$ and $V$ are monoids, their identity elements $1_U$ and $1_V$ remain distinct in $U \ast V$
(`PaperLib.Semigroup.FreeProduct.inl_one_ne_inr_one`), and $U \ast V$ has neither a left nor a right
identity whenever $U$ and $V$ are nonempty.

## Main declarations

- `PaperLib.Semigroup.freeProductRels`, `PaperLib.Semigroup.FreeProduct`: defining positive
  relations on `FreeSemigroup (U ⊕ V)` and the resulting `PresentedSemigroup`.
- `PaperLib.Semigroup.FreeProduct.mk`, `PaperLib.Semigroup.FreeProduct.inl`,
  `PaperLib.Semigroup.FreeProduct.inr`, `PaperLib.Semigroup.FreeProduct.inductionOn`,
  `PaperLib.Semigroup.FreeProduct.hom_ext`, `PaperLib.Semigroup.FreeProduct.lift`,
  `PaperLib.Semigroup.FreeProduct.liftEquiv`, `PaperLib.Semigroup.FreeProduct.lift_unique`:
  canonical embeddings, induction, extensionality, and universal property.
- `PaperLib.Semigroup.FreeProduct.map`, `PaperLib.Semigroup.FreeProduct.congr`,
  `PaperLib.Semigroup.FreeProduct.swap`, `PaperLib.Semigroup.FreeProduct.assoc`,
  `PaperLib.Semigroup.FreeProduct.isEmptyLeftEquiv`,
  `PaperLib.Semigroup.FreeProduct.isEmptyRightEquiv`,
  `PaperLib.Semigroup.FreeProduct.closure_range_inl_union_inr`: functoriality, commutativity,
  associativity, empty-factor collapses, and generation.
- `PaperLib.Semigroup.FreeProduct.AltWord`, `PaperLib.Semigroup.FreeProduct.AltWord.eval`,
  `PaperLib.Semigroup.FreeProduct.AltWord.prependLeft`,
  `PaperLib.Semigroup.FreeProduct.AltWord.prependRight`,
  `PaperLib.Semigroup.FreeProduct.AltWord.mul`,
  `PaperLib.Semigroup.FreeProduct.AltWord.instSemigroup`,
  `PaperLib.Semigroup.FreeProduct.altWordEquiv`,
  `PaperLib.Semigroup.FreeProduct.altWordMulEquiv`: reduced alternating-word normal form and
  multiplicative isomorphism `FreeProduct U V ≃* AltWord U V`.
- `PaperLib.Semigroup.FreeProduct.inl_injective`,
  `PaperLib.Semigroup.FreeProduct.inr_injective`, `PaperLib.Semigroup.FreeProduct.inl_ne_inr`,
  `PaperLib.Semigroup.FreeProduct.wordLength`,
  `PaperLib.Semigroup.FreeProduct.inl_one_ne_inr_one`,
  `PaperLib.Semigroup.FreeProduct.not_exists_left_identity`,
  `PaperLib.Semigroup.FreeProduct.not_exists_right_identity`: injectivity, disjointness of
  summand images, word length, and absence of identities.

## References

- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Left adequate and left Ehresmann monoids*,
  Internat. J. Algebra Comput. (2011).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag (1977).
- B. L. van der Waerden, *Free products of groups*, Amer. J. Math. (1948).
-/

public section

universe u v w u' v'

namespace PaperLib

namespace Semigroup

/-! ### 1. Defining Relations and Semigroup Free Product Presentation -/

section Definition

/-- Positive defining relations on `FreeSemigroup (U ⊕ V)` for the semigroup free product
$U \ast V$: products of adjacent letters from the same summand contract via the multiplication in
`U` or `V`. -/
@[expose] def freeProductRels (U : Type u) (V : Type v) [Semigroup U] [Semigroup V] :
    Set (FreeSemigroup (U ⊕ V) × FreeSemigroup (U ⊕ V)) :=
  {p | (∃ u₁ u₂ : U, p = (FreeSemigroup.of (.inl u₁) * FreeSemigroup.of (.inl u₂),
        FreeSemigroup.of (.inl (u₁ * u₂)))) ∨
      (∃ v₁ v₂ : V, p = (FreeSemigroup.of (.inr v₁) * FreeSemigroup.of (.inr v₂),
        FreeSemigroup.of (.inr (v₁ * v₂))))}

lemma freeProductRels_def (U : Type u) (V : Type v) [Semigroup U] [Semigroup V] :
    freeProductRels U V =
      {p | (∃ u₁ u₂ : U, p = (FreeSemigroup.of (.inl u₁) * FreeSemigroup.of (.inl u₂),
            FreeSemigroup.of (.inl (u₁ * u₂)))) ∨
          (∃ v₁ v₂ : V, p = (FreeSemigroup.of (.inr v₁) * FreeSemigroup.of (.inr v₂),
            FreeSemigroup.of (.inr (v₁ * v₂))))} := rfl

@[grind =] lemma mem_freeProductRels_iff {U : Type u} {V : Type v}
    [Semigroup U] [Semigroup V] {a b : FreeSemigroup (U ⊕ V)} :
    (a, b) ∈ freeProductRels U V ↔
      (∃ u₁ u₂ : U, a = FreeSemigroup.of (.inl u₁) * FreeSemigroup.of (.inl u₂) ∧
        b = FreeSemigroup.of (.inl (u₁ * u₂))) ∨
      (∃ v₁ v₂ : V, a = FreeSemigroup.of (.inr v₁) * FreeSemigroup.of (.inr v₂) ∧
        b = FreeSemigroup.of (.inr (v₁ * v₂))) := by
  constructor
  · rintro (⟨u₁, u₂, h⟩ | ⟨v₁, v₂, h⟩) <;> cases h
    · exact Or.inl ⟨u₁, u₂, rfl, rfl⟩
    · exact Or.inr ⟨v₁, v₂, rfl, rfl⟩
  · rintro (⟨u₁, u₂, rfl, rfl⟩ | ⟨v₁, v₂, rfl, rfl⟩)
    · exact Or.inl ⟨u₁, u₂, rfl⟩
    · exact Or.inr ⟨v₁, v₂, rfl⟩

/-- The binary semigroup free product $U \ast V$ of two semigroups `U` and `V`, constructed as
`PresentedSemigroup (freeProductRels U V)`. -/
@[expose] def FreeProduct (U : Type u) (V : Type v) [Semigroup U] [Semigroup V] :
    Type (max u v) :=
  PresentedSemigroup (freeProductRels U V)

end Definition

namespace FreeProduct

section Basic

variable {U : Type u} {V : Type v} [Semigroup U] [Semigroup V]

lemma def_eq : FreeProduct U V = PresentedSemigroup (freeProductRels U V) := rfl

/-- The semigroup structure on `FreeProduct U V`. -/
instance instSemigroup : Semigroup (FreeProduct U V) :=
  inferInstanceAs <| Semigroup (PresentedSemigroup (freeProductRels U V))

/-- The canonical quotient homomorphism `FreeSemigroup (U ⊕ V) →ₙ* FreeProduct U V`. -/
@[expose] def mk : FreeSemigroup (U ⊕ V) →ₙ* FreeProduct U V :=
  PresentedSemigroup.mk (freeProductRels U V)

lemma mk_def : (mk : FreeSemigroup (U ⊕ V) →ₙ* FreeProduct U V) =
    PresentedSemigroup.mk (freeProductRels U V) := rfl

/-- The canonical quotient map `FreeProduct.mk` is surjective. -/
theorem surjective_mk : Function.Surjective (mk : FreeSemigroup (U ⊕ V) → FreeProduct U V) :=
  PresentedSemigroup.surjective_mk (freeProductRels U V)

lemma mk_eq_mk_iff {w₁ w₂ : FreeSemigroup (U ⊕ V)} :
    (mk w₁ : FreeProduct U V) = mk w₂ ↔ SemigroupPresentation.con (freeProductRels U V) w₁ w₂ :=
  PresentedSemigroup.mk_eq_mk_iff

/-- The canonical left-summand semigroup homomorphism `U →ₙ* FreeProduct U V`. -/
@[expose] def inl : U →ₙ* FreeProduct U V where
  toFun u := PresentedSemigroup.of (freeProductRels U V) (.inl u)
  map_mul' u₁ u₂ :=
    (PresentedSemigroup.mk_eq_mk_of_mem (mem_freeProductRels_iff.mpr
      (Or.inl ⟨u₁, u₂, rfl, rfl⟩))).symm

/-- The canonical right-summand semigroup homomorphism `V →ₙ* FreeProduct U V`. -/
@[expose] def inr : V →ₙ* FreeProduct U V where
  toFun v := PresentedSemigroup.of (freeProductRels U V) (.inr v)
  map_mul' v₁ v₂ :=
    (PresentedSemigroup.mk_eq_mk_of_mem (mem_freeProductRels_iff.mpr
      (Or.inr ⟨v₁, v₂, rfl, rfl⟩))).symm

lemma inl_def (u : U) :
    (inl u : FreeProduct U V) = PresentedSemigroup.of (freeProductRels U V) (.inl u) := rfl

lemma inr_def (v : V) :
    (inr v : FreeProduct U V) = PresentedSemigroup.of (freeProductRels U V) (.inr v) := rfl

@[simp, grind =] lemma mk_of_inl (u : U) :
    (mk (FreeSemigroup.of (.inl u)) : FreeProduct U V) = inl u := rfl

@[simp, grind =] lemma mk_of_inr (v : V) :
    (mk (FreeSemigroup.of (.inr v)) : FreeProduct U V) = inr v := rfl

/-- Word-level induction principle on `FreeProduct U V`. -/
@[elab_as_elim]
protected theorem inductionOn_word {C : FreeProduct U V → Prop} (q : FreeProduct U V)
    (h : ∀ w : FreeSemigroup (U ⊕ V), C (mk w)) : C q :=
  PresentedSemigroup.inductionOn (R := freeProductRels U V) q h

/-- Structural induction principle on `FreeProduct U V` from `inl`, `inr`, and `*`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : FreeProduct U V → Prop} (q : FreeProduct U V)
    (inl : ∀ u : U, C (FreeProduct.inl u))
    (inr : ∀ v : V, C (FreeProduct.inr v))
    (mul : ∀ x y : FreeProduct U V, C x → C y → C (x * y)) : C q := by
  induction q using FreeProduct.inductionOn_word with
  | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 x =>
      cases x with
      | inl u => exact inl u
      | inr v => exact inr v
    | ih2 x y hx hy =>
      rw [map_mul]
      exact mul _ _ hx hy

/-- Left-cons induction principle on `FreeProduct U V` via prepending `inl` or `inr`. -/
@[elab_as_elim]
protected theorem inductionOn' {C : FreeProduct U V → Prop} (q : FreeProduct U V)
    (inl : ∀ u : U, C (FreeProduct.inl u))
    (inr : ∀ v : V, C (FreeProduct.inr v))
    (inl_mul : ∀ (u : U) (x : FreeProduct U V), C x → C (FreeProduct.inl u * x))
    (inr_mul : ∀ (v : V) (x : FreeProduct U V), C x → C (FreeProduct.inr v * x)) : C q := by
  induction q using FreeProduct.inductionOn_word with
  | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 x =>
      cases x with
      | inl u => exact inl u
      | inr v => exact inr v
    | ih2 x y _ hy =>
      rw [map_mul]
      cases x with
      | inl u => exact inl_mul u _ hy
      | inr v => exact inr_mul v _ hy

/-- When `U` is nonempty, `FreeProduct U V` is nonempty. -/
theorem nonempty_of_left [Nonempty U] : Nonempty (FreeProduct U V) :=
  ⟨inl (Classical.arbitrary U)⟩

/-- When `V` is nonempty, `FreeProduct U V` is nonempty. -/
theorem nonempty_of_right [Nonempty V] : Nonempty (FreeProduct U V) :=
  ⟨inr (Classical.arbitrary V)⟩

/-- If both `U` and `V` are empty, then `FreeProduct U V` is empty. -/
instance instIsEmpty [IsEmpty U] [IsEmpty V] : IsEmpty (FreeProduct U V) where
  false q := by
    obtain ⟨w, rfl⟩ := surjective_mk q
    exact isEmptyElim w.head

end Basic

/-! ### 2. Universal Property and Generation -/

section UniversalProperty

variable {U : Type u} {V : Type v} {S : Type w} [Semigroup U] [Semigroup V] [Semigroup S]

/-- Extensionality for semigroup homomorphisms out of `FreeProduct U V`: two homomorphisms
agree iff they agree after precomposition with `inl` and `inr`. -/
@[ext 1100]
theorem hom_ext {φ ψ : FreeProduct U V →ₙ* S}
    (h₁ : φ.comp inl = ψ.comp inl) (h₂ : φ.comp inr = ψ.comp inr) : φ = ψ := by
  apply PresentedSemigroup.ext
  rintro (u | v)
  · exact DFunLike.congr_fun h₁ u
  · exact DFunLike.congr_fun h₂ v

/-- Pointwise extensionality for semigroup homomorphisms out of `FreeProduct U V`. -/
theorem hom_ext_apply {φ ψ : FreeProduct U V →ₙ* S}
    (h₁ : ∀ u : U, φ (inl u) = ψ (inl u)) (h₂ : ∀ v : V, φ (inr v) = ψ (inr v)) : φ = ψ :=
  hom_ext (MulHom.ext h₁) (MulHom.ext h₂)

/-- Universal lift of a pair of semigroup homomorphisms `f : U →ₙ* S` and `g : V →ₙ* S` to a
semigroup homomorphism `FreeProduct U V →ₙ* S`. -/
@[expose] def lift (f : U →ₙ* S) (g : V →ₙ* S) : FreeProduct U V →ₙ* S :=
  PresentedSemigroup.lift (Sum.elim f g) fun _ _ h ↦ by
    rcases mem_freeProductRels_iff.mp h with ⟨u₁, u₂, rfl, rfl⟩ | ⟨v₁, v₂, rfl, rfl⟩ <;>
      simp [map_mul]

@[simp] lemma lift_mk (f : U →ₙ* S) (g : V →ₙ* S) (w : FreeSemigroup (U ⊕ V)) :
    lift f g (mk w) = FreeSemigroup.lift (Sum.elim f g) w := rfl

@[simp, grind =] lemma lift_inl (f : U →ₙ* S) (g : V →ₙ* S) (u : U) :
    lift f g (inl u) = f u := rfl

@[simp, grind =] lemma lift_inr (f : U →ₙ* S) (g : V →ₙ* S) (v : V) :
    lift f g (inr v) = g v := rfl

@[simp] lemma lift_comp_inl (f : U →ₙ* S) (g : V →ₙ* S) :
    (lift f g).comp inl = f := rfl

@[simp] lemma lift_comp_inr (f : U →ₙ* S) (g : V →ₙ* S) :
    (lift f g).comp inr = g := rfl

@[simp] lemma lift_inl_inr :
    lift (inl : U →ₙ* FreeProduct U V) inr = MulHom.id (FreeProduct U V) :=
  hom_ext rfl rfl

/-- Uniqueness of the universal factorization out of `FreeProduct U V`. -/
theorem lift_unique {f : U →ₙ* S} {g : V →ₙ* S} {φ : FreeProduct U V →ₙ* S}
    (h₁ : φ.comp inl = f) (h₂ : φ.comp inr = g) : φ = lift f g :=
  hom_ext h₁ h₂

lemma comp_lift {S' : Type*} [Semigroup S'] (ψ : S →ₙ* S') (f : U →ₙ* S) (g : V →ₙ* S) :
    ψ.comp (lift f g) = lift (ψ.comp f) (ψ.comp g) :=
  hom_ext rfl rfl

/-- Universal property bijection `(FreeProduct U V →ₙ* S) ≃ (U →ₙ* S) × (V →ₙ* S)`. -/
@[expose] def liftEquiv : (FreeProduct U V →ₙ* S) ≃ (U →ₙ* S) × (V →ₙ* S) where
  toFun φ := (φ.comp inl, φ.comp inr)
  invFun p := lift p.1 p.2
  left_inv _ := hom_ext rfl rfl
  right_inv _ := rfl

@[simp, grind =] lemma liftEquiv_apply (φ : FreeProduct U V →ₙ* S) :
    liftEquiv φ = (φ.comp inl, φ.comp inr) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply (p : (U →ₙ* S) × (V →ₙ* S)) :
    liftEquiv.symm p = lift p.1 p.2 := rfl

/-- The union of the images of `inl` and `inr` generates `FreeProduct U V` as a subsemigroup. -/
@[simp] theorem closure_range_inl_union_inr :
    Subsemigroup.closure (Set.range (inl : U → FreeProduct U V) ∪ Set.range inr) = ⊤ := by
  refine eq_top_iff.mpr fun q hq ↦ ?_
  clear hq
  induction q using FreeProduct.inductionOn with
  | inl u => exact Subsemigroup.subset_closure (Or.inl ⟨u, rfl⟩)
  | inr v => exact Subsemigroup.subset_closure (Or.inr ⟨v, rfl⟩)
  | mul _ _ hx hy => exact Subsemigroup.mul_mem _ hx hy

/-- The supremum of the subsemigroup ranges of `inl` and `inr` is `⊤`. -/
@[simp] theorem srange_inl_sup_srange_inr :
    (inl : U →ₙ* FreeProduct U V).srange ⊔ (inr : V →ₙ* FreeProduct U V).srange = ⊤ := by
  rw [← closure_range_inl_union_inr, Subsemigroup.closure_union, ← MulHom.coe_srange,
    ← MulHom.coe_srange, Subsemigroup.closure_eq, Subsemigroup.closure_eq]

end UniversalProperty

/-! ### 3. Functoriality, Symmetry, Associativity, and Empty Collapse -/

section Functoriality

variable {U : Type u} {V : Type v} {U' : Type u'} {V' : Type v'}
  [Semigroup U] [Semigroup V] [Semigroup U'] [Semigroup V']

/-- Functorial action of `FreeProduct` on pairs of semigroup homomorphisms. -/
@[expose] def map (f : U →ₙ* U') (g : V →ₙ* V') : FreeProduct U V →ₙ* FreeProduct U' V' :=
  lift (inl.comp f) (inr.comp g)

lemma map_def (f : U →ₙ* U') (g : V →ₙ* V') : map f g = lift (inl.comp f) (inr.comp g) := rfl

@[simp, grind =] lemma map_inl (f : U →ₙ* U') (g : V →ₙ* V') (u : U) :
    map f g (inl u) = inl (f u) := rfl

@[simp, grind =] lemma map_inr (f : U →ₙ* U') (g : V →ₙ* V') (v : V) :
    map f g (inr v) = inr (g v) := rfl

@[simp] lemma map_comp_inl (f : U →ₙ* U') (g : V →ₙ* V') :
    (map f g).comp inl = inl.comp f := rfl

@[simp] lemma map_comp_inr (f : U →ₙ* U') (g : V →ₙ* V') :
    (map f g).comp inr = inr.comp g := rfl

@[simp] lemma map_id : map (MulHom.id U) (MulHom.id V) = MulHom.id (FreeProduct U V) :=
  hom_ext rfl rfl

lemma map_comp {U'' V'' : Type*} [Semigroup U''] [Semigroup V'']
    (f' : U' →ₙ* U'') (g' : V' →ₙ* V'') (f : U →ₙ* U') (g : V →ₙ* V') :
    (map f' g').comp (map f g) = map (f'.comp f) (g'.comp g) :=
  hom_ext rfl rfl

/-- Lift semigroup isomorphisms `U ≃* U'` and `V ≃* V'` to
`FreeProduct U V ≃* FreeProduct U' V'`. -/
@[expose] def congr (e₁ : U ≃* U') (e₂ : V ≃* V') : FreeProduct U V ≃* FreeProduct U' V' :=
  MulHom.toMulEquiv (map e₁.toMulHom e₂.toMulHom) (map e₁.symm.toMulHom e₂.symm.toMulHom)
    (hom_ext (by ext u; simp) (by ext v; simp))
    (hom_ext (by ext u; simp) (by ext v; simp))

@[simp, grind =] lemma congr_inl (e₁ : U ≃* U') (e₂ : V ≃* V') (u : U) :
    congr e₁ e₂ (inl u) = inl (e₁ u) := rfl

@[simp, grind =] lemma congr_inr (e₁ : U ≃* U') (e₂ : V ≃* V') (v : V) :
    congr e₁ e₂ (inr v) = inr (e₂ v) := rfl

@[simp, grind =] lemma congr_symm_inl (e₁ : U ≃* U') (e₂ : V ≃* V') (u' : U') :
    (congr e₁ e₂).symm (inl u') = inl (e₁.symm u') := rfl

@[simp, grind =] lemma congr_symm_inr (e₁ : U ≃* U') (e₂ : V ≃* V') (v' : V') :
    (congr e₁ e₂).symm (inr v') = inr (e₂.symm v') := rfl

variable (U V)

/-- Commutativity isomorphism `FreeProduct U V ≃* FreeProduct V U`. -/
@[expose] def swap : FreeProduct U V ≃* FreeProduct V U :=
  MulHom.toMulEquiv (lift inr inl) (lift inr inl) (hom_ext rfl rfl) (hom_ext rfl rfl)

variable {U V}

@[simp, grind =] lemma swap_inl (u : U) : swap U V (inl u) = inr u := rfl

@[simp, grind =] lemma swap_inr (v : V) : swap U V (inr v) = inl v := rfl

@[simp, grind =] lemma swap_symm : (swap U V).symm = swap V U := rfl

section Assoc

variable (U V) (W : Type w) [Semigroup W]

/-- Associativity isomorphism
`FreeProduct (FreeProduct U V) W ≃* FreeProduct U (FreeProduct V W)`. -/
@[expose] def assoc :
    FreeProduct (FreeProduct U V) W ≃* FreeProduct U (FreeProduct V W) :=
  MulHom.toMulEquiv
    (lift (map (MulHom.id U) inl) (inr.comp inr))
    (lift (inl.comp inl) (map inr (MulHom.id W)))
    (hom_ext (hom_ext rfl rfl) rfl)
    (hom_ext rfl (hom_ext rfl rfl))

variable {U V W}

@[simp, grind =] lemma assoc_inl_inl (u : U) :
    assoc U V W (inl (inl u)) = inl u := rfl

@[simp, grind =] lemma assoc_inl_inr (v : V) :
    assoc U V W (inl (inr v)) = inr (inl v) := rfl

@[simp, grind =] lemma assoc_inr (w : W) :
    assoc U V W (inr w) = inr (inr w) := rfl

@[simp, grind =] lemma assoc_symm_inl (u : U) :
    (assoc U V W).symm (inl u) = inl (inl u) := rfl

@[simp, grind =] lemma assoc_symm_inr_inl (v : V) :
    (assoc U V W).symm (inr (inl v)) = inl (inr v) := rfl

@[simp, grind =] lemma assoc_symm_inr_inr (w : W) :
    (assoc U V W).symm (inr (inr w)) = inr w := rfl

end Assoc

/-- Collapse isomorphism `FreeProduct U V ≃* V` when `U` is empty. -/
@[expose] def isEmptyLeftEquiv [IsEmpty U] : FreeProduct U V ≃* V :=
  MulHom.toMulEquiv
    (lift ⟨isEmptyElim, fun u₁ _ ↦ isEmptyElim u₁⟩ (MulHom.id V))
    inr
    (hom_ext (MulHom.ext isEmptyElim) rfl)
    rfl

@[simp, grind =] lemma isEmptyLeftEquiv_inr [IsEmpty U] (v : V) :
    isEmptyLeftEquiv (U := U) (inr v) = v := rfl

@[simp, grind =] lemma isEmptyLeftEquiv_symm_apply [IsEmpty U] (v : V) :
    (isEmptyLeftEquiv (U := U) (V := V)).symm v = inr v := rfl

/-- Collapse isomorphism `FreeProduct U V ≃* U` when `V` is empty. -/
@[expose] def isEmptyRightEquiv [IsEmpty V] : FreeProduct U V ≃* U :=
  MulHom.toMulEquiv
    (lift (MulHom.id U) ⟨isEmptyElim, fun v₁ _ ↦ isEmptyElim v₁⟩)
    inl
    (hom_ext rfl (MulHom.ext isEmptyElim))
    rfl

@[simp, grind =] lemma isEmptyRightEquiv_inl [IsEmpty V] (u : U) :
    isEmptyRightEquiv (V := V) (inl u) = u := rfl

@[simp, grind =] lemma isEmptyRightEquiv_symm_apply [IsEmpty V] (u : U) :
    (isEmptyRightEquiv (U := U) (V := V)).symm u = inl u := rfl

end Functoriality

/-! ### 4. Reduced Alternating-Word Normal Form and Van der Waerden Action -/

section AltWord

/-- A nonempty alternating word in `U ⊕ V`: a leading letter `head` followed by `tail` such
that consecutive elements lie in opposite summands. -/
@[ext]
structure AltWord (U : Type u) (V : Type v) where
  /-- The leading letter of the alternating word. -/
  head : U ⊕ V
  /-- The remaining letters of the alternating word. -/
  tail : List (U ⊕ V)
  /-- Adjacent letters belong to opposite summands of `U ⊕ V`. -/
  isAlt : (head :: tail).IsChain fun a b ↦ a.isLeft ≠ b.isLeft

namespace AltWord

private lemma getLastD_cons_indep {α : Type*} (a₁ a₂ b : α) (xs : List α) :
    (b :: xs).getLastD a₁ = (b :: xs).getLastD a₂ := by
  cases xs <;> simp [List.getLastD]

private lemma getLastD_cons_self {α : Type*} (a b : α) (xs : List α) :
    (b :: xs).getLastD a = xs.getLastD b := by
  cases xs <;> simp [List.getLastD]

section Core

variable {U : Type u} {V : Type v}

instance instDecidableEq [DecidableEq U] [DecidableEq V] : DecidableEq (AltWord U V) :=
  fun _ _ ↦ decidable_of_iff' _ AltWord.ext_iff

/-- The underlying nonempty list of letters of an alternating word. -/
@[expose] def toList (w : AltWord U V) : List (U ⊕ V) := w.head :: w.tail

lemma toList_def (w : AltWord U V) : w.toList = w.head :: w.tail := rfl

@[simp, grind .] lemma toList_ne_nil (w : AltWord U V) : w.toList ≠ [] :=
  List.cons_ne_nil w.head w.tail

lemma toList_injective : Function.Injective (@toList U V) := fun w₁ w₂ h ↦ by
  simp only [toList_def, List.cons.injEq] at h
  exact AltWord.ext h.1 h.2

/-- The length of an alternating word (always at least `1`). -/
@[expose] def length (w : AltWord U V) : ℕ := w.tail.length + 1

lemma length_def (w : AltWord U V) : w.length = w.tail.length + 1 := rfl

@[simp, grind =] lemma length_toList (w : AltWord U V) : w.toList.length = w.length := rfl

lemma length_pos (w : AltWord U V) : 0 < w.length := Nat.succ_pos _

/-- The last letter of an alternating word. -/
@[expose] def last (w : AltWord U V) : U ⊕ V := w.tail.getLastD w.head

lemma last_def (w : AltWord U V) : w.last = w.tail.getLastD w.head := rfl

/-- View an alternating word as a word in `FreeSemigroup (U ⊕ V)`. -/
@[expose] def toFreeSemigroup (w : AltWord U V) : FreeSemigroup (U ⊕ V) := ⟨w.head, w.tail⟩

lemma toFreeSemigroup_def (w : AltWord U V) : w.toFreeSemigroup = ⟨w.head, w.tail⟩ := rfl

lemma toFreeSemigroup_injective : Function.Injective (@toFreeSemigroup U V) :=
  fun _ _ h ↦ AltWord.ext (congrArg FreeSemigroup.head h) (congrArg FreeSemigroup.tail h)

/-- Single-letter alternating word. -/
@[expose] def single (x : U ⊕ V) : AltWord U V := ⟨x, [], List.isChain_singleton x⟩

/-- Single-letter alternating word from the left summand `U`. -/
@[expose] def singleLeft (u : U) : AltWord U V := single (.inl u)

/-- Single-letter alternating word from the right summand `V`. -/
@[expose] def singleRight (v : V) : AltWord U V := single (.inr v)

@[simp, grind =] lemma head_single (x : U ⊕ V) : (single x).head = x := rfl

@[simp, grind =] lemma tail_single (x : U ⊕ V) : (single x).tail = [] := rfl

@[simp, grind =] lemma length_single (x : U ⊕ V) : (single x).length = 1 := rfl

@[simp, grind =] lemma last_single (x : U ⊕ V) : (single x).last = x := rfl

@[simp, grind =] lemma length_singleLeft (u : U) : (singleLeft (V := V) u).length = 1 := rfl

@[simp, grind =] lemma length_singleRight (v : V) : (singleRight (U := U) v).length = 1 := rfl

lemma single_injective : Function.Injective (@single U V) :=
  fun _ _ h ↦ congrArg head h

lemma singleLeft_injective : Function.Injective (@singleLeft U V) :=
  fun _ _ h ↦ Sum.inl.inj (congrArg head h)

lemma singleRight_injective : Function.Injective (@singleRight U V) :=
  fun _ _ h ↦ Sum.inr.inj (congrArg head h)

/-- Prepend a letter `x : U ⊕ V` from the opposite summand onto an alternating word `w`. -/
@[expose] def cons (x : U ⊕ V) (w : AltWord U V) (hx : x.isLeft ≠ w.head.isLeft) :
    AltWord U V :=
  ⟨x, w.head :: w.tail, by exact List.isChain_cons_cons.mpr ⟨hx, w.isAlt⟩⟩

@[simp, grind =] lemma head_cons (x : U ⊕ V) (w : AltWord U V) (hx : x.isLeft ≠ w.head.isLeft) :
    (cons x w hx).head = x := rfl

@[simp, grind =] lemma tail_cons (x : U ⊕ V) (w : AltWord U V) (hx : x.isLeft ≠ w.head.isLeft) :
    (cons x w hx).tail = w.head :: w.tail := rfl

@[simp, grind =] lemma length_cons (x : U ⊕ V) (w : AltWord U V)
    (hx : x.isLeft ≠ w.head.isLeft) : (cons x w hx).length = w.length + 1 := rfl

@[simp, grind =] lemma last_cons (x : U ⊕ V) (w : AltWord U V) (hx : x.isLeft ≠ w.head.isLeft) :
    (cons x w hx).last = w.last :=
  getLastD_cons_self x w.head w.tail

/-- Structural induction on alternating words via `single` and `cons`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : AltWord U V → Prop} (w : AltWord U V)
    (single : ∀ x : U ⊕ V, C (single x))
    (cons : ∀ (x : U ⊕ V) (w : AltWord U V) (hx : x.isLeft ≠ w.head.isLeft),
      C w → C (cons x w hx)) : C w := by
  rcases w with ⟨hd, tl, h⟩
  induction tl generalizing hd with
  | nil => exact single hd
  | cons b bs ih =>
    rcases List.isChain_cons_cons.mp h with ⟨hb, hbs⟩
    exact cons hd ⟨b, bs, hbs⟩ hb (ih b hbs)

/-- Evaluate an alternating word in `FreeProduct U V`. -/
@[expose] def eval [Semigroup U] [Semigroup V] (w : AltWord U V) : FreeProduct U V :=
  FreeProduct.mk w.toFreeSemigroup

lemma eval_def [Semigroup U] [Semigroup V] (w : AltWord U V) :
    w.eval = FreeProduct.mk w.toFreeSemigroup := rfl

@[simp, grind =] lemma eval_single [Semigroup U] [Semigroup V] (x : U ⊕ V) :
    (single x).eval = FreeProduct.mk (FreeSemigroup.of x) := rfl

@[simp, grind =] lemma eval_singleLeft [Semigroup U] [Semigroup V] (u : U) :
    (singleLeft (V := V) u).eval = inl u := rfl

@[simp, grind =] lemma eval_singleRight [Semigroup U] [Semigroup V] (v : V) :
    (singleRight (U := U) v).eval = inr v := rfl

@[simp, grind =] lemma eval_cons [Semigroup U] [Semigroup V] (x : U ⊕ V) (w : AltWord U V)
    (hx : x.isLeft ≠ w.head.isLeft) :
    (cons x w hx).eval = FreeProduct.mk (FreeSemigroup.of x) * w.eval :=
  map_mul FreeProduct.mk (FreeSemigroup.of x) w.toFreeSemigroup

end Core

section Prepend

variable {U : Type u} {V : Type v}

private lemma isChain_inl_replace {u u' : U} {xs : List (U ⊕ V)}
    (h : (.inl u' :: xs : List (U ⊕ V)).IsChain fun a b ↦ a.isLeft ≠ b.isLeft) :
    (.inl u :: xs : List (U ⊕ V)).IsChain fun a b ↦ a.isLeft ≠ b.isLeft := by
  cases xs with
  | nil => exact List.isChain_singleton _
  | cons b ys =>
    rcases List.isChain_cons_cons.mp h with ⟨hb, hys⟩
    exact List.isChain_cons_cons.mpr ⟨hb, hys⟩

private lemma isChain_inr_replace {v v' : V} {xs : List (U ⊕ V)}
    (h : (.inr v' :: xs : List (U ⊕ V)).IsChain fun a b ↦ a.isLeft ≠ b.isLeft) :
    (.inr v :: xs : List (U ⊕ V)).IsChain fun a b ↦ a.isLeft ≠ b.isLeft := by
  cases xs with
  | nil => exact List.isChain_singleton _
  | cons b ys =>
    rcases List.isChain_cons_cons.mp h with ⟨hb, hys⟩
    exact List.isChain_cons_cons.mpr ⟨hb, hys⟩

/-- Left-prepend an element `u : U` onto an alternating word, multiplying into the leading letter
if it lies in `U` and pushing a new letter otherwise. -/
@[expose] def prependLeft [Semigroup U] (u : U) : AltWord U V → AltWord U V
  | ⟨.inl u', xs, h⟩ => ⟨.inl (u * u'), xs, by exact isChain_inl_replace h⟩
  | ⟨.inr v, xs, h⟩ =>
    ⟨.inl u, .inr v :: xs, by exact List.isChain_cons_cons.mpr ⟨by simp, h⟩⟩

/-- Left-prepend an element `v : V` onto an alternating word, multiplying into the leading letter
if it lies in `V` and pushing a new letter otherwise. -/
@[expose] def prependRight [Semigroup V] (v : V) : AltWord U V → AltWord U V
  | ⟨.inr v', xs, h⟩ => ⟨.inr (v * v'), xs, by exact isChain_inr_replace h⟩
  | ⟨.inl u, xs, h⟩ =>
    ⟨.inr v, .inl u :: xs, by exact List.isChain_cons_cons.mpr ⟨by simp, h⟩⟩

/-- Left-prepend a letter `x : U ⊕ V` onto an alternating word, merging when `x` and `w.head` lie
in the same summand. -/
@[expose] def prepend [Semigroup U] [Semigroup V] : U ⊕ V → AltWord U V → AltWord U V :=
  Sum.elim prependLeft prependRight

@[simp, grind =] lemma prepend_inl [Semigroup U] [Semigroup V] (u : U) (w : AltWord U V) :
    prepend (.inl u) w = prependLeft u w := rfl

@[simp, grind =] lemma prepend_inr [Semigroup U] [Semigroup V] (v : V) (w : AltWord U V) :
    prepend (.inr v) w = prependRight v w := rfl

@[simp] lemma prependLeft_prependLeft [Semigroup U] (u₁ u₂ : U) (w : AltWord U V) :
    prependLeft u₁ (prependLeft u₂ w) = prependLeft (u₁ * u₂) w := by
  rcases w with ⟨u' | v, xs, h⟩
  · simp [prependLeft, mul_assoc]
  · rfl

@[simp] lemma prependRight_prependRight [Semigroup V] (v₁ v₂ : V) (w : AltWord U V) :
    prependRight v₁ (prependRight v₂ w) = prependRight (v₁ * v₂) w := by
  rcases w with ⟨u | v', xs, h⟩
  · rfl
  · simp [prependRight, mul_assoc]

@[simp, grind =] lemma head_isLeft_prependLeft [Semigroup U] (u : U) (w : AltWord U V) :
    (prependLeft u w).head.isLeft = true := by
  rcases w with ⟨_ | _, _, _⟩ <;> rfl

@[simp, grind =] lemma head_isLeft_prependRight [Semigroup V] (v : V) (w : AltWord U V) :
    (prependRight v w).head.isLeft = false := by
  rcases w with ⟨_ | _, _, _⟩ <;> rfl

@[simp, grind =] lemma head_isLeft_prepend [Semigroup U] [Semigroup V]
    (x : U ⊕ V) (w : AltWord U V) : (prepend x w).head.isLeft = x.isLeft := by
  cases x <;> simp

@[simp, grind =] lemma last_isLeft_prependLeft [Semigroup U] (u : U) (w : AltWord U V) :
    (prependLeft u w).last.isLeft = w.last.isLeft := by
  rcases w with ⟨u' | v, xs, _⟩
  · cases xs with
    | nil => rfl
    | cons b ys =>
      dsimp only [prependLeft, last]
      rw [getLastD_cons_indep]
  · dsimp only [prependLeft, last]
    rw [getLastD_cons_self]

@[simp, grind =] lemma last_isLeft_prependRight [Semigroup V] (v : V) (w : AltWord U V) :
    (prependRight v w).last.isLeft = w.last.isLeft := by
  rcases w with ⟨u | v', xs, _⟩
  · dsimp only [prependRight, last]
    rw [getLastD_cons_self]
  · cases xs with
    | nil => rfl
    | cons b ys =>
      dsimp only [prependRight, last]
      rw [getLastD_cons_indep]

@[simp, grind =] lemma last_isLeft_prepend [Semigroup U] [Semigroup V]
    (x : U ⊕ V) (w : AltWord U V) : (prepend x w).last.isLeft = w.last.isLeft := by
  cases x <;> simp

lemma length_prependLeft_le [Semigroup U] (u : U) (w : AltWord U V) :
    (prependLeft u w).length ≤ w.length + 1 := by
  rcases w with ⟨_ | _, _, _⟩ <;> simp [prependLeft, length]

lemma length_prependRight_le [Semigroup V] (v : V) (w : AltWord U V) :
    (prependRight v w).length ≤ w.length + 1 := by
  rcases w with ⟨_ | _, _, _⟩ <;> simp [prependRight, length]

lemma prepend_cons [Semigroup U] [Semigroup V] (x : U ⊕ V) (w : AltWord U V)
    (hx : x.isLeft ≠ w.head.isLeft) : prepend x w = cons x w hx := by
  rcases w with ⟨hd, tl, _⟩
  cases x <;> cases hd
  · exact absurd rfl hx
  · rfl
  · rfl
  · exact absurd rfl hx

@[simp, grind =] lemma eval_prependLeft [Semigroup U] [Semigroup V] (u : U) (w : AltWord U V) :
    (prependLeft u w).eval = inl u * w.eval := by
  rcases w with ⟨u' | v, xs, _⟩
  · cases xs with
    | nil =>
      change FreeProduct.mk (FreeSemigroup.of (.inl (u * u'))) =
        inl u * FreeProduct.mk (FreeSemigroup.of (.inl u'))
      rw [mk_of_inl, mk_of_inl, map_mul]
    | cons b ys =>
      change FreeProduct.mk (FreeSemigroup.of (.inl (u * u')) * ⟨b, ys⟩) =
        inl u * FreeProduct.mk (FreeSemigroup.of (.inl u') * ⟨b, ys⟩)
      rw [map_mul, map_mul, mk_of_inl, mk_of_inl, ← mul_assoc, ← map_mul (inl (V := V))]
  · exact map_mul FreeProduct.mk (FreeSemigroup.of (.inl u)) ⟨.inr v, xs⟩

@[simp, grind =] lemma eval_prependRight [Semigroup U] [Semigroup V] (v : V) (w : AltWord U V) :
    (prependRight v w).eval = inr v * w.eval := by
  rcases w with ⟨u | v', xs, _⟩
  · exact map_mul FreeProduct.mk (FreeSemigroup.of (.inr v)) ⟨.inl u, xs⟩
  · cases xs with
    | nil =>
      change FreeProduct.mk (FreeSemigroup.of (.inr (v * v'))) =
        inr v * FreeProduct.mk (FreeSemigroup.of (.inr v'))
      rw [mk_of_inr, mk_of_inr, map_mul]
    | cons b ys =>
      change FreeProduct.mk (FreeSemigroup.of (.inr (v * v')) * ⟨b, ys⟩) =
        inr v * FreeProduct.mk (FreeSemigroup.of (.inr v') * ⟨b, ys⟩)
      rw [map_mul, map_mul, mk_of_inr, mk_of_inr, ← mul_assoc, ← map_mul (inr (U := U))]

@[simp, grind =] lemma eval_prepend [Semigroup U] [Semigroup V] (x : U ⊕ V) (w : AltWord U V) :
    (prepend x w).eval = FreeProduct.mk (FreeSemigroup.of x) * w.eval := by
  cases x <;> simp

end Prepend

end AltWord

section VanDerWaerden

variable {U : Type u} {V : Type v} [Semigroup U] [Semigroup V]

private def step (x : U ⊕ V) : Option (AltWord U V) → Option (AltWord U V)
  | none => some (AltWord.single x)
  | some w => some (AltWord.prepend x w)

private def stepLeftHom : U →ₙ* Function.End (Option (AltWord U V)) where
  toFun u := step (.inl u)
  map_mul' u₁ u₂ := by
    funext o
    cases o with
    | none => rfl
    | some w => exact congrArg some (AltWord.prependLeft_prependLeft u₁ u₂ w).symm

private def stepRightHom : V →ₙ* Function.End (Option (AltWord U V)) where
  toFun v := step (.inr v)
  map_mul' v₁ v₂ := by
    funext o
    cases o with
    | none => rfl
    | some w => exact congrArg some (AltWord.prependRight_prependRight v₁ v₂ w).symm

private def actHom : FreeProduct U V →ₙ* Function.End (Option (AltWord U V)) :=
  lift stepLeftHom stepRightHom

private lemma actHom_mk_of (x : U ⊕ V) :
    actHom (mk (FreeSemigroup.of x) : FreeProduct U V) = step x := by
  cases x <;> rfl

private lemma actHom_spec (q : FreeProduct U V) :
    (∃ w : AltWord U V, actHom q none = some w ∧ w.eval = q) ∧
    (∀ w₀ : AltWord U V, ∃ w : AltWord U V,
      actHom q (some w₀) = some w ∧ w.eval = q * w₀.eval) := by
  induction q using FreeProduct.inductionOn with
  | inl u => exact ⟨⟨AltWord.singleLeft u, rfl, rfl⟩,
      fun w₀ ↦ ⟨AltWord.prependLeft u w₀, rfl, AltWord.eval_prependLeft u w₀⟩⟩
  | inr v => exact ⟨⟨AltWord.singleRight v, rfl, rfl⟩,
      fun w₀ ↦ ⟨AltWord.prependRight v w₀, rfl, AltWord.eval_prependRight v w₀⟩⟩
  | mul x y ihx ihy =>
    constructor
    · obtain ⟨wy, hwy, hevy⟩ := ihy.1
      obtain ⟨wx, hwx, hevx⟩ := ihx.2 wy
      refine ⟨wx, ?_, ?_⟩
      · rw [map_mul]
        change actHom x (actHom y none) = some wx
        rw [hwy, hwx]
      · rw [hevx, hevy]
    · intro w₀
      obtain ⟨wy, hwy, hevy⟩ := ihy.2 w₀
      obtain ⟨wx, hwx, hevx⟩ := ihx.2 wy
      refine ⟨wx, ?_, ?_⟩
      · rw [map_mul]
        change actHom x (actHom y (some w₀)) = some wx
        rw [hwy, hwx]
      · rw [hevx, hevy, mul_assoc]

private lemma isSome_actHom_none (q : FreeProduct U V) : (actHom q none).isSome := by
  obtain ⟨w, hw, _⟩ := (actHom_spec q).1
  rw [hw]; rfl

private lemma actHom_eval_none (w : AltWord U V) : actHom w.eval none = some w := by
  induction w using AltWord.inductionOn with
  | single x =>
    rw [AltWord.eval_single, actHom_mk_of]
    rfl
  | cons x w hx ih =>
    rw [AltWord.eval_cons, map_mul]
    change actHom (mk (FreeSemigroup.of x)) (actHom w.eval none) = some (AltWord.cons x w hx)
    rw [ih, actHom_mk_of]
    exact congrArg some (AltWord.prepend_cons x w hx)

/-- The canonical bijection `FreeProduct U V ≃ AltWord U V` sending each element of the semigroup
free product to its unique reduced alternating-word normal form. -/
def altWordEquiv : FreeProduct U V ≃ AltWord U V where
  toFun q := (actHom q none).get (isSome_actHom_none q)
  invFun := AltWord.eval
  left_inv q := by
    obtain ⟨w, hw, hev⟩ := (actHom_spec q).1
    dsimp only
    have hget : (actHom q none).get (isSome_actHom_none q) = w := by simp [hw]
    rw [hget, hev]
  right_inv w := by
    have hnone : actHom w.eval none = some w := actHom_eval_none w
    dsimp only
    simp [hnone]

@[simp, grind =] lemma altWordEquiv_symm_apply (w : AltWord U V) :
    altWordEquiv.symm w = w.eval := by rfl

@[simp, grind =] lemma altWordEquiv_eval (w : AltWord U V) :
    altWordEquiv w.eval = w := altWordEquiv.right_inv w

@[simp, grind =] lemma eval_altWordEquiv (q : FreeProduct U V) :
    (altWordEquiv q).eval = q := altWordEquiv.left_inv q

@[simp, grind =] lemma altWordEquiv_inl (u : U) :
    altWordEquiv (inl u : FreeProduct U V) = AltWord.singleLeft u := by
  rw [← AltWord.eval_singleLeft, altWordEquiv_eval]

@[simp, grind =] lemma altWordEquiv_inr (v : V) :
    altWordEquiv (inr v : FreeProduct U V) = AltWord.singleRight v := by
  rw [← AltWord.eval_singleRight, altWordEquiv_eval]

/-- `AltWord.eval` is injective: distinct alternating words represent distinct elements of
`FreeProduct U V`. -/
theorem AltWord.eval_injective : Function.Injective (@AltWord.eval U V _ _) :=
  altWordEquiv.symm.injective

@[simp] lemma AltWord.eval_inj {w₁ w₂ : AltWord U V} : w₁.eval = w₂.eval ↔ w₁ = w₂ :=
  AltWord.eval_injective.eq_iff

@[simp, grind =] lemma altWordEquiv_inl_mul (u : U) (q : FreeProduct U V) :
    altWordEquiv (inl u * q) = AltWord.prependLeft u (altWordEquiv q) := by
  apply AltWord.eval_injective
  rw [eval_altWordEquiv, AltWord.eval_prependLeft, eval_altWordEquiv]

@[simp, grind =] lemma altWordEquiv_inr_mul (v : V) (q : FreeProduct U V) :
    altWordEquiv (inr v * q) = AltWord.prependRight v (altWordEquiv q) := by
  apply AltWord.eval_injective
  rw [eval_altWordEquiv, AltWord.eval_prependRight, eval_altWordEquiv]

@[simp, grind =] lemma altWordEquiv_mk_of (x : U ⊕ V) :
    altWordEquiv (mk (FreeSemigroup.of x) : FreeProduct U V) = AltWord.single x := by
  rw [← AltWord.eval_single, altWordEquiv_eval]

@[grind =] lemma altWordEquiv_mk_of_mul (x : U ⊕ V) (w : FreeSemigroup (U ⊕ V)) :
    altWordEquiv (mk (FreeSemigroup.of x * w) : FreeProduct U V) =
      AltWord.prepend x (altWordEquiv (mk w)) := by
  cases x with
  | inl u => rw [map_mul, mk_of_inl, altWordEquiv_inl_mul, AltWord.prepend_inl]
  | inr v => rw [map_mul, mk_of_inr, altWordEquiv_inr_mul, AltWord.prepend_inr]

/-- Every element of `FreeProduct U V` is uniquely represented by an alternating word. -/
theorem existsUnique_altWord_eq (q : FreeProduct U V) : ∃! w : AltWord U V, w.eval = q :=
  ⟨altWordEquiv q, eval_altWordEquiv q, fun _ hw ↦ AltWord.eval_injective (hw.trans
    (eval_altWordEquiv q).symm)⟩

end VanDerWaerden

namespace AltWord

section Mul

variable {U : Type u} {V : Type v} [Semigroup U] [Semigroup V]

private def mulAux : U ⊕ V → List (U ⊕ V) → AltWord U V → AltWord U V
  | hd, [], w₂ => prepend hd w₂
  | hd, b :: bs, w₂ => prepend hd (mulAux b bs w₂)

/-- Constructive multiplication of alternating words, merging at the concatenation boundary
whenever the adjacent letters belong to the same summand. -/
def mul (w₁ w₂ : AltWord U V) : AltWord U V :=
  mulAux w₁.head w₁.tail w₂

private lemma eval_mulAux (hd : U ⊕ V) (tl : List (U ⊕ V)) (w₂ : AltWord U V) :
    (mulAux hd tl w₂).eval = FreeProduct.mk ⟨hd, tl⟩ * w₂.eval := by
  induction tl generalizing hd with
  | nil => exact eval_prepend hd w₂
  | cons b bs ih =>
    change (prepend hd (mulAux b bs w₂)).eval =
      FreeProduct.mk (FreeSemigroup.of hd * ⟨b, bs⟩) * w₂.eval
    rw [eval_prepend, ih b, map_mul, mul_assoc]

lemma eval_mul (w₁ w₂ : AltWord U V) : (mul w₁ w₂).eval = w₁.eval * w₂.eval :=
  eval_mulAux w₁.head w₁.tail w₂

/-- Semigroup structure on `AltWord U V` given by `AltWord.mul`. -/
instance instSemigroup : Semigroup (AltWord U V) where
  mul := mul
  mul_assoc w₁ w₂ w₃ := by
    change mul (mul w₁ w₂) w₃ = mul w₁ (mul w₂ w₃)
    exact eval_injective (by simp only [eval_mul, mul_assoc])

lemma mul_def (w₁ w₂ : AltWord U V) : w₁ * w₂ = mul w₁ w₂ := by rfl

@[simp, grind =] lemma eval_mul_op (w₁ w₂ : AltWord U V) :
    (w₁ * w₂).eval = w₁.eval * w₂.eval :=
  eval_mul w₁ w₂

private lemma head_isLeft_mulAux (hd : U ⊕ V) (tl : List (U ⊕ V)) (w₂ : AltWord U V) :
    (mulAux hd tl w₂).head.isLeft = hd.isLeft := by
  cases tl with
  | nil => exact head_isLeft_prepend hd w₂
  | cons _ _ => exact head_isLeft_prepend hd _

private lemma last_isLeft_mulAux (hd : U ⊕ V) (tl : List (U ⊕ V)) (w₂ : AltWord U V) :
    (mulAux hd tl w₂).last.isLeft = w₂.last.isLeft := by
  induction tl generalizing hd with
  | nil => exact last_isLeft_prepend hd w₂
  | cons b bs ih => exact (last_isLeft_prepend hd _).trans (ih b)

@[simp, grind =] lemma head_isLeft_mul (w₁ w₂ : AltWord U V) :
    (w₁ * w₂).head.isLeft = w₁.head.isLeft :=
  head_isLeft_mulAux w₁.head w₁.tail w₂

@[simp, grind =] lemma last_isLeft_mul (w₁ w₂ : AltWord U V) :
    (w₁ * w₂).last.isLeft = w₂.last.isLeft :=
  last_isLeft_mulAux w₁.head w₁.tail w₂

private lemma length_mulAux_le (hd : U ⊕ V) (tl : List (U ⊕ V)) (w₂ : AltWord U V) :
    (mulAux hd tl w₂).length ≤ tl.length + 1 + w₂.length := by
  induction tl generalizing hd with
  | nil =>
    cases hd with
    | inl u => simpa [mulAux, Nat.add_comm] using length_prependLeft_le u w₂
    | inr v => simpa [mulAux, Nat.add_comm] using length_prependRight_le v w₂
  | cons b bs ih =>
    have hstep : (prepend hd (mulAux b bs w₂)).length ≤ (mulAux b bs w₂).length + 1 := by
      cases hd with
      | inl u => exact length_prependLeft_le u _
      | inr v => exact length_prependRight_le v _
    have hih := ih b
    simp only [mulAux, List.length_cons] at *
    omega

lemma length_mul_le (w₁ w₂ : AltWord U V) :
    (w₁ * w₂).length ≤ w₁.length + w₂.length :=
  length_mulAux_le w₁.head w₁.tail w₂

end Mul

end AltWord

end AltWord

section IsomorphismAndConsequences

variable {U : Type u} {V : Type v} [Semigroup U] [Semigroup V]

/-- Multiplicative isomorphism `FreeProduct U V ≃* AltWord U V` onto the semigroup of reduced
alternating words. -/
def altWordMulEquiv : FreeProduct U V ≃* AltWord U V where
  toEquiv := altWordEquiv
  map_mul' q₁ q₂ := AltWord.eval_injective (by simp)

lemma coe_altWordMulEquiv :
    (altWordMulEquiv : FreeProduct U V → AltWord U V) = altWordEquiv := by rfl

lemma altWordMulEquiv_apply (q : FreeProduct U V) :
    altWordMulEquiv q = altWordEquiv q := by rfl

@[simp, grind =] lemma altWordMulEquiv_symm_apply (w : AltWord U V) :
    (altWordMulEquiv : FreeProduct U V ≃* AltWord U V).symm w = w.eval := by rfl

/-- Decidable equality on `FreeProduct U V` inherited from reduced alternating words whenever `U`
and `V` have decidable equality. -/
instance instDecidableEq [DecidableEq U] [DecidableEq V] : DecidableEq (FreeProduct U V) :=
  altWordEquiv.decidableEq

/-- The left embedding `inl : U →ₙ* FreeProduct U V` is injective. -/
theorem inl_injective : Function.Injective (inl : U → FreeProduct U V) := fun u₁ u₂ h ↦
  AltWord.singleLeft_injective (by simpa using congrArg altWordEquiv h)

/-- The right embedding `inr : V →ₙ* FreeProduct U V` is injective. -/
theorem inr_injective : Function.Injective (inr : V → FreeProduct U V) := fun v₁ v₂ h ↦
  AltWord.singleRight_injective (by simpa using congrArg altWordEquiv h)

/-- Two elements of `U` have equal images under `inl` iff they are equal. -/
@[simp] theorem inl_inj {u₁ u₂ : U} : (inl u₁ : FreeProduct U V) = inl u₂ ↔ u₁ = u₂ :=
  inl_injective.eq_iff

/-- Two elements of `V` have equal images under `inr` iff they are equal. -/
@[simp] theorem inr_inj {v₁ v₂ : V} : (inr v₁ : FreeProduct U V) = inr v₂ ↔ v₁ = v₂ :=
  inr_injective.eq_iff

/-- Images of `inl` and `inr` are always distinct in `FreeProduct U V`. -/
theorem inl_ne_inr (u : U) (v : V) : (inl u : FreeProduct U V) ≠ inr v := fun h ↦ by
  have hw := congrArg altWordEquiv h
  simp only [altWordEquiv_inl, altWordEquiv_inr] at hw
  exact absurd (congrArg AltWord.head hw) (by simp [AltWord.singleLeft, AltWord.singleRight])

/-- Images of `inr` and `inl` are always distinct in `FreeProduct U V`. -/
theorem inr_ne_inl (v : V) (u : U) : (inr v : FreeProduct U V) ≠ inl u :=
  (inl_ne_inr u v).symm

/-- The ranges of `inl` and `inr` in `FreeProduct U V` are disjoint sets. -/
theorem disjoint_range_inl_inr :
    Disjoint (Set.range (inl : U → FreeProduct U V)) (Set.range (inr : V → FreeProduct U V)) :=
  Set.disjoint_iff.mpr fun _ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ inl_ne_inr u v (hu.trans hv.symm)

/-- Alternating products `inl u₁ * inr v₁` and `inr v₂ * inl u₂` are never equal. -/
theorem inl_mul_inr_ne_inr_mul_inl (u₁ u₂ : U) (v₁ v₂ : V) :
    inl u₁ * inr v₁ ≠ inr v₂ * inl u₂ := fun h ↦ by
  have hw := congrArg (fun q ↦ (altWordEquiv q).head.isLeft) h
  simp at hw

/-- Equality of length-2 alternating products `inl u₁ * inr v₁ = inl u₂ * inr v₂`. -/
@[simp] theorem inl_mul_inr_inj {u₁ u₂ : U} {v₁ v₂ : V} :
    inl u₁ * inr v₁ = inl u₂ * inr v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have hw := congrArg altWordEquiv h
    simp only [altWordEquiv_inl_mul, altWordEquiv_inr, AltWord.prependLeft,
      AltWord.singleRight, AltWord.single, AltWord.ext_iff, Sum.inl.injEq, List.cons.injEq,
      Sum.inr.injEq, and_true] at hw
    exact hw
  · rintro ⟨rfl, rfl⟩; rfl

/-- The reduced alternating-word length of an element of `FreeProduct U V`. -/
def wordLength (q : FreeProduct U V) : ℕ := (altWordEquiv q).length

lemma wordLength_def (q : FreeProduct U V) : wordLength q = (altWordEquiv q).length := by rfl

lemma wordLength_pos (q : FreeProduct U V) : 0 < wordLength q :=
  (altWordEquiv q).length_pos

@[simp, grind =] lemma wordLength_inl (u : U) : wordLength (inl u : FreeProduct U V) = 1 := by
  simp [wordLength_def]

@[simp, grind =] lemma wordLength_inr (v : V) : wordLength (inr v : FreeProduct U V) = 1 := by
  simp [wordLength_def]

@[simp, grind =] lemma wordLength_eval (w : AltWord U V) : wordLength w.eval = w.length := by
  rw [wordLength_def, altWordEquiv_eval]

lemma wordLength_mul_le (q₁ q₂ : FreeProduct U V) :
    wordLength (q₁ * q₂) ≤ wordLength q₁ + wordLength q₂ := by
  simpa [wordLength_def, ← coe_altWordMulEquiv, map_mul] using
    AltWord.length_mul_le (altWordMulEquiv q₁) (altWordMulEquiv q₂)

/-- An element of `FreeProduct U V` has alternating length `1` iff it lies in the image of `inl`
or `inr`. -/
theorem wordLength_eq_one_iff (q : FreeProduct U V) :
    wordLength q = 1 ↔ (∃ u : U, q = inl u) ∨ (∃ v : V, q = inr v) := by
  constructor
  · intro hlen
    have hlen' : (altWordEquiv q).tail.length + 1 = 1 := hlen
    have htail : (altWordEquiv q).tail = [] :=
      List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen')
    have hq : q = AltWord.eval ⟨(altWordEquiv q).head, [], List.isChain_singleton _⟩ := by
      calc q = (altWordEquiv q).eval := (eval_altWordEquiv q).symm
        _ = AltWord.eval ⟨(altWordEquiv q).head, [], List.isChain_singleton _⟩ := by
          congr 1; exact AltWord.ext rfl htail
    rcases hhd : (altWordEquiv q).head with u | v
    · have hq' : q = FreeProduct.mk (FreeSemigroup.of (.inl u)) := by
        rw [hq]; simp only [hhd]; rfl
      exact Or.inl ⟨u, hq'.trans (mk_of_inl u)⟩
    · have hq' : q = FreeProduct.mk (FreeSemigroup.of (.inr v)) := by
        rw [hq]; simp only [hhd]; rfl
      exact Or.inr ⟨v, hq'.trans (mk_of_inr v)⟩
  · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩) <;> simp

/-- Even when `M` and `N` are monoids, their identity elements remain distinct in the semigroup
free product `FreeProduct M N`. -/
theorem inl_one_ne_inr_one (M : Type u) (N : Type v) [Monoid M] [Monoid N] :
    (inl (1 : M) : FreeProduct M N) ≠ inr (1 : N) :=
  inl_ne_inr 1 1

/-- Whenever `U` and `V` are both nonempty, `FreeProduct U V` has no left identity element. -/
theorem not_exists_left_identity [Nonempty U] [Nonempty V] :
    ¬ ∃ e : FreeProduct U V, ∀ x, e * x = x := by
  rintro ⟨e, he⟩
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 : (altWordEquiv e).head.isLeft = true := by
    have h := congrArg (fun q ↦ (altWordEquiv q).head.isLeft) (he (inl u₀))
    rw [← altWordMulEquiv_apply, map_mul, AltWord.head_isLeft_mul, altWordMulEquiv_apply,
      altWordEquiv_inl] at h
    exact h
  have h2 : (altWordEquiv e).head.isLeft = false := by
    have h := congrArg (fun q ↦ (altWordEquiv q).head.isLeft) (he (inr v₀))
    rw [← altWordMulEquiv_apply, map_mul, AltWord.head_isLeft_mul, altWordMulEquiv_apply,
      altWordEquiv_inr] at h
    exact h
  exact Bool.noConfusion (h1.symm.trans h2)

/-- Whenever `U` and `V` are both nonempty, `FreeProduct U V` has no right identity element. -/
theorem not_exists_right_identity [Nonempty U] [Nonempty V] :
    ¬ ∃ e : FreeProduct U V, ∀ x, x * e = x := by
  rintro ⟨e, he⟩
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 : (altWordEquiv e).last.isLeft = true := by
    have h := congrArg (fun q ↦ (altWordEquiv q).last.isLeft) (he (inl u₀))
    rw [← altWordMulEquiv_apply, map_mul, AltWord.last_isLeft_mul, altWordMulEquiv_apply,
      altWordEquiv_inl] at h
    exact h
  have h2 : (altWordEquiv e).last.isLeft = false := by
    have h := congrArg (fun q ↦ (altWordEquiv q).last.isLeft) (he (inr v₀))
    rw [← altWordMulEquiv_apply, map_mul, AltWord.last_isLeft_mul, altWordMulEquiv_apply,
      altWordEquiv_inr] at h
    exact h
  exact Bool.noConfusion (h1.symm.trans h2)

end IsomorphismAndConsequences

/-! ### 5. Non-Vacuity and Separating Witnesses -/

section Witnesses

/-- Non-vacuity witness on infinite monoids `Multiplicative ℕ` and `Multiplicative ℤ`: the
semigroup free product is nontrivial, embeds both factors injectively with distinct identities
`1_ℕ ≠ 1_ℤ`, separates non-commuting alternating words, and possesses no left or right identity. -/
private theorem multiplicative_nat_int_witness :
    Nontrivial (FreeProduct (Multiplicative ℕ) (Multiplicative ℤ)) ∧
    Function.Injective
      (inl : Multiplicative ℕ → FreeProduct (Multiplicative ℕ) (Multiplicative ℤ)) ∧
    Function.Injective
      (inr : Multiplicative ℤ → FreeProduct (Multiplicative ℕ) (Multiplicative ℤ)) ∧
    (inl (1 : Multiplicative ℕ) : FreeProduct (Multiplicative ℕ) (Multiplicative ℤ)) ≠ inr 1 ∧
    inl (Multiplicative.ofAdd (1 : ℕ)) * inr (Multiplicative.ofAdd (-1 : ℤ)) ≠
      inr (Multiplicative.ofAdd (-1 : ℤ)) * inl (Multiplicative.ofAdd (1 : ℕ)) ∧
    (¬ ∃ e : FreeProduct (Multiplicative ℕ) (Multiplicative ℤ), ∀ x, e * x = x) ∧
    (¬ ∃ e : FreeProduct (Multiplicative ℕ) (Multiplicative ℤ), ∀ x, x * e = x) :=
  ⟨⟨⟨inl 1, inr 1, inl_one_ne_inr_one _ _⟩⟩,
    inl_injective,
    inr_injective,
    inl_one_ne_inr_one _ _,
    inl_mul_inr_ne_inr_mul_inl _ _ _ _,
    not_exists_left_identity,
    not_exists_right_identity⟩

/-- Witness on pure semigroups without identity (`FreeSemigroup Unit` and `FreeSemigroup Bool`):
computes the alternating word length of a length-4 alternating product and confirms nontriviality
and injectivity of `inl` and `inr`. -/
private theorem freeSemigroup_unit_bool_witness :
    Nontrivial (FreeProduct (FreeSemigroup Unit) (FreeSemigroup Bool)) ∧
    Function.Injective
      (inl : FreeSemigroup Unit → FreeProduct (FreeSemigroup Unit) (FreeSemigroup Bool)) ∧
    Function.Injective
      (inr : FreeSemigroup Bool → FreeProduct (FreeSemigroup Unit) (FreeSemigroup Bool)) ∧
    wordLength ((inl (FreeSemigroup.of ()) * inr (FreeSemigroup.of true)) *
      (inl (FreeSemigroup.of ()) * inr (FreeSemigroup.of false))) = 4 := by
  refine ⟨⟨⟨inl (.of ()), inr (.of true), inl_ne_inr _ _⟩⟩, inl_injective, inr_injective, ?_⟩
  have heq :
      (inl (FreeSemigroup.of ()) * inr (FreeSemigroup.of true)) *
        (inl (FreeSemigroup.of ()) * inr (FreeSemigroup.of false)) =
      AltWord.eval
        ⟨.inl (.of ()), [.inr (.of true), .inl (.of ()), .inr (.of false)], by decide⟩ := by
    simp only [← mk_of_inl, ← mk_of_inr, ← map_mul, AltWord.eval_def, AltWord.toFreeSemigroup_def]
    rfl
  rw [heq, wordLength_eval]
  rfl

/-- Collapse witness on an empty left factor: `FreeProduct Empty (Multiplicative ℕ)` is
isomorphic to `Multiplicative ℕ`, and `FreeProduct Empty Empty` is empty. -/
private theorem empty_factor_witness :
    ∃ inst : Semigroup Empty,
      Nonempty (@FreeProduct Empty (Multiplicative ℕ) inst _ ≃* Multiplicative ℕ) ∧
      IsEmpty (@FreeProduct Empty Empty inst inst) :=
  let inst : Semigroup Empty := { mul := isEmptyElim, mul_assoc := fun x ↦ isEmptyElim x }
  ⟨inst, ⟨@isEmptyLeftEquiv Empty (Multiplicative ℕ) inst _ _⟩,
    @instIsEmpty Empty Empty inst inst _ _⟩

end Witnesses

end FreeProduct

end Semigroup

end PaperLib
