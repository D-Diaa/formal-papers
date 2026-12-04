module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Max
public import PaperLib.Order.Pseudocomplemented.Basic

/-!
# Preordered $\omega$-Complete Pseudocomplemented Semilattices

This module formalizes preordered meet-semilattices, $\omega$-complete pseudocomplemented
semilattices (where binary meets, countable infima, and pseudocomplements are specified up to
antisymmetrization equivalence `AntisymmRel (· ≤ ·)`), their homomorphisms and equivalences,
the induced `ComplPseudocomplementedLattice` structure on the poset quotient
`Antisymmetrization M (· ≤ ·)`, product constructions, and canonical embeddings from complete
Heyting algebras (`Order.Frame`) and complete Boolean algebras.

## Main declarations

- `Order.PreorderSemilatticeInf`: preordered sets with binary meets satisfying
  `x ≤ a ⊓ b ↔ x ≤ a ∧ x ≤ b`.
- `Order.OmegaPseudocomplementedSemilattice`: preordered meet-semilattices equipped with
  pseudocomplement `ᶜ` (`x ≤ aᶜ ↔ IsBot (a ⊓ x)`) and countable infima `Order.omegaInf`.
- `Order.OmegaSemilatticeHom`, `Order.OmegaSemilatticeIso`: homomorphisms preserving equivalence,
  binary meets, pseudocomplements, and countable infima, together with induced monotonicity and
  isomorphisms up to `AntisymmRel (· ≤ ·)`.
- `Order.OmegaPseudocomplementedSemilattice.quotientSemilatticeInf`,
  `Order.OmegaPseudocomplementedSemilattice.quotientComplPseudocomplementedLattice`,
  `Order.OmegaSemilatticeIso.toAntisymmetrizationOrderIso`: poset-quotient bridge to
  `Antisymmetrization M (· ≤ ·)` and `ComplPseudocomplementedLattice`.
- `CompleteBooleanAlgebra.toOmegaPseudocomplementedSemilattice`,
  `Order.Frame.toOmegaPseudocomplementedSemilattice`,
  `Prod.omegaPseudocomplementedSemilattice`: canonical structures on complete Boolean algebras,
  frames, and direct products.
-/

public section

open PaperLib

universe u v w

namespace Order

/-! ### Preordered Meet-Semilattices and $\omega$-Complete Pseudocomplemented Semilattices -/

/-- A preordered meet-semilattice is a preordered type `(M, ≤)` equipped with a binary meet
operation `⊓` satisfying `x ≤ a ⊓ b ↔ x ≤ a ∧ x ≤ b`. Unlike `SemilatticeInf`, antisymmetry of
`≤` is not assumed, so meets are unique up to `AntisymmRel (· ≤ ·)`. -/
class PreorderSemilatticeInf (M : Type u) extends Preorder M, Min M where
  /-- Universal property of binary meets in a preorder. -/
  le_min_iff (x a b : M) : x ≤ a ⊓ b ↔ x ≤ a ∧ x ≤ b

attribute [simp] PreorderSemilatticeInf.le_min_iff

section PreorderSemilatticeInf

variable {M : Type u} [PreorderSemilatticeInf M]

theorem PreorderSemilatticeInf.le_min_iff' (x a b : M) :
    x ≤ a ⊓ b ↔ x ≤ a ∧ x ≤ b :=
  PreorderSemilatticeInf.le_min_iff x a b

theorem PreorderSemilatticeInf.min_le_left (a b : M) : a ⊓ b ≤ a :=
  ((PreorderSemilatticeInf.le_min_iff (a ⊓ b) a b).mp le_rfl).1

theorem PreorderSemilatticeInf.min_le_right (a b : M) : a ⊓ b ≤ b :=
  ((PreorderSemilatticeInf.le_min_iff (a ⊓ b) a b).mp le_rfl).2

theorem PreorderSemilatticeInf.le_min {x a b : M} (h₁ : x ≤ a) (h₂ : x ≤ b) : x ≤ a ⊓ b :=
  (PreorderSemilatticeInf.le_min_iff x a b).mpr ⟨h₁, h₂⟩

theorem PreorderSemilatticeInf.min_le_min {a₁ a₂ b₁ b₂ : M}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ ⊓ b₁ ≤ a₂ ⊓ b₂ :=
  PreorderSemilatticeInf.le_min
    ((PreorderSemilatticeInf.min_le_left a₁ b₁).trans ha)
    ((PreorderSemilatticeInf.min_le_right a₁ b₁).trans hb)

theorem PreorderSemilatticeInf.min_comm_antisymm (a b : M) :
    AntisymmRel (· ≤ ·) (a ⊓ b) (b ⊓ a) :=
  ⟨PreorderSemilatticeInf.le_min
      (PreorderSemilatticeInf.min_le_right a b)
      (PreorderSemilatticeInf.min_le_left a b),
   PreorderSemilatticeInf.le_min
      (PreorderSemilatticeInf.min_le_right b a)
      (PreorderSemilatticeInf.min_le_left b a)⟩

theorem PreorderSemilatticeInf.min_assoc_antisymm (a b c : M) :
    AntisymmRel (· ≤ ·) ((a ⊓ b) ⊓ c) (a ⊓ (b ⊓ c)) :=
  ⟨PreorderSemilatticeInf.le_min
      ((PreorderSemilatticeInf.min_le_left (a ⊓ b) c).trans
        (PreorderSemilatticeInf.min_le_left a b))
      (PreorderSemilatticeInf.le_min
        ((PreorderSemilatticeInf.min_le_left (a ⊓ b) c).trans
          (PreorderSemilatticeInf.min_le_right a b))
        (PreorderSemilatticeInf.min_le_right (a ⊓ b) c)),
   PreorderSemilatticeInf.le_min
      (PreorderSemilatticeInf.le_min
        (PreorderSemilatticeInf.min_le_left a (b ⊓ c))
        ((PreorderSemilatticeInf.min_le_right a (b ⊓ c)).trans
          (PreorderSemilatticeInf.min_le_left b c)))
      ((PreorderSemilatticeInf.min_le_right a (b ⊓ c)).trans
        (PreorderSemilatticeInf.min_le_right b c))⟩

theorem PreorderSemilatticeInf.min_idem_antisymm (a : M) :
    AntisymmRel (· ≤ ·) (a ⊓ a) a :=
  ⟨PreorderSemilatticeInf.min_le_left a a, PreorderSemilatticeInf.le_min le_rfl le_rfl⟩

theorem PreorderSemilatticeInf.min_congr {a₁ a₂ b₁ b₂ : M}
    (ha : AntisymmRel (· ≤ ·) a₁ a₂) (hb : AntisymmRel (· ≤ ·) b₁ b₂) :
    AntisymmRel (· ≤ ·) (a₁ ⊓ b₁) (a₂ ⊓ b₂) :=
  ⟨PreorderSemilatticeInf.min_le_min ha.1 hb.1, PreorderSemilatticeInf.min_le_min ha.2 hb.2⟩

theorem PreorderSemilatticeInf.le_iff_min_antisymm {a b : M} :
    a ≤ b ↔ AntisymmRel (· ≤ ·) a (a ⊓ b) :=
  ⟨fun h ↦ ⟨PreorderSemilatticeInf.le_min le_rfl h, PreorderSemilatticeInf.min_le_left a b⟩,
   fun h ↦ h.1.trans (PreorderSemilatticeInf.min_le_right a b)⟩

end PreorderSemilatticeInf

/-- A preordered $\omega$-complete pseudocomplemented semilattice is a preordered meet-semilattice
equipped with a pseudocomplement operation `ᶜ` satisfying `x ≤ aᶜ ↔ IsBot (a ⊓ x)` and a
countable infimum operation `omegaInf` satisfying `x ≤ omegaInf f ↔ ∀ n, x ≤ f n`. -/
class OmegaPseudocomplementedSemilattice (M : Type u) extends
    PreorderSemilatticeInf M, Compl M where
  /-- Countable infimum of a sequence `ℕ → M`. -/
  omegaInf : (ℕ → M) → M
  /-- Defining adjunction for the pseudocomplement on a preordered semilattice. -/
  le_compl_iff (a x : M) : x ≤ aᶜ ↔ IsBot (a ⊓ x)
  /-- Universal property of countable infima. -/
  le_omegaInf_iff (f : ℕ → M) (x : M) : x ≤ omegaInf f ↔ ∀ n : ℕ, x ≤ f n

/-- Shorthand for countable infimum inside `OmegaPseudocomplementedSemilattice`. -/
abbrev omegaInf {M : Type u} [OmegaPseudocomplementedSemilattice M] (f : ℕ → M) : M :=
  OmegaPseudocomplementedSemilattice.omegaInf f

section OmegaPseudocomplementedSemilattice

variable {M : Type u} [OmegaPseudocomplementedSemilattice M]

theorem OmegaPseudocomplementedSemilattice.omegaInf_le (f : ℕ → M) (n : ℕ) :
    omegaInf f ≤ f n :=
  (OmegaPseudocomplementedSemilattice.le_omegaInf_iff f (omegaInf f)).mp le_rfl n

theorem OmegaPseudocomplementedSemilattice.le_omegaInf {f : ℕ → M} {x : M}
    (h : ∀ n : ℕ, x ≤ f n) : x ≤ omegaInf f :=
  (OmegaPseudocomplementedSemilattice.le_omegaInf_iff f x).mpr h

theorem OmegaPseudocomplementedSemilattice.omegaInf_congr {f g : ℕ → M}
    (h : ∀ n : ℕ, AntisymmRel (· ≤ ·) (f n) (g n)) :
    AntisymmRel (· ≤ ·) (omegaInf f) (omegaInf g) :=
  ⟨OmegaPseudocomplementedSemilattice.le_omegaInf fun n ↦
      (OmegaPseudocomplementedSemilattice.omegaInf_le f n).trans (h n).1,
   OmegaPseudocomplementedSemilattice.le_omegaInf fun n ↦
      (OmegaPseudocomplementedSemilattice.omegaInf_le g n).trans (h n).2⟩

theorem OmegaPseudocomplementedSemilattice.inf_compl_isBot (a : M) : IsBot (a ⊓ aᶜ) :=
  (OmegaPseudocomplementedSemilattice.le_compl_iff a aᶜ).mp le_rfl

theorem OmegaPseudocomplementedSemilattice.compl_inf_isBot (a : M) : IsBot (aᶜ ⊓ a) :=
  fun y ↦ (PreorderSemilatticeInf.min_comm_antisymm aᶜ a).1.trans
    (OmegaPseudocomplementedSemilattice.inf_compl_isBot a y)

theorem OmegaPseudocomplementedSemilattice.compl_anti {a b : M} (h : a ≤ b) : bᶜ ≤ aᶜ := by
  rw [OmegaPseudocomplementedSemilattice.le_compl_iff]
  intro y
  exact (PreorderSemilatticeInf.min_le_min h le_rfl).trans
    (OmegaPseudocomplementedSemilattice.inf_compl_isBot b y)

theorem OmegaPseudocomplementedSemilattice.compl_congr {a b : M}
    (h : AntisymmRel (· ≤ ·) a b) : AntisymmRel (· ≤ ·) aᶜ bᶜ :=
  ⟨OmegaPseudocomplementedSemilattice.compl_anti h.2,
   OmegaPseudocomplementedSemilattice.compl_anti h.1⟩

theorem OmegaPseudocomplementedSemilattice.le_compl_compl (a : M) : a ≤ aᶜᶜ := by
  rw [OmegaPseudocomplementedSemilattice.le_compl_iff]
  exact OmegaPseudocomplementedSemilattice.compl_inf_isBot a

theorem OmegaPseudocomplementedSemilattice.compl_compl_compl_antisymm (a : M) :
    AntisymmRel (· ≤ ·) aᶜᶜᶜ aᶜ :=
  ⟨OmegaPseudocomplementedSemilattice.compl_anti
      (OmegaPseudocomplementedSemilattice.le_compl_compl a),
   OmegaPseudocomplementedSemilattice.le_compl_compl aᶜ⟩

theorem OmegaPseudocomplementedSemilattice.top_of_bot {b : M} (hb : IsBot b) : IsTop bᶜ :=
  fun x ↦ (OmegaPseudocomplementedSemilattice.le_compl_iff b x).mpr fun y ↦
    (PreorderSemilatticeInf.min_le_left b x).trans (hb y)

end OmegaPseudocomplementedSemilattice

/-! ### Homomorphisms and Isomorphisms -/

/-- A homomorphism of preordered $\omega$-complete pseudocomplemented semilattices is a map
respecting `AntisymmRel (· ≤ ·)` and preserving binary meets, pseudocomplements, and countable
infima up to `AntisymmRel (· ≤ ·)`. -/
structure OmegaSemilatticeHom (M : Type u) (N : Type v)
    [OmegaPseudocomplementedSemilattice M] [OmegaPseudocomplementedSemilattice N] where
  /-- Underlying function `M → N`. -/
  toFun : M → N
  /-- Preservation of `AntisymmRel (· ≤ ·)`. -/
  map_equiv' : ∀ {a b : M}, AntisymmRel (· ≤ ·) a b → AntisymmRel (· ≤ ·) (toFun a) (toFun b)
  /-- Preservation of binary meets up to `AntisymmRel (· ≤ ·)`. -/
  map_inf' : ∀ a b : M, AntisymmRel (· ≤ ·) (toFun (a ⊓ b)) (toFun a ⊓ toFun b)
  /-- Preservation of pseudocomplements up to `AntisymmRel (· ≤ ·)`. -/
  map_compl' : ∀ a : M, AntisymmRel (· ≤ ·) (toFun aᶜ) (toFun a)ᶜ
  /-- Preservation of countable infima up to `AntisymmRel (· ≤ ·)`. -/
  map_omegaInf' : ∀ f : ℕ → M,
    AntisymmRel (· ≤ ·) (toFun (omegaInf f)) (omegaInf fun n ↦ toFun (f n))

/-- Identity homomorphism on an `OmegaPseudocomplementedSemilattice`. -/
@[expose]
def OmegaSemilatticeHom.id (M : Type u) [OmegaPseudocomplementedSemilattice M] :
    OmegaSemilatticeHom M M where
  toFun a := a
  map_equiv' h := h
  map_inf' _ _ := AntisymmRel.rfl
  map_compl' _ := AntisymmRel.rfl
  map_omegaInf' _ := AntisymmRel.rfl

section OmegaSemilatticeHom

variable {M : Type u} {N : Type v} {K : Type w}
  [OmegaPseudocomplementedSemilattice M] [OmegaPseudocomplementedSemilattice N]
  [OmegaPseudocomplementedSemilattice K]

instance OmegaSemilatticeHom.instFunLike : FunLike (OmegaSemilatticeHom M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem OmegaSemilatticeHom.coe_mk (toFun : M → N) (h₁ h₂ h₃ h₄) :
    ((⟨toFun, h₁, h₂, h₃, h₄⟩ : OmegaSemilatticeHom M N) : M → N) = toFun :=
  rfl

theorem OmegaSemilatticeHom.map_equiv (φ : OmegaSemilatticeHom M N) {a b : M}
    (h : AntisymmRel (· ≤ ·) a b) : AntisymmRel (· ≤ ·) (φ a) (φ b) :=
  φ.map_equiv' h

theorem OmegaSemilatticeHom.map_inf (φ : OmegaSemilatticeHom M N) (a b : M) :
    AntisymmRel (· ≤ ·) (φ (a ⊓ b)) (φ a ⊓ φ b) :=
  φ.map_inf' a b

theorem OmegaSemilatticeHom.map_compl (φ : OmegaSemilatticeHom M N) (a : M) :
    AntisymmRel (· ≤ ·) (φ aᶜ) (φ a)ᶜ :=
  φ.map_compl' a

theorem OmegaSemilatticeHom.map_omegaInf (φ : OmegaSemilatticeHom M N) (f : ℕ → M) :
    AntisymmRel (· ≤ ·) (φ (omegaInf f)) (omegaInf fun n ↦ φ (f n)) :=
  φ.map_omegaInf' f

/-- Every `OmegaSemilatticeHom` is monotone with respect to the underlying preorders. -/
theorem OmegaSemilatticeHom.map_mono (φ : OmegaSemilatticeHom M N) : Monotone φ := by
  intro a b hab
  have h1 : AntisymmRel (· ≤ ·) a (a ⊓ b) :=
    PreorderSemilatticeInf.le_iff_min_antisymm.mp hab
  have h2 : AntisymmRel (· ≤ ·) (φ a) (φ a ⊓ φ b) :=
    (φ.map_equiv h1).trans (φ.map_inf a b)
  exact PreorderSemilatticeInf.le_iff_min_antisymm.mpr h2

@[simp]
theorem OmegaSemilatticeHom.id_apply (a : M) : OmegaSemilatticeHom.id M a = a :=
  rfl

/-- Composition of two `OmegaSemilatticeHom` maps. -/
@[expose]
def OmegaSemilatticeHom.comp (ψ : OmegaSemilatticeHom N K) (φ : OmegaSemilatticeHom M N) :
    OmegaSemilatticeHom M K where
  toFun a := ψ (φ a)
  map_equiv' h := ψ.map_equiv (φ.map_equiv h)
  map_inf' a b := (ψ.map_equiv (φ.map_inf a b)).trans (ψ.map_inf (φ a) (φ b))
  map_compl' a := (ψ.map_equiv (φ.map_compl a)).trans (ψ.map_compl (φ a))
  map_omegaInf' f :=
    (ψ.map_equiv (φ.map_omegaInf f)).trans (ψ.map_omegaInf (fun n ↦ φ (f n)))

@[simp]
theorem OmegaSemilatticeHom.comp_apply (ψ : OmegaSemilatticeHom N K)
    (φ : OmegaSemilatticeHom M N) (a : M) : (ψ.comp φ) a = ψ (φ a) :=
  rfl

end OmegaSemilatticeHom

/-- An isomorphism between preordered $\omega$-complete pseudocomplemented semilattices `M` and
`N` consists of homomorphisms in both directions that are mutual inverses up to
`AntisymmRel (· ≤ ·)`. -/
structure OmegaSemilatticeIso (M : Type u) (N : Type v)
    [OmegaPseudocomplementedSemilattice M] [OmegaPseudocomplementedSemilattice N] where
  /-- Forward homomorphism `M → N`. -/
  toHom : OmegaSemilatticeHom M N
  /-- Inverse homomorphism `N → M`. -/
  invHom : OmegaSemilatticeHom N M
  /-- Left-inverse condition up to preorder equivalence. -/
  left_inv : ∀ a : M, AntisymmRel (· ≤ ·) (invHom (toHom a)) a
  /-- Right-inverse condition up to preorder equivalence. -/
  right_inv : ∀ b : N, AntisymmRel (· ≤ ·) (toHom (invHom b)) b

/-- Any `OmegaSemilatticeIso M N` induces an order isomorphism between the poset quotients
`Antisymmetrization M (· ≤ ·)` and `Antisymmetrization N (· ≤ ·)`. -/
@[expose]
def OmegaSemilatticeIso.toAntisymmetrizationOrderIso {M : Type u} {N : Type v}
    [OmegaPseudocomplementedSemilattice M] [OmegaPseudocomplementedSemilattice N]
    (e : OmegaSemilatticeIso M N) :
    Antisymmetrization M (· ≤ ·) ≃o Antisymmetrization N (· ≤ ·) where
  toFun := Quotient.map' e.toHom fun _ _ h ↦ e.toHom.map_equiv h
  invFun := Quotient.map' e.invHom fun _ _ h ↦ e.invHom.map_equiv h
  left_inv x := Quotient.inductionOn' x fun a ↦
    (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr (e.left_inv a)
  right_inv y := Quotient.inductionOn' y fun b ↦
    (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr (e.right_inv b)
  map_rel_iff' {x₁ x₂} := by
    refine Quotient.inductionOn₂' x₁ x₂ fun a₁ a₂ ↦ ?_
    change e.toHom a₁ ≤ e.toHom a₂ ↔ a₁ ≤ a₂
    constructor
    · intro h
      have h' := e.invHom.map_mono h
      exact (e.left_inv a₁).2.trans (h'.trans (e.left_inv a₂).1)
    · exact fun h ↦ e.toHom.map_mono h

@[simp]
theorem OmegaSemilatticeIso.toAntisymmetrizationOrderIso_apply {M : Type u} {N : Type v}
    [OmegaPseudocomplementedSemilattice M] [OmegaPseudocomplementedSemilattice N]
    (e : OmegaSemilatticeIso M N) (a : M) :
    e.toAntisymmetrizationOrderIso (toAntisymmetrization (· ≤ ·) a) =
      toAntisymmetrization (· ≤ ·) (e.toHom a) :=
  rfl

/-! ### Poset Quotient Bridge -/

section Quotient

variable {M : Type u} [OmegaPseudocomplementedSemilattice M]

/-- Induced binary meet on the antisymmetrization quotient. -/
def OmegaPseudocomplementedSemilattice.quotientMin (x y : Antisymmetrization M (· ≤ ·)) :
    Antisymmetrization M (· ≤ ·) :=
  Quotient.liftOn₂' x y (fun a b ↦ toAntisymmetrization (· ≤ ·) (a ⊓ b))
    fun _ _ _ _ ha hb ↦ (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr
      (PreorderSemilatticeInf.min_congr ha hb)

/-- Induced pseudocomplement on the antisymmetrization quotient. -/
def OmegaPseudocomplementedSemilattice.quotientCompl (x : Antisymmetrization M (· ≤ ·)) :
    Antisymmetrization M (· ≤ ·) :=
  Quotient.liftOn' x (fun a ↦ toAntisymmetrization (· ≤ ·) aᶜ)
    fun _ _ ha ↦ (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr
      (OmegaPseudocomplementedSemilattice.compl_congr ha)

private noncomputable def quotientOmegaInf (f : ℕ → Antisymmetrization M (· ≤ ·)) :
    Antisymmetrization M (· ≤ ·) :=
  toAntisymmetrization (· ≤ ·) (omegaInf fun n ↦ ofAntisymmetrization (· ≤ ·) (f n))

/-- The antisymmetrization quotient of any `OmegaPseudocomplementedSemilattice` carries a
canonical `SemilatticeInf` structure. -/
@[instance_reducible]
def OmegaPseudocomplementedSemilattice.quotientSemilatticeInf :
    SemilatticeInf (Antisymmetrization M (· ≤ ·)) where
  inf := OmegaPseudocomplementedSemilattice.quotientMin
  inf_le_left x y := by
    refine Quotient.inductionOn₂' x y fun a b ↦ ?_
    exact PreorderSemilatticeInf.min_le_left a b
  inf_le_right x y := by
    refine Quotient.inductionOn₂' x y fun a b ↦ ?_
    exact PreorderSemilatticeInf.min_le_right a b
  le_inf x y z hxy hxz := by
    refine Quotient.inductionOn₃' x y z (fun a b c h₁ h₂ ↦ ?_) hxy hxz
    exact PreorderSemilatticeInf.le_min h₁ h₂

/-- When `M` is nonempty, `a₀ ⊓ a₀ᶜ` projects to a bottom element of
`Antisymmetrization M (· ≤ ·)`. -/
@[instance_reducible]
noncomputable def OmegaPseudocomplementedSemilattice.quotientOrderBot [Nonempty M] :
    OrderBot (Antisymmetrization M (· ≤ ·)) where
  bot := let a₀ : M := Classical.arbitrary M; toAntisymmetrization (· ≤ ·) (a₀ ⊓ a₀ᶜ)
  bot_le x := by
    refine Quotient.inductionOn' x fun a ↦ ?_
    exact OmegaPseudocomplementedSemilattice.inf_compl_isBot (Classical.arbitrary M) a

/-- The poset quotient `Antisymmetrization M (· ≤ ·)` is an
`OmegaPseudocomplementedSemilattice` whose equivalence relation coincides with equality. -/
@[instance_reducible]
noncomputable def OmegaPseudocomplementedSemilattice.quotientOmegaSemilattice :
    OmegaPseudocomplementedSemilattice (Antisymmetrization M (· ≤ ·)) where
  min := OmegaPseudocomplementedSemilattice.quotientMin
  le_min_iff x a b := by
    refine Quotient.inductionOn₃' x a b fun x' a' b' ↦ ?_
    exact PreorderSemilatticeInf.le_min_iff x' a' b'
  compl := OmegaPseudocomplementedSemilattice.quotientCompl
  omegaInf := quotientOmegaInf
  le_compl_iff a x := by
    refine Quotient.inductionOn₂' a x fun a' x' ↦ ?_
    constructor
    · intro h y
      refine Quotient.inductionOn' y fun y' ↦ ?_
      exact (OmegaPseudocomplementedSemilattice.le_compl_iff a' x').mp h y'
    · intro h
      refine (OmegaPseudocomplementedSemilattice.le_compl_iff a' x').mpr fun y' ↦ ?_
      exact h (toAntisymmetrization (· ≤ ·) y')
  le_omegaInf_iff f x := by
    refine Quotient.inductionOn' x fun x' ↦ ?_
    change x' ≤ omegaInf (fun n ↦ ofAntisymmetrization (· ≤ ·) (f n)) ↔
      ∀ n, toAntisymmetrization (· ≤ ·) x' ≤ f n
    rw [OmegaPseudocomplementedSemilattice.le_omegaInf_iff]
    refine forall_congr' fun n ↦ ?_
    have hn :
        toAntisymmetrization (· ≤ ·) (ofAntisymmetrization (· ≤ ·) (f n)) = f n :=
      toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (f n)
    conv_rhs => rw [← hn]
    exact toAntisymmetrization_le_toAntisymmetrization_iff.symm

/-- Given a binary join `⊔` on `Antisymmetrization M (· ≤ ·)` compatible with the quotient
order, the poset quotient of a nonempty `OmegaPseudocomplementedSemilattice` carries a
`ComplPseudocomplementedLattice` structure. -/
@[instance_reducible]
noncomputable def OmegaPseudocomplementedSemilattice.quotientComplPseudocomplementedLattice
    [Nonempty M] [Max (Antisymmetrization M (· ≤ ·))]
    (sup_le_iff : ∀ x y z : Antisymmetrization M (· ≤ ·), x ⊔ y ≤ z ↔ x ≤ z ∧ y ≤ z) :
    ComplPseudocomplementedLattice (Antisymmetrization M (· ≤ ·)) :=
  { OmegaPseudocomplementedSemilattice.quotientSemilatticeInf (M := M) with
    sup := (· ⊔ ·)
    le_sup_left := fun x y ↦ ((sup_le_iff x y (x ⊔ y)).mp le_rfl).1
    le_sup_right := fun x y ↦ ((sup_le_iff x y (x ⊔ y)).mp le_rfl).2
    sup_le := fun x y z hxz hyz ↦ (sup_le_iff x y z).mpr ⟨hxz, hyz⟩
    bot := let a₀ : M := Classical.arbitrary M; toAntisymmetrization (· ≤ ·) (a₀ ⊓ a₀ᶜ)
    bot_le := (OmegaPseudocomplementedSemilattice.quotientOrderBot (M := M)).bot_le
    compl := OmegaPseudocomplementedSemilattice.quotientCompl
    inf_eq_bot_iff_le_compl := fun x y ↦ by
      refine Quotient.inductionOn₂' x y fun a b ↦ ?_
      change toAntisymmetrization (· ≤ ·) (a ⊓ b) =
          toAntisymmetrization (· ≤ ·) (Classical.arbitrary M ⊓ (Classical.arbitrary M)ᶜ) ↔
        toAntisymmetrization (· ≤ ·) b ≤ toAntisymmetrization (· ≤ ·) aᶜ
      constructor
      · intro h
        refine (OmegaPseudocomplementedSemilattice.le_compl_iff a b).mpr fun z ↦ ?_
        have hle : toAntisymmetrization (· ≤ ·) (a ⊓ b) ≤ toAntisymmetrization (· ≤ ·) z := by
          rw [h]
          exact OmegaPseudocomplementedSemilattice.inf_compl_isBot (Classical.arbitrary M) z
        exact toAntisymmetrization_le_toAntisymmetrization_iff.mp hle
      · intro h
        refine le_antisymm ?_ ?_
        · exact (OmegaPseudocomplementedSemilattice.le_compl_iff a b).mp h _
        · exact OmegaPseudocomplementedSemilattice.inf_compl_isBot (Classical.arbitrary M) _ }

end Quotient

end Order

/-! ### Canonical Instances: Frames, Complete Boolean Algebras, and Products -/

/-- Every frame (`CompleteLattice` + `HeytingAlgebra`) is canonically an
`Order.OmegaPseudocomplementedSemilattice`. -/
@[expose, instance_reducible]
def Order.Frame.toOmegaPseudocomplementedSemilattice (L : Type u) [Order.Frame L] :
    Order.OmegaPseudocomplementedSemilattice L where
  le_min_iff _ _ _ := le_inf_iff
  omegaInf f := ⨅ n : ℕ, f n
  le_compl_iff a x := by
    rw [le_compl_iff_disjoint_left, disjoint_iff, inf_comm]
    exact ⟨fun h y ↦ h.symm ▸ bot_le, fun h ↦ le_antisymm (h ⊥) bot_le⟩
  le_omegaInf_iff _ _ := le_iInf_iff

/-- Every `CompleteBooleanAlgebra` is canonically an `Order.OmegaPseudocomplementedSemilattice`. -/
@[expose, instance_reducible]
def CompleteBooleanAlgebra.toOmegaPseudocomplementedSemilattice (L : Type u)
    [CompleteBooleanAlgebra L] : Order.OmegaPseudocomplementedSemilattice L :=
  Order.Frame.toOmegaPseudocomplementedSemilattice L

/-- The product of two `Order.OmegaPseudocomplementedSemilattice` structures is canonically an
`Order.OmegaPseudocomplementedSemilattice`. Defined as a `def` (rather than a global `instance` on
`Prod`) to avoid global `Min`/`Compl` instance pollution. -/
@[expose, instance_reducible]
def Prod.omegaPseudocomplementedSemilattice (M : Type u) (N : Type v)
    [Order.OmegaPseudocomplementedSemilattice M]
    [Order.OmegaPseudocomplementedSemilattice N] :
    Order.OmegaPseudocomplementedSemilattice (M × N) where
  min x y := (x.1 ⊓ y.1, x.2 ⊓ y.2)
  le_min_iff x a b := by
    change x.1 ≤ a.1 ⊓ b.1 ∧ x.2 ≤ a.2 ⊓ b.2 ↔ _
    rw [Order.PreorderSemilatticeInf.le_min_iff, Order.PreorderSemilatticeInf.le_min_iff,
      Prod.le_def, Prod.le_def]
    tauto
  compl x := (x.1ᶜ, x.2ᶜ)
  omegaInf f := (Order.omegaInf (fun n ↦ (f n).1), Order.omegaInf (fun n ↦ (f n).2))
  le_compl_iff a x := by
    change x.1 ≤ a.1ᶜ ∧ x.2 ≤ a.2ᶜ ↔ IsBot (a.1 ⊓ x.1, a.2 ⊓ x.2)
    rw [Order.OmegaPseudocomplementedSemilattice.le_compl_iff,
      Order.OmegaPseudocomplementedSemilattice.le_compl_iff, Prod.isBot_iff]
  le_omegaInf_iff f x := by
    change x.1 ≤ Order.omegaInf (fun n ↦ (f n).1) ∧
        x.2 ≤ Order.omegaInf (fun n ↦ (f n).2) ↔
      ∀ n, x.1 ≤ (f n).1 ∧ x.2 ≤ (f n).2
    rw [Order.OmegaPseudocomplementedSemilattice.le_omegaInf_iff,
      Order.OmegaPseudocomplementedSemilattice.le_omegaInf_iff]
    exact forall_and.symm

namespace Order

/-- Canonical `Order.OmegaPseudocomplementedSemilattice` structure on `Bool`. -/
@[expose, instance_reducible]
noncomputable def OmegaPseudocomplementedSemilattice.boolOmegaSemilattice :
    OmegaPseudocomplementedSemilattice Bool :=
  CompleteBooleanAlgebra.toOmegaPseudocomplementedSemilattice Bool

end Order

end
