module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# MacLane PROPs and Symmetric Group Actions

This module formalizes MacLane's theory of PROPs (product and permutation categories):
strict symmetric monoidal categories whose objects are the natural numbers `ℕ` under
addition with unit `0`.

## Main definitions

* `CategoryTheory.PropObj`: a PROP in universe `v`, with diagrammatic composition
  `comp : Hom m n → Hom n k → Hom m k`, monoidal product `tensor`, and symmetry `sym`.
* `CategoryTheory.PropHom`: structure-preserving morphisms of PROPs, forming a
  `Category.{v}` structure on `PropObj.{v}`.
* `CategoryTheory.PropObj.Obj`, `CategoryTheory.PropObj.toCategory`,
  `CategoryTheory.PropObj.toMonoidalCategory`, `CategoryTheory.PropObj.toSymmetricCategory`:
  realization of any PROP as a Mathlib `SymmetricCategory`.
* `CategoryTheory.PropObj.adjSym` and `CategoryTheory.PropObj.ofPerm`: the canonical action
  of the symmetric group `Equiv.Perm (Fin n)` inside any PROP, constructed via the Coxeter
  presentation `TauCeti.permCoxeterSystem n`.
-/

universe v

namespace CategoryTheory

@[expose] public section

/-! ### Arity transport for PROP morphisms -/

/-- Transport a morphism along equalities of natural-number source and target arities. -/
def PropObj.castMor {Hom : ℕ → ℕ → Type v} {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') (f : Hom m n) : Hom m' n' :=
  hm ▸ hn ▸ f

theorem PropObj.castMor_def {Hom : ℕ → ℕ → Type v} {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') (f : Hom m n) :
    PropObj.castMor hm hn f = (hm ▸ hn ▸ f) :=
  rfl

@[simp]
theorem PropObj.castMor_rfl {Hom : ℕ → ℕ → Type v} {m n : ℕ} (f : Hom m n) :
    PropObj.castMor rfl rfl f = f :=
  rfl

@[simp]
theorem PropObj.castMor_castMor {Hom : ℕ → ℕ → Type v} {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hm₂ : m₂ = m₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (f : Hom m₁ n₁) :
    PropObj.castMor hm₂ hn₂ (PropObj.castMor hm₁ hn₁ f) =
      PropObj.castMor (hm₁.trans hm₂) (hn₁.trans hn₂) f := by
  subst hm₁; subst hm₂; subst hn₁; subst hn₂; rfl

theorem PropObj.castMor_eq_iff {Hom : ℕ → ℕ → Type v} {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') (f : Hom m n) (g : Hom m' n') :
    PropObj.castMor hm hn f = g ↔ f = PropObj.castMor hm.symm hn.symm g := by
  subst hm; subst hn; rfl

/-! ### MacLane PROPs and PROP morphisms -/

/-- A MacLane PROP: a strict symmetric monoidal category with objects `ℕ`, tensor `+`,
unit `0`, and diagrammatic composition `comp : Hom m n → Hom n k → Hom m k`. -/
structure PropObj : Type (v + 1) where
  /-- Morphisms from `m` inputs to `n` outputs. -/
  Hom : ℕ → ℕ → Type v
  /-- Identity morphism on `n` wires. -/
  id (n : ℕ) : Hom n n
  /-- Diagrammatic (left-to-right) composition of morphisms. -/
  comp {m n k : ℕ} : Hom m n → Hom n k → Hom m k
  /-- Left identity law for composition. -/
  id_comp {m n : ℕ} (f : Hom m n) : comp (id m) f = f
  /-- Right identity law for composition. -/
  comp_id {m n : ℕ} (f : Hom m n) : comp f (id n) = f
  /-- Associativity of composition. -/
  comp_assoc {m n k l : ℕ} (f : Hom m n) (g : Hom n k) (h : Hom k l) :
    comp (comp f g) h = comp f (comp g h)
  /-- Parallel (monoidal) product of morphisms. -/
  tensor {m n p q : ℕ} : Hom m n → Hom p q → Hom (m + p) (n + q)
  /-- Parallel product of identities is the identity. -/
  tensor_id (m n : ℕ) : tensor (id m) (id n) = id (m + n)
  /-- Bifunctoriality (interchange law) of `tensor` and `comp`. -/
  interchange {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (f₁ : Hom m₁ n₁) (g₁ : Hom n₁ k₁) (f₂ : Hom m₂ n₂) (g₂ : Hom n₂ k₂) :
    tensor (comp f₁ g₁) (comp f₂ g₂) = comp (tensor f₁ f₂) (tensor g₁ g₂)
  /-- Strict left unit law for `tensor` with `id 0`. -/
  tensor_zero_left {m n : ℕ} (f : Hom m n) :
    PropObj.castMor (Nat.zero_add m) (Nat.zero_add n) (tensor (id 0) f) = f
  /-- Strict right unit law for `tensor` with `id 0`. -/
  tensor_zero_right {m n : ℕ} (f : Hom m n) : tensor f (id 0) = f
  /-- Strict associativity of `tensor`. -/
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (f₁ : Hom m₁ n₁) (f₂ : Hom m₂ n₂) (f₃ : Hom m₃ n₃) :
    PropObj.castMor (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
      (tensor (tensor f₁ f₂) f₃) = tensor f₁ (tensor f₂ f₃)
  /-- Block symmetry braiding `m + n → n + m`. -/
  sym (m n : ℕ) : Hom (m + n) (n + m)
  /-- Involution law for block symmetries. -/
  sym_inv (m n : ℕ) : comp (sym m n) (sym n m) = id (m + n)
  /-- Naturality of block symmetries with respect to `tensor`. -/
  sym_nat {m n p q : ℕ} (f : Hom m n) (g : Hom p q) :
    comp (tensor f g) (sym n q) = comp (sym m p) (tensor g f)
  /-- Unit law for block symmetry with `0` on the left. -/
  sym_zero_left (n : ℕ) : PropObj.castMor (Nat.zero_add n) rfl (sym 0 n) = id n
  /-- Hexagon axiom for block symmetry on the right factor. -/
  sym_add_right (m n k : ℕ) :
    comp (PropObj.castMor (Nat.add_assoc m n k) (Nat.add_assoc n m k)
      (tensor (sym m n) (id k))) (tensor (id n) (sym m k)) =
    PropObj.castMor rfl (Nat.add_assoc n k m) (sym m (n + k))

attribute [simp] PropObj.id_comp PropObj.comp_id PropObj.tensor_id
  PropObj.tensor_zero_left PropObj.tensor_zero_right PropObj.sym_inv PropObj.sym_zero_left

namespace PropObj

variable (S : PropObj.{v})

/-- Transport a morphism of a PROP `S` along source and target arity equalities. -/
def castHom {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (f : S.Hom m n) : S.Hom m' n' :=
  castMor hm hn f

theorem castHom_def {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (f : S.Hom m n) :
    S.castHom hm hn f = castMor hm hn f :=
  rfl

@[simp]
theorem castHom_rfl {m n : ℕ} (f : S.Hom m n) : S.castHom rfl rfl f = f :=
  rfl

@[simp]
theorem castHom_castHom {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hm₂ : m₂ = m₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (f : S.Hom m₁ n₁) :
    S.castHom hm₂ hn₂ (S.castHom hm₁ hn₁ f) = S.castHom (hm₁.trans hm₂) (hn₁.trans hn₂) f :=
  castMor_castMor hm₁ hm₂ hn₁ hn₂ f

@[simp]
theorem castMor_id {m m' : ℕ} (hm : m = m') :
    castMor (Hom := S.Hom) hm hm (S.id m) = S.id m' := by
  subst hm; rfl

@[simp]
theorem comp_castMor_left {m m' n k : ℕ} (hm : m = m') (f : S.Hom m n) (g : S.Hom n k) :
    S.comp (castMor hm rfl f) g = castMor hm rfl (S.comp f g) := by
  subst hm; rfl

@[simp]
theorem comp_castMor_right {m n k k' : ℕ} (hk : k = k') (f : S.Hom m n) (g : S.Hom n k) :
    S.comp f (castMor rfl hk g) = castMor rfl hk (S.comp f g) := by
  subst hk; rfl

theorem comp_castMor_mid {m n n' k : ℕ} (hn : n = n') (f : S.Hom m n) (g : S.Hom n' k) :
    S.comp (castMor rfl hn f) g = S.comp f (castMor hn.symm rfl g) := by
  subst hn; rfl

@[simp]
theorem castMor_comp {m m' n n' k k' : ℕ} (hm : m = m') (hn : n = n') (hk : k = k')
    (f : S.Hom m n) (g : S.Hom n k) :
    S.comp (castMor hm hn f) (castMor hn hk g) = castMor hm hk (S.comp f g) := by
  subst hm; subst hn; subst hk; rfl

@[simp]
theorem castMor_tensor {m₁ m₁' n₁ n₁' m₂ m₂' n₂ n₂' : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂')
    (f : S.Hom m₁ n₁) (g : S.Hom m₂ n₂) :
    S.tensor (castMor hm₁ hn₁ f) (castMor hm₂ hn₂ g) =
      castMor (congrArg₂ (· + ·) hm₁ hm₂) (congrArg₂ (· + ·) hn₁ hn₂) (S.tensor f g) := by
  subst hm₁; subst hn₁; subst hm₂; subst hn₂; rfl

private theorem castMor_tensor_left {m₁ m₁' n₁ n₁' m₂ n₂ : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (f : S.Hom m₁ n₁) (g : S.Hom m₂ n₂) :
    S.tensor (castMor hm₁ hn₁ f) g =
      castMor (congrArg₂ (· + ·) hm₁ rfl) (congrArg₂ (· + ·) hn₁ rfl) (S.tensor f g) := by
  subst hm₁; subst hn₁; rfl

private theorem castMor_tensor_right {m₁ n₁ m₂ m₂' n₂ n₂' : ℕ}
    (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂') (f : S.Hom m₁ n₁) (g : S.Hom m₂ n₂) :
    S.tensor f (castMor hm₂ hn₂ g) =
      castMor (congrArg₂ (· + ·) rfl hm₂) (congrArg₂ (· + ·) rfl hn₂) (S.tensor f g) := by
  subst hm₂; subst hn₂; rfl

/-- The canonical isomorphism `m → n` induced by an equality `m = n`. -/
def eqToHom {m n : ℕ} (h : m = n) : S.Hom m n :=
  castMor rfl h (S.id m)

theorem eqToHom_def {m n : ℕ} (h : m = n) : S.eqToHom h = castMor rfl h (S.id m) :=
  rfl

@[simp]
theorem eqToHom_refl (m : ℕ) : S.eqToHom (rfl : m = m) = S.id m :=
  rfl

theorem eqToHom_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k) :
    S.comp (S.eqToHom h₁) (S.eqToHom h₂) = S.eqToHom (h₁.trans h₂) := by
  subst h₁; subst h₂; exact S.id_comp (S.id m)

@[simp]
theorem comp_eqToHom {m n n' : ℕ} (f : S.Hom m n) (hn : n = n') :
    S.comp f (S.eqToHom hn) = castMor rfl hn f := by
  subst hn; exact S.comp_id f

@[simp]
theorem eqToHom_comp {m' m n : ℕ} (hm : m' = m) (f : S.Hom m n) :
    S.comp (S.eqToHom hm) f = castMor hm.symm rfl f := by
  subst hm; exact S.id_comp f

@[simp]
theorem eqToHom_tensor {m m' n n' : ℕ} (hm : m = m') (hn : n = n') :
    S.tensor (S.eqToHom hm) (S.eqToHom hn) = S.eqToHom (congrArg₂ (· + ·) hm hn) := by
  subst hm; subst hn; exact S.tensor_id m n

/-- Right unit law for block symmetry, derived from `sym_zero_left` and `sym_inv`. -/
@[simp]
theorem sym_zero_right (n : ℕ) : castMor rfl (Nat.zero_add n) (S.sym n 0) = S.id n := by
  have h0 : S.sym 0 n = castMor (Nat.zero_add n).symm rfl (S.id n) :=
    (castMor_eq_iff (Nat.zero_add n) rfl (S.sym 0 n) (S.id n)).mp (S.sym_zero_left n)
  have h1 := S.sym_inv 0 n
  rw [h0, comp_castMor_left, S.id_comp] at h1
  have h2 := (castMor_eq_iff (Nat.zero_add n).symm rfl (S.sym n 0) (S.id (0 + n))).mp h1
  rw [h2, castMor_castMor, castMor_id]
  simp only [Nat.add_zero]

/-- Reverse hexagon law for block symmetry on the left factor, derived from `sym_inv` and
`sym_add_right`. -/
theorem sym_add_left (m n k : ℕ) :
    S.comp (castMor (Nat.add_assoc m n k).symm (Nat.add_assoc m k n).symm
        (S.tensor (S.id m) (S.sym n k)))
      (S.tensor (S.sym m k) (S.id n)) =
    castMor rfl (Nat.add_assoc k m n).symm (S.sym (m + n) k) := by
  have h := S.sym_add_right k m n
  have hinv_comp :
      S.comp (castMor (Nat.add_assoc k m n) (Nat.add_assoc m k n)
          (S.tensor (S.sym k m) (S.id n)))
        (castMor (Nat.add_assoc m k n) (Nat.add_assoc k m n)
          (S.tensor (S.sym m k) (S.id n))) = S.id (k + (m + n)) := by
    rw [castMor_comp, ← S.interchange, S.sym_inv, S.id_comp, S.tensor_id, castMor_id]
  have hL :
      S.comp (castMor rfl (Nat.add_assoc m n k) (S.sym k (m + n)))
        (S.comp (S.tensor (S.id m) (S.sym n k))
          (castMor (Nat.add_assoc m k n) (Nat.add_assoc k m n)
            (S.tensor (S.sym m k) (S.id n)))) = S.id (k + (m + n)) := by
    rw [← h, S.comp_assoc, ← S.comp_assoc (S.tensor (S.id m) (S.sym k n)),
      ← S.interchange, S.id_comp, S.sym_inv, S.tensor_id, S.id_comp, hinv_comp]
  have hR := congrArg (S.comp (S.sym (m + n) k)) hL
  rw [S.comp_id, ← S.comp_assoc, comp_castMor_right, S.sym_inv] at hR
  have hmid :
      S.comp (castMor rfl (Nat.add_assoc m n k) (S.id ((m + n) + k)))
        (S.comp (S.tensor (S.id m) (S.sym n k))
          (castMor (Nat.add_assoc m k n) (Nat.add_assoc k m n)
            (S.tensor (S.sym m k) (S.id n)))) =
      castMor (Nat.add_assoc m n k).symm rfl
        (S.comp (S.tensor (S.id m) (S.sym n k))
          (castMor (Nat.add_assoc m k n) (Nat.add_assoc k m n)
            (S.tensor (S.sym m k) (S.id n)))) := by
    rw [comp_castMor_mid, S.id_comp]
  rw [hmid, ← S.comp_castMor_left] at hR
  have hfin := congrArg (castMor rfl (Nat.add_assoc k m n).symm) hR
  rw [← S.comp_castMor_right, castMor_castMor] at hfin
  have hstep :
      S.comp (castMor (Nat.add_assoc m n k).symm rfl (S.tensor (S.id m) (S.sym n k)))
        (castMor (Nat.add_assoc m k n) rfl (S.tensor (S.sym m k) (S.id n))) =
      S.comp (castMor (Nat.add_assoc m n k).symm (Nat.add_assoc m k n).symm
          (S.tensor (S.id m) (S.sym n k)))
        (S.tensor (S.sym m k) (S.id n)) := by
    rw [← S.comp_castMor_mid (Nat.add_assoc m k n).symm, castMor_castMor]
  simpa [hstep] using hfin

end PropObj

/-! ### Morphisms and category structure on PROPs -/

/-- A morphism of MacLane PROPs preserving arities, identities, composition, tensor, and
symmetry. -/
@[ext]
structure PropHom (S T : PropObj.{v}) : Type v where
  /-- Action on morphisms `S.Hom m n → T.Hom m n`. -/
  map {m n : ℕ} : S.Hom m n → T.Hom m n
  /-- Preservation of identities. -/
  map_id (n : ℕ) : map (S.id n) = T.id n
  /-- Preservation of composition. -/
  map_comp {m n k : ℕ} (f : S.Hom m n) (g : S.Hom n k) :
    map (S.comp f g) = T.comp (map f) (map g)
  /-- Preservation of parallel product. -/
  map_tensor {m n p q : ℕ} (f : S.Hom m n) (g : S.Hom p q) :
    map (S.tensor f g) = T.tensor (map f) (map g)
  /-- Preservation of block symmetries. -/
  map_sym (m n : ℕ) : map (S.sym m n) = T.sym m n

attribute [simp] PropHom.map_id PropHom.map_comp PropHom.map_tensor PropHom.map_sym

namespace PropHom

/-- Identity PROP morphism. -/
def id (S : PropObj.{v}) : PropHom S S where
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ := rfl
  map_sym _ _ := rfl

theorem id_def (S : PropObj.{v}) :
    PropHom.id S =
      ⟨fun f => f, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ :=
  rfl

@[simp]
theorem id_map (S : PropObj.{v}) {m n : ℕ} (f : S.Hom m n) : (PropHom.id S).map f = f :=
  rfl

/-- Composition of PROP morphisms. -/
def comp {R S T : PropObj.{v}} (F : PropHom R S) (G : PropHom S T) : PropHom R T where
  map f := G.map (F.map f)
  map_id n := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]
  map_tensor f g := by rw [F.map_tensor, G.map_tensor]
  map_sym m n := by rw [F.map_sym, G.map_sym]

theorem comp_def {R S T : PropObj.{v}} (F : PropHom R S) (G : PropHom S T) {m n : ℕ}
    (f : R.Hom m n) : (PropHom.comp F G).map f = G.map (F.map f) :=
  rfl

@[simp]
theorem comp_map {R S T : PropObj.{v}} (F : PropHom R S) (G : PropHom S T) {m n : ℕ}
    (f : R.Hom m n) : (PropHom.comp F G).map f = G.map (F.map f) :=
  rfl

@[simp]
theorem map_castMor {S T : PropObj.{v}} (F : PropHom S T) {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') (f : S.Hom m n) :
    F.map (PropObj.castMor hm hn f) = PropObj.castMor hm hn (F.map f) := by
  subst hm; subst hn; rfl

@[simp]
theorem map_eqToHom {S T : PropObj.{v}} (F : PropHom S T) {m n : ℕ} (h : m = n) :
    F.map (S.eqToHom h) = T.eqToHom h := by
  subst h; exact F.map_id m

end PropHom

instance PropObj.instCategory : Category.{v} (PropObj.{v}) where
  Hom S T := PropHom S T
  id S := PropHom.id S
  comp F G := PropHom.comp F G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext]
theorem PropObj.hom_ext {S T : PropObj.{v}} {F G : S ⟶ T}
    (h : ∀ {m n : ℕ} (f : S.Hom m n), F.map f = G.map f) : F = G :=
  PropHom.ext (funext fun _ => funext fun _ => funext fun f => h f)

@[simp]
theorem PropObj.id_hom_map (S : PropObj.{v}) {m n : ℕ} (f : S.Hom m n) :
    (𝟙 S : S ⟶ S).map f = f :=
  rfl

@[simp]
theorem PropObj.comp_hom_map {R S T : PropObj.{v}} (F : R ⟶ S) (G : S ⟶ T) {m n : ℕ}
    (f : R.Hom m n) : (F ≫ G).map f = G.map (F.map f) :=
  rfl

/-- Construct an isomorphism of PROPs from a PROP morphism whose arity components are all
bijective. -/
noncomputable def PropObj.isoMk {S T : PropObj.{v}} (F : S ⟶ T)
    (hbij : ∀ m n : ℕ, Function.Bijective (F.map (m := m) (n := n))) : S ≅ T :=
  let invMap : ∀ {m n : ℕ}, T.Hom m n → S.Hom m n :=
    fun {m n} g => (Equiv.ofBijective (F.map (m := m) (n := n)) (hbij m n)).symm g
  let hright : ∀ {m n : ℕ} (g : T.Hom m n), F.map (invMap g) = g :=
    fun {m n} g => (Equiv.ofBijective _ (hbij m n)).apply_symm_apply g
  let hleft : ∀ {m n : ℕ} (f : S.Hom m n), invMap (F.map f) = f :=
    fun {m n} f => (Equiv.ofBijective _ (hbij m n)).symm_apply_apply f
  { hom := F
    inv :=
      { map := invMap
        map_id := fun n => by rw [← F.map_id n, hleft]
        map_comp := fun {m n k} f g => (hbij m k).1 <| by
          rw [hright, F.map_comp, hright, hright]
        map_tensor := fun {m n p q} f g => (hbij (m + p) (n + q)).1 <| by
          rw [hright, F.map_tensor, hright, hright]
        map_sym := fun m n => by rw [← F.map_sym m n, hleft] }
    hom_inv_id := PropObj.hom_ext fun f => hleft f
    inv_hom_id := PropObj.hom_ext fun g => hright g }

theorem PropObj.isoMk_hom {S T : PropObj.{v}} (F : S ⟶ T)
    (hbij : ∀ m n : ℕ, Function.Bijective (F.map (m := m) (n := n))) :
    (PropObj.isoMk F hbij).hom = F :=
  rfl

@[simp]
theorem PropObj.isoMk_hom_map {S T : PropObj.{v}} (F : S ⟶ T)
    (hbij : ∀ m n : ℕ, Function.Bijective (F.map (m := m) (n := n))) {m n : ℕ}
    (f : S.Hom m n) : (PropObj.isoMk F hbij).hom.map f = F.map f :=
  rfl

/-! ### Realization of a PROP as a Mathlib `SymmetricCategory` -/

namespace PropObj

open scoped MonoidalCategory

/-- Object wrapper for viewing a PROP `S` as a Mathlib `SymmetricCategory`. -/
@[ext]
structure Obj (_S : PropObj.{v}) : Type where
  /-- The underlying natural-number arity. -/
  val : ℕ

/-- Category structure on the objects of a PROP `S`. -/
instance toCategory (S : PropObj.{v}) : Category.{v} (Obj S) where
  Hom X Y := S.Hom X.val Y.val
  id X := S.id X.val
  comp f g := S.comp f g
  id_comp f := S.id_comp f
  comp_id f := S.comp_id f
  assoc f g h := S.comp_assoc f g h

@[simp]
theorem toCategory_id (S : PropObj.{v}) (X : Obj S) : (𝟙 X : S.Hom X.val X.val) = S.id X.val :=
  rfl

@[simp]
theorem toCategory_comp (S : PropObj.{v}) {X Y Z : Obj S}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g : S.Hom X.val Z.val) = S.comp f g :=
  rfl

/-- Monoidal category structure on the objects of a PROP `S`. -/
instance toMonoidalCategory (S : PropObj.{v}) : MonoidalCategory.{v} (Obj S) where
  tensorObj X Y := ⟨X.val + Y.val⟩
  whiskerLeft X _ _ f := S.tensor (S.id X.val) f
  whiskerRight f Y := S.tensor f (S.id Y.val)
  tensorHom f g := S.tensor f g
  tensorUnit := ⟨0⟩
  associator X Y Z :=
    { hom := S.eqToHom (Nat.add_assoc X.val Y.val Z.val)
      inv := S.eqToHom (Nat.add_assoc X.val Y.val Z.val).symm
      hom_inv_id := S.eqToHom_trans _ _
      inv_hom_id := S.eqToHom_trans _ _ }
  leftUnitor X :=
    { hom := S.eqToHom (Nat.zero_add X.val)
      inv := S.eqToHom (Nat.zero_add X.val).symm
      hom_inv_id := S.eqToHom_trans _ _
      inv_hom_id := S.eqToHom_trans _ _ }
  rightUnitor X :=
    { hom := S.id X.val
      inv := S.id X.val
      hom_inv_id := S.id_comp (S.id X.val)
      inv_hom_id := S.id_comp (S.id X.val) }
  tensorHom_def f g := by
    change S.tensor f g = S.comp (S.tensor f (S.id _)) (S.tensor (S.id _) g)
    rw [← S.interchange, S.comp_id, S.id_comp]
  id_tensorHom_id X Y := S.tensor_id X.val Y.val
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (S.interchange f₁ g₁ f₂ g₂).symm
  whiskerLeft_id X Y := S.tensor_id X.val Y.val
  id_whiskerRight X Y := S.tensor_id X.val Y.val
  associator_naturality f₁ f₂ f₃ := by
    change S.comp (S.tensor (S.tensor f₁ f₂) f₃) (S.eqToHom _) =
      S.comp (S.eqToHom _) (S.tensor f₁ (S.tensor f₂ f₃))
    rw [comp_eqToHom, eqToHom_comp, ← S.tensor_assoc f₁ f₂ f₃, castMor_castMor]
  leftUnitor_naturality f := by
    change S.comp (S.tensor (S.id 0) f) (S.eqToHom _) = S.comp (S.eqToHom _) f
    rw [comp_eqToHom, eqToHom_comp]
    conv_rhs => rw [← S.tensor_zero_left f]
    rw [castMor_castMor]
  rightUnitor_naturality f := by
    change S.comp (S.tensor f (S.id 0)) (S.id _) = S.comp (S.id _) f
    rw [S.tensor_zero_right, S.comp_id, S.id_comp]
  pentagon W X Y Z := by
    change S.comp (S.tensor (S.eqToHom _) (S.id Z.val))
        (S.comp (S.eqToHom _) (S.tensor (S.id W.val) (S.eqToHom _))) =
      S.comp (S.eqToHom _) (S.eqToHom _)
    rw [← S.eqToHom_refl Z.val, ← S.eqToHom_refl W.val, eqToHom_tensor, eqToHom_tensor,
      eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle X Y := by
    change S.comp (S.eqToHom _) (S.tensor (S.id X.val) (S.eqToHom _)) =
      S.tensor (S.id X.val) (S.id Y.val)
    conv_lhs =>
      rw [← S.eqToHom_refl X.val, eqToHom_tensor, eqToHom_trans, S.eqToHom_refl]
    exact (S.tensor_id X.val Y.val).symm

/-- Symmetric monoidal category structure on the objects of a PROP `S`. -/
instance toSymmetricCategory (S : PropObj.{v}) : SymmetricCategory.{v} (Obj S) where
  braiding X Y :=
    { hom := S.sym X.val Y.val
      inv := S.sym Y.val X.val
      hom_inv_id := S.sym_inv X.val Y.val
      inv_hom_id := S.sym_inv Y.val X.val }
  braiding_naturality_right X _ _ f := S.sym_nat (S.id X.val) f
  braiding_naturality_left f Z := S.sym_nat f (S.id Z.val)
  hexagon_forward X Y Z := by
    change S.comp (S.eqToHom (Nat.add_assoc X.val Y.val Z.val))
        (S.comp (S.sym X.val (Y.val + Z.val)) (S.eqToHom (Nat.add_assoc Y.val Z.val X.val))) =
      S.comp (S.tensor (S.sym X.val Y.val) (S.id Z.val))
        (S.comp (S.eqToHom (Nat.add_assoc Y.val X.val Z.val))
          (S.tensor (S.id Y.val) (S.sym X.val Z.val)))
    rw [comp_eqToHom, ← S.sym_add_right X.val Y.val Z.val, ← S.comp_assoc, eqToHom_comp,
      eqToHom_comp, ← S.comp_castMor_mid (Nat.add_assoc Y.val X.val Z.val),
      castMor_castMor]
  hexagon_reverse X Y Z := by
    change S.comp (S.eqToHom (Nat.add_assoc X.val Y.val Z.val).symm)
        (S.comp (S.sym (X.val + Y.val) Z.val)
          (S.eqToHom (Nat.add_assoc Z.val X.val Y.val).symm)) =
      S.comp (S.tensor (S.id X.val) (S.sym Y.val Z.val))
        (S.comp (S.eqToHom (Nat.add_assoc X.val Z.val Y.val).symm)
          (S.tensor (S.sym X.val Z.val) (S.id Y.val)))
    rw [comp_eqToHom, ← S.sym_add_left X.val Y.val Z.val, ← S.comp_assoc, eqToHom_comp,
      eqToHom_comp, ← S.comp_castMor_mid (Nat.add_assoc X.val Z.val Y.val).symm,
      castMor_castMor]
  symmetry X Y := S.sym_inv X.val Y.val

/-! ### Canonical symmetric group action via `TauCeti.permCoxeterSystem` -/

/-- The `i`-th adjacent wire-crossing morphism in `S.Hom n n`. -/
def adjSym (S : PropObj.{v}) {n : ℕ} (i : Fin (n - 1)) : S.Hom n n :=
  castMor (by omega) (by omega)
    (S.tensor (S.tensor (S.id i.val) (S.sym 1 1)) (S.id (n - 2 - i.val)))

theorem adjSym_def (S : PropObj.{v}) {n : ℕ} (i : Fin (n - 1)) :
    S.adjSym i = castMor (by omega) (by omega)
      (S.tensor (S.tensor (S.id i.val) (S.sym 1 1)) (S.id (n - 2 - i.val))) :=
  rfl

@[simp]
theorem map_adjSym {S T : PropObj.{v}} (F : S ⟶ T) {n : ℕ} (i : Fin (n - 1)) :
    F.map (S.adjSym i) = T.adjSym i := by
  simp [adjSym]

@[simp]
theorem adjSym_comp_self (S : PropObj.{v}) {n : ℕ} (i : Fin (n - 1)) :
    S.comp (S.adjSym i) (S.adjSym i) = S.id n := by
  simp only [adjSym, castMor_comp, ← S.interchange, S.id_comp, S.sym_inv, S.tensor_id, castMor_id]

private theorem adjSym_eq_tensor_three (S : PropObj.{v}) {n a c : ℕ} (i : Fin (n - 1))
    (ha : a = i.val) (hc : c = n - 2 - i.val) :
    S.adjSym i = castMor (by omega) (by omega)
      (S.tensor (S.tensor (S.id a) (S.sym 1 1)) (S.id c)) := by
  subst ha; subst hc; rfl

theorem adjSym_comm (S : PropObj.{v}) {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    S.comp (S.adjSym i) (S.adjSym j) = S.comp (S.adjSym j) (S.adjSym i) := by
  set m := (i : ℕ) + (1 + 1)
  set b := (j : ℕ) - m
  set c := n - 2 - (j : ℕ)
  set r := n - 2 - (i : ℕ)
  have hr : b + (1 + 1) + c = r := by omega
  have hmr : m + r = n := by omega
  let f : S.Hom m m := S.tensor (S.id i.val) (S.sym 1 1)
  let g : S.Hom r r := castMor hr hr (S.tensor (S.tensor (S.id b) (S.sym 1 1)) (S.id c))
  have hi : S.adjSym i = castMor hmr hmr (S.tensor f (S.id r)) := rfl
  have hj : S.adjSym j = castMor hmr hmr (S.tensor (S.id m) g) := by
    rw [S.adjSym_eq_tensor_three j (a := m + b) (c := c) (by omega) rfl]
    dsimp only [g]
    rw [S.castMor_tensor_right, castMor_castMor]
    conv_lhs => rw [← S.tensor_id m b]
    rw [(castMor_eq_iff _ _ _ _).mp (S.tensor_assoc (S.id m) (S.id b) (S.sym 1 1)),
      S.castMor_tensor_left, castMor_castMor,
      (castMor_eq_iff _ _ _ _).mp
        (S.tensor_assoc (S.id m) (S.tensor (S.id b) (S.sym 1 1)) (S.id c)),
      castMor_castMor]
  rw [hi, hj, castMor_comp, castMor_comp, ← S.interchange, ← S.interchange,
    S.comp_id, S.id_comp, S.id_comp, S.comp_id]

private theorem sym_yang_baxter_one (S : PropObj.{v}) :
    let s₁ : S.Hom (1 + 1 + 1) (1 + 1 + 1) := S.tensor (S.sym 1 1) (S.id 1)
    let s₂ : S.Hom (1 + 1 + 1) (1 + 1 + 1) :=
      castMor (Nat.add_assoc 1 1 1).symm (Nat.add_assoc 1 1 1).symm
        (S.tensor (S.id 1) (S.sym 1 1))
    S.comp (S.comp s₁ s₂) s₁ = S.comp (S.comp s₂ s₁) s₂ := by
  intro s₁ s₂
  have hyb := BraidedCategory.yang_baxter (C := Obj S) ⟨1⟩ ⟨1⟩ ⟨1⟩
  have h1 := congrArg (fun f =>
      (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).hom ≫ f ≫ (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).inv) hyb
  have hs2 :
      ((α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).hom ≫
          ((⟨1⟩ : Obj S) ◁ (β_ (⟨1⟩ : Obj S) ⟨1⟩).hom) ≫
          (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).inv : S.Hom (1 + 1 + 1) (1 + 1 + 1)) = s₂ := by
    change S.comp (S.eqToHom (Nat.add_assoc 1 1 1))
      (S.comp (S.tensor (S.id 1) (S.sym 1 1)) (S.eqToHom (Nat.add_assoc 1 1 1).symm)) = s₂
    rw [comp_eqToHom, eqToHom_comp, castMor_castMor]
  have hlhs :
      ((α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).hom ≫
          ((α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).inv ≫
            (β_ (⟨1⟩ : Obj S) ⟨1⟩).hom ▷ ⟨1⟩ ≫
            (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).hom ≫
            ⟨1⟩ ◁ (β_ (⟨1⟩ : Obj S) ⟨1⟩).hom ≫
            (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).inv ≫
            (β_ (⟨1⟩ : Obj S) ⟨1⟩).hom ▷ ⟨1⟩ ≫
            (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).hom) ≫
          (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).inv) = S.comp (S.comp s₁ s₂) s₁ := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    change S.comp s₁ (S.comp _ (S.comp _ (S.comp _ s₁))) = S.comp (S.comp s₁ s₂) s₁
    rw [← hs2]; simp only [toCategory_comp, S.comp_assoc]
  have hrhs :
      ((α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).hom ≫
          (⟨1⟩ ◁ (β_ (⟨1⟩ : Obj S) ⟨1⟩).hom ≫
            (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).inv ≫
            (β_ (⟨1⟩ : Obj S) ⟨1⟩).hom ▷ ⟨1⟩ ≫
            (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).hom ≫
            ⟨1⟩ ◁ (β_ (⟨1⟩ : Obj S) ⟨1⟩).hom) ≫
          (α_ (⟨1⟩ : Obj S) ⟨1⟩ ⟨1⟩).inv) = S.comp (S.comp s₂ s₁) s₂ := by
    simp only [Category.assoc]
    change S.comp _ (S.comp _ (S.comp _ (S.comp s₁ (S.comp _ (S.comp _ _))))) =
      S.comp (S.comp s₂ s₁) s₂
    rw [← hs2]; simp only [toCategory_comp, S.comp_assoc]
  rw [hlhs, hrhs] at h1
  exact h1

theorem adjSym_braid (S : PropObj.{v}) {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    S.comp (S.comp (S.adjSym i) (S.adjSym j)) (S.adjSym i) =
      S.comp (S.comp (S.adjSym j) (S.adjSym i)) (S.adjSym j) := by
  set a := (i : ℕ)
  set c := n - 3 - a
  have h3 : a + (1 + 1 + 1) + c = n := by omega
  let s₁ : S.Hom (1 + 1 + 1) (1 + 1 + 1) := S.tensor (S.sym 1 1) (S.id 1)
  let s₂ : S.Hom (1 + 1 + 1) (1 + 1 + 1) :=
    castMor (Nat.add_assoc 1 1 1).symm (Nat.add_assoc 1 1 1).symm
      (S.tensor (S.id 1) (S.sym 1 1))
  have hi : S.adjSym i = castMor h3 h3 (S.tensor (S.tensor (S.id a) s₁) (S.id c)) := by
    rw [S.adjSym_eq_tensor_three i (a := a) (c := 1 + c) rfl (by omega)]
    dsimp only [s₁]
    rw [← S.tensor_assoc, S.castMor_tensor_left, castMor_castMor,
      (castMor_eq_iff (Nat.add_assoc (a + (1 + 1)) 1 c)
        (Nat.add_assoc (a + (1 + 1)) 1 c) _ _).mp (S.tensor_assoc _ _ _),
      S.tensor_id, castMor_castMor]
  have hj : S.adjSym j = castMor h3 h3 (S.tensor (S.tensor (S.id a) s₂) (S.id c)) := by
    rw [S.adjSym_eq_tensor_three j (a := a + 1) (c := c) h (by omega)]
    dsimp only [s₂]
    rw [S.castMor_tensor_right, S.castMor_tensor_left, castMor_castMor,
      ← S.tensor_assoc, S.castMor_tensor_left, castMor_castMor, S.tensor_id]
  rw [hi, hj]
  simp only [castMor_comp, ← S.interchange, S.id_comp]
  rw [S.sym_yang_baxter_one]

/-- Endomorphisms of `n` in a PROP `S` with compositional (right-to-left) multiplication
`(g * f) = S.comp f g`, matching permutation multiplication in `Equiv.Perm (Fin n)`. -/
@[ext]
structure EndComp (S : PropObj.{v}) (n : ℕ) : Type v where
  /-- The underlying PROP endomorphism `n → n`. -/
  val : S.Hom n n

instance instMonoidEndComp (S : PropObj.{v}) (n : ℕ) : Monoid (EndComp S n) where
  one := ⟨S.id n⟩
  mul g f := ⟨S.comp f.val g.val⟩
  one_mul f := by ext; exact S.comp_id f.val
  mul_one f := by ext; exact S.id_comp f.val
  mul_assoc h g f := by ext; exact (S.comp_assoc f.val g.val h.val).symm

@[simp]
theorem endComp_one_val (S : PropObj.{v}) (n : ℕ) : ((1 : EndComp S n).val) = S.id n :=
  rfl

@[simp]
theorem endComp_mul_val (S : PropObj.{v}) (n : ℕ) (g f : EndComp S n) :
    (g * f).val = S.comp f.val g.val :=
  rfl

/-- Adjacent wire-crossing morphisms satisfy the Coxeter presentation relations of type `A`. -/
theorem isLiftable_adjSym (S : PropObj.{v}) (n : ℕ) :
    (CoxeterMatrix.A (n - 1)).IsLiftable
      (fun i : Fin (n - 1) => (⟨S.adjSym i⟩ : EndComp S n)) := by
  intro i j
  have hsq : ∀ k : Fin (n - 1), (⟨S.adjSym k⟩ : EndComp S n) * ⟨S.adjSym k⟩ = 1 :=
    fun k => EndComp.ext (S.adjSym_comp_self k)
  change ((⟨S.adjSym i⟩ : EndComp S n) * ⟨S.adjSym j⟩) ^
    (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 1
  split_ifs with h1 h2
  · subst h1; simpa using hsq i
  · have hbr : (⟨S.adjSym i⟩ : EndComp S n) * ⟨S.adjSym j⟩ * ⟨S.adjSym i⟩ =
        ⟨S.adjSym j⟩ * ⟨S.adjSym i⟩ * ⟨S.adjSym j⟩ := by
      apply EndComp.ext
      simp only [endComp_mul_val, ← S.comp_assoc]
      rcases h2 with hji | hij
      · exact (S.adjSym_braid hji).symm
      · exact S.adjSym_braid hij
    calc ((⟨S.adjSym i⟩ : EndComp S n) * ⟨S.adjSym j⟩) ^ 3
        = ((⟨S.adjSym i⟩ : EndComp S n) * ⟨S.adjSym j⟩ * ⟨S.adjSym i⟩) *
            (⟨S.adjSym j⟩ * ⟨S.adjSym i⟩ * ⟨S.adjSym j⟩) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = ((⟨S.adjSym j⟩ : EndComp S n) * ⟨S.adjSym i⟩ * ⟨S.adjSym j⟩) *
            (⟨S.adjSym j⟩ * ⟨S.adjSym i⟩ * ⟨S.adjSym j⟩) := by rw [hbr]
      _ = ⟨S.adjSym j⟩ * (⟨S.adjSym i⟩ * ((⟨S.adjSym j⟩ * ⟨S.adjSym j⟩) *
            (⟨S.adjSym i⟩ * ⟨S.adjSym j⟩))) := by simp only [mul_assoc]
      _ = ⟨S.adjSym j⟩ * ((⟨S.adjSym i⟩ * ⟨S.adjSym i⟩) * ⟨S.adjSym j⟩) := by
          rw [hsq j, one_mul, mul_assoc]
      _ = 1 := by rw [hsq i, one_mul, hsq j]
  · have hcomm : (⟨S.adjSym i⟩ : EndComp S n) * ⟨S.adjSym j⟩ =
        ⟨S.adjSym j⟩ * ⟨S.adjSym i⟩ := by
      apply EndComp.ext
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => h1 (Fin.ext h)
      rcases (show (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i by omega) with hij | hji
      · exact (S.adjSym_comm hij).symm
      · exact S.adjSym_comm hji
    calc ((⟨S.adjSym i⟩ : EndComp S n) * ⟨S.adjSym j⟩) ^ 2
        = ((⟨S.adjSym i⟩ : EndComp S n) * ⟨S.adjSym j⟩) * (⟨S.adjSym j⟩ * ⟨S.adjSym i⟩) := by
          rw [pow_two, hcomm]
      _ = ⟨S.adjSym i⟩ * ((⟨S.adjSym j⟩ * ⟨S.adjSym j⟩) * ⟨S.adjSym i⟩) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hsq j, one_mul, hsq i]

/-- The canonical monoid homomorphism from `Equiv.Perm (Fin n)` into `EndComp S n`. -/
noncomputable def ofPermHom (S : PropObj.{v}) (n : ℕ) : Equiv.Perm (Fin n) →* EndComp S n :=
  (TauCeti.permCoxeterSystem n).lift ⟨fun i => ⟨S.adjSym i⟩, isLiftable_adjSym S n⟩

theorem ofPermHom_def (S : PropObj.{v}) (n : ℕ) :
    S.ofPermHom n =
      (TauCeti.permCoxeterSystem n).lift ⟨fun i => ⟨S.adjSym i⟩, isLiftable_adjSym S n⟩ :=
  rfl

/-- The canonical action of a permutation `e : Equiv.Perm (Fin n)` as a morphism in `S`. -/
noncomputable def ofPerm (S : PropObj.{v}) {n : ℕ} (e : Equiv.Perm (Fin n)) : S.Hom n n :=
  (S.ofPermHom n e).val

theorem ofPerm_def (S : PropObj.{v}) {n : ℕ} (e : Equiv.Perm (Fin n)) :
    S.ofPerm e = (S.ofPermHom n e).val :=
  rfl

@[simp]
theorem ofPerm_one (S : PropObj.{v}) (n : ℕ) : S.ofPerm (1 : Equiv.Perm (Fin n)) = S.id n :=
  congrArg EndComp.val (map_one (S.ofPermHom n))

@[simp]
theorem ofPerm_mul (S : PropObj.{v}) {n : ℕ} (e₁ e₂ : Equiv.Perm (Fin n)) :
    S.ofPerm (e₂ * e₁) = S.comp (S.ofPerm e₁) (S.ofPerm e₂) :=
  congrArg EndComp.val (map_mul (S.ofPermHom n) e₂ e₁)

@[simp]
theorem ofPerm_transposition (S : PropObj.{v}) {n : ℕ} (i : Fin (n - 1)) :
    S.ofPerm (TauCeti.BraidGroup.transposition i) = S.adjSym i := by
  rw [ofPerm_def, ofPermHom_def, ← TauCeti.permCoxeterSystem_simple,
    CoxeterSystem.lift_apply_simple]

@[simp]
theorem ofPerm_inv (S : PropObj.{v}) {n : ℕ} (e : Equiv.Perm (Fin n)) :
    S.comp (S.ofPerm e) (S.ofPerm e⁻¹) = S.id n := by
  rw [← S.ofPerm_mul, inv_mul_cancel, S.ofPerm_one]

@[simp]
theorem ofPerm_inv_left (S : PropObj.{v}) {n : ℕ} (e : Equiv.Perm (Fin n)) :
    S.comp (S.ofPerm e⁻¹) (S.ofPerm e) = S.id n := by
  rw [← S.ofPerm_mul, mul_inv_cancel, S.ofPerm_one]

end PropObj

/-- Naturality of `ofPerm` with respect to PROP morphisms. -/
@[simp]
theorem PropHom.map_ofPerm {S T : PropObj.{v}} (F : S ⟶ T) {n : ℕ}
    (e : Equiv.Perm (Fin n)) : F.map (S.ofPerm e) = T.ofPerm e := by
  let FEnd : PropObj.EndComp S n →* PropObj.EndComp T n :=
    { toFun := fun x => ⟨F.map x.val⟩
      map_one' := PropObj.EndComp.ext (F.map_id n)
      map_mul' := fun g f => PropObj.EndComp.ext (F.map_comp f.val g.val) }
  have hhom : FEnd.comp (S.ofPermHom n) = T.ofPermHom n := by
    apply (TauCeti.permCoxeterSystem n).ext_simple
    intro i
    apply PropObj.EndComp.ext
    simp only [MonoidHom.comp_apply, FEnd, MonoidHom.coe_mk, OneHom.coe_mk,
      TauCeti.permCoxeterSystem_simple]
    change F.map (S.ofPerm (TauCeti.BraidGroup.transposition i)) =
      T.ofPerm (TauCeti.BraidGroup.transposition i)
    rw [S.ofPerm_transposition, T.ofPerm_transposition, PropObj.map_adjSym]
  exact congrArg (fun φ : Equiv.Perm (Fin n) →* PropObj.EndComp T n => (φ e).val) hhom

end

end CategoryTheory

