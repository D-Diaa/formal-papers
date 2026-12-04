module

public import PaperLib.ModelTheory.MultiSorted.Basic

/-!
# Many-Sorted Products, Congruences, and Quotient Structures

This module develops indexed and binary Cartesian products of multi-sorted first-order structures,
universal cone equivalences, diagonal strong embeddings, coordinatewise term evaluation and atomic
satisfaction, the complete lattice of sort-indexed congruences, strong congruences and strong
homomorphisms, constructive quotient structures (allowing empty sort carriers without choice or
nonemptiness hypotheses), universal quotient factoring, and the First Isomorphism Theorem over an
arbitrary sort type `S : Type w`.

## Main declarations

- `FirstOrder.MSLanguage.MSPi`, `FirstOrder.MSLanguage.MSProd`,
  `FirstOrder.MSLanguage.Hom.proj`, `FirstOrder.MSLanguage.Hom.pi`,
  `FirstOrder.MSLanguage.Hom.piEquiv`, `FirstOrder.MSLanguage.Hom.fst`,
  `FirstOrder.MSLanguage.Hom.snd`, `FirstOrder.MSLanguage.Hom.prod`,
  `FirstOrder.MSLanguage.Hom.prodEquiv`, `FirstOrder.MSLanguage.Embedding.diagPi`,
  `FirstOrder.MSLanguage.Embedding.diagProd`: indexed and binary product structures, projections,
  universal mapping bijections, and diagonal strong embeddings.
- `FirstOrder.MSLanguage.MSTerm.realize_pi_apply`,
  `FirstOrder.MSLanguage.MSBoundedFormula.realize_pi_iff_of_isAtomic`,
  `FirstOrder.MSLanguage.MSBoundedFormula.realize_pi_iff_of_isAtomic_or_bot`: coordinatewise term
  evaluation and atomic bounded-formula satisfaction in Cartesian products.
- `FirstOrder.MSLanguage.MSCongruence`, `FirstOrder.MSLanguage.MSCongruence.instCompleteLattice`,
  `FirstOrder.MSLanguage.MSCongruence.IsStrong`, `FirstOrder.MSLanguage.MSCongruence.Quotient`,
  `FirstOrder.MSLanguage.MSCongruence.mkHom`, `FirstOrder.MSLanguage.MSCongruence.lift`,
  `FirstOrder.MSLanguage.MSCongruence.liftEquiv`: complete lattice of sort-indexed congruences,
  strong congruences, quotient structures, and universal quotient factoring.
- `FirstOrder.MSLanguage.Hom.IsStrong`, `FirstOrder.MSLanguage.Hom.kerCongruence`,
  `FirstOrder.MSLanguage.Hom.IsStrong.isStrong_kerCongruence`,
  `FirstOrder.MSLanguage.Hom.quotientKerEmbedding`,
  `FirstOrder.MSLanguage.Hom.quotientKerEquivOfSurjective`: strong homomorphisms, kernel
  congruences, and the First Isomorphism Theorem.
-/

@[expose] public section

section Products

/- Explicit universe variables parameterize symbol, sort, index, variable, and carrier universes. -/
universe u v w w₁ w₂ w₃ z z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage
variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Sort-indexed Cartesian product carrier `∏ i : I, M i` of an `I`-indexed family of multi-sorted
carriers `M : I → S → Type w₁`, defined as a standalone constant so `MSStructure` synthesis never
loops on bare dependent function types. -/
def MSPi (I : Type z) (M : I → S → Type w₁) (s : S) : Type (max z w₁) := ∀ i : I, M i s

/-- Definitional unfolding of `MSPi I M s`. -/
lemma msPi_def (I : Type z) (M : I → S → Type w₁) (s : S) : MSPi I M s = ∀ i : I, M i s := rfl

namespace MSPi

variable {I : Type z} {M : I → S → Type w₁}

/-- Extensionality for elements of `MSPi I M s`. -/
@[ext] lemma ext {s : S} {x y : MSPi I M s} (h : ∀ i, x i = y i) : x = y := funext h

/-- Coordinatewise multi-sorted `L`-structure on the indexed Cartesian product `MSPi I M`. -/
instance instMSStructure [∀ i, L.MSStructure (M i)] : L.MSStructure (MSPi I M) where
  funMap f a i := MSStructure.funMap f (fun k ↦ a k i)
  relMap r := { a | ∀ i, (fun k ↦ a k i) ∈ MSStructure.relMap r }

/-- Function interpretation in `MSPi I M` evaluates coordinatewise at each index `i`. -/
@[simp, grind =] lemma funMap_apply [∀ i, L.MSStructure (M i)] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (a : ∀ k, MSPi I M (σ k)) (i : I) :
    MSStructure.funMap (M := MSPi I M) f a i = MSStructure.funMap f (fun k ↦ a k i) := rfl

/-- Relation membership in `MSPi I M` holds iff it holds coordinatewise at every index `i`. -/
@[grind =] lemma mem_relMap_iff [∀ i, L.MSStructure (M i)] {n : ℕ} {σ : Fin n → S}
    (r : L.Relations n σ) (a : ∀ k, MSPi I M (σ k)) :
    a ∈ MSStructure.relMap (M := MSPi I M) r ↔
      ∀ i, (fun k ↦ a k i) ∈ MSStructure.relMap r := Iff.rfl

end MSPi

/-- Sort-indexed binary product carrier `M × N` of two multi-sorted carriers `M : S → Type w₁` and
`N : S → Type w₂`. -/
def MSProd (M : S → Type w₁) (N : S → Type w₂) (s : S) : Type (max w₁ w₂) := M s × N s

/-- Definitional unfolding of `MSProd M N s`. -/
lemma msProd_def (M : S → Type w₁) (N : S → Type w₂) (s : S) : MSProd M N s = (M s × N s) := rfl

namespace MSProd

variable {M : S → Type w₁} {N : S → Type w₂}

/-- Extensionality for elements of `MSProd M N s`. -/
@[ext] lemma ext {s : S} {x y : MSProd M N s} (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) : x = y :=
  Prod.ext h₁ h₂

/-- Coordinatewise multi-sorted `L`-structure on the binary product `MSProd M N`. -/
instance instMSStructure [L.MSStructure M] [L.MSStructure N] : L.MSStructure (MSProd M N) where
  funMap f a :=
    (MSStructure.funMap f (fun k ↦ (a k).1), MSStructure.funMap f (fun k ↦ (a k).2))
  relMap r :=
    { a | (fun k ↦ (a k).1) ∈ MSStructure.relMap r ∧ (fun k ↦ (a k).2) ∈ MSStructure.relMap r }

/-- Function interpretation in `MSProd M N` acts coordinatewise on first and second components. -/
@[simp, grind =] lemma funMap_apply [L.MSStructure M] [L.MSStructure N] {n : ℕ}
    {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (a : ∀ k, MSProd M N (σ k)) :
    MSStructure.funMap (M := MSProd M N) f a =
      (MSStructure.funMap f (fun k ↦ (a k).1), MSStructure.funMap f (fun k ↦ (a k).2)) := rfl

/-- Relation membership in `MSProd M N` holds iff it holds in both `M` and `N`. -/
@[simp, grind =] lemma mem_relMap_iff [L.MSStructure M] [L.MSStructure N] {n : ℕ}
    {σ : Fin n → S} (r : L.Relations n σ) (a : ∀ k, MSProd M N (σ k)) :
    a ∈ MSStructure.relMap (M := MSProd M N) r ↔
      (fun k ↦ (a k).1) ∈ MSStructure.relMap r ∧ (fun k ↦ (a k).2) ∈ MSStructure.relMap r :=
  Iff.rfl

end MSProd

namespace Hom

section IndexedProduct

variable {I : Type z} {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)]

/-- `i`-th coordinate projection `L`-homomorphism `MSPi I M →[L] M i`. -/
def proj (i : I) : MSPi I M →[L] M i := ⟨fun _ x ↦ x i, fun _ _ ↦ rfl, fun _ _ ha ↦ ha i⟩

/-- Application of `Hom.proj i` evaluates at coordinate `i`. -/
@[simp, grind =] lemma proj_apply (i : I) (s : S) (x : MSPi I M s) :
    proj (L := L) (M := M) i s x = x i := rfl

section Universal

variable {P : S → Type w₂} [L.MSStructure P]

/-- Universal cone `L`-homomorphism `P →[L] MSPi I M` induced by a family `∀ i, P →[L] M i`. -/
def pi (f : ∀ i, P →[L] M i) : P →[L] MSPi I M :=
  ⟨fun s p i ↦ f i s p, fun sym p ↦ MSPi.ext fun i ↦ (f i).map_fun sym p,
    fun r p hp i ↦ (f i).map_rel r p hp⟩

/-- Application of `Hom.pi f` at `p` and coordinate `i` equals `f i s p`. -/
@[simp, grind =] lemma pi_apply (f : ∀ i, P →[L] M i) (s : S) (p : P s) (i : I) :
    pi f s p i = f i s p := rfl

/-- Composing the `i`-th coordinate projection with `Hom.pi f` recovers `f i`. -/
@[simp, grind =] theorem proj_comp_pi (f : ∀ i, P →[L] M i) (i : I) :
    (proj i).comp (pi f) = f i := by ext; rfl

/-- Every `L`-homomorphism into `MSPi I M` is uniquely reconstructed from its projections. -/
@[simp] theorem pi_proj_comp (g : P →[L] MSPi I M) :
    pi (fun i ↦ (proj i).comp g) = g := by ext; rfl

/-- Universal mapping equivalence between `L`-homomorphisms `P →[L] MSPi I M` and indexed families
`∀ i, P →[L] M i`. -/
@[simps] def piEquiv : (P →[L] MSPi I M) ≃ (∀ i, P →[L] M i) where
  toFun g i := (proj i).comp g
  invFun := pi
  left_inv := pi_proj_comp
  right_inv f := funext (proj_comp_pi f)

end Universal

end IndexedProduct

section BinaryProduct

variable {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]

/-- First binary projection `L`-homomorphism `MSProd M N →[L] M`. -/
def fst : MSProd M N →[L] M := ⟨fun _ x ↦ x.1, fun _ _ ↦ rfl, fun _ _ ha ↦ ha.1⟩

/-- Application of `Hom.fst` projects onto the first coordinate. -/
@[simp, grind =] lemma fst_apply (s : S) (x : MSProd M N s) :
    fst (L := L) (M := M) (N := N) s x = x.1 := rfl

/-- Second binary projection `L`-homomorphism `MSProd M N →[L] N`. -/
def snd : MSProd M N →[L] N := ⟨fun _ x ↦ x.2, fun _ _ ↦ rfl, fun _ _ ha ↦ ha.2⟩

/-- Application of `Hom.snd` projects onto the second coordinate. -/
@[simp, grind =] lemma snd_apply (s : S) (x : MSProd M N s) :
    snd (L := L) (M := M) (N := N) s x = x.2 := rfl

section Universal

variable {P : S → Type w₃} [L.MSStructure P]

/-- Binary pairing `L`-homomorphism `P →[L] MSProd M N` induced by `f : P →[L] M` and
`g : P →[L] N`. -/
def prod (f : P →[L] M) (g : P →[L] N) : P →[L] MSProd M N :=
  ⟨fun s p ↦ (f s p, g s p), fun sym p ↦ MSProd.ext (f.map_fun sym p) (g.map_fun sym p),
    fun r p hp ↦ ⟨f.map_rel r p hp, g.map_rel r p hp⟩⟩

/-- Application of `Hom.prod f g` pairs `f s p` and `g s p`. -/
@[simp, grind =] lemma prod_apply (f : P →[L] M) (g : P →[L] N) (s : S) (p : P s) :
    prod f g s p = (f s p, g s p) := rfl

/-- Composing `Hom.fst` with `Hom.prod f g` recovers `f`. -/
@[simp, grind =] theorem fst_comp_prod (f : P →[L] M) (g : P →[L] N) :
    fst.comp (prod f g) = f := by ext; rfl

/-- Composing `Hom.snd` with `Hom.prod f g` recovers `g`. -/
@[simp, grind =] theorem snd_comp_prod (f : P →[L] M) (g : P →[L] N) :
    snd.comp (prod f g) = g := by ext; rfl

/-- Every `L`-homomorphism into `MSProd M N` equals the pairing of its two projections. -/
@[simp] theorem prod_fst_snd_comp (h : P →[L] MSProd M N) :
    prod (fst.comp h) (snd.comp h) = h := by ext <;> rfl

/-- Universal mapping equivalence between `L`-homomorphisms `P →[L] MSProd M N` and pairs in
`(P →[L] M) × (P →[L] N)`. -/
@[simps] def prodEquiv : (P →[L] MSProd M N) ≃ (P →[L] M) × (P →[L] N) where
  toFun h := (fst.comp h, snd.comp h)
  invFun fg := prod fg.1 fg.2
  left_inv := prod_fst_snd_comp
  right_inv fg := Prod.ext (fst_comp_prod fg.1 fg.2) (snd_comp_prod fg.1 fg.2)

end Universal

end BinaryProduct

end Hom

namespace Embedding

variable {M : S → Type w₁} [L.MSStructure M]

/-- Diagonal strong `L`-embedding `M ↪[L] MSPi I (fun _ ↦ M)` over a nonempty index type `I`. -/
def diagPi {I : Type z} [Nonempty I] : M ↪[L] MSPi I (fun _ ↦ M) where
  toEmbedding _ := ⟨fun x _ ↦ x, fun _ _ h ↦ let ⟨i₀⟩ := ‹Nonempty I›; congrFun h i₀⟩
  map_fun' _ _ := rfl
  map_rel' _ _ := let ⟨i₀⟩ := ‹Nonempty I›; ⟨fun h ↦ h i₀, fun hx _ ↦ hx⟩

/-- Evaluation of `diagPi` produces the constant family `fun _ ↦ x`. -/
@[simp, grind =] lemma diagPi_apply {I : Type z} [Nonempty I] (s : S) (x : M s) (i : I) :
    diagPi (L := L) (I := I) (M := M) s x i = x := rfl

/-- Projecting `diagPi` onto coordinate `i` recovers `Hom.id L M`. -/
@[simp] lemma proj_comp_diagPi_toHom {I : Type z} [Nonempty I] (i : I) :
    (Hom.proj i).comp (diagPi (L := L) (I := I) (M := M)).toHom = Hom.id L M := by ext; rfl

/-- Diagonal strong `L`-embedding `M ↪[L] MSProd M M`. -/
def diagProd : M ↪[L] MSProd M M where
  toEmbedding _ := ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  map_fun' _ _ := rfl
  map_rel' _ _ := and_self_iff

/-- Evaluation of `diagProd` sends `x` to `(x, x)`. -/
@[simp, grind =] lemma diagProd_apply (s : S) (x : M s) :
    diagProd (L := L) (M := M) s x = (x, x) := rfl

/-- First projection of `diagProd` recovers `Hom.id L M`. -/
@[simp] lemma fst_comp_diagProd_toHom :
    Hom.fst.comp (diagProd (L := L) (M := M)).toHom = Hom.id L M := by ext; rfl

/-- Second projection of `diagProd` recovers `Hom.id L M`. -/
@[simp] lemma snd_comp_diagProd_toHom :
    Hom.snd.comp (diagProd (L := L) (M := M)).toHom = Hom.id L M := by ext; rfl

end Embedding

/-- Term evaluation in `MSPi I M` commutes coordinatewise with evaluation at each index `i : I`. -/
@[simp, grind =] theorem MSTerm.realize_pi_apply {I : Type z} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] {α : S → Type z₁} (v : ∀ s, α s → MSPi I M s)
    {s : S} (t : L.MSTerm α s) (i : I) :
    t.realize v i = t.realize (M := M i) (fun r a ↦ v r a i) :=
  ((Hom.proj (L := L) (M := M) i).realize_term v t).symm

/-- Term evaluation in `MSProd M N` splits into coordinate evaluations in `M` and `N`. -/
@[simp, grind =] theorem MSTerm.realize_prod {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {α : S → Type z₁} (v : ∀ s, α s → MSProd M N s)
    {s : S} (t : L.MSTerm α s) :
    t.realize v =
      (t.realize (M := M) (fun r a ↦ (v r a).1), t.realize (M := N) (fun r a ↦ (v r a).2)) :=
  MSProd.ext ((Hom.fst (L := L) (M := M) (N := N)).realize_term v t).symm
    ((Hom.snd (L := L) (M := M) (N := N)).realize_term v t).symm

/-- Every atomic bounded formula (sorted term equality or relation application) is satisfied in
`MSPi I M` if and only if it is satisfied coordinatewise in every factor `M i` (holding for all
index types `I`, including empty index types). -/
theorem MSBoundedFormula.realize_pi_iff_of_isAtomic {I : Type z} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsAtomic)
    (v : ∀ s, α s → MSPi I M s) (xs : ∀ ⦃s⦄, BVar Γ s → MSPi I M s) :
    φ.Realize v xs ↔
      ∀ i : I, φ.Realize (M := M i) (fun r a ↦ v r a i) (fun ⦃_⦄ u ↦ xs u i) := by
  have hterm : ∀ {s : S} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) (i : I),
      t.realize (M := MSPi I M) (fun r ↦ Sum.elim (v r) (@xs r)) i =
        t.realize (M := M i) (fun r ↦ Sum.elim (fun a ↦ v r a i) (fun u ↦ xs u i)) := by
    intro _ t i
    rw [MSTerm.realize_pi_apply]; congr 1; funext r x; cases x <;> rfl
  rcases MSBoundedFormula.isAtomic_iff.mp hφ with ⟨s, t₁, t₂, rfl⟩ | ⟨n, σ, R, ts, rfl⟩
  · simp only [MSBoundedFormula.realize_equal, MSPi.ext_iff, hterm]
  · simp only [MSBoundedFormula.realize_rel, MSPi.mem_relMap_iff, hterm]

/-- Over a nonempty index type `I`, every bounded formula that is either atomic or `⊥` is
satisfied in `MSPi I M` if and only if it is satisfied coordinatewise in every factor `M i`. -/
theorem MSBoundedFormula.realize_pi_iff_of_isAtomic_or_bot {I : Type z} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] [Nonempty I] {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsAtomic ∨ φ = ⊥)
    (v : ∀ s, α s → MSPi I M s) (xs : ∀ ⦃s⦄, BVar Γ s → MSPi I M s) :
    φ.Realize v xs ↔
      ∀ i : I, φ.Realize (M := M i) (fun r a ↦ v r a i) (fun ⦃_⦄ u ↦ xs u i) := by
  rcases hφ with hat | rfl
  · exact MSBoundedFormula.realize_pi_iff_of_isAtomic hat v xs
  · let ⟨i₀⟩ := ‹Nonempty I›
    simp only [MSBoundedFormula.realize_bot]
    exact ⟨False.elim, fun h ↦ h i₀⟩

end FirstOrder.MSLanguage

end Products

section CongruencesAndQuotients

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ z z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage
variable {S : Type w}

/-- Sort-indexed `L`-congruence on a multi-sorted `L`-structure `M` (allowing empty sort carriers
unconditionally), bundling an equivalence relation on each sort carrier `M s` compatible with all
function symbols of `L`. -/
@[ext] structure MSCongruence (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] : Type (max w w₁) where
  /-- Constructs an `MSCongruence` from a sort-indexed family of `Setoid`s compatible with
  function symbols. -/
  ofSetoid ::
  /-- Underlying equivalence relation (`Setoid`) on each sort carrier `M s`. -/
  toSetoid : ∀ s, Setoid (M s)
  /-- Compatibility of `toSetoid` with every `n`-ary function symbol of `L`. -/
  map_fun' : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) {x y : ∀ k, M (σ k)},
    (∀ k, (toSetoid (σ k)).r (x k) (y k)) →
      (toSetoid s).r (MSStructure.funMap f x) (MSStructure.funMap f y)

namespace MSCongruence

variable {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} [L.MSStructure M]

/-- Underlying sort-indexed binary relation of an `L`-congruence `C`. -/
def Rel (C : L.MSCongruence M) (s : S) (x y : M s) : Prop := (C.toSetoid s).r x y

/-- Definitional unfolding of `MSCongruence.Rel`. -/
lemma rel_def (C : L.MSCongruence M) (s : S) (x y : M s) :
    C.Rel s x y ↔ (C.toSetoid s).r x y := Iff.rfl

/-- Extensionality of congruences via sortwise relation equivalence. -/
lemma ext_rel {C₁ C₂ : L.MSCongruence M} (h : ∀ s x y, C₁.Rel s x y ↔ C₂.Rel s x y) : C₁ = C₂ :=
  MSCongruence.ext (funext fun s ↦ Setoid.ext (h s))

/-- Two congruences are equal iff their underlying sortwise relations are equivalent. -/
lemma ext_rel_iff {C₁ C₂ : L.MSCongruence M} :
    C₁ = C₂ ↔ ∀ s x y, C₁.Rel s x y ↔ C₂.Rel s x y :=
  ⟨fun h ↦ h ▸ fun _ _ _ ↦ Iff.rfl, ext_rel⟩

/-- Reflexivity of `C.Rel s` on each sort `s : S`. -/
@[refl, simp] theorem refl (C : L.MSCongruence M) (s : S) (x : M s) : C.Rel s x x :=
  (C.toSetoid s).refl' x

/-- Symmetry of `C.Rel s` on each sort `s : S`. -/
@[symm] theorem symm (C : L.MSCongruence M) {s : S} {x y : M s} (h : C.Rel s x y) : C.Rel s y x :=
  (C.toSetoid s).symm' h

/-- Transitivity of `C.Rel s` on each sort `s : S`. -/
@[trans] theorem trans (C : L.MSCongruence M) {s : S} {x y z : M s}
    (hxy : C.Rel s x y) (hyz : C.Rel s y z) : C.Rel s x z :=
  (C.toSetoid s).trans' hxy hyz

/-- Function interpretations preserve componentwise `C`-equivalence. -/
theorem map_fun (C : L.MSCongruence M) {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) {x y : ∀ k, M (σ k)} (h : ∀ k, C.Rel (σ k) (x k) (y k)) :
    C.Rel s (MSStructure.funMap f x) (MSStructure.funMap f y) :=
  C.map_fun' f h

/-- Multi-sorted term evaluation preserves sortwise `C`-congruent valuations. -/
theorem realize_term_rel (C : L.MSCongruence M) {α : S → Type z₁}
    {v₁ v₂ : ∀ s, α s → M s} (hv : ∀ s a, C.Rel s (v₁ s a) (v₂ s a))
    {s : S} (t : L.MSTerm α s) : C.Rel s (t.realize v₁) (t.realize v₂) := by
  induction t with | var a => exact hv _ a | func f _ ih => exact C.map_fun f ih

/-- Congruences on `M` are ordered by sortwise relation inclusion. -/
instance instPartialOrder : PartialOrder (L.MSCongruence M) :=
  PartialOrder.lift MSCongruence.toSetoid (fun _ _ h ↦ MSCongruence.ext h)

/-- Order relation `C₁ ≤ C₂` holds iff `C₁.Rel` implies `C₂.Rel` at every sort. -/
@[grind =] lemma le_iff {C₁ C₂ : L.MSCongruence M} :
    C₁ ≤ C₂ ↔ ∀ s x y, C₁.Rel s x y → C₂.Rel s x y :=
  ⟨fun h s _ _ hxy ↦ h s hxy, fun h s _ _ hxy ↦ h s _ _ hxy⟩

/-- Discrete bottom `L`-congruence on `M`, given by sortwise equality. -/
protected def bot : L.MSCongruence M :=
  ⟨fun _ ↦ ⊥, fun {_ _ _} f {_ _} h ↦ congrArg (MSStructure.funMap f) (funext h)⟩

/-- Indiscrete top `L`-congruence on `M`, relating all pairs in every sort. -/
protected def top : L.MSCongruence M := ⟨fun _ ↦ ⊤, fun {_ _ _} _ {_ _} _ ↦ trivial⟩

/-- Binary infimum (sortwise intersection) of two `L`-congruences on `M`. -/
protected def inf (C₁ C₂ : L.MSCongruence M) : L.MSCongruence M :=
  ⟨fun s ↦ C₁.toSetoid s ⊓ C₂.toSetoid s,
    fun {_ _ _} f {_ _} h ↦ ⟨C₁.map_fun f (fun k ↦ (h k).1), C₂.map_fun f (fun k ↦ (h k).2)⟩⟩

/-- Infimum (sortwise intersection) of an arbitrary set of `L`-congruences on `M`. -/
protected def sInf (𝒞 : Set (L.MSCongruence M)) : L.MSCongruence M where
  toSetoid s :=
    { r := fun x y ↦ ∀ C ∈ 𝒞, C.Rel s x y
      iseqv := ⟨fun x C _ ↦ C.refl s x, fun h C hC ↦ C.symm (h C hC),
        fun h₁ h₂ C hC ↦ C.trans (h₁ C hC) (h₂ C hC)⟩ }
  map_fun' {_ _ _} f {_ _} h C hC := C.map_fun f (fun k ↦ h k C hC)

variable (L) in
/-- Congruence on `M` generated by a sort-indexed family of binary relations `E`. -/
def closure (E : ∀ s, M s → M s → Prop) : L.MSCongruence M :=
  MSCongruence.sInf { C : L.MSCongruence M | E ≤ C.Rel }

/-- Generated congruence `closure L E` lies below `C` iff `E ≤ C.Rel`. -/
@[grind =] lemma closure_le {E : ∀ s, M s → M s → Prop} {C : L.MSCongruence M} :
    closure L E ≤ C ↔ E ≤ C.Rel :=
  ⟨fun h s x y hE ↦ le_iff.mp h s x y (fun _ hD ↦ hD s x y hE),
    fun h ↦ le_iff.mpr fun _ _ _ hC ↦ hC C h⟩

/-- Every relation family `E` is contained in its generated congruence `(closure L E).Rel`. -/
lemma le_closure (E : ∀ s, M s → M s → Prop) : E ≤ (closure L E).Rel := closure_le.mp le_rfl

variable (L M) in
/-- Galois insertion between `MSCongruence.closure L` and `MSCongruence.Rel`. -/
def gi : GaloisInsertion (closure L : (∀ s, M s → M s → Prop) → L.MSCongruence M)
    MSCongruence.Rel :=
  ⟨fun E _ ↦ closure L E, fun _ _ ↦ closure_le, fun C ↦ le_closure C.Rel, fun _ _ ↦ rfl⟩

/-- `L.MSCongruence M` forms a complete lattice with discrete bottom, indiscrete top, and sortwise
intersection infima. -/
instance instCompleteLattice : CompleteLattice (L.MSCongruence M) :=
  { (gi L M).liftCompleteLattice with
    bot := MSCongruence.bot
    bot_le := fun C s x _ h ↦ h ▸ C.refl s x
    top := MSCongruence.top
    le_top := fun _ _ _ _ _ ↦ trivial
    inf := MSCongruence.inf
    inf_le_left := fun _ _ _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ _ _ h ↦ h.2
    le_inf := fun _ _ _ h₁ h₂ s _ _ h ↦ ⟨h₁ s h, h₂ s h⟩
    sInf := MSCongruence.sInf
    isGLB_sInf := fun _ ↦ ⟨fun _ hC _ _ _ h ↦ h _ hC, fun _ hD s _ _ hx _ hC ↦ hD hC s hx⟩ }

/-- `L.MSCongruence M` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (L.MSCongruence M) := ⟨⊥⟩

/-- The bottom congruence relates two elements of sort `s` iff they are equal. -/
@[simp, grind =] theorem bot_rel_iff {s : S} {x y : M s} :
    (⊥ : L.MSCongruence M).Rel s x y ↔ x = y := Iff.rfl

/-- The top congruence relates every pair of elements in every sort. -/
@[simp, grind =] theorem top_rel {s : S} {x y : M s} :
    (⊤ : L.MSCongruence M).Rel s x y ↔ True := Iff.rfl

/-- Binary infimum of congruences is computed by sortwise conjunction. -/
@[simp, grind =] theorem inf_rel_iff (C₁ C₂ : L.MSCongruence M) {s : S} {x y : M s} :
    (C₁ ⊓ C₂).Rel s x y ↔ C₁.Rel s x y ∧ C₂.Rel s x y := Iff.rfl

/-- Infimum of a set of congruences is computed by sortwise intersection. -/
@[grind =] theorem sInf_rel_iff (𝒞 : Set (L.MSCongruence M)) {s : S} {x y : M s} :
    (sInf 𝒞).Rel s x y ↔ ∀ C ∈ 𝒞, C.Rel s x y := Iff.rfl

/-- Indexed infimum of congruences is computed by sortwise intersection. -/
@[grind =] theorem iInf_rel_iff {ι : Sort*} (C : ι → L.MSCongruence M) {s : S} {x y : M s} :
    (⨅ i, C i).Rel s x y ↔ ∀ i, (C i).Rel s x y := by
  change (sInf (Set.range C)).Rel s x y ↔ _; simp [sInf_rel_iff]

/-- An `L`-congruence `C` on `M` is strong if every relation symbol of `L` is invariant under
componentwise `C`-equivalence. -/
def IsStrong (C : L.MSCongruence M) : Prop :=
  ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) {x y : ∀ k, M (σ k)},
    (∀ k, C.Rel (σ k) (x k) (y k)) → (x ∈ MSStructure.relMap r ↔ y ∈ MSStructure.relMap r)

/-- Unfolding characterization of `MSCongruence.IsStrong`. -/
@[grind =] lemma isStrong_iff {C : L.MSCongruence M} :
    C.IsStrong ↔ ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) {x y : ∀ k, M (σ k)},
      (∀ k, C.Rel (σ k) (x k) (y k)) → (x ∈ MSStructure.relMap r ↔ y ∈ MSStructure.relMap r) :=
  Iff.rfl

/-- The discrete equality congruence `⊥` is always strong. -/
theorem isStrong_bot : (⊥ : L.MSCongruence M).IsStrong := by
  intro _ _ _ x y hxy; have hxy' : x = y := funext hxy; rw [hxy']

/-- Sort-indexed quotient carrier `M / C`, assigning `_root_.Quotient (C.toSetoid s)` to sort
`s`. -/
def Quotient (C : L.MSCongruence M) (s : S) : Type w₁ := _root_.Quotient (C.toSetoid s)

/-- Definitional unfolding of `MSCongruence.Quotient`. -/
lemma quotient_def (C : L.MSCongruence M) (s : S) : C.Quotient s = _root_.Quotient (C.toSetoid s) :=
  rfl

/-- Canonical quotient map `M s → C.Quotient s` at sort `s`. -/
def mk (C : L.MSCongruence M) (s : S) (x : M s) : C.Quotient s :=
  _root_.Quotient.mk (C.toSetoid s) x

/-- Definitional unfolding of `MSCongruence.mk`. -/
lemma mk_def (C : L.MSCongruence M) (s : S) (x : M s) :
    C.mk s x = _root_.Quotient.mk (C.toSetoid s) x := rfl

/-- The canonical sortwise quotient map `C.mk s` is surjective. -/
theorem mk_surjective (C : L.MSCongruence M) (s : S) : Function.Surjective (C.mk s) :=
  _root_.Quotient.mk_surjective

/-- Induction principle on quotient classes `C.Quotient s`. -/
@[elab_as_elim] lemma ind (C : L.MSCongruence M) {s : S} {motive : C.Quotient s → Prop}
    (h : ∀ x : M s, motive (C.mk s x)) (q : C.Quotient s) : motive q :=
  _root_.Quotient.ind h q

/-- Quotient classes `C.mk s x` and `C.mk s y` are equal iff `C.Rel s x y`. -/
@[simp, grind =] lemma mk_eq_mk_iff (C : L.MSCongruence M) {s : S} {x y : M s} :
    C.mk s x = C.mk s y ↔ C.Rel s x y := _root_.Quotient.eq

/-- Constructive `n`-ary quotient tuple lift via curried recursion on `n : ℕ` (avoiding choice and
sort nonemptiness assumptions). -/
def liftTuple (C : L.MSCongruence M) {α : Type (max w₁ z)} :
    ∀ {n : ℕ} {σ : Fin n → S} (F : (∀ k : Fin n, M (σ k)) → α),
      (∀ {x y : ∀ k : Fin n, M (σ k)}, (∀ k, C.Rel (σ k) (x k) (y k)) → F x = F y) →
      (∀ k : Fin n, C.Quotient (σ k)) → α
  | 0, _, F, _, _ => F fun k ↦ k.elim0
  | _ + 1, σ, F, hF, q =>
      liftTuple C (σ := fun k ↦ σ k.succ)
        (fun xs ↦
          _root_.Quotient.lift (s := C.toSetoid (σ 0)) (fun a₀ ↦ F (Fin.cons a₀ xs))
            (fun _ _ hab₀ ↦ hF (Fin.cases hab₀ (fun k ↦ C.refl (σ k.succ) (xs k)))))
        (fun {_ _} hxy ↦
          funext (@_root_.Quotient.ind _ (C.toSetoid (σ 0)) _ fun a₀ ↦
            hF (Fin.cases (C.refl (σ 0) a₀) hxy)))
        (fun k ↦ q k.succ) (q 0)

/-- Evaluation of `C.liftTuple F hF` on quotient-class tuples recovers `F x`. -/
@[simp] lemma liftTuple_mk (C : L.MSCongruence M) {α : Type (max w₁ z)} :
    ∀ {n : ℕ} {σ : Fin n → S} (F : (∀ k : Fin n, M (σ k)) → α)
      (hF : ∀ {x y : ∀ k : Fin n, M (σ k)}, (∀ k, C.Rel (σ k) (x k) (y k)) → F x = F y)
      (x : ∀ k : Fin n, M (σ k)),
      C.liftTuple F hF (fun k ↦ C.mk (σ k) (x k)) = F x
  | 0, _, F, _, _ => congrArg F (funext fun k ↦ k.elim0)
  | _ + 1, σ, F, hF, x =>
      (congrFun
        (C.liftTuple_mk
          (fun xs ↦ _root_.Quotient.lift (s := C.toSetoid (σ 0)) (fun a₀ ↦ F (Fin.cons a₀ xs))
            (fun _ _ hab₀ ↦ hF (Fin.cases hab₀ (fun k ↦ C.refl (σ k.succ) (xs k)))))
          (fun {_ _} hxy ↦ funext (@_root_.Quotient.ind _ (C.toSetoid (σ 0)) _ fun a₀ ↦
            hF (Fin.cases (C.refl (σ 0) a₀) hxy)))
          (fun k ↦ x k.succ))
        (C.mk (σ 0) (x 0))).trans
        (congrArg F (Fin.cons_self_tail x))

/-- Constructive tuple induction principle for finite sort-indexed tuples in `C.Quotient`. -/
@[elab_as_elim] theorem fin_ind (C : L.MSCongruence M) :
    ∀ {n : ℕ} {σ : Fin n → S} {motive : (∀ k : Fin n, C.Quotient (σ k)) → Prop},
      (∀ x : ∀ k : Fin n, M (σ k), motive (fun k ↦ C.mk (σ k) (x k))) →
      ∀ q : ∀ k : Fin n, C.Quotient (σ k), motive q
  | 0, σ, _, h, q => by
      have hq : q = fun k ↦ C.mk (σ k) (k.elim0) := funext fun k ↦ k.elim0
      rw [hq]; exact h _
  | _ + 1, σ, motive, h, q => by
      rw [← Fin.cons_self_tail q]
      refine C.ind (motive := fun q₀ ↦ motive (Fin.cons q₀ (Fin.tail q))) (fun a₀ ↦ ?_) (q 0)
      refine C.fin_ind (σ := fun k ↦ σ k.succ)
        (motive := fun qs ↦ motive (Fin.cons (C.mk (σ 0) a₀) qs)) (fun xs ↦ ?_) (Fin.tail q)
      have hcons :
          Fin.cons (α := fun j ↦ C.Quotient (σ j)) (C.mk (σ 0) a₀)
            (fun k ↦ C.mk (σ k.succ) (xs k)) =
            fun k ↦ C.mk (σ k) (Fin.cons (α := fun j ↦ M (σ j)) a₀ xs k) := by
        funext k; cases k using Fin.cases <;> rfl
      rw [hcons]; exact h (Fin.cons (α := fun j ↦ M (σ j)) a₀ xs)

/- Global `MSStructure` instance on `C.Quotient`. -/
/-- Canonical quotient `L`-structure on `C.Quotient`, lifting `n`-ary function symbols
constructively by induction on `n` and interpreting relation symbols as images of `M`-tuples. -/
instance instMSStructureQuotient (C : L.MSCongruence M) : L.MSStructure C.Quotient where
  funMap {_ _ s} f :=
    C.liftTuple (α := C.Quotient s)
      (fun x ↦ C.mk s (MSStructure.funMap f x))
      (fun hxy ↦ _root_.Quotient.sound (C.map_fun f hxy))
  relMap {_ σ} r :=
    { q | ∃ a ∈ MSStructure.relMap (M := M) r, ∀ k, C.mk (σ k) (a k) = q k }

/-- Function interpretation on `C.Quotient` applied to equivalence classes of `x`. -/
@[simp] theorem funMap_quotient_mk (C : L.MSCongruence M) {n : ℕ} {σ : Fin n → S}
    {s : S} (f : L.Functions n σ s) (x : ∀ k, M (σ k)) :
    MSStructure.funMap (M := C.Quotient) f (fun k ↦ C.mk (σ k) (x k)) =
      C.mk s (MSStructure.funMap f x) :=
  C.liftTuple_mk (α := C.Quotient s) (fun y ↦ C.mk s (MSStructure.funMap f y))
    (fun hxy ↦ _root_.Quotient.sound (C.map_fun f hxy)) x

/-- Relation membership in `C.Quotient` holds iff the tuple lifts to a related tuple in `M`. -/
@[grind =] theorem mem_relMap_quotient_iff (C : L.MSCongruence M) {n : ℕ} {σ : Fin n → S}
    (r : L.Relations n σ) (q : ∀ k, C.Quotient (σ k)) :
    q ∈ MSStructure.relMap (M := C.Quotient) r ↔
      ∃ a ∈ MSStructure.relMap (M := M) r, ∀ k, C.mk (σ k) (a k) = q k := Iff.rfl

/-- For a strong congruence `C`, relation membership on `C.Quotient` reflects directly to `M`. -/
theorem IsStrong.mem_relMap_quotient_mk_iff {C : L.MSCongruence M} (hC : C.IsStrong)
    {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) (x : ∀ k, M (σ k)) :
    (fun k ↦ C.mk (σ k) (x k)) ∈ MSStructure.relMap (M := C.Quotient) r ↔
      x ∈ MSStructure.relMap (M := M) r :=
  ⟨fun ⟨_, ha, hax⟩ ↦ (hC r (fun k ↦ (C.mk_eq_mk_iff).mp (hax k))).mp ha,
    fun hx ↦ ⟨x, hx, fun _ ↦ rfl⟩⟩

/-- Canonical quotient `L`-homomorphism `M →[L] C.Quotient`. -/
def mkHom (C : L.MSCongruence M) : M →[L] C.Quotient :=
  ⟨C.mk, fun f x ↦ (C.funMap_quotient_mk f x).symm, fun _ x hx ↦ ⟨x, hx, fun _ ↦ rfl⟩⟩

/-- Evaluation of `C.mkHom` agrees with `C.mk`. -/
@[simp, grind =] lemma mkHom_apply (C : L.MSCongruence M) (s : S) (x : M s) :
    C.mkHom s x = C.mk s x := rfl

/-- The canonical quotient `L`-homomorphism `C.mkHom` is sortwise surjective. -/
theorem mkHom_surjective (C : L.MSCongruence M) (s : S) : Function.Surjective (C.mkHom s) :=
  C.mk_surjective s

/-- Evaluating a multi-sorted term in `C.Quotient` on classes `C.mk` yields the class of its
evaluation in `M`. -/
@[simp] theorem realize_term_quotient_mk (C : L.MSCongruence M) {α : S → Type z₁}
    (v : ∀ s, α s → M s) {s : S} (t : L.MSTerm α s) :
    t.realize (M := C.Quotient) (fun r a ↦ C.mk r (v r a)) = C.mk s (t.realize v) :=
  C.mkHom.realize_term v t

end MSCongruence

end FirstOrder.MSLanguage

end CongruencesAndQuotients

section StrongHomAndIsomorphism

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁ w₂ w₃

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage
variable {S : Type w} {L : MSLanguage.{u, v, w} S}

namespace Hom

section TwoStructures

variable {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]

/-- An `L`-homomorphism `h : M →[L] N` is strong if it preserves and reflects every relation symbol
of `L`. -/
def IsStrong (h : M →[L] N) : Prop :=
  ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) (x : ∀ k, M (σ k)),
    (fun k ↦ h (σ k) (x k)) ∈ MSStructure.relMap r ↔ x ∈ MSStructure.relMap r

/-- Unfolding characterization of `Hom.IsStrong`. -/
@[grind =] lemma isStrong_iff {h : M →[L] N} :
    h.IsStrong ↔ ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) (x : ∀ k, M (σ k)),
      (fun k ↦ h (σ k) (x k)) ∈ MSStructure.relMap r ↔ x ∈ MSStructure.relMap r := Iff.rfl

/-- Composition of strong `L`-homomorphisms is strong. -/
theorem IsStrong.comp {P : S → Type w₃} [L.MSStructure P] {g : N →[L] P} {f : M →[L] N}
    (hg : g.IsStrong) (hf : f.IsStrong) : (g.comp f).IsStrong :=
  fun {_ σ} r x ↦ (hg r (fun k ↦ f (σ k) (x k))).trans (hf r x)

/-- Kernel `L`-congruence of an `L`-homomorphism `h : M →[L] N`, relating `x, y : M s` iff
`h s x = h s y`. -/
def kerCongruence (h : M →[L] N) : L.MSCongruence M where
  toSetoid s := Setoid.ker (h s)
  map_fun' {_ _ _} f {_ _} hxy := by
    change h _ _ = h _ _
    rw [h.map_fun, h.map_fun]
    exact congrArg (MSStructure.funMap f) (funext hxy)

/-- Definitional unfolding of `(Hom.kerCongruence h).toSetoid`. -/
lemma kerCongruence_def (h : M →[L] N) (s : S) :
    (Hom.kerCongruence h).toSetoid s = Setoid.ker (h s) := rfl

/-- Two elements are related by `Hom.kerCongruence h` iff they have the same image under `h`. -/
@[simp, grind =] lemma kerCongruence_rel_iff (h : M →[L] N) {s : S} {x y : M s} :
    (Hom.kerCongruence h).Rel s x y ↔ h s x = h s y := Iff.rfl

end TwoStructures

/-- The identity `L`-homomorphism is strong. -/
theorem isStrong_id {M : S → Type w₁} [L.MSStructure M] : (Hom.id L M).IsStrong :=
  fun _ _ ↦ Iff.rfl

end Hom

/-- The underlying `L`-homomorphism of any strong `L`-embedding is strong. -/
theorem Embedding.isStrong_toHom {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (e : M ↪[L] N) : e.toHom.IsStrong :=
  fun r x ↦ e.map_rel r x

/-- The underlying `L`-homomorphism of any `L`-isomorphism is strong. -/
theorem Equiv.isStrong_toHom {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N) : e.toHom.IsStrong :=
  e.toEmbedding.isStrong_toHom

namespace MSCongruence

variable {M : S → Type w₁} [L.MSStructure M]

/-- The kernel congruence of the canonical quotient homomorphism `C.mkHom` equals `C`. -/
@[simp, grind =] theorem kerCongruence_mkHom (C : L.MSCongruence M) :
    Hom.kerCongruence C.mkHom = C :=
  ext_rel fun _ _ _ ↦ C.mk_eq_mk_iff

/-- The canonical quotient homomorphism `C.mkHom` is strong if and only if `C` is a strong
congruence. -/
@[grind =] theorem isStrong_mkHom_iff (C : L.MSCongruence M) :
    C.mkHom.IsStrong ↔ C.IsStrong := by
  refine ⟨fun hmk n σ r x y hxy ↦ ?_, fun hC _ _ r x ↦ hC.mem_relMap_quotient_mk_iff r x⟩
  have hmk_eq : (fun k ↦ C.mkHom (σ k) (x k)) = fun k ↦ C.mkHom (σ k) (y k) :=
    funext fun k ↦ C.mk_eq_mk_iff.mpr (hxy k)
  rw [← hmk r x, ← hmk r y, hmk_eq]

section Lift

variable {N : S → Type w₂} [L.MSStructure N]

/-- Factors an `L`-homomorphism `h : M →[L] N` satisfying `C ≤ Hom.kerCongruence h` through the
quotient structure `C.Quotient`. -/
def lift (C : L.MSCongruence M) (h : M →[L] N) (hh : C ≤ Hom.kerCongruence h) :
    C.Quotient →[L] N where
  toFun s := _root_.Quotient.lift (h s) (fun _ _ hxy ↦ MSCongruence.le_iff.mp hh s _ _ hxy)
  map_fun' f q := by
    induction q using C.fin_ind with
    | _ x => rw [C.funMap_quotient_mk]; exact h.map_fun f x
  map_rel' {n σ} r q := by
    rintro ⟨a, ha, haq⟩
    have hqa :
        (fun k ↦ _root_.Quotient.lift (h (σ k))
          (fun _ _ hxy ↦ MSCongruence.le_iff.mp hh (σ k) _ _ hxy) (q k)) =
          fun k ↦ h (σ k) (a k) := by
      funext k; rw [← haq k]; rfl
    rw [hqa]; exact h.map_rel r a ha

/-- Evaluation of `C.lift h hh` on a quotient class `C.mk s x` equals `h s x`. -/
@[simp, grind =] theorem lift_mk (C : L.MSCongruence M) (h : M →[L] N)
    (hh : C ≤ Hom.kerCongruence h) (s : S) (x : M s) :
    C.lift h hh s (C.mk s x) = h s x := rfl

/-- Precomposing `C.lift h hh` with `C.mkHom` recovers `h`. -/
@[simp, grind =] theorem lift_comp_mkHom (C : L.MSCongruence M) (h : M →[L] N)
    (hh : C ≤ Hom.kerCongruence h) : (C.lift h hh).comp C.mkHom = h := by ext; rfl

/-- Two `L`-homomorphisms out of `C.Quotient` are equal whenever they agree after precomposition
with `C.mkHom`. -/
theorem hom_ext (C : L.MSCongruence M) {g₁ g₂ : C.Quotient →[L] N}
    (h : g₁.comp C.mkHom = g₂.comp C.mkHom) : g₁ = g₂ := by
  ext s q; induction q using C.ind with | _ x => exact congrArg (fun k : M →[L] N ↦ k s x) h

/-- Uniqueness of universal quotient factoring: `C.lift h hh` is the unique homomorphism
`g : C.Quotient →[L] N` satisfying `g.comp C.mkHom = h`. -/
theorem lift_unique (C : L.MSCongruence M) {h : M →[L] N} (hh : C ≤ Hom.kerCongruence h)
    {g : C.Quotient →[L] N} (hg : g.comp C.mkHom = h) : g = C.lift h hh :=
  C.hom_ext (hg.trans (C.lift_comp_mkHom h hh).symm)

/-- Lifting `g.comp C.mkHom` back through `C` recovers `g`. -/
@[simp] lemma lift_comp_mkHom_self (C : L.MSCongruence M) (g : C.Quotient →[L] N)
    (hg : C ≤ Hom.kerCongruence (g.comp C.mkHom)) :
    C.lift (g.comp C.mkHom) hg = g := (C.lift_unique hg rfl).symm

/-- Every homomorphism factored through `C.Quotient` has kernel containing `C`. -/
lemma le_kerCongruence_comp_mkHom (C : L.MSCongruence M) (g : C.Quotient →[L] N) :
    C ≤ Hom.kerCongruence (g.comp C.mkHom) :=
  MSCongruence.le_iff.mpr fun s _ _ hxy ↦ congrArg (g s) (C.mk_eq_mk_iff.mpr hxy)

/-- Universal quotient factoring equivalence between `C.Quotient →[L] N` and homomorphisms
`h : M →[L] N` whose kernel congruence contains `C`. -/
@[simps] def liftEquiv (C : L.MSCongruence M) :
    (C.Quotient →[L] N) ≃ { h : M →[L] N // C ≤ Hom.kerCongruence h } where
  toFun g := ⟨g.comp C.mkHom, C.le_kerCongruence_comp_mkHom g⟩
  invFun h := C.lift h.1 h.2
  left_inv g := C.lift_comp_mkHom_self g (C.le_kerCongruence_comp_mkHom g)
  right_inv h := Subtype.ext (C.lift_comp_mkHom h.1 h.2)

end Lift

end MSCongruence

namespace Hom

variable {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]

/-- The kernel congruence of any strong `L`-homomorphism is a strong congruence. -/
theorem IsStrong.isStrong_kerCongruence {h : M →[L] N} (hh : h.IsStrong) :
    (Hom.kerCongruence h).IsStrong := by
  intro n σ r x y hxy
  have hfun : (fun k ↦ h (σ k) (x k)) = fun k ↦ h (σ k) (y k) := funext hxy
  rw [← hh r x, ← hh r y, hfun]

/-- Induced `L`-homomorphism `(Hom.kerCongruence h).Quotient →[L] N` factoring an arbitrary
`L`-homomorphism `h : M →[L] N`. -/
def quotientKerHom (h : M →[L] N) : (Hom.kerCongruence h).Quotient →[L] N :=
  (Hom.kerCongruence h).lift h le_rfl

/-- Definitional unfolding of `Hom.quotientKerHom`. -/
lemma quotientKerHom_def (h : M →[L] N) :
    h.quotientKerHom = (Hom.kerCongruence h).lift h le_rfl := rfl

/-- Evaluation of `h.quotientKerHom` on a kernel quotient class equals `h s x`. -/
@[simp, grind =] lemma quotientKerHom_mk (h : M →[L] N) (s : S) (x : M s) :
    h.quotientKerHom s ((Hom.kerCongruence h).mk s x) = h s x := rfl

/-- Precomposing `h.quotientKerHom` with the kernel quotient projection recovers `h`. -/
@[simp, grind =] lemma quotientKerHom_comp_mkHom (h : M →[L] N) :
    h.quotientKerHom.comp (Hom.kerCongruence h).mkHom = h := by ext; rfl

/-- The canonical factor homomorphism `h.quotientKerHom` is sortwise injective on every sort `s`. -/
theorem injective_quotientKerHom (h : M →[L] N) (s : S) :
    Function.Injective (h.quotientKerHom s) := by
  intro q₁ q₂ hq
  induction q₁ using (Hom.kerCongruence h).ind with
  | _ x =>
    induction q₂ using (Hom.kerCongruence h).ind with
    | _ y => exact ((Hom.kerCongruence h).mk_eq_mk_iff).mpr hq

/-- First Isomorphism Theorem (embedding form): every strong `L`-homomorphism `h : M →[L] N`
descends to a strong `L`-embedding `(Hom.kerCongruence h).Quotient ↪[L] N`. -/
def quotientKerEmbedding (h : M →[L] N) (hh : h.IsStrong) :
    (Hom.kerCongruence h).Quotient ↪[L] N where
  toEmbedding s := ⟨h.quotientKerHom s, h.injective_quotientKerHom s⟩
  map_fun' f q := h.quotientKerHom.map_fun f q
  map_rel' {_ σ} r q := by
    induction q using (Hom.kerCongruence h).fin_ind with
    | _ x =>
      change (fun k ↦ h (σ k) (x k)) ∈ MSStructure.relMap r ↔ _
      exact (hh r x).trans
        (MSCongruence.IsStrong.mem_relMap_quotient_mk_iff hh.isStrong_kerCongruence r x).symm

/-- Evaluation of `h.quotientKerEmbedding hh` on a kernel quotient class equals `h s x`. -/
@[simp, grind =] lemma quotientKerEmbedding_mk (h : M →[L] N) (hh : h.IsStrong)
    (s : S) (x : M s) :
    h.quotientKerEmbedding hh s ((Hom.kerCongruence h).mk s x) = h s x := rfl

/-- The underlying homomorphism of `h.quotientKerEmbedding hh` is `h.quotientKerHom`. -/
@[simp, grind =] lemma quotientKerEmbedding_toHom (h : M →[L] N) (hh : h.IsStrong) :
    (h.quotientKerEmbedding hh).toHom = h.quotientKerHom := rfl

/-- Precomposing `h.quotientKerEmbedding hh` with the kernel quotient projection recovers `h`. -/
lemma quotientKerEmbedding_comp_mkHom (h : M →[L] N) (hh : h.IsStrong) :
    (h.quotientKerEmbedding hh).toHom.comp (Hom.kerCongruence h).mkHom = h := by ext; rfl

/-- First Isomorphism Theorem (isomorphism form): every sortwise surjective strong `L`-homomorphism
`h : M →[L] N` induces a canonical `L`-isomorphism `(Hom.kerCongruence h).Quotient ≃[L] N`. -/
noncomputable def quotientKerEquivOfSurjective (h : M →[L] N) (hh : h.IsStrong)
    (hsurj : ∀ s, Function.Surjective (h s)) :
    (Hom.kerCongruence h).Quotient ≃[L] N where
  toEquiv s :=
    _root_.Equiv.ofBijective (h.quotientKerEmbedding hh s)
      ⟨(h.quotientKerEmbedding hh).injective s, fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj s y
        exact ⟨(Hom.kerCongruence h).mk s x, rfl⟩⟩
  map_fun' f q := (h.quotientKerEmbedding hh).map_fun f q
  map_rel' r q := (h.quotientKerEmbedding hh).map_rel r q

/-- Evaluation of `h.quotientKerEquivOfSurjective hh hsurj` on a kernel quotient class equals
`h s x`. -/
@[simp, grind =] lemma quotientKerEquivOfSurjective_mk (h : M →[L] N) (hh : h.IsStrong)
    (hsurj : ∀ s, Function.Surjective (h s)) (s : S) (x : M s) :
    h.quotientKerEquivOfSurjective hh hsurj s ((Hom.kerCongruence h).mk s x) = h s x := rfl

/-- The underlying embedding of `h.quotientKerEquivOfSurjective hh hsurj` is
`h.quotientKerEmbedding hh`. -/
lemma quotientKerEquivOfSurjective_toEmbedding (h : M →[L] N) (hh : h.IsStrong)
    (hsurj : ∀ s, Function.Surjective (h s)) :
    (h.quotientKerEquivOfSurjective hh hsurj).toEmbedding = h.quotientKerEmbedding hh := by
  ext; rfl

/-- Precomposing `h.quotientKerEquivOfSurjective hh hsurj` with the kernel quotient projection
recovers `h`. -/
@[simp] lemma quotientKerEquivOfSurjective_comp_mkHom (h : M →[L] N) (hh : h.IsStrong)
    (hsurj : ∀ s, Function.Surjective (h s)) :
    (h.quotientKerEquivOfSurjective hh hsurj).toHom.comp (Hom.kerCongruence h).mkHom = h := by
  ext; rfl

end Hom

end FirstOrder.MSLanguage

end StrongHomAndIsomorphism

section CongruenceWitnesses

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁ w₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

@[instance_reducible]
private def parityStr :
    (binaryRelLang.{u, v, w} (ULift.{w} ℕ)).MSStructure (fun _ ↦ ULift.{w₁} ℕ) :=
  ⟨fun f ↦ f.elim, fun _ ↦ { x | ∀ k, (x k).down % 2 = 0 }⟩

@[instance_reducible]
private def zeroRelStr :
    (binaryRelLang.{u, v, w} (ULift.{w} ℕ)).MSStructure (fun _ ↦ ULift.{w₁} ℕ) :=
  ⟨fun f ↦ f.elim, fun _ ↦ { x | ∀ k, (x k).down = 0 }⟩

@[instance_reducible]
private def univRelStr :
    (binaryRelLang.{u, v, w} (ULift.{w} ℕ)).MSStructure (fun _ ↦ ULift.{w₂} ℕ) :=
  ⟨fun f ↦ f.elim, fun _ ↦ Set.univ⟩

/-- Positive witness: there exists a non-discrete strong congruence on a nontrivial multi-sorted
structure over `ULift ℕ`. -/
theorem exists_isStrong_msCongruence :
    ∃ S : Type w, Nontrivial S ∧ ∃ (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁), (∀ s, Nontrivial (M s)) ∧ ∃ (str : L.MSStructure M)
      (C : @MSCongruence _ L M str),
      @MSCongruence.IsStrong _ L M str C ∧ C ≠ ⊥ := by
  let _ : (binaryRelLang.{u, v, w} (ULift.{w} ℕ)).MSStructure (fun _ ↦ ULift.{w₁} ℕ) :=
    parityStr.{u, v, w, w₁}
  let C₀ : (binaryRelLang.{u, v, w} (ULift.{w} ℕ)).MSCongruence (fun _ ↦ ULift.{w₁} ℕ) :=
    ⟨fun _ ↦ Setoid.ker (fun x : ULift.{w₁} ℕ ↦ x.down % 2), fun {_ _ _} f ↦ f.elim⟩
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, inferInstance, C₀,
    fun {_ _} _ {_ _} hxy ↦ ⟨fun hx k ↦ (hxy k).symm.trans (hx k),
      fun hy k ↦ (hxy k).trans (hy k)⟩, fun hbot ↦ ?_⟩
  have hrel : C₀.Rel (ULift.up 0) (ULift.up 0) (ULift.up 2) := rfl
  rw [hbot, MSCongruence.bot_rel_iff] at hrel
  exact absurd (ULift.up.inj hrel) (by decide)

/-- Negative witness: there exists a congruence on a nontrivial multi-sorted structure over
`ULift ℕ` that is not strong. -/
theorem exists_not_isStrong_msCongruence :
    ∃ S : Type w, Nontrivial S ∧ ∃ (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁), (∀ s, Nontrivial (M s)) ∧ ∃ (str : L.MSStructure M)
      (C : @MSCongruence _ L M str),
      ¬ @MSCongruence.IsStrong _ L M str C := by
  let L₀ := binaryRelLang.{u, v, w} (ULift.{w} ℕ)
  let _ : L₀.MSStructure (fun _ ↦ ULift.{w₁} ℕ) := zeroRelStr.{u, v, w, w₁}
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, _, fun _ ↦ nontrivial_ulift_nat, inferInstance, ⊤,
    fun htop ↦ ?_⟩
  let r₀ : L₀.Relations 2 ![ULift.up 0, ULift.up 1] := ⟨PLift.up rfl⟩
  have hmem := (htop r₀ (x := fun _ ↦ ULift.up 0) (y := fun _ ↦ ULift.up 1) (fun _ ↦ trivial)).mp
    (fun _ ↦ rfl)
  exact Nat.one_ne_zero (hmem 0)

/-- Positive witness: there exists a strong, sortwise surjective `L`-homomorphism between
nontrivial multi-sorted structures over `ULift ℕ`. -/
theorem exists_isStrong_hom :
    ∃ S : Type w, Nontrivial S ∧ ∃ (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁), (∀ s, Nontrivial (M s)) ∧ ∃ (strM : L.MSStructure M)
      (N : S → Type w₂), (∀ s, Nontrivial (N s)) ∧ ∃ (strN : L.MSStructure N)
      (h : @Hom _ L M N strM strN),
      @Hom.IsStrong _ L M N strM strN h ∧ ∀ s, Function.Surjective (h s) := by
  let L₀ := binaryRelLang.{u, v, w} (ULift.{w} ℕ)
  let _ : L₀.MSStructure (fun _ ↦ ULift.{w₁} ℕ) := parityStr.{u, v, w, w₁}
  let _ : L₀.MSStructure (fun _ ↦ ULift.{w₂} ℕ) := parityStr.{u, v, w, w₂}
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, _, fun _ ↦ nontrivial_ulift_nat, inferInstance,
    _, fun _ ↦ nontrivial_ulift_nat, inferInstance,
    ⟨fun _ x ↦ ULift.up x.down, fun f ↦ f.elim, fun _ _ hx ↦ hx⟩, fun _ _ ↦ Iff.rfl,
    fun _ y ↦ ⟨ULift.up y.down, rfl⟩⟩

/-- Negative witness: there exists an `L`-homomorphism between nontrivial multi-sorted structures
over `ULift ℕ` that is not strong. -/
theorem exists_not_isStrong_hom :
    ∃ S : Type w, Nontrivial S ∧ ∃ (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁), (∀ s, Nontrivial (M s)) ∧ ∃ (strM : L.MSStructure M)
      (N : S → Type w₂), (∀ s, Nontrivial (N s)) ∧ ∃ (strN : L.MSStructure N)
      (h : @Hom _ L M N strM strN),
      ¬ @Hom.IsStrong _ L M N strM strN h := by
  let L₀ := binaryRelLang.{u, v, w} (ULift.{w} ℕ)
  let _ : L₀.MSStructure (fun _ ↦ ULift.{w₁} ℕ) := zeroRelStr.{u, v, w, w₁}
  let _ : L₀.MSStructure (fun _ ↦ ULift.{w₂} ℕ) := univRelStr.{u, v, w, w₂}
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, _, fun _ ↦ nontrivial_ulift_nat, inferInstance,
    _, fun _ ↦ nontrivial_ulift_nat, inferInstance,
    ⟨fun _ x ↦ ULift.up x.down, fun f ↦ f.elim, fun _ _ _ ↦ trivial⟩, fun hh ↦ ?_⟩
  let r₀ : L₀.Relations 2 ![ULift.up 0, ULift.up 1] := ⟨PLift.up rfl⟩
  have hmem := (hh r₀ (fun _ ↦ ULift.up 1)).mp trivial
  exact Nat.one_ne_zero (hmem 0)

end FirstOrder.MSLanguage

end CongruenceWitnesses
