module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.WordFiltration.Noetherian

/-!
# Functoriality of Word Filtrations, Associated Graded Algebras, Quotients, and Symbol Ideals

Given `R`-algebras `A`, `B`, `C` equipped with `R`-linear generating families `f : M →ₗ[R] A`,
`f' : N →ₗ[R] B`, and `f'' : P →ₗ[R] C`, an algebra homomorphism `g : A →ₐ[R] B` is compatible
with the word filtrations (`PaperLib.Algebra.IsFilteredAlgHom f f' g`) when `g` carries every
generator `f m` into `TauCeti.Algebra.wordFiltration f' 1`. This module develops the covariant
functoriality of word filtrations, their homogeneous successive quotients, and their associated
graded algebras, together with the lattice properties of symbol ideals and the canonical graded
quotient isomorphism for two-sided ideals.

Specifically:
1. Over a commutative semiring `R`, generator-compatible algebra homomorphisms preserve every
   filtration step and preceding step, induce `R`-linear step maps `mapStep` functorially with
   respect to identity and composition, send filtration steps onto target steps under split
   epimorphisms, pull back target steps cleanly under split monomorphisms, and assemble into
   `R`-linear step equivalences `mapEquivStep` for filtered algebra equivalences. Concrete
   positive and negative witnesses on `ℤ[X]` separate `IsFilteredAlgHom` from arbitrary
   algebra endomorphisms.
2. Over a commutative ring `R`, generator-compatible algebra homomorphisms descend to `R`-linear
   maps `mapGradedPiece` on successive quotients preserving homogeneous units, degree-zero scalars,
   and homogeneous products, and assemble into `R`-algebra homomorphisms `mapAssociatedGraded`
   (and `R`-algebra equivalences `mapAssociatedGradedAlgEquiv`), with exact degreewise
   characterizations of surjectivity and injectivity.
3. For left ideals of `A`, symbol submodules and symbol ideals respect bottom, top, binary joins,
   and binary meets; when `I` is a two-sided ideal (`[I.IsTwoSided]`), `symbolIdeal f I` is itself
   two-sided, the quotient map `Ideal.Quotient.mkₐ R I` induces a surjective associated-graded
   algebra homomorphism onto `AssociatedGraded (quotientLinearMap f I)` with kernel
   `symbolIdeal f I`, and the first isomorphism theorem yields the canonical `R`-algebra
   equivalence `quotientSymbolIdealAlgEquiv`.

## Main definitions

* `PaperLib.Algebra.IsFilteredAlgHom`: predicate that `g : A →ₐ[R] B` sends every generator `f m`
  into `wordFiltration f' 1`.
* `PaperLib.Algebra.wordFiltration.mapStep`: induced `R`-linear map
  `wordFiltration f k →ₗ[R] wordFiltration f' k`.
* `PaperLib.Algebra.wordFiltration.mapEquivStep`: induced `R`-linear equivalence
  `wordFiltration f k ≃ₗ[R] wordFiltration f' k` for a filtered algebra equivalence.
* `PaperLib.Algebra.wordFiltration.mapGradedPiece`: induced `R`-linear map
  `GradedPiece f k →ₗ[R] GradedPiece f' k` on successive quotients.
* `PaperLib.Algebra.wordFiltration.mapAssociatedGraded`: induced `R`-algebra homomorphism
  `AssociatedGraded f →ₐ[R] AssociatedGraded f'`.
* `PaperLib.Algebra.wordFiltration.mapAssociatedGradedAlgEquiv`: induced `R`-algebra equivalence
  `AssociatedGraded f ≃ₐ[R] AssociatedGraded f'`.
* `PaperLib.Algebra.wordFiltration.quotientLinearMap`: the projected generating family
  `M →ₗ[R] A ⧸ I` of a quotient algebra.
* `PaperLib.Algebra.wordFiltration.quotientSymbolIdealAlgEquiv`: canonical `R`-algebra equivalence
  `(AssociatedGraded f ⧸ symbolIdeal f I) ≃ₐ[R] AssociatedGraded (quotientLinearMap f I)`.

## Main results

* `PaperLib.Algebra.IsFilteredAlgHom.map_wordFiltration_le`,
  `PaperLib.Algebra.wordFiltration.mapStep_id`, `PaperLib.Algebra.wordFiltration.mapStep_comp`:
  step preservation and functoriality of `mapStep`.
* `PaperLib.Algebra.map_wordFiltration_eq_of_rightInverse`,
  `PaperLib.Algebra.comap_wordFiltration_eq_of_leftInverse`: exact filtration-step images and
  preimages under split epimorphisms and split monomorphisms.
* `PaperLib.Algebra.wordFiltration.mapAssociatedGraded_id`,
  `PaperLib.Algebra.wordFiltration.mapAssociatedGraded_comp`,
  `PaperLib.Algebra.wordFiltration.mapAssociatedGraded_surjective_iff`,
  `PaperLib.Algebra.wordFiltration.mapAssociatedGraded_injective_iff`: functoriality and
  degreewise exactness characterizations for `mapAssociatedGraded`.
* `PaperLib.Algebra.wordFiltration.symbolIdeal_isTwoSided`: `symbolIdeal f I` is two-sided whenever
  `I` is two-sided.
* `PaperLib.Algebra.wordFiltration.mapAssociatedGraded_quotientMkₐ_surjective`,
  `PaperLib.Algebra.wordFiltration.ker_mapAssociatedGraded_quotientMkₐ`: surjectivity and kernel
  identification for the induced associated-graded quotient homomorphism.

## References

* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, American Mathematical
  Society, 2001, `doi:10.1090/gsm/030`.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Springer, 2004,
  `doi:10.1007/b94904`.
* H. Li and F. Van Oystaeyen, *Zariskian Filtrations*, Kluwer Academic Publishers, 1996,
  `doi:10.1007/978-94-015-8759-4`.
-/

public section

open scoped DirectSum

universe u v₁ v₂ v₃ w₁ w₂ w₃

namespace PaperLib.Algebra

open TauCeti.Algebra
open TauCeti.Algebra.wordFiltration

/-! ### 1. Generator-compatible algebra homomorphisms and filtration step maps -/

section CommSemiring

variable {R : Type u} [CommSemiring R]
  {M : Type v₁} {N : Type v₂} {P : Type v₃}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {A : Type w₁} {B : Type w₂} {C : Type w₃}
  [Semiring A] [_root_.Algebra R A] [Semiring B] [_root_.Algebra R B]
  [Semiring C] [_root_.Algebra R C]

/-- An `R`-algebra homomorphism `g : A →ₐ[R] B` is compatible with the word filtrations generated
by `f : M →ₗ[R] A` and `f' : N →ₗ[R] B` if it carries every generator `f m` into filtration degree
at most one in `B`. -/
def IsFilteredAlgHom (f : M →ₗ[R] A) (f' : N →ₗ[R] B) (g : A →ₐ[R] B) : Prop :=
  ∀ m : M, g (f m) ∈ wordFiltration f' 1

/-- Characterization of `IsFilteredAlgHom f f' g` as mapping every generator `f m` into
`wordFiltration f' 1`. -/
@[grind =]
theorem isFilteredAlgHom_iff {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B} :
    IsFilteredAlgHom f f' g ↔ ∀ m : M, g (f m) ∈ wordFiltration f' 1 := by rfl

/-- The identity algebra homomorphism is compatible with any generating linear map. -/
theorem IsFilteredAlgHom.id (f : M →ₗ[R] A) : IsFilteredAlgHom f f (AlgHom.id R A) :=
  fun m ↦ apply_mem_wordFiltration_one f m

/-- Generator-compatible algebra homomorphisms are closed under composition. -/
theorem IsFilteredAlgHom.comp {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {f'' : P →ₗ[R] C}
    {g : A →ₐ[R] B} {h : B →ₐ[R] C}
    (hh : IsFilteredAlgHom f' f'' h) (hg : IsFilteredAlgHom f f' g) :
    IsFilteredAlgHom f f'' (h.comp g) :=
  fun m ↦ map_mem_wordFiltration f' h f'' hh (hg m)

/-- An algebra homomorphism intertwining generating linear maps via `g ∘ f = f' ∘ q` is
compatible with their word filtrations. -/
theorem isFilteredAlgHom_of_comp_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (q : M →ₗ[R] N) (h : g.toLinearMap.comp f = f'.comp q) : IsFilteredAlgHom f f' g := by
  intro m
  have hm := LinearMap.congr_fun h m
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hm
  exact hm ▸ apply_mem_wordFiltration_one f' (q m)

/-- An algebra homomorphism sending `1 ⊔ range f` into `1 ⊔ range f'` is generator-compatible. -/
theorem isFilteredAlgHom_of_map_le {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (h : (1 ⊔ LinearMap.range f).map g.toLinearMap ≤ 1 ⊔ LinearMap.range f') :
    IsFilteredAlgHom f f' g := fun m ↦ by
  rw [wordFiltration_one]
  exact h ⟨f m, Submodule.mem_sup_right (LinearMap.mem_range_self f m), rfl⟩

/-- An algebra homomorphism mapping `1 ⊔ range f` onto `1 ⊔ range f'` is generator-compatible. -/
theorem isFilteredAlgHom_of_map_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (h : (1 ⊔ LinearMap.range f).map g.toLinearMap = 1 ⊔ LinearMap.range f') :
    IsFilteredAlgHom f f' g :=
  isFilteredAlgHom_of_map_le h.le

/-- A generator-compatible algebra homomorphism carries each word-filtration step into the
corresponding target step. -/
theorem IsFilteredAlgHom.map_wordFiltration_le {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    (wordFiltration f k).map g.toLinearMap ≤ wordFiltration f' k :=
  TauCeti.Algebra.map_wordFiltration_le f g f' hg k

/-- Elementwise form of `IsFilteredAlgHom.map_wordFiltration_le`. -/
theorem IsFilteredAlgHom.map_mem_wordFiltration {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) {k : ℕ} {x : A} (hx : x ∈ wordFiltration f k) :
    g x ∈ wordFiltration f' k :=
  TauCeti.Algebra.map_mem_wordFiltration f g f' hg hx

/-- A generator-compatible algebra homomorphism carries each preceding filtration step into the
corresponding target preceding step. -/
theorem IsFilteredAlgHom.map_wordFiltrationPrevious_le {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    (wordFiltrationPrevious f k).map g.toLinearMap ≤ wordFiltrationPrevious f' k := by
  cases k with
  | zero => simp
  | succ k => simpa using hg.map_wordFiltration_le k

/-- Elementwise form of `IsFilteredAlgHom.map_wordFiltrationPrevious_le`. -/
theorem IsFilteredAlgHom.map_mem_wordFiltrationPrevious {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} (hg : IsFilteredAlgHom f f' g) {k : ℕ} {x : A}
    (hx : x ∈ wordFiltrationPrevious f k) : g x ∈ wordFiltrationPrevious f' k :=
  hg.map_wordFiltrationPrevious_le k ⟨x, hx, rfl⟩

/-- An algebra homomorphism mapping `1 ⊔ range f` onto `1 ⊔ range f'` maps every preceding
word-filtration step onto the corresponding target preceding step. -/
theorem map_wordFiltrationPrevious_eq (f : M →ₗ[R] A) (g : A →ₐ[R] B) (f' : N →ₗ[R] B)
    (h : (1 ⊔ LinearMap.range f).map g.toLinearMap = 1 ⊔ LinearMap.range f') (k : ℕ) :
    (wordFiltrationPrevious f k).map g.toLinearMap = wordFiltrationPrevious f' k := by
  cases k with
  | zero => simp
  | succ k => simpa using map_wordFiltration_eq f g f' h k

/-- A compatible algebra homomorphism intertwining generators along a surjective linear map maps
every preceding word-filtration step onto the corresponding target preceding step. -/
theorem map_wordFiltrationPrevious_eq_of_surjective (f : M →ₗ[R] A) (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (g : A →ₐ[R] B) (f' : N →ₗ[R] B)
    (h : g.toLinearMap.comp f = f'.comp q) (k : ℕ) :
    (wordFiltrationPrevious f k).map g.toLinearMap = wordFiltrationPrevious f' k := by
  cases k with
  | zero => simp
  | succ k => simpa using map_wordFiltration_eq_of_surjective f q hq g f' h k

/-- Under a filtered split epimorphism (`g ∘ s = id`), each source filtration step maps onto the
corresponding target filtration step. -/
theorem map_wordFiltration_eq_of_rightInverse {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} {s : B →ₐ[R] A}
    (hg : IsFilteredAlgHom f f' g) (hs : IsFilteredAlgHom f' f s)
    (hgs : Function.RightInverse s g) (k : ℕ) :
    (wordFiltration f k).map g.toLinearMap = wordFiltration f' k :=
  le_antisymm (hg.map_wordFiltration_le k) fun y hy ↦ ⟨s y, hs.map_mem_wordFiltration hy, hgs y⟩

/-- Under a filtered split monomorphism (`r ∘ g = id`), the preimage of each target filtration step
under `g` is the corresponding source filtration step. -/
theorem comap_wordFiltration_eq_of_leftInverse {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} {r : B →ₐ[R] A}
    (hg : IsFilteredAlgHom f f' g) (hr : IsFilteredAlgHom f' f r)
    (hrg : Function.LeftInverse r g) (k : ℕ) :
    (wordFiltration f' k).comap g.toLinearMap = wordFiltration f k := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.map_le_iff_le_comap.mp (hg.map_wordFiltration_le k))
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply] at hx
  have hmem := hr.map_mem_wordFiltration hx
  rwa [hrg x] at hmem

/-- Under a filtered split monomorphism (`r ∘ g = id`), the preimage of each target preceding
filtration step under `g` is the corresponding source preceding step. -/
theorem comap_wordFiltrationPrevious_eq_of_leftInverse {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} {r : B →ₐ[R] A}
    (hg : IsFilteredAlgHom f f' g) (hr : IsFilteredAlgHom f' f r)
    (hrg : Function.LeftInverse r g) (k : ℕ) :
    (wordFiltrationPrevious f' k).comap g.toLinearMap = wordFiltrationPrevious f k := by
  cases k with
  | zero =>
    ext x
    simp only [wordFiltrationPrevious_zero, Submodule.mem_comap, AlgHom.toLinearMap_apply,
      Submodule.mem_bot]
    exact ⟨fun hx ↦ by simpa only [hrg x, map_zero] using congrArg r hx, fun hx ↦ by simp [hx]⟩
  | succ k => simpa using comap_wordFiltration_eq_of_leftInverse hg hr hrg k

/-- Under a filtered split monomorphism (`r ∘ g = id`), the image of each source filtration step
is the intersection of the target filtration step with the range of `g`. -/
theorem map_wordFiltration_eq_inf_range_of_leftInverse {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} {r : B →ₐ[R] A}
    (hg : IsFilteredAlgHom f f' g) (hr : IsFilteredAlgHom f' f r)
    (hrg : Function.LeftInverse r g) (k : ℕ) :
    (wordFiltration f k).map g.toLinearMap =
      wordFiltration f' k ⊓ LinearMap.range g.toLinearMap := by
  rw [← comap_wordFiltration_eq_of_leftInverse hg hr hrg k, Submodule.map_comap_eq, inf_comm]

namespace wordFiltration

/-- The `R`-linear map between degree-`k` word-filtration steps induced by a generator-compatible
algebra homomorphism. -/
def mapStep {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    wordFiltration f k →ₗ[R] wordFiltration f' k :=
  g.toLinearMap.restrict fun _ hx ↦ hg.map_mem_wordFiltration hx

/-- Definitional equation for `PaperLib.Algebra.wordFiltration.mapStep`. -/
theorem mapStep_def {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    mapStep hg k = g.toLinearMap.restrict fun _ hx ↦ hg.map_mem_wordFiltration hx := by rfl

/-- Coercing `mapStep hg k x` to `B` agrees with applying `g` to `(x : A)`. -/
@[simp, grind =]
theorem coe_mapStep_apply {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) (x : wordFiltration f k) :
    (mapStep hg k x : B) = g x := by rfl

/-- The identity filtered algebra homomorphism induces the identity linear map on every step. -/
@[simp]
theorem mapStep_id (f : M →ₗ[R] A) (k : ℕ) :
    mapStep (IsFilteredAlgHom.id f) k = LinearMap.id := by ext x; rfl

/-- Composition of filtered algebra homomorphisms induces composition of linear step maps. -/
theorem mapStep_comp {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {f'' : P →ₗ[R] C}
    {g : A →ₐ[R] B} {h : B →ₐ[R] C}
    (hh : IsFilteredAlgHom f' f'' h) (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    mapStep (hh.comp hg) k = (mapStep hh k).comp (mapStep hg k) := by ext x; rfl

/-- If the underlying algebra homomorphism `g` is injective, then `mapStep hg k` is injective. -/
theorem mapStep_injective_of_injective {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (hinj : Function.Injective g) (k : ℕ) :
    Function.Injective (mapStep hg k) := fun _ _ hxy ↦
  Subtype.ext (hinj (congrArg Subtype.val hxy))

/-- Whenever `(wordFiltration f k).map g = wordFiltration f' k`, `mapStep hg k` is surjective. -/
theorem mapStep_surjective_of_wordFiltration_map_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} (hg : IsFilteredAlgHom f f' g) {k : ℕ}
    (h : (wordFiltration f k).map g.toLinearMap = wordFiltration f' k) :
    Function.Surjective (mapStep hg k) := by
  rintro ⟨y, hy⟩
  rw [← h] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

/-- If `g` maps `1 ⊔ range f` onto `1 ⊔ range f'`, then `mapStep hg k` is surjective in every
degree `k`. -/
theorem mapStep_surjective_of_map_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g)
    (h : (1 ⊔ LinearMap.range f).map g.toLinearMap = 1 ⊔ LinearMap.range f') (k : ℕ) :
    Function.Surjective (mapStep hg k) :=
  mapStep_surjective_of_wordFiltration_map_eq hg (map_wordFiltration_eq f g f' h k)

/-- If `g ∘ f = f' ∘ q` for a surjective linear map `q : M →ₗ[R] N`, then `mapStep` is surjective
in every degree `k`. -/
theorem mapStep_surjective_of_comp_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (q : M →ₗ[R] N) (hq : Function.Surjective q)
    (h : g.toLinearMap.comp f = f'.comp q) (k : ℕ) :
    Function.Surjective (mapStep hg k) :=
  mapStep_surjective_of_wordFiltration_map_eq hg
    (map_wordFiltration_eq_of_surjective f q hq g f' h k)

/-- Under a filtered split epimorphism (`g ∘ s = id`), `mapStep hg k` is surjective in every
degree `k`. -/
theorem mapStep_surjective_of_rightInverse {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} {s : B →ₐ[R] A}
    (hg : IsFilteredAlgHom f f' g) (hs : IsFilteredAlgHom f' f s)
    (hgs : Function.RightInverse s g) (k : ℕ) :
    Function.Surjective (mapStep hg k) :=
  mapStep_surjective_of_wordFiltration_map_eq hg
    (map_wordFiltration_eq_of_rightInverse hg hs hgs k)

/-- A filtered algebra equivalence `e : A ≃ₐ[R] B` (compatible in both directions) induces an
`R`-linear equivalence on every word-filtration step. -/
def mapEquivStep {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (k : ℕ) : wordFiltration f k ≃ₗ[R] wordFiltration f' k :=
  LinearEquiv.ofLinearMap (mapStep he k) (mapStep hes k)
    (LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y))
    (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x))

/-- Definitional equation for `PaperLib.Algebra.wordFiltration.mapEquivStep`. -/
theorem mapEquivStep_def {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (k : ℕ) :
    mapEquivStep e he hes k =
      LinearEquiv.ofLinearMap (mapStep he k) (mapStep hes k)
        (LinearMap.ext fun y ↦ Subtype.ext (by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, coe_mapStep_apply]
          exact e.apply_symm_apply y))
        (LinearMap.ext fun x ↦ Subtype.ext (by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, coe_mapStep_apply]
          exact e.symm_apply_apply x)) := by rfl

/-- Coercing `mapEquivStep e he hes k x` to `B` agrees with applying `e` to `(x : A)`. -/
@[simp, grind =]
theorem coe_mapEquivStep_apply {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (k : ℕ) (x : wordFiltration f k) :
    (mapEquivStep e he hes k x : B) = e x := by rfl

/-- The underlying `R`-linear map of `mapEquivStep e he hes k` is `mapStep he k`. -/
@[simp]
theorem mapEquivStep_toLinearMap {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (k : ℕ) : (mapEquivStep e he hes k).toLinearMap = mapStep he k := by rfl

/-- The inverse of `mapEquivStep e he hes k` is `mapEquivStep e.symm hes he k`. -/
@[simp]
theorem mapEquivStep_symm {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (k : ℕ) : (mapEquivStep e he hes k).symm = mapEquivStep e.symm hes he k := by rfl

/-- The identity filtered algebra equivalence induces `LinearEquiv.refl` on every filtration
step. -/
@[simp]
theorem mapEquivStep_refl (f : M →ₗ[R] A) (k : ℕ) :
    mapEquivStep AlgEquiv.refl (IsFilteredAlgHom.id f) (IsFilteredAlgHom.id f) k =
      LinearEquiv.refl R (wordFiltration f k) := by ext x; rfl

/-- Composition of filtered algebra equivalences induces composition of step equivalences. -/
@[simp]
theorem mapEquivStep_trans {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {f'' : P →ₗ[R] C}
    (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C)
    (he₁ : IsFilteredAlgHom f f' e₁.toAlgHom) (hes₁ : IsFilteredAlgHom f' f e₁.symm.toAlgHom)
    (he₂ : IsFilteredAlgHom f' f'' e₂.toAlgHom) (hes₂ : IsFilteredAlgHom f'' f' e₂.symm.toAlgHom)
    (k : ℕ) :
    (mapEquivStep e₁ he₁ hes₁ k).trans (mapEquivStep e₂ he₂ hes₂ k) =
      mapEquivStep (e₁.trans e₂) (he₂.comp he₁) (hes₁.comp hes₂) k := by ext x; rfl

/-- An algebra equivalence `e : A ≃ₐ[R] B` mapping `1 ⊔ range f` onto `1 ⊔ range f'` has filtered
inverse `e.symm`. -/
theorem isFilteredAlgHom_symm_of_map_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (h : (1 ⊔ LinearMap.range f).map e.toLinearMap = 1 ⊔ LinearMap.range f') :
    IsFilteredAlgHom f' f e.symm.toAlgHom := fun n ↦ by
  have hn : f' n ∈ (1 ⊔ LinearMap.range f).map e.toLinearMap :=
    h ▸ Submodule.mem_sup_right (LinearMap.mem_range_self f' n)
  obtain ⟨a, ha, hae⟩ := hn
  rw [wordFiltration_one]
  have hsymm : e.symm.toAlgHom (f' n) = a := by
    change e.symm (f' n) = a
    exact hae ▸ e.symm_apply_apply a
  rwa [hsymm]

/-- Constructor for `mapEquivStep` from `(1 ⊔ range f).map e.toLinearMap = 1 ⊔ range f'`. -/
def mapEquivStepOfMapEq {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (h : (1 ⊔ LinearMap.range f).map e.toLinearMap = 1 ⊔ LinearMap.range f') (k : ℕ) :
    wordFiltration f k ≃ₗ[R] wordFiltration f' k :=
  mapEquivStep e (isFilteredAlgHom_of_map_eq (g := e.toAlgHom) h)
    (isFilteredAlgHom_symm_of_map_eq e h) k

/-- Coercing `mapEquivStepOfMapEq e h k x` to `B` agrees with applying `e` to `(x : A)`. -/
@[simp, grind =]
theorem coe_mapEquivStepOfMapEq_apply {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (h : (1 ⊔ LinearMap.range f).map e.toLinearMap = 1 ⊔ LinearMap.range f') (k : ℕ)
    (x : wordFiltration f k) :
    (mapEquivStepOfMapEq e h k x : B) = e x := by rfl

end wordFiltration

end CommSemiring

section Witnesses

open Polynomial

/-- Positive non-vacuity witness for `IsFilteredAlgHom`: the affine shift `X ↦ X + 1` on `ℤ[X]`
preserves the degree-one generator filtration generated by `monomial 1 : ℤ →ₗ[ℤ] ℤ[X]`. -/
theorem isFilteredAlgHom_aeval_X_add_one :
    IsFilteredAlgHom (monomial 1 : ℤ →ₗ[ℤ] ℤ[X]) (monomial 1) (aeval (X + 1 : ℤ[X])) := fun n ↦ by
  have heq : (aeval (X + 1 : ℤ[X])) (monomial 1 n) = monomial 1 n + algebraMap ℤ ℤ[X] n := by
    rw [← C_mul_X_pow_eq_monomial, pow_one, map_mul, aeval_C, aeval_X, mul_add, mul_one,
      ← C_eq_algebraMap, ← pow_one X, C_mul_X_pow_eq_monomial]
  rw [heq]
  exact Submodule.add_mem _
    (apply_mem_wordFiltration_one (monomial 1 : ℤ →ₗ[ℤ] ℤ[X]) n)
    (algebraMap_mem_wordFiltration (monomial 1 : ℤ →ₗ[ℤ] ℤ[X]) n 1)

/-- Negative non-tautology witness for `IsFilteredAlgHom`: the quadratic substitution `X ↦ X ^ 2`
on `ℤ[X]` fails to preserve degree one for `monomial 1 : ℤ →ₗ[ℤ] ℤ[X]`. -/
theorem not_isFilteredAlgHom_aeval_X_sq :
    ¬ IsFilteredAlgHom (monomial 1 : ℤ →ₗ[ℤ] ℤ[X]) (monomial 1) (aeval (X ^ 2 : ℤ[X])) := by
  intro h
  have hle : wordFiltration (monomial 1 : ℤ →ₗ[ℤ] ℤ[X]) 1 ≤
      LinearMap.ker (lcoeff ℤ 2 : ℤ[X] →ₗ[ℤ] ℤ) := by
    rw [wordFiltration_one]
    refine sup_le ?_ ?_
    · rw [Submodule.one_le, LinearMap.mem_ker, lcoeff_apply, coeff_one]; simp
    · rintro _ ⟨m, rfl⟩; rw [LinearMap.mem_ker, lcoeff_apply, coeff_monomial]; simp
  have h1 := LinearMap.mem_ker.mp (hle (h 1))
  simp [lcoeff_apply] at h1

end Witnesses

/-! ### 2. Functoriality of homogeneous pieces and the associated graded algebra -/

namespace wordFiltration

section AssociatedGradedFunctor

variable {R : Type u} [CommRing R]
  {M : Type v₁} {N : Type v₂} {P : Type v₃}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {A : Type w₁} {B : Type w₂} {C : Type w₃}
  [Ring A] [_root_.Algebra R A] [Ring B] [_root_.Algebra R B] [Ring C] [_root_.Algebra R C]

/-- The `R`-linear map on degree-`k` associated-graded pieces induced by a generator-compatible
algebra homomorphism `g : A →ₐ[R] B`. -/
noncomputable def mapGradedPiece {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) : GradedPiece f k →ₗ[R] GradedPiece f' k :=
  (previousRestricted f k).mapQ (previousRestricted f' k) (mapStep hg k) fun x hx ↦ by
    rw [Submodule.mem_comap, mem_previousRestricted_iff, coe_mapStep_apply]
    exact hg.map_mem_wordFiltrationPrevious ((mem_previousRestricted_iff f k x).mp hx)

/-- Definitional equation for `PaperLib.Algebra.wordFiltration.mapGradedPiece`. -/
theorem mapGradedPiece_def {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    mapGradedPiece hg k =
      (previousRestricted f k).mapQ (previousRestricted f' k) (mapStep hg k) fun x hx ↦ by
        rw [Submodule.mem_comap, mem_previousRestricted_iff, coe_mapStep_apply]
        exact hg.map_mem_wordFiltrationPrevious ((mem_previousRestricted_iff f k x).mp hx) := by
  rfl

/-- `mapGradedPiece hg k` acts on quotient classes via `mapStep hg k`. -/
@[simp, grind =]
theorem mapGradedPiece_mk {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) (x : wordFiltration f k) :
    mapGradedPiece hg k (Submodule.Quotient.mk x) = Submodule.Quotient.mk (mapStep hg k x) :=
  Submodule.mapQ_apply _ _ _ x

/-- Compatibility of `mapGradedPiece` with equality of underlying algebra homomorphisms. -/
theorem mapGradedPiece_congr {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g₁ g₂ : A →ₐ[R] B}
    (hg₁ : IsFilteredAlgHom f f' g₁) (hg₂ : IsFilteredAlgHom f f' g₂) (h : g₁ = g₂) (k : ℕ) :
    mapGradedPiece hg₁ k = mapGradedPiece hg₂ k := by subst h; rfl

/-- The identity filtered algebra homomorphism induces the identity linear map on every graded
piece. -/
@[simp]
theorem mapGradedPiece_id (f : M →ₗ[R] A) (k : ℕ) :
    mapGradedPiece (IsFilteredAlgHom.id f) k = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun a ↦ ?_
  simp

/-- Composition of filtered algebra homomorphisms induces composition on every graded piece. -/
theorem mapGradedPiece_comp {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {f'' : P →ₗ[R] C}
    {g : A →ₐ[R] B} {h : B →ₐ[R] C}
    (hh : IsFilteredAlgHom f' f'' h) (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    mapGradedPiece (hh.comp hg) k = (mapGradedPiece hh k).comp (mapGradedPiece hg k) := by
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun a ↦ ?_
  rw [LinearMap.comp_apply, mapGradedPiece_mk, mapGradedPiece_mk, mapGradedPiece_mk]
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (mapStep_comp hh hg k) a)

/-- `mapGradedPiece` preserves the degree-zero homogeneous unit `gradedOne`. -/
@[simp]
theorem mapGradedPiece_gradedOne {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) :
    mapGradedPiece hg 0 (gradedOne f) = gradedOne f' := by
  rw [gradedOne_def, mapGradedPiece_mk, gradedOne_def]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (map_one g))

/-- `mapGradedPiece` preserves degree-zero scalar classes `gradedAlgebraMap₀`. -/
@[simp]
theorem mapGradedPiece_gradedAlgebraMap₀ {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (r : R) :
    mapGradedPiece hg 0 (gradedAlgebraMap₀ f r) = gradedAlgebraMap₀ f' r := by
  rw [gradedAlgebraMap₀_apply, mapGradedPiece_mk, gradedAlgebraMap₀_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (g.commutes r))

/-- `mapGradedPiece` intertwines homogeneous multiplication `gradedMul` across all bidegrees. -/
@[simp]
theorem mapGradedPiece_gradedMul {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (i j : ℕ) (x : GradedPiece f i) (y : GradedPiece f j) :
    mapGradedPiece hg (i + j) (gradedMul f i j x y) =
      gradedMul f' i j (mapGradedPiece hg i x) (mapGradedPiece hg j y) := by
  refine Submodule.Quotient.induction_on _ x fun a ↦ Submodule.Quotient.induction_on _ y fun b ↦ ?_
  rw [gradedMul_apply_mk, mapGradedPiece_mk, mapGradedPiece_mk, mapGradedPiece_mk,
    gradedMul_apply_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (map_mul g (a : A) (b : A)))

/-- Whenever `mapStep hg k` is surjective, `mapGradedPiece hg k` is surjective. -/
theorem mapGradedPiece_surjective_of_mapStep_surjective {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} (hg : IsFilteredAlgHom f f' g) {k : ℕ}
    (hsurj : Function.Surjective (mapStep hg k)) :
    Function.Surjective (mapGradedPiece hg k) := fun y ↦
  Submodule.Quotient.induction_on _ y fun b ↦
    let ⟨a, ha⟩ := hsurj b
    ⟨Submodule.Quotient.mk a, by rw [mapGradedPiece_mk, ha]⟩

/-- If `g` maps `1 ⊔ range f` onto `1 ⊔ range f'`, then `mapGradedPiece hg k` is surjective in
every degree `k`. -/
theorem mapGradedPiece_surjective_of_map_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g)
    (h : (1 ⊔ LinearMap.range f).map g.toLinearMap = 1 ⊔ LinearMap.range f') (k : ℕ) :
    Function.Surjective (mapGradedPiece hg k) :=
  mapGradedPiece_surjective_of_mapStep_surjective hg (mapStep_surjective_of_map_eq hg h k)

/-- `mapGradedPiece hg k` is injective if and only if `g` strictly reflects filtration drops from
degree `k` into `wordFiltrationPrevious`. -/
theorem mapGradedPiece_injective_iff {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) :
    Function.Injective (mapGradedPiece hg k) ↔
      ∀ x ∈ wordFiltration f k, g x ∈ wordFiltrationPrevious f' k →
        x ∈ wordFiltrationPrevious f k := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun h x hx hgx ↦ ?_, fun h z ↦ Submodule.Quotient.induction_on _ z fun x hz ↦ ?_⟩
  · have hzero : mapGradedPiece hg k (Submodule.Quotient.mk ⟨x, hx⟩) = 0 := by
      rw [mapGradedPiece_mk, gradedPiece_mk_eq_zero_iff, coe_mapStep_apply]; exact hgx
    exact (gradedPiece_mk_eq_zero_iff f ⟨x, hx⟩).mp (h _ hzero)
  · rw [LinearMap.mem_ker, mapGradedPiece_mk, gradedPiece_mk_eq_zero_iff, coe_mapStep_apply] at hz
    exact (gradedPiece_mk_eq_zero_iff f x).mpr (h x.1 x.2 hz)

/-- If the preimage of `wordFiltrationPrevious f' k` under `g` equals `wordFiltrationPrevious f k`,
then `mapGradedPiece hg k` is injective. -/
theorem mapGradedPiece_injective_of_comap_previous_eq {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} (hg : IsFilteredAlgHom f f' g) {k : ℕ}
    (h : (wordFiltrationPrevious f' k).comap g.toLinearMap = wordFiltrationPrevious f k) :
    Function.Injective (mapGradedPiece hg k) :=
  (mapGradedPiece_injective_iff hg k).mpr fun _ _ hgx ↦ h ▸ hgx

/-- Under a filtered split monomorphism (`r ∘ g = id`), `mapGradedPiece hg k` is injective in
every degree `k`. -/
theorem mapGradedPiece_injective_of_leftInverse {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    {g : A →ₐ[R] B} {r : B →ₐ[R] A}
    (hg : IsFilteredAlgHom f f' g) (hr : IsFilteredAlgHom f' f r)
    (hrg : Function.LeftInverse r g) (k : ℕ) :
    Function.Injective (mapGradedPiece hg k) :=
  mapGradedPiece_injective_of_comap_previous_eq hg
    (comap_wordFiltrationPrevious_eq_of_leftInverse hg hr hrg k)

/-- The `R`-algebra homomorphism `AssociatedGraded f →ₐ[R] AssociatedGraded f'` induced by a
generator-compatible algebra homomorphism `g : A →ₐ[R] B`. -/
noncomputable def mapAssociatedGraded {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) : AssociatedGraded f →ₐ[R] AssociatedGraded f' :=
  DirectSum.toAlgebra R (GradedPiece f)
    (fun k ↦ (DirectSum.lof R ℕ (GradedPiece f') k).comp (mapGradedPiece hg k))
    (by simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, gradedGOne_one,
      mapGradedPiece_gradedOne, associatedGraded_of_gradedOne])
    (fun {_ _} x y ↦ by simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, gradedGMul_mul,
      mapGradedPiece_gradedMul, associatedGraded_of_mul_of])

/-- Definitional equation for `PaperLib.Algebra.wordFiltration.mapAssociatedGraded`. -/
theorem mapAssociatedGraded_def {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) :
    mapAssociatedGraded hg =
      DirectSum.toAlgebra R (GradedPiece f)
        (fun k ↦ (DirectSum.lof R ℕ (GradedPiece f') k).comp (mapGradedPiece hg k))
        (by simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, gradedGOne_one,
          mapGradedPiece_gradedOne, associatedGraded_of_gradedOne])
        (fun {_ _} x y ↦ by simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, gradedGMul_mul,
          mapGradedPiece_gradedMul, associatedGraded_of_mul_of]) := by rfl

/-- On a homogeneous element in degree `k`, `mapAssociatedGraded hg` acts by
`mapGradedPiece hg k`. -/
@[simp, grind =]
theorem mapAssociatedGraded_of {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) (x : GradedPiece f k) :
    mapAssociatedGraded hg (DirectSum.of (GradedPiece f) k x) =
      DirectSum.of (GradedPiece f') k (mapGradedPiece hg k x) :=
  DirectSum.toModule_lof R k x

/-- On a `DirectSum.lof` homogeneous element in degree `k`, `mapAssociatedGraded hg` acts by
`mapGradedPiece hg k`. -/
@[simp]
theorem mapAssociatedGraded_lof {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (k : ℕ) (x : GradedPiece f k) :
    mapAssociatedGraded hg (DirectSum.lof R ℕ (GradedPiece f) k x) =
      DirectSum.lof R ℕ (GradedPiece f') k (mapGradedPiece hg k x) :=
  DirectSum.toModule_lof R k x

/-- In every degree `k`, the `k`-th component of `mapAssociatedGraded hg z` is
`mapGradedPiece hg k (z k)`. -/
@[simp, grind =]
theorem mapAssociatedGraded_apply {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) (z : AssociatedGraded f) (k : ℕ) :
    mapAssociatedGraded hg z k = mapGradedPiece hg k (z k) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [mapAssociatedGraded_of]
    by_cases hik : k = i
    · subst hik; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hik, DirectSum.of_eq_of_ne _ _ _ hik, map_zero]
  | add x y hx hy => simp [hx, hy]

/-- Compatibility of `mapAssociatedGraded` with equality of underlying algebra homomorphisms. -/
theorem mapAssociatedGraded_congr {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g₁ g₂ : A →ₐ[R] B}
    (hg₁ : IsFilteredAlgHom f f' g₁) (hg₂ : IsFilteredAlgHom f f' g₂) (h : g₁ = g₂) :
    mapAssociatedGraded hg₁ = mapAssociatedGraded hg₂ := by subst h; rfl

/-- The identity filtered algebra homomorphism induces the identity algebra homomorphism on the
associated graded algebra. -/
@[simp]
theorem mapAssociatedGraded_id (f : M →ₗ[R] A) :
    mapAssociatedGraded (IsFilteredAlgHom.id f) = AlgHom.id R (AssociatedGraded f) := by
  apply DirectSum.algHom_ext; intro k x; simp

/-- Composition of filtered algebra homomorphisms induces composition of associated-graded algebra
homomorphisms. -/
theorem mapAssociatedGraded_comp {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {f'' : P →ₗ[R] C}
    {g : A →ₐ[R] B} {h : B →ₐ[R] C}
    (hh : IsFilteredAlgHom f' f'' h) (hg : IsFilteredAlgHom f f' g) :
    mapAssociatedGraded (hh.comp hg) =
      (mapAssociatedGraded hh).comp (mapAssociatedGraded hg) := by
  apply DirectSum.algHom_ext
  intro k x
  rw [AlgHom.comp_apply, mapAssociatedGraded_of, mapAssociatedGraded_of, mapAssociatedGraded_of]
  exact congrArg (DirectSum.of (GradedPiece f'') k)
    (LinearMap.congr_fun (mapGradedPiece_comp hh hg k) x)

/-- `mapAssociatedGraded hg` is surjective if and only if `mapGradedPiece hg k` is surjective for
every degree `k`. -/
theorem mapAssociatedGraded_surjective_iff {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) :
    Function.Surjective (mapAssociatedGraded hg) ↔
      ∀ k : ℕ, Function.Surjective (mapGradedPiece hg k) := by
  refine ⟨fun hsurj k y ↦ ?_, fun hsurj w ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (DirectSum.of (GradedPiece f') k y)
    refine ⟨z k, ?_⟩
    simpa only [mapAssociatedGraded_apply, DirectSum.of_eq_same] using
      congrArg (fun w : AssociatedGraded f' ↦ w k) hz
  · induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of k y =>
      obtain ⟨x, rfl⟩ := hsurj k y
      exact ⟨DirectSum.of (GradedPiece f) k x, mapAssociatedGraded_of hg k x⟩
    | add u v hu hv =>
      obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv
      exact ⟨u' + v', map_add _ u' v'⟩

/-- `mapAssociatedGraded hg` is injective if and only if `mapGradedPiece hg k` is injective for
every degree `k`. -/
theorem mapAssociatedGraded_injective_iff {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {g : A →ₐ[R] B}
    (hg : IsFilteredAlgHom f f' g) :
    Function.Injective (mapAssociatedGraded hg) ↔
      ∀ k : ℕ, Function.Injective (mapGradedPiece hg k) := by
  refine ⟨fun hinj k x y hxy ↦ DirectSum.of_injective (i := k) (hinj ?_), fun hinj z₁ z₂ hz ↦ ?_⟩
  · rw [mapAssociatedGraded_of, mapAssociatedGraded_of, hxy]
  · ext k
    apply hinj k
    simpa only [mapAssociatedGraded_apply] using
      congrArg (fun w : AssociatedGraded f' ↦ w k) hz

/-- The `R`-algebra equivalence `AssociatedGraded f ≃ₐ[R] AssociatedGraded f'` induced by a
filtered algebra equivalence `e : A ≃ₐ[R] B`. -/
noncomputable def mapAssociatedGradedAlgEquiv {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom) :
    AssociatedGraded f ≃ₐ[R] AssociatedGraded f' :=
  AlgEquiv.ofAlgHom (mapAssociatedGraded he) (mapAssociatedGraded hes)
    (by rw [← mapAssociatedGraded_comp,
      mapAssociatedGraded_congr (he.comp hes) (IsFilteredAlgHom.id f')
        (AlgHom.ext e.apply_symm_apply), mapAssociatedGraded_id])
    (by rw [← mapAssociatedGraded_comp,
      mapAssociatedGraded_congr (hes.comp he) (IsFilteredAlgHom.id f)
        (AlgHom.ext e.symm_apply_apply), mapAssociatedGraded_id])

/-- The underlying `R`-algebra homomorphism of `mapAssociatedGradedAlgEquiv e he hes` is
`mapAssociatedGraded he`. -/
theorem mapAssociatedGradedAlgEquiv_toAlgHom {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom) :
    (mapAssociatedGradedAlgEquiv e he hes).toAlgHom = mapAssociatedGraded he := by rfl

/-- Applying `mapAssociatedGradedAlgEquiv e he hes` agrees with applying
`mapAssociatedGraded he`. -/
@[simp]
theorem mapAssociatedGradedAlgEquiv_apply {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (z : AssociatedGraded f) :
    mapAssociatedGradedAlgEquiv e he hes z = mapAssociatedGraded he z := by rfl

/-- The inverse of `mapAssociatedGradedAlgEquiv e he hes` is
`mapAssociatedGradedAlgEquiv e.symm hes he`. -/
@[simp]
theorem mapAssociatedGradedAlgEquiv_symm {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom) :
    (mapAssociatedGradedAlgEquiv e he hes).symm = mapAssociatedGradedAlgEquiv e.symm hes he := by
  rfl

/-- Applying `(mapAssociatedGradedAlgEquiv e he hes).symm` agrees with applying
`mapAssociatedGraded hes`. -/
theorem mapAssociatedGradedAlgEquiv_symm_apply {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (w : AssociatedGraded f') :
    (mapAssociatedGradedAlgEquiv e he hes).symm w = mapAssociatedGraded hes w := by rfl

/-- On a homogeneous element in degree `k`, `mapAssociatedGradedAlgEquiv e he hes` acts by
`mapGradedPiece he k`. -/
theorem mapAssociatedGradedAlgEquiv_of {f : M →ₗ[R] A} {f' : N →ₗ[R] B} (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom f f' e.toAlgHom) (hes : IsFilteredAlgHom f' f e.symm.toAlgHom)
    (k : ℕ) (x : GradedPiece f k) :
    mapAssociatedGradedAlgEquiv e he hes (DirectSum.of (GradedPiece f) k x) =
      DirectSum.of (GradedPiece f') k (mapGradedPiece he k x) :=
  mapAssociatedGraded_of he k x

/-- The identity filtered algebra equivalence induces `AlgEquiv.refl` on the associated graded
algebra. -/
@[simp]
theorem mapAssociatedGradedAlgEquiv_refl (f : M →ₗ[R] A) :
    mapAssociatedGradedAlgEquiv AlgEquiv.refl (IsFilteredAlgHom.id f) (IsFilteredAlgHom.id f) =
      AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (mapAssociatedGraded_id f)

/-- Composition of filtered algebra equivalences induces composition of associated-graded algebra
equivalences. -/
@[simp]
theorem mapAssociatedGradedAlgEquiv_trans {f : M →ₗ[R] A} {f' : N →ₗ[R] B} {f'' : P →ₗ[R] C}
    (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C)
    (he₁ : IsFilteredAlgHom f f' e₁.toAlgHom) (hes₁ : IsFilteredAlgHom f' f e₁.symm.toAlgHom)
    (he₂ : IsFilteredAlgHom f' f'' e₂.toAlgHom) (hes₂ : IsFilteredAlgHom f'' f' e₂.symm.toAlgHom) :
    (mapAssociatedGradedAlgEquiv e₁ he₁ hes₁).trans (mapAssociatedGradedAlgEquiv e₂ he₂ hes₂) =
      mapAssociatedGradedAlgEquiv (e₁.trans e₂) (he₂.comp he₁) (hes₁.comp hes₂) :=
  AlgEquiv.coe_toAlgHom_injective (mapAssociatedGraded_comp he₂ he₁).symm

/-- Constructor for `mapAssociatedGradedAlgEquiv` from
`(1 ⊔ range f).map e.toLinearMap = 1 ⊔ range f'`. -/
noncomputable def mapAssociatedGradedAlgEquivOfMapEq {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    (e : A ≃ₐ[R] B)
    (h : (1 ⊔ LinearMap.range f).map e.toLinearMap = 1 ⊔ LinearMap.range f') :
    AssociatedGraded f ≃ₐ[R] AssociatedGraded f' :=
  mapAssociatedGradedAlgEquiv e (isFilteredAlgHom_of_map_eq (g := e.toAlgHom) h)
    (isFilteredAlgHom_symm_of_map_eq e h)

/-- Applying `mapAssociatedGradedAlgEquivOfMapEq e h` agrees with applying `mapAssociatedGraded`
for `e.toAlgHom`. -/
@[simp]
theorem mapAssociatedGradedAlgEquivOfMapEq_apply {f : M →ₗ[R] A} {f' : N →ₗ[R] B}
    (e : A ≃ₐ[R] B)
    (h : (1 ⊔ LinearMap.range f).map e.toLinearMap = 1 ⊔ LinearMap.range f')
    (z : AssociatedGraded f) :
    mapAssociatedGradedAlgEquivOfMapEq e h z =
      mapAssociatedGraded (isFilteredAlgHom_of_map_eq (g := e.toAlgHom) h) z := by rfl

end AssociatedGradedFunctor

/-! ### 3. Symbol ideal lattice laws and quotient associated graded isomorphism -/

section SymbolIdealAndQuotient

variable {R : Type u} [CommRing R] {M : Type v₁} [AddCommMonoid M] [Module R M]
  {A : Type w₁} [Ring A] [_root_.Algebra R A] (f : M →ₗ[R] A)

/-- The degree-`n` symbol submodule of the zero left ideal is `⊥`. -/
@[simp]
theorem symbolSubmodule_bot (n : ℕ) : symbolSubmodule f (⊥ : Ideal A) n = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨a, ha, rfl⟩ := exists_mem_of_mem_symbolSubmodule f hz
  have hzero : a = 0 := Subtype.ext (Ideal.mem_bot.mp ha)
  simp [hzero]

/-- The symbol ideal of the zero left ideal is `⊥`. -/
@[simp]
theorem symbolIdeal_bot : symbolIdeal f (⊥ : Ideal A) = ⊥ := by
  ext z; simp [DirectSum.ext_iff]

/-- The degree-`n` symbol submodule of the top ideal `⊤` is `⊤`. -/
@[simp]
theorem symbolSubmodule_top (n : ℕ) : symbolSubmodule f (⊤ : Ideal A) n = ⊤ :=
  eq_top_iff.mpr fun z _ ↦ Submodule.Quotient.induction_on _ z fun a ↦
    mk_mem_symbolSubmodule f a Submodule.mem_top

/-- The symbol ideal of the top ideal `⊤` is `⊤`. -/
@[simp]
theorem symbolIdeal_top : symbolIdeal f (⊤ : Ideal A) = ⊤ := by ext z; simp

/-- The join of two symbol submodules lies inside the symbol submodule of the join. -/
theorem symbolSubmodule_sup_le (I J : Ideal A) (n : ℕ) :
    symbolSubmodule f I n ⊔ symbolSubmodule f J n ≤ symbolSubmodule f (I ⊔ J) n :=
  sup_le
    (symbolSubmodule_le_of_symbolIdeal_le f (symbolIdeal_mono f le_sup_left) n)
    (symbolSubmodule_le_of_symbolIdeal_le f (symbolIdeal_mono f le_sup_right) n)

/-- The join of two symbol ideals lies inside the symbol ideal of the join. -/
theorem symbolIdeal_sup_le (I J : Ideal A) :
    symbolIdeal f I ⊔ symbolIdeal f J ≤ symbolIdeal f (I ⊔ J) :=
  sup_le (symbolIdeal_mono f le_sup_left) (symbolIdeal_mono f le_sup_right)

/-- The symbol submodule of the meet of two left ideals lies inside the meet of their symbol
submodules. -/
theorem symbolSubmodule_inf_le (I J : Ideal A) (n : ℕ) :
    symbolSubmodule f (I ⊓ J) n ≤ symbolSubmodule f I n ⊓ symbolSubmodule f J n :=
  le_inf
    (symbolSubmodule_le_of_symbolIdeal_le f (symbolIdeal_mono f inf_le_left) n)
    (symbolSubmodule_le_of_symbolIdeal_le f (symbolIdeal_mono f inf_le_right) n)

/-- The symbol ideal of the meet of two left ideals lies inside the meet of their symbol ideals. -/
theorem symbolIdeal_le_inf (I J : Ideal A) :
    symbolIdeal f (I ⊓ J) ≤ symbolIdeal f I ⊓ symbolIdeal f J :=
  le_inf (symbolIdeal_mono f inf_le_left) (symbolIdeal_mono f inf_le_right)

/-- For a two-sided ideal `I`, the symbols of `I` absorb homogeneous multiplication on the right as
well as on the left. -/
theorem gradedMul_mem_symbolSubmodule_right (I : Ideal A) [I.IsTwoSided] (i j : ℕ)
    {x : GradedPiece f i} (hx : x ∈ symbolSubmodule f I i) (y : GradedPiece f j) :
    gradedMul f i j x y ∈ symbolSubmodule f I (i + j) :=
  Submodule.Quotient.induction_on _ y fun b ↦ by
    obtain ⟨a, ha, rfl⟩ := exists_mem_of_mem_symbolSubmodule f hx
    rw [gradedMul_apply_mk]
    exact mk_mem_symbolSubmodule f _ (Ideal.mul_mem_right (b : A) I ha)

/-- The symbol ideal of a two-sided ideal `I` of `A` is a two-sided ideal of
`AssociatedGraded f`. -/
scoped instance symbolIdeal_isTwoSided (I : Ideal A) [I.IsTwoSided] :
    (symbolIdeal f I).IsTwoSided := by
  refine ⟨fun {x y} hx ↦ ?_⟩
  rw [mem_symbolIdeal_iff] at hx ⊢
  intro n
  classical
  rw [DirectSum.mul_eq_sum_support_ghas_mul, DFinsupp.finsetSum_apply]
  refine Submodule.sum_mem _ fun ij _ ↦ ?_
  by_cases h : n = ij.1 + ij.2
  · subst h
    rw [DirectSum.of_eq_same, gradedGMul_mul]
    exact gradedMul_mem_symbolSubmodule_right f I ij.1 ij.2 (hx ij.1) (y ij.2)
  · rw [DirectSum.of_eq_of_ne _ _ _ h]
    exact Submodule.zero_mem _

/-- The projected `R`-linear generating family `M →ₗ[R] A ⧸ I` induced by `f : M →ₗ[R] A` modulo a
two-sided ideal `I`. -/
def quotientLinearMap (I : Ideal A) [I.IsTwoSided] : M →ₗ[R] A ⧸ I :=
  (Ideal.Quotient.mkₐ R I).toLinearMap.comp f

/-- Definitional equation for `PaperLib.Algebra.wordFiltration.quotientLinearMap`. -/
theorem quotientLinearMap_def (I : Ideal A) [I.IsTwoSided] :
    quotientLinearMap f I = (Ideal.Quotient.mkₐ R I).toLinearMap.comp f := by rfl

/-- Evaluating `quotientLinearMap f I` at `m` yields `Ideal.Quotient.mk I (f m)`. -/
@[simp, grind =]
theorem quotientLinearMap_apply (I : Ideal A) [I.IsTwoSided] (m : M) :
    quotientLinearMap f I m = Ideal.Quotient.mk I (f m) := by rfl

/-- The canonical quotient algebra homomorphism `Ideal.Quotient.mkₐ R I : A →ₐ[R] A ⧸ I` is
generator-compatible with `f` and `quotientLinearMap f I`. -/
theorem isFilteredAlgHom_quotientMkₐ (I : Ideal A) [I.IsTwoSided] :
    IsFilteredAlgHom f (quotientLinearMap f I) (Ideal.Quotient.mkₐ R I) :=
  isFilteredAlgHom_of_comp_eq LinearMap.id (LinearMap.comp_id _).symm

/-- Each word-filtration step of `A ⧸ I` is the image of the corresponding step of `A` under the
quotient projection. -/
theorem map_wordFiltration_quotientMkₐ (I : Ideal A) [I.IsTwoSided] (k : ℕ) :
    (wordFiltration f k).map (Ideal.Quotient.mkₐ R I).toLinearMap =
      wordFiltration (quotientLinearMap f I) k :=
  map_wordFiltration_eq_of_surjective f LinearMap.id Function.surjective_id
    (Ideal.Quotient.mkₐ R I) (quotientLinearMap f I) (LinearMap.comp_id _).symm k

/-- Each preceding word-filtration step of `A ⧸ I` is the image of the corresponding preceding step
of `A` under the quotient projection. -/
theorem map_wordFiltrationPrevious_quotientMkₐ (I : Ideal A) [I.IsTwoSided] (k : ℕ) :
    (wordFiltrationPrevious f k).map (Ideal.Quotient.mkₐ R I).toLinearMap =
      wordFiltrationPrevious (quotientLinearMap f I) k :=
  map_wordFiltrationPrevious_eq_of_surjective f LinearMap.id Function.surjective_id
    (Ideal.Quotient.mkₐ R I) (quotientLinearMap f I) (LinearMap.comp_id _).symm k

/-- The induced map on degree-`k` graded pieces along `Ideal.Quotient.mkₐ R I` is surjective. -/
theorem mapGradedPiece_quotientMkₐ_surjective (I : Ideal A) [I.IsTwoSided] (k : ℕ) :
    Function.Surjective (mapGradedPiece (isFilteredAlgHom_quotientMkₐ f I) k) :=
  mapGradedPiece_surjective_of_mapStep_surjective (isFilteredAlgHom_quotientMkₐ f I)
    (mapStep_surjective_of_wordFiltration_map_eq (isFilteredAlgHom_quotientMkₐ f I)
      (map_wordFiltration_quotientMkₐ f I k))

/-- **Degreewise kernel of the quotient graded map**: the kernel of `mapGradedPiece` along
`Ideal.Quotient.mkₐ R I` in degree `k` is precisely `symbolSubmodule f I k`. -/
theorem ker_mapGradedPiece_quotientMkₐ (I : Ideal A) [I.IsTwoSided] (k : ℕ) :
    LinearMap.ker (mapGradedPiece (isFilteredAlgHom_quotientMkₐ f I) k) =
      symbolSubmodule f I k := by
  refine le_antisymm ?_ ?_
  · intro z; refine Submodule.Quotient.induction_on _ z fun x hz ↦ ?_
    rw [LinearMap.mem_ker, mapGradedPiece_mk, gradedPiece_mk_eq_zero_iff,
      coe_mapStep_apply, ← map_wordFiltrationPrevious_quotientMkₐ f I k] at hz
    obtain ⟨y, hy, hyx⟩ := hz
    simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at hyx
    have hsub : (x : A) - y ∈ I := Ideal.Quotient.eq.mp hyx.symm
    have hx_eq : x = ⟨(x : A) - y, Submodule.sub_mem _ x.2 (wordFiltrationPrevious_le f k hy)⟩ +
        ⟨y, wordFiltrationPrevious_le f k hy⟩ := Subtype.ext (sub_add_cancel _ _).symm
    rw [hx_eq, Submodule.Quotient.mk_add,
      (gradedPiece_mk_eq_zero_iff f ⟨y, wordFiltrationPrevious_le f k hy⟩).mpr hy, add_zero]
    exact mk_mem_symbolSubmodule f _ hsub
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := exists_mem_of_mem_symbolSubmodule f hz
    rw [LinearMap.mem_ker, mapGradedPiece_mk, gradedPiece_mk_eq_zero_iff, coe_mapStep_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Submodule.zero_mem _

/-- The associated-graded algebra homomorphism induced by `Ideal.Quotient.mkₐ R I` is
surjective. -/
theorem mapAssociatedGraded_quotientMkₐ_surjective (I : Ideal A) [I.IsTwoSided] :
    Function.Surjective (mapAssociatedGraded (isFilteredAlgHom_quotientMkₐ f I)) :=
  (mapAssociatedGraded_surjective_iff (isFilteredAlgHom_quotientMkₐ f I)).mpr
    (mapGradedPiece_quotientMkₐ_surjective f I)

/-- **Kernel of the quotient associated-graded homomorphism**: the kernel of `mapAssociatedGraded`
along `Ideal.Quotient.mkₐ R I` equals `symbolIdeal f I`. -/
theorem ker_mapAssociatedGraded_quotientMkₐ (I : Ideal A) [I.IsTwoSided] :
    RingHom.ker (mapAssociatedGraded (isFilteredAlgHom_quotientMkₐ f I) :
      AssociatedGraded f →+* AssociatedGraded (quotientLinearMap f I)) =
      symbolIdeal f I := by
  ext z
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, DirectSum.ext_iff, mem_symbolIdeal_iff]
  exact forall_congr' fun k ↦ by
    rw [mapAssociatedGraded_apply, DirectSum.zero_apply, ← LinearMap.mem_ker,
      ker_mapGradedPiece_quotientMkₐ]

/-- **Quotient associated-graded algebra isomorphism**: for any two-sided ideal `I` of `A`, the
quotient of `AssociatedGraded f` by `symbolIdeal f I` is canonically `R`-algebra isomorphic to the
associated graded algebra `AssociatedGraded (quotientLinearMap f I)` of `A ⧸ I`. -/
noncomputable def quotientSymbolIdealAlgEquiv (I : Ideal A) [I.IsTwoSided] :
    (AssociatedGraded f ⧸ symbolIdeal f I) ≃ₐ[R] AssociatedGraded (quotientLinearMap f I) :=
  (Ideal.quotientEquivAlgOfEq R (ker_mapAssociatedGraded_quotientMkₐ f I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (mapAssociatedGraded_quotientMkₐ_surjective f I))

/-- Definitional equation for `PaperLib.Algebra.wordFiltration.quotientSymbolIdealAlgEquiv`. -/
theorem quotientSymbolIdealAlgEquiv_def (I : Ideal A) [I.IsTwoSided] :
    quotientSymbolIdealAlgEquiv f I =
      (Ideal.quotientEquivAlgOfEq R (ker_mapAssociatedGraded_quotientMkₐ f I).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective
          (mapAssociatedGraded_quotientMkₐ_surjective f I)) := by rfl

/-- On a quotient class `Ideal.Quotient.mk (symbolIdeal f I) z`, `quotientSymbolIdealAlgEquiv f I`
evaluates to `mapAssociatedGraded (isFilteredAlgHom_quotientMkₐ f I) z`. -/
@[simp, grind =]
theorem quotientSymbolIdealAlgEquiv_mk (I : Ideal A) [I.IsTwoSided] (z : AssociatedGraded f) :
    quotientSymbolIdealAlgEquiv f I (Ideal.Quotient.mk (symbolIdeal f I) z) =
      mapAssociatedGraded (isFilteredAlgHom_quotientMkₐ f I) z :=
  (congrArg (Ideal.quotientKerAlgEquivOfSurjective (mapAssociatedGraded_quotientMkₐ_surjective f I))
    (Ideal.quotientEquivAlgOfEq_mk R (ker_mapAssociatedGraded_quotientMkₐ f I).symm z)).trans
      (Ideal.quotientKerAlgEquivOfSurjective_mk (mapAssociatedGraded_quotientMkₐ_surjective f I) z)

end SymbolIdealAndQuotient

end wordFiltration

end PaperLib.Algebra
