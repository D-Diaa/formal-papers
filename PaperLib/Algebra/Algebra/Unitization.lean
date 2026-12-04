module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.Algebra.Unitization

import Mathlib.Algebra.Algebra.Spectrum.Pi
import TauCeti.Algebra.Algebra.Hom

/-!
# Forced Unitizations: Functoriality, Unital Product Splitting, and Augmentation Ideals

This module develops functoriality, unital product splittings, spectral consequences, and the
ideal-theoretic structure of the augmentation kernel for Mathlib's forced unitization
`Unitization R A` ($R \ltimes A$), extending `Mathlib.Algebra.Algebra.Unitization` and
`TauCeti.Algebra.Algebra.Unitization`:

1. **Exact preservation and reflection of injectivity and surjectivity, and isomorphism
   functoriality (`Unitization.map_injective_iff`, `Unitization.map_surjective_iff`,
   `Unitization.map_bijective_iff`, `Unitization.congrOfInverse`,
   `Unitization.congrOfLinearEquiv`)**: shows that `Unitization.map f` is injective (resp.
   surjective, bijective) if and only if `f : A →ₙₐ[R] B` is, and upgrades mutually inverse
   non-unital `R`-algebra homomorphisms or multiplicative `R`-linear equivalences to unital
   `R`-algebra equivalences `Unitization R A ≃ₐ[R] Unitization R B`.
2. **Canonical product splitting for unital algebras (`Unitization.toProdAlgHom`,
   `Unitization.algEquivProd`) and spectra (`Unitization.spectrum_inr_eq_union`,
   `Unitization.spectrum_inr_eq_insert_zero`)**: constructs the canonical unital `R`-algebra
   homomorphism `x ↦ (x.fst, algebraMap R A x.fst + x.snd)` into `R × A` over any commutative
   semiring `R`, upgrades it over a commutative ring `R` and unital `R`-algebra `A` to an explicit
   isomorphism `Unitization R A ≃ₐ[R] R × A` with inverse `(r, b) ↦ (r, b - algebraMap R A r)`,
   and deduces `spectrum R (a : Unitization R A) = spectrum R (0 : R) ∪ spectrum R a` (hence
   `insert 0 (spectrum k a)` over a field `k`).
3. **Augmentation kernel ideal and exact essential-ideal dichotomy
   (`Unitization.mem_ker_fstHom_iff`, `Unitization.coe_ker_fstHom_eq_range_inr`,
   `Unitization.ker_fstHom_isMaximal`, `Unitization.ker_fstHom_essential_iff_not_exists_identity`,
   `Unitization.ker_fstHom_inf_ne_bot_of_not_isIdempotentElem`)**: identifies the augmentation
   kernel `RingHom.ker (Unitization.fstHom R A)` with `{x | x.fst = 0} = Set.range inr`, records
   its maximality over a field `k`, and proves that over a field `k` this kernel is essential among
   two-sided ideals of `Unitization k A` if and only if `A` has no two-sided multiplicative
   identity, together with concrete positive and negative witnesses over `ℚ`.

## Main declarations

- `Unitization.map_injective_iff`, `Unitization.map_surjective_iff`,
  `Unitization.map_bijective_iff`: `Unitization.map` preserves and reflects injectivity,
  surjectivity, and bijectivity.
- `Unitization.congrOfInverse`, `Unitization.congrOfLinearEquiv`: functorial `AlgEquiv`
  constructions on `Unitization`.
- `Unitization.toProdAlgHom`, `Unitization.algEquivProd`,
  `Unitization.algEquivProd_mk_one_neg_one`: unital splitting `Unitization R A →ₐ[R] R × A` and
  isomorphism `Unitization R A ≃ₐ[R] R × A`.
- `Unitization.spectrum_inr_eq_union`, `Unitization.spectrum_inr_eq_insert_zero`: spectrum of
  `inr a` inside the forced unitization of a unital algebra.
- `Unitization.mem_ker_fstHom_iff`, `Unitization.coe_ker_fstHom_eq_range_inr`,
  `Unitization.ker_fstHom_isMaximal`: characterization and maximality of the augmentation ideal.
- `Unitization.ker_fstHom_essential_iff_not_exists_identity`,
  `Unitization.ker_fstHom_inf_ne_bot_of_not_isIdempotentElem`: exact criterion for the augmentation
  ideal to be essential among two-sided ideals over a field, and non-idempotent sufficient
  condition.
- `Unitization.sqZeroRatSubalgebra`, `Unitization.ker_fstHom_essential_sqZeroRatSubalgebra`,
  `Unitization.exists_twoSided_ideal_ne_bot_inf_ker_fstHom_eq_bot_rat`: concrete positive and
  negative witnesses over `ℚ`.
-/

public section

namespace Unitization

/-! ### 1. Injectivity, surjectivity, and isomorphism functoriality of `Unitization.map` -/

section Functoriality

variable {R A B : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- `Unitization.map f` is injective if and only if the underlying non-unital `R`-algebra
homomorphism `f : A →ₙₐ[R] B` is injective. -/
@[simp, grind =]
theorem map_injective_iff {f : A →ₙₐ[R] B} :
    Function.Injective (Unitization.map (R := R) f) ↔ Function.Injective f := by
  constructor
  · intro hf a₁ a₂ ha
    apply inr_injective (R := R)
    apply hf
    rw [map_inr, map_inr, ha]
  · intro hf x y hxy
    ext
    · simpa only [fst_map] using congrArg (fun z ↦ z.fst) hxy
    · exact hf (by simpa only [snd_map] using congrArg (fun z ↦ z.snd) hxy)

/-- `Unitization.map f` is surjective if and only if the underlying non-unital `R`-algebra
homomorphism `f : A →ₙₐ[R] B` is surjective. -/
@[simp, grind =]
theorem map_surjective_iff {f : A →ₙₐ[R] B} :
    Function.Surjective (Unitization.map (R := R) f) ↔ Function.Surjective f := by
  constructor
  · intro hf b
    obtain ⟨x, hx⟩ := hf (b : Unitization R B)
    exact ⟨x.snd, by simpa only [snd_map, snd_inr] using congrArg (fun z ↦ z.snd) hx⟩
  · intro hf y
    obtain ⟨a, ha⟩ := hf y.snd
    refine ⟨inl y.fst + (a : Unitization R A), ?_⟩
    rw [map_add, map_inl, map_inr, ha, algebraMap_eq_inl, inl_fst_add_inr_snd_eq]

/-- `Unitization.map f` is bijective if and only if the underlying non-unital `R`-algebra
homomorphism `f : A →ₙₐ[R] B` is bijective. -/
@[simp, grind =]
theorem map_bijective_iff {f : A →ₙₐ[R] B} :
    Function.Bijective (Unitization.map (R := R) f) ↔ Function.Bijective f :=
  and_congr map_injective_iff map_surjective_iff

/-- Mutually inverse non-unital `R`-algebra homomorphisms `f : A →ₙₐ[R] B` and `g : B →ₙₐ[R] A`
induce a unital `R`-algebra isomorphism `Unitization R A ≃ₐ[R] Unitization R B`. -/
noncomputable def congrOfInverse (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (hgf : g.comp f = NonUnitalAlgHom.id R A) (hfg : f.comp g = NonUnitalAlgHom.id R B) :
    Unitization R A ≃ₐ[R] Unitization R B :=
  AlgEquiv.ofAlgHom (Unitization.map (R := R) f) (Unitization.map (R := R) g)
    (by rw [← Unitization.map_comp, hfg, Unitization.map_id])
    (by rw [← Unitization.map_comp, hgf, Unitization.map_id])

/-- Explicit characterization of `Unitization.congrOfInverse` on underlying `AlgHom`s. -/
theorem congrOfInverse_def (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (hgf : g.comp f = NonUnitalAlgHom.id R A) (hfg : f.comp g = NonUnitalAlgHom.id R B) :
    (congrOfInverse f g hgf hfg : Unitization R A →ₐ[R] Unitization R B) =
      Unitization.map (R := R) f := by
  rfl

/-- Pointwise evaluation of `Unitization.congrOfInverse` via `Unitization.map`. -/
@[simp, grind =]
theorem congrOfInverse_apply (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (hgf : g.comp f = NonUnitalAlgHom.id R A) (hfg : f.comp g = NonUnitalAlgHom.id R B)
    (x : Unitization R A) :
    congrOfInverse f g hgf hfg x = Unitization.map (R := R) f x := by
  rfl

/-- Pointwise evaluation of the inverse of `Unitization.congrOfInverse` via `Unitization.map`. -/
@[simp, grind =]
theorem congrOfInverse_symm_apply (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (hgf : g.comp f = NonUnitalAlgHom.id R A) (hfg : f.comp g = NonUnitalAlgHom.id R B)
    (y : Unitization R B) :
    (congrOfInverse f g hgf hfg).symm y = Unitization.map (R := R) g y := by
  rfl

/-- `Unitization.congrOfInverse` maps `inl r` to `algebraMap R (Unitization R B) r`. -/
@[simp high, grind =]
theorem congrOfInverse_inl (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (hgf : g.comp f = NonUnitalAlgHom.id R A) (hfg : f.comp g = NonUnitalAlgHom.id R B)
    (r : R) :
    congrOfInverse f g hgf hfg (inl r) = algebraMap R (Unitization R B) r := by
  simp

/-- `Unitization.congrOfInverse` maps `inr a` to `inr (f a)`. -/
@[simp high, grind =]
theorem congrOfInverse_inr (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (hgf : g.comp f = NonUnitalAlgHom.id R A) (hfg : f.comp g = NonUnitalAlgHom.id R B)
    (a : A) :
    congrOfInverse f g hgf hfg (a : Unitization R A) = (f a : Unitization R B) := by
  simp

/-- Any `R`-linear equivalence `e : A ≃ₗ[R] B` preserving multiplication induces a unital
`R`-algebra equivalence `Unitization R A ≃ₐ[R] Unitization R B`. -/
noncomputable def congrOfLinearEquiv (e : A ≃ₗ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y) :
    Unitization R A ≃ₐ[R] Unitization R B :=
  let f : A →ₙₐ[R] B :=
    { e.toLinearMap with
      map_zero' := map_zero e
      map_mul' := hmul }
  let g : B →ₙₐ[R] A :=
    { e.symm.toLinearMap with
      map_zero' := map_zero e.symm
      map_mul' := fun u v ↦ e.injective (by simp [hmul]) }
  congrOfInverse f g (by ext a; simp [f, g]) (by ext b; simp [f, g])

/-- Explicit coordinate formula for `Unitization.congrOfLinearEquiv`. -/
@[simp, grind =]
theorem congrOfLinearEquiv_apply (e : A ≃ₗ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y)
    (x : Unitization R A) :
    congrOfLinearEquiv e hmul x = Unitization.mk (x.fst, e x.snd) := by
  ext <;> simp [congrOfLinearEquiv]

/-- Explicit inverse coordinate formula for `Unitization.congrOfLinearEquiv`. -/
@[simp, grind =]
theorem congrOfLinearEquiv_symm_apply (e : A ≃ₗ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y)
    (y : Unitization R B) :
    (congrOfLinearEquiv e hmul).symm y = Unitization.mk (y.fst, e.symm y.snd) := by
  ext <;> simp [congrOfLinearEquiv]

/-- `Unitization.congrOfLinearEquiv` maps `inl r` to `inl r`. -/
@[simp high, grind =]
theorem congrOfLinearEquiv_inl (e : A ≃ₗ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y)
    (r : R) :
    congrOfLinearEquiv e hmul (inl r) = inl r := by
  ext <;> simp

/-- `Unitization.congrOfLinearEquiv` maps `inr a` to `inr (e a)`. -/
@[simp high, grind =]
theorem congrOfLinearEquiv_inr (e : A ≃ₗ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y)
    (a : A) :
    congrOfLinearEquiv e hmul (a : Unitization R A) = (e a : Unitization R B) := by
  ext <;> simp

end Functoriality

/-! ### 2. Canonical product splitting of the forced unitization of a unital algebra -/

section SplitSemiring

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- For a unital `R`-algebra `A`, the canonical unital `R`-algebra homomorphism
`Unitization R A →ₐ[R] R × A` sending `(r, a)` to `(r, algebraMap R A r + a)`. -/
def toProdAlgHom : Unitization R A →ₐ[R] R × A :=
  AlgHom.prod (fstHom R A) (NonUnitalAlgHom.id R A).toAlgHom

/-- Explicit pairing definition of `Unitization.toProdAlgHom`. -/
theorem toProdAlgHom_def :
    toProdAlgHom R A = AlgHom.prod (fstHom R A) (NonUnitalAlgHom.id R A).toAlgHom := by
  rfl

variable {R A}

/-- Coordinate formula `(x.fst, algebraMap R A x.fst + x.snd)` for `Unitization.toProdAlgHom`. -/
@[simp, grind =]
theorem toProdAlgHom_apply (x : Unitization R A) :
    toProdAlgHom R A x = (x.fst, algebraMap R A x.fst + x.snd) := by
  rfl

/-- `Unitization.toProdAlgHom` embeds scalars diagonally as `(r, algebraMap R A r)`. -/
@[simp high, grind =]
theorem toProdAlgHom_inl (r : R) :
    toProdAlgHom R A (inl r) = (r, algebraMap R A r) := by
  simp

/-- `Unitization.toProdAlgHom` embeds `inr a` into the second factor as `(0, a)`. -/
@[simp high, grind =]
theorem toProdAlgHom_inr (a : A) :
    toProdAlgHom R A (a : Unitization R A) = (0, a) := by
  simp

end SplitSemiring

section SplitRing

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- When `R` is a commutative ring and `A` is a unital `R`-algebra with negation, the forced
unitization `Unitization R A` splits canonically as `R × A` via `(r, a) ↦ (r, algebraMap R A r + a)`
with inverse `(r, b) ↦ (r, b - algebraMap R A r)`. -/
def algEquivProd : Unitization R A ≃ₐ[R] R × A :=
  { toProdAlgHom R A with
    invFun := fun p ↦ Unitization.mk (p.1, p.2 - algebraMap R A p.1)
    left_inv := fun x ↦ Unitization.ext rfl (add_sub_cancel_left (algebraMap R A x.fst) x.snd)
    right_inv := fun p ↦ Prod.ext rfl (add_sub_cancel (algebraMap R A p.1) p.2) }

/-- Underlying `AlgHom` characterization of `Unitization.algEquivProd`. -/
theorem algEquivProd_def :
    (algEquivProd R A : Unitization R A →ₐ[R] R × A) = toProdAlgHom R A := by
  rfl

variable {R A}

/-- Forward coordinate formula `(x.fst, algebraMap R A x.fst + x.snd)` for
`Unitization.algEquivProd`. -/
@[simp, grind =]
theorem algEquivProd_apply (x : Unitization R A) :
    algEquivProd R A x = (x.fst, algebraMap R A x.fst + x.snd) := by
  rfl

/-- Inverse coordinate formula `Unitization.mk (p.1, p.2 - algebraMap R A p.1)` for
`Unitization.algEquivProd`. -/
@[simp, grind =]
theorem algEquivProd_symm_apply (p : R × A) :
    (algEquivProd R A).symm p = Unitization.mk (p.1, p.2 - algebraMap R A p.1) := by
  rfl

/-- `Unitization.algEquivProd` embeds scalars diagonally as `(r, algebraMap R A r)`. -/
@[simp high, grind =]
theorem algEquivProd_inl (r : R) :
    algEquivProd R A (inl r) = (r, algebraMap R A r) := by
  simp

/-- `Unitization.algEquivProd` embeds `inr a` into the second factor as `(0, a)`. -/
@[simp high, grind =]
theorem algEquivProd_inr (a : A) :
    algEquivProd R A (a : Unitization R A) = (0, a) := by
  simp

variable (R A) in
/-- Under `Unitization.algEquivProd`, the complementary central idempotent `Unitization.mk (1, -1)`
maps to the first-factor idempotent `(1, 0) : R × A`. -/
theorem algEquivProd_mk_one_neg_one :
    algEquivProd R A (Unitization.mk (1, -1)) = (1, 0) := by
  simp

variable (R A) in
/-- In the forced unitization of a unital `R`-algebra `A`, `Unitization.mk (1, -1)` is a central
idempotent complementary to `(1 : A)`. -/
theorem isIdempotentElem_and_mem_center_mk_one_neg_one :
    IsIdempotentElem (Unitization.mk (1, -1) : Unitization R A) ∧
      (Unitization.mk (1, -1) : Unitization R A) ∈ Subalgebra.center R (Unitization R A) := by
  refine ⟨?_, Subalgebra.mem_center_iff.mpr fun x ↦ ?_⟩
  · apply (algEquivProd R A).injective
    rw [map_mul, algEquivProd_mk_one_neg_one]
    simp
  · apply (algEquivProd R A).injective
    simp [mul_comm]

variable (R) in
/-- Over a commutative ring `R`, the `R`-spectrum of `inr a` in the forced unitization of a unital
`R`-algebra `A` is the union `spectrum R (0 : R) ∪ spectrum R a`. -/
theorem spectrum_inr_eq_union (a : A) :
    spectrum R (a : Unitization R A) = spectrum R (0 : R) ∪ spectrum R a := by
  rw [← AlgEquiv.spectrum_eq (algEquivProd R A) (a : Unitization R A), algEquivProd_inr,
    Prod.spectrum_eq]

end SplitRing

section SplitFieldSpectrum

/-- Over a field `k`, adjoining a new identity to a unital `k`-algebra `A` adjoins `0` to the
spectrum of every element: `spectrum k (a : Unitization k A) = insert 0 (spectrum k a)`. -/
theorem spectrum_inr_eq_insert_zero (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
    (a : A) :
    spectrum k (a : Unitization k A) = insert 0 (spectrum k a) := by
  rw [spectrum_inr_eq_union k a, spectrum.zero_eq, Set.singleton_union]

end SplitFieldSpectrum

/-! ### 3. Augmentation kernel ideal, maximality, and exact essential-ideal dichotomy -/

section AugmentationRing

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- An element `x : Unitization R A` lies in the augmentation kernel
`RingHom.ker (Unitization.fstHom R A)` if and only if its scalar coordinate `x.fst` vanishes. -/
@[simp high, grind =]
theorem mem_ker_fstHom_iff {x : Unitization R A} :
    x ∈ RingHom.ker (Unitization.fstHom R A : Unitization R A →+* R) ↔ x.fst = 0 :=
  Iff.rfl

variable (R A) in
/-- As a subset of `Unitization R A`, the augmentation kernel ideal coincides with the image of
`Unitization.inr : A → Unitization R A`. -/
theorem coe_ker_fstHom_eq_range_inr :
    (RingHom.ker (Unitization.fstHom R A : Unitization R A →+* R) : Set (Unitization R A)) =
      Set.range (Unitization.inr : A → Unitization R A) := by
  ext x
  rw [SetLike.mem_coe, mem_ker_fstHom_iff, Set.mem_range]
  refine ⟨fun hx ↦ ⟨x.snd, Unitization.ext (by simp [hx]) rfl⟩, ?_⟩
  rintro ⟨a, rfl⟩
  rfl

end AugmentationRing

section AugmentationField

variable (k A : Type*) [Field k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- Over a field `k`, the augmentation kernel `RingHom.ker (Unitization.fstHom k A)` is a maximal
ideal of `Unitization k A`. -/
theorem ker_fstHom_isMaximal :
    (RingHom.ker (Unitization.fstHom k A : Unitization k A →+* k)).IsMaximal :=
  AlgHom.ker_isMaximal (Unitization.fstHom k A)

/-- Over a field `k`, the augmentation ideal `RingHom.ker (Unitization.fstHom k A)` is essential
among two-sided ideals of `Unitization k A` if and only if `A` does not possess a two-sided
multiplicative identity element. -/
theorem ker_fstHom_essential_iff_not_exists_identity :
    (∀ (I : Ideal (Unitization k A)) [I.IsTwoSided],
      I ⊓ RingHom.ker (Unitization.fstHom k A : Unitization k A →+* k) = ⊥ → I = ⊥) ↔
      ¬ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b := by
  constructor
  · rintro hess ⟨e, he⟩
    let p : Unitization k A := Unitization.mk (1, -e)
    have hp_left : ∀ x : Unitization k A, x * p = x.fst • p := by
      intro x
      ext
      · simp [p]
      · simp only [snd_mul, snd_smul, p, smul_neg, mul_neg, one_smul, (he x.snd).2]
        abel
    have hp_right : ∀ x : Unitization k A, p * x = x.fst • p := by
      intro x
      ext
      · simp [p]
      · simp only [snd_mul, snd_smul, p, smul_neg, neg_mul, one_smul, (he x.snd).1]
        abel
    let I : Ideal (Unitization k A) :=
      { carrier := {y | ∃ r : k, y = r • p}
        zero_mem' := ⟨0, (zero_smul k p).symm⟩
        add_mem' := by
          rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
          exact ⟨r₁ + r₂, (add_smul r₁ r₂ p).symm⟩
        smul_mem' := by
          rintro x _ ⟨r, rfl⟩
          refine ⟨r * x.fst, ?_⟩
          rw [smul_eq_mul, mul_smul_comm, hp_left, smul_smul] }
    have hI_two : I.IsTwoSided :=
      ⟨by
        rintro y x ⟨r, rfl⟩
        refine ⟨r * x.fst, ?_⟩
        rw [smul_mul_assoc, hp_right, smul_smul]⟩
    have hIK : I ⊓ RingHom.ker (Unitization.fstHom k A : Unitization k A →+* k) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rcases Submodule.mem_inf.mp hy with ⟨⟨r, rfl⟩, hyK⟩
      rw [mem_ker_fstHom_iff] at hyK
      have hr : r = 0 := by simpa [p] using hyK
      simp [hr]
    have hI_bot : I = ⊥ := @hess I hI_two hIK
    have hp_mem : p ∈ I := ⟨1, (one_smul k p).symm⟩
    rw [hI_bot, Submodule.mem_bot] at hp_mem
    have h10 : (1 : k) = 0 := congrArg (fun z ↦ z.fst) hp_mem
    exact one_ne_zero h10
  · intro hne I _ hIK
    rw [eq_bot_iff]
    intro x hxI
    by_contra hx0
    rw [Submodule.mem_bot] at hx0
    have hxfst : x.fst ≠ 0 := by
      intro hf0
      have hxK : x ∈ RingHom.ker (Unitization.fstHom k A : Unitization k A →+* k) :=
        mem_ker_fstHom_iff.mpr hf0
      have hxbot : x ∈ (⊥ : Ideal (Unitization k A)) :=
        hIK ▸ Submodule.mem_inf.mpr ⟨hxI, hxK⟩
      exact hx0 ((Submodule.mem_bot _).mp hxbot)
    let y : Unitization k A := inl x.fst⁻¹ * x
    have hyI : y ∈ I := I.mul_mem_left (inl x.fst⁻¹) hxI
    have hy_fst : y.fst = 1 := by
      change x.fst⁻¹ * x.fst = 1
      exact inv_mul_cancel₀ hxfst
    let e : A := -y.snd
    refine hne ⟨e, fun b ↦ ⟨?_, ?_⟩⟩
    · have hybI : y * (b : Unitization k A) ∈ I := Ideal.mul_mem_right (b : Unitization k A) I hyI
      have hybK :
          y * (b : Unitization k A) ∈
            RingHom.ker (Unitization.fstHom k A : Unitization k A →+* k) := by
        rw [mem_ker_fstHom_iff, fst_mul, fst_inr, mul_zero]
      have hyb0 : y * (b : Unitization k A) = 0 :=
        (Submodule.mem_bot _).mp (hIK ▸ Submodule.mem_inf.mpr ⟨hybI, hybK⟩)
      have hsnd := congrArg (fun z ↦ z.snd) hyb0
      simp only [snd_mul, hy_fst, one_smul, fst_inr, zero_smul, add_zero, snd_inr, snd_zero] at hsnd
      have heb : b - e * b = 0 := by
        simpa [e, neg_mul, sub_eq_add_neg] using hsnd
      exact (sub_eq_zero.mp heb).symm
    · have hbyI : (b : Unitization k A) * y ∈ I := I.mul_mem_left (b : Unitization k A) hyI
      have hbyK :
          (b : Unitization k A) * y ∈
            RingHom.ker (Unitization.fstHom k A : Unitization k A →+* k) := by
        rw [mem_ker_fstHom_iff, fst_mul, fst_inr, zero_mul]
      have hby0 : (b : Unitization k A) * y = 0 :=
        (Submodule.mem_bot _).mp (hIK ▸ Submodule.mem_inf.mpr ⟨hbyI, hbyK⟩)
      have hsnd := congrArg (fun z ↦ z.snd) hby0
      simp only [snd_mul, fst_inr, zero_smul, hy_fst, one_smul, zero_add, snd_inr, snd_zero] at hsnd
      have hbe : b - b * e = 0 := by
        simpa [e, mul_neg, sub_eq_add_neg] using hsnd
      exact (sub_eq_zero.mp hbe).symm

end AugmentationField

section AugmentationNoIdempotent

/-- If `A` is a nontrivial non-unital `k`-algebra over a field `k` with no nonzero idempotent
element, then the augmentation ideal `RingHom.ker (Unitization.fstHom k A)` intersects every
nonzero two-sided ideal of `Unitization k A` nontrivially. -/
theorem ker_fstHom_inf_ne_bot_of_not_isIdempotentElem {k A : Type*} [Field k]
    [NonUnitalRing A] [Nontrivial A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (hidemp : ∀ a : A, a ≠ 0 → ¬ IsIdempotentElem a)
    (I : Ideal (Unitization k A)) [I.IsTwoSided] (hI : I ≠ ⊥) :
    I ⊓ RingHom.ker (Unitization.fstHom k A : Unitization k A →+* k) ≠ ⊥ := by
  have hne : ¬ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b := by
    rintro ⟨e, he⟩
    obtain ⟨b₀, hb₀⟩ := exists_ne (0 : A)
    have he0 : e ≠ 0 := by
      rintro rfl
      exact hb₀ (by simpa using (he b₀).1.symm)
    exact hidemp e he0 (he e).1
  intro hIK
  exact hI ((ker_fstHom_essential_iff_not_exists_identity k A).mpr hne I hIK)

end AugmentationNoIdempotent

/-! ### 4. Concrete positive and negative witnesses over `ℚ` -/

section Witnesses

/-- The nontrivial square-zero non-unital `ℚ`-subalgebra `{z : TrivSqZeroExt ℚ ℚ | z.fst = 0}`
consisting of purely infinitesimal dual numbers. -/
def sqZeroRatSubalgebra : NonUnitalSubalgebra ℚ (TrivSqZeroExt ℚ ℚ) where
  carrier := {z | z.fst = 0}
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [TrivSqZeroExt.fst_mul, hx, zero_mul]
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [TrivSqZeroExt.fst_add, hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' r {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [TrivSqZeroExt.fst_smul, hx, smul_zero]

/-- Membership in `Unitization.sqZeroRatSubalgebra` holds if and only if `z.fst = 0`. -/
@[simp, grind =]
theorem mem_sqZeroRatSubalgebra_iff {z : TrivSqZeroExt ℚ ℚ} :
    z ∈ sqZeroRatSubalgebra ↔ z.fst = 0 :=
  Iff.rfl

/-- `Unitization.sqZeroRatSubalgebra` is nontrivial, witnessed by `TrivSqZeroExt.inr 1 ≠ 0`. -/
scoped instance instNontrivialSqZeroRatSubalgebra : Nontrivial sqZeroRatSubalgebra :=
  ⟨⟨TrivSqZeroExt.inr 1, rfl⟩, 0, fun h ↦
    one_ne_zero (congrArg (fun z : sqZeroRatSubalgebra ↦ z.1.snd) h)⟩

/-- Positive essential-ideal witness: on `sqZeroRatSubalgebra`, no nonzero element is idempotent and
the augmentation kernel `RingHom.ker (Unitization.fstHom ℚ sqZeroRatSubalgebra)` has nonzero
intersection with every nonzero two-sided ideal. -/
theorem ker_fstHom_essential_sqZeroRatSubalgebra :
    (∀ a : sqZeroRatSubalgebra, a ≠ 0 → ¬ IsIdempotentElem a) ∧
      ∀ (I : Ideal (Unitization ℚ sqZeroRatSubalgebra)) [I.IsTwoSided],
        I ≠ ⊥ →
          I ⊓ RingHom.ker
            (Unitization.fstHom ℚ sqZeroRatSubalgebra :
              Unitization ℚ sqZeroRatSubalgebra →+* ℚ) ≠ ⊥ := by
  have hidemp : ∀ a : sqZeroRatSubalgebra, a ≠ 0 → ¬ IsIdempotentElem a := by
    intro a ha0 ha_idemp
    apply ha0
    rw [← ha_idemp]
    have ha_fst : (a : TrivSqZeroExt ℚ ℚ).fst = 0 := a.property
    apply Subtype.ext
    ext <;> simp [ha_fst]
  exact ⟨hidemp, fun I _ hI ↦ ker_fstHom_inf_ne_bot_of_not_isIdempotentElem hidemp I hI⟩

/-- Negative essential-ideal witness: on the unital algebra `ℚ`, there exists a nonzero two-sided
ideal of `Unitization ℚ ℚ` intersecting the augmentation kernel trivially. -/
theorem exists_twoSided_ideal_ne_bot_inf_ker_fstHom_eq_bot_rat :
    ∃ I : Ideal (Unitization ℚ ℚ),
      I.IsTwoSided ∧ I ≠ ⊥ ∧
        I ⊓ RingHom.ker (Unitization.fstHom ℚ ℚ : Unitization ℚ ℚ →+* ℚ) = ⊥ := by
  let φ : Unitization ℚ ℚ →+* ℚ :=
    (RingHom.snd ℚ ℚ).comp (algEquivProd ℚ ℚ : Unitization ℚ ℚ →+* ℚ × ℚ)
  refine ⟨RingHom.ker φ, inferInstance, ?_, ?_⟩
  · intro hbot
    have hp : Unitization.mk (1, -1) ∈ RingHom.ker φ := by
      simp [φ]
    rw [hbot, Submodule.mem_bot] at hp
    exact one_ne_zero (congrArg (fun z ↦ z.fst) hp)
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxφ, hxK⟩
    rw [RingHom.mem_ker] at hxφ
    rw [mem_ker_fstHom_iff] at hxK
    have hsnd : x.snd = 0 := by
      simpa [φ, hxK] using hxφ
    exact (Submodule.mem_bot _).mpr (Unitization.ext hxK hsnd)

end Witnesses

end Unitization
