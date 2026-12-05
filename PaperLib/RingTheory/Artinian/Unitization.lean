module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.RingTheory.LocalRing.Length

import Mathlib.RingTheory.Finiteness.Prod

/-!
# Local and Artinian Structure of Nilpotent Forced Unitizations

This module develops the commutative ring-theoretic theory of Mathlib's forced unitization
`Unitization R A` ($R \ltimes A$, with Dorroh multiplication
$(r_1, a_1)(r_2, a_2) = (r_1 r_2, r_1 \cdot a_2 + r_2 \cdot a_1 + a_1 a_2)$) when the non-unital
commutative $R$-algebra $A$ is nilpotent, over a commutative local or Artinian base ring $R$. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Nilpotency reflection and unit characterization
   (`PaperLib.Unitization.isNilpotent_inr`, `PaperLib.Unitization.isNilpotent_inr_of_pow`,
   `PaperLib.Unitization.isUnit_of_isUnit_fst_of_isNilpotent_inr`,
   `PaperLib.Unitization.isUnit_of_isUnit_fst_of_isNilpotent`,
   `PaperLib.Unitization.isUnit_iff_isUnit_fst_of_isNilpotent_inr`,
   `PaperLib.Unitization.isUnit_iff_isUnit_fst_of_isNilpotent`,
   `PaperLib.Unitization.isUnit_iff_isUnit_fst_of_forall_isNilpotent_inr`)**: proves that an
   element $a \in A$ with a `[Pow A ℕ]` instance compatible with `inr` (in particular, any unital
   commutative $R$-algebra $A$) satisfies `IsNilpotent (a : Unitization R A) ↔ IsNilpotent a`, and
   that whenever `(x.snd : Unitization R A)` is nilpotent, $x \in \mathrm{Unitization}\;R\;A$ is a
   unit if and only if its scalar coordinate $x.\mathrm{fst} \in R$ is a unit.
2. **Locality and maximal ideal (`PaperLib.Unitization.isLocalRing_of_forall_isNilpotent_inr`,
   `PaperLib.Unitization.mem_maximalIdeal_iff_of_forall_isNilpotent_inr`,
   `PaperLib.Unitization.maximalIdeal_eq_comap_fstHom_of_forall_isNilpotent_inr`,
   `PaperLib.Unitization.ker_fstHom_le_maximalIdeal_of_forall_isNilpotent_inr`,
   `PaperLib.Unitization.mem_maximalIdeal_iff_fst_eq_zero_of_forall_isNilpotent_inr`,
   `PaperLib.Unitization.maximalIdeal_eq_ker_fstHom_of_field`,
   `PaperLib.Unitization.isLocalHom_algebraMap`)**: proves unconditionally that the structural
   inclusion $R \to R \ltimes A$ is a local ring homomorphism (since `fstHom R A` is a left
   inverse), and when $R$ is local and every element of $A$ is nilpotent in `Unitization R A`,
   proves that `Unitization R A` is a local ring whose unique maximal ideal is
   $\mathrm{fst}^{-1}(\mathfrak{m}_R)$ (equaling $\ker(\mathrm{fst}) = \{0\} \times A$ when $R$
   is a field).
3. **Augmentation kernel, Artinianity, and length decomposition
   (`PaperLib.Unitization.fstHom_surjective`, `PaperLib.Unitization.ker_fstHom_eq`,
   `PaperLib.Unitization.kerFstLinearEquiv`, `PaperLib.Unitization.module_finite_of_finite`,
   `PaperLib.Unitization.isArtinianRing_of_finite`, `PaperLib.Unitization.length_restrictScalars`,
   `PaperLib.Unitization.length_self_eq_add_ker_fstHom`, `PaperLib.Unitization.length_self_le_add`,
   `PaperLib.Unitization.length_self_eq_add_of_forall_isNilpotent_inr`)**: proves surjectivity of
   `Unitization.fstHom R A`, characterizes its kernel as `{x | x.fst = 0}`, constructs the
   explicit $R$-linear equivalence `kerFstLinearEquiv : RingHom.ker (fstHom R A) ≃ₗ[R] A`,
   establishes $R$-finiteness and Artinianity of `Unitization R A` when $R$ is Artinian and $A$
   is finite over $R$, proves the $R$-module length formula
   $\mathrm{length}_R(R \ltimes A) = \mathrm{length}_R(R) + \mathrm{length}_R(A)$, and derives
   the exact self-length identity
   $\mathrm{length}_{R \ltimes A}(R \ltimes A) = \mathrm{length}_R(R) + \mathrm{length}_R(A)$
   for local nilpotent unitizations.

Non-vacuity and sharpness witnesses over `ℚ` (a cube-zero, non-square-zero non-unital
commutative `ℚ`-algebra of dimension $2$ whose unitization has length $3$, contrasted with the
non-local unitization `Unitization ℚ ℚ`) are verified privately at the end of the module.

## Main declarations

- `PaperLib.Unitization.isNilpotent_inr`, `PaperLib.Unitization.isNilpotent_inr_of_pow`,
  `PaperLib.Unitization.isUnit_of_isUnit_fst_of_isNilpotent_inr`,
  `PaperLib.Unitization.isUnit_of_isUnit_fst_of_isNilpotent`,
  `PaperLib.Unitization.isUnit_iff_isUnit_fst_of_isNilpotent_inr`,
  `PaperLib.Unitization.isUnit_iff_isUnit_fst_of_isNilpotent`,
  `PaperLib.Unitization.isUnit_iff_isUnit_fst_of_forall_isNilpotent_inr`: nilpotency reflection
  and unit criteria in forced unitizations.
- `PaperLib.Unitization.isLocalHom_algebraMap`,
  `PaperLib.Unitization.isLocalRing_of_forall_isNilpotent_inr`,
  `PaperLib.Unitization.mem_maximalIdeal_iff_of_forall_isNilpotent_inr`,
  `PaperLib.Unitization.maximalIdeal_eq_comap_fstHom_of_forall_isNilpotent_inr`,
  `PaperLib.Unitization.ker_fstHom_le_maximalIdeal_of_forall_isNilpotent_inr`,
  `PaperLib.Unitization.mem_maximalIdeal_iff_fst_eq_zero_of_forall_isNilpotent_inr`,
  `PaperLib.Unitization.maximalIdeal_eq_ker_fstHom_of_field`: local homomorphism, locality, and
  maximal ideal descriptions.
- `PaperLib.Unitization.fstHom_surjective`, `PaperLib.Unitization.ker_fstHom_eq`,
  `PaperLib.Unitization.kerFstLinearEquiv`, `PaperLib.Unitization.kerFstLinearEquiv_apply`,
  `PaperLib.Unitization.kerFstLinearEquiv_symm_apply`,
  `PaperLib.Unitization.module_finite_of_finite`, `PaperLib.Unitization.isArtinianRing_of_finite`,
  `PaperLib.Unitization.length_restrictScalars`,
  `PaperLib.Unitization.length_self_eq_add_ker_fstHom`, `PaperLib.Unitization.length_self_le_add`,
  `PaperLib.Unitization.length_self_eq_add_of_forall_isNilpotent_inr`: augmentation kernel
  equivalence, Artinianity, and module-length decomposition.

## References

- J. L. Dorroh, *Concerning adjunctions to algebras*, Bull. Amer. Math. Soc. **38** (1932),
  85–88, `doi:10.1090/s0002-9904-1932-05333-2`.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley,
  1969.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  `doi:10.1017/cbo9781139171762`.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  `doi:10.1007/978-1-4612-5350-1`.
-/

public section

namespace PaperLib

namespace Unitization

open _root_.Unitization

/-! ### 1. Nilpotency reflection and unit characterization -/

section NilpotentUnits

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma inr_pow_succ [Pow A ℕ] (hpow1 : ∀ a : A, a ^ 1 = a)
    (hpows : ∀ (a : A) (n : ℕ), a ^ (n + 1) = a ^ n * a) (a : A) :
    ∀ n : ℕ, ((a ^ (n + 1) : A) : Unitization R A) = (a : Unitization R A) ^ (n + 1)
  | 0 => by simp [hpow1]
  | n + 1 => by
    rw [hpows a (n + 1), pow_succ, inr_mul, inr_pow_succ hpow1 hpows a n]

/-- If `x : Unitization R A` has a unit scalar part `x.fst` and its augmentation part
`(x.snd : Unitization R A)` is nilpotent, then `x` is a unit in `Unitization R A`. -/
theorem isUnit_of_isUnit_fst_of_isNilpotent_inr {x : Unitization R A}
    (hfst : IsUnit x.fst) (hsnd : IsNilpotent (x.snd : Unitization R A)) :
    IsUnit x := by
  rw [← inl_fst_add_inr_snd_eq x]
  exact hsnd.isUnit_add_left_of_commute (hfst.map (inlRingHom R A)) (Commute.all _ _)

/-- Whenever `(x.snd : Unitization R A)` is nilpotent, `x : Unitization R A` is a unit if and only
if its scalar coordinate `x.fst` is a unit in `R`. -/
theorem isUnit_iff_isUnit_fst_of_isNilpotent_inr {x : Unitization R A}
    (hsnd : IsNilpotent (x.snd : Unitization R A)) :
    IsUnit x ↔ IsUnit x.fst :=
  ⟨fun hx ↦ hx.map (fstHom R A).toRingHom,
   fun hfst ↦ isUnit_of_isUnit_fst_of_isNilpotent_inr hfst hsnd⟩

/-- If every element `(a : Unitization R A)` (`a : A`) is nilpotent, then `x : Unitization R A` is
a unit if and only if `x.fst` is a unit in `R`. -/
theorem isUnit_iff_isUnit_fst_of_forall_isNilpotent_inr
    (hnil : ∀ a : A, IsNilpotent (a : Unitization R A)) (x : Unitization R A) :
    IsUnit x ↔ IsUnit x.fst :=
  isUnit_iff_isUnit_fst_of_isNilpotent_inr (hnil x.snd)

/-- For an element `a : A` of a non-unital commutative `R`-algebra equipped with a `Pow A ℕ`
instance satisfying `b ^ 1 = b`, `b ^ (n + 1) = b ^ n * b`, and `b ^ 0 = 0 → b = 0`,
`IsNilpotent (a : Unitization R A)` is equivalent to `IsNilpotent a`. -/
theorem isNilpotent_inr_of_pow [Pow A ℕ] (hpow1 : ∀ b : A, b ^ 1 = b)
    (hpows : ∀ (b : A) (n : ℕ), b ^ (n + 1) = b ^ n * b)
    (hpow0 : ∀ b : A, b ^ 0 = 0 → b = 0) {a : A} :
    IsNilpotent (a : Unitization R A) ↔ IsNilpotent a := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      have h10 : (1 : Unitization R A) = 0 := by simpa using hn
      have hfst : (1 : R) = 0 := by simpa using congrArg (fun z : Unitization R A ↦ z.fst) h10
      have ha0 : a = 0 := by
        calc a = (1 : R) • a := (one_smul R a).symm
          _ = (0 : R) • a := by rw [hfst]
          _ = 0 := zero_smul R a
      exact ⟨1, by rw [hpow1, ha0]⟩
    | succ k =>
      refine ⟨k + 1, inr_injective (R := R) ?_⟩
      rw [inr_pow_succ hpow1 hpows, hn, inr_zero]
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      exact ⟨1, by rw [pow_one, hpow0 a hn, inr_zero]⟩
    | succ k =>
      exact ⟨k + 1, by rw [← inr_pow_succ hpow1 hpows, hn, inr_zero]⟩

end NilpotentUnits

section UnitalNilpotentReflection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- For any commutative `R`-algebra `A`, an element `a : A` is nilpotent in `Unitization R A` if
and only if `a` is nilpotent in `A`. -/
@[simp, grind =]
theorem isNilpotent_inr {a : A} :
    IsNilpotent (a : Unitization R A) ↔ IsNilpotent a :=
  isNilpotent_inr_of_pow pow_one pow_succ fun b hb ↦ by
    have h10 : (1 : A) = 0 := by simpa using hb
    calc b = b * 1 := (mul_one b).symm
      _ = b * 0 := by rw [h10]
      _ = 0 := mul_zero b

/-- For a commutative `R`-algebra `A`, if `x.fst` is a unit in `R` and `x.snd` is nilpotent in `A`,
then `x` is a unit in `Unitization R A`. -/
theorem isUnit_of_isUnit_fst_of_isNilpotent {x : Unitization R A}
    (hfst : IsUnit x.fst) (hsnd : IsNilpotent x.snd) :
    IsUnit x :=
  isUnit_of_isUnit_fst_of_isNilpotent_inr hfst (isNilpotent_inr.mpr hsnd)

/-- For a commutative `R`-algebra `A`, whenever `x.snd` is nilpotent in `A`, `x` is a unit in
`Unitization R A` if and only if `x.fst` is a unit in `R`. -/
theorem isUnit_iff_isUnit_fst_of_isNilpotent {x : Unitization R A}
    (hsnd : IsNilpotent x.snd) :
    IsUnit x ↔ IsUnit x.fst :=
  isUnit_iff_isUnit_fst_of_isNilpotent_inr (isNilpotent_inr.mpr hsnd)

end UnitalNilpotentReflection

/-! ### 2. Locality and maximal ideal of nilpotent forced unitizations -/

section LocalHom

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The structural inclusion `algebraMap R (Unitization R A)` is a local ring homomorphism for
every forced unitization, since `Unitization.fstHom R A` is a left inverse to it. -/
theorem isLocalHom_algebraMap :
    IsLocalHom (algebraMap R (Unitization R A)) := by
  refine ⟨fun _ hr ↦ ?_⟩
  simpa [algebraMap_eq_inl, fst_inl] using hr.map (fstHom R A).toRingHom

end LocalHom

section LocalNilpotent

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- If `R` is a commutative local ring and every element `(a : Unitization R A)` is nilpotent,
then `Unitization R A` is a local ring. -/
theorem isLocalRing_of_forall_isNilpotent_inr [IsLocalRing R]
    (hnil : ∀ a : A, IsNilpotent (a : Unitization R A)) :
    IsLocalRing (Unitization R A) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    rw [isUnit_iff_isUnit_fst_of_forall_isNilpotent_inr hnil x,
      isUnit_iff_isUnit_fst_of_forall_isNilpotent_inr hnil (1 - x)]
    have hsub : (1 - x : Unitization R A).fst = 1 - x.fst := rfl
    rw [hsub]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

/-- Over a commutative local ring `R`, if every element `(a : Unitization R A)` is nilpotent, then
an element `x : Unitization R A` belongs to the maximal ideal of `Unitization R A` if and only if
`x.fst` belongs to the maximal ideal of `R`. -/
theorem mem_maximalIdeal_iff_of_forall_isNilpotent_inr [IsLocalRing R]
    [IsLocalRing (Unitization R A)]
    (hnil : ∀ a : A, IsNilpotent (a : Unitization R A)) {x : Unitization R A} :
    x ∈ IsLocalRing.maximalIdeal (Unitization R A) ↔ x.fst ∈ IsLocalRing.maximalIdeal R := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_isUnit_fst_of_forall_isNilpotent_inr hnil]

/-- Over a commutative local ring `R`, if every element `(a : Unitization R A)` is nilpotent, then
the maximal ideal of `Unitization R A` equals `(IsLocalRing.maximalIdeal R).comap (fstHom R A)`. -/
theorem maximalIdeal_eq_comap_fstHom_of_forall_isNilpotent_inr [IsLocalRing R]
    [IsLocalRing (Unitization R A)]
    (hnil : ∀ a : A, IsNilpotent (a : Unitization R A)) :
    IsLocalRing.maximalIdeal (Unitization R A) =
      (IsLocalRing.maximalIdeal R).comap (fstHom R A).toRingHom := by
  ext x
  exact mem_maximalIdeal_iff_of_forall_isNilpotent_inr hnil

/-- Over a commutative local ring `R`, if every element `(a : Unitization R A)` is nilpotent, then
the augmentation kernel `RingHom.ker (fstHom R A)` is contained in the maximal ideal of
`Unitization R A`. -/
theorem ker_fstHom_le_maximalIdeal_of_forall_isNilpotent_inr [IsLocalRing R]
    [IsLocalRing (Unitization R A)]
    (hnil : ∀ a : A, IsNilpotent (a : Unitization R A)) :
    RingHom.ker (fstHom R A).toRingHom ≤ IsLocalRing.maximalIdeal (Unitization R A) := by
  intro x hx
  rw [mem_maximalIdeal_iff_of_forall_isNilpotent_inr hnil]
  have hfst : x.fst = 0 := hx
  rw [hfst]
  exact (IsLocalRing.maximalIdeal R).zero_mem

end LocalNilpotent

section LocalNilpotentField

variable {K A : Type*} [Field K] [NonUnitalCommRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Over a field `K`, if every element `(a : Unitization K A)` is nilpotent, then `x` lies in the
maximal ideal of `Unitization K A` if and only if `x.fst = 0`. -/
theorem mem_maximalIdeal_iff_fst_eq_zero_of_forall_isNilpotent_inr
    [IsLocalRing (Unitization K A)]
    (hnil : ∀ a : A, IsNilpotent (a : Unitization K A)) {x : Unitization K A} :
    x ∈ IsLocalRing.maximalIdeal (Unitization K A) ↔ x.fst = 0 := by
  rw [mem_maximalIdeal_iff_of_forall_isNilpotent_inr hnil, IsLocalRing.maximalIdeal_eq_bot,
    Ideal.mem_bot]

/-- Over a field `K`, if every element `(a : Unitization K A)` is nilpotent, then the maximal ideal
of `Unitization K A` coincides with the augmentation kernel `RingHom.ker (fstHom K A)`. -/
theorem maximalIdeal_eq_ker_fstHom_of_field [IsLocalRing (Unitization K A)]
    (hnil : ∀ a : A, IsNilpotent (a : Unitization K A)) :
    IsLocalRing.maximalIdeal (Unitization K A) = RingHom.ker (fstHom K A).toRingHom := by
  ext x
  exact mem_maximalIdeal_iff_fst_eq_zero_of_forall_isNilpotent_inr hnil

end LocalNilpotentField

/-! ### 3. Augmentation kernel, Artinianity, and module length decomposition -/

section ModuleFinitenessAndLength

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]

/-- If `A` is finitely generated as an `R`-module, then `Unitization R A` is a finite `R`-module.
-/
theorem module_finite_of_finite [Module.Finite R A] :
    Module.Finite R (Unitization R A) :=
  Module.Finite.equiv (Unitization.linearEquiv R R A).symm

/-- Length decomposition of `Unitization R A` as an `R`-module along the split exact sequence
`0 → A → Unitization R A → R → 0`: `Module.length R (Unitization R A) = length R R + length R A`.
-/
theorem length_restrictScalars :
    Module.length R (Unitization R A) = Module.length R R + Module.length R A := by
  rw [(Unitization.linearEquiv R R A).length_eq, Module.length_prod]

end ModuleFinitenessAndLength

section AugmentationAndArtinian

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

variable (R A) in
/-- The augmentation projection `Unitization.fstHom R A : Unitization R A →ₐ[R] R` is surjective,
with right inverse `Unitization.inl`. -/
theorem fstHom_surjective : Function.Surjective (fstHom R A) :=
  fun r ↦ ⟨inl r, fst_inl A r⟩

variable (R A) in
/-- The carrier of the augmentation kernel `RingHom.ker (fstHom R A : Unitization R A →+* R)` is
the set of elements whose scalar coordinate vanishes. -/
theorem ker_fstHom_eq :
    (RingHom.ker (fstHom R A : Unitization R A →+* R) : Set (Unitization R A)) = {x | x.fst = 0} :=
  rfl

variable (R A) in
/-- The canonical `R`-linear isomorphism
`RingHom.ker (fstHom R A : Unitization R A →+* R) ≃ₗ[R] A` between the augmentation ideal of
`Unitization R A` and `A`, given by `snd` and `inr`. -/
@[expose] def kerFstLinearEquiv :
    (RingHom.ker (fstHom R A : Unitization R A →+* R) : Ideal (Unitization R A)) ≃ₗ[R] A where
  toFun x := x.1.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨(a : Unitization R A), fst_inr R a⟩
  left_inv x := Subtype.ext (Unitization.ext x.2.symm rfl)
  right_inv _ := rfl

/-- Applying `PaperLib.Unitization.kerFstLinearEquiv R A` to `x` extracts its `snd` coordinate. -/
@[simp, grind =]
theorem kerFstLinearEquiv_apply
    (x : (RingHom.ker (fstHom R A : Unitization R A →+* R) : Ideal (Unitization R A))) :
    kerFstLinearEquiv R A x = x.1.snd :=
  rfl

/-- The inverse of `PaperLib.Unitization.kerFstLinearEquiv R A` sends `a : A` to `⟨inr a, _⟩`. -/
@[simp, grind =]
theorem kerFstLinearEquiv_symm_apply (a : A) :
    (kerFstLinearEquiv R A).symm a = ⟨(a : Unitization R A), fst_inr R a⟩ :=
  rfl

variable (R A) in
/-- If `R` is an Artinian commutative ring and `A` is a finitely generated `R`-module, then
`Unitization R A` is an Artinian ring. -/
theorem isArtinianRing_of_finite [IsArtinianRing R] [Module.Finite R A] :
    IsArtinianRing (Unitization R A) :=
  have : Module.Finite R (Unitization R A) := module_finite_of_finite R A
  IsArtinianRing.of_finite R (Unitization R A)

variable (R A) in
/-- Length decomposition of `Unitization R A` over itself along the augmentation ideal
`ker (fstHom R A)`:
`length (Unitization R A) (Unitization R A) = length (Unitization R A) (ker fstHom) + length R R`.
-/
theorem length_self_eq_add_ker_fstHom :
    Module.length (Unitization R A) (Unitization R A) =
      Module.length (Unitization R A) (RingHom.ker (fstHom R A : Unitization R A →+* R)) +
        Module.length R R := by
  let K : Ideal (Unitization R A) := RingHom.ker (fstHom R A : Unitization R A →+* R)
  have h1 := Module.length_eq_add_of_exact K.subtype K.mkQ
    (Submodule.subtype_injective K) (Submodule.mkQ_surjective K)
    (LinearMap.exact_subtype_mkQ K)
  let σ : Unitization R A →+* R := (fstHom R A : Unitization R A →+* R)
  have hσ_surj : RingHomSurjective σ := ⟨fstHom_surjective R A⟩
  let qLift : Unitization R A ⧸ K →+* R := Ideal.Quotient.lift K σ (fun _ h ↦ h)
  let f : (Unitization R A ⧸ K) →ₛₗ[σ] R :=
    { toFun := qLift
      map_add' := fun x y ↦ map_add qLift x y
      map_smul' := fun r x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change qLift (Ideal.Quotient.mk K (r * y)) = σ r * qLift (Ideal.Quotient.mk K y)
        rw [map_mul, map_mul]
        rfl }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun r ↦ ⟨Ideal.Quotient.mk K (inl r), ?_⟩⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hab : σ a = σ b := h
      exact Ideal.Quotient.eq.mpr (by change σ (a - b) = 0; rw [map_sub, hab, sub_self])
    · exact fst_inl A r
  have hq : Module.length (Unitization R A) (Unitization R A ⧸ K) = Module.length R R := by
    rw [Module.length, Module.length, WithBot.unbot_inj,
      Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf_bij)]
  rw [h1, hq]

variable (R A) in
/-- Every ideal of `Unitization R A` is in particular an `R`-submodule, so the self-length of
`Unitization R A` is bounded above by `Module.length R R + Module.length R A`. -/
theorem length_self_le_add :
    Module.length (Unitization R A) (Unitization R A) ≤
      Module.length R R + Module.length R A := by
  rw [← length_restrictScalars R A]
  have h := Submodule.length_le_length_restrictScalars (R := Unitization R A)
    (M := Unitization R A) R (⊤ : Submodule (Unitization R A) (Unitization R A))
  rw [Module.length_top] at h
  have e : ↥((⊤ : Submodule (Unitization R A) (Unitization R A)).restrictScalars R) ≃ₗ[R]
      Unitization R A := Submodule.topEquiv
  rwa [e.length_eq] at h

variable (R A) in
/-- Over a commutative local ring `R`, if every element `(a : Unitization R A)` is nilpotent, then
the self-length of `Unitization R A` satisfies the exact additive formula
`Module.length (Unitization R A) (Unitization R A) = Module.length R R + Module.length R A`,
because the induced residue-field extension `κ(R) → κ(Unitization R A)` is an isomorphism. -/
theorem length_self_eq_add_of_forall_isNilpotent_inr [IsLocalRing R]
    [IsLocalRing (Unitization R A)]
    (hnil : ∀ a : A, IsNilpotent (a : Unitization R A)) :
    Module.length (Unitization R A) (Unitization R A) =
      Module.length R R + Module.length R A := by
  have hloc : IsLocalHom (algebraMap R (Unitization R A)) := isLocalHom_algebraMap
  have hsurj : Function.Surjective
      (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField (Unitization R A))) := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨IsLocalRing.residue R x.fst, ?_⟩
    have hdiff : algebraMap R (Unitization R A) x.fst - x ∈
        IsLocalRing.maximalIdeal (Unitization R A) := by
      rw [mem_maximalIdeal_iff_of_forall_isNilpotent_inr hnil]
      have hfst : (algebraMap R (Unitization R A) x.fst - x).fst = 0 := by
        change x.fst - x.fst = 0
        exact sub_self x.fst
      rw [hfst]
      exact (IsLocalRing.maximalIdeal R).zero_mem
    have hmap : algebraMap (IsLocalRing.ResidueField R)
          (IsLocalRing.ResidueField (Unitization R A)) (IsLocalRing.residue R x.fst) =
        IsLocalRing.residue (Unitization R A) (algebraMap R (Unitization R A) x.fst) := rfl
    rw [hmap, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hdiff
  have hres : Module.length (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField (Unitization R A)) = 1 := by
    rw [Module.length_eq_of_surjective hsurj, Module.length_eq_one]
  have hlen := IsLocalRing.length_restrictScalars R (Unitization R A) (Unitization R A)
  rw [hres, mul_one] at hlen
  rw [← hlen, length_restrictScalars]

end AugmentationAndArtinian

/-! ### 4. Private `[Nontrivial]` positive and negative witnesses over `ℚ` -/

section Witnesses

@[ext]
private structure CubeZeroRat where
  fst : ℚ
  snd : ℚ

namespace CubeZeroRat

private instance instZero : Zero CubeZeroRat := ⟨⟨0, 0⟩⟩

private instance instAdd : Add CubeZeroRat := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance instNeg : Neg CubeZeroRat := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance instSub : Sub CubeZeroRat := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

private instance instMul : Mul CubeZeroRat := ⟨fun x y ↦ ⟨0, x.fst * y.fst⟩⟩

private instance instSMulRat : SMul ℚ CubeZeroRat := ⟨fun r x ↦ ⟨r * x.fst, r * x.snd⟩⟩

private theorem fst_zero : (0 : CubeZeroRat).fst = 0 := rfl

private theorem snd_zero : (0 : CubeZeroRat).snd = 0 := rfl

private theorem fst_add (x y : CubeZeroRat) : (x + y).fst = x.fst + y.fst := rfl

private theorem snd_add (x y : CubeZeroRat) : (x + y).snd = x.snd + y.snd := rfl

private theorem fst_neg (x : CubeZeroRat) : (-x).fst = -x.fst := rfl

private theorem snd_neg (x : CubeZeroRat) : (-x).snd = -x.snd := rfl

private theorem fst_sub (x y : CubeZeroRat) : (x - y).fst = x.fst - y.fst := rfl

private theorem snd_sub (x y : CubeZeroRat) : (x - y).snd = x.snd - y.snd := rfl

private theorem fst_mul (x y : CubeZeroRat) : (x * y).fst = 0 := rfl

private theorem snd_mul (x y : CubeZeroRat) : (x * y).snd = x.fst * y.fst := rfl

private theorem fst_smul (r : ℚ) (x : CubeZeroRat) : (r • x).fst = r * x.fst := rfl

private theorem snd_smul (r : ℚ) (x : CubeZeroRat) : (r • x).snd = r * x.snd := rfl

private instance instNonUnitalCommRing : NonUnitalCommRing CubeZeroRat where
  add_assoc x y z := by ext <;> simp [fst_add, snd_add, add_assoc]
  zero_add x := by ext <;> simp [fst_add, snd_add, fst_zero, snd_zero]
  add_zero x := by ext <;> simp [fst_add, snd_add, fst_zero, snd_zero]
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp [fst_add, snd_add, add_comm]
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp [fst_add, snd_add, fst_neg, snd_neg, fst_zero, snd_zero]
  sub_eq_add_neg x y := by
    ext <;> simp [fst_sub, snd_sub, fst_add, snd_add, fst_neg, snd_neg, sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp [fst_mul, snd_mul]
  zero_mul x := by ext <;> simp [fst_mul, snd_mul, fst_zero, snd_zero]
  mul_zero x := by ext <;> simp [fst_mul, snd_mul, fst_zero, snd_zero]
  left_distrib x y z := by ext <;> simp [fst_mul, snd_mul, fst_add, snd_add, mul_add]
  right_distrib x y z := by ext <;> simp [fst_mul, snd_mul, fst_add, snd_add, add_mul]
  mul_comm x y := by ext <;> simp [fst_mul, snd_mul, mul_comm]

private instance instModuleRat : Module ℚ CubeZeroRat where
  one_smul x := by ext <;> simp [fst_smul, snd_smul]
  mul_smul r s x := by ext <;> simp [fst_smul, snd_smul, mul_assoc]
  smul_zero r := by ext <;> simp [fst_smul, snd_smul, fst_zero, snd_zero]
  smul_add r x y := by ext <;> simp [fst_smul, snd_smul, fst_add, snd_add, mul_add]
  add_smul r s x := by ext <;> simp [fst_smul, snd_smul, fst_add, snd_add, add_mul]
  zero_smul x := by ext <;> simp [fst_smul, snd_smul, fst_zero, snd_zero]

private instance instIsScalarTower : IsScalarTower ℚ CubeZeroRat CubeZeroRat where
  smul_assoc r x y := by ext <;> simp [fst_smul, snd_smul, fst_mul, snd_mul, mul_assoc]

private instance instSMulCommClass : SMulCommClass ℚ CubeZeroRat CubeZeroRat where
  smul_comm r x y := by ext <;> simp [fst_smul, snd_smul, fst_mul, snd_mul, mul_left_comm]

private def linearEquivProd : CubeZeroRat ≃ₗ[ℚ] ℚ × ℚ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance instNontrivial : Nontrivial CubeZeroRat :=
  ⟨⟨1, 0⟩, 0, fun h ↦ one_ne_zero (congrArg CubeZeroRat.fst h)⟩

private instance instModuleFinite : Module.Finite ℚ CubeZeroRat :=
  Module.Finite.equiv linearEquivProd.symm

end CubeZeroRat

private theorem cubeZeroRat_isNilpotent_inr (a : CubeZeroRat) :
    IsNilpotent (a : Unitization ℚ CubeZeroRat) := by
  refine ⟨3, ?_⟩
  rw [pow_succ, pow_succ, pow_one, ← inr_mul, ← inr_mul]
  have hcube : a * a * a = 0 := by
    ext <;> simp [CubeZeroRat.fst_mul, CubeZeroRat.snd_mul, CubeZeroRat.fst_zero,
      CubeZeroRat.snd_zero]
  rw [hcube, inr_zero]

example : (⟨1, 0⟩ : CubeZeroRat) * ⟨1, 0⟩ ≠ 0 := by
  intro h
  have hsnd : (1 : ℚ) = 0 := by
    simpa [CubeZeroRat.snd_mul, CubeZeroRat.snd_zero] using congrArg CubeZeroRat.snd h
  exact one_ne_zero hsnd

example :
    Nontrivial (Unitization ℚ CubeZeroRat) ∧
      IsLocalRing (Unitization ℚ CubeZeroRat) ∧
      IsArtinianRing (Unitization ℚ CubeZeroRat) ∧
      Module.length ℚ (Unitization ℚ CubeZeroRat) = 3 ∧
      Module.length (Unitization ℚ CubeZeroRat) (Unitization ℚ CubeZeroRat) = 3 := by
  have hloc : IsLocalRing (Unitization ℚ CubeZeroRat) :=
    isLocalRing_of_forall_isNilpotent_inr cubeZeroRat_isNilpotent_inr
  have hart : IsArtinianRing (Unitization ℚ CubeZeroRat) :=
    isArtinianRing_of_finite ℚ CubeZeroRat
  have hlenQ : Module.length ℚ (Unitization ℚ CubeZeroRat) = 3 := by
    rw [length_restrictScalars, CubeZeroRat.linearEquivProd.length_eq, Module.length_prod,
      Module.length_eq_one ℚ ℚ]
    rfl
  have hlenSelf : Module.length (Unitization ℚ CubeZeroRat) (Unitization ℚ CubeZeroRat) = 3 := by
    rw [length_self_eq_add_of_forall_isNilpotent_inr ℚ CubeZeroRat cubeZeroRat_isNilpotent_inr,
      CubeZeroRat.linearEquivProd.length_eq, Module.length_prod, Module.length_eq_one ℚ ℚ]
    rfl
  exact ⟨inferInstance, hloc, hart, hlenQ, hlenSelf⟩

example : ¬ IsLocalRing (Unitization ℚ ℚ) := by
  intro hloc
  have h1 : IsUnit ((1 : ℚ) : Unitization ℚ ℚ) ∨
      IsUnit (1 - ((1 : ℚ) : Unitization ℚ ℚ)) :=
    IsLocalRing.isUnit_or_isUnit_one_sub_self ((1 : ℚ) : Unitization ℚ ℚ)
  have hmul : (1 - ((1 : ℚ) : Unitization ℚ ℚ)) * ((1 : ℚ) : Unitization ℚ ℚ) = 0 := by
    ext <;> simp
  rcases h1 with hu | hu
  · have hzero : 1 - ((1 : ℚ) : Unitization ℚ ℚ) = 0 :=
      (hu.mul_left_eq_zero).mp hmul
    have hfst : (1 : ℚ) = 0 := by
      simpa using congrArg (fun z : Unitization ℚ ℚ ↦ z.fst) hzero
    exact one_ne_zero hfst
  · have hzero : ((1 : ℚ) : Unitization ℚ ℚ) = 0 :=
      (hu.mul_right_eq_zero).mp hmul
    have hsnd : (1 : ℚ) = 0 := by
      simpa using congrArg (fun z : Unitization ℚ ℚ ↦ z.snd) hzero
    exact one_ne_zero hsnd

end Witnesses

end Unitization

end PaperLib
