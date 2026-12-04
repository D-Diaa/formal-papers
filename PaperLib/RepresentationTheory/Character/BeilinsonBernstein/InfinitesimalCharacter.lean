module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.CenterEigenspace
public import TauCeti.Algebra.Subalgebra.Center
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction

import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism

/-!
# Central Reductions of Associative and Universal Enveloping Algebras

For a commutative ring `R`, a unital associative `R`-algebra `A`, and an infinitesimal (central)
character `χ : Subalgebra.center R A →ₐ[R] R`, this module constructs the two-sided central kernel
ideal `PaperLib.Algebra.centralKernelIdeal χ = A · ker(χ)` and the central reduction quotient
`R`-algebra `PaperLib.Algebra.CentralReduction χ = A ⧸ PaperLib.Algebra.centralKernelIdeal χ`,
develops its universal, functorial, and polynomial-center API, and specializes it to universal
enveloping algebras `U(L)`.

## Main definitions

* `PaperLib.Algebra.centralShift`, `PaperLib.Algebra.centralShiftCenter`: shifted central
  generators `z - algebraMap R A (χ z)` in `A` and in `Subalgebra.center R A`.
* `PaperLib.Algebra.centralKernelIdeal`, `PaperLib.Algebra.instIsTwoSidedCentralKernelIdeal`:
  the two-sided central kernel ideal `A · ker(χ)` of `A`.
* `PaperLib.Algebra.CentralReduction`, `PaperLib.Algebra.centralReductionMk`: the central
  reduction quotient `R`-algebra `A ⧸ I_χ` and canonical projection `A →ₐ[R] CentralReduction χ`.
* `PaperLib.Algebra.centralReductionLift`, `PaperLib.Algebra.centralReductionAlgHomEquiv`,
  `PaperLib.Algebra.centralReductionMap`, `PaperLib.Algebra.centralReductionMapEquiv`,
  `PaperLib.Algebra.centralReductionEquivOfEq`: universal descent and functoriality for central
  reductions.
* `PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction`,
  `PaperLib.UniversalEnvelopingAlgebra.centralReductionLiftLie`,
  `PaperLib.UniversalEnvelopingAlgebra.centralReductionAlgHomEquivLieHom`: canonical Lie map and
  universal bijection for enveloping central reductions `U_χ(L)`.
* `PaperLib.UniversalEnvelopingAlgebra.asLieRingModuleOfCentralReduction`,
  `PaperLib.UniversalEnvelopingAlgebra.centralReductionRepresentation`,
  `PaperLib.UniversalEnvelopingAlgebra.asCentralReductionModule`,
  `PaperLib.UniversalEnvelopingAlgebra.centralReductionLinearMapEquivLieModuleHom`: bidirectional
  module dictionary between `U_χ(L)`-modules and Lie `L`-modules with central eigenspace `⊤`.
* `PaperLib.UniversalEnvelopingAlgebra.baseAlgEquivCentralReductionOfIsLieAbelian`,
  `PaperLib.UniversalEnvelopingAlgebra.centralReductionDotActionAlgEquiv`: abelian scalar collapse
  and Harish-Chandra dot-orbit equivalences.

## Main results

* `PaperLib.Algebra.range_centralShiftCenter_eq_ker`: the shifted central elements coincide with
  `RingHom.ker χ`.
* `PaperLib.Algebra.existsUnique_centralReduction_algHom_iff`: universal factorization criterion
  through `PaperLib.Algebra.centralReductionMk χ`.
* `PaperLib.Algebra.centralKernelIdeal_eq_span_singleton`,
  `PaperLib.Algebra.mem_centralKernelIdeal_iff_exists_mul`,
  `PaperLib.Algebra.centralReductionMk_eq_iff_exists_mul`: principal-ideal presentation when
  `Z_R(A) = R[Ω]`.
* `PaperLib.UniversalEnvelopingAlgebra.centerEigenspace_eq_top_of_centralReductionModule`,
  `PaperLib.UniversalEnvelopingAlgebra.asCentralReductionModule_unique`: equivalence and uniqueness
  for the central eigenspace module dictionary.
* `PaperLib.UniversalEnvelopingAlgebra.centralKernelIdeal_eq_iff_of_isLieAbelian`,
  `PaperLib.UniversalEnvelopingAlgebra.exists_mem_centralKernelIdeal_and_notMem`,
  `PaperLib.UniversalEnvelopingAlgebra.exists_centralKernelIdeal_ne`: abelian character separation
  and `[Nontrivial R]` witnesses.
* `PaperLib.UniversalEnvelopingAlgebra.centralKernelIdeal_vermaCentralCharacter_eq_iff`,
  `PaperLib.UniversalEnvelopingAlgebra.centralKernelIdeal_vermaCentralCharacter_dotAction`:
  Harish-Chandra dot-orbit classification of Verma central kernel ideals.

## References

* J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics 11, American Mathematical
  Society, 1996, DOI: 10.1090/gsm/011.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category O*, Graduate
  Studies in Mathematics 94, American Mathematical Society, 2008, DOI: 10.1090/gsm/094.
* R. Hotta, K. Takeuchi, and T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*,
  Progress in Mathematics 236, Birkhäuser, 2008, DOI: 10.1007/978-0-8176-4523-6.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer, 1972, DOI: 10.1007/978-1-4612-6398-2.
-/

public section

namespace PaperLib.Algebra

open _root_.Algebra

/-! ### Shifted central elements, central kernel ideals, and central reductions -/

section CentralReduction

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- For an `R`-algebra homomorphism `χ : Z_R(A) →ₐ[R] R` on the center of `A` and `z ∈ Z_R(A)`,
`PaperLib.Algebra.centralShift χ z` is the shifted element `z - algebraMap R A (χ z)` in `A`. -/
@[expose]
def centralShift (χ : Subalgebra.center R A →ₐ[R] R) (z : Subalgebra.center R A) : A :=
  (z : A) - algebraMap R A (χ z)

/-- Definitional formula for `PaperLib.Algebra.centralShift χ z`. -/
@[simp, grind =]
theorem centralShift_apply (χ : Subalgebra.center R A →ₐ[R] R) (z : Subalgebra.center R A) :
    centralShift χ z = (z : A) - algebraMap R A (χ z) := (rfl)

/-- Every `χ`-shifted central element belongs to the center `Subalgebra.center R A`. -/
theorem centralShift_mem_center (χ : Subalgebra.center R A →ₐ[R] R) (z : Subalgebra.center R A) :
    centralShift χ z ∈ Subalgebra.center R A :=
  Subalgebra.sub_mem _ z.2 (Subalgebra.algebraMap_mem _ (χ z))

/-- `PaperLib.Algebra.centralShift` bundled as an element of `Subalgebra.center R A`. -/
@[expose]
def centralShiftCenter (χ : Subalgebra.center R A →ₐ[R] R) (z : Subalgebra.center R A) :
    Subalgebra.center R A :=
  ⟨centralShift χ z, centralShift_mem_center χ z⟩

/-- Definitional unfolding of `PaperLib.Algebra.centralShiftCenter χ z`. -/
theorem centralShiftCenter_def (χ : Subalgebra.center R A →ₐ[R] R) (z : Subalgebra.center R A) :
    centralShiftCenter χ z = ⟨centralShift χ z, centralShift_mem_center χ z⟩ := (rfl)

/-- Underlying element of `PaperLib.Algebra.centralShiftCenter χ z` in `A`. -/
@[simp, grind =]
theorem coe_centralShiftCenter (χ : Subalgebra.center R A →ₐ[R] R) (z : Subalgebra.center R A) :
    (centralShiftCenter χ z : A) = (z : A) - algebraMap R A (χ z) := (rfl)

/-- Applying the central character `χ` to any `χ`-shifted central element yields `0`. -/
@[simp, grind =]
theorem apply_centralShiftCenter (χ : Subalgebra.center R A →ₐ[R] R) (z : Subalgebra.center R A) :
    χ (centralShiftCenter χ z) = 0 := by
  have hz : centralShiftCenter χ z = z - algebraMap R (Subalgebra.center R A) (χ z) := by ext; rfl
  rw [hz, map_sub, AlgHom.commutes]
  exact sub_self (χ z)

/-- The set of `χ`-shifted central elements in `Subalgebra.center R A` coincides with the kernel
`RingHom.ker χ`. -/
theorem range_centralShiftCenter_eq_ker (χ : Subalgebra.center R A →ₐ[R] R) :
    Set.range (centralShiftCenter χ) = (RingHom.ker χ : Set (Subalgebra.center R A)) := by
  ext w
  simp only [Set.mem_range, SetLike.mem_coe, RingHom.mem_ker]
  refine ⟨?_, fun hw ↦ ⟨w, ?_⟩⟩
  · rintro ⟨z, rfl⟩; exact apply_centralShiftCenter χ z
  · ext; simp [centralShiftCenter_def, hw]

/-- The central kernel ideal `I_χ = A · ker(χ)` of `A` generated by all `χ`-shifted central
elements `z - algebraMap R A (χ z)` for `z ∈ Z_R(A)`. -/
@[expose]
def centralKernelIdeal (χ : Subalgebra.center R A →ₐ[R] R) : Ideal A :=
  Ideal.span (Set.range (centralShift χ))

/-- Definitional unfolding of `PaperLib.Algebra.centralKernelIdeal χ`. -/
theorem centralKernelIdeal_def (χ : Subalgebra.center R A →ₐ[R] R) :
    centralKernelIdeal χ = Ideal.span (Set.range (centralShift χ)) := (rfl)

/-- Because every generator `centralShift χ z` belongs to the center `Subalgebra.center R A`, the
left ideal `PaperLib.Algebra.centralKernelIdeal χ` is automatically two-sided. -/
instance instIsTwoSidedCentralKernelIdeal (χ : Subalgebra.center R A →ₐ[R] R) :
    (centralKernelIdeal χ).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨z, rfl⟩
      rw [← (Subalgebra.mem_center_iff.mp (centralShift_mem_center χ z)) b]
      exact Ideal.mul_mem_left _ b (Ideal.subset_span ⟨z, rfl⟩)
    · rw [zero_mul]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy; rw [add_mul]; exact Ideal.add_mem _ hx hy
    · intro c x _ hx; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx

/-- Every `χ`-shifted central element lies in `PaperLib.Algebra.centralKernelIdeal χ`. -/
theorem centralShift_mem_centralKernelIdeal (χ : Subalgebra.center R A →ₐ[R] R)
    (z : Subalgebra.center R A) : centralShift χ z ∈ centralKernelIdeal χ :=
  Ideal.subset_span ⟨z, rfl⟩

@[elab_as_elim]
private theorem centralKernelIdeal_induction (χ : Subalgebra.center R A →ₐ[R] R) {p : A → Prop}
    (shift : ∀ z : Subalgebra.center R A, p (centralShift χ z)) (zero : p 0)
    (add : ∀ x y, x ∈ centralKernelIdeal χ → y ∈ centralKernelIdeal χ → p x → p y → p (x + y))
    (left_mul : ∀ a x, x ∈ centralKernelIdeal χ → p x → p (a * x))
    {x : A} (hx : x ∈ centralKernelIdeal χ) : p x := by
  refine Submodule.span_induction ?_ zero add ?_ hx
  · rintro _ ⟨z, rfl⟩; exact shift z
  · intro a y hy py; rw [smul_eq_mul]; exact left_mul a y hy py

/-- The central reduction `A_χ = A ⧸ I_χ` of an associative `R`-algebra `A` at an infinitesimal
character `χ : Subalgebra.center R A →ₐ[R] R`. -/
abbrev CentralReduction (χ : Subalgebra.center R A →ₐ[R] R) : Type _ :=
  A ⧸ centralKernelIdeal χ

/-- The canonical surjective `R`-algebra projection `π_χ : A →ₐ[R] CentralReduction χ`. -/
@[expose]
def centralReductionMk (χ : Subalgebra.center R A →ₐ[R] R) : A →ₐ[R] CentralReduction χ :=
  Ideal.Quotient.mkₐ R (centralKernelIdeal χ)

/-- Definitional unfolding of `PaperLib.Algebra.centralReductionMk χ`. -/
theorem centralReductionMk_def (χ : Subalgebra.center R A →ₐ[R] R) :
    centralReductionMk χ = Ideal.Quotient.mkₐ R (centralKernelIdeal χ) := (rfl)

/-- The canonical projection `PaperLib.Algebra.centralReductionMk χ` is surjective. -/
theorem centralReductionMk_surjective (χ : Subalgebra.center R A →ₐ[R] R) :
    Function.Surjective (centralReductionMk χ) :=
  Ideal.Quotient.mkₐ_surjective R (centralKernelIdeal χ)

/-- Every central element `z ∈ Z_R(A)` specializes under `PaperLib.Algebra.centralReductionMk χ` to
the scalar `algebraMap R (CentralReduction χ) (χ z)`. -/
@[simp, grind =]
theorem centralReductionMk_coe_center (χ : Subalgebra.center R A →ₐ[R] R)
    (z : Subalgebra.center R A) :
    centralReductionMk χ (z : A) = algebraMap R (CentralReduction χ) (χ z) := by
  have hmk : centralReductionMk χ (centralShift χ z) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := centralKernelIdeal χ)).mpr
      (centralShift_mem_centralKernelIdeal χ z)
  rw [centralShift_apply, map_sub, AlgHom.commutes, sub_eq_zero] at hmk
  exact hmk

/-- Two elements of `A` have the same image in `CentralReduction χ` if and only if their difference
belongs to `PaperLib.Algebra.centralKernelIdeal χ`. -/
theorem centralReductionMk_eq_iff {χ : Subalgebra.center R A →ₐ[R] R} {x y : A} :
    centralReductionMk χ x = centralReductionMk χ y ↔ x - y ∈ centralKernelIdeal χ :=
  Ideal.Quotient.eq

/-- An element of `A` maps to `0` in `CentralReduction χ` if and only if it belongs to
`PaperLib.Algebra.centralKernelIdeal χ`. -/
@[simp, grind =]
theorem centralReductionMk_eq_zero_iff {χ : Subalgebra.center R A →ₐ[R] R} {x : A} :
    centralReductionMk χ x = 0 ↔ x ∈ centralKernelIdeal χ :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The ring-homomorphism kernel of `PaperLib.Algebra.centralReductionMk χ` is
`centralKernelIdeal χ`. -/
@[simp]
theorem ker_centralReductionMk (χ : Subalgebra.center R A →ₐ[R] R) :
    RingHom.ker (centralReductionMk χ : A →+* CentralReduction χ) = centralKernelIdeal χ :=
  Ideal.Quotient.mkₐ_ker R (centralKernelIdeal χ)

/-! ### Universal property and functoriality -/

/-- Two `R`-algebra homomorphisms out of `CentralReduction χ` are equal when they agree on
`PaperLib.Algebra.centralReductionMk χ a` for all `a : A`. -/
@[ext]
theorem centralReduction_algHom_ext {χ : Subalgebra.center R A →ₐ[R] R}
    {B : Type*} [Semiring B] [Algebra R B] {g₁ g₂ : CentralReduction χ →ₐ[R] B}
    (h : ∀ a : A, g₁ (centralReductionMk χ a) = g₂ (centralReductionMk χ a)) : g₁ = g₂ :=
  Ideal.Quotient.algHom_ext R (AlgHom.ext h)

section Universal

variable (χ : Subalgebra.center R A →ₐ[R] R) {B : Type*} [Ring B] [Algebra R B]

/-- Universal property of `CentralReduction χ`: any `R`-algebra homomorphism `f : A →ₐ[R] B` into a
unital associative `R`-algebra `B` sending each `z ∈ Z_R(A)` to `algebraMap R B (χ z)` descends to
an `R`-algebra homomorphism `CentralReduction χ →ₐ[R] B`. -/
@[expose]
def centralReductionLift (f : A →ₐ[R] B)
    (hf : ∀ z : Subalgebra.center R A, f (z : A) = algebraMap R B (χ z)) :
    CentralReduction χ →ₐ[R] B :=
  Ideal.Quotient.liftₐ (centralKernelIdeal χ) f fun a ha ↦ by
    refine centralKernelIdeal_induction χ ?_ (map_zero f) ?_ ?_ ha
    · intro z; rw [centralShift_apply, map_sub, hf z, AlgHom.commutes, sub_self]
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_mul, hx, mul_zero]

/-- Evaluation of `PaperLib.Algebra.centralReductionLift` on
`PaperLib.Algebra.centralReductionMk χ a`. -/
@[simp, grind =]
theorem centralReductionLift_mk (f : A →ₐ[R] B)
    (hf : ∀ z : Subalgebra.center R A, f (z : A) = algebraMap R B (χ z)) (a : A) :
    centralReductionLift χ f hf (centralReductionMk χ a) = f a := (rfl)

/-- Composing `PaperLib.Algebra.centralReductionLift` with `PaperLib.Algebra.centralReductionMk χ`
recovers `f`. -/
@[simp]
theorem centralReductionLift_comp_mk (f : A →ₐ[R] B)
    (hf : ∀ z : Subalgebra.center R A, f (z : A) = algebraMap R B (χ z)) :
    (centralReductionLift χ f hf).comp (centralReductionMk χ) = f :=
  AlgHom.ext (centralReductionLift_mk χ f hf)

/-- Necessary and sufficient criterion for an `R`-algebra homomorphism `f : A →ₐ[R] B` to factor
uniquely through `PaperLib.Algebra.centralReductionMk χ`. -/
theorem existsUnique_centralReduction_algHom_iff (f : A →ₐ[R] B) :
    (∃! g : CentralReduction χ →ₐ[R] B, g.comp (centralReductionMk χ) = f) ↔
      ∀ z : Subalgebra.center R A, f (z : A) = algebraMap R B (χ z) := by
  refine ⟨?_, fun hf ↦ ⟨centralReductionLift χ f hf, centralReductionLift_comp_mk χ f hf,
    fun g hg ↦ centralReduction_algHom_ext fun a ↦
      (AlgHom.congr_fun hg a).trans (centralReductionLift_mk χ f hf a).symm⟩⟩
  rintro ⟨g, rfl, -⟩ z; rw [AlgHom.comp_apply, centralReductionMk_coe_center, AlgHom.commutes]

variable (B) in
/-- Universal bijection identifying `R`-algebra homomorphisms `CentralReduction χ →ₐ[R] B` with
`R`-algebra homomorphisms `f : A →ₐ[R] B` specializing `Z_R(A)` via `χ`. -/
def centralReductionAlgHomEquiv :
    (CentralReduction χ →ₐ[R] B) ≃
      {f : A →ₐ[R] B // ∀ z : Subalgebra.center R A, f (z : A) = algebraMap R B (χ z)} where
  toFun g := ⟨g.comp (centralReductionMk χ), fun z ↦ by
    rw [AlgHom.comp_apply, centralReductionMk_coe_center, AlgHom.commutes]⟩
  invFun f := centralReductionLift χ f.1 f.2
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Underlying `R`-algebra homomorphism extracted by
`PaperLib.Algebra.centralReductionAlgHomEquiv`. -/
@[simp]
theorem coe_centralReductionAlgHomEquiv_apply (g : CentralReduction χ →ₐ[R] B) :
    (centralReductionAlgHomEquiv χ B g : A →ₐ[R] B) = g.comp (centralReductionMk χ) := (rfl)

/-- Inverse of `PaperLib.Algebra.centralReductionAlgHomEquiv` evaluates to
`PaperLib.Algebra.centralReductionLift`. -/
@[simp]
theorem centralReductionAlgHomEquiv_symm_apply
    (f : {f : A →ₐ[R] B // ∀ z : Subalgebra.center R A, f (z : A) = algebraMap R B (χ z)}) :
    (centralReductionAlgHomEquiv χ B).symm f = centralReductionLift χ f.1 f.2 := (rfl)

end Universal

section Functoriality

variable {A' A'' : Type*} [Ring A'] [Algebra R A'] [Ring A''] [Algebra R A'']
variable {χ : Subalgebra.center R A →ₐ[R] R} {χ' : Subalgebra.center R A' →ₐ[R] R}
variable {χ'' : Subalgebra.center R A'' →ₐ[R] R}

/-- Functorial descent of an `R`-algebra homomorphism `φ : A →ₐ[R] A'` carrying `Z_R(A)` into
`Z_R(A')` compatibly with central characters `χ` and `χ'`. -/
def centralReductionMap (φ : A →ₐ[R] A')
    (hφ : ∀ z : Subalgebra.center R A, φ (z : A) ∈ Subalgebra.center R A')
    (hχ : ∀ z : Subalgebra.center R A, χ' ⟨φ (z : A), hφ z⟩ = χ z) :
    CentralReduction χ →ₐ[R] CentralReduction χ' :=
  centralReductionLift χ ((centralReductionMk χ').comp φ) fun z ↦ by
    rw [AlgHom.comp_apply, centralReductionMk_coe_center χ' ⟨φ (z : A), hφ z⟩, hχ z]

/-- Evaluation of `PaperLib.Algebra.centralReductionMap` on
`PaperLib.Algebra.centralReductionMk χ a`. -/
@[simp, grind =]
theorem centralReductionMap_mk (φ : A →ₐ[R] A')
    (hφ : ∀ z : Subalgebra.center R A, φ (z : A) ∈ Subalgebra.center R A')
    (hχ : ∀ z : Subalgebra.center R A, χ' ⟨φ (z : A), hφ z⟩ = χ z) (a : A) :
    centralReductionMap φ hφ hχ (centralReductionMk χ a) = centralReductionMk χ' (φ a) := (rfl)

/-- Functoriality on the identity: `centralReductionMap (AlgHom.id R A) ... = AlgHom.id`. -/
@[simp]
theorem centralReductionMap_id (χ : Subalgebra.center R A →ₐ[R] R) :
    centralReductionMap (AlgHom.id R A) (fun z ↦ z.2) (fun _ ↦ rfl) =
      AlgHom.id R (CentralReduction χ) := by ext; rfl

/-- Functoriality on composition for `PaperLib.Algebra.centralReductionMap`. -/
@[simp]
theorem centralReductionMap_comp (φ : A →ₐ[R] A')
    (hφ : ∀ z : Subalgebra.center R A, φ (z : A) ∈ Subalgebra.center R A')
    (hχ : ∀ z : Subalgebra.center R A, χ' ⟨φ (z : A), hφ z⟩ = χ z) (ψ : A' →ₐ[R] A'')
    (hψ : ∀ z : Subalgebra.center R A', ψ (z : A') ∈ Subalgebra.center R A'')
    (hχ' : ∀ z : Subalgebra.center R A', χ'' ⟨ψ (z : A'), hψ z⟩ = χ' z) :
    (centralReductionMap ψ hψ hχ').comp (centralReductionMap φ hφ hχ) =
      centralReductionMap (ψ.comp φ) (fun z ↦ hψ ⟨φ z, hφ z⟩)
        (fun z ↦ (hχ' ⟨φ z, hφ z⟩).trans (hχ z)) := by ext; rfl

/-- Functorial `R`-algebra isomorphism `CentralReduction χ ≃ₐ[R] CentralReduction χ'` induced by an
`R`-algebra equivalence `e : A ≃ₐ[R] A'` intertwining `χ` and `χ'` along
`Subalgebra.centerCongr e`. -/
def centralReductionMapEquiv (e : A ≃ₐ[R] A')
    (hχ : ∀ z : Subalgebra.center R A, χ' (Subalgebra.centerCongr e z) = χ z) :
    CentralReduction χ ≃ₐ[R] CentralReduction χ' :=
  AlgEquiv.ofAlgHom
    (centralReductionMap e.toAlgHom
      (fun z ↦ show e.toAlgHom (z : A) ∈ Subalgebra.center R A' from
        (Subalgebra.centerCongr e z).2)
      fun z ↦ show χ' ⟨e.toAlgHom (z : A), _⟩ = χ z from hχ z)
    (centralReductionMap e.symm.toAlgHom
      (fun w ↦ show e.symm.toAlgHom (w : A') ∈ Subalgebra.center R A from
        (Subalgebra.centerCongr e.symm w).2)
      fun w ↦ show χ ⟨e.symm.toAlgHom (w : A'), _⟩ = χ' w from by
        have hw : Subalgebra.centerCongr e (Subalgebra.centerCongr e.symm w) = w := by
          rw [← Subalgebra.symm_centerCongr, AlgEquiv.apply_symm_apply]
        exact (hχ (Subalgebra.centerCongr e.symm w)).symm.trans (congrArg χ' hw))
    (by ext; simp) (by ext; simp)

/-- Evaluation of `PaperLib.Algebra.centralReductionMapEquiv` on
`PaperLib.Algebra.centralReductionMk χ a`. -/
@[simp, grind =]
theorem centralReductionMapEquiv_mk (e : A ≃ₐ[R] A')
    (hχ : ∀ z : Subalgebra.center R A, χ' (Subalgebra.centerCongr e z) = χ z) (a : A) :
    centralReductionMapEquiv e hχ (centralReductionMk χ a) = centralReductionMk χ' (e a) := (rfl)

/-- The inverse of `PaperLib.Algebra.centralReductionMapEquiv e hχ` is
`centralReductionMapEquiv e.symm`. -/
@[simp]
theorem centralReductionMapEquiv_symm (e : A ≃ₐ[R] A')
    (hχ : ∀ z : Subalgebra.center R A, χ' (Subalgebra.centerCongr e z) = χ z) :
    (centralReductionMapEquiv e hχ).symm =
      centralReductionMapEquiv e.symm (fun w ↦ by
        have hw : Subalgebra.centerCongr e (Subalgebra.centerCongr e.symm w) = w := by
          rw [← Subalgebra.symm_centerCongr, AlgEquiv.apply_symm_apply]
        exact (hχ (Subalgebra.centerCongr e.symm w)).symm.trans (congrArg χ' hw)) := by
  ext x; obtain ⟨a', rfl⟩ := centralReductionMk_surjective χ' x
  apply (centralReductionMapEquiv e hχ).injective
  rw [AlgEquiv.apply_symm_apply, centralReductionMapEquiv_mk, centralReductionMapEquiv_mk,
    AlgEquiv.apply_symm_apply]

/-- Reflexivity of `PaperLib.Algebra.centralReductionMapEquiv`: `AlgEquiv.refl` induces
`AlgEquiv.refl`. -/
@[simp]
theorem centralReductionMapEquiv_refl (χ : Subalgebra.center R A →ₐ[R] R) :
    centralReductionMapEquiv (AlgEquiv.refl : A ≃ₐ[R] A)
      (fun z ↦ congrArg χ (by simp)) = AlgEquiv.refl := by
  ext x; obtain ⟨a, rfl⟩ := centralReductionMk_surjective χ x
  rw [centralReductionMapEquiv_mk]; rfl

/-- Transitivity of `PaperLib.Algebra.centralReductionMapEquiv` under equivalence composition. -/
@[simp]
theorem centralReductionMapEquiv_trans (e₁ : A ≃ₐ[R] A')
    (h₁ : ∀ z : Subalgebra.center R A, χ' (Subalgebra.centerCongr e₁ z) = χ z) (e₂ : A' ≃ₐ[R] A'')
    (h₂ : ∀ z : Subalgebra.center R A', χ'' (Subalgebra.centerCongr e₂ z) = χ' z) :
    (centralReductionMapEquiv e₁ h₁).trans (centralReductionMapEquiv e₂ h₂) =
      centralReductionMapEquiv (e₁.trans e₂) (fun z ↦ by
        rw [← Subalgebra.centerCongr_trans_centerCongr, AlgEquiv.trans_apply, h₂, h₁]) := by
  ext x; obtain ⟨a, rfl⟩ := centralReductionMk_surjective χ x
  rw [AlgEquiv.trans_apply, centralReductionMapEquiv_mk, centralReductionMapEquiv_mk,
    centralReductionMapEquiv_mk, AlgEquiv.trans_apply]

end Functoriality

/-- Canonical `R`-algebra equivalence `CentralReduction χ₁ ≃ₐ[R] CentralReduction χ₂` induced by
equality of central kernel ideals `centralKernelIdeal χ₁ = centralKernelIdeal χ₂`. -/
def centralReductionEquivOfEq {χ₁ χ₂ : Subalgebra.center R A →ₐ[R] R}
    (h : centralKernelIdeal χ₁ = centralKernelIdeal χ₂) :
    CentralReduction χ₁ ≃ₐ[R] CentralReduction χ₂ :=
  Ideal.quotientEquivAlgOfEq R h

/-- Evaluation of `PaperLib.Algebra.centralReductionEquivOfEq` on
`PaperLib.Algebra.centralReductionMk χ₁ a`. -/
@[simp, grind =]
theorem centralReductionEquivOfEq_mk {χ₁ χ₂ : Subalgebra.center R A →ₐ[R] R}
    (h : centralKernelIdeal χ₁ = centralKernelIdeal χ₂) (a : A) :
    centralReductionEquivOfEq h (centralReductionMk χ₁ a) = centralReductionMk χ₂ a := (rfl)

/-! ### Single-generator polynomial center presentation -/

/-- When the center `Z_R(A)` is generated as an `R`-algebra by a single central element `Ω`, the
central kernel ideal `PaperLib.Algebra.centralKernelIdeal χ` is the principal ideal generated by
`PaperLib.Algebra.centralShift χ Ω`. -/
theorem centralKernelIdeal_eq_span_singleton (χ : Subalgebra.center R A →ₐ[R] R)
    {Ω : Subalgebra.center R A} (hΩ : adjoin R ({Ω} : Set (Subalgebra.center R A)) = ⊤) :
    centralKernelIdeal χ = Ideal.span ({centralShift χ Ω} : Set A) := by
  apply le_antisymm
  · rw [centralKernelIdeal_def, Ideal.span_le]
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ (Polynomial.aeval (R := R) Ω).range := by
      rw [← adjoin_singleton_eq_range_aeval, hΩ]; exact mem_top
    obtain ⟨p, rfl⟩ := hz
    have hχ : χ (Polynomial.aeval (R := R) Ω p) = p.eval (χ Ω) := by
      rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        algebraMap_self, Polynomial.map_id]
    have hdvd : Ω - algebraMap R (Subalgebra.center R A) (χ Ω) ∣
        Polynomial.aeval (R := R) Ω p -
          algebraMap R (Subalgebra.center R A) (χ (Polynomial.aeval (R := R) Ω p)) := by
      rw [hχ, ← Polynomial.aeval_C (R := R) (x := Ω) (r := p.eval (χ Ω)), ← map_sub]
      have hroot : Polynomial.X - Polynomial.C (χ Ω) ∣ p - Polynomial.C (p.eval (χ Ω)) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, sub_self]
      simpa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using
        Polynomial.aeval_dvd (R := R) (x := Ω) hroot
    obtain ⟨q, hq⟩ := hdvd
    have hq' : Polynomial.aeval (R := R) Ω p -
        algebraMap R (Subalgebra.center R A) (χ (Polynomial.aeval (R := R) Ω p)) =
          q * (Ω - algebraMap R (Subalgebra.center R A) (χ Ω)) := by rw [hq, mul_comm]
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨q, (congrArg Subtype.val hq').symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact centralShift_mem_centralKernelIdeal χ Ω

/-- When `Z_R(A)` is generated over `R` by a single central element `Ω`, an element `x : A` belongs
to `PaperLib.Algebra.centralKernelIdeal χ` if and only if
`x = w * ((Ω : A) - algebraMap R A (χ Ω))` for some `w : A`. -/
theorem mem_centralKernelIdeal_iff_exists_mul (χ : Subalgebra.center R A →ₐ[R] R)
    {Ω : Subalgebra.center R A} (hΩ : adjoin R ({Ω} : Set (Subalgebra.center R A)) = ⊤)
    {x : A} :
    x ∈ centralKernelIdeal χ ↔ ∃ w : A, x = w * ((Ω : A) - algebraMap R A (χ Ω)) := by
  rw [centralKernelIdeal_eq_span_singleton χ hΩ, Ideal.mem_span_singleton', centralShift_apply]
  exact exists_congr fun _ ↦ eq_comm

/-- Congruence in `CentralReduction χ` when `Z_R(A) = R[Ω]` is principal multiplication by the
shifted generator `(Ω : A) - algebraMap R A (χ Ω)`. -/
theorem centralReductionMk_eq_iff_exists_mul (χ : Subalgebra.center R A →ₐ[R] R)
    {Ω : Subalgebra.center R A} (hΩ : adjoin R ({Ω} : Set (Subalgebra.center R A)) = ⊤)
    {x y : A} :
    centralReductionMk χ x = centralReductionMk χ y ↔
      ∃ w : A, x - y = w * ((Ω : A) - algebraMap R A (χ Ω)) :=
  centralReductionMk_eq_iff.trans (mem_centralKernelIdeal_iff_exists_mul χ hΩ)

end CentralReduction

end PaperLib.Algebra

namespace PaperLib.UniversalEnvelopingAlgebra

open PaperLib.Algebra _root_.Algebra _root_.UniversalEnvelopingAlgebra

/-! ### Enveloping central reductions and Lie-homomorphism universal property -/

section EnvelopingUniversal

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical `R`-Lie algebra homomorphism `L →ₗ⁅R⁆ CentralReduction χ` into the central
reduction of `UniversalEnvelopingAlgebra R L` at `χ`. -/
@[expose]
def ιCentralReduction (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R) :
    L →ₗ⁅R⁆ CentralReduction χ :=
  (centralReductionMk χ : UniversalEnvelopingAlgebra R L →ₗ⁅R⁆ CentralReduction χ).comp (ι R)

/-- Definitional unfolding of `PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ`. -/
theorem ιCentralReduction_def (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R) :
    ιCentralReduction χ =
      (centralReductionMk χ : UniversalEnvelopingAlgebra R L →ₗ⁅R⁆ CentralReduction χ).comp
        (ι R) := (rfl)

/-- Evaluation of `PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ` on `x : L`. -/
theorem ιCentralReduction_apply (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R)
    (x : L) : ιCentralReduction χ x = centralReductionMk χ (ι R x) := (rfl)

/-- Two `R`-algebra homomorphisms out of `CentralReduction χ` for `U(L)` agree when they agree on
`ιCentralReduction χ`. -/
theorem centralReduction_hom_ext {χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R}
    {B : Type*} [Ring B] [Algebra R B] {g₁ g₂ : CentralReduction χ →ₐ[R] B}
    (h : (g₁ : CentralReduction χ →ₗ⁅R⁆ B).comp (ιCentralReduction χ) =
      (g₂ : CentralReduction χ →ₗ⁅R⁆ B).comp (ιCentralReduction χ)) : g₁ = g₂ := by
  have hU : g₁.comp (centralReductionMk χ) = g₂.comp (centralReductionMk χ) :=
    _root_.UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x ↦ LieHom.congr_fun h x)
  exact centralReduction_algHom_ext (AlgHom.congr_fun hU)

section LiftLie

variable (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R)
variable {B : Type*} [Ring B] [Algebra R B]

/-- Universal enveloping descent to `CentralReduction χ`: any `R`-Lie algebra homomorphism
`f : L →ₗ⁅R⁆ B` whose enveloping lift sends each `z ∈ Z_R(U(L))` to `algebraMap R B (χ z)` factors
through `CentralReduction χ`. -/
@[expose]
def centralReductionLiftLie (f : L →ₗ⁅R⁆ B)
    (hf : ∀ z : Subalgebra.center R (UniversalEnvelopingAlgebra R L),
      lift R f (z : UniversalEnvelopingAlgebra R L) = algebraMap R B (χ z)) :
    CentralReduction χ →ₐ[R] B :=
  centralReductionLift χ (lift R f) hf

/-- `PaperLib.UniversalEnvelopingAlgebra.centralReductionLiftLie` evaluates on
`ιCentralReduction χ x` as `f x`. -/
@[simp, grind =]
theorem centralReductionLiftLie_ιCentralReduction (f : L →ₗ⁅R⁆ B)
    (hf : ∀ z : Subalgebra.center R (UniversalEnvelopingAlgebra R L),
      lift R f (z : UniversalEnvelopingAlgebra R L) = algebraMap R B (χ z)) (x : L) :
    centralReductionLiftLie χ f hf (ιCentralReduction χ x) = f x := by
  rw [centralReductionLiftLie, ιCentralReduction_apply, centralReductionLift_mk, lift_ι_apply]

variable (B) in
/-- Lie-homomorphism universal property bijection for `CentralReduction χ` of `U(L)`, identifying
`R`-algebra homomorphisms `CentralReduction χ →ₐ[R] B` with `R`-Lie algebra homomorphisms
`f : L →ₗ⁅R⁆ B` whose enveloping lift specializes `Z_R(U(L))` via `χ`. -/
def centralReductionAlgHomEquivLieHom :
    (CentralReduction χ →ₐ[R] B) ≃
      {f : L →ₗ⁅R⁆ B //
        ∀ z : Subalgebra.center R (UniversalEnvelopingAlgebra R L),
          lift R f (z : UniversalEnvelopingAlgebra R L) = algebraMap R B (χ z)} where
  toFun g :=
    ⟨(g : CentralReduction χ →ₗ⁅R⁆ B).comp (ιCentralReduction χ), fun z ↦ by
      have hg : lift R ((g : CentralReduction χ →ₗ⁅R⁆ B).comp (ιCentralReduction χ)) =
          g.comp (centralReductionMk χ) := by
        apply (lift R).symm.injective; ext x; simp [ιCentralReduction_apply]
      rw [hg, AlgHom.comp_apply, centralReductionMk_coe_center, AlgHom.commutes]⟩
  invFun f := centralReductionLiftLie χ f.1 f.2
  left_inv _ := by apply centralReduction_hom_ext; ext x; simp
  right_inv _ := by ext x; simp

/-- Underlying `R`-Lie homomorphism extracted by
`PaperLib.UniversalEnvelopingAlgebra.centralReductionAlgHomEquivLieHom`. -/
@[simp]
theorem coe_centralReductionAlgHomEquivLieHom_apply (g : CentralReduction χ →ₐ[R] B) :
    (centralReductionAlgHomEquivLieHom χ B g : L →ₗ⁅R⁆ B) =
      (g : CentralReduction χ →ₗ⁅R⁆ B).comp (ιCentralReduction χ) := (rfl)

/-- Inverse of `PaperLib.UniversalEnvelopingAlgebra.centralReductionAlgHomEquivLieHom` evaluates to
`centralReductionLiftLie`. -/
@[simp]
theorem centralReductionAlgHomEquivLieHom_symm_apply
    (f : {f : L →ₗ⁅R⁆ B //
      ∀ z : Subalgebra.center R (UniversalEnvelopingAlgebra R L),
        lift R f (z : UniversalEnvelopingAlgebra R L) = algebraMap R B (χ z)}) :
    (centralReductionAlgHomEquivLieHom χ B).symm f = centralReductionLiftLie χ f.1 f.2 := (rfl)

end LiftLie

end EnvelopingUniversal

/-! ### Central eigenspace module dictionary -/

section ModuleDictionary

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

section FromCentralReductionModule

variable (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R)
variable (M : Type*) [AddCommGroup M] [Module (CentralReduction χ) M]

/-- Restriction of scalars along `ιCentralReduction χ` equips any module over `CentralReduction χ`
with a `LieRingModule L M` structure. -/
@[expose, instance_reducible]
def asLieRingModuleOfCentralReduction : LieRingModule L M :=
  let _ : LieRingModule (CentralReduction χ) M := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom M (ιCentralReduction χ)

/-- The Lie bracket induced by `asLieRingModuleOfCentralReduction` is scalar multiplication by
`ιCentralReduction χ x`. -/
theorem asLieRingModuleOfCentralReduction_bracket (x : L) (m : M) :
    let _ := asLieRingModuleOfCentralReduction χ M
    ⁅x, m⁆ = ιCentralReduction χ x • m := (rfl)

/-- Every `CentralReduction χ`-module `M` with compatible `R`-scalar action (`IsScalarTower R
(CentralReduction χ) M`) carries an induced `LieModule R L M` structure. -/
theorem asLieModuleOfCentralReduction [Module R M] [IsScalarTower R (CentralReduction χ) M] :
    let _ := asLieRingModuleOfCentralReduction χ M
    LieModule R L M := by
  let _ : LieRingModule (CentralReduction χ) M := LieRingModule.ofAssociativeModule
  let _ : LieModule R (CentralReduction χ) M := LieModule.ofAssociativeModule
  exact LieModule.compLieHom M (ιCentralReduction χ)

/-- On the Lie module induced by any compatible `CentralReduction χ`-module `M`, the simultaneous
center eigenspace `TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ` is `⊤`. -/
theorem centerEigenspace_eq_top_of_centralReductionModule [Module R M]
    [IsScalarTower R (CentralReduction χ) M] :
    let _ := asLieRingModuleOfCentralReduction χ M
    let _ := asLieModuleOfCentralReduction χ M
    TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤ := by
  let _ := asLieRingModuleOfCentralReduction χ M
  let _ := asLieModuleOfCentralReduction χ M
  rw [TauCeti.UniversalEnvelopingAlgebra.centerEigenspace_eq_top_iff]
  intro z m
  let ρ : CentralReduction χ →ₐ[R] Module.End R M := _root_.Algebra.lsmul R R M
  have hrep : TauCeti.UniversalEnvelopingAlgebra.representation R L M =
      ρ.comp (centralReductionMk χ) := by
    refine _root_.UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x ↦ LinearMap.ext fun v ↦ ?_)
    exact (TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply R L M x v).trans rfl
  have hz := DFunLike.congr_fun (AlgHom.congr_fun hrep (z : UniversalEnvelopingAlgebra R L)) m
  rw [AlgHom.comp_apply, centralReductionMk_coe_center, AlgHom.commutes,
    Module.algebraMap_end_apply] at hz
  exact hz

end FromCentralReductionModule

section FromCenterEigenspaceTop

variable (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R)
variable (M : Type*) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Given a Lie `L`-module `M` whose center eigenspace for `χ` is all of `M`, the enveloping
representation `U(L) →ₐ[R] Module.End R M` descends to `CentralReduction χ`. -/
noncomputable def centralReductionRepresentation
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤) :
    CentralReduction χ →ₐ[R] Module.End R M :=
  centralReductionLift χ (TauCeti.UniversalEnvelopingAlgebra.representation R L M) fun z ↦ by
    ext m
    exact (TauCeti.UniversalEnvelopingAlgebra.centerEigenspace_eq_top_iff.mp hM) z m

/-- Evaluation of `centralReductionRepresentation` on `PaperLib.Algebra.centralReductionMk χ u`. -/
@[simp, grind =]
theorem centralReductionRepresentation_mk
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤)
    (u : UniversalEnvelopingAlgebra R L) :
    centralReductionRepresentation χ M hM (centralReductionMk χ u) =
      TauCeti.UniversalEnvelopingAlgebra.representation R L M u := (rfl)

/-- Every Lie `L`-module `M` satisfying `centerEigenspace R L M χ = ⊤` carries a canonical
`CentralReduction χ`-module structure extending its `R`-module and `L`-module actions. -/
@[expose, instance_reducible]
noncomputable def asCentralReductionModule
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤) :
    Module (CentralReduction χ) M :=
  Module.compHom M (centralReductionRepresentation χ M hM).toRingHom

/-- Explicit scalar-multiplication formula for `asCentralReductionModule`. -/
theorem asCentralReductionModule_smul_def
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤)
    (c : CentralReduction χ) (m : M) :
    @SMul.smul _ _ (asCentralReductionModule χ M hM).toSMul c m =
      centralReductionRepresentation χ M hM c m := (rfl)

/-- Compatibility of `asCentralReductionModule` with the Lie bracket on canonical generators. -/
theorem asCentralReductionModule_ιCentralReduction_smul
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤) (x : L) (m : M) :
    @SMul.smul _ _ (asCentralReductionModule χ M hM).toSMul (ιCentralReduction χ x) m = ⁅x, m⁆ := by
  rw [asCentralReductionModule_smul_def, ιCentralReduction_apply,
    centralReductionRepresentation_mk, TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]

/-- Scalar-tower compatibility between `R` and `CentralReduction χ` for
`PaperLib.UniversalEnvelopingAlgebra.asCentralReductionModule`. -/
theorem isScalarTower_asCentralReductionModule
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤) :
    let _ := asCentralReductionModule χ M hM
    IsScalarTower R (CentralReduction χ) M :=
  let _ := asCentralReductionModule χ M hM
  { smul_assoc := fun r c m ↦ by
      change @SMul.smul _ _ (asCentralReductionModule χ M hM).toSMul (r • c) m =
        r • @SMul.smul _ _ (asCentralReductionModule χ M hM).toSMul c m
      rw [asCentralReductionModule_smul_def, asCentralReductionModule_smul_def,
        map_smul, LinearMap.smul_apply] }

/-- Restricting `asCentralReductionModule χ M hM` back along `ιCentralReduction χ` recovers the
original Lie bracket on `M`. -/
theorem bracket_asLieRingModule_asCentralReductionModule
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤) (x : L) (m : M) :
    @Bracket.bracket L M
      (@asLieRingModuleOfCentralReduction R _ L _ _ χ M _
        (asCentralReductionModule χ M hM)).toBracket x m = ⁅x, m⁆ :=
  asCentralReductionModule_ιCentralReduction_smul χ M hM x m

end FromCenterEigenspaceTop

/-- Uniqueness of the compatible `CentralReduction χ`-module structure inducing a given Lie
`L`-module structure on `M`. -/
theorem asCentralReductionModule_unique
    {χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R}
    {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (hM : TauCeti.UniversalEnvelopingAlgebra.centerEigenspace R L M χ = ⊤)
    (instM : Module (CentralReduction χ) M)
    (hScalar : @IsScalarTower R (CentralReduction χ) M _ instM.toSMul _)
    (hCompat : ∀ (x : L) (m : M), @SMul.smul _ _ instM.toSMul (ιCentralReduction χ x) m = ⁅x, m⁆) :
    instM = asCentralReductionModule χ M hM := by
  let _ : Module (CentralReduction χ) M := instM
  let _ : IsScalarTower R (CentralReduction χ) M := hScalar
  let ρ : CentralReduction χ →ₐ[R] Module.End R M := _root_.Algebra.lsmul R R M
  have hρ : ρ = centralReductionRepresentation χ M hM := by
    apply centralReduction_hom_ext
    ext x m
    change @SMul.smul _ _ instM.toSMul (ιCentralReduction χ x) m =
      centralReductionRepresentation χ M hM (ιCentralReduction χ x) m
    rw [hCompat x m, ιCentralReduction_apply, centralReductionRepresentation_mk,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
  refine Module.ext' instM (asCentralReductionModule χ M hM) fun c m ↦ ?_
  exact (DFunLike.congr_fun (AlgHom.congr_fun hρ c) m).trans
    (asCentralReductionModule_smul_def χ M hM c m).symm

private theorem isScalarTower_compHom_centralReductionMk
    {χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R}
    (P : Type*) [AddCommGroup P] [Module R P] [Module (CentralReduction χ) P]
    [IsScalarTower R (CentralReduction χ) P] :
    let _ : Module (UniversalEnvelopingAlgebra R L) P :=
      Module.compHom P (centralReductionMk χ).toRingHom
    IsScalarTower R (UniversalEnvelopingAlgebra R L) P :=
  let _ : Module (UniversalEnvelopingAlgebra R L) P :=
    Module.compHom P (centralReductionMk χ).toRingHom
  ⟨fun r v w ↦ by
    change centralReductionMk χ (r • v) • w = r • (centralReductionMk χ v • w)
    rw [map_smul, smul_assoc]⟩

section HomEquiv

variable {χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R}
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [LieRingModule L M] [LieRingModule L N] [LieModule R L N]
variable [Module (CentralReduction χ) M] [IsScalarTower R (CentralReduction χ) M]
variable [Module (CentralReduction χ) N] [IsScalarTower R (CentralReduction χ) N]

/-- For any two compatible `CentralReduction χ`-modules `M` and `N`, `CentralReduction χ`-linear
maps `M →ₗ[CentralReduction χ] N` are canonically `R`-linearly equivalent to Lie module
homomorphisms `M →ₗ⁅R,L⁆ N`, by the identity on underlying functions. -/
def centralReductionLinearMapEquivLieModuleHom
    (hM : ∀ (x : L) (m : M), ιCentralReduction χ x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ιCentralReduction χ x • n = ⁅x, n⁆) :
    (M →ₗ[CentralReduction χ] N) ≃ₗ[R] (M →ₗ⁅R,L⁆ N) where
  toFun g :=
    { toLinearMap := g.restrictScalars R
      map_lie' := fun {x m} ↦ by
        simp only [LinearMap.toFun_eq_coe, LinearMap.coe_restrictScalars]
        rw [← hM, map_smul, hN] }
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  invFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c m ↦ by
        obtain ⟨u, rfl⟩ := centralReductionMk_surjective χ c
        let _ := Module.compHom M (centralReductionMk χ).toRingHom
        let _ := isScalarTower_compHom_centralReductionMk (R := R) (L := L) (χ := χ) M
        let _ := Module.compHom N (centralReductionMk χ).toRingHom
        let _ := isScalarTower_compHom_centralReductionMk (R := R) (L := L) (χ := χ) N
        exact TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul (f : M →ₗ[R] N)
          (fun x w ↦ by
            change f (ιCentralReduction χ x • w) = ιCentralReduction χ x • f w
            rw [hM, hN]; exact f.map_lie x w) u m }
  left_inv _ := (rfl)
  right_inv _ := (rfl)

/-- Underlying function of `centralReductionLinearMapEquivLieModuleHom hM hN g` agrees with
`g`. -/
@[simp]
theorem coe_centralReductionLinearMapEquivLieModuleHom
    (hM : ∀ (x : L) (m : M), ιCentralReduction χ x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ιCentralReduction χ x • n = ⁅x, n⁆)
    (g : M →ₗ[CentralReduction χ] N) :
    ⇑(centralReductionLinearMapEquivLieModuleHom hM hN g) = ⇑g := (rfl)

/-- Underlying function of `(centralReductionLinearMapEquivLieModuleHom hM hN).symm f` agrees with
`f`. -/
@[simp]
theorem coe_centralReductionLinearMapEquivLieModuleHom_symm
    (hM : ∀ (x : L) (m : M), ιCentralReduction χ x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ιCentralReduction χ x • n = ⁅x, n⁆)
    (f : M →ₗ⁅R,L⁆ N) :
    ⇑((centralReductionLinearMapEquivLieModuleHom hM hN).symm f) = ⇑f := (rfl)

end HomEquiv

end ModuleDictionary

/-! ### Abelian Lie algebra scalar collapse and `[Nontrivial R]` witnesses -/

section Abelian

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] [IsLieAbelian L]

/-- When `L` is an abelian Lie algebra over `R`, `UniversalEnvelopingAlgebra R L` is commutative
and its center `Z_R(U(L))` equals `⊤`. -/
theorem center_eq_top_of_isLieAbelian :
    Subalgebra.center R (UniversalEnvelopingAlgebra R L) = ⊤ :=
  Subalgebra.center_eq_top R (UniversalEnvelopingAlgebra R L)

/-- When `L` is an abelian Lie algebra over `R`, the unit map `algebraMap R (CentralReduction χ)`
is an `R`-algebra isomorphism `R ≃ₐ[R] CentralReduction χ` with inverse induced by `χ`. -/
def baseAlgEquivCentralReductionOfIsLieAbelian
    (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R) :
    R ≃ₐ[R] CentralReduction χ :=
  let toCenter : UniversalEnvelopingAlgebra R L →ₐ[R]
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) :=
    (Subalgebra.equivOfEq _ _ (center_eq_top_of_isLieAbelian (R := R) (L := L))).symm.toAlgHom.comp
      (Subalgebra.topEquiv (R := R) (A := UniversalEnvelopingAlgebra R L)).symm.toAlgHom
  AlgEquiv.ofAlgHom (_root_.Algebra.ofId R (CentralReduction χ))
    (centralReductionLift χ (χ.comp toCenter) fun z ↦ by
      have hz : toCenter (z : UniversalEnvelopingAlgebra R L) = z := by ext; rfl
      rw [AlgHom.comp_apply, hz, _root_.Algebra.algebraMap_self, RingHom.id_apply])
    (by
      ext u
      exact (centralReductionMk_coe_center χ (toCenter u)).symm)
    (AlgHom.ext fun r ↦ by simp)

/-- Evaluation of `baseAlgEquivCentralReductionOfIsLieAbelian χ` at `r : R` is `algebraMap R _ r`.
-/
@[simp]
theorem baseAlgEquivCentralReductionOfIsLieAbelian_apply
    (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R) (r : R) :
    baseAlgEquivCentralReductionOfIsLieAbelian χ r = algebraMap R (CentralReduction χ) r := (rfl)

/-- The inverse of `baseAlgEquivCentralReductionOfIsLieAbelian χ` evaluates `χ` on central
elements. -/
theorem baseAlgEquivCentralReductionOfIsLieAbelian_symm_mk_coe
    (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R)
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    (baseAlgEquivCentralReductionOfIsLieAbelian χ).symm (centralReductionMk χ (z : _)) = χ z := by
  apply (baseAlgEquivCentralReductionOfIsLieAbelian χ).injective
  rw [AlgEquiv.apply_symm_apply, baseAlgEquivCentralReductionOfIsLieAbelian_apply,
    centralReductionMk_coe_center]

/-- Over a nontrivial commutative ring `R`, every central reduction `CentralReduction χ` of an
abelian Lie algebra `L` is nontrivial. -/
theorem nontrivial_centralReduction_of_isLieAbelian [Nontrivial R]
    (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R) :
    Nontrivial (CentralReduction χ) :=
  (baseAlgEquivCentralReductionOfIsLieAbelian χ).symm.toEquiv.nontrivial

/-- For an abelian Lie algebra `L` over `R`, two central characters `χ₁, χ₂ : Z_R(U(L)) →ₐ[R] R`
define the same central kernel ideal if and only if `χ₁ = χ₂`. -/
@[simp]
theorem centralKernelIdeal_eq_iff_of_isLieAbelian
    {χ₁ χ₂ : Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] R} :
    centralKernelIdeal χ₁ = centralKernelIdeal χ₂ ↔ χ₁ = χ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext z
  have hz1 : centralShift χ₁ z ∈ centralKernelIdeal χ₂ :=
    h ▸ centralShift_mem_centralKernelIdeal χ₁ z
  have hmk : centralReductionMk χ₂ (centralShift χ₁ z) = 0 :=
    centralReductionMk_eq_zero_iff.mpr hz1
  rw [centralShift_apply, map_sub, centralReductionMk_coe_center, AlgHom.commutes,
    sub_eq_zero] at hmk
  rw [← baseAlgEquivCentralReductionOfIsLieAbelian_apply χ₂ (χ₂ z),
    ← baseAlgEquivCentralReductionOfIsLieAbelian_apply χ₂ (χ₁ z)] at hmk
  exact (baseAlgEquivCentralReductionOfIsLieAbelian χ₂).injective hmk.symm

end Abelian

section AbelianWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Nontrivial separation witness on the abelian Lie algebra `L = R` over any `[Nontrivial R]`:
there exist two distinct central characters `χ₁ ≠ χ₂` of `U(R)` and an element `u : U(R)` lying in
`centralKernelIdeal χ₁` but not in `centralKernelIdeal χ₂`. -/
theorem exists_mem_centralKernelIdeal_and_notMem (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (χ₁ χ₂ : Subalgebra.center R (UniversalEnvelopingAlgebra R R) →ₐ[R] R)
      (u : UniversalEnvelopingAlgebra R R),
      χ₁ ≠ χ₂ ∧ u ∈ centralKernelIdeal χ₁ ∧ u ∉ centralKernelIdeal χ₂ := by
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let χ₁ : Subalgebra.center R (UniversalEnvelopingAlgebra R R) →ₐ[R] R :=
    (lift R (0 : R →ₗ⁅R⁆ R)).comp (Subalgebra.center R (UniversalEnvelopingAlgebra R R)).val
  let χ₂ : Subalgebra.center R (UniversalEnvelopingAlgebra R R) →ₐ[R] R :=
    (lift R (LieHom.id : R →ₗ⁅R⁆ R)).comp (Subalgebra.center R (UniversalEnvelopingAlgebra R R)).val
  let z₁ : Subalgebra.center R (UniversalEnvelopingAlgebra R R) :=
    ⟨ι R (1 : R), center_eq_top_of_isLieAbelian (R := R) (L := R) ▸ _root_.Algebra.mem_top⟩
  have hχ₁ : χ₁ z₁ = 0 := by simp [χ₁, z₁]
  have hχ₂ : χ₂ z₁ = 1 := by simp [χ₂, z₁]
  have hne : χ₁ ≠ χ₂ := fun h ↦ zero_ne_one (hχ₁.symm.trans ((AlgHom.congr_fun h z₁).trans hχ₂))
  refine ⟨χ₁, χ₂, centralShift χ₁ z₁, hne, centralShift_mem_centralKernelIdeal χ₁ z₁, fun hmem ↦ ?_⟩
  have hmk : centralReductionMk χ₂ (centralShift χ₁ z₁) = 0 :=
    centralReductionMk_eq_zero_iff.mpr hmem
  rw [centralShift_apply, map_sub, centralReductionMk_coe_center, AlgHom.commutes, hχ₁, hχ₂,
    map_zero, sub_zero, map_one] at hmk
  have : Nontrivial (CentralReduction χ₂) := nontrivial_centralReduction_of_isLieAbelian χ₂
  exact one_ne_zero hmk

/-- Over any `[Nontrivial R]`, the abelian Lie algebra `L = R` admits two central characters with
distinct central kernel ideals in `U(R)`. -/
theorem exists_centralKernelIdeal_ne (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ χ₁ χ₂ : Subalgebra.center R (UniversalEnvelopingAlgebra R R) →ₐ[R] R,
      centralKernelIdeal χ₁ ≠ centralKernelIdeal χ₂ := by
  obtain ⟨χ₁, χ₂, u, -, hu₁, hu₂⟩ := exists_mem_centralKernelIdeal_and_notMem R
  exact ⟨χ₁, χ₂, fun h ↦ hu₂ (h ▸ hu₁)⟩

end AbelianWitnesses

/-! ### Harish-Chandra dot-orbit classification -/

section HarishChandra

variable {K : Type} {L : Type*} [Field K] [CharZero K] [LieRing L]
  [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (b : (LieAlgebra.IsKilling.rootSystem H).Base)

/-- Harish-Chandra dot-orbit classification of enveloping central kernel ideals: over an
algebraically closed field `K` of characteristic zero, two weights `lam, mu : Module.Dual K H`
define the same central kernel ideal in `U(L)` if and only if `mu` lies in the shifted Weyl dot
orbit of `lam`. -/
theorem centralKernelIdeal_vermaCentralCharacter_eq_iff [IsAlgClosed K]
    {lam mu : Module.Dual K H} :
    centralKernelIdeal (TauCeti.vermaCentralCharacter b lam) =
      centralKernelIdeal (TauCeti.vermaCentralCharacter b mu) ↔
      ∃ w, TauCeti.dotAction (LieAlgebra.IsKilling.rootSystem H) b w lam = mu := by
  rw [← TauCeti.vermaCentralCharacter_eq_iff b]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext z
  have hv := TauCeti.isHighestWeightVector_vermaGenerator b mu
  have hz_mem : centralShift (TauCeti.vermaCentralCharacter b lam) z ∈
      centralKernelIdeal (TauCeti.vermaCentralCharacter b mu) :=
    h ▸ centralShift_mem_centralKernelIdeal (TauCeti.vermaCentralCharacter b lam) z
  have hann : ∀ u ∈ centralKernelIdeal (TauCeti.vermaCentralCharacter b mu),
      TauCeti.UniversalEnvelopingAlgebra.representation K L (TauCeti.VermaModule b mu) u
        (TauCeti.vermaGenerator b mu) = 0 := by
    intro u hu
    refine centralKernelIdeal_induction (TauCeti.vermaCentralCharacter b mu) ?_ (by simp) ?_ ?_ hu
    · intro w
      rw [centralShift_apply, map_sub, LinearMap.sub_apply,
        hv.representation_eq_vermaCentralCharacter_smul w, AlgHom.commutes,
        Module.algebraMap_end_apply, sub_self]
    · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    · intro c x _ hx; rw [map_mul, mul_apply_eq_comp, hx, map_zero]
  have hz0 := hann _ hz_mem
  rw [centralShift_apply, map_sub, LinearMap.sub_apply,
    hv.representation_eq_vermaCentralCharacter_smul z, AlgHom.commutes,
    Module.algebraMap_end_apply, sub_eq_zero] at hz0
  exact (smul_left_injective K (TauCeti.vermaGenerator_ne_zero b mu) hz0).symm

/-- Shifted Weyl dot invariance of the Verma central kernel ideal: `I_{χ_{w · lam}} = I_{χ_lam}`. -/
theorem centralKernelIdeal_vermaCentralCharacter_dotAction
    (w : (LieAlgebra.IsKilling.rootSystem H).weylGroup) (lam : Module.Dual K H) :
    centralKernelIdeal
        (TauCeti.vermaCentralCharacter b
          (TauCeti.dotAction (LieAlgebra.IsKilling.rootSystem H) b w lam)) =
      centralKernelIdeal (TauCeti.vermaCentralCharacter b lam) :=
  by rw [TauCeti.vermaCentralCharacter_dotAction]

/-- Canonical `K`-algebra isomorphism between the enveloping central reductions at `w · lam` and at
`lam` induced by Harish-Chandra dot-orbit invariance. -/
noncomputable def centralReductionDotActionAlgEquiv
    (w : (LieAlgebra.IsKilling.rootSystem H).weylGroup) (lam : Module.Dual K H) :
    CentralReduction (TauCeti.vermaCentralCharacter b
      (TauCeti.dotAction (LieAlgebra.IsKilling.rootSystem H) b w lam)) ≃ₐ[K]
      CentralReduction (TauCeti.vermaCentralCharacter b lam) :=
  centralReductionEquivOfEq (centralKernelIdeal_vermaCentralCharacter_dotAction b w lam)

/-- Evaluation of `centralReductionDotActionAlgEquiv b w lam` on quotient classes. -/
@[simp, grind =]
theorem centralReductionDotActionAlgEquiv_mk
    (w : (LieAlgebra.IsKilling.rootSystem H).weylGroup) (lam : Module.Dual K H)
    (u : UniversalEnvelopingAlgebra K L) :
    centralReductionDotActionAlgEquiv b w lam
      (centralReductionMk (TauCeti.vermaCentralCharacter b
        (TauCeti.dotAction (LieAlgebra.IsKilling.rootSystem H) b w lam)) u) =
      centralReductionMk (TauCeti.vermaCentralCharacter b lam) u := (rfl)

/-- Evaluation of `(centralReductionDotActionAlgEquiv b w lam).symm` on quotient classes. -/
@[simp, grind =]
theorem centralReductionDotActionAlgEquiv_symm_mk
    (w : (LieAlgebra.IsKilling.rootSystem H).weylGroup) (lam : Module.Dual K H)
    (u : UniversalEnvelopingAlgebra K L) :
    (centralReductionDotActionAlgEquiv b w lam).symm
      (centralReductionMk (TauCeti.vermaCentralCharacter b lam) u) =
      centralReductionMk (TauCeti.vermaCentralCharacter b
        (TauCeti.dotAction (LieAlgebra.IsKilling.rootSystem H) b w lam)) u := (rfl)

end HarishChandra

end PaperLib.UniversalEnvelopingAlgebra
