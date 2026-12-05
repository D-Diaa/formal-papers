module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.AlgHom

/-!
# Universal Enveloping Superalgebra

Constructs the universal enveloping superalgebra `EnvelopingSuperalgebra R ℒ` of a Lie
superalgebra `(L, ℒ)` over a commutative ring `R` as a `RingQuot` of `TensorAlgebra R L` by the
graded supercommutator relations, equips it with its canonical internal `ZMod 2`-grading
`envelopingSuperGrading R ℒ` (`GradedAlgebra`), establishes its universal property
`envelopingLift` and functoriality `envelopingMap`, defines subalgebra spans
`envelopingSubalgebra R ℒ N`, and proves that the character-induced left ideal
`inducedCharacterLeftIdeal R ℒ B χ` is `ZMod 2`-graded.

## Main declarations

- `LieSuperalgebra.EnvelopingSuperRel`, `LieSuperalgebra.EnvelopingSuperalgebra`,
  `LieSuperalgebra.envelopingSuperGrading`,
  `LieSuperalgebra.instGradedAlgebraEnvelopingSuperGrading`:
  universal enveloping superalgebra `U(L)` and its internal `ZMod 2`-grading.
- `LieSuperalgebra.envelopingι`, `LieSuperalgebra.envelopingι_mem`,
  `LieSuperalgebra.envelopingι_supercommutator`, `LieSuperalgebra.envelopingLift`,
  `LieSuperalgebra.envelopingLift_unique`, `LieSuperalgebra.envelopingMap`:
  canonical embedding, universal property, and functoriality.
- `LieSuperalgebra.envelopingSubalgebra`, `LieSuperalgebra.inducedCharacterLeftIdeal`,
  `LieSuperalgebra.isGradedSubmodule_inducedCharacterLeftIdeal`:
  subalgebra spans and grading of character-induced left ideals.
-/

public section

namespace LieSuperalgebra

open Superalgebra
open scoped DirectSum TensorProduct

/-! ### Universal enveloping superalgebra, grading, and universal property -/

section EnvelopingDef

variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Defining supercommutator relation on `TensorAlgebra R L` for `EnvelopingSuperalgebra R ℒ`. -/
inductive EnvelopingSuperRel : TensorAlgebra R L → TensorAlgebra R L → Prop
  /-- Identifies `ι x * ι y - (-1)^(i*j) • (ι y * ι x)` with `ι [x, y]` for homogeneous `x, y`. -/
  | bracket_rel {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
      EnvelopingSuperRel
        (TensorAlgebra.ι R x * TensorAlgebra.ι R y -
          koszulSign i j • (TensorAlgebra.ι R y * TensorAlgebra.ι R x))
        (TensorAlgebra.ι R (bracket ℒ x y))

/-- The universal enveloping superalgebra `U(L)` of a Lie superalgebra `(L, ℒ)` over `R`. -/
@[expose] def EnvelopingSuperalgebra := RingQuot (EnvelopingSuperRel R ℒ)

instance : Inhabited (EnvelopingSuperalgebra R ℒ) :=
  inferInstanceAs (Inhabited (RingQuot (EnvelopingSuperRel R ℒ)))

instance : Ring (EnvelopingSuperalgebra R ℒ) :=
  inferInstanceAs (Ring (RingQuot (EnvelopingSuperRel R ℒ)))

instance : Algebra R (EnvelopingSuperalgebra R ℒ) :=
  inferInstanceAs (Algebra R (RingQuot (EnvelopingSuperRel R ℒ)))

/-- Canonical quotient `R`-algebra homomorphism `TensorAlgebra R L →ₐ[R] U(L)`. -/
def envelopingMkAlgHom : TensorAlgebra R L →ₐ[R] EnvelopingSuperalgebra R ℒ :=
  RingQuot.mkAlgHom R (EnvelopingSuperRel R ℒ)

/-- Surjectivity of `envelopingMkAlgHom R ℒ`. -/
theorem envelopingMkAlgHom_surjective : Function.Surjective (envelopingMkAlgHom R ℒ) :=
  RingQuot.mkAlgHom_surjective R (EnvelopingSuperRel R ℒ)

/-- Canonical `R`-linear map `ι : L →ₗ[R] U(L)`. -/
def envelopingι : L →ₗ[R] EnvelopingSuperalgebra R ℒ :=
  (envelopingMkAlgHom R ℒ).toLinearMap.comp (TensorAlgebra.ι R)

/-- Definitional unfolding of `envelopingι R ℒ`. -/
theorem envelopingι_def :
    envelopingι R ℒ = (envelopingMkAlgHom R ℒ).toLinearMap.comp (TensorAlgebra.ι R) := (rfl)

/-- Pointwise evaluation of `envelopingι R ℒ x`. -/
theorem envelopingι_apply (x : L) :
    envelopingι R ℒ x = envelopingMkAlgHom R ℒ (TensorAlgebra.ι R x) := (rfl)

private lemma units_smul_alg {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (u : ℤˣ) (a : A) : φ (u • a) = u • φ a := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Fundamental supercommutator relation in `EnvelopingSuperalgebra R ℒ`. -/
theorem envelopingι_supercommutator {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    envelopingι R ℒ x * envelopingι R ℒ y -
      koszulSign i j • (envelopingι R ℒ y * envelopingι R ℒ x) =
        envelopingι R ℒ (bracket ℒ x y) := by
  simp only [envelopingι_apply, ← map_mul]
  rw [← units_smul_alg R (envelopingMkAlgHom R ℒ), ← map_sub]
  exact RingQuot.mkAlgHom_rel R (EnvelopingSuperRel.bracket_rel hx hy)

/-- Variant of `envelopingι_supercommutator` written in terms of `supercommutator`. -/
theorem supercommutator_envelopingι {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    supercommutator i j (envelopingι R ℒ x) (envelopingι R ℒ y) =
      envelopingι R ℒ (bracket ℒ x y) :=
  envelopingι_supercommutator R ℒ hx hy

/-- `EnvelopingSuperalgebra R ℒ` is generated as an `R`-algebra by `Set.range (envelopingι R ℒ)`. -/
theorem adjoin_range_envelopingι : Algebra.adjoin R (Set.range (envelopingι R ℒ)) = ⊤ := by
  have hcomp : (⇑(envelopingι R ℒ) : L → EnvelopingSuperalgebra R ℒ) =
      ⇑(envelopingMkAlgHom R ℒ) ∘ ⇑(TensorAlgebra.ι R) := (rfl)
  rw [hcomp, Set.range_comp, ← AlgHom.map_adjoin, TensorAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr (envelopingMkAlgHom_surjective R ℒ)

/-- Induction principle on `EnvelopingSuperalgebra R ℒ`. -/
theorem enveloping_induction {p : EnvelopingSuperalgebra R ℒ → Prop}
    (algebraMap : ∀ r : R, p (Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) r))
    (ι : ∀ x : L, p (envelopingι R ℒ x)) (add : ∀ a b, p a → p b → p (a + b))
    (mul : ∀ a b, p a → p b → p (a * b)) (u : EnvelopingSuperalgebra R ℒ) : p u := by
  have hu : u ∈ Algebra.adjoin R (Set.range (envelopingι R ℒ)) := by
    rw [adjoin_range_envelopingι]; exact Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨x, rfl⟩ := h; exact ι x
  | algebraMap r => exact algebraMap r
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | mul _ _ _ _ ha hb => exact mul _ _ ha hb

/-- Algebra homomorphism extensionality on `EnvelopingSuperalgebra R ℒ`. -/
@[ext] theorem enveloping_hom_ext {B : Type*} [Semiring B] [Algebra R B]
    {g₁ g₂ : EnvelopingSuperalgebra R ℒ →ₐ[R] B}
    (h : g₁.toLinearMap.comp (envelopingι R ℒ) = g₂.toLinearMap.comp (envelopingι R ℒ)) :
    g₁ = g₂ := by
  apply AlgHom.ext; intro u
  induction u using enveloping_induction R ℒ with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι x => exact LinearMap.congr_fun h x
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ ha hb => simp only [map_mul, ha, hb]

/-- Ungraded universal property of `EnvelopingSuperalgebra R ℒ`: any `R`-linear map `f : L →ₗ[R] A`
into an `R`-algebra `A` sending homogeneous `[x, y]` to `supercommutator i j (f x) (f y)` lifts to
an `R`-algebra homomorphism `EnvelopingSuperalgebra R ℒ →ₐ[R] A`. -/
def envelopingLiftAlgHom {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    EnvelopingSuperalgebra R ℒ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, fun _ _ hab ↦ by
    rcases hab with ⟨hx, hy⟩
    simp only [map_sub, map_mul, units_smul_alg R (TensorAlgebra.lift R f),
      TensorAlgebra.lift_ι_apply]; exact hbr hx hy⟩

/-- Evaluation of `envelopingLiftAlgHom` on `envelopingι R ℒ x`. -/
@[simp, grind =] theorem envelopingLiftAlgHom_ι {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) (x : L) :
    envelopingLiftAlgHom R ℒ f hbr (envelopingι R ℒ x) = f x := by
  change RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, _⟩
    (RingQuot.mkAlgHom R (EnvelopingSuperRel R ℒ) (TensorAlgebra.ι R x)) = f x
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

/-- Canonical `ZMod 2`-grading on `EnvelopingSuperalgebra R ℒ`, spanned by words in homogeneous
generators of total parity `i`. -/
def envelopingSuperGrading (i : ZMod 2) : Submodule R (EnvelopingSuperalgebra R ℒ) :=
  Submodule.span R {a | ∃ l : List (Σ j : ZMod 2, ↥(ℒ j)),
    (l.map Sigma.fst).sum = i ∧ (l.map fun x ↦ envelopingι R ℒ (x.2 : L)).prod = a}

theorem envelopingSuperGrading_def (i : ZMod 2) :
    envelopingSuperGrading R ℒ i = Submodule.span R {a | ∃ l : List (Σ j : ZMod 2, ↥(ℒ j)),
      (l.map Sigma.fst).sum = i ∧ (l.map fun x ↦ envelopingι R ℒ (x.2 : L)).prod = a} := (rfl)

/-- The canonical inclusion maps `ℒ i` into `envelopingSuperGrading R ℒ i`. -/
theorem envelopingι_mem {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    envelopingι R ℒ x ∈ envelopingSuperGrading R ℒ i :=
  Submodule.subset_span ⟨[⟨i, x, hx⟩], by simp, by simp⟩

private lemma envelopingSuperGrading_one_mem :
    (1 : EnvelopingSuperalgebra R ℒ) ∈ envelopingSuperGrading R ℒ 0 :=
  Submodule.subset_span ⟨[], by simp, by simp⟩

private lemma envelopingSuperGrading_mul_mem :
    ∀ ⦃i j : ZMod 2⦄ {a b : EnvelopingSuperalgebra R ℒ},
      a ∈ envelopingSuperGrading R ℒ i → b ∈ envelopingSuperGrading R ℒ j →
        a * b ∈ envelopingSuperGrading R ℒ (i + j) := fun i j _ _ ha hb ↦
  (by
    rw [envelopingSuperGrading_def, envelopingSuperGrading_def, Submodule.span_mul_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨l ++ t, by simp [hl, ht], by simp⟩ :
      envelopingSuperGrading R ℒ i * envelopingSuperGrading R ℒ j ≤
        envelopingSuperGrading R ℒ (i + j))
    (Submodule.mul_mem_mul ha hb)

section GradingConstruction

private local instance instGradedMonoidEnvelopingSuperGrading :
    SetLike.GradedMonoid (envelopingSuperGrading R ℒ) where
  one_mem := envelopingSuperGrading_one_mem R ℒ
  mul_mem := envelopingSuperGrading_mul_mem R ℒ

private noncomputable def gradedιLinear :
    L →ₗ[R] ⨁ i : ZMod 2, envelopingSuperGrading R ℒ i :=
  (DirectSum.lmap fun i ↦ ((envelopingι R ℒ).comp (ℒ i).subtype).codRestrict _
    fun x ↦ envelopingι_mem R ℒ x.2).comp (DirectSum.decomposeLinearEquiv ℒ).toLinearMap

private lemma gradedιLinear_apply {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    gradedιLinear R ℒ x = DirectSum.of (fun j : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ j)) i
      ⟨envelopingι R ℒ x, envelopingι_mem R ℒ hx⟩ := by
  simp only [gradedιLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℒ hx, DirectSum.lmap_of]; rfl

private noncomputable def envelopingDecomposeAlgHom :
    EnvelopingSuperalgebra R ℒ →ₐ[R] ⨁ i : ZMod 2, envelopingSuperGrading R ℒ i :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (gradedιLinear R ℒ), fun _ _ hab ↦ by
    rcases hab with ⟨hx, hy⟩
    rename_i i j x y
    have h1 : TensorAlgebra.lift R (gradedιLinear R ℒ)
        (koszulSign i j • (TensorAlgebra.ι R y * TensorAlgebra.ι R x)) =
        koszulSign i j • (gradedιLinear R ℒ y * gradedιLinear R ℒ x) := by
      rcases Int.units_eq_one_or (koszulSign i j) with hu | hu <;>
        simp [hu, map_mul, TensorAlgebra.lift_ι_apply]
    rw [map_sub, h1, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
      TensorAlgebra.lift_ι_apply]
    have hxy : gradedιLinear R ℒ x * gradedιLinear R ℒ y =
        DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j)
          ⟨envelopingι R ℒ x * envelopingι R ℒ y,
            SetLike.mul_mem_graded (envelopingι_mem R ℒ hx) (envelopingι_mem R ℒ hy)⟩ := by
      rw [gradedιLinear_apply R ℒ hx, gradedιLinear_apply R ℒ hy, DirectSum.of_mul_of]; rfl
    have hyx : gradedιLinear R ℒ y * gradedιLinear R ℒ x =
        DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j)
          ⟨envelopingι R ℒ y * envelopingι R ℒ x,
            add_comm j i ▸ SetLike.mul_mem_graded (envelopingι_mem R ℒ hy)
              (envelopingι_mem R ℒ hx)⟩ := by
      rw [gradedιLinear_apply R ℒ hy, gradedιLinear_apply R ℒ hx, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm j i) rfl)
    rw [hxy, hyx, gradedιLinear_apply R ℒ (bracket_mem_grading hx hy)]
    rcases Int.units_eq_one_or (koszulSign i j) with hu | hu
    · rw [hu, one_smul, ← map_sub]
      refine congrArg
        (DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j))
        (Subtype.ext ?_)
      simpa [hu] using envelopingι_supercommutator R ℒ hx hy
    · rw [hu, Units.neg_smul, one_smul, sub_neg_eq_add, ← map_add]
      refine congrArg
        (DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j))
        (Subtype.ext ?_)
      simpa [hu] using envelopingι_supercommutator R ℒ hx hy⟩

private lemma envelopingDecomposeAlgHom_ι (x : L) :
    envelopingDecomposeAlgHom R ℒ (envelopingι R ℒ x) = gradedιLinear R ℒ x := by
  change RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (gradedιLinear R ℒ), _⟩
    (RingQuot.mkAlgHom R (EnvelopingSuperRel R ℒ) (TensorAlgebra.ι R x)) = gradedιLinear R ℒ x
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

private theorem isInternalEnvelopingSuperGrading :
    DirectSum.IsInternal (envelopingSuperGrading R ℒ) := by
  refine (GradedAlgebra.ofAlgHom (envelopingSuperGrading R ℒ) (envelopingDecomposeAlgHom R ℒ) ?_
    ?_).toDecomposition.isInternal
  · refine enveloping_hom_ext R ℒ (linearMap_ext_of_mem ℒ fun i x hx ↦ ?_)
    change DirectSum.coeAlgHom (envelopingSuperGrading R ℒ)
      (envelopingDecomposeAlgHom R ℒ (envelopingι R ℒ x)) = envelopingι R ℒ x
    rw [envelopingDecomposeAlgHom_ι, gradedιLinear_apply R ℒ hx, DirectSum.coeAlgHom_of]
  · intro i ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      have hprod : ∀ t : List (Σ j : ZMod 2, ↥(ℒ j)),
          envelopingDecomposeAlgHom R ℒ (t.map fun z ↦ envelopingι R ℒ (z.2 : L)).prod =
            DirectSum.of (fun j : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ j))
              (t.map Sigma.fst).sum
              ⟨(t.map fun z ↦ envelopingι R ℒ (z.2 : L)).prod,
                Submodule.subset_span ⟨t, rfl, rfl⟩⟩ := fun t ↦ by
        induction t with
        | nil => simp [DirectSum.one_def]; rfl
        | cons z t ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, envelopingDecomposeAlgHom_ι,
            gradedιLinear_apply R ℒ z.2.2, ih, DirectSum.of_mul_of]; rfl
      exact hl ▸ hprod l
    | zero => rw [map_zero]; exact (map_zero (DirectSum.of _ i)).symm
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, ← map_add]; rfl
    | smul _ _ _ ha => rw [map_smul, ha, ← DirectSum.of_smul]; rfl

end GradingConstruction

/-- Internal `GradedAlgebra` structure on `EnvelopingSuperalgebra R ℒ`. -/
@[instance_reducible] noncomputable def mkGradedAlgebraEnvelopingSuperGrading :
    GradedAlgebra (envelopingSuperGrading R ℒ) where
  __ := (isInternalEnvelopingSuperGrading R ℒ).chooseDecomposition
  one_mem := envelopingSuperGrading_one_mem R ℒ
  mul_mem := envelopingSuperGrading_mul_mem R ℒ

/-- The universal enveloping superalgebra is an internally `ZMod 2`-graded `R`-algebra. -/
noncomputable instance instGradedAlgebraEnvelopingSuperGrading :
    GradedAlgebra (envelopingSuperGrading R ℒ) :=
  mkGradedAlgebraEnvelopingSuperGrading R ℒ

section UniversalProperty

variable {A : Type*} [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- Universal property of `EnvelopingSuperalgebra R ℒ`: any parity-preserving `R`-linear map
`f : L →ₗ[R] A` into a `ZMod 2`-graded `R`-algebra `(A, 𝒜)` sending `[x, y]` to
`supercommutator i j (f x) (f y)` lifts uniquely to `envelopingSuperGrading R ℒ →ₐᵍ[R] 𝒜`. -/
def envelopingLift (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    envelopingSuperGrading R ℒ →ₐᵍ[R] 𝒜 where
  toAlgHom := envelopingLiftAlgHom R ℒ f hbr
  map_mem := fun {i u} hu ↦ by
    rw [envelopingSuperGrading_def] at hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      have hlist : ∀ t : List (Σ j : ZMod 2, ↥(ℒ j)),
          envelopingLiftAlgHom R ℒ f hbr (t.map fun z ↦ envelopingι R ℒ (z.2 : L)).prod ∈
            𝒜 (t.map Sigma.fst).sum := fun t ↦ by
        induction t with
        | nil => simpa using SetLike.one_mem_graded 𝒜
        | cons z t ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, envelopingLiftAlgHom_ι]
          exact SetLike.mul_mem_graded (hdeg z.2.2) ih
      exact hl ▸ hlist l
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r _ _ ha =>
      change envelopingLiftAlgHom R ℒ f hbr (r • _) ∈ 𝒜 i
      rw [map_smul]; exact Submodule.smul_mem _ r ha

@[simp, grind =] theorem envelopingLift_ι (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) (x : L) :
    envelopingLift R ℒ 𝒜 f hdeg hbr (envelopingι R ℒ x) = f x :=
  envelopingLiftAlgHom_ι R ℒ f hbr x

/-- Uniqueness of `envelopingLift` as an `R`-algebra homomorphism. -/
theorem envelopingLift_toAlgHom_unique (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y))
    (g : EnvelopingSuperalgebra R ℒ →ₐ[R] A) (hg : g.toLinearMap.comp (envelopingι R ℒ) = f) :
    g = (envelopingLift R ℒ 𝒜 f hdeg hbr : EnvelopingSuperalgebra R ℒ →ₐ[R] A) :=
  enveloping_hom_ext R ℒ (LinearMap.ext fun x ↦ by
    change g (envelopingι R ℒ x) = envelopingLift R ℒ 𝒜 f hdeg hbr (envelopingι R ℒ x)
    rw [envelopingLift_ι]; exact LinearMap.congr_fun hg x)

/-- Uniqueness of `envelopingLift` as a graded `R`-algebra homomorphism. -/
theorem envelopingLift_unique (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y))
    (g : envelopingSuperGrading R ℒ →ₐᵍ[R] 𝒜)
    (hg : (g : EnvelopingSuperalgebra R ℒ →ₐ[R] A).toLinearMap.comp (envelopingι R ℒ) = f) :
    g = envelopingLift R ℒ 𝒜 f hdeg hbr :=
  GradedAlgHom.coe_toAlgHom_injective (envelopingLift_toAlgHom_unique R ℒ 𝒜 f hdeg hbr g hg)

end UniversalProperty

section Functoriality

variable {M : Type*} [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]

/-- Functoriality of `EnvelopingSuperalgebra` on parity-preserving Lie superalgebra morphisms. -/
noncomputable def envelopingMap (φ : L →ₗ[R] M)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → φ x ∈ ℳ i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → φ (bracket ℒ x y) = bracket ℳ (φ x) (φ y)) :
    envelopingSuperGrading R ℒ →ₐᵍ[R] envelopingSuperGrading R ℳ :=
  envelopingLift R ℒ (envelopingSuperGrading R ℳ) ((envelopingι R ℳ).comp φ)
    (fun _ _ hx ↦ envelopingι_mem R ℳ (hdeg hx)) fun _ _ _ _ hx hy ↦ by
      simp only [LinearMap.comp_apply]
      rw [supercommutator_envelopingι R ℳ (hdeg hx) (hdeg hy), hbr hx hy]

@[simp, grind =] theorem envelopingMap_ι (φ : L →ₗ[R] M)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → φ x ∈ ℳ i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → φ (bracket ℒ x y) = bracket ℳ (φ x) (φ y)) (x : L) :
    envelopingMap R ℒ ℳ φ hdeg hbr (envelopingι R ℒ x) = envelopingι R ℳ (φ x) :=
  envelopingLift_ι R ℒ (envelopingSuperGrading R ℳ) _ _ _ x

end Functoriality

end EnvelopingDef


section SubalgebraSpan

variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The `R`-subalgebra of `EnvelopingSuperalgebra R ℒ` generated by `envelopingι R ℒ '' N`. -/
def envelopingSubalgebra (N : Submodule R L) : Subalgebra R (EnvelopingSuperalgebra R ℒ) :=
  Algebra.adjoin R (envelopingι R ℒ '' (N : Set L))

theorem envelopingSubalgebra_def (N : Submodule R L) :
    envelopingSubalgebra R ℒ N = Algebra.adjoin R (envelopingι R ℒ '' (N : Set L)) := (rfl)

theorem envelopingι_mem_envelopingSubalgebra {N : Submodule R L} {x : L} (hx : x ∈ N) :
    envelopingι R ℒ x ∈ envelopingSubalgebra R ℒ N := Algebra.subset_adjoin ⟨x, hx, rfl⟩

@[simp, grind =] theorem envelopingSubalgebra_le_iff {N : Submodule R L}
    {S : Subalgebra R (EnvelopingSuperalgebra R ℒ)} :
    envelopingSubalgebra R ℒ N ≤ S ↔ ∀ x ∈ N, envelopingι R ℒ x ∈ S := by
  rw [envelopingSubalgebra_def, Algebra.adjoin_le_iff]
  exact ⟨fun h x hx ↦ h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx⟩

/-- Left ideal of `EnvelopingSuperalgebra R ℒ` generated by `envelopingι R ℒ x - algebraMap (χ x)`
for `x : ↥B`. -/
def inducedCharacterLeftIdeal (B : Submodule R L) (χ : ↥B →ₗ[R] R) :
    Submodule (EnvelopingSuperalgebra R ℒ) (EnvelopingSuperalgebra R ℒ) :=
  Submodule.span (EnvelopingSuperalgebra R ℒ)
    (Set.range fun x : ↥B ↦
      envelopingι R ℒ (x : L) - Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) (χ x))

theorem inducedCharacterLeftIdeal_def (B : Submodule R L) (χ : ↥B →ₗ[R] R) :
    inducedCharacterLeftIdeal R ℒ B χ = Submodule.span (EnvelopingSuperalgebra R ℒ)
      (Set.range fun x : ↥B ↦
        envelopingι R ℒ (x : L) - Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) (χ x)) := (rfl)

theorem envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal (B : Submodule R L)
    (χ : ↥B →ₗ[R] R) (x : ↥B) :
    envelopingι R ℒ (x : L) - Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) (χ x) ∈
      inducedCharacterLeftIdeal R ℒ B χ := Submodule.subset_span ⟨x, rfl⟩

/-- When `B` is graded and `χ` vanishes on `B ⊓ ℒ 1`, `inducedCharacterLeftIdeal R ℒ B χ` is a
`ZMod 2`-graded `R`-submodule of `EnvelopingSuperalgebra R ℒ`. -/
theorem isGradedSubmodule_inducedCharacterLeftIdeal {B : Submodule R L}
    (hB : IsGradedSubmodule ℒ B) (χ : ↥B →ₗ[R] R) (hχ1 : ∀ x : ↥B, (x : L) ∈ ℒ 1 → χ x = 0) :
    IsGradedSubmodule (envelopingSuperGrading R ℒ)
      ((inducedCharacterLeftIdeal R ℒ B χ).restrictScalars R) := by
  intro i u hu
  change proj (envelopingSuperGrading R ℒ) i u ∈ inducedCharacterLeftIdeal R ℒ B χ
  have hgen : ∀ x : ↥B, ∀ q : ZMod 2, proj (envelopingSuperGrading R ℒ) q
      (envelopingι R ℒ (x : L) - Algebra.algebraMap R _ (χ x)) ∈
        inducedCharacterLeftIdeal R ℒ B χ := fun x q ↦ by
    let x₀ : ↥B := ⟨proj ℒ 0 (x : L), hB 0 x x.2⟩
    let x₁ : ↥B := ⟨proj ℒ 1 (x : L), hB 1 x x.2⟩
    have hx_sum : x = x₀ + x₁ := Subtype.ext (proj_zero_add_proj_one ℒ (x : L)).symm
    have hχ_eq : χ x = χ x₀ := by
      rw [hx_sum, map_add, hχ1 x₁ (proj_mem ℒ 1 (x : L)), add_zero]
    have hrel_split : envelopingι R ℒ (x : L) - Algebra.algebraMap R _ (χ x) =
        (envelopingι R ℒ (x₀ : L) - Algebra.algebraMap R _ (χ x₀)) + envelopingι R ℒ (x₁ : L) := by
      rw [hχ_eq, show (x : L) = (x₀ : L) + (x₁ : L) from congrArg Subtype.val hx_sum, map_add]; abel
    have heven : envelopingι R ℒ (x₀ : L) - Algebra.algebraMap R _ (χ x₀) ∈
        envelopingSuperGrading R ℒ 0 :=
      sub_mem (envelopingι_mem R ℒ (proj_mem ℒ 0 (x : L)))
        (by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _))
    have hodd : envelopingι R ℒ (x₁ : L) ∈ envelopingSuperGrading R ℒ 1 :=
      envelopingι_mem R ℒ (proj_mem ℒ 1 (x : L))
    rw [hrel_split, map_add]
    rcases eq_zero_or_eq_one q with rfl | rfl
    · rw [proj_of_mem_same _ heven, proj_of_mem_ne _ hodd (by decide), add_zero]
      exact envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal R ℒ B χ x₀
    · rw [proj_of_mem_ne _ heven (by decide), proj_of_mem_same _ hodd, zero_add]
      have hm := envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal R ℒ B χ x₁
      rwa [hχ1 x₁ (proj_mem ℒ 1 (x : L)), map_zero, sub_zero] at hm
  have hmul : ∀ a s : EnvelopingSuperalgebra R ℒ,
      (∀ q, proj (envelopingSuperGrading R ℒ) q s ∈ inducedCharacterLeftIdeal R ℒ B χ) →
      ∀ q, proj (envelopingSuperGrading R ℒ) q (a * s) ∈ inducedCharacterLeftIdeal R ℒ B χ := by
    intro a s hs q
    rw [← proj_zero_add_proj_one (envelopingSuperGrading R ℒ) a,
      ← proj_zero_add_proj_one (envelopingSuperGrading R ℒ) s]
    simp only [add_mul, mul_add, map_add]
    have hcell : ∀ p₁ p₂ : ZMod 2, proj (envelopingSuperGrading R ℒ) q
        (proj (envelopingSuperGrading R ℒ) p₁ a * proj (envelopingSuperGrading R ℒ) p₂ s) ∈
        inducedCharacterLeftIdeal R ℒ B χ := fun p₁ p₂ ↦ by
      have hm := SetLike.mul_mem_graded (proj_mem (envelopingSuperGrading R ℒ) p₁ a)
        (proj_mem (envelopingSuperGrading R ℒ) p₂ s)
      by_cases hpq : p₁ + p₂ = q
      · rw [proj_of_mem_same _ (hpq ▸ hm)]
        exact Submodule.smul_mem _ (proj (envelopingSuperGrading R ℒ) p₁ a) (hs p₂)
      · rw [proj_of_mem_ne _ hm hpq]; exact zero_mem _
    exact add_mem (add_mem (hcell 0 0) (hcell 1 0)) (add_mem (hcell 0 1) (hcell 1 1))
  have hall : ∀ q, proj (envelopingSuperGrading R ℒ) q u ∈ inducedCharacterLeftIdeal R ℒ B χ := by
    induction hu using Submodule.span_induction with
    | mem _ hy => obtain ⟨x, rfl⟩ := hy; exact hgen x
    | zero => intro q; rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => intro q; rw [map_add]; exact add_mem (ha q) (hb q)
    | smul a s _ hs => exact hmul a s hs
  exact hall i

end SubalgebraSpan

end LieSuperalgebra
