module

public import PaperLib.RingTheory.Localization.DenseIdeal
public import PaperLib.Topology.Separation.PSpace

import Mathlib.Data.Int.Cast.Field
import Mathlib.RingTheory.Ideal.Operations

/-!
# Utumi Complete Ring of Quotients

This module constructs Utumi's complete ring of quotients $Q(A)$ for any commutative ring $A$ from
dense ideals (`Ideal.IsDenseIdeal`) and dense homomorphisms (`CommRing.DenseHom`), and establishes
its fundamental ring-theoretic and extension-theoretic properties:

1. **Construction and ring structure (`CommRing.CompleteQuotient`)**:
   equivalence classes of dense homomorphisms $(I, f)$ modulo agreement on intersections form a
   commutative ring `CompleteQuotient A` equipped with a canonical `Algebra A (CompleteQuotient A)`
   structure (`CompleteQuotient.instCommRing`, `CompleteQuotient.instAlgebra`) and the evaluation
   identity `a • [p] = [f(a)]` for $a \in I$ (`CompleteQuotient.algebraMap_mul_mk_eq`).
2. **Rational extension, regularity, and Baer property**:
   - $A \hookrightarrow Q(A)$ is always a rational extension (`CompleteQuotient.isRationalExt`);
   - when $A$ is reduced, $Q(A)$ is reduced (`CompleteQuotient.instIsReduced`), von Neumann regular
     (`CompleteQuotient.isVonNeumannRegular`), and a Baer ring (`CompleteQuotient.instIsBaer`);
   - any $A$-ring homomorphism $Q(A) \to+* B$ into a reduced rational extension $B$ of $A$ is
     surjective (`CompleteQuotient.surjective_of_isRationalExt`), and any ring homomorphism out of
     $Q(A)$ that is injective on $A$ is injective on $Q(A)$
     (`CompleteQuotient.injective_of_comp_algebraMap_injective`).
3. **Rational completeness (`CommRing.IsRationallyComplete`)**:
   a reduced commutative ring $B$ is *rationally complete* if $B \to Q(B)$ is surjective
   (`IsRationallyComplete.equivCompleteQuotient`), and $Q(A)$ is always rationally complete
   (`CompleteQuotient.instIsRationallyComplete`).
4. **Total quotient ring embedding and concrete witnesses**:
   the canonical $A$-algebra embedding $T(A) = \mathrm{FractionRing}\; A \hookrightarrow Q(A)$
   (`CommRing.fractionRingToCompleteQuotient`, `CommRing.fractionRingToCompleteQuotient_injective`),
   its bijectivity for integral domains (`CommRing.fractionRingEquivCompleteQuotient`),
   rational completeness of every field (`CommRing.isRationallyComplete_of_field`),
   the isomorphism $Q(\mathbb{Z}) \simeq+* \mathbb{Q}$ (`CommRing.completeQuotientIntEquivRat`),
   the non-domain witness $\mathbb{Q} \times \mathbb{Q}$ (`CommRing.isRationallyComplete_prod_rat`),
   and the negative witness $\neg \mathrm{IsRationallyComplete}(\mathbb{Z})$
   (`CommRing.not_isRationallyComplete_int`).

## Main declarations

- `CommRing.CompleteQuotient`, `CommRing.CompleteQuotient.mk`,
  `CommRing.CompleteQuotient.instCommRing`, `CommRing.CompleteQuotient.instAlgebra`,
  `CommRing.CompleteQuotient.algebraMap_mul_mk_eq`
- `CommRing.CompleteQuotient.isRationalExt`, `CommRing.CompleteQuotient.instIsReduced`,
  `CommRing.CompleteQuotient.isVonNeumannRegular`, `CommRing.CompleteQuotient.instIsBaer`,
  `CommRing.CompleteQuotient.surjective_of_isRationalExt`,
  `CommRing.CompleteQuotient.injective_of_comp_algebraMap_injective`
- `CommRing.IsRationallyComplete`, `CommRing.isRationallyComplete_iff`,
  `CommRing.IsRationallyComplete.equivCompleteQuotient`,
  `CommRing.CompleteQuotient.instIsRationallyComplete`
- `CommRing.fractionRingToCompleteQuotient`, `CommRing.fractionRingToCompleteQuotient_injective`,
  `CommRing.fractionRingEquivCompleteQuotient`
- `CommRing.isRationallyComplete_of_field`, `CommRing.isRationallyComplete_rat`,
  `CommRing.completeQuotientIntEquivRat`, `CommRing.isRationallyComplete_prod_rat`,
  `CommRing.not_isRationallyComplete_int`
-/

@[expose] public section

namespace CommRing

section CompleteQuotientConstruction

variable {A : Type*} [CommRing A]

private lemma linearMap_apply_mul_left (I : Ideal A) (f : I →ₗ[A] A) (c : A) {x : A}
    (hx : x ∈ I) (hcx : c * x ∈ I) : f ⟨c * x, hcx⟩ = c * f ⟨x, hx⟩ := by
  have h1 : (⟨c * x, hcx⟩ : I) = c • ⟨x, hx⟩ := rfl
  rw [h1, map_smul, smul_eq_mul]

variable (A) in
/-- The **Utumi complete ring of quotients** $Q(A)$ of a commutative ring $A$, realized
canonically as equivalence classes of $A$-module homomorphisms from dense ideals of $A$ to $A$. -/
def CompleteQuotient : Type _ :=
  Quotient (denseHomSetoid A)

namespace CompleteQuotient

/-- Canonical quotient map `DenseHom A → CompleteQuotient A`. -/
def mk (p : DenseHom A) : CompleteQuotient A :=
  Quotient.mk (denseHomSetoid A) p

/-- Definitional expansion of `CompleteQuotient.mk`. -/
theorem mk_def (p : DenseHom A) : mk p = Quotient.mk (denseHomSetoid A) p :=
  rfl

/-- Equivalence characterization of equality in `CompleteQuotient A`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {p q : DenseHom A} :
    mk p = mk q ↔ denseHomRel p q :=
  Quotient.eq (r := denseHomSetoid A)

/-- Commutativity of composition for dense $A$-module homomorphisms in `CompleteQuotient A`. -/
theorem mk_mul_comm (p q : DenseHom A) :
    mk (DenseHom.mul p q) = mk (DenseHom.mul q p) := by
  apply Quotient.sound
  change denseHomRel (DenseHom.mul p q) (DenseHom.mul q p)
  rw [denseHomRel_iff_exists_dense]
  let K : Ideal A := densePreimage q p.ideal ⊓ densePreimage p q.ideal
  have hK : Ideal.IsDenseIdeal K :=
    (isDenseIdeal_densePreimage q p.isDense).inf (isDenseIdeal_densePreimage p q.isDense)
  have hKpq : K * K ≤ (DenseHom.mul p q).ideal := by
    intro z hz
    change z ∈ densePreimage q p.ideal
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro x _ y hy
      have hyK : y ∈ densePreimage q p.ideal := hy.1
      refine ⟨q.ideal.smul_mem x hyK.1, ?_⟩
      have hsub : (⟨x • y, q.ideal.smul_mem x hyK.1⟩ : q.ideal) = x • ⟨y, hyK.1⟩ := rfl
      rw [hsub, map_smul, smul_eq_mul]
      exact p.ideal.mul_mem_left x hyK.2
    · intro u v hu hv
      exact (densePreimage q p.ideal).add_mem hu hv
  have hKqp : K * K ≤ (DenseHom.mul q p).ideal := by
    intro z hz
    change z ∈ densePreimage p q.ideal
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro x _ y hy
      have hyK : y ∈ densePreimage p q.ideal := hy.2
      refine ⟨p.ideal.smul_mem x hyK.1, ?_⟩
      have hsub : (⟨x • y, p.ideal.smul_mem x hyK.1⟩ : p.ideal) = x • ⟨y, hyK.1⟩ := rfl
      rw [hsub, map_smul, smul_eq_mul]
      exact q.ideal.mul_mem_left x hyK.2
    · intro u v hu hv
      exact (densePreimage p q.ideal).add_mem hu hv
  refine ⟨K * K, hK.mul hK, hKpq, hKqp, fun z hz ↦ ?_⟩
  let L₁ : (K * K : Ideal A) →ₗ[A] A :=
    (DenseHom.mul p q).toLinearMap.comp (Submodule.inclusion hKpq)
  let L₂ : (K * K : Ideal A) →ₗ[A] A :=
    (DenseHom.mul q p).toLinearMap.comp (Submodule.inclusion hKqp)
  suffices hex : ∃ hw : z ∈ K * K, L₁ ⟨z, hw⟩ = L₂ ⟨z, hw⟩ by
    obtain ⟨_, h⟩ := hex; exact h
  refine Submodule.smul_induction_on (p := fun w ↦ ∃ hw : w ∈ K * K, L₁ ⟨w, hw⟩ = L₂ ⟨w, hw⟩)
    hz ?_ ?_
  · intro x hx y hy
    have hxy : x • y ∈ K * K := Ideal.mul_mem_mul hx hy
    refine ⟨hxy, ?_⟩
    change p.toLinearMap ⟨q.toLinearMap ⟨x • y, _⟩, _⟩ =
      q.toLinearMap ⟨p.toLinearMap ⟨x • y, _⟩, _⟩
    have hx2 : x ∈ q.ideal := hx.1.1
    have hy1 : y ∈ p.ideal := hy.2.1
    have hy2 : y ∈ q.ideal := hy.1.1
    have hq_xy' : q.toLinearMap ⟨x • y, q.ideal.smul_mem x hy2⟩ =
        y * q.toLinearMap ⟨x, hx2⟩ := by
      have hsub : (⟨x • y, q.ideal.smul_mem x hy2⟩ : q.ideal) = y • ⟨x, hx2⟩ := by
        apply Subtype.ext; change x * y = y * x; ring
      rw [hsub, map_smul, smul_eq_mul]
    have hp_qxy' : p.toLinearMap ⟨q.toLinearMap ⟨x • y, q.ideal.smul_mem x hy2⟩,
        (hKpq hxy).2⟩ = q.toLinearMap ⟨x, hx2⟩ * p.toLinearMap ⟨y, hy1⟩ := by
      have hxmy : q.toLinearMap ⟨x • y, q.ideal.smul_mem x hy2⟩ =
          q.toLinearMap ⟨x, hx2⟩ * y := by rw [hq_xy', mul_comm]
      have h1 : (⟨q.toLinearMap ⟨x • y, q.ideal.smul_mem x hy2⟩, (hKpq hxy).2⟩ : p.ideal) =
          q.toLinearMap ⟨x, hx2⟩ • ⟨y, hy1⟩ := by
        apply Subtype.ext; exact hxmy
      rw [h1, map_smul, smul_eq_mul]
    have hp_xy : p.toLinearMap ⟨x • y, p.ideal.smul_mem x hy1⟩ =
        x * p.toLinearMap ⟨y, hy1⟩ := by
      have hsub : (⟨x • y, p.ideal.smul_mem x hy1⟩ : p.ideal) = x • ⟨y, hy1⟩ := rfl
      rw [hsub, map_smul, smul_eq_mul]
    have hq_pxy : q.toLinearMap ⟨p.toLinearMap ⟨x • y, p.ideal.smul_mem x hy1⟩,
        (hKqp hxy).2⟩ = p.toLinearMap ⟨y, hy1⟩ * q.toLinearMap ⟨x, hx2⟩ := by
      have hxmy : p.toLinearMap ⟨x • y, p.ideal.smul_mem x hy1⟩ =
          p.toLinearMap ⟨y, hy1⟩ * x := by rw [hp_xy, mul_comm]
      have h1 : (⟨p.toLinearMap ⟨x • y, p.ideal.smul_mem x hy1⟩, (hKqp hxy).2⟩ : q.ideal) =
          p.toLinearMap ⟨y, hy1⟩ • ⟨x, hx2⟩ := by
        apply Subtype.ext; exact hxmy
      rw [h1, map_smul, smul_eq_mul]
    calc p.toLinearMap ⟨q.toLinearMap ⟨x • y, q.ideal.smul_mem x hy2⟩, (hKpq hxy).2⟩
        = q.toLinearMap ⟨x, hx2⟩ * p.toLinearMap ⟨y, hy1⟩ := hp_qxy'
      _ = p.toLinearMap ⟨y, hy1⟩ * q.toLinearMap ⟨x, hx2⟩ := mul_comm _ _
      _ = q.toLinearMap ⟨p.toLinearMap ⟨x • y, p.ideal.smul_mem x hy1⟩, (hKqp hxy).2⟩ :=
            hq_pxy.symm
  · rintro u v ⟨hu, ihu⟩ ⟨hv, ihv⟩
    refine ⟨(K * K).add_mem hu hv, ?_⟩
    have hadd : (⟨u + v, (K * K).add_mem hu hv⟩ : (K * K : Ideal A)) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, map_add, map_add, ihu, ihv]

/-- Zero element of `CompleteQuotient A`. -/
def zero : CompleteQuotient A :=
  mk (DenseHom.ofElem 0)

/-- Multiplicative identity of `CompleteQuotient A`. -/
def one : CompleteQuotient A :=
  mk (DenseHom.ofElem 1)

/-- Addition on `CompleteQuotient A`. -/
def add : CompleteQuotient A → CompleteQuotient A → CompleteQuotient A :=
  Quotient.map₂ DenseHom.add (fun {p₁ p₂} hp {q₁ q₂} hq ↦ by
    change denseHomRel (DenseHom.add p₁ q₁) (DenseHom.add p₂ q₂)
    intro x hx₁ hx₂
    change p₁.toLinearMap ⟨x, hx₁.1⟩ + q₁.toLinearMap ⟨x, hx₁.2⟩ =
        p₂.toLinearMap ⟨x, hx₂.1⟩ + q₂.toLinearMap ⟨x, hx₂.2⟩
    rw [hp x hx₁.1 hx₂.1, hq x hx₁.2 hx₂.2])

/-- Negation on `CompleteQuotient A`. -/
def neg : CompleteQuotient A → CompleteQuotient A :=
  Quotient.map DenseHom.neg (fun {p₁ p₂} hp ↦ by
    change denseHomRel (DenseHom.neg p₁) (DenseHom.neg p₂)
    intro x hx₁ hx₂
    change -p₁.toLinearMap ⟨x, hx₁⟩ = -p₂.toLinearMap ⟨x, hx₂⟩
    rw [hp x hx₁ hx₂])

/-- Subtraction on `CompleteQuotient A`. -/
def sub : CompleteQuotient A → CompleteQuotient A → CompleteQuotient A :=
  Quotient.map₂ DenseHom.sub (fun {p₁ p₂} hp {q₁ q₂} hq ↦ by
    change denseHomRel (DenseHom.sub p₁ q₁) (DenseHom.sub p₂ q₂)
    intro x hx₁ hx₂
    change p₁.toLinearMap ⟨x, hx₁.1⟩ - q₁.toLinearMap ⟨x, hx₁.2⟩ =
        p₂.toLinearMap ⟨x, hx₂.1⟩ - q₂.toLinearMap ⟨x, hx₂.2⟩
    rw [hp x hx₁.1 hx₂.1, hq x hx₁.2 hx₂.2])

/-- Multiplication on `CompleteQuotient A`. -/
def mul : CompleteQuotient A → CompleteQuotient A → CompleteQuotient A :=
  Quotient.map₂ DenseHom.mul (fun {p₁ p₂} hp {q₁ q₂} hq ↦ by
    change denseHomRel (DenseHom.mul p₁ q₁) (DenseHom.mul p₂ q₂)
    rw [denseHomRel_iff_exists_dense]
    let K : Ideal A := densePreimage q₁ p₁.ideal ⊓ densePreimage q₂ p₂.ideal
    have hK : Ideal.IsDenseIdeal K :=
      (isDenseIdeal_densePreimage q₁ p₁.isDense).inf (isDenseIdeal_densePreimage q₂ p₂.isDense)
    refine ⟨K, hK, inf_le_left, inf_le_right, fun x hx ↦ ?_⟩
    change p₁.toLinearMap ⟨q₁.toLinearMap ⟨x, hx.1.1⟩, hx.1.2⟩ =
      p₂.toLinearMap ⟨q₂.toLinearMap ⟨x, hx.2.1⟩, hx.2.2⟩
    have hqx : q₁.toLinearMap ⟨x, hx.1.1⟩ = q₂.toLinearMap ⟨x, hx.2.1⟩ :=
      hq x hx.1.1 hx.2.1
    have hqx2 : q₁.toLinearMap ⟨x, hx.1.1⟩ ∈ p₂.ideal := hqx ▸ hx.2.2
    calc p₁.toLinearMap ⟨q₁.toLinearMap ⟨x, hx.1.1⟩, hx.1.2⟩
        = p₂.toLinearMap ⟨q₁.toLinearMap ⟨x, hx.1.1⟩, hqx2⟩ :=
            hp (q₁.toLinearMap ⟨x, hx.1.1⟩) hx.1.2 hqx2
      _ = p₂.toLinearMap ⟨q₂.toLinearMap ⟨x, hx.2.1⟩, hx.2.2⟩ := by
            congr 1; apply Subtype.ext; exact hqx)

/-- The canonical commutative ring structure on Utumi's complete ring of quotients $Q(A)$. -/
instance instCommRing : CommRing (CompleteQuotient A) where
  add := add
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun p q r ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change (p.toLinearMap ⟨x, hx1.1.1⟩ + q.toLinearMap ⟨x, hx1.1.2⟩) +
        r.toLinearMap ⟨x, hx1.2⟩ =
      p.toLinearMap ⟨x, hx2.1⟩ +
        (q.toLinearMap ⟨x, hx2.2.1⟩ + r.toLinearMap ⟨x, hx2.2.2⟩)
    ring
  zero := zero
  zero_add a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change (0 : A) * x + p.toLinearMap ⟨x, hx1.2⟩ = p.toLinearMap ⟨x, hx2⟩
    rw [zero_mul, zero_add]
  add_zero a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨x, hx1.1⟩ + (0 : A) * x = p.toLinearMap ⟨x, hx2⟩
    rw [zero_mul, add_zero]
  neg := neg
  sub := sub
  sub_eq_add_neg a b := by
    refine Quotient.inductionOn₂ a b fun p q ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨x, hx1.1⟩ - q.toLinearMap ⟨x, hx1.2⟩ =
      p.toLinearMap ⟨x, hx2.1⟩ + (-q.toLinearMap ⟨x, hx2.2⟩)
    rw [sub_eq_add_neg]
  neg_add_cancel a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change (-p.toLinearMap ⟨x, hx1.1⟩) + p.toLinearMap ⟨x, hx1.2⟩ = 0 * x
    rw [neg_add_cancel, zero_mul]
  nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
  zsmul := @zsmulRec _ ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero⟩ ⟨add⟩)
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun p q ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨x, hx1.1⟩ + q.toLinearMap ⟨x, hx1.2⟩ =
      q.toLinearMap ⟨x, hx2.1⟩ + p.toLinearMap ⟨x, hx2.2⟩
    ring
  mul := mul
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun p q r ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨q.toLinearMap ⟨r.toLinearMap ⟨x, hx1.1⟩, hx1.2.1⟩, hx1.2.2⟩ =
      p.toLinearMap ⟨q.toLinearMap ⟨r.toLinearMap ⟨x, hx2.1.1⟩, hx2.1.2⟩, hx2.2⟩
    rfl
  one := one
  one_mul a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change (1 : A) * p.toLinearMap ⟨x, hx1.1⟩ = p.toLinearMap ⟨x, hx2⟩
    rw [one_mul]
  mul_one a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨(1 : A) * x, hx1.2⟩ = p.toLinearMap ⟨x, hx2⟩
    congr 1; apply Subtype.ext; exact one_mul x
  zero_mul a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change (0 : A) * p.toLinearMap ⟨x, hx1.1⟩ = (0 : A) * x
    rw [zero_mul, zero_mul]
  mul_zero a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨(0 : A) * x, hx1.2⟩ = (0 : A) * x
    have h0 : (⟨(0 : A) * x, hx1.2⟩ : p.ideal) = 0 := Subtype.ext (zero_mul x)
    rw [h0, map_zero, zero_mul]
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun p q r ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨q.toLinearMap ⟨x, hx1.1.1⟩ + r.toLinearMap ⟨x, hx1.1.2⟩, hx1.2⟩ =
      p.toLinearMap ⟨q.toLinearMap ⟨x, hx2.1.1⟩, hx2.1.2⟩ +
      p.toLinearMap ⟨r.toLinearMap ⟨x, hx2.2.1⟩, hx2.2.2⟩
    have hsub : (⟨q.toLinearMap ⟨x, hx1.1.1⟩ + r.toLinearMap ⟨x, hx1.1.2⟩, hx1.2⟩ : p.ideal) =
        ⟨q.toLinearMap ⟨x, hx2.1.1⟩, hx2.1.2⟩ + ⟨r.toLinearMap ⟨x, hx2.2.1⟩, hx2.2.2⟩ := rfl
    rw [hsub, map_add]
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun p q r ↦ ?_
    apply Quotient.sound
    intro x hx1 hx2
    change p.toLinearMap ⟨r.toLinearMap ⟨x, hx1.1⟩, hx1.2.1⟩ +
        q.toLinearMap ⟨r.toLinearMap ⟨x, hx1.1⟩, hx1.2.2⟩ =
      p.toLinearMap ⟨r.toLinearMap ⟨x, hx2.1.1⟩, hx2.1.2⟩ +
      q.toLinearMap ⟨r.toLinearMap ⟨x, hx2.2.1⟩, hx2.2.2⟩
    rfl
  mul_comm a b := Quotient.inductionOn₂ a b mk_mul_comm

variable (A) in
/-- The canonical ring homomorphism $A \to+* Q(A)$. -/
def algebraMapHom : A →+* CompleteQuotient A where
  toFun a := mk (DenseHom.ofElem a)
  map_one' := rfl
  map_mul' a b := by
    apply Quotient.sound
    intro x _ _
    change (a * b) * x = a * (b * x)
    ring
  map_zero' := rfl
  map_add' a b := by
    apply Quotient.sound
    intro x _ _
    change (a + b) * x = a * x + b * x
    ring

/-- The canonical $A$-algebra structure on $Q(A)$. -/
instance instAlgebra : Algebra A (CompleteQuotient A) :=
  (algebraMapHom A).toAlgebra

/-- Pointwise description of `algebraMap A (CompleteQuotient A)`. -/
theorem algebraMap_apply (a : A) :
    algebraMap A (CompleteQuotient A) a = mk (DenseHom.ofElem a) :=
  rfl

/-- Multiplication of `algebraMap A (CompleteQuotient A) a` with `mk p` for $a \in p.\mathrm{ideal}$
recovers `algebraMap A (CompleteQuotient A) (p.toLinearMap ⟨a, ha⟩)`. -/
theorem algebraMap_mul_mk_eq {p : DenseHom A} {a : A} (ha : a ∈ p.ideal) :
    algebraMap A (CompleteQuotient A) a * mk p =
      algebraMap A (CompleteQuotient A) (p.toLinearMap ⟨a, ha⟩) := by
  change mk (DenseHom.mul (DenseHom.ofElem a) p) = mk (DenseHom.ofElem (p.toLinearMap ⟨a, ha⟩))
  rw [mk_mul_comm]
  apply Quotient.sound
  intro x hx1 _
  change p.toLinearMap ⟨a * x, hx1.2⟩ = p.toLinearMap ⟨a, ha⟩ * x
  have h1 : (⟨a * x, hx1.2⟩ : p.ideal) = x • ⟨a, ha⟩ := by
    apply Subtype.ext; change a * x = x * a; ring
  rw [h1, map_smul, smul_eq_mul, mul_comm]

/-- Vanishing criterion in `CompleteQuotient A`: `mk p = 0` iff `p.toLinearMap` vanishes on
`p.ideal`. -/
theorem mk_eq_zero_iff (p : DenseHom A) :
    mk p = 0 ↔ ∀ x (hx : x ∈ p.ideal), p.toLinearMap ⟨x, hx⟩ = 0 := by
  change mk p = mk (DenseHom.ofElem 0) ↔ _
  rw [mk_eq_mk_iff]
  change (∀ x (hx₁ : x ∈ p.ideal) (_ : x ∈ (⊤ : Ideal A)),
      p.toLinearMap ⟨x, hx₁⟩ = (0 : A) * x) ↔ _
  simp [zero_mul]

/-- $A \hookrightarrow Q(A)$ is a rational extension (and in particular injective and essential). -/
theorem isRationalExt : PaperLib.Algebra.IsRationalExt A (CompleteQuotient A) where
  injective a₁ a₂ h := by
    have h0 : mk (DenseHom.ofElem (a₁ - a₂)) = 0 := by
      rw [← algebraMap_apply, map_sub, algebraMap_apply, algebraMap_apply]
      change algebraMap A (CompleteQuotient A) a₁ - algebraMap A (CompleteQuotient A) a₂ = 0
      rw [h, sub_self]
    rw [mk_eq_zero_iff] at h0
    have h1 := h0 1 Submodule.mem_top
    change (a₁ - a₂) * 1 = 0 at h1
    simpa [sub_eq_zero] using h1
  exists_mul_mem b₁ b₂ hb₂ := by
    obtain ⟨p, rfl⟩ : ∃ p : DenseHom A, mk p = b₁ := Quotient.exists_rep b₁
    obtain ⟨q, rfl⟩ : ∃ q : DenseHom A, mk q = b₂ := Quotient.exists_rep b₂
    have hq0 : ¬ ∀ x (hx : x ∈ q.ideal), q.toLinearMap ⟨x, hx⟩ = 0 := by
      intro h0
      exact hb₂ ((mk_eq_zero_iff q).mpr h0)
    push Not at hq0
    obtain ⟨x₀, hx₀q, hqx₀⟩ := hq0
    have hnot : ∃ y ∈ p.ideal, q.toLinearMap ⟨x₀, hx₀q⟩ * y ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hqx₀ (p.isDense _ hnot)
    obtain ⟨y, hy_p, hprod_ne⟩ := hnot
    let a : A := x₀ * y
    have ha_p : a ∈ p.ideal := p.ideal.mul_mem_left x₀ hy_p
    have ha_q : a ∈ q.ideal := q.ideal.mul_mem_right y hx₀q
    refine ⟨a, ⟨p.toLinearMap ⟨a, ha_p⟩, ?_⟩, ?_⟩
    · exact algebraMap_mul_mk_eq ha_p
    · rw [algebraMap_mul_mk_eq ha_q]
      intro h0
      have hmap0 : q.toLinearMap ⟨a, ha_q⟩ = 0 := by
        have h0' : mk (DenseHom.ofElem (q.toLinearMap ⟨a, ha_q⟩)) = 0 := h0
        rw [mk_eq_zero_iff] at h0'
        have h1 := h0' 1 Submodule.mem_top
        change q.toLinearMap ⟨a, ha_q⟩ * 1 = 0 at h1
        simpa using h1
      have ha_eq : q.toLinearMap ⟨a, ha_q⟩ = y * q.toLinearMap ⟨x₀, hx₀q⟩ := by
        have hsub : (⟨a, ha_q⟩ : q.ideal) = y • ⟨x₀, hx₀q⟩ := by
          apply Subtype.ext; change x₀ * y = y * x₀; ring
        rw [hsub, map_smul, smul_eq_mul]
      rw [ha_eq, mul_comm] at hmap0
      exact hprod_ne hmap0

/-- Any ring homomorphism out of $Q(A)$ that is injective on $A$ is injective on $Q(A)$. -/
theorem injective_of_comp_algebraMap_injective {B : Type*} [CommRing B]
    (φ : CompleteQuotient A →+* B)
    (hφ : Function.Injective (φ.comp (algebraMap A (CompleteQuotient A)))) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hq0
  obtain ⟨a, ⟨c, hac⟩, hne⟩ := (isRationalExt (A := A)).exists_mul_mem q q hq0
  have hc0 : c ≠ 0 := by
    intro h0
    apply hne
    rw [hac, h0, map_zero]
  apply hc0
  have h0 : φ (algebraMap A (CompleteQuotient A) c) = 0 := by
    rw [← hac, map_mul, hq, mul_zero]
  exact hφ (h0.trans (map_zero _).symm)

section Reduced

variable [IsReduced A]

/-- If $A$ is reduced, then $Q(A)$ is reduced. -/
instance instIsReduced : IsReduced (CompleteQuotient A) := by
  rw [isReduced_iff_pow_one_lt 2 (by omega)]
  intro x hx
  by_contra hx0
  obtain ⟨r, ⟨c, hrc⟩, hrne⟩ := (isRationalExt (A := A)).exists_mul_mem x x hx0
  have hcsq : c ^ 2 = 0 := by
    apply (isRationalExt (A := A)).injective
    rw [map_zero, map_pow, ← hrc]
    calc (algebraMap A (CompleteQuotient A) r * x) ^ 2
        = algebraMap A (CompleteQuotient A) r ^ 2 * x ^ 2 := by ring
      _ = 0 := by rw [hx, mul_zero]
  have hc0 : c = 0 := IsReduced.eq_zero c ⟨2, by simpa [sq] using hcsq⟩
  exact hrne (by rw [hrc, hc0, map_zero])

/-- If $q \in Q(A)$ satisfies $a \cdot q = 0$ for all $a$ in a dense ideal $K \le A$, then
$q = 0$. -/
theorem eq_zero_of_forall_dense_mul_eq_zero {K : Ideal A} (hK : Ideal.IsDenseIdeal K)
    {q : CompleteQuotient A} (hq : ∀ x ∈ K, algebraMap A (CompleteQuotient A) x * q = 0) :
    q = 0 := by
  by_contra hq0
  obtain ⟨r, c, _, hc0, hrc⟩ := (isRationalExt (A := A)).exists_sq_mul_mem_and_ne_zero hq0
  apply hc0
  apply hK c
  intro x hxK
  apply (isRationalExt (A := A)).injective
  rw [map_mul, map_zero, ← hrc]
  calc (algebraMap A (CompleteQuotient A) (r ^ 2) * q) * algebraMap A (CompleteQuotient A) x
      = algebraMap A (CompleteQuotient A) (r ^ 2) *
          (algebraMap A (CompleteQuotient A) x * q) := by ring
    _ = 0 := by rw [hq x hxK, mul_zero]

/-- $Q(A)$ is a **von Neumann regular** commutative ring when $A$ is reduced. -/
theorem isVonNeumannRegular : Ring.IsVonNeumannRegular (CompleteQuotient A) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro q
  obtain ⟨p, rfl⟩ : ∃ p : DenseHom A, mk p = q := Quotient.exists_rep q
  let N : Ideal A :=
    { carrier := { x : A | ∃ hx : x ∈ p.ideal, p.toLinearMap ⟨x, hx⟩ = 0 }
      add_mem' := by
        rintro x y ⟨hx, hfx⟩ ⟨hy, hfy⟩
        refine ⟨p.ideal.add_mem hx hy, ?_⟩
        have hsub : (⟨x + y, p.ideal.add_mem hx hy⟩ : p.ideal) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hsub, map_add, hfx, hfy, add_zero]
      zero_mem' := ⟨p.ideal.zero_mem, by
        have hz : (⟨0, p.ideal.zero_mem⟩ : p.ideal) = 0 := rfl
        rw [hz, map_zero]⟩
      smul_mem' := by
        rintro c x ⟨hx, hfx⟩
        refine ⟨p.ideal.smul_mem c hx, ?_⟩
        have hsub : (⟨c • x, p.ideal.smul_mem c hx⟩ : p.ideal) = c • ⟨x, hx⟩ := rfl
        rw [hsub, map_smul, hfx, smul_zero] }
  let M : Ideal A := p.ideal ⊓ Submodule.annihilator (N : Submodule A A)
  have hMN_inj : ∀ m ∈ M, ∀ hm : m ∈ p.ideal, p.toLinearMap ⟨m, hm⟩ = 0 → m = 0 := by
    intro m hm hm_p hpm
    have hmN : m ∈ N := ⟨hm_p, hpm⟩
    have hmAnn : m ∈ Submodule.annihilator (N : Submodule A A) := hm.2
    rw [Submodule.mem_annihilator] at hmAnn
    have hsq : m * m = 0 := by simpa [smul_eq_mul] using hmAnn m hmN
    exact IsReduced.eq_zero m ⟨2, by simpa [sq] using hsq⟩
  let pM : Ideal A :=
    { carrier := { y : A | ∃ m ∈ M, ∃ hm : m ∈ p.ideal, p.toLinearMap ⟨m, hm⟩ = y }
      add_mem' := by
        rintro _ _ ⟨m₁, hm₁, hm₁p, rfl⟩ ⟨m₂, hm₂, hm₂p, rfl⟩
        refine ⟨m₁ + m₂, M.add_mem hm₁ hm₂, p.ideal.add_mem hm₁p hm₂p, ?_⟩
        have hsub : (⟨m₁ + m₂, p.ideal.add_mem hm₁p hm₂p⟩ : p.ideal) =
            ⟨m₁, hm₁p⟩ + ⟨m₂, hm₂p⟩ := rfl
        rw [hsub, map_add]
      zero_mem' := ⟨0, M.zero_mem, p.ideal.zero_mem, by
        have hz : (⟨0, p.ideal.zero_mem⟩ : p.ideal) = 0 := rfl
        rw [hz, map_zero]⟩
      smul_mem' := by
        rintro c _ ⟨m, hm, hmp, rfl⟩
        refine ⟨c * m, M.mul_mem_left c hm, p.ideal.mul_mem_left c hmp, ?_⟩
        rw [linearMap_apply_mul_left p.ideal p.toLinearMap c hmp (p.ideal.mul_mem_left c hmp),
          smul_eq_mul] }
  let K : Ideal A := pM ⊔ Submodule.annihilator (pM : Submodule A A)
  have hK : Ideal.IsDenseIdeal K := Ideal.sup_annihilator_isDenseIdeal pM
  have hpM_ann_disj : ∀ y z : A, y ∈ pM → z ∈ Submodule.annihilator (pM : Submodule A A) →
      y + z = 0 → y = 0 ∧ z = 0 := by
    intro y z hy hz hsum
    rw [Submodule.mem_annihilator] at hz
    have hsq : y * y = 0 := by
      have h0 : y * (y + z) = 0 := by rw [hsum, mul_zero]
      have h1 : y * z = 0 := by simpa [smul_eq_mul, mul_comm] using hz y hy
      linear_combination h0 - h1
    have hy0 : y = 0 := IsReduced.eq_zero y ⟨2, by simpa [sq] using hsq⟩
    exact ⟨hy0, by simpa [hy0] using hsum⟩
  have hdecom : ∀ w ∈ K, ∃ m ∈ M, ∃ hm : m ∈ p.ideal,
      w - p.toLinearMap ⟨m, hm⟩ ∈ Submodule.annihilator (pM : Submodule A A) := by
    intro w hw
    rw [Submodule.mem_sup] at hw
    obtain ⟨y, hy, z, hz, rfl⟩ := hw
    obtain ⟨m, hmM, hmp, rfl⟩ := hy
    refine ⟨m, hmM, hmp, ?_⟩
    simpa [add_sub_cancel_left] using hz
  let gFun : K → A := fun w ↦ Classical.choose (hdecom w.1 w.2)
  have hgFun_spec : ∀ w : K,
      gFun w ∈ M ∧ ∃ hm : gFun w ∈ p.ideal,
        w.1 - p.toLinearMap ⟨gFun w, hm⟩ ∈ Submodule.annihilator (pM : Submodule A A) :=
    fun w ↦ Classical.choose_spec (hdecom w.1 w.2)
  have hg_uniq : ∀ (w : K) (m : A) (hmM : m ∈ M) (hmp : m ∈ p.ideal),
      w.1 - p.toLinearMap ⟨m, hmp⟩ ∈ Submodule.annihilator (pM : Submodule A A) → gFun w = m := by
    intro w m hmM hmp hz
    obtain ⟨hmM0, hmp0, hz0⟩ := hgFun_spec w
    have hdiff : p.toLinearMap ⟨gFun w - m, p.ideal.sub_mem hmp0 hmp⟩ ∈ pM :=
      ⟨gFun w - m, M.sub_mem hmM0 hmM, p.ideal.sub_mem hmp0 hmp, rfl⟩
    have hsum : p.toLinearMap ⟨gFun w - m, p.ideal.sub_mem hmp0 hmp⟩ +
        ((w.1 - p.toLinearMap ⟨gFun w, hmp0⟩) - (w.1 - p.toLinearMap ⟨m, hmp⟩)) = 0 := by
      have hsub : (⟨gFun w - m, p.ideal.sub_mem hmp0 hmp⟩ : p.ideal) =
          ⟨gFun w, hmp0⟩ - ⟨m, hmp⟩ := rfl
      rw [hsub, map_sub]
      ring
    have h0 := (hpM_ann_disj _ _ hdiff
      ((Submodule.annihilator (pM : Submodule A A)).sub_mem hz0 hz) hsum).1
    exact sub_eq_zero.mp (hMN_inj (gFun w - m) (M.sub_mem hmM0 hmM) _ h0)
  let g : K →ₗ[A] A :=
    { toFun := gFun
      map_add' := fun w₁ w₂ ↦ by
        obtain ⟨hm₁, hmp₁, hz₁⟩ := hgFun_spec w₁
        obtain ⟨hm₂, hmp₂, hz₂⟩ := hgFun_spec w₂
        refine hg_uniq (w₁ + w₂) (gFun w₁ + gFun w₂) (M.add_mem hm₁ hm₂)
          (p.ideal.add_mem hmp₁ hmp₂) ?_
        have hsub : (⟨gFun w₁ + gFun w₂, p.ideal.add_mem hmp₁ hmp₂⟩ : p.ideal) =
            ⟨gFun w₁, hmp₁⟩ + ⟨gFun w₂, hmp₂⟩ := rfl
        have heq : (w₁ + w₂).1 - p.toLinearMap ⟨gFun w₁ + gFun w₂, p.ideal.add_mem hmp₁ hmp₂⟩ =
            (w₁.1 - p.toLinearMap ⟨gFun w₁, hmp₁⟩) + (w₂.1 - p.toLinearMap ⟨gFun w₂, hmp₂⟩) := by
          rw [hsub, map_add]
          change (w₁.1 + w₂.1) - _ = _
          ring
        rw [heq]
        exact (Submodule.annihilator (pM : Submodule A A)).add_mem hz₁ hz₂
      map_smul' := fun c w ↦ by
        obtain ⟨hm, hmp, hz⟩ := hgFun_spec w
        refine hg_uniq (c • w) (c * gFun w) (M.mul_mem_left c hm)
          (p.ideal.mul_mem_left c hmp) ?_
        have heq : (c • w).1 - p.toLinearMap ⟨c * gFun w, p.ideal.mul_mem_left c hmp⟩ =
            c • (w.1 - p.toLinearMap ⟨gFun w, hmp⟩) := by
          rw [linearMap_apply_mul_left p.ideal p.toLinearMap c hmp (p.ideal.mul_mem_left c hmp)]
          change c * w.1 - c * p.toLinearMap ⟨gFun w, hmp⟩ =
            c * (w.1 - p.toLinearMap ⟨gFun w, hmp⟩)
          ring
        rw [heq]
        exact (Submodule.annihilator (pM : Submodule A A)).smul_mem c hz }
  let gHom : DenseHom A := ⟨K, hK, g⟩
  refine ⟨mk gHom, ?_⟩
  let L : Ideal A := p.ideal ⊓ (N ⊔ Submodule.annihilator (N : Submodule A A))
  have hL : Ideal.IsDenseIdeal L := p.isDense.inf (Ideal.sup_annihilator_isDenseIdeal N)
  symm
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_dense_mul_eq_zero hL
  intro x hxL
  rw [mul_sub, sub_eq_zero]
  have hxp : x ∈ p.ideal := hxL.1
  have hx_sup : x ∈ N ⊔ Submodule.annihilator (N : Submodule A A) := hxL.2
  rw [Submodule.mem_sup] at hx_sup
  obtain ⟨n, hnN, m, hmAnn, hnm⟩ := hx_sup
  have hnp : n ∈ p.ideal := hnN.1
  have hmp : m ∈ p.ideal := by
    have : m = x - n := by linear_combination hnm
    rw [this]
    exact p.ideal.sub_mem hxp hnp
  have hmM : m ∈ M := ⟨hmp, hmAnn⟩
  have hn0 : p.toLinearMap ⟨n, hnp⟩ = 0 := hnN.2
  have hpx_pm : p.toLinearMap ⟨x, hxp⟩ = p.toLinearMap ⟨m, hmp⟩ := by
    have hx_eq : (⟨x, hxp⟩ : p.ideal) = ⟨n, hnp⟩ + ⟨m, hmp⟩ := Subtype.ext hnm.symm
    rw [hx_eq, map_add, hn0, zero_add]
  have hpm_K : p.toLinearMap ⟨m, hmp⟩ ∈ K := Ideal.mem_sup_left ⟨m, hmM, hmp, rfl⟩
  have hg_pm : g ⟨p.toLinearMap ⟨m, hmp⟩, hpm_K⟩ = m :=
    hg_uniq ⟨p.toLinearMap ⟨m, hmp⟩, hpm_K⟩ m hmM hmp (by simp)
  calc algebraMap A (CompleteQuotient A) x * mk p
      = algebraMap A (CompleteQuotient A) (p.toLinearMap ⟨x, hxp⟩) := algebraMap_mul_mk_eq hxp
    _ = algebraMap A (CompleteQuotient A) (p.toLinearMap ⟨m, hmp⟩) := by rw [hpx_pm]
    _ = algebraMap A (CompleteQuotient A) m * mk p := (algebraMap_mul_mk_eq hmp).symm
    _ = algebraMap A (CompleteQuotient A) (g ⟨p.toLinearMap ⟨m, hmp⟩, hpm_K⟩) * mk p := by
          rw [hg_pm]
    _ = (algebraMap A (CompleteQuotient A) (p.toLinearMap ⟨m, hmp⟩) * mk gHom) * mk p := by
          rw [algebraMap_mul_mk_eq (p := gHom) hpm_K]
    _ = ((algebraMap A (CompleteQuotient A) x * mk p) * mk gHom) * mk p := by
          rw [algebraMap_mul_mk_eq hxp, hpx_pm]
    _ = algebraMap A (CompleteQuotient A) x * (mk p * mk gHom * mk p) := by ring

/-- $Q(A)$ is a **Baer ring** when $A$ is reduced: every subset annihilator is generated by an
idempotent. -/
instance instIsBaer : PaperLib.CommRing.IsBaer (CompleteQuotient A) := by
  rw [PaperLib.CommRing.isBaer_iff]
  intro S
  let AnnS : Ideal (CompleteQuotient A) :=
    { carrier := { q : CompleteQuotient A | ∀ s ∈ S, q * s = 0 }
      add_mem' := fun hx hy s hs ↦ by rw [add_mul, hx s hs, hy s hs, add_zero]
      zero_mem' := fun s _ ↦ zero_mul s
      smul_mem' := fun c x hx s hs ↦ by
        rw [smul_eq_mul, mul_assoc, hx s hs, mul_zero] }
  let I₀ : Ideal A := AnnS.comap (algebraMap A (CompleteQuotient A))
  let J₀ : Ideal A := I₀ ⊔ Submodule.annihilator (I₀ : Submodule A A)
  have hJ₀ : Ideal.IsDenseIdeal J₀ := Ideal.sup_annihilator_isDenseIdeal I₀
  have hI₀_ann_disj : ∀ x y : A, x ∈ I₀ → y ∈ Submodule.annihilator (I₀ : Submodule A A) →
      x + y = 0 → x = 0 ∧ y = 0 := by
    intro x y hx hy hsum
    rw [Submodule.mem_annihilator] at hy
    have hsq : x * x = 0 := by
      have h0 : x * (x + y) = 0 := by rw [hsum, mul_zero]
      have h1 : x * y = 0 := by simpa [smul_eq_mul, mul_comm] using hy x hx
      linear_combination h0 - h1
    have hx0 : x = 0 := IsReduced.eq_zero x ⟨2, by simpa [sq] using hsq⟩
    exact ⟨hx0, by simpa [hx0] using hsum⟩
  have hdecomp : ∀ w ∈ J₀, ∃ x ∈ I₀, w - x ∈ Submodule.annihilator (I₀ : Submodule A A) := by
    intro w hw
    rw [Submodule.mem_sup] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    exact ⟨x, hx, by simpa [add_sub_cancel_left] using hy⟩
  let eFun : J₀ → A := fun w ↦ Classical.choose (hdecomp w.1 w.2)
  have heFun_spec : ∀ w : J₀,
      eFun w ∈ I₀ ∧ w.1 - eFun w ∈ Submodule.annihilator (I₀ : Submodule A A) :=
    fun w ↦ Classical.choose_spec (hdecomp w.1 w.2)
  have he_uniq : ∀ (w : J₀) (x : A), x ∈ I₀ →
      w.1 - x ∈ Submodule.annihilator (I₀ : Submodule A A) → eFun w = x := by
    intro w x hx hy
    obtain ⟨hx0, hy0⟩ := heFun_spec w
    exact sub_eq_zero.mp (hI₀_ann_disj (eFun w - x) ((w.1 - eFun w) - (w.1 - x))
      (I₀.sub_mem hx0 hx) ((Submodule.annihilator (I₀ : Submodule A A)).sub_mem hy0 hy)
      (by ring)).1
  let eHom : J₀ →ₗ[A] A :=
    { toFun := eFun
      map_add' := fun w₁ w₂ ↦ by
        obtain ⟨hx₁, hy₁⟩ := heFun_spec w₁
        obtain ⟨hx₂, hy₂⟩ := heFun_spec w₂
        refine he_uniq (w₁ + w₂) (eFun w₁ + eFun w₂) (I₀.add_mem hx₁ hx₂) ?_
        have heq : (w₁ + w₂).1 - (eFun w₁ + eFun w₂) = (w₁.1 - eFun w₁) + (w₂.1 - eFun w₂) := by
          change (w₁.1 + w₂.1) - (eFun w₁ + eFun w₂) = _; ring
        rw [heq]
        exact (Submodule.annihilator (I₀ : Submodule A A)).add_mem hy₁ hy₂
      map_smul' := fun c w ↦ by
        obtain ⟨hx, hy⟩ := heFun_spec w
        refine he_uniq (c • w) (c * eFun w) (I₀.mul_mem_left c hx) ?_
        have heq : (c • w).1 - c * eFun w = c • (w.1 - eFun w) := by
          change c * w.1 - c * eFun w = c * (w.1 - eFun w); ring
        rw [heq]
        exact (Submodule.annihilator (I₀ : Submodule A A)).smul_mem c hy }
  let e : CompleteQuotient A := mk ⟨J₀, hJ₀, eHom⟩
  have he_I₀ : ∀ x ∈ I₀, algebraMap A (CompleteQuotient A) x * e =
      algebraMap A (CompleteQuotient A) x := by
    intro x hx
    have hxJ : x ∈ J₀ := Ideal.mem_sup_left hx
    have he_eq : eHom ⟨x, hxJ⟩ = x := he_uniq ⟨x, hxJ⟩ x hx (by simp)
    rw [algebraMap_mul_mk_eq (p := ⟨J₀, hJ₀, eHom⟩) hxJ, he_eq]
  have he_AnnI₀ : ∀ y ∈ Submodule.annihilator (I₀ : Submodule A A),
      algebraMap A (CompleteQuotient A) y * e = 0 := by
    intro y hy
    have hyJ : y ∈ J₀ := Ideal.mem_sup_right hy
    have he_eq : eHom ⟨y, hyJ⟩ = 0 := he_uniq ⟨y, hyJ⟩ 0 I₀.zero_mem (by simpa using hy)
    rw [algebraMap_mul_mk_eq (p := ⟨J₀, hJ₀, eHom⟩) hyJ, he_eq, map_zero]
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← sub_eq_zero]
    apply eq_zero_of_forall_dense_mul_eq_zero hJ₀
    intro w hwJ
    rw [mul_sub, sub_eq_zero]
    obtain ⟨x, hxI₀, hyAnn⟩ := hdecomp w hwJ
    have hwx : w = x + (w - x) := by ring
    calc algebraMap A (CompleteQuotient A) w * (e * e)
        = (algebraMap A (CompleteQuotient A) x + algebraMap A (CompleteQuotient A) (w - x)) *
            (e * e) := by conv_lhs => rw [hwx, map_add]
      _ = (algebraMap A (CompleteQuotient A) x * e) * e +
            (algebraMap A (CompleteQuotient A) (w - x) * e) * e := by ring
      _ = algebraMap A (CompleteQuotient A) x + 0 := by
            rw [he_I₀ x hxI₀, he_I₀ x hxI₀, he_AnnI₀ (w - x) hyAnn, zero_mul]
      _ = (algebraMap A (CompleteQuotient A) x + algebraMap A (CompleteQuotient A) (w - x)) *
            e := by rw [add_zero, add_mul, he_I₀ x hxI₀, he_AnnI₀ (w - x) hyAnn, add_zero]
      _ = algebraMap A (CompleteQuotient A) w * e := by rw [← map_add, ← hwx]
  refine ⟨e, he_idem, fun q ↦ ⟨fun hqS ↦ ?_, fun hqe s hs ↦ ?_⟩⟩
  · rw [← sub_eq_zero]
    apply eq_zero_of_forall_dense_mul_eq_zero hJ₀
    intro w hwJ
    rw [mul_sub, sub_eq_zero]
    obtain ⟨x, hxI₀, hyAnn⟩ := hdecomp w hwJ
    have hyq : algebraMap A (CompleteQuotient A) (w - x) * q = 0 := by
      by_contra hne
      obtain ⟨r, c, _, hc0, hrc⟩ :=
        (isRationalExt (A := A)).exists_sq_mul_mem_and_ne_zero hne
      have hcI₀ : c ∈ I₀ := by
        change algebraMap A (CompleteQuotient A) c ∈ AnnS
        rw [← hrc]
        intro s hs
        calc (algebraMap A (CompleteQuotient A) (r ^ 2) *
              (algebraMap A (CompleteQuotient A) (w - x) * q)) * s
            = algebraMap A (CompleteQuotient A) (r ^ 2) *
                algebraMap A (CompleteQuotient A) (w - x) * (q * s) := by ring
          _ = 0 := by rw [hqS s hs, mul_zero]
      have hcy : ∀ z ∈ I₀, c * z = 0 := by
        intro z hz
        have hcz0 : algebraMap A (CompleteQuotient A) (c * z) = 0 := by
          rw [map_mul, ← hrc]
          have hwz : (w - x) * z = 0 := by
            rw [Submodule.mem_annihilator] at hyAnn
            simpa [smul_eq_mul, mul_comm] using hyAnn z hz
          calc algebraMap A (CompleteQuotient A) (r ^ 2) *
                (algebraMap A (CompleteQuotient A) (w - x) * q) *
                algebraMap A (CompleteQuotient A) z
              = algebraMap A (CompleteQuotient A) (r ^ 2) *
                  algebraMap A (CompleteQuotient A) ((w - x) * z) * q := by
                  rw [map_mul]; ring
            _ = 0 := by rw [hwz, map_zero, mul_zero, zero_mul]
        exact (isRationalExt (A := A)).injective (hcz0.trans (map_zero _).symm)
      have hc_sq : c * c = 0 := hcy c hcI₀
      exact hc0 (IsReduced.eq_zero c ⟨2, by simpa [sq] using hc_sq⟩)
    have hwx : w = x + (w - x) := by ring
    calc algebraMap A (CompleteQuotient A) w * (q * e)
        = (algebraMap A (CompleteQuotient A) x * e) * q +
            (algebraMap A (CompleteQuotient A) (w - x) * q) * e := by
            conv_lhs => rw [hwx, map_add]
            ring
      _ = algebraMap A (CompleteQuotient A) x * q + 0 := by
            rw [he_I₀ x hxI₀, hyq, zero_mul]
      _ = (algebraMap A (CompleteQuotient A) x +
            algebraMap A (CompleteQuotient A) (w - x)) * q := by
            rw [add_zero, add_mul, hyq, add_zero]
      _ = algebraMap A (CompleteQuotient A) w * q := by rw [← map_add, ← hwx]
  · have hes : e * s = 0 := by
      apply eq_zero_of_forall_dense_mul_eq_zero hJ₀
      intro w hwJ
      obtain ⟨x, hxI₀, hyAnn⟩ := hdecomp w hwJ
      have hwx : w = x + (w - x) := by ring
      have hx_s : algebraMap A (CompleteQuotient A) x * (e * s) = 0 := by
        calc algebraMap A (CompleteQuotient A) x * (e * s)
            = (algebraMap A (CompleteQuotient A) x * e) * s := by ring
          _ = algebraMap A (CompleteQuotient A) x * s := by rw [he_I₀ x hxI₀]
          _ = 0 := hxI₀ s hs
      have hy_s : algebraMap A (CompleteQuotient A) (w - x) * (e * s) = 0 := by
        calc algebraMap A (CompleteQuotient A) (w - x) * (e * s)
            = (algebraMap A (CompleteQuotient A) (w - x) * e) * s := by ring
          _ = 0 := by rw [he_AnnI₀ (w - x) hyAnn, zero_mul]
      calc algebraMap A (CompleteQuotient A) w * (e * s)
          = algebraMap A (CompleteQuotient A) x * (e * s) +
              algebraMap A (CompleteQuotient A) (w - x) * (e * s) := by
              conv_lhs => rw [hwx, map_add, add_mul]
        _ = 0 := by rw [hx_s, hy_s, add_zero]
    calc q * s = (q * e) * s := by rw [hqe]
      _ = q * (e * s) := by ring
      _ = 0 := by rw [hes, mul_zero]

end Reduced

/-- **Rational completeness of $Q(A)$**: if $B$ is a reduced rational extension of $A$ receiving
a ring homomorphism $\iota : Q(A) \to+* B$ over $A$, then $\iota$ is surjective. -/
theorem surjective_of_isRationalExt {B : Type*} [CommRing B] [Algebra A B] [IsReduced B]
    (hB : PaperLib.Algebra.IsRationalExt A B) (ι : CompleteQuotient A →+* B)
    (hι : ι.comp (algebraMap A (CompleteQuotient A)) = algebraMap A B) :
    Function.Surjective ι := by
  intro b
  let I : Ideal A :=
    { carrier := { a : A | ∃ a' : A, algebraMap A B a * b = algebraMap A B a' }
      add_mem' := by
        rintro x y ⟨x', hx'⟩ ⟨y', hy'⟩
        exact ⟨x' + y', by rw [map_add, add_mul, map_add, hx', hy']⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨x', hx'⟩
        exact ⟨c * x', by
          rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hx', ← map_mul]⟩ }
  have hI : Ideal.IsDenseIdeal I := by
    intro a ha
    by_contra ha0
    have hab_ne : algebraMap A B a ≠ 0 := fun h0 ↦
      ha0 (hB.injective (h0.trans (map_zero _).symm))
    obtain ⟨r, c₁, c₂, hc₂0, hc₁, hc₂⟩ :=
      hB.exists_sq_mul_pair_mem (b₁ := b) (b₂ := algebraMap A B a) hab_ne
    have hr2I : r ^ 2 ∈ I := ⟨c₁, hc₁⟩
    have ha_mul : a * r ^ 2 = 0 := ha (r ^ 2) hr2I
    have hc₂0' : algebraMap A B c₂ = 0 := by
      rw [← hc₂, ← map_mul, mul_comm, ha_mul, map_zero]
    exact hc₂0 (hB.injective (hc₂0'.trans (map_zero _).symm))
  let fFun : I → A := fun x ↦ Classical.choose x.2
  have hfFun : ∀ x : I, algebraMap A B x.1 * b = algebraMap A B (fFun x) :=
    fun x ↦ Classical.choose_spec x.2
  let f : I →ₗ[A] A :=
    { toFun := fFun
      map_add' := fun x y ↦ hB.injective <| by
        rw [map_add, ← hfFun, ← hfFun, ← hfFun]
        change algebraMap A B (x.1 + y.1) * b = _
        rw [map_add, add_mul]
      map_smul' := fun c x ↦ hB.injective <| by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [map_mul, ← hfFun, ← hfFun]
        change algebraMap A B (c * x.1) * b = _
        rw [map_mul, mul_assoc] }
  let q : CompleteQuotient A := mk ⟨I, hI, f⟩
  refine ⟨q, ?_⟩
  by_contra hdiff
  have hne : ι q - b ≠ 0 := sub_ne_zero.mpr hdiff
  obtain ⟨r, c, _, hc0, hrc⟩ := hB.exists_sq_mul_mem_and_ne_zero hne
  apply hc0
  apply hI c
  intro x hxI
  apply hB.injective
  rw [map_mul, map_zero, ← hrc]
  have hxq : algebraMap A B x * ι q = algebraMap A B (f ⟨x, hxI⟩) := by
    have hq_mul := algebraMap_mul_mk_eq (p := ⟨I, hI, f⟩) hxI
    have := congrArg ι hq_mul
    rw [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hι] at this
    exact this
  have hxb : algebraMap A B x * b = algebraMap A B (f ⟨x, hxI⟩) := hfFun ⟨x, hxI⟩
  have hx_ann : algebraMap A B x * (ι q - b) = 0 := by
    rw [mul_sub, hxq, hxb, sub_self]
  calc (algebraMap A B (r ^ 2) * (ι q - b)) * algebraMap A B x
      = algebraMap A B (r ^ 2) * (algebraMap A B x * (ι q - b)) := by ring
    _ = 0 := by rw [hx_ann, mul_zero]

end CompleteQuotient

end CompleteQuotientConstruction

section RationalCompleteness

/-- A reduced commutative ring $B$ is *rationally complete* if its canonical embedding
$B \hookrightarrow Q(B)$ into its complete ring of quotients is surjective (equivalently
bijective, i.e., $B$ admits no proper rational extensions). -/
class IsRationallyComplete (B : Type*) [CommRing B] [IsReduced B] : Prop where
  /-- The canonical embedding $B \hookrightarrow Q(B)$ is surjective. -/
  surjective_algebraMap : Function.Surjective (algebraMap B (CompleteQuotient B))

/-- Equivalence characterization of `CommRing.IsRationallyComplete`. -/
@[grind =]
theorem isRationallyComplete_iff {B : Type*} [CommRing B] [IsReduced B] :
    IsRationallyComplete B ↔ Function.Surjective (algebraMap B (CompleteQuotient B)) :=
  ⟨fun h ↦ h.surjective_algebraMap, fun h ↦ ⟨h⟩⟩

/-- Every rationally complete reduced ring $B$ is canonically isomorphic to $Q(B)$. -/
noncomputable def IsRationallyComplete.equivCompleteQuotient (B : Type*) [CommRing B] [IsReduced B]
    [IsRationallyComplete B] : B ≃+* CompleteQuotient B :=
  RingEquiv.ofBijective (algebraMap B (CompleteQuotient B))
    ⟨(CompleteQuotient.isRationalExt (A := B)).injective,
      IsRationallyComplete.surjective_algebraMap⟩

@[simp]
theorem IsRationallyComplete.equivCompleteQuotient_apply {B : Type*} [CommRing B] [IsReduced B]
    [IsRationallyComplete B] (b : B) :
    equivCompleteQuotient B b = algebraMap B (CompleteQuotient B) b :=
  RingEquiv.ofBijective_apply _ _ b

/-- $Q(A)$ is rationally complete ($Q(A) \simeq+* Q(Q(A))$) whenever $A$ is reduced. -/
instance CompleteQuotient.instIsRationallyComplete (A : Type*) [CommRing A] [IsReduced A] :
    IsRationallyComplete (CompleteQuotient A) := by
  refine ⟨fun q ↦ ?_⟩
  let Q := CompleteQuotient A
  let : Algebra A (CompleteQuotient Q) :=
    ((algebraMap Q (CompleteQuotient Q)).comp (algebraMap A Q)).toAlgebra
  have : IsScalarTower A Q (CompleteQuotient Q) := IsScalarTower.of_algebraMap_eq' rfl
  have hrat_AQQ : PaperLib.Algebra.IsRationalExt A (CompleteQuotient Q) :=
    (CompleteQuotient.isRationalExt (A := A)).trans (CompleteQuotient.isRationalExt (A := Q))
  exact CompleteQuotient.surjective_of_isRationalExt hrat_AQQ
    (algebraMap Q (CompleteQuotient Q)) rfl q

end RationalCompleteness

section FractionRingEmbedding

variable (A : Type*) [CommRing A]

/-- Canonical $A$-algebra embedding $T(A) = \mathrm{FractionRing}\; A \hookrightarrow Q(A)$. -/
noncomputable def fractionRingToCompleteQuotient : FractionRing A →ₐ[A] CompleteQuotient A := by
  have huniv : ∀ s : nonZeroDivisors A, IsUnit (algebraMap A (CompleteQuotient A) s) := by
    intro ⟨s, hs⟩
    have hs_dense : Ideal.IsDenseIdeal (Ideal.span {s}) :=
      Ideal.isDenseIdeal_span_singleton_iff.mpr hs
    have hs_cancel : ∀ x y : A, s * x = s * y → x = y := fun x y hxy ↦
      sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 (x - y) (by linear_combination hxy))
    let invFun : Ideal.span {s} →ₗ[A] A :=
      { toFun := fun x ↦ Classical.choose (Ideal.mem_span_singleton.mp x.2)
        map_add' := fun x y ↦ by
          have hx := Classical.choose_spec (Ideal.mem_span_singleton.mp x.2)
          have hy := Classical.choose_spec (Ideal.mem_span_singleton.mp y.2)
          have hxy := Classical.choose_spec (Ideal.mem_span_singleton.mp (x + y).2)
          apply hs_cancel
          calc s * Classical.choose (Ideal.mem_span_singleton.mp (x + y).2)
              = (x + y : A) := hxy.symm
            _ = x.1 + y.1 := rfl
            _ = s * Classical.choose (Ideal.mem_span_singleton.mp x.2) +
                s * Classical.choose (Ideal.mem_span_singleton.mp y.2) := by rw [← hx, ← hy]
            _ = s * (Classical.choose (Ideal.mem_span_singleton.mp x.2) +
                Classical.choose (Ideal.mem_span_singleton.mp y.2)) := by ring
        map_smul' := fun c x ↦ by
          have hx := Classical.choose_spec (Ideal.mem_span_singleton.mp x.2)
          have hcx := Classical.choose_spec (Ideal.mem_span_singleton.mp (c • x).2)
          apply hs_cancel
          calc s * Classical.choose (Ideal.mem_span_singleton.mp (c • x).2)
              = (c • x : A) := hcx.symm
            _ = c * x.1 := rfl
            _ = c * (s * Classical.choose (Ideal.mem_span_singleton.mp x.2)) := by rw [← hx]
            _ = s * (c * Classical.choose (Ideal.mem_span_singleton.mp x.2)) := by ring }
    let s_inv : CompleteQuotient A := CompleteQuotient.mk ⟨Ideal.span {s}, hs_dense, invFun⟩
    refine ⟨⟨algebraMap A (CompleteQuotient A) s, s_inv, ?_, ?_⟩, rfl⟩
    · have hs_mem : s ∈ Ideal.span {s} := Ideal.mem_span_singleton_self s
      rw [CompleteQuotient.algebraMap_mul_mk_eq (p := ⟨Ideal.span {s}, hs_dense, invFun⟩) hs_mem]
      have hmul : invFun ⟨s, hs_mem⟩ = 1 := by
        have hspec : s = s * invFun ⟨s, hs_mem⟩ :=
          Classical.choose_spec (Ideal.mem_span_singleton.mp hs_mem)
        exact (hs_cancel _ _ (by rw [mul_one, ← hspec])).symm
      rw [hmul, map_one]
    · have hs_mem : s ∈ Ideal.span {s} := Ideal.mem_span_singleton_self s
      rw [mul_comm,
        CompleteQuotient.algebraMap_mul_mk_eq (p := ⟨Ideal.span {s}, hs_dense, invFun⟩) hs_mem]
      have hmul : invFun ⟨s, hs_mem⟩ = 1 := by
        have hspec : s = s * invFun ⟨s, hs_mem⟩ :=
          Classical.choose_spec (Ideal.mem_span_singleton.mp hs_mem)
        exact (hs_cancel _ _ (by rw [mul_one, ← hspec])).symm
      rw [hmul, map_one]
  exact
    { toRingHom := IsLocalization.lift (M := nonZeroDivisors A) (S := FractionRing A) huniv
      commutes' := fun a ↦
        IsLocalization.lift_eq (M := nonZeroDivisors A) (S := FractionRing A) huniv a }

/-- The canonical embedding `fractionRingToCompleteQuotient A` is injective. -/
theorem fractionRingToCompleteQuotient_injective :
    Function.Injective (fractionRingToCompleteQuotient A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x
  dsimp only at hs
  have ha0 : algebraMap A (CompleteQuotient A) a = 0 := by
    have := congrArg (fractionRingToCompleteQuotient A) hs
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, hx, zero_mul] at this
    exact this.symm
  have ha : a = 0 :=
    (CompleteQuotient.isRationalExt (A := A)).injective (ha0.trans (map_zero _).symm)
  have hu : IsUnit (algebraMap A (FractionRing A) s) := IsLocalization.map_units (FractionRing A) s
  apply hu.mul_right_cancel
  rw [hs, ha, map_zero, zero_mul]

/-- For every commutative integral domain $A$, the embedding $T(A) \hookrightarrow Q(A)$ is an
$A$-algebra isomorphism $\mathrm{FractionRing}\; A \simeqₐ[A] Q(A)$. -/
noncomputable def fractionRingEquivCompleteQuotient [IsDomain A] :
    FractionRing A ≃ₐ[A] CompleteQuotient A := by
  refine AlgEquiv.ofBijective (fractionRingToCompleteQuotient A)
    ⟨fractionRingToCompleteQuotient_injective A, fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  have hex : ∃ s ∈ p.ideal, s ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h10 : (1 : A) = 0 := p.isDense 1 fun x hx ↦ by rw [hnot x hx, mul_zero]
    exact one_ne_zero h10
  obtain ⟨s, hs, hs0⟩ := hex
  have hs_nzd : s ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_ne_zero.mpr hs0
  let a : A := p.toLinearMap ⟨s, hs⟩
  let x : FractionRing A := IsLocalization.mk' (FractionRing A) a ⟨s, hs_nzd⟩
  refine ⟨x, ?_⟩
  have hx_eq : algebraMap A (FractionRing A) s * x = algebraMap A (FractionRing A) a := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec (FractionRing A) a ⟨s, hs_nzd⟩
  have hfx : algebraMap A (CompleteQuotient A) s * fractionRingToCompleteQuotient A x =
      algebraMap A (CompleteQuotient A) a := by
    have h1 := congrArg (fractionRingToCompleteQuotient A) hx_eq
    simpa [map_mul, AlgHom.commutes] using h1
  have hqp : algebraMap A (CompleteQuotient A) s * CompleteQuotient.mk p =
      algebraMap A (CompleteQuotient A) a :=
    CompleteQuotient.algebraMap_mul_mk_eq hs
  have hu : IsUnit (algebraMap A (CompleteQuotient A) s) := by
    simpa [AlgHom.commutes] using
      (IsLocalization.map_units (FractionRing A) ⟨s, hs_nzd⟩).map
        (fractionRingToCompleteQuotient A).toRingHom
  exact hu.mul_left_cancel (hfx.trans hqp.symm)

end FractionRingEmbedding

section ConcreteWitnesses

/-- Every field $K$ is rationally complete ($K \simeq+* Q(K)$). -/
theorem isRationallyComplete_of_field (K : Type*) [Field K] :
    IsRationallyComplete K := by
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  have htop : p.ideal = ⊤ := by
    rcases Ideal.eq_bot_or_top p.ideal with hbot | htop
    · exfalso
      have h10 : (1 : K) = 0 := p.isDense 1 fun x hx ↦ by
        rw [hbot, Ideal.mem_bot] at hx
        rw [hx, mul_zero]
      exact one_ne_zero h10
    · exact htop
  have h1 : (1 : K) ∈ p.ideal := by rw [htop]; exact Submodule.mem_top
  refine ⟨p.toLinearMap ⟨1, h1⟩, ?_⟩
  have hmul := CompleteQuotient.algebraMap_mul_mk_eq (p := p) h1
  rw [map_one, one_mul] at hmul
  exact hmul.symm

/-- Concrete witness: the rational field $\mathbb{Q}$ is rationally complete. -/
theorem isRationallyComplete_rat : IsRationallyComplete ℚ :=
  isRationallyComplete_of_field ℚ

/-- Concrete witness: the complete ring of quotients of $\mathbb{Z}$ is canonically isomorphic to
$\mathbb{Q}$. -/
noncomputable def completeQuotientIntEquivRat : CompleteQuotient ℤ ≃+* ℚ :=
  (fractionRingEquivCompleteQuotient ℤ).symm.toRingEquiv.trans
    (FractionRing.algEquiv ℤ ℚ).toRingEquiv

/-- Concrete non-domain witness: $\mathbb{Q} \times \mathbb{Q}$ is rationally complete. -/
theorem isRationallyComplete_prod_rat : IsRationallyComplete (ℚ × ℚ) := by
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  have hex1 : ∃ x ∈ p.ideal, x.1 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h10 : ((1, 0) : ℚ × ℚ) = 0 := p.isDense (1, 0) fun x hx ↦ by
      ext <;> simp [hnot x hx]
    exact one_ne_zero (congrArg Prod.fst h10)
  have hex2 : ∃ y ∈ p.ideal, y.2 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h01 : ((0, 1) : ℚ × ℚ) = 0 := p.isDense (0, 1) fun y hy ↦ by
      ext <;> simp [hnot y hy]
    exact one_ne_zero (congrArg Prod.snd h01)
  obtain ⟨x, hx, hx1⟩ := hex1
  obtain ⟨y, hy, hy2⟩ := hex2
  have he1 : ((1, 0) : ℚ × ℚ) ∈ p.ideal := by
    have hmul : (x.1⁻¹, (0 : ℚ)) * x = (1, 0) := by ext <;> simp [inv_mul_cancel₀ hx1]
    rw [← hmul]
    exact p.ideal.mul_mem_left _ hx
  have he2 : ((0, 1) : ℚ × ℚ) ∈ p.ideal := by
    have hmul : ((0 : ℚ), y.2⁻¹) * y = (0, 1) := by ext <;> simp [inv_mul_cancel₀ hy2]
    rw [← hmul]
    exact p.ideal.mul_mem_left _ hy
  have h1 : ((1, 1) : ℚ × ℚ) ∈ p.ideal := by
    simpa using p.ideal.add_mem he1 he2
  refine ⟨p.toLinearMap ⟨(1, 1), h1⟩, ?_⟩
  have hmul := CompleteQuotient.algebraMap_mul_mk_eq (p := p) h1
  change algebraMap (ℚ × ℚ) (CompleteQuotient (ℚ × ℚ)) 1 * CompleteQuotient.mk p = _ at hmul
  rw [map_one, one_mul] at hmul
  exact hmul.symm

/-- Negative witness: $\mathbb{Z}$ is not rationally complete. -/
theorem not_isRationallyComplete_int : ¬ IsRationallyComplete ℤ := by
  intro hrc
  have hsurj : Function.Surjective (algebraMap ℤ (CompleteQuotient ℤ)) :=
    hrc.surjective_algebraMap
  obtain ⟨n, hn⟩ := hsurj (completeQuotientIntEquivRat.symm (1 / 2 : ℚ))
  have hval :
      completeQuotientIntEquivRat (algebraMap ℤ (CompleteQuotient ℤ) n) = (1 / 2 : ℚ) := by
    rw [hn, completeQuotientIntEquivRat.apply_symm_apply]
  have hcast : completeQuotientIntEquivRat (algebraMap ℤ (CompleteQuotient ℤ) n) = (n : ℚ) := by
    dsimp [completeQuotientIntEquivRat]
    change (FractionRing.algEquiv ℤ ℚ)
        ((fractionRingEquivCompleteQuotient ℤ).symm
          (algebraMap ℤ (CompleteQuotient ℤ) n)) = (n : ℚ)
    have h1 : (fractionRingEquivCompleteQuotient ℤ).symm
        (algebraMap ℤ (CompleteQuotient ℤ) n) = algebraMap ℤ (FractionRing ℤ) n :=
      AlgEquiv.commutes (fractionRingEquivCompleteQuotient ℤ).symm n
    rw [h1, AlgEquiv.commutes]
    rfl
  rw [hcast] at hval
  have hmul : 2 * (n : ℚ) = 1 := by linarith
  have hmulZ : 2 * n = 1 := by exact_mod_cast hmul
  omega

end ConcreteWitnesses

end CommRing
