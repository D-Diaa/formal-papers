module

public import PaperLib.Algebra.OreExtension.SkewFreeExtension.Derivations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Abel

/-!
# Skew Free Ring Extensions: Endomorphism Construction, Universal Property, and Witnesses

Building on `PaperLib.Algebra.OreExtension.SkewFreeExtension.Derivations`, this module constructs
the canonical skew free ring extension $R\langle X_1, \dots, X_n; \sigma, \delta \rangle$
(`PaperLib.SkewFreeExtension σ δ`) unconditionally over any unital associative ring `R` and proves
its universal property, canonical uniqueness up to `RingEquiv`, and concrete noncommutative `2 × 2`
integer matrix witnesses:

1. **Endomorphism-ring existence theorem**: constructive realization of
   `PaperLib.SkewFreeExtension σ δ` as a subring of `(AddMonoid.End (FreeMonoid (Fin n) → R))ᵐᵒᵖ`,
   unconditional `Ring` structure, `scalar`, `X`, `monomial`, right-coefficient additive
   equivalence `rightCoeff`, skew commutation `scalar_mul_X`, and `[Nontrivial R]` instance
   `PaperLib.IsSkewFreeExtension`.
2. **Universal property and uniqueness**: `PaperLib.SkewFreeExtension.lift`,
   `PaperLib.SkewFreeExtension.hom_ext`, `PaperLib.SkewFreeExtension.liftEquiv`,
   `PaperLib.IsSkewFreeExtension.equivSkewFreeExtension`, `PaperLib.IsSkewFreeExtension.lift`,
   `PaperLib.IsSkewFreeExtension.hom_ext`, `PaperLib.IsSkewFreeExtension.ringEquiv`,
   and `PaperLib.isSkewFreeExtension_iff_exists_ringEquiv`.
3. **Noncommutative `2 × 2` matrix twist**: `PaperLib.SkewFreeExtension.matrixSwapTwist` and a
   private non-vacuity and noncommutativity witness over `Matrix (Fin 2) (Fin 2) ℤ`.

## Main definitions

- `PaperLib.SkewFreeExtension`, `PaperLib.SkewFreeExtension.scalar`,
  `PaperLib.SkewFreeExtension.X`, `PaperLib.SkewFreeExtension.monomial`,
  `PaperLib.SkewFreeExtension.rightCoeff`, `PaperLib.SkewFreeExtension.instIsSkewFreeExtension`.
- `PaperLib.SkewFreeExtension.lift`, `PaperLib.SkewFreeExtension.liftEquiv`,
  `PaperLib.IsSkewFreeExtension.equivSkewFreeExtension`, `PaperLib.IsSkewFreeExtension.lift`,
  `PaperLib.IsSkewFreeExtension.ringEquiv`.
- `PaperLib.SkewFreeExtension.matrixSwapTwist`.

## Main results

- `PaperLib.SkewFreeExtension.scalar_mul_X`, `PaperLib.SkewFreeExtension.scalar_injective`,
  `PaperLib.SkewFreeExtension.hom_ext`, `PaperLib.SkewFreeExtension.lift_unique`,
  `PaperLib.IsSkewFreeExtension.hom_ext`, `PaperLib.isSkewFreeExtension_iff_exists_ringEquiv`.

## References

- P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, Cambridge University Press,
  2006, doi:10.1017/cbo9780511542794.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, GSM 30, American
  Mathematical Society, 2001, doi:10.1090/gsm/030.
- O. Ore, *Theory of Non-Commutative Polynomials*, Ann. of Math. **34** (1933),
  doi:10.2307/1968173.
-/

public section

universe u v w

namespace PaperLib

/-! ### 1. Endomorphism-ring construction of `SkewFreeExtension σ δ` -/

section ExistenceConstruction

private abbrev AmbientMod (R : Type u) (n : ℕ) := FreeMonoid (Fin n) → R

private abbrev AmbientRing (R : Type u) [Ring R] (n : ℕ) := (AddMonoid.End (AmbientMod R n))ᵐᵒᵖ

private def ambientScalar {R : Type u} [Ring R] {n : ℕ} : R →+* AmbientRing R n where
  toFun r := MulOpposite.op
    ⟨⟨fun f m ↦ f m * r, by ext m; simp⟩, fun f g ↦ by ext m; simp [add_mul]⟩
  map_one' := MulOpposite.unop_injective <| AddMonoidHom.ext fun f ↦ funext fun m ↦ by
    change f m * 1 = f m; simp
  map_mul' r s := MulOpposite.unop_injective <| AddMonoidHom.ext fun f ↦ funext fun m ↦ by
    change f m * (r * s) = (f m * r) * s; rw [mul_assoc]
  map_zero' := MulOpposite.unop_injective <| AddMonoidHom.ext fun f ↦ funext fun m ↦ by
    change f m * 0 = 0; simp
  map_add' r s := MulOpposite.unop_injective <| AddMonoidHom.ext fun f ↦ funext fun m ↦ by
    change f m * (r + s) = f m * r + f m * s; rw [mul_add]

private def ambientX {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ) (j : Fin n) :
    AmbientRing R n :=
  MulOpposite.op
    { toFun := fun f w ↦
        (match FreeMonoid.splitLast w with
          | none => 0
          | some (m, i) => σ (f m) i j) + δ (f w) j
      map_zero' := by ext w; cases FreeMonoid.splitLast w <;> simp
      map_add' := fun f g ↦ by
        ext w
        cases hw : FreeMonoid.splitLast w with
        | none => simp [hw]
        | some p =>
          change (σ (f p.1 + g p.1) p.2 j + δ (f w + g w) j) =
            (match FreeMonoid.splitLast w with
              | none => 0
              | some (m, i) => σ (f m) i j) + δ (f w) j +
              ((match FreeMonoid.splitLast w with
                | none => 0
                | some (m, i) => σ (g m) i j) + δ (g w) j)
          rw [hw, map_add, map_add, Matrix.add_apply, Pi.add_apply]
          dsimp only
          abel }

private lemma ambientScalar_mul_ambientX {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (j : Fin n) (r : R) :
    ambientScalar r * ambientX σ δ j =
      (∑ i : Fin n, ambientX σ δ i * ambientScalar (σ r i j)) + ambientScalar (δ r j) := by
  apply MulOpposite.unop_injective; ext f w
  have hsum : ∀ (S : Finset (Fin n)) (F : Fin n → AmbientRing R n),
      (MulOpposite.unop (∑ i ∈ S, F i)) f w = ∑ i ∈ S, (MulOpposite.unop (F i)) f w := fun S F ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MulOpposite.unop_add]
      exact congrArg (fun g : AmbientMod R n ↦ g w)
        (AddMonoidHom.add_apply (MulOpposite.unop (F a)) (MulOpposite.unop (∑ i ∈ S, F i)) f)
        |>.trans (congrArg ((MulOpposite.unop (F a)) f w + ·) ih)
  have hsum_unop :
      (MulOpposite.unop ((∑ i : Fin n, ambientX σ δ i * ambientScalar (σ r i j)) :
        AmbientRing R n)) f w =
      ∑ i : Fin n, (MulOpposite.unop ((ambientX σ δ i * ambientScalar (σ r i j)) :
        AmbientRing R n)) f w :=
    hsum Finset.univ fun i ↦ ambientX σ δ i * ambientScalar (σ r i j)
  change (MulOpposite.unop (ambientX σ δ j)) ((MulOpposite.unop (ambientScalar r)) f) w =
    (MulOpposite.unop ((∑ i : Fin n, ambientX σ δ i * ambientScalar (σ r i j)) :
      AmbientRing R n)) f w +
      (MulOpposite.unop (ambientScalar (δ r j))) f w
  rw [hsum_unop]
  have hsc : ∀ (a : R) (g : AmbientMod R n) (u : FreeMonoid (Fin n)),
      (MulOpposite.unop (ambientScalar a)) g u = g u * a := fun _ _ _ ↦ rfl
  have hsc_fun : (MulOpposite.unop (ambientScalar r)) f = fun u ↦ f u * r := rfl
  have hX : ∀ (k : Fin n) (g : AmbientMod R n) (u : FreeMonoid (Fin n)),
      (MulOpposite.unop (ambientX σ δ k)) g u =
        (match FreeMonoid.splitLast u with
          | none => 0
          | some (m, i) => σ (g m) i k) + δ (g u) k := fun _ _ _ ↦ rfl
  have hmul : ∀ (k : Fin n) (a : R) (g : AmbientMod R n) (u : FreeMonoid (Fin n)),
      (MulOpposite.unop ((ambientX σ δ k * ambientScalar a) : AmbientRing R n)) g u =
        ((match FreeMonoid.splitLast u with
          | none => 0
          | some (m, i) => σ (g m) i k) + δ (g u) k) * a := fun _ _ _ _ ↦ rfl
  simp only [hmul]
  rw [hX, hsc_fun, hsc]
  cases hw : FreeMonoid.splitLast w with
  | none =>
    simp [δ.map_mul_apply]
  | some p =>
    rcases p with ⟨m, k⟩
    simp only [δ.map_mul_apply, map_mul, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
    abel

private noncomputable def indicatorWord {R : Type u} [Ring R] {n : ℕ} (w : FreeMonoid (Fin n)) :
    AmbientMod R n := by
  classical exact fun u ↦ if u = w then 1 else 0

private lemma unop_ambientX_indicatorWord {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (w : FreeMonoid (Fin n)) (j : Fin n) :
    (MulOpposite.unop (ambientX σ δ j)) (indicatorWord w) =
      indicatorWord (w * FreeMonoid.of j) := by
  classical
  ext u
  have hδ : δ (indicatorWord w u) j = 0 := by
    by_cases huw : u = w <;> simp [indicatorWord, huw]
  change (match FreeMonoid.splitLast u with
    | none => 0
    | some (m, i) => σ (indicatorWord w m) i j) + δ (indicatorWord w u) j =
      indicatorWord (w * FreeMonoid.of j) u
  rw [hδ, add_zero]
  cases hu : FreeMonoid.splitLast u with
  | none =>
    rw [FreeMonoid.splitLast_eq_none_iff.mp hu]
    have hne : (1 : FreeMonoid (Fin n)) ≠ w * FreeMonoid.of j := fun heq ↦ by
      simpa [FreeMonoid.toList_mul] using
        congrArg (fun v : FreeMonoid (Fin n) ↦ v.toList.length) heq
    simp [indicatorWord, hne]
  | some p =>
    rcases p with ⟨m, i⟩
    rw [FreeMonoid.splitLast_eq_some_iff.mp hu]
    have hinj : m * FreeMonoid.of i = w * FreeMonoid.of j ↔ m = w ∧ i = j := by
      rw [← FreeMonoid.splitLast_eq_some_iff, FreeMonoid.splitLast_mul_of, Option.some.injEq,
        Prod.mk.injEq]
    by_cases hmw : m = w
    · subst hmw
      by_cases hij : i = j
      · subst hij; simp [indicatorWord]
      · have hne : ¬(m * FreeMonoid.of i = m * FreeMonoid.of j) := by simp [hinj, hij]
        simp [indicatorWord, hij, hne]
    · have hne : ¬(m * FreeMonoid.of i = w * FreeMonoid.of j) := by simp [hinj, hmw]
      simp [indicatorWord, hmw, hne]

private lemma unop_lift_ambientX_indicatorOne {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (w : FreeMonoid (Fin n)) :
    (MulOpposite.unop (FreeMonoid.lift (ambientX σ δ) w)) (indicatorWord 1) = indicatorWord w := by
  induction w using FreeMonoid.snoc_induction with
  | one => rfl
  | snoc m j ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, MulOpposite.unop_mul]
    change (MulOpposite.unop (ambientX σ δ j))
        ((MulOpposite.unop (FreeMonoid.lift (ambientX σ δ) m)) (indicatorWord 1)) =
      indicatorWord (m * FreeMonoid.of j)
    rw [ih, unop_ambientX_indicatorWord]

private noncomputable def ofCoeff {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ) :
    (FreeMonoid (Fin n) →₀ R) →+ AmbientRing R n :=
  Finsupp.liftAddHom fun w ↦
    { toFun := fun r ↦ FreeMonoid.lift (ambientX σ δ) w * ambientScalar r
      map_zero' := by simp
      map_add' := fun r s ↦ by rw [map_add, mul_add] }

private lemma ofCoeff_single {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (w : FreeMonoid (Fin n)) (r : R) :
    ofCoeff σ δ (Finsupp.single w r) = FreeMonoid.lift (ambientX σ δ) w * ambientScalar r := by
  simp [ofCoeff]

private lemma ofCoeff_eq_sum {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (c : FreeMonoid (Fin n) →₀ R) :
    ofCoeff σ δ c = c.sum fun w r ↦ FreeMonoid.lift (ambientX σ δ) w * ambientScalar r :=
  Finsupp.liftAddHom_apply _ c

private lemma unop_ofCoeff_indicatorOne {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (c : FreeMonoid (Fin n) →₀ R) (u : FreeMonoid (Fin n)) :
    (MulOpposite.unop (ofCoeff σ δ c)) (indicatorWord 1) u = c u := by
  classical
  let evalU : AmbientRing R n →+ R :=
    ⟨⟨fun a ↦ (MulOpposite.unop a) (indicatorWord 1) u, rfl⟩, fun _ _ ↦ rfl⟩
  change evalU (ofCoeff σ δ c) = c u
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg => rw [map_add, map_add, Finsupp.add_apply, ihf, ihg]
  | single w r =>
    have heval : evalU (ofCoeff σ δ (Finsupp.single w r)) = indicatorWord w u * r := by
      rw [ofCoeff_single]
      change ((MulOpposite.unop (FreeMonoid.lift (ambientX σ δ) w)) (indicatorWord 1)) u * r =
        indicatorWord w u * r
      rw [unop_lift_ambientX_indicatorOne]
    rw [heval]
    by_cases huw : u = w
    · subst huw; simp [indicatorWord]
    · simp [indicatorWord, huw]

private lemma ofCoeff_injective {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ) :
    Function.Injective (ofCoeff σ δ) := fun c₁ c₂ h ↦ by
  ext u; rw [← unop_ofCoeff_indicatorOne σ δ c₁ u, h, unop_ofCoeff_indicatorOne]

private lemma lift_ambientX_mul_mem_range {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (u : FreeMonoid (Fin n)) {a : AmbientRing R n} (ha : a ∈ (ofCoeff σ δ).range) :
    FreeMonoid.lift (ambientX σ δ) u * a ∈ (ofCoeff σ δ).range := by
  rcases ha with ⟨c, rfl⟩
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, mul_zero]; exact (ofCoeff σ δ).range.zero_mem
  | add f g ihf ihg => rw [map_add, mul_add]; exact (ofCoeff σ δ).range.add_mem ihf ihg
  | single w r =>
    rw [ofCoeff_single, ← mul_assoc, ← map_mul, ← ofCoeff_single]
    exact ⟨Finsupp.single (u * w) r, rfl⟩

private lemma mul_ambientScalar_mem_range {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    {a : AmbientRing R n} (ha : a ∈ (ofCoeff σ δ).range) (s : R) :
    a * ambientScalar s ∈ (ofCoeff σ δ).range := by
  rcases ha with ⟨c, rfl⟩
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, zero_mul]; exact (ofCoeff σ δ).range.zero_mem
  | add f g ihf ihg => rw [map_add, add_mul]; exact (ofCoeff σ δ).range.add_mem ihf ihg
  | single w r =>
    rw [ofCoeff_single, mul_assoc, ← map_mul, ← ofCoeff_single]
    exact ⟨Finsupp.single w (r * s), rfl⟩

private lemma ambientScalar_mul_lift_ambientX_mem_range {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)
    (r : R) (w : FreeMonoid (Fin n)) :
    ambientScalar r * FreeMonoid.lift (ambientX σ δ) w ∈ (ofCoeff σ δ).range := by
  induction w using FreeMonoid.inductionOn' generalizing r with
  | one => exact ⟨Finsupp.single 1 r, by simp [ofCoeff_single]⟩
  | of_mul j w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ← mul_assoc, ambientScalar_mul_ambientX, add_mul,
      Finset.sum_mul]
    refine (ofCoeff σ δ).range.add_mem (sum_mem fun i _ ↦ ?_) (ih (δ r j))
    rw [mul_assoc, ← FreeMonoid.lift_eval_of (ambientX σ δ) i]
    exact lift_ambientX_mul_mem_range σ δ (FreeMonoid.of i) (ih (σ r i j))

private noncomputable def ambientSubring {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ) :
    Subring (AmbientRing R n) where
  carrier := (ofCoeff σ δ).range
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨c₁, rfl⟩; rcases hb with ⟨c₂, rfl⟩
    induction c₁ using Finsupp.induction_linear with
    | zero => rw [map_zero, zero_mul]; exact (ofCoeff σ δ).range.zero_mem
    | add f g ihf ihg => rw [map_add, add_mul]; exact (ofCoeff σ δ).range.add_mem ihf ihg
    | single w₁ r₁ =>
      induction c₂ using Finsupp.induction_linear with
      | zero => rw [map_zero, mul_zero]; exact (ofCoeff σ δ).range.zero_mem
      | add f g ihf ihg => rw [map_add, mul_add]; exact (ofCoeff σ δ).range.add_mem ihf ihg
      | single w₂ r₂ =>
        rw [ofCoeff_single, ofCoeff_single]
        have hmid : FreeMonoid.lift (ambientX σ δ) w₁ *
            (ambientScalar r₁ * FreeMonoid.lift (ambientX σ δ) w₂) * ambientScalar r₂ =
            (FreeMonoid.lift (ambientX σ δ) w₁ * ambientScalar r₁) *
              (FreeMonoid.lift (ambientX σ δ) w₂ * ambientScalar r₂) := by simp [mul_assoc]
        rw [← hmid]
        exact mul_ambientScalar_mem_range σ δ
          (lift_ambientX_mul_mem_range σ δ w₁
            (ambientScalar_mul_lift_ambientX_mem_range σ δ r₁ w₂)) r₂
  one_mem' := ⟨Finsupp.single 1 1, by simp [ofCoeff_single]⟩
  add_mem' ha hb := (ofCoeff σ δ).range.add_mem ha hb
  zero_mem' := (ofCoeff σ δ).range.zero_mem
  neg_mem' ha := (ofCoeff σ δ).range.neg_mem ha

end ExistenceConstruction

/-- Canonical skew free ring extension $R\langle X_1, \dots, X_n; \sigma, \delta \rangle$ of a
unital associative ring `R` associated to a matrix twist `σ : R →+* Matrix (Fin n) (Fin n) R` and
a matrix right `σ`-derivation `δ : MatrixRightSigmaDerivation σ`, constructed unconditionally inside
`(AddMonoid.End (FreeMonoid (Fin n) → R))ᵐᵒᵖ`. -/
def SkewFreeExtension {R : Type u} [Ring R] {n : ℕ}
    (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ) : Type u :=
  ↥(ambientSubring σ δ)

namespace SkewFreeExtension

section RingAndCoeff

variable {R : Type u} [Ring R] {n : ℕ}

private noncomputable def val {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ}
    (s : SkewFreeExtension σ δ) : ↥(ambientSubring σ δ) :=
  s

private noncomputable def ofVal {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ}
    (s : ↥(ambientSubring σ δ)) : SkewFreeExtension σ δ :=
  s

private lemma val_injective {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} :
    Function.Injective (val : SkewFreeExtension σ δ → ↥(ambientSubring σ δ)) :=
  fun _ _ h ↦ h

/-- Unital associative ring structure on `SkewFreeExtension σ δ`, holding unconditionally for any
unital associative ring `R`. -/
@[no_expose] noncomputable instance instRing {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} : Ring (SkewFreeExtension σ δ) :=
  inferInstanceAs (Ring ↥(ambientSubring σ δ))

/-- `SkewFreeExtension σ δ` is inhabited by `0`. -/
@[no_expose] noncomputable instance instInhabited {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} : Inhabited (SkewFreeExtension σ δ) := ⟨0⟩

variable (σ : R →+* Matrix (Fin n) (Fin n) R) (δ : MatrixRightSigmaDerivation σ)

private lemma val_coe_finset_sum {ι : Type*} (S : Finset ι) (F : ι → SkewFreeExtension σ δ) :
    ((∑ i ∈ S, F i).val : AmbientRing R n) = ∑ i ∈ S, ((F i).val : AmbientRing R n) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Subring.coe_zero (ambientSubring σ δ)).symm
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : (F a + ∑ i ∈ S, F i).val = (F a).val + (∑ i ∈ S, F i).val := rfl
    rw [hadd, Subring.coe_add, ih]

/-- Canonical scalar ring homomorphism `R →+* SkewFreeExtension σ δ`. -/
noncomputable def scalar : R →+* SkewFreeExtension σ δ where
  toFun r := ofVal ⟨ambientScalar r, ⟨Finsupp.single 1 r, by simp [ofCoeff_single]⟩⟩
  map_one' := val_injective (Subtype.ext (map_one ambientScalar))
  map_mul' r s := val_injective (Subtype.ext (map_mul ambientScalar r s))
  map_zero' := val_injective (Subtype.ext (map_zero ambientScalar))
  map_add' r s := val_injective (Subtype.ext (map_add ambientScalar r s))

/-- Canonical noncommuting indeterminates `X σ δ : Fin n → SkewFreeExtension σ δ`. -/
noncomputable def X (j : Fin n) : SkewFreeExtension σ δ :=
  ofVal ⟨ambientX σ δ j, ⟨Finsupp.single (FreeMonoid.of j) 1, by simp [ofCoeff_single]⟩⟩

private lemma val_coe_lift_X (w : FreeMonoid (Fin n)) :
    ((FreeMonoid.lift (X σ δ) w).val : AmbientRing R n) = FreeMonoid.lift (ambientX σ δ) w := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [map_one, map_one]
    exact Subring.coe_one (ambientSubring σ δ)
  | of_mul j w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, map_mul, FreeMonoid.lift_eval_of]
    have hmul : (X σ δ j * FreeMonoid.lift (X σ δ) w).val =
        (X σ δ j).val * (FreeMonoid.lift (X σ δ) w).val := rfl
    rw [hmul, Subring.coe_mul, ih]; rfl

/-- Right-coefficient monomial `FreeMonoid.lift (X σ δ) w * scalar σ δ r` in
`SkewFreeExtension σ δ`. -/
noncomputable def monomial (w : FreeMonoid (Fin n)) (r : R) : SkewFreeExtension σ δ :=
  FreeMonoid.lift (X σ δ) w * scalar σ δ r

/-- Definitional unfolding of `SkewFreeExtension.monomial`. -/
theorem monomial_def (w : FreeMonoid (Fin n)) (r : R) :
    monomial σ δ w r = FreeMonoid.lift (X σ δ) w * scalar σ δ r := by rfl

/-- Additive isomorphism `SkewFreeExtension σ δ ≃+ (FreeMonoid (Fin n) →₀ R)` extracting the unique
finitely supported right-coefficient family of every element. -/
noncomputable def rightCoeff :
    SkewFreeExtension σ δ ≃+ (FreeMonoid (Fin n) →₀ R) :=
  (AddEquiv.ofBijective
    ({ toFun := fun c ↦ (ofVal ⟨ofCoeff σ δ c, ⟨c, rfl⟩⟩ : SkewFreeExtension σ δ)
       map_zero' := val_injective (Subtype.ext (map_zero (ofCoeff σ δ)))
       map_add' := fun c₁ c₂ ↦ val_injective (Subtype.ext (map_add (ofCoeff σ δ) c₁ c₂)) } :
      (FreeMonoid (Fin n) →₀ R) →+ SkewFreeExtension σ δ)
    ⟨fun _ _ h ↦ ofCoeff_injective σ δ (congrArg (fun s : SkewFreeExtension σ δ ↦ s.val.1) h),
      fun s ↦ let ⟨c, hc⟩ := s.val.2; ⟨c, val_injective (Subtype.ext hc)⟩⟩).symm

/-- Inverse evaluation of `rightCoeff` reconstructs `c.sum (monomial σ δ)`. -/
@[simp, grind =] theorem rightCoeff_symm_apply (c : FreeMonoid (Fin n) →₀ R) :
    (rightCoeff σ δ).symm c = c.sum fun w r ↦ monomial σ δ w r := by
  apply val_injective; ext1
  change ofCoeff σ δ c = ((c.sum fun w r ↦ monomial σ δ w r).val : AmbientRing R n)
  rw [ofCoeff_eq_sum, Finsupp.sum, Finsupp.sum, val_coe_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hmul : (monomial σ δ w (c w)).val =
      (FreeMonoid.lift (X σ δ) w).val * (scalar σ δ (c w)).val := rfl
  rw [hmul, Subring.coe_mul, val_coe_lift_X]; rfl

/-- Every element of `SkewFreeExtension σ δ` is the `Finsupp.sum` of its right-coefficient
monomials. -/
theorem sum_rightCoeff (s : SkewFreeExtension σ δ) :
    ((rightCoeff σ δ s).sum fun w r ↦ monomial σ δ w r) = s := by
  rw [← rightCoeff_symm_apply, AddEquiv.symm_apply_apply]

@[ext] theorem ext {σ : R →+* Matrix (Fin n) (Fin n) R} {δ : MatrixRightSigmaDerivation σ}
    {s₁ s₂ : SkewFreeExtension σ δ}
    (h : ∀ w : FreeMonoid (Fin n), rightCoeff σ δ s₁ w = rightCoeff σ δ s₂ w) : s₁ = s₂ :=
  (rightCoeff σ δ).injective (Finsupp.ext h)

@[simp, grind =] theorem rightCoeff_monomial (w : FreeMonoid (Fin n)) (r : R) :
    rightCoeff σ δ (monomial σ δ w r) = Finsupp.single w r := by
  apply (rightCoeff σ δ).symm.injective
  rw [AddEquiv.symm_apply_apply, rightCoeff_symm_apply,
    Finsupp.sum_single_index (by simp [monomial_def])]

@[simp, grind =] theorem monomial_zero (w : FreeMonoid (Fin n)) : monomial σ δ w 0 = 0 := by
  simp [monomial_def]

/-- `monomial σ δ w (r + s) = monomial σ δ w r + monomial σ δ w s`. -/
theorem monomial_add (w : FreeMonoid (Fin n)) (r s : R) :
    monomial σ δ w (r + s) = monomial σ δ w r + monomial σ δ w s := by
  rw [monomial_def, map_add, mul_add, ← monomial_def, ← monomial_def]

@[simp, grind =] theorem monomial_one_left (r : R) : monomial σ δ 1 r = scalar σ δ r := by
  simp [monomial_def]

@[simp, grind =] theorem monomial_one_right (w : FreeMonoid (Fin n)) :
    monomial σ δ w 1 = FreeMonoid.lift (X σ δ) w := by simp [monomial_def]

@[simp, grind =] theorem rightCoeff_scalar (r : R) :
    rightCoeff σ δ (scalar σ δ r) = Finsupp.single 1 r := by
  rw [← monomial_one_left, rightCoeff_monomial]

@[simp, grind =] theorem rightCoeff_one : rightCoeff σ δ 1 = Finsupp.single 1 1 := by
  rw [← map_one (scalar σ δ), rightCoeff_scalar]

@[simp, grind =] theorem rightCoeff_lift_X (w : FreeMonoid (Fin n)) :
    rightCoeff σ δ (FreeMonoid.lift (X σ δ) w) = Finsupp.single w 1 := by
  rw [← monomial_one_right, rightCoeff_monomial]

@[simp, grind =] theorem rightCoeff_X (j : Fin n) :
    rightCoeff σ δ (X σ δ j) = Finsupp.single (FreeMonoid.of j) 1 := by
  simpa using rightCoeff_lift_X σ δ (FreeMonoid.of j)

@[simp, grind =] theorem lift_X_mul_monomial (u w : FreeMonoid (Fin n)) (r : R) :
    FreeMonoid.lift (X σ δ) u * monomial σ δ w r = monomial σ δ (u * w) r := by
  rw [monomial_def, monomial_def, ← mul_assoc, ← map_mul]

@[simp, grind =] theorem X_mul_monomial (j : Fin n) (w : FreeMonoid (Fin n)) (r : R) :
    X σ δ j * monomial σ δ w r = monomial σ δ (FreeMonoid.of j * w) r := by
  rw [← FreeMonoid.lift_eval_of (X σ δ) j, lift_X_mul_monomial]

@[simp, grind =] theorem monomial_mul_scalar (w : FreeMonoid (Fin n)) (r s : R) :
    monomial σ δ w r * scalar σ δ s = monomial σ δ w (r * s) := by
  rw [monomial_def, monomial_def, mul_assoc, ← map_mul]

@[simp, grind =] theorem rightCoeff_mul_scalar (a : SkewFreeExtension σ δ) (r : R)
    (w : FreeMonoid (Fin n)) :
    rightCoeff σ δ (a * scalar σ δ r) w = rightCoeff σ δ a w * r := by
  conv_lhs => rw [← sum_rightCoeff σ δ a]
  set c := rightCoeff σ δ a
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
    rw [Finsupp.sum_add_index' (fun _ ↦ monomial_zero σ δ _) (fun _ _ _ ↦ monomial_add σ δ _ _ _),
      add_mul, map_add, Finsupp.add_apply, Finsupp.add_apply, add_mul, ihf, ihg]
  | single u s =>
    rw [Finsupp.sum_single_index (monomial_zero σ δ u), monomial_mul_scalar, rightCoeff_monomial]
    by_cases hwu : w = u
    · subst hwu; simp
    · rw [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwu, zero_mul]

/-- Unconditional faithfulness of `scalar σ δ : R →+* SkewFreeExtension σ δ`. -/
theorem scalar_injective : Function.Injective (scalar σ δ) := fun r₁ r₂ h ↦ by
  have hc := congrArg (fun s ↦ rightCoeff σ δ s 1) h
  rw [rightCoeff_scalar, rightCoeff_scalar, Finsupp.single_eq_same, Finsupp.single_eq_same] at hc
  exact hc

@[simp, grind =] theorem monomial_eq_zero_iff {w : FreeMonoid (Fin n)} {r : R} :
    monomial σ δ w r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ by rw [hr, monomial_zero]⟩
  have hc := congrArg (fun s ↦ rightCoeff σ δ s w) h
  rw [rightCoeff_monomial, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at hc
  exact hc

/-- `(rightCoeff σ δ s).support` is nonempty iff `s ≠ 0`. -/
theorem rightCoeff_support_nonempty_iff {s : SkewFreeExtension σ δ} :
    (rightCoeff σ δ s).support.Nonempty ↔ s ≠ 0 := by
  rw [Finsupp.support_nonempty_iff, ne_eq, AddEquiv.map_eq_zero_iff]

/-- Matrix skew-commutation law in `SkewFreeExtension σ δ`:
`scalar σ δ r * X σ δ j = (∑ i, X σ δ i * scalar σ δ (σ r i j)) + scalar σ δ (δ r j)`. -/
@[simp, grind =] theorem scalar_mul_X (j : Fin n) (r : R) :
    scalar σ δ r * X σ δ j =
      (∑ i : Fin n, X σ δ i * scalar σ δ (σ r i j)) + scalar σ δ (δ r j) := by
  apply val_injective; ext1
  have hl : (scalar σ δ r * X σ δ j).val = (scalar σ δ r).val * (X σ δ j).val := rfl
  have hr : ((∑ i : Fin n, X σ δ i * scalar σ δ (σ r i j)) + scalar σ δ (δ r j)).val =
      (∑ i : Fin n, X σ δ i * scalar σ δ (σ r i j)).val + (scalar σ δ (δ r j)).val := rfl
  change ((scalar σ δ r * X σ δ j).val : AmbientRing R n) =
    (((∑ i : Fin n, X σ δ i * scalar σ δ (σ r i j)) + scalar σ δ (δ r j)).val : AmbientRing R n)
  rw [hl, Subring.coe_mul, hr, Subring.coe_add, val_coe_finset_sum]
  have hsum : (∑ i : Fin n, ((X σ δ i * scalar σ δ (σ r i j)).val : AmbientRing R n)) =
      ∑ i : Fin n, ambientX σ δ i * ambientScalar (σ r i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (X σ δ i * scalar σ δ (σ r i j)).val =
        (X σ δ i).val * (scalar σ δ (σ r i j)).val := rfl
    rw [hmul, Subring.coe_mul]; rfl
  rw [hsum]
  exact ambientScalar_mul_ambientX σ δ j r

/-- `SkewFreeExtension σ δ` is nontrivial iff `R` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (SkewFreeExtension σ δ) ↔ Nontrivial R :=
  ⟨fun _ ↦ (scalar σ δ).domain_nontrivial, fun _ ↦
    ⟨⟨0, 1, fun h ↦ zero_ne_one <| scalar_injective σ δ <|
      by rw [map_zero, map_one]; exact h⟩⟩⟩

/-- When `R` is nontrivial, `SkewFreeExtension σ δ` is nontrivial. -/
instance instNontrivial {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} [Nontrivial R] : Nontrivial (SkewFreeExtension σ δ) :=
  (nontrivial_iff σ δ).mpr inferInstance

/-- Over any nontrivial ring `R`, `(SkewFreeExtension σ δ, scalar σ δ, X σ δ)` satisfies
`IsSkewFreeExtension σ δ`. -/
instance instIsSkewFreeExtension [Nontrivial R] :
    IsSkewFreeExtension σ δ (scalar σ δ) (X σ δ) where
  lift_injective w₁ w₂ h := by
    have hc := congrArg (fun s ↦ rightCoeff σ δ s w₁) h
    rw [rightCoeff_lift_X, rightCoeff_lift_X, Finsupp.single_eq_same] at hc
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne] at hc
    exact one_ne_zero hc
  existsUnique_repr s := by
    refine ⟨rightCoeff σ δ s, (sum_rightCoeff σ δ s).symm, fun c hc ↦ ?_⟩
    apply (rightCoeff σ δ).symm.injective
    rw [AddEquiv.symm_apply_apply, rightCoeff_symm_apply]
    exact hc.symm
  comm_X := scalar_mul_X σ δ

end RingAndCoeff

/-! ### 2. Universal property and uniqueness -/

section UniversalProperty

variable {R : Type u} {T : Type w} [Ring R] [Ring T] {n : ℕ}
  {σ : R →+* Matrix (Fin n) (Fin n) R} {δ : MatrixRightSigmaDerivation σ}

/-- Homomorphism extensionality out of `SkewFreeExtension σ δ`: two ring homomorphisms `f, g` agree
iff they agree on `scalar σ δ r` for all `r : R` and on `X σ δ j` for all `j : Fin n`. -/
@[ext] theorem hom_ext {f g : SkewFreeExtension σ δ →+* T}
    (hscalar : ∀ r : R, f (scalar σ δ r) = g (scalar σ δ r))
    (hX : ∀ j : Fin n, f (X σ δ j) = g (X σ δ j)) : f = g := by
  have hlift : ∀ w : FreeMonoid (Fin n),
      f (FreeMonoid.lift (X σ δ) w) = g (FreeMonoid.lift (X σ δ) w) := fun w ↦ by
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul j w ih => simp [map_mul, hX j, ih]
  ext s
  rw [← sum_rightCoeff σ δ s, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [monomial_def, map_mul, map_mul, hlift w, hscalar]

/-- Universal lifting homomorphism `SkewFreeExtension σ δ →+* T` associated to `φ : R →+* T` and
`y : Fin n → T` satisfying `φ r * y j = (∑ i, y i * φ (σ r i j)) + φ (δ r j)`, valid unconditionally
over any ring `R`. -/
noncomputable def lift (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j)) :
    SkewFreeExtension σ δ →+* T := by
  let Φ : SkewFreeExtension σ δ →+ T :=
    (Finsupp.liftAddHom fun w ↦
      { toFun := fun r ↦ FreeMonoid.lift y w * φ r
        map_zero' := by simp
        map_add' := fun r s ↦ by rw [map_add, mul_add] }).comp (rightCoeff σ δ).toAddMonoidHom
  have hmon : ∀ (w : FreeMonoid (Fin n)) (r : R),
      Φ (monomial σ δ w r) = FreeMonoid.lift y w * φ r := fun w r ↦ by simp [Φ]
  have hX_mul : ∀ (u : FreeMonoid (Fin n)) (s : SkewFreeExtension σ δ),
      Φ (FreeMonoid.lift (X σ δ) u * s) = FreeMonoid.lift y u * Φ s := fun u s ↦ by
    rw [← sum_rightCoeff σ δ s]
    set c := rightCoeff σ δ s
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g ihf ihg =>
      rw [Finsupp.sum_add_index' (fun _ ↦ monomial_zero σ δ _) (fun _ _ _ ↦ monomial_add σ δ _ _ _),
        mul_add, map_add, map_add, ihf, ihg, mul_add]
    | single w r =>
      rw [Finsupp.sum_single_index (monomial_zero σ δ w), lift_X_mul_monomial, hmon, hmon,
        map_mul, mul_assoc]
  have hscalar_mul_mon : ∀ (w : FreeMonoid (Fin n)) (r s : R),
      Φ (scalar σ δ r * monomial σ δ w s) = φ r * Φ (monomial σ δ w s) := fun w ↦ by
    induction w using FreeMonoid.inductionOn' with
    | one =>
      intro r s
      rw [monomial_one_left, ← map_mul, ← monomial_one_left, ← monomial_one_left σ δ s,
        hmon, hmon, map_one, one_mul, one_mul, map_mul]
    | of_mul j w ih =>
      intro r s
      rw [← X_mul_monomial σ δ j w s, ← mul_assoc, scalar_mul_X, add_mul, Finset.sum_mul,
        map_add, map_sum]
      have hsum_eq : (∑ i : Fin n, Φ (X σ δ i * scalar σ δ (σ r i j) * monomial σ δ w s)) =
          ∑ i : Fin n, y i * (φ (σ r i j) * Φ (monomial σ δ w s)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_assoc, ← FreeMonoid.lift_eval_of (X σ δ) i, hX_mul, FreeMonoid.lift_eval_of,
            ih (σ r i j) s]
      rw [hsum_eq, ih (δ r j) s]
      have hrhs : (∑ i : Fin n, y i * (φ (σ r i j) * Φ (monomial σ δ w s))) +
            φ (δ r j) * Φ (monomial σ δ w s) =
          ((∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j)) * Φ (monomial σ δ w s) := by
        rw [add_mul, Finset.sum_mul]; simp [mul_assoc]
      rw [hrhs, ← hcomm j r, mul_assoc, ← FreeMonoid.lift_eval_of y j, ← hX_mul,
        FreeMonoid.lift_eval_of]
  have hscalar_mul : ∀ (r : R) (s : SkewFreeExtension σ δ),
      Φ (scalar σ δ r * s) = φ r * Φ s := fun r s ↦ by
    rw [← sum_rightCoeff σ δ s]
    set c := rightCoeff σ δ s
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g ihf ihg =>
      rw [Finsupp.sum_add_index' (fun _ ↦ monomial_zero σ δ _) (fun _ _ _ ↦ monomial_add σ δ _ _ _),
        mul_add, map_add, map_add, ihf, ihg, mul_add]
    | single w t => rw [Finsupp.sum_single_index (monomial_zero σ δ w), hscalar_mul_mon]
  refine RingHom.mk (MonoidHom.mk (OneHom.mk Φ ?_) fun s₁ s₂ ↦ ?_) Φ.map_zero Φ.map_add
  · change Φ 1 = 1
    rw [← map_one (scalar σ δ), ← monomial_one_left, hmon, map_one, map_one, mul_one]
  · change Φ (s₁ * s₂) = Φ s₁ * Φ s₂
    rw [← sum_rightCoeff σ δ s₁]
    set c₁ := rightCoeff σ δ s₁
    induction c₁ using Finsupp.induction_linear with
    | zero => simp
    | add f g ihf ihg =>
      rw [Finsupp.sum_add_index' (fun _ ↦ monomial_zero σ δ _) (fun _ _ _ ↦ monomial_add σ δ _ _ _),
        add_mul, map_add, map_add, ihf, ihg, add_mul]
    | single w₁ r₁ =>
      rw [Finsupp.sum_single_index (monomial_zero σ δ w₁), monomial_def, mul_assoc, hX_mul,
        hscalar_mul, ← mul_assoc, ← monomial_def, hmon]

/-- Explicit formula for `SkewFreeExtension.lift` in terms of `rightCoeff`. -/
theorem lift_apply (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (s : SkewFreeExtension σ δ) :
    lift φ y hcomm s = (rightCoeff σ δ s).sum fun w r ↦ FreeMonoid.lift y w * φ r :=
  Finsupp.liftAddHom_apply _ (rightCoeff σ δ s)

@[simp, grind =] theorem lift_monomial (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (w : FreeMonoid (Fin n)) (r : R) :
    lift φ y hcomm (monomial σ δ w r) = FreeMonoid.lift y w * φ r := by
  rw [lift_apply, rightCoeff_monomial, Finsupp.sum_single_index (by simp)]

@[simp, grind =] theorem lift_scalar (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (r : R) : lift φ y hcomm (scalar σ δ r) = φ r := by
  rw [← monomial_one_left, lift_monomial, map_one, one_mul]

@[simp, grind =] theorem lift_X (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (j : Fin n) : lift φ y hcomm (X σ δ j) = y j := by
  simpa using lift_monomial φ y hcomm (FreeMonoid.of j) 1

@[simp, grind =] theorem lift_lift_X (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (w : FreeMonoid (Fin n)) :
    lift φ y hcomm (FreeMonoid.lift (X σ δ) w) = FreeMonoid.lift y w := by
  rw [← monomial_one_right, lift_monomial, map_one, mul_one]

/-- Uniqueness of `SkewFreeExtension.lift`. -/
theorem lift_unique {f : SkewFreeExtension σ δ →+* T} {φ : R →+* T} {y : Fin n → T}
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (hscalar : ∀ r : R, f (scalar σ δ r) = φ r) (hX : ∀ j : Fin n, f (X σ δ j) = y j) :
    f = lift φ y hcomm :=
  hom_ext (fun r ↦ (hscalar r).trans (lift_scalar φ y hcomm r).symm)
    (fun j ↦ (hX j).trans (lift_X φ y hcomm j).symm)

variable (σ δ T) in
/-- Bundled universal-property bijection between skew-commuting pairs `(φ, y)` in `T` and ring
homomorphisms `SkewFreeExtension σ δ →+* T`. -/
noncomputable def liftEquiv :
    {p : (R →+* T) × (Fin n → T) //
      ∀ (j : Fin n) (r : R),
        p.1 r * p.2 j = (∑ i : Fin n, p.2 i * p.1 (σ r i j)) + p.1 (δ r j)} ≃
      (SkewFreeExtension σ δ →+* T) where
  toFun p := lift p.1.1 p.1.2 p.2
  invFun f := ⟨(f.comp (scalar σ δ), f ∘ X σ δ), fun j r ↦ by
    simpa only [map_mul, map_add, map_sum, RingHom.comp_apply, Function.comp_apply] using
      congrArg f (scalar_mul_X σ δ j r)⟩
  left_inv p := by
    ext1; exact Prod.ext (by ext r; exact lift_scalar p.1.1 p.1.2 p.2 r)
      (by ext j; exact lift_X p.1.1 p.1.2 p.2 j)
  right_inv _ := (lift_unique _ (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

end UniversalProperty

end SkewFreeExtension

namespace IsSkewFreeExtension

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T] {n : ℕ}
  {σ : R →+* Matrix (Fin n) (Fin n) R} {δ : MatrixRightSigmaDerivation σ}
  {ι : R →+* S} {x : Fin n → S}

private noncomputable def coeffToExtHom (ι : R →+* S) (x : Fin n → S) :
    (FreeMonoid (Fin n) →₀ R) →+ S :=
  Finsupp.liftAddHom (M := R) (N := S) fun w ↦
    { toFun := fun r ↦ FreeMonoid.lift x w * ι r
      map_zero' := by simp
      map_add' := fun r s ↦ by rw [map_add, mul_add] }

private lemma coeffToExtHom_apply (ι : R →+* S) (x : Fin n → S) (c : FreeMonoid (Fin n) →₀ R) :
    coeffToExtHom ι x c = c.sum fun w r ↦ FreeMonoid.lift x w * ι r :=
  Finsupp.liftAddHom_apply _ c

/-- Additive equivalence `S ≃+ (FreeMonoid (Fin n) →₀ R)` induced by `IsSkewFreeExtension`. -/
noncomputable def rightCoeffEquiv (h : IsSkewFreeExtension σ δ ι x) :
    S ≃+ (FreeMonoid (Fin n) →₀ R) :=
  (AddEquiv.ofBijective (coeffToExtHom ι x)
    ⟨fun c₁ c₂ heq ↦ by
      obtain ⟨c, _, huniq⟩ := h.existsUnique_repr (coeffToExtHom ι x c₁)
      have hc₁ : c₁ = c := huniq c₁ (coeffToExtHom_apply ι x c₁)
      have hc₂ : c₂ = c := huniq c₂ ((heq.trans (coeffToExtHom_apply ι x c₂)))
      exact hc₁.trans hc₂.symm,
      fun s ↦ by
        obtain ⟨c, hc, _⟩ := h.existsUnique_repr s
        exact ⟨c, (coeffToExtHom_apply ι x c).trans hc.symm⟩⟩).symm

/-- Canonical ring isomorphism `S ≃+* SkewFreeExtension σ δ` from any `(S, ι, x)` satisfying
`IsSkewFreeExtension σ δ ι x` to the canonical model, valid unconditionally without
`[Nontrivial R]`. -/
noncomputable def equivSkewFreeExtension (h : IsSkewFreeExtension σ δ ι x) :
    S ≃+* SkewFreeExtension σ δ := by
  let g : SkewFreeExtension σ δ →+* S := SkewFreeExtension.lift ι x h.comm_X
  have hg_eq : (g : SkewFreeExtension σ δ → S) =
      h.rightCoeffEquiv.symm ∘ SkewFreeExtension.rightCoeff σ δ := funext fun s ↦ by
    change SkewFreeExtension.lift ι x h.comm_X s =
      coeffToExtHom ι x (SkewFreeExtension.rightCoeff σ δ s)
    rw [SkewFreeExtension.lift_apply, coeffToExtHom_apply]
  have hbij : Function.Bijective g := by
    rw [hg_eq]
    exact h.rightCoeffEquiv.symm.bijective.comp (SkewFreeExtension.rightCoeff σ δ).bijective
  exact (RingEquiv.ofBijective g hbij).symm

@[simp, grind =] theorem equivSkewFreeExtension_symm_scalar (h : IsSkewFreeExtension σ δ ι x)
    (r : R) : h.equivSkewFreeExtension.symm (SkewFreeExtension.scalar σ δ r) = ι r :=
  SkewFreeExtension.lift_scalar ι x h.comm_X r

@[simp, grind =] theorem equivSkewFreeExtension_symm_X (h : IsSkewFreeExtension σ δ ι x)
    (j : Fin n) : h.equivSkewFreeExtension.symm (SkewFreeExtension.X σ δ j) = x j :=
  SkewFreeExtension.lift_X ι x h.comm_X j

/-- `equivSkewFreeExtension` maps `ι r` to `scalar σ δ r`. -/
theorem equivSkewFreeExtension_scalar (h : IsSkewFreeExtension σ δ ι x) (r : R) :
    h.equivSkewFreeExtension (ι r) = SkewFreeExtension.scalar σ δ r :=
  h.equivSkewFreeExtension.symm.injective (by simp)

/-- `equivSkewFreeExtension` maps `x j` to `X σ δ j`. -/
theorem equivSkewFreeExtension_X (h : IsSkewFreeExtension σ δ ι x) (j : Fin n) :
    h.equivSkewFreeExtension (x j) = SkewFreeExtension.X σ δ j :=
  h.equivSkewFreeExtension.symm.injective (by simp)

/-- Homomorphism extensionality out of any skew free extension `(S, ι, x)`. -/
theorem hom_ext (h : IsSkewFreeExtension σ δ ι x) {f g : S →+* T}
    (hscalar : ∀ r : R, f (ι r) = g (ι r)) (hX : ∀ j : Fin n, f (x j) = g (x j)) : f = g := by
  have heq : f.comp h.equivSkewFreeExtension.symm.toRingHom =
      g.comp h.equivSkewFreeExtension.symm.toRingHom :=
    SkewFreeExtension.hom_ext (by simp [hscalar]) (by simp [hX])
  ext s
  simpa using congrArg (fun k : SkewFreeExtension σ δ →+* T ↦ k (h.equivSkewFreeExtension s)) heq

/-- Universal lifting homomorphism `S →+* T` out of any skew free extension `(S, ι, x)`. -/
noncomputable def lift (h : IsSkewFreeExtension σ δ ι x) (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j)) :
    S →+* T :=
  (SkewFreeExtension.lift φ y hcomm).comp h.equivSkewFreeExtension.toRingHom

/-- `IsSkewFreeExtension.lift` sends `ι r` to `φ r`. -/
theorem lift_scalar (h : IsSkewFreeExtension σ δ ι x) (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (r : R) : h.lift φ y hcomm (ι r) = φ r := by
  simp [lift, h.equivSkewFreeExtension_scalar r]

/-- `IsSkewFreeExtension.lift` sends `x j` to `y j`. -/
theorem lift_X (h : IsSkewFreeExtension σ δ ι x) (φ : R →+* T) (y : Fin n → T)
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (j : Fin n) : h.lift φ y hcomm (x j) = y j := by
  simp [lift, h.equivSkewFreeExtension_X j]

/-- Uniqueness of `IsSkewFreeExtension.lift`. -/
theorem lift_unique (h : IsSkewFreeExtension σ δ ι x) {f : S →+* T} {φ : R →+* T} {y : Fin n → T}
    (hcomm : ∀ (j : Fin n) (r : R), φ r * y j = (∑ i : Fin n, y i * φ (σ r i j)) + φ (δ r j))
    (hscalar : ∀ r : R, f (ι r) = φ r) (hX : ∀ j : Fin n, f (x j) = y j) :
    f = h.lift φ y hcomm :=
  h.hom_ext (fun r ↦ (hscalar r).trans (h.lift_scalar φ y hcomm r).symm)
    (fun j ↦ (hX j).trans (h.lift_X φ y hcomm j).symm)

/-- Unique generator-preserving ring isomorphism `S ≃+* T` between any two skew free extensions of
`R` for `(σ, δ)`. -/
noncomputable def ringEquiv {ιT : R →+* T} {y : Fin n → T}
    (hS : IsSkewFreeExtension σ δ ι x) (hT : IsSkewFreeExtension σ δ ιT y) : S ≃+* T :=
  hS.equivSkewFreeExtension.trans hT.equivSkewFreeExtension.symm

/-- `ringEquiv` sends `ι r` to `ιT r`. -/
theorem ringEquiv_scalar {ιT : R →+* T} {y : Fin n → T}
    (hS : IsSkewFreeExtension σ δ ι x) (hT : IsSkewFreeExtension σ δ ιT y) (r : R) :
    hS.ringEquiv hT (ι r) = ιT r := by simp [ringEquiv, hS.equivSkewFreeExtension_scalar r]

/-- `ringEquiv` sends `x j` to `y j`. -/
theorem ringEquiv_X {ιT : R →+* T} {y : Fin n → T}
    (hS : IsSkewFreeExtension σ δ ι x) (hT : IsSkewFreeExtension σ δ ιT y) (j : Fin n) :
    hS.ringEquiv hT (x j) = y j := by simp [ringEquiv, hS.equivSkewFreeExtension_X j]

@[simp] theorem ringEquiv_symm {ιT : R →+* T} {y : Fin n → T}
    (hS : IsSkewFreeExtension σ δ ι x) (hT : IsSkewFreeExtension σ δ ιT y) :
    (hS.ringEquiv hT).symm = hT.ringEquiv hS := by ext s; rfl

end IsSkewFreeExtension

/-- Universal isomorphism characterization of `IsSkewFreeExtension` over any nontrivial ring `R`:
`(S, ι, x)` is a skew free extension for `(σ, δ)` iff there exists a ring isomorphism
`e : SkewFreeExtension σ δ ≃+* S` sending `scalar σ δ` to `ι` and `X σ δ` to `x`. -/
theorem isSkewFreeExtension_iff_exists_ringEquiv {R : Type u} {S : Type v} [Ring R]
    [Nontrivial R] [Ring S] {n : ℕ} (σ : R →+* Matrix (Fin n) (Fin n) R)
    (δ : MatrixRightSigmaDerivation σ) (ι : R →+* S) (x : Fin n → S) :
    IsSkewFreeExtension σ δ ι x ↔
      ∃ e : SkewFreeExtension σ δ ≃+* S,
        e.toRingHom.comp (SkewFreeExtension.scalar σ δ) = ι ∧
          ∀ j : Fin n, e (SkewFreeExtension.X σ δ j) = x j := by
  refine ⟨fun h ↦ ⟨h.equivSkewFreeExtension.symm, ?_, fun j ↦ h.equivSkewFreeExtension_symm_X j⟩,
    fun ⟨e, hι, hx⟩ ↦ ?_⟩
  · ext r; exact h.equivSkewFreeExtension_symm_scalar r
  · have htrans := (SkewFreeExtension.instIsSkewFreeExtension σ δ).of_ringEquiv e
    have hx' : (e ∘ SkewFreeExtension.X σ δ) = x := funext hx
    rwa [hι, hx'] at htrans

/-! ### 3. Concrete noncommutative `2 × 2` integer matrix witnesses -/

namespace SkewFreeExtension

private def swapPermMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0

private lemma swapPermMatrix_mul_self :
    swapPermMatrix * swapPermMatrix = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private def swapConjEndo : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℤ where
  toFun A := swapPermMatrix * A * swapPermMatrix
  map_one' := by rw [mul_one, swapPermMatrix_mul_self]
  map_mul' A B := by
    calc
      swapPermMatrix * (A * B) * swapPermMatrix =
          (swapPermMatrix * A) * (swapPermMatrix * swapPermMatrix) * (B * swapPermMatrix) := by
        rw [swapPermMatrix_mul_self, mul_one, mul_assoc, mul_assoc, mul_assoc]
      _ = (swapPermMatrix * A * swapPermMatrix) * (swapPermMatrix * B * swapPermMatrix) := by
        simp [mul_assoc]
  map_zero' := by simp
  map_add' A B := by rw [mul_add, add_mul]

/-- Diagonal `2 × 2` matrix twist on the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ` acting by
the identity on entry `(0, 0)` and coordinate-swap conjugation on entry `(1, 1)`. -/
def matrixSwapTwist :
    Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) where
  toFun A := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then A else if i = 1 ∧ j = 1 then swapConjEndo A else 0
  map_one' := by ext i j a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl
  map_mul' A B := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp [map_mul swapConjEndo]
  map_zero' := by ext i j a b; fin_cases i <;> fin_cases j <;> simp
  map_add' A B := by ext i j a b; fin_cases i <;> fin_cases j <;> simp [map_add swapConjEndo]

/-- Concrete non-vacuity and noncommutativity witness over `R = Matrix (Fin 2) (Fin 2) ℤ` (`n = 2`):
there exists a nonzero inner matrix right `matrixSwapTwist`-derivation `δ` such that
`(SkewFreeExtension matrixSwapTwist δ, scalar, X)` satisfies `IsSkewFreeExtension`, `R` is
noncommutative, `X 0` and `X 1` do not commute, and `scalar E₀₀` does not commute with `X 0`. -/
private theorem exists_noncomm_matrix_int_witness :
    ∃ δ : MatrixRightSigmaDerivation matrixSwapTwist,
      δ ≠ 0 ∧
      IsSkewFreeExtension matrixSwapTwist δ (scalar matrixSwapTwist δ) (X matrixSwapTwist δ) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A) ∧
      X matrixSwapTwist δ 0 * X matrixSwapTwist δ 1 ≠
        X matrixSwapTwist δ 1 * X matrixSwapTwist δ 0 ∧
      scalar matrixSwapTwist δ (Matrix.single 0 0 1) * X matrixSwapTwist δ 0 ≠
        X matrixSwapTwist δ 0 * scalar matrixSwapTwist δ (Matrix.single 0 0 1) := by
  let c : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun k ↦
    if k = 0 then Matrix.single 0 1 1 else 0
  let δ := MatrixRightSigmaDerivation.inner matrixSwapTwist c
  have hδ0 : δ (Matrix.single 0 0 1) 0 = Matrix.single 0 1 1 := by
    ext a b
    rw [MatrixRightSigmaDerivation.inner_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨δ, ?_, inferInstance, ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩, ?_, ?_⟩
  · intro h0
    have hval : δ (Matrix.single 0 0 1) 0 (0 : Fin 2) (1 : Fin 2) = 0 := by rw [h0]; rfl
    rw [hδ0] at hval; exact absurd hval (by decide)
  · intro hcomm
    exact absurd (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hcomm) (by decide)
  · intro hXX
    have hw : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of (1 : Fin 2) =
        FreeMonoid.of (1 : Fin 2) * FreeMonoid.of (0 : Fin 2) :=
      (instIsSkewFreeExtension matrixSwapTwist δ).lift_injective (by simpa [map_mul] using hXX)
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hw
  · intro hcomm
    have hc1 := congrArg (fun s ↦ rightCoeff matrixSwapTwist δ s 1) hcomm
    have hlhs : scalar matrixSwapTwist δ (Matrix.single 0 0 1) * X matrixSwapTwist δ 0 =
        monomial matrixSwapTwist δ (FreeMonoid.of 0) (matrixSwapTwist (Matrix.single 0 0 1) 0 0) +
        monomial matrixSwapTwist δ (FreeMonoid.of 1) (matrixSwapTwist (Matrix.single 0 0 1) 1 0) +
        scalar matrixSwapTwist δ (δ (Matrix.single 0 0 1) 0) := by
      rw [scalar_mul_X, Fin.sum_univ_two]; rfl
    have hrhs : X matrixSwapTwist δ 0 * scalar matrixSwapTwist δ (Matrix.single 0 0 1) =
        monomial matrixSwapTwist δ (FreeMonoid.of 0) (Matrix.single 0 0 1) := by rfl
    rw [hlhs, hrhs, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, rightCoeff_monomial,
      rightCoeff_monomial, rightCoeff_monomial, rightCoeff_scalar] at hc1
    have h10 : (1 : FreeMonoid (Fin 2)) ≠ FreeMonoid.of 0 := fun h ↦ by
      simpa using congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.length) h
    have h11 : (1 : FreeMonoid (Fin 2)) ≠ FreeMonoid.of 1 := fun h ↦ by
      simpa using congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.length) h
    rw [Finsupp.single_eq_of_ne h10, Finsupp.single_eq_of_ne h11, Finsupp.single_eq_same,
      add_zero, zero_add, hδ0] at hc1
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hc1
    simp [Matrix.single] at hentry

end SkewFreeExtension

end PaperLib
