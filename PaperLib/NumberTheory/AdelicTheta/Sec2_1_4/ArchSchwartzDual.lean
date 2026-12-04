/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strong Dual of Euclidean Schwartz Space and Archimedean Schwartz Space

Rapidly decreasing multi-index sequences `NumberField.AdelicSchwartz.RapidDecaySeq d`, their
Fréchet Hermite isomorphism `NumberField.AdelicSchwartz.schwartzEquivRapidDecaySeqCLE d`, explicit
weighted-`ℓ¹` generating seminorms for `StrongDual ℂ (RapidDecaySeq d)`, nuclearity, completeness,
Montel, and barrelledness of `StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`, and the archimedean
Schwartz space `NumberField.AdelicSchwartz.ArchSchwartz F` of a number field `F` together with its
strong dual.

## Main declarations

- `NumberField.AdelicSchwartz.multiIndexWeight`, `NumberField.AdelicSchwartz.RapidDecaySeq`,
  `NumberField.AdelicSchwartz.RapidDecaySeq.seminorm`,
  `NumberField.AdelicSchwartz.RapidDecaySeq.withSeminorms`,
  `NumberField.AdelicSchwartz.RapidDecaySeq.single`,
  `NumberField.AdelicSchwartz.RapidDecaySeq.evalCLM`,
  `NumberField.AdelicSchwartz.schwartzEquivRapidDecaySeqCLE`: rapidly decreasing complex
  multi-index sequences and their Hermite continuous linear equivalence with
  `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`.
- `NumberField.AdelicSchwartz.RapidWeight`, `NumberField.AdelicSchwartz.dualWeightSeminorm`,
  `NumberField.AdelicSchwartz.withSeminorms_strongDual_rapidDecaySeq`,
  `NumberField.AdelicSchwartz.isNuclearSpace_strongDual_rapidDecaySeq`,
  `NumberField.AdelicSchwartz.montelSpace_strongDual_rapidDecaySeq`,
  `NumberField.AdelicSchwartz.barrelledSpace_strongDual_rapidDecaySeq`: weighted-`ℓ¹` seminorms and
  nuclear, Schwartz, complete, Montel, and barrelled properties of `StrongDual ℂ (RapidDecaySeq d)`.
- `NumberField.AdelicSchwartz.isNuclearSpace_strongDual`,
  `NumberField.AdelicSchwartz.isSchwartzSpace_strongDual`,
  `NumberField.AdelicSchwartz.montelSpace_strongDual`,
  `NumberField.AdelicSchwartz.barrelledSpace_strongDual`,
  `NumberField.AdelicSchwartz.completeSpace_strongDual`,
  `NumberField.AdelicSchwartz.t2Space_strongDual`: structural properties of
  `StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`.
- `NumberField.AdelicSchwartz.ArchSchwartz`, `NumberField.AdelicSchwartz.archSchwartzEval`,
  `NumberField.AdelicSchwartz.archSchwartzEval_injective`,
  `NumberField.AdelicSchwartz.mixedSpaceEquivEuclidean`,
  `NumberField.AdelicSchwartz.archSchwartzEquivEuclideanCLE`,
  `NumberField.AdelicSchwartz.archSchwartzNonzero`, and the Fréchet, nuclear, Schwartz, Montel,
  barrelled, completeness, and Hausdorff theorems for `ArchSchwartz F` and its strong dual.
-/

@[expose] public section

open Filter SchwartzMap Set Topology
open scoped BigOperators NNReal SchwartzMap Uniformity

namespace NumberField.AdelicSchwartz

/-! ### Multi-index polynomial weight -/

section Weight

/-- The multi-index polynomial weight `W(α) = 1 + ∑ i : Fin d, (α i : ℝ)` on `Fin d → ℕ`. -/
def multiIndexWeight {d : ℕ} (α : Fin d → ℕ) : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)

/-- Definitional formula for `NumberField.AdelicSchwartz.multiIndexWeight`. -/
theorem multiIndexWeight_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexWeight α = 1 + ∑ i : Fin d, (α i : ℝ) := rfl

/-- `multiIndexWeight α` is always at least `1`. -/
theorem one_le_multiIndexWeight {d : ℕ} (α : Fin d → ℕ) : (1 : ℝ) ≤ multiIndexWeight α := by
  rw [multiIndexWeight_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]

/-- `multiIndexWeight α` is strictly positive. -/
theorem multiIndexWeight_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexWeight α :=
  zero_lt_one.trans_le (one_le_multiIndexWeight α)

/-- Polynomial moments of `α ↦ exp (-multiIndexWeight α)` are uniformly bounded. -/
theorem exists_pow_mul_exp_neg_weight_le (d k : ℕ) :
    ∃ C : ℝ, ∀ α : Fin d → ℕ, multiIndexWeight α ^ k * Real.exp (-multiIndexWeight α) ≤ C := by
  refine ⟨(k.factorial : ℝ), fun α ↦ ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (multiIndexWeight α) (multiIndexWeight_pos α).le k
  rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))] at h1
  calc multiIndexWeight α ^ k * Real.exp (-multiIndexWeight α)
      ≤ Real.exp (multiIndexWeight α) * (k.factorial : ℝ) * Real.exp (-multiIndexWeight α) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * (Real.exp (multiIndexWeight α) * Real.exp (-multiIndexWeight α)) := by
        ring
    _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem weight_inv_pow_cancel {d : ℕ} (α : Fin d → ℕ) (k : ℕ) :
    (multiIndexWeight α ^ (k + 2 * d))⁻¹ * multiIndexWeight α ^ k =
      (multiIndexWeight α ^ (2 * d))⁻¹ := by
  have hWk : multiIndexWeight α ^ k ≠ 0 := (pow_pos (multiIndexWeight_pos α) k).ne'
  rw [pow_add, mul_inv]; field_simp [hWk]

private theorem summable_inv_multiIndexWeight_pow (d : ℕ) :
    Summable fun α : Fin d → ℕ ↦ (multiIndexWeight α ^ (2 * d))⁻¹ :=
  SchwartzMap.summable_inv_one_add_sum_pow d

private theorem finite_multiIndexWeight_le (d : ℕ) (M : ℝ) :
    {α : Fin d → ℕ | multiIndexWeight α ≤ M}.Finite := by
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_le_nat ⌊max M 0⌋₊).subset fun α hα i _ ↦ ?_
  have hi : (α i : ℝ) ≤ multiIndexWeight α := by
    rw [multiIndexWeight_def]
    linarith [Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α := ℝ) (α j)) (Finset.mem_univ i)]
  exact Nat.le_floor ((hi.trans hα).trans (le_max_left _ _))

end Weight

/-! ### Rapidly decreasing multi-index sequences `RapidDecaySeq d` -/

/-- The complex Fréchet space `s(ℕ^d)` of rapidly decreasing multi-index sequences
`a : (Fin d → ℕ) → ℂ` with `sup_α (1 + ∑ i, α i)^k ‖a α‖ < ∞` for every `k : ℕ`. -/
@[ext]
structure RapidDecaySeq (d : ℕ) where
  /-- The underlying sequence of complex coefficients. -/
  toFun : (Fin d → ℕ) → ℂ
  /-- Rapid decay: every polynomial moment `W(α)^k * ‖toFun α‖` is bounded. -/
  decay : ∀ k : ℕ, ∃ C : ℝ, ∀ α : Fin d → ℕ, multiIndexWeight α ^ k * ‖toFun α‖ ≤ C

namespace RapidDecaySeq

section Algebraic

variable {d : ℕ}

/-- Coercion from `RapidDecaySeq d` to functions `(Fin d → ℕ) → ℂ`. -/
instance instFunLike : FunLike (RapidDecaySeq d) (Fin d → ℕ) ℂ where
  coe := RapidDecaySeq.toFun
  coe_injective _ _ h := RapidDecaySeq.ext h

@[simp, grind =]
theorem coe_mk (f : (Fin d → ℕ) → ℂ)
    (h : ∀ k : ℕ, ∃ C : ℝ, ∀ α : Fin d → ℕ, multiIndexWeight α ^ k * ‖f α‖ ≤ C) :
    ⇑(RapidDecaySeq.mk f h) = f := rfl

/-- Zero rapidly decreasing sequence. -/
instance instZero : Zero (RapidDecaySeq d) := ⟨⟨0, fun _ ↦ ⟨0, fun _ ↦ by simp⟩⟩⟩

/-- Pointwise zero evaluation law for `RapidDecaySeq d`. -/
instance : IsZeroApply (RapidDecaySeq d) where

/-- Pointwise addition of rapidly decreasing sequences. -/
instance instAdd : Add (RapidDecaySeq d) where
  add a b := ⟨a + b, fun k ↦ by
    obtain ⟨C₁, h₁⟩ := a.decay k; obtain ⟨C₂, h₂⟩ := b.decay k
    exact ⟨C₁ + C₂, fun α ↦ by
      have := mul_le_mul_of_nonneg_left (norm_add_le (a.toFun α) (b.toFun α))
        (pow_nonneg (multiIndexWeight_pos α).le k)
      change multiIndexWeight α ^ k * ‖a.toFun α + b.toFun α‖ ≤ C₁ + C₂; linarith [h₁ α, h₂ α]⟩⟩

/-- Pointwise addition evaluation law for `RapidDecaySeq d`. -/
instance : IsAddApply (RapidDecaySeq d) where

/-- Pointwise negation of rapidly decreasing sequences. -/
instance instNeg : Neg (RapidDecaySeq d) where
  neg a := ⟨-a, fun k ↦ by
    obtain ⟨C, h⟩ := a.decay k
    exact ⟨C, fun α ↦ by change multiIndexWeight α ^ k * ‖-a.toFun α‖ ≤ C; simpa using h α⟩⟩

/-- Pointwise negation evaluation law for `RapidDecaySeq d`. -/
instance : IsNegApply (RapidDecaySeq d) where

/-- Pointwise subtraction of rapidly decreasing sequences. -/
instance instSub : Sub (RapidDecaySeq d) where
  sub a b := ⟨a - b, fun k ↦ by
    obtain ⟨C₁, h₁⟩ := a.decay k; obtain ⟨C₂, h₂⟩ := b.decay k
    exact ⟨C₁ + C₂, fun α ↦ by
      have := mul_le_mul_of_nonneg_left (norm_sub_le (a.toFun α) (b.toFun α))
        (pow_nonneg (multiIndexWeight_pos α).le k)
      change multiIndexWeight α ^ k * ‖a.toFun α - b.toFun α‖ ≤ C₁ + C₂; linarith [h₁ α, h₂ α]⟩⟩

/-- Pointwise subtraction evaluation law for `RapidDecaySeq d`. -/
instance : IsSubApply (RapidDecaySeq d) where

/-- Pointwise scalar multiplication by any normed field acting on `ℂ`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] : SMul 𝕜 (RapidDecaySeq d) where
  smul c a := ⟨c • (a : (Fin d → ℕ) → ℂ), fun k ↦ by
    obtain ⟨C, hC⟩ := a.decay k
    exact ⟨‖c‖ * max C 0, fun α ↦ by
      have := mul_le_mul_of_nonneg_left (norm_smul_le c (a.toFun α))
        (pow_nonneg (multiIndexWeight_pos α).le k)
      have := mul_le_mul_of_nonneg_left ((hC α).trans (le_max_left C 0)) (norm_nonneg c)
      change multiIndexWeight α ^ k * ‖c • a.toFun α‖ ≤ ‖c‖ * max C 0; linarith⟩⟩

/-- Pointwise field scalar-multiplication evaluation law for `RapidDecaySeq d`. -/
instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] : IsSMulApply 𝕜 (RapidDecaySeq d) where

/-- Natural-number scalar multiplication on `RapidDecaySeq d`. -/
instance instNSMul : SMul ℕ (RapidDecaySeq d) where
  smul n a := ⟨n • (a : (Fin d → ℕ) → ℂ), fun k ↦ by
    obtain ⟨C, hC⟩ := a.decay k
    exact ⟨(n : ℝ) * max C 0, fun α ↦ by
      change multiIndexWeight α ^ k * ‖n • a.toFun α‖ ≤ (n : ℝ) * max C 0
      rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
      have := mul_le_mul_of_nonneg_left ((hC α).trans (le_max_left C 0)) (Nat.cast_nonneg n)
      linarith⟩⟩

/-- Pointwise natural-number scalar-multiplication evaluation law for `RapidDecaySeq d`. -/
instance : IsSMulApply ℕ (RapidDecaySeq d) where

/-- Integer scalar multiplication on `RapidDecaySeq d`. -/
instance instZSMul : SMul ℤ (RapidDecaySeq d) where
  smul n a := ⟨n • (a : (Fin d → ℕ) → ℂ), fun k ↦ by
    obtain ⟨C, hC⟩ := a.decay k
    exact ⟨|(n : ℝ)| * max C 0, fun α ↦ by
      change multiIndexWeight α ^ k * ‖n • a.toFun α‖ ≤ |(n : ℝ)| * max C 0
      rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast]
      have := mul_le_mul_of_nonneg_left ((hC α).trans (le_max_left C 0)) (abs_nonneg (n : ℝ))
      linarith⟩⟩

/-- Pointwise integer scalar-multiplication evaluation law for `RapidDecaySeq d`. -/
instance : IsSMulApply ℤ (RapidDecaySeq d) where

/-- Additive commutative group structure on `RapidDecaySeq d`. -/
instance instAddCommGroup : AddCommGroup (RapidDecaySeq d) := fast_instance% FunLike.addCommGroup

/-- Vector space structure on `RapidDecaySeq d` over any normed field acting on `ℂ`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] : Module 𝕜 (RapidDecaySeq d) :=
  fast_instance% FunLike.module

/-- Scalar tower compatibility on `RapidDecaySeq d`. -/
instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' ℂ] :
    IsScalarTower 𝕜 𝕜' (RapidDecaySeq d) := FunLike.isScalarTower

/-- Commuting scalar actions on `RapidDecaySeq d`. -/
instance instSMulCommClass {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass 𝕜 𝕜' ℂ] :
    SMulCommClass 𝕜 𝕜' (RapidDecaySeq d) := FunLike.smulCommClass

end Algebraic

section SeminormsAndTopology

variable {d : ℕ}

/-- Boundedness of the weighted terms `α ↦ multiIndexWeight α ^ k * ‖a α‖`. -/
theorem bddAbove_weight_mul_norm (k : ℕ) (a : RapidDecaySeq d) :
    BddAbove (Set.range fun α : Fin d → ℕ ↦ multiIndexWeight α ^ k * ‖a α‖) := by
  obtain ⟨C, hC⟩ := a.decay k; exact ⟨C, by rintro _ ⟨α, rfl⟩; exact hC α⟩

/-- The `k`-th weighted supremum seminorm `a ↦ ⨆ α, multiIndexWeight α ^ k * ‖a α‖`. -/
noncomputable def seminorm (d : ℕ) : SeminormFamily ℂ (RapidDecaySeq d) ℕ := fun k ↦
  { toFun := fun a ↦ ⨆ α : Fin d → ℕ, multiIndexWeight α ^ k * ‖a α‖
    map_zero' := by simp
    add_le' := fun a b ↦ ciSup_le fun α ↦ by
      rw [add_apply]
      have := mul_le_mul_of_nonneg_left (norm_add_le (a α) (b α))
        (pow_nonneg (multiIndexWeight_pos α).le k)
      linarith [le_ciSup (bddAbove_weight_mul_norm k a) α,
        le_ciSup (bddAbove_weight_mul_norm k b) α]
    neg' := fun a ↦ by simp
    smul' := fun c a ↦ by
      have hrew : (fun α : Fin d → ℕ ↦ multiIndexWeight α ^ k * ‖(c • a) α‖) =
          fun α ↦ ‖c‖ * (multiIndexWeight α ^ k * ‖a α‖) := by
        funext α; simp only [smul_apply, norm_smul]; ring
      rw [hrew, ← Real.mul_iSup_of_nonneg (norm_nonneg c)] }

/-- Definitional formula for `RapidDecaySeq.seminorm`. -/
theorem seminorm_def (d k : ℕ) (a : RapidDecaySeq d) :
    seminorm d k a = ⨆ α : Fin d → ℕ, multiIndexWeight α ^ k * ‖a α‖ := rfl

/-- Pointwise domination by `RapidDecaySeq.seminorm`. -/
theorem weight_pow_mul_norm_le_seminorm (k : ℕ) (a : RapidDecaySeq d) (α : Fin d → ℕ) :
    multiIndexWeight α ^ k * ‖a α‖ ≤ seminorm d k a := le_ciSup (bddAbove_weight_mul_norm k a) α

/-- Upper bound criterion for `RapidDecaySeq.seminorm`. -/
theorem seminorm_le_iff {k : ℕ} {a : RapidDecaySeq d} {C : ℝ} :
    seminorm d k a ≤ C ↔ ∀ α : Fin d → ℕ, multiIndexWeight α ^ k * ‖a α‖ ≤ C :=
  ciSup_le_iff (bddAbove_weight_mul_norm k a)

/-- Monotonicity of `RapidDecaySeq.seminorm d` in the order `k`. -/
theorem monotone_seminorm (d : ℕ) : Monotone (seminorm d) := fun _ k₂ h a ↦
  seminorm_le_iff.2 fun α ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_multiIndexWeight α) h)
      (norm_nonneg _)).trans (weight_pow_mul_norm_le_seminorm k₂ a α)

/-- Pointwise norm bound `‖a α‖ ≤ seminorm d 0 a`. -/
theorem norm_apply_le_seminorm_zero (a : RapidDecaySeq d) (α : Fin d → ℕ) :
    ‖a α‖ ≤ seminorm d 0 a := by simpa using weight_pow_mul_norm_le_seminorm 0 a α

/-- Pointwise inverse-weight decay bound `‖a α‖ ≤ seminorm d k a * (multiIndexWeight α ^ k)⁻¹`. -/
theorem norm_apply_le_seminorm_mul_inv (k : ℕ) (a : RapidDecaySeq d) (α : Fin d → ℕ) :
    ‖a α‖ ≤ seminorm d k a * (multiIndexWeight α ^ k)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (multiIndexWeight_pos α) k), mul_comm]
  exact weight_pow_mul_norm_le_seminorm k a α

/-- Locally convex topology on `RapidDecaySeq d` generated by `seminorm d`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (RapidDecaySeq d) :=
  (seminorm d).moduleFilterBasis.topology'

/-- The seminorm family `RapidDecaySeq.seminorm d` generates the topology of `RapidDecaySeq d`. -/
theorem withSeminorms (d : ℕ) : WithSeminorms (seminorm d) := ⟨rfl⟩

/-- `RapidDecaySeq d` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (RapidDecaySeq d) :=
  (seminorm d).addGroupFilterBasis.isTopologicalAddGroup

/-- Canonical uniform structure on `RapidDecaySeq d`. -/
noncomputable instance instUniformSpace : UniformSpace (RapidDecaySeq d) :=
  IsTopologicalAddGroup.rightUniformSpace (RapidDecaySeq d)

/-- `RapidDecaySeq d` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (RapidDecaySeq d) :=
  isUniformAddGroup_of_addCommGroup

/-- Continuity of `ℂ`-scalar multiplication on `RapidDecaySeq d`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (RapidDecaySeq d) :=
  (withSeminorms d).continuousSMul

/-- Continuity of `ℝ`-scalar multiplication on `RapidDecaySeq d`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (RapidDecaySeq d) where
  continuous_smul := by
    have h : (fun p : ℝ × RapidDecaySeq d ↦ p.1 • p.2) = fun p ↦ ((p.1 : ℂ)) • p.2 := by
      funext ⟨r, a⟩; exact RapidDecaySeq.ext (funext fun α ↦ by
        change r • a α = (r : ℂ) • a α; simp [Complex.real_smul])
    rw [h]; exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `RapidDecaySeq d` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (RapidDecaySeq d) :=
  (withSeminorms d).toLocallyConvexSpace

/-- `RapidDecaySeq d` is polynormable over `ℂ`. -/
instance instPolynormableSpaceComplex : PolynormableSpace ℂ (RapidDecaySeq d) :=
  (withSeminorms d).toPolynormableSpace

/-- `RapidDecaySeq d` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (RapidDecaySeq d) := by
  have : T1Space (RapidDecaySeq d) := (withSeminorms d).T1_of_separating fun a ha ↦
    ⟨0, fun h0 ↦ ha (RapidDecaySeq.ext (funext fun α ↦
      norm_le_zero_iff.1 (h0 ▸ norm_apply_le_seminorm_zero a α)))⟩
  infer_instance

/-- `RapidDecaySeq d` is first-countable. -/
instance instFirstCountableTopology : FirstCountableTopology (RapidDecaySeq d) :=
  (withSeminorms d).firstCountableTopology

/-- `RapidDecaySeq d` is a sequential space. -/
instance instSequentialSpace : SequentialSpace (RapidDecaySeq d) := inferInstance

/-- Boundedness of a set `A ⊆ RapidDecaySeq d` in terms of uniform bounds on `seminorm d k`. -/
theorem isVonNBounded_iff {A : Set (RapidDecaySeq d)} :
    Bornology.IsVonNBounded ℂ A ↔ ∀ k : ℕ, ∃ C > 0, ∀ a ∈ A, seminorm d k a < C :=
  (withSeminorms d).isVonNBounded_iff_seminorm_bounded

end SeminormsAndTopology

section BasisAndEval

variable {d : ℕ}

/-- The `α`-th standard basis vector `e_α ∈ RapidDecaySeq d`, equal to `1` at `α` and `0`
elsewhere. -/
noncomputable def single (d : ℕ) (α : Fin d → ℕ) : RapidDecaySeq d where
  toFun β := by classical exact if β = α then 1 else 0
  decay k := ⟨multiIndexWeight α ^ k, fun β ↦ by
    classical by_cases h : β = α
    · subst h; simp
    · simp [h, pow_nonneg (multiIndexWeight_pos α).le k]⟩

/-- Definitional evaluation formula for `RapidDecaySeq.single`. -/
theorem single_def (d : ℕ) (α β : Fin d → ℕ) :
    single d α β = by classical exact if β = α then 1 else 0 := rfl

@[simp, grind =]
theorem single_apply_self (d : ℕ) (α : Fin d → ℕ) : single d α α = 1 := by
  classical simp [single_def]

@[simp]
theorem single_apply_of_ne {α β : Fin d → ℕ} (h : β ≠ α) : single d α β = 0 := by
  classical simp [single_def, h]

/-- Exact value `seminorm d k (single d α) = multiIndexWeight α ^ k`. -/
@[simp, grind =]
theorem seminorm_single (d k : ℕ) (α : Fin d → ℕ) :
    seminorm d k (single d α) = multiIndexWeight α ^ k :=
  le_antisymm (seminorm_le_iff.2 fun β ↦ by
    by_cases h : β = α
    · subst h; simp
    · simp [single_apply_of_ne h, pow_nonneg (multiIndexWeight_pos α).le k])
    (by simpa using weight_pow_mul_norm_le_seminorm k (single d α) α)

/-- Evaluation of a finite linear combination of `single d α` at `β`. -/
theorem sum_smul_single_apply [DecidableEq (Fin d → ℕ)] (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℂ) (β : Fin d → ℕ) :
    (∑ α ∈ s, c α • single d α) β = if β ∈ s then c β else 0 := by
  rw [sum_apply]
  by_cases hβ : β ∈ s
  · simp only [hβ, ↓reduceIte]
    rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hne; simp [single_apply_of_ne (Ne.symm hne)]
    · exact fun hm ↦ absurd hβ hm
  · simp only [hβ, ↓reduceIte]
    exact Finset.sum_eq_zero fun α hα ↦ by
      simp [single_apply_of_ne (show β ≠ α from fun h ↦ hβ (h ▸ hα))]

/-- The `α`-th continuous coordinate projection `a ↦ a α` on `RapidDecaySeq d`. -/
noncomputable def evalCLM (d : ℕ) (α : Fin d → ℕ) : StrongDual ℂ (RapidDecaySeq d) :=
  let toLM : RapidDecaySeq d →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ a α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms d) toLM
      ⟨{0}, 1, fun a ↦ by simpa [toLM] using norm_apply_le_seminorm_zero a α⟩ }

@[simp, grind =]
theorem evalCLM_apply (d : ℕ) (α : Fin d → ℕ) (a : RapidDecaySeq d) :
    evalCLM d α a = a α := rfl

/-- Unconditional expansion of every `a : RapidDecaySeq d` in the standard basis `single d α`. -/
theorem hasSum_single (a : RapidDecaySeq d) :
    HasSum (fun α : Fin d → ℕ ↦ a α • single d α) a := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, (withSeminorms d).tendsto_nhds]
  intro k ε hε
  let M : ℝ := 2 * seminorm d (k + 1) a / ε
  let s : Finset (Fin d → ℕ) := (finite_multiIndexWeight_le d M).toFinset
  rw [Filter.eventually_atTop]; refine ⟨s, fun F hF ↦ ?_⟩
  have hle : seminorm d k ((∑ α ∈ F, a α • single d α) - a) ≤ ε / 2 :=
    seminorm_le_iff.2 fun β ↦ by
      rw [sub_apply, sum_smul_single_apply]
      by_cases hβ : β ∈ F
      · simpa [hβ] using (half_pos hε).le
      · have hWgt : M < multiIndexWeight β := by
          simpa [s, Set.Finite.mem_toFinset] using show β ∉ s from fun h ↦ hβ (hF h)
        have hWpos := multiIndexWeight_pos β
        have h1 : multiIndexWeight β ^ k * ‖a β‖ ≤ seminorm d (k + 1) a / multiIndexWeight β :=
          (le_div_iff₀ hWpos).2 (by
            simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
              weight_pow_mul_norm_le_seminorm (k + 1) a β)
        have h2 : seminorm d (k + 1) a / multiIndexWeight β ≤ ε / 2 :=
          (div_le_iff₀ hWpos).2 (by linarith [(div_lt_iff₀ hε).1 hWgt])
        simpa [hβ] using h1.trans h2
  linarith

end BasisAndEval

end RapidDecaySeq

/-! ### Hermite isomorphism `𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ] RapidDecaySeq d` -/

section HermiteEquiv

private theorem hermite_term_bound {d k m N₁ : ℕ} {C₁ : ℝ}
    (h1 : ∀ α : Fin d → ℕ,
      SchwartzMap.seminorm ℂ k m (SchwartzMap.hermitePiSchwartz d α) ≤
        C₁ * multiIndexWeight α ^ N₁)
    (a : RapidDecaySeq d) (α : Fin d → ℕ) :
    SchwartzMap.seminorm ℂ k m (a α • SchwartzMap.hermitePiSchwartz d α) ≤
      (C₁ * RapidDecaySeq.seminorm d (N₁ + 2 * d) a) * (multiIndexWeight α ^ (2 * d))⁻¹ := by
  rw [map_smul_eq_mul]
  have hnn : 0 ≤ RapidDecaySeq.seminorm d (N₁ + 2 * d) a *
      (multiIndexWeight α ^ (N₁ + 2 * d))⁻¹ :=
    mul_nonneg (apply_nonneg _ _) (inv_nonneg.2 (pow_nonneg (multiIndexWeight_pos α).le _))
  calc ‖a α‖ * SchwartzMap.seminorm ℂ k m (SchwartzMap.hermitePiSchwartz d α)
      ≤ (RapidDecaySeq.seminorm d (N₁ + 2 * d) a * (multiIndexWeight α ^ (N₁ + 2 * d))⁻¹) *
          (C₁ * multiIndexWeight α ^ N₁) :=
        mul_le_mul (RapidDecaySeq.norm_apply_le_seminorm_mul_inv (N₁ + 2 * d) a α) (h1 α)
          (apply_nonneg _ _) hnn
    _ = (C₁ * RapidDecaySeq.seminorm d (N₁ + 2 * d) a) *
          ((multiIndexWeight α ^ (N₁ + 2 * d))⁻¹ * multiIndexWeight α ^ N₁) := by ring
    _ = (C₁ * RapidDecaySeq.seminorm d (N₁ + 2 * d) a) * (multiIndexWeight α ^ (2 * d))⁻¹ := by
        rw [weight_inv_pow_cancel]

private theorem summable_rapidDecaySeq_smul_hermite (d : ℕ) (a : RapidDecaySeq d) :
    Summable fun α : Fin d → ℕ ↦ a α • SchwartzMap.hermitePiSchwartz d α := by
  refine WithSeminorms.summable_of_summable_seminorm
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) fun ⟨k, m⟩ ↦ ?_
  obtain ⟨C₁, -, N₁, h1⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le d k m
  exact ((summable_inv_multiIndexWeight_pow d).mul_left _).of_nonneg_of_le
    (fun _ ↦ apply_nonneg _ _) (hermite_term_bound h1 a)

/-- **Hermite sequence isomorphism**: the continuous linear equivalence
`𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ] RapidDecaySeq d` sending `f` to its Hermite coefficient
sequence `α ↦ hermiteCoeffCLM d α f`, with inverse `a ↦ ∑' α, a α • hermitePiSchwartz d α`. -/
noncomputable def schwartzEquivRapidDecaySeqCLE (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ] RapidDecaySeq d :=
  let toLM : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] RapidDecaySeq d :=
    { toFun := fun f ↦
        ⟨fun α ↦ SchwartzMap.hermiteCoeffCLM d α f, fun k ↦ by
          obtain ⟨s, C, -, h⟩ := SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le d k
          exact ⟨C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f, h f⟩⟩
      map_add' := fun f g ↦ RapidDecaySeq.ext (funext fun α ↦ map_add _ f g)
      map_smul' := fun c f ↦ RapidDecaySeq.ext (funext fun α ↦ map_smul _ c f) }
  let toCLM : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] RapidDecaySeq d :=
    { toLinearMap := toLM
      cont := WithSeminorms.continuous_of_isBounded
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
        (RapidDecaySeq.withSeminorms d) toLM fun k ↦ by
          obtain ⟨s, C, hC, h⟩ := SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le d k
          exact ⟨s, ⟨C, hC⟩, fun f ↦ RapidDecaySeq.seminorm_le_iff.2 (h f)⟩ }
  let ofLM : RapidDecaySeq d →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    { toFun := fun a ↦ ∑' α : Fin d → ℕ, a α • SchwartzMap.hermitePiSchwartz d α
      map_add' := fun a b ↦ by
        simpa only [add_apply, add_smul] using
          ((summable_rapidDecaySeq_smul_hermite d a).hasSum.add
            (summable_rapidDecaySeq_smul_hermite d b).hasSum).tsum_eq
      map_smul' := fun c a ↦ by
        simpa only [smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] using
          ((summable_rapidDecaySeq_smul_hermite d a).hasSum.const_smul c).tsum_eq }
  let ofCLM : RapidDecaySeq d →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    { toLinearMap := ofLM
      cont := WithSeminorms.continuous_of_isBounded (RapidDecaySeq.withSeminorms d)
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) ofLM fun ⟨k, m⟩ ↦ by
          obtain ⟨C₁, hC₁, N₁, h1⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le d k m
          let S : ℝ := ∑' α : Fin d → ℕ, (multiIndexWeight α ^ (2 * d))⁻¹
          have hS0 : 0 ≤ S :=
            tsum_nonneg fun _ ↦ inv_nonneg.2 (pow_nonneg (multiIndexWeight_pos _).le _)
          refine ⟨{N₁ + 2 * d}, ⟨C₁ * S, mul_nonneg hC₁.le hS0⟩, fun a ↦ ?_⟩
          have hq := (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).continuous_seminorm
            (k, m)
          have hsum_q : Summable fun α : Fin d → ℕ ↦
              SchwartzMap.seminorm ℂ k m (a α • SchwartzMap.hermitePiSchwartz d α) :=
            ((summable_inv_multiIndexWeight_pow d).mul_left _).of_nonneg_of_le
              (fun _ ↦ apply_nonneg _ _) (hermite_term_bound h1 a)
          have hle1 := WithSeminorms.seminorm_le_tsum_of_hasSum hq
            (summable_rapidDecaySeq_smul_hermite d a).hasSum hsum_q
          have hle2 := (hsum_q.tsum_le_tsum (hermite_term_bound h1 a)
            ((summable_inv_multiIndexWeight_pow d).mul_left _)).trans_eq tsum_mul_left
          change SchwartzMap.seminorm ℂ k m (∑' α, a α • SchwartzMap.hermitePiSchwartz d α) ≤
            (C₁ * S) * (({N₁ + 2 * d} : Finset ℕ).sup (RapidDecaySeq.seminorm d)) a
          rw [Finset.sup_singleton]; exact (hle1.trans hle2).trans_eq (by ring) }
  ContinuousLinearEquiv.equivOfInverse toCLM ofCLM
    (fun f ↦ (SchwartzMap.hasSum_hermite_expansion f).tsum_eq)
    (fun a ↦ RapidDecaySeq.ext (funext fun α ↦ by
      have hsum := (SchwartzMap.hermiteCoeffCLM d α).hasSum
        (summable_rapidDecaySeq_smul_hermite d a).hasSum
      have hterm : (fun β : Fin d → ℕ ↦
          SchwartzMap.hermiteCoeffCLM d α (a β • SchwartzMap.hermitePiSchwartz d β)) =
          fun β ↦ if β = α then a α else 0 := by
        funext β; rw [map_smul, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
        by_cases h : β = α
        · subst h; simp
        · simp [h, Ne.symm h]
      change SchwartzMap.hermiteCoeffCLM d α
        (∑' β : Fin d → ℕ, a β • SchwartzMap.hermitePiSchwartz d β) = a α
      rw [← hsum.tsum_eq, hterm, (hasSum_ite_eq α (a α)).tsum_eq]))

@[simp, grind =]
theorem schwartzEquivRapidDecaySeqCLE_apply (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (α : Fin d → ℕ) :
    schwartzEquivRapidDecaySeqCLE d f α = SchwartzMap.hermiteCoeffCLM d α f := rfl

@[simp, grind =]
theorem schwartzEquivRapidDecaySeqCLE_symm_apply (d : ℕ) (a : RapidDecaySeq d) :
    (schwartzEquivRapidDecaySeqCLE d).symm a =
      ∑' α : Fin d → ℕ, a α • SchwartzMap.hermitePiSchwartz d α := rfl

@[simp, grind =]
theorem schwartzEquivRapidDecaySeqCLE_hermitePiSchwartz (d : ℕ) (α : Fin d → ℕ) :
    schwartzEquivRapidDecaySeqCLE d (SchwartzMap.hermitePiSchwartz d α) =
      RapidDecaySeq.single d α := by
  refine RapidDecaySeq.ext (funext fun β ↦ ?_)
  change schwartzEquivRapidDecaySeqCLE d (SchwartzMap.hermitePiSchwartz d α) β =
    RapidDecaySeq.single d α β
  rw [schwartzEquivRapidDecaySeqCLE_apply, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
  by_cases h : β = α
  · subst h; simp
  · simp [h]

/-- The inverse of `schwartzEquivRapidDecaySeqCLE d` maps `single d α` to
`hermitePiSchwartz d α`. -/
theorem schwartzEquivRapidDecaySeqCLE_symm_single (d : ℕ) (α : Fin d → ℕ) :
    (schwartzEquivRapidDecaySeqCLE d).symm (RapidDecaySeq.single d α) =
      SchwartzMap.hermitePiSchwartz d α := by
  rw [← schwartzEquivRapidDecaySeqCLE_hermitePiSchwartz, ContinuousLinearEquiv.symm_apply_apply]

end HermiteEquiv

/-! ### Strong dual of `RapidDecaySeq d`: weighted-`ℓ¹` seminorms, nuclearity, Montel, barrelled -/

section RapidDecayDual

/-- Positive rapidly decreasing weights `w : (Fin d → ℕ) → ℝ` on multi-indices. -/
abbrev RapidWeight (d : ℕ) : Type :=
  { w : (Fin d → ℕ) → ℝ //
    (∀ α : Fin d → ℕ, 0 < w α) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ α : Fin d → ℕ, multiIndexWeight α ^ k * w α ≤ C }

/-- Canonical exponentially decaying positive weight `α ↦ exp (-multiIndexWeight α)`. -/
noncomputable def rapidWeightExp (d : ℕ) : RapidWeight d :=
  ⟨fun α ↦ Real.exp (-multiIndexWeight α),
    ⟨fun _ ↦ Real.exp_pos _, fun k ↦ exists_pow_mul_exp_neg_weight_le d k⟩⟩

/-- `RapidWeight d` is nonempty via `rapidWeightExp d`. -/
instance instNonemptyRapidWeight (d : ℕ) : Nonempty (RapidWeight d) := ⟨rapidWeightExp d⟩

/-- Every `φ : StrongDual ℂ (RapidDecaySeq d)` has polynomial growth on `single d α`. -/
theorem exists_poly_bound_strongDual_rapidDecaySeq {d : ℕ}
    (φ : StrongDual ℂ (RapidDecaySeq d)) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ α : Fin d → ℕ, ‖φ (RapidDecaySeq.single d α)‖ ≤ C * multiIndexWeight α ^ k := by
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous (RapidDecaySeq.withSeminorms d)
    ((normSeminorm ℂ ℂ).comp φ.toLinearMap) (continuous_norm.comp φ.continuous)
  refine ⟨s.sup id, C, C.coe_nonneg, fun α ↦ ?_⟩
  have hsup : (s.sup (RapidDecaySeq.seminorm d)) (RapidDecaySeq.single d α) ≤
      RapidDecaySeq.seminorm d (s.sup id) (RapidDecaySeq.single d α) :=
    Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun j hj ↦
      RapidDecaySeq.monotone_seminorm d (Finset.le_sup (f := id) hj) _
  simpa [RapidDecaySeq.seminorm_single] using
    (hs (RapidDecaySeq.single d α)).trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)

/-- Series expansion of `φ a` for `φ : StrongDual ℂ (RapidDecaySeq d)` and
`a : RapidDecaySeq d`. -/
theorem hasSum_strongDual_rapidDecaySeq_apply {d : ℕ}
    (φ : StrongDual ℂ (RapidDecaySeq d)) (a : RapidDecaySeq d) :
    HasSum (fun α : Fin d → ℕ ↦ a α * φ (RapidDecaySeq.single d α)) (φ a) :=
  (φ.hasSum (RapidDecaySeq.hasSum_single a)).congr_fun fun α ↦ by rw [map_smul, smul_eq_mul]

/-- Absolute summability of `α ↦ w.1 α * ‖φ (single d α)‖` for every `w : RapidWeight d`. -/
theorem summable_rapidWeight_mul_norm {d : ℕ} (w : RapidWeight d)
    (φ : StrongDual ℂ (RapidDecaySeq d)) :
    Summable fun α : Fin d → ℕ ↦ w.1 α * ‖φ (RapidDecaySeq.single d α)‖ := by
  obtain ⟨k, C, -, hφ⟩ := exists_poly_bound_strongDual_rapidDecaySeq φ
  obtain ⟨D, hD⟩ := w.2.2 (k + 2 * d)
  refine ((summable_inv_multiIndexWeight_pow d).mul_left (C * max D 0)).of_nonneg_of_le
    (fun α ↦ mul_nonneg (w.2.1 α).le (norm_nonneg _)) fun α ↦ ?_
  have hw : w.1 α ≤ max D 0 * (multiIndexWeight α ^ (k + 2 * d))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (multiIndexWeight_pos α) _), mul_comm]
    exact (hD α).trans (le_max_left _ _)
  have hnn : 0 ≤ max D 0 * (multiIndexWeight α ^ (k + 2 * d))⁻¹ :=
    mul_nonneg (le_max_right D 0) (inv_nonneg.2 (pow_nonneg (multiIndexWeight_pos α).le _))
  calc w.1 α * ‖φ (RapidDecaySeq.single d α)‖
      ≤ (max D 0 * (multiIndexWeight α ^ (k + 2 * d))⁻¹) * (C * multiIndexWeight α ^ k) :=
        mul_le_mul hw (hφ α) (norm_nonneg _) hnn
    _ = (C * max D 0) * ((multiIndexWeight α ^ (k + 2 * d))⁻¹ * multiIndexWeight α ^ k) := by ring
    _ = (C * max D 0) * (multiIndexWeight α ^ (2 * d))⁻¹ := by rw [weight_inv_pow_cancel]

/-- Weighted-`ℓ¹` seminorm `φ ↦ ∑' α, w.1 α * ‖φ (single d α)‖` on
`StrongDual ℂ (RapidDecaySeq d)`. -/
noncomputable def dualWeightSeminorm (d : ℕ) :
    SeminormFamily ℂ (StrongDual ℂ (RapidDecaySeq d)) (RapidWeight d) := fun w ↦
  { toFun := fun φ ↦ ∑' α : Fin d → ℕ, w.1 α * ‖φ (RapidDecaySeq.single d α)‖
    map_zero' := by simp
    add_le' := fun φ ψ ↦ by
      have hφ := summable_rapidWeight_mul_norm w φ; have hψ := summable_rapidWeight_mul_norm w ψ
      rw [← hφ.tsum_add hψ]
      refine (summable_rapidWeight_mul_norm w (φ + ψ)).tsum_le_tsum (fun α ↦ ?_) (hφ.add hψ)
      rw [add_apply]
      have := mul_le_mul_of_nonneg_left
        (norm_add_le (φ (RapidDecaySeq.single d α)) (ψ (RapidDecaySeq.single d α))) (w.2.1 α).le
      linarith
    neg' := fun φ ↦ by simp
    smul' := fun c φ ↦ by
      have hrew : (fun α : Fin d → ℕ ↦ w.1 α * ‖(c • φ) (RapidDecaySeq.single d α)‖) =
          fun α ↦ ‖c‖ * (w.1 α * ‖φ (RapidDecaySeq.single d α)‖) := by
        funext α; simp only [smul_apply, norm_smul]; ring
      rw [hrew, tsum_mul_left] }

/-- Definitional formula for `NumberField.AdelicSchwartz.dualWeightSeminorm`. -/
theorem dualWeightSeminorm_def (d : ℕ) (w : RapidWeight d)
    (φ : StrongDual ℂ (RapidDecaySeq d)) :
    dualWeightSeminorm d w φ = ∑' α : Fin d → ℕ, w.1 α * ‖φ (RapidDecaySeq.single d α)‖ := rfl

@[simp, grind =]
theorem dualWeightSeminorm_evalCLM (d : ℕ) (w : RapidWeight d) (α : Fin d → ℕ) :
    dualWeightSeminorm d w (RapidDecaySeq.evalCLM d α) = w.1 α := by
  classical
  rw [dualWeightSeminorm_def]
  have hfun : (fun β : Fin d → ℕ ↦
      w.1 β * ‖RapidDecaySeq.evalCLM d α (RapidDecaySeq.single d β)‖) =
      fun β ↦ if β = α then w.1 α else 0 := by
    funext β; by_cases h : β = α
    · subst h; simp
    · simp [h, RapidDecaySeq.single_apply_of_ne (Ne.symm h)]
  rw [hfun, tsum_ite_eq]

private theorem directed_dualWeightSeminorm (d : ℕ) :
    Directed (· ≤ ·) (dualWeightSeminorm d) := fun w₁ w₂ ↦
  ⟨⟨fun α ↦ w₁.1 α + w₂.1 α,
    ⟨fun α ↦ add_pos (w₁.2.1 α) (w₂.2.1 α), fun k ↦ by
      obtain ⟨C₁, h₁⟩ := w₁.2.2 k; obtain ⟨C₂, h₂⟩ := w₂.2.2 k
      exact ⟨C₁ + C₂, fun α ↦ by rw [mul_add]; exact add_le_add (h₁ α) (h₂ α)⟩⟩⟩,
    fun φ ↦ (summable_rapidWeight_mul_norm w₁ φ).tsum_le_tsum (fun α ↦
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (w₂.2.1 α).le) (norm_nonneg _))
      (summable_rapidWeight_mul_norm _ φ),
    fun φ ↦ (summable_rapidWeight_mul_norm w₂ φ).tsum_le_tsum (fun α ↦
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (w₁.2.1 α).le) (norm_nonneg _))
      (summable_rapidWeight_mul_norm _ φ)⟩

private theorem continuous_dualWeightSeminorm (d : ℕ) (w : RapidWeight d) :
    Continuous (dualWeightSeminorm d w) := by
  let A : Set (RapidDecaySeq d) := { a | ∀ α : Fin d → ℕ, ‖a α‖ ≤ w.1 α }
  have hA : Bornology.IsVonNBounded ℂ A := RapidDecaySeq.isVonNBounded_iff.2 fun k ↦ by
    obtain ⟨C, hC⟩ := w.2.2 k
    refine ⟨max C 0 + 1, by positivity, fun a ha ↦ ?_⟩
    have hle : RapidDecaySeq.seminorm d k a ≤ max C 0 := RapidDecaySeq.seminorm_le_iff.2 fun α ↦
      (mul_le_mul_of_nonneg_left (ha α)
        (pow_nonneg (multiIndexWeight_pos α).le k)).trans ((hC α).trans (le_max_left _ _))
    linarith
  refine Seminorm.continuous' (r := 1) ?_
  filter_upwards [ContinuousLinearMap.eventually_nhds_zero_mapsTo (σ := RingHom.id ℂ) (F := ℂ) hA
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with φ hφ
  rw [Seminorm.mem_closedBall_zero, dualWeightSeminorm_def]
  refine (summable_rapidWeight_mul_norm w φ).tsum_le_of_sum_le fun s ↦ ?_
  classical
  let c : (Fin d → ℕ) → ℂ := fun α ↦
    if φ (RapidDecaySeq.single d α) = 0 then 0
    else ((w.1 α : ℝ) : ℂ) * (star (φ (RapidDecaySeq.single d α)) /
      ((‖φ (RapidDecaySeq.single d α)‖ : ℝ) : ℂ))
  have hc_norm : ∀ α : Fin d → ℕ, ‖c α‖ ≤ w.1 α := fun α ↦ by
    by_cases h0 : φ (RapidDecaySeq.single d α) = 0
    · simp [c, h0, (w.2.1 α).le]
    · have hn : 0 < ‖φ (RapidDecaySeq.single d α)‖ := norm_pos_iff.2 h0
      simp only [c, h0, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (w.2.1 α).le, norm_star, Real.norm_of_nonneg hn.le,
        div_self hn.ne', mul_one, le_rfl]
  let a : RapidDecaySeq d := ∑ α ∈ s, c α • RapidDecaySeq.single d α
  have ha_mem : a ∈ A := fun β ↦ by
    rw [RapidDecaySeq.sum_smul_single_apply]; split_ifs
    · exact hc_norm β
    · simp [(w.2.1 β).le]
  have hφa : ‖φ a‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hφ ha_mem
  have heval : φ a = ((∑ α ∈ s, w.1 α * ‖φ (RapidDecaySeq.single d α)‖ : ℝ) : ℂ) := by
    simp only [a, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases h0 : φ (RapidDecaySeq.single d α) = 0
    · simp [c, h0]
    · have hn : (‖φ (RapidDecaySeq.single d α)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      simp only [c, h0, ↓reduceIte, mul_assoc]; congr 1
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn]
  have hnorm_eq : ‖φ a‖ = ∑ α ∈ s, w.1 α * ‖φ (RapidDecaySeq.single d α)‖ := by
    rw [heval, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun α _ ↦ mul_nonneg (w.2.1 α).le (norm_nonneg _))]
  linarith

/-- **Strong-dual generating seminorms**: the strong topology on `StrongDual ℂ (RapidDecaySeq d)`
is generated by the weighted-`ℓ¹` seminorms `dualWeightSeminorm d`. -/
theorem withSeminorms_strongDual_rapidDecaySeq (d : ℕ) :
    WithSeminorms (dualWeightSeminorm d) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun w ↦ ?_) fun U hU ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (continuous_dualWeightSeminorm d w).tendsto' 0 0 (map_zero _)
  · obtain ⟨⟨A, ε⟩, ⟨hA, hε⟩, hsub⟩ :=
      (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (σ := RingHom.id ℂ) (E := RapidDecaySeq d)
        (F := ℂ) Metric.nhds_basis_ball).mem_iff.1 hU
    have hbdd := RapidDecaySeq.isVonNBounded_iff.1 hA
    have hsup_bdd : ∀ α : Fin d → ℕ, BddAbove (Set.range fun a : A ↦ ‖a.1 α‖) := fun α ↦ by
      obtain ⟨C, -, hC⟩ := hbdd 0
      exact ⟨C, by rintro _ ⟨⟨a, ha⟩, rfl⟩; exact
        (RapidDecaySeq.norm_apply_le_seminorm_zero a α).trans (hC a ha).le⟩
    have hsup_nonneg : ∀ α : Fin d → ℕ, 0 ≤ ⨆ a : A, ‖a.1 α‖ := fun α ↦ by
      by_cases hne : Nonempty A
      · exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
      · rw [not_nonempty_iff] at hne; simp
    let w : RapidWeight d :=
      ⟨fun α ↦ (⨆ a : A, ‖a.1 α‖) + Real.exp (-multiIndexWeight α),
        ⟨fun α ↦ add_pos_of_nonneg_of_pos (hsup_nonneg α) (Real.exp_pos _), fun k ↦ by
          obtain ⟨C, hCpos, hC⟩ := hbdd k; obtain ⟨E, hE⟩ := exists_pow_mul_exp_neg_weight_le d k
          refine ⟨C + E, fun α ↦ ?_⟩
          have hsup_le : multiIndexWeight α ^ k * (⨆ a : A, ‖a.1 α‖) ≤ C := by
            by_cases hne : Nonempty A
            · rw [Real.mul_iSup_of_nonneg (pow_nonneg (multiIndexWeight_pos α).le k)]
              exact ciSup_le fun ⟨a, ha⟩ ↦
                (RapidDecaySeq.weight_pow_mul_norm_le_seminorm k a α).trans (hC a ha).le
            · rw [not_nonempty_iff] at hne; simp [hCpos.le]
          rw [mul_add]; exact add_le_add hsup_le (hE α)⟩⟩
    refine Filter.mem_of_superset
      (Filter.mem_iInf_of_mem w ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε,
        ((dualWeightSeminorm d w).ball_zero_eq_preimage_ball (r := ε)).symm.subset⟩)
      fun φ hφ ↦ hsub fun a ha ↦ ?_
    rw [Seminorm.mem_ball_zero] at hφ; rw [Metric.mem_ball, dist_zero_right]
    have ha_le : ∀ α : Fin d → ℕ, ‖a α‖ ≤ w.1 α := fun α ↦
      (le_ciSup (hsup_bdd α) (⟨a, ha⟩ : A)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hnorm_sum : Summable fun α : Fin d → ℕ ↦ ‖a α * φ (RapidDecaySeq.single d α)‖ :=
      (summable_rapidWeight_mul_norm w φ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_le α) (norm_nonneg _)
    have hφa_le : ‖φ a‖ ≤ ∑' α : Fin d → ℕ, ‖a α * φ (RapidDecaySeq.single d α)‖ := by
      rw [← (hasSum_strongDual_rapidDecaySeq_apply φ a).tsum_eq]
      exact norm_tsum_le_tsum_norm hnorm_sum
    have hle_w := hnorm_sum.tsum_le_tsum (fun α ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_le α) (norm_nonneg _))
      (summable_rapidWeight_mul_norm w φ)
    exact (hφa_le.trans hle_w).trans_lt hφ

/-- `StrongDual ℂ (RapidDecaySeq d)` is polynormable over `ℂ`. -/
theorem polynormableSpace_strongDual_rapidDecaySeq (d : ℕ) :
    PolynormableSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
  (withSeminorms_strongDual_rapidDecaySeq d).toPolynormableSpace

/-- Unconditional expansion of every `φ : StrongDual ℂ (RapidDecaySeq d)` in `evalCLM d α`. -/
theorem hasSum_strongDual_rapidDecaySeq_evalCLM {d : ℕ}
    (φ : StrongDual ℂ (RapidDecaySeq d)) :
    HasSum (fun α : Fin d → ℕ ↦ φ (RapidDecaySeq.single d α) • RapidDecaySeq.evalCLM d α) φ := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter,
    (withSeminorms_strongDual_rapidDecaySeq d).tendsto_nhds]
  intro w ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (summable_rapidWeight_mul_norm w φ) (ε / 2)
    (half_pos hε)
  rw [Filter.eventually_atTop]; refine ⟨s, fun F hF ↦ ?_⟩
  have hval : ∀ β : Fin d → ℕ,
      ((∑ α ∈ F, φ (RapidDecaySeq.single d α) • RapidDecaySeq.evalCLM d α) - φ)
        (RapidDecaySeq.single d β) =
        if β ∈ F then 0 else -φ (RapidDecaySeq.single d β) := fun β ↦ by
    simp only [sub_apply, sum_apply, smul_apply, RapidDecaySeq.evalCLM_apply, smul_eq_mul]
    by_cases hβ : β ∈ F
    · rw [Finset.sum_eq_single β]
      · simp [hβ]
      · intro α _ hne; simp [RapidDecaySeq.single_apply_of_ne hne]
      · exact fun hm ↦ absurd hβ hm
    · rw [Finset.sum_eq_zero]
      · simp [hβ]
      · intro α hα; simp [RapidDecaySeq.single_apply_of_ne (show α ≠ β from fun h ↦ hβ (h ▸ hα))]
  have hfin : ∀ t : Finset (Fin d → ℕ),
      ∑ β ∈ t, w.1 β *
        ‖((∑ α ∈ F, φ (RapidDecaySeq.single d α) • RapidDecaySeq.evalCLM d α) - φ)
          (RapidDecaySeq.single d β)‖ ≤ ε / 2 := fun t ↦ by
    have hrewrite :
        ∑ β ∈ t, w.1 β *
          ‖((∑ α ∈ F, φ (RapidDecaySeq.single d α) • RapidDecaySeq.evalCLM d α) - φ)
            (RapidDecaySeq.single d β)‖ =
          ∑ β ∈ t \ F, w.1 β * ‖φ (RapidDecaySeq.single d β)‖ := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := t) (s₂ := F))]
      have h1 : ∑ β ∈ t ∩ F, w.1 β *
          ‖((∑ α ∈ F, φ (RapidDecaySeq.single d α) • RapidDecaySeq.evalCLM d α) - φ)
            (RapidDecaySeq.single d β)‖ = 0 :=
        Finset.sum_eq_zero fun β hβ ↦ by simp [hval β, (Finset.mem_inter.1 hβ).2]
      have h2 : t \ (t ∩ F) = t \ F := by ext x; simp
      rw [h1, add_zero, h2]
      exact Finset.sum_congr rfl fun β hβ ↦ by simp [hval β, (Finset.mem_sdiff.1 hβ).2]
    rw [hrewrite]
    have hlt := hs (t \ F) (Finset.sdiff_disjoint.mono_right hF)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun β _ ↦ mul_nonneg (w.2.1 β).le (norm_nonneg _))]
      at hlt
    exact hlt.le
  rw [dualWeightSeminorm_def]
  linarith [(summable_rapidWeight_mul_norm w _).tsum_le_of_sum_le hfin]

/-- **Nuclearity of the strong dual of `RapidDecaySeq d`**: `StrongDual ℂ (RapidDecaySeq d)` is a
nuclear locally convex space over `ℂ`. -/
theorem isNuclearSpace_strongDual_rapidDecaySeq (d : ℕ) :
    IsNuclearSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) := by
  rcases d with _ | d
  · let ev0 : StrongDual ℂ (RapidDecaySeq 0) →ₗ[ℂ] ℂ :=
      { toFun := fun φ ↦ φ (RapidDecaySeq.single 0 0)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional ℂ (StrongDual ℂ (RapidDecaySeq 0)) :=
      FiniteDimensional.of_injective ev0 fun φ ψ h ↦ by
        ext a
        have ha : a = a 0 • RapidDecaySeq.single 0 0 := RapidDecaySeq.ext (funext fun α ↦ by
          have hα : α = 0 := Subsingleton.elim α 0; subst hα
          change a 0 = (a 0 • RapidDecaySeq.single 0 0) 0; simp)
        rw [ha, map_smul, map_smul]; exact congrArg (a 0 • ·) h
    exact IsNuclearSpace.of_finiteDimensional
  · refine IsNuclearSpace.of_withSeminorms (withSeminorms_strongDual_rapidDecaySeq (d + 1))
      (directed_dualWeightSeminorm (d + 1)) fun w ↦ ?_
    let w' : RapidWeight (d + 1) :=
      ⟨fun α ↦ multiIndexWeight α ^ (2 * (d + 1)) * w.1 α,
        ⟨fun α ↦ mul_pos (pow_pos (multiIndexWeight_pos α) _) (w.2.1 α), fun k ↦ by
          obtain ⟨C, hC⟩ := w.2.2 (k + 2 * (d + 1))
          exact ⟨C, fun α ↦ by simpa [pow_add, mul_assoc] using hC α⟩⟩⟩
    have hle : dualWeightSeminorm (d + 1) w ≤ (1 : ℝ≥0) • dualWeightSeminorm (d + 1) w' := by
      intro φ; rw [one_smul]
      refine (summable_rapidWeight_mul_norm w φ).tsum_le_tsum (fun α ↦ ?_)
        (summable_rapidWeight_mul_norm w' φ)
      have h1 : w.1 α ≤ w'.1 α := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_multiIndexWeight α)) (w.2.1 α).le
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    refine ⟨w', 1, hle, ?_⟩
    have : Infinite (Fin (d + 1) → ℕ) :=
      Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin (d + 1) ↦ n) fun _ _ h ↦ congrFun h 0
    obtain ⟨e⟩ : Nonempty (ℕ ≃ (Fin (d + 1) → ℕ)) :=
      ⟨(Denumerable.ofEncodableOfInfinite _).eqv.symm⟩
    have hbound : ∀ α : Fin (d + 1) → ℕ, ∀ φ : StrongDual ℂ (RapidDecaySeq (d + 1)),
        ‖((w'.1 α : ℝ) : ℂ) * φ (RapidDecaySeq.single (d + 1) α)‖ ≤
          1 * dualWeightSeminorm (d + 1) w' φ := fun α φ ↦ by
      rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w'.2.1 α).le,
        dualWeightSeminorm_def]
      exact (summable_rapidWeight_mul_norm w' φ).le_tsum α
        fun β _ ↦ mul_nonneg (w'.2.1 β).le (norm_nonneg _)
    let uLM : (Fin (d + 1) → ℕ) → StrongDual ℂ (RapidDecaySeq (d + 1)) →ₗ[ℂ] ℂ := fun α ↦
      { toFun := fun φ ↦ ((w'.1 α : ℝ) : ℂ) * φ (RapidDecaySeq.single (d + 1) α)
        map_add' := fun _ _ ↦ by simp [mul_add], map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
    let a : ℕ → ℂ := fun n ↦ (((multiIndexWeight (e n) ^ (2 * (d + 1)))⁻¹ : ℝ) : ℂ)
    let u : ℕ → StrongDual ℂ (dualWeightSeminorm (d + 1) w').LocalCompletion := fun n ↦
      (dualWeightSeminorm (d + 1) w').localCompletionLift (uLM (e n)) 1 (hbound (e n))
    let y : ℕ → (dualWeightSeminorm (d + 1) w).LocalCompletion := fun n ↦
      (((w.1 (e n))⁻¹ : ℝ) : ℂ) •
        (dualWeightSeminorm (d + 1) w).toLocalCompletion (RapidDecaySeq.evalCLM (d + 1) (e n))
    have ha_sum : Summable fun n ↦ ‖a n‖ :=
      ((summable_inv_multiIndexWeight_pow (d + 1)).comp_injective e.injective).congr fun n ↦ by
        simp only [Function.comp_apply, a, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (multiIndexWeight_pos _).le _))]
    have hu_le : ∀ n, ‖u n‖ ≤ 1 := fun n ↦
      (dualWeightSeminorm (d + 1) w').norm_localCompletionLift_le (uLM (e n)) 1 zero_le_one
        (hbound (e n))
    have hy_le : ∀ n, ‖y n‖ ≤ 1 := fun n ↦ by
      simp only [y, norm_smul, Complex.norm_real, Seminorm.norm_toLocalCompletion,
        dualWeightSeminorm_evalCLM, Real.norm_of_nonneg (inv_nonneg.2 (w.2.1 (e n)).le),
        inv_mul_cancel₀ (w.2.1 (e n)).ne', le_rfl]
    rw [TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum]
    refine ⟨a, u, y, ha_sum, hu_le, hy_le, fun v ↦ ?_⟩
    let op : ℕ → (dualWeightSeminorm (d + 1) w').LocalCompletion →L[ℂ]
        (dualWeightSeminorm (d + 1) w).LocalCompletion := fun n ↦ (a n • u n).smulRight (y n)
    have hop_sum : Summable fun n ↦ ‖op n‖ :=
      ha_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
        calc ‖a n‖ * ‖u n‖ * ‖y n‖ ≤ ‖a n‖ * 1 * 1 := by gcongr; exacts [hu_le n, hy_le n]
          _ = ‖a n‖ := by ring
    have hhas : ∀ z, HasSum (fun n ↦ a n • u n z • y n) ((∑' n, op n) z) := fun z ↦
      ((ContinuousLinearMap.apply ℂ (dualWeightSeminorm (d + 1) w).LocalCompletion z).hasSum
        hop_sum.of_norm.hasSum).congr_fun fun n ↦ by simp [op, smul_smul]
    have hT_eq : ∑' n, op n = Seminorm.localLinking hle := by
      ext z
      induction z using (dualWeightSeminorm (d + 1) w').localCompletionInduction with
      | hclosed => exact isClosed_eq (∑' n, op n).continuous (Seminorm.localLinking hle).continuous
      | ih φ =>
        let toLocW : StrongDual ℂ (RapidDecaySeq (d + 1)) →L[ℂ]
            (dualWeightSeminorm (d + 1) w).LocalCompletion :=
          ⟨(dualWeightSeminorm (d + 1) w).toLocalCompletion,
            Seminorm.continuous_toLocalCompletion
              ((withSeminorms_strongDual_rapidDecaySeq (d + 1)).continuous_seminorm w)⟩
        have hhas_φ : HasSum
            (fun n ↦ a n • u n ((dualWeightSeminorm (d + 1) w').toLocalCompletion φ) • y n)
            ((dualWeightSeminorm (d + 1) w).toLocalCompletion φ) :=
          ((e.hasSum_iff).2 (toLocW.hasSum (hasSum_strongDual_rapidDecaySeq_evalCLM φ))).congr_fun
            fun n ↦ by
              have hW0 : multiIndexWeight (e n) ^ (2 * (d + 1)) ≠ 0 :=
                (pow_pos (multiIndexWeight_pos (e n)) _).ne'
              have hw0 : w.1 (e n) ≠ 0 := (w.2.1 (e n)).ne'
              simp only [Function.comp_apply, toLocW, ContinuousLinearMap.coe_mk', map_smul,
                u, y, a, Seminorm.localCompletionLift_apply_toLocalCompletion, uLM,
                LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
              congr 1
              have hr : (multiIndexWeight (e n) ^ (2 * (d + 1)))⁻¹ *
                  (multiIndexWeight (e n) ^ (2 * (d + 1)) * w.1 (e n)) * (w.1 (e n))⁻¹ = 1 := by
                field_simp [hW0, hw0]
              calc (((multiIndexWeight (e n) ^ (2 * (d + 1)))⁻¹ : ℝ) : ℂ) *
                    (((multiIndexWeight (e n) ^ (2 * (d + 1)) * w.1 (e n) : ℝ) : ℂ) *
                      φ (RapidDecaySeq.single (d + 1) (e n)) * (((w.1 (e n))⁻¹ : ℝ) : ℂ))
                  = ((((multiIndexWeight (e n) ^ (2 * (d + 1)))⁻¹ *
                      (multiIndexWeight (e n) ^ (2 * (d + 1)) * w.1 (e n)) *
                      (w.1 (e n))⁻¹ : ℝ) : ℂ)) * φ (RapidDecaySeq.single (d + 1) (e n)) := by
                    push_cast; ring
                _ = φ (RapidDecaySeq.single (d + 1) (e n)) := by rw [hr]; simp
        rw [Seminorm.localLinking_apply_toLocalCompletion]
        exact (hhas ((dualWeightSeminorm (d + 1) w').toLocalCompletion φ)).unique hhas_φ
    exact hT_eq ▸ hhas v

/-- `StrongDual ℂ (RapidDecaySeq d)` is a Schwartz locally convex space (`IsSchwartzSpace`). -/
theorem isSchwartzSpace_strongDual_rapidDecaySeq (d : ℕ) :
    IsSchwartzSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
  have : IsNuclearSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
    isNuclearSpace_strongDual_rapidDecaySeq d
  IsNuclearSpace.toIsSchwartzSpace

/-- `StrongDual ℂ (RapidDecaySeq d)` is a complete uniform space. -/
theorem completeSpace_strongDual_rapidDecaySeq (d : ℕ) :
    CompleteSpace (StrongDual ℂ (RapidDecaySeq d)) := inferInstance

/-- **Montel property of `StrongDual ℂ (RapidDecaySeq d)`**. -/
theorem montelSpace_strongDual_rapidDecaySeq (d : ℕ) :
    MontelSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) := by
  have : PolynormableSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
    polynormableSpace_strongDual_rapidDecaySeq d
  have : IsSchwartzSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
    isSchwartzSpace_strongDual_rapidDecaySeq d
  exact ⟨fun _ hcl hbdd ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hcl hbdd⟩

private theorem lpTop_term_bound {d k : ℕ} (b : lp (fun _ : Fin d → ℕ ↦ ℂ) ⊤)
    (a : RapidDecaySeq d) (α : Fin d → ℕ) :
    ‖((multiIndexWeight α ^ k : ℝ) : ℂ) * b α * a α‖ ≤
      (‖b‖ * RapidDecaySeq.seminorm d (k + 2 * d) a) * (multiIndexWeight α ^ (2 * d))⁻¹ := by
  have hWk := pow_nonneg (multiIndexWeight_pos α).le k
  have hb : ‖b α‖ ≤ ‖b‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero b α
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hWk]
  calc multiIndexWeight α ^ k * ‖b α‖ * ‖a α‖
      ≤ multiIndexWeight α ^ k * ‖b‖ *
          (RapidDecaySeq.seminorm d (k + 2 * d) a * (multiIndexWeight α ^ (k + 2 * d))⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb hWk)
          (RapidDecaySeq.norm_apply_le_seminorm_mul_inv (k + 2 * d) a α) (norm_nonneg _)
          (mul_nonneg hWk (norm_nonneg b))
    _ = (‖b‖ * RapidDecaySeq.seminorm d (k + 2 * d) a) *
          ((multiIndexWeight α ^ (k + 2 * d))⁻¹ * multiIndexWeight α ^ k) := by ring
    _ = (‖b‖ * RapidDecaySeq.seminorm d (k + 2 * d) a) * (multiIndexWeight α ^ (2 * d))⁻¹ := by
        rw [weight_inv_pow_cancel]

private theorem summable_lpTop_pair {d k : ℕ} (b : lp (fun _ : Fin d → ℕ ↦ ℂ) ⊤)
    (a : RapidDecaySeq d) :
    Summable fun α : Fin d → ℕ ↦ ((multiIndexWeight α ^ k : ℝ) : ℂ) * b α * a α :=
  Summable.of_norm <| ((summable_inv_multiIndexWeight_pow d).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (lpTop_term_bound b a)

private noncomputable def lpTopToStrongDualCLM (d k : ℕ) :
    lp (fun _ : Fin d → ℕ ↦ ℂ) ⊤ →L[ℂ] StrongDual ℂ (RapidDecaySeq d) :=
  let evalF : lp (fun _ : Fin d → ℕ ↦ ℂ) ⊤ → StrongDual ℂ (RapidDecaySeq d) := fun b ↦
    let toLM : RapidDecaySeq d →ₗ[ℂ] ℂ :=
      { toFun := fun a ↦ ∑' α : Fin d → ℕ, ((multiIndexWeight α ^ k : ℝ) : ℂ) * b α * a α
        map_add' := fun a₁ a₂ ↦ by
          simpa only [add_apply, mul_add] using ((summable_lpTop_pair (k := k) b a₁).hasSum.add
            (summable_lpTop_pair (k := k) b a₂).hasSum).tsum_eq
        map_smul' := fun c a ↦ by
          simpa only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, mul_assoc] using
            ((summable_lpTop_pair (k := k) b a).hasSum.const_smul c).tsum_eq }
    { toLinearMap := toLM
      cont := WithSeminorms.continuous_normedSpace_rng ℂ (RapidDecaySeq.withSeminorms d) toLM <| by
        let S : ℝ := ∑' α : Fin d → ℕ, (multiIndexWeight α ^ (2 * d))⁻¹
        have hS0 : 0 ≤ S :=
          tsum_nonneg fun _ ↦ inv_nonneg.2 (pow_nonneg (multiIndexWeight_pos _).le _)
        refine ⟨{k + 2 * d}, ⟨‖b‖ * S, mul_nonneg (norm_nonneg b) hS0⟩, fun a ↦ ?_⟩
        have hnorm_sum := (summable_lpTop_pair (k := k) b a).norm
        have hle := (norm_tsum_le_tsum_norm hnorm_sum).trans <|
          (hnorm_sum.tsum_le_tsum (lpTop_term_bound b a)
            ((summable_inv_multiIndexWeight_pow d).mul_left _)).trans_eq tsum_mul_left
        change ‖∑' α, ((multiIndexWeight α ^ k : ℝ) : ℂ) * b α * a α‖ ≤
          (‖b‖ * S) * (({k + 2 * d} : Finset ℕ).sup (RapidDecaySeq.seminorm d)) a
        rw [Finset.sup_singleton]; exact hle.trans_eq (by ring) }
  let toLM : lp (fun _ : Fin d → ℕ ↦ ℂ) ⊤ →ₗ[ℂ] StrongDual ℂ (RapidDecaySeq d) :=
    { toFun := evalF
      map_add' := fun b₁ b₂ ↦ ContinuousLinearMap.ext fun a ↦ by
        change (∑' α, ((multiIndexWeight α ^ k : ℝ) : ℂ) * (b₁ + b₂) α * a α) =
          (∑' α, ((multiIndexWeight α ^ k : ℝ) : ℂ) * b₁ α * a α) +
            (∑' α, ((multiIndexWeight α ^ k : ℝ) : ℂ) * b₂ α * a α)
        simpa only [lp.coeFn_add, Pi.add_apply, mul_add, add_mul] using
          ((summable_lpTop_pair (k := k) b₁ a).hasSum.add
            (summable_lpTop_pair (k := k) b₂ a).hasSum).tsum_eq
      map_smul' := fun c b ↦ ContinuousLinearMap.ext fun a ↦ by
        change (∑' α, ((multiIndexWeight α ^ k : ℝ) : ℂ) * (c • b) α * a α) =
          c * ∑' α, ((multiIndexWeight α ^ k : ℝ) : ℂ) * b α * a α
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc] using
          ((summable_lpTop_pair (k := k) b a).hasSum.const_smul c).tsum_eq }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_normedSpace_dom (lp (fun _ : Fin d → ℕ ↦ ℂ) ⊤)
      (withSeminorms_strongDual_rapidDecaySeq d) toLM fun w ↦ by
        obtain ⟨D, hD⟩ := w.2.2 (k + 2 * d)
        let S : ℝ := ∑' α : Fin d → ℕ, (multiIndexWeight α ^ (2 * d))⁻¹
        have hS0 : 0 ≤ S :=
          tsum_nonneg fun _ ↦ inv_nonneg.2 (pow_nonneg (multiIndexWeight_pos _).le _)
        refine ⟨⟨max D 0 * S, mul_nonneg (le_max_right D 0) hS0⟩, fun b ↦ ?_⟩
        have hsingle : ∀ α : Fin d → ℕ,
            evalF b (RapidDecaySeq.single d α) = ((multiIndexWeight α ^ k : ℝ) : ℂ) * b α := by
          intro α; classical
          change (∑' β, ((multiIndexWeight β ^ k : ℝ) : ℂ) * b β * RapidDecaySeq.single d α β) = _
          have hfun : (fun β : Fin d → ℕ ↦
              ((multiIndexWeight β ^ k : ℝ) : ℂ) * b β * RapidDecaySeq.single d α β) =
              fun β ↦ if β = α then ((multiIndexWeight α ^ k : ℝ) : ℂ) * b α else 0 := by
            funext β; by_cases h : β = α
            · subst h; simp
            · simp [h, RapidDecaySeq.single_apply_of_ne h]
          rw [hfun, tsum_ite_eq]
        have hterm : ∀ α : Fin d → ℕ,
            w.1 α * ‖evalF b (RapidDecaySeq.single d α)‖ ≤
              (max D 0 * ‖b‖) * (multiIndexWeight α ^ (2 * d))⁻¹ := fun α ↦ by
          have hWk := pow_nonneg (multiIndexWeight_pos α).le k
          have hb : ‖b α‖ ≤ ‖b‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero b α
          have hw : w.1 α ≤ max D 0 * (multiIndexWeight α ^ (k + 2 * d))⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (multiIndexWeight_pos α) _), mul_comm]
            exact (hD α).trans (le_max_left _ _)
          have hnn : 0 ≤ max D 0 * (multiIndexWeight α ^ (k + 2 * d))⁻¹ :=
            mul_nonneg (le_max_right D 0) (inv_nonneg.2 (pow_nonneg (multiIndexWeight_pos α).le _))
          rw [hsingle α, norm_mul, Complex.norm_real, Real.norm_of_nonneg hWk]
          calc w.1 α * (multiIndexWeight α ^ k * ‖b α‖)
              ≤ (max D 0 * (multiIndexWeight α ^ (k + 2 * d))⁻¹) *
                  (multiIndexWeight α ^ k * ‖b‖) :=
                mul_le_mul hw (mul_le_mul_of_nonneg_left hb hWk)
                  (mul_nonneg hWk (norm_nonneg _)) hnn
            _ = (max D 0 * ‖b‖) *
                  ((multiIndexWeight α ^ (k + 2 * d))⁻¹ * multiIndexWeight α ^ k) := by ring
            _ = (max D 0 * ‖b‖) * (multiIndexWeight α ^ (2 * d))⁻¹ := by rw [weight_inv_pow_cancel]
        have hle := ((summable_rapidWeight_mul_norm w (evalF b)).tsum_le_tsum hterm
          ((summable_inv_multiIndexWeight_pow d).mul_left _)).trans_eq tsum_mul_left
        change ∑' α, w.1 α * ‖evalF b (RapidDecaySeq.single d α)‖ ≤ (max D 0 * S) * ‖b‖
        exact hle.trans_eq (by ring) }

private theorem lpTopToStrongDualCLM_single (d k : ℕ) (α : Fin d → ℕ) :
    lpTopToStrongDualCLM d k (lp.single (E := fun _ : Fin d → ℕ ↦ ℂ) ⊤ α 1) =
      ((multiIndexWeight α ^ k : ℝ) : ℂ) • RapidDecaySeq.evalCLM d α := by
  classical
  ext a
  simp only [smul_apply, RapidDecaySeq.evalCLM_apply, smul_eq_mul]
  change (∑' β, ((multiIndexWeight β ^ k : ℝ) : ℂ) *
    (lp.single (E := fun _ : Fin d → ℕ ↦ ℂ) ⊤ α 1) β * a β) =
    ((multiIndexWeight α ^ k : ℝ) : ℂ) * a α
  have hfun : (fun β : Fin d → ℕ ↦ ((multiIndexWeight β ^ k : ℝ) : ℂ) *
      (lp.single (E := fun _ : Fin d → ℕ ↦ ℂ) ⊤ α 1) β * a β) =
      fun β ↦ if β = α then ((multiIndexWeight α ^ k : ℝ) : ℂ) * a α else 0 := by
    funext β; by_cases h : β = α
    · subst h; simp [lp.single_apply]
    · simp [lp.single_apply, h]
  rw [hfun, tsum_ite_eq]

/-- **Barrelledness of `StrongDual ℂ (RapidDecaySeq d)`**. -/
theorem barrelledSpace_strongDual_rapidDecaySeq (d : ℕ) :
    BarrelledSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) := by
  refine ⟨fun p hp ↦ ?_⟩
  have hdecay : ∀ k : ℕ, ∃ C : ℝ, ∀ α : Fin d → ℕ,
      multiIndexWeight α ^ k * p (RapidDecaySeq.evalCLM d α) ≤ C := fun k ↦ by
    let T := lpTopToStrongDualCLM d k
    have hcont : Continuous (p.comp T.toLinearMap) :=
      Seminorm.continuous_of_lowerSemicontinuous _ (hp.comp T.continuous)
    obtain ⟨C, -, hC⟩ := Seminorm.bound_of_continuous_normedSpace (p.comp T.toLinearMap) hcont
    refine ⟨C, fun α ↦ ?_⟩
    have hstep := hC (lp.single (E := fun _ : Fin d → ℕ ↦ ℂ) ⊤ α 1)
    have hnorm : ‖lp.single (E := fun _ : Fin d → ℕ ↦ ℂ) ⊤ α (1 : ℂ)‖ = 1 := by
      simp [lp.norm_single (by simp : (0 : ENNReal) < ⊤)]
    change p (T (lp.single (E := fun _ : Fin d → ℕ ↦ ℂ) ⊤ α 1)) ≤ C * _ at hstep
    rw [hnorm, mul_one, lpTopToStrongDualCLM_single, map_smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (multiIndexWeight_pos α).le k)] at hstep
    exact hstep
  let w : RapidWeight d :=
    ⟨fun α ↦ p (RapidDecaySeq.evalCLM d α) + Real.exp (-multiIndexWeight α),
      ⟨fun α ↦ add_pos_of_nonneg_of_pos (apply_nonneg p _) (Real.exp_pos _), fun k ↦ by
        obtain ⟨C, hC⟩ := hdecay k; obtain ⟨E, hE⟩ := exists_pow_mul_exp_neg_weight_le d k
        exact ⟨C + E, fun α ↦ by rw [mul_add]; exact add_le_add (hC α) (hE α)⟩⟩⟩
  have hp_le : p ≤ dualWeightSeminorm d w := fun φ ↦
    (hp.isClosed_preimage (dualWeightSeminorm d w φ)).mem_of_tendsto
      (hasSum_strongDual_rapidDecaySeq_evalCLM φ) (Filter.Eventually.of_forall fun s ↦ by
        have h1 : p (∑ α ∈ s, φ (RapidDecaySeq.single d α) • RapidDecaySeq.evalCLM d α) ≤
            ∑ α ∈ s, ‖φ (RapidDecaySeq.single d α)‖ * p (RapidDecaySeq.evalCLM d α) :=
          (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s _).trans_eq <|
            Finset.sum_congr rfl fun α _ ↦ map_smul_eq_mul p _ _
        have h2 : ∑ α ∈ s, ‖φ (RapidDecaySeq.single d α)‖ * p (RapidDecaySeq.evalCLM d α) ≤
            ∑ α ∈ s, w.1 α * ‖φ (RapidDecaySeq.single d α)‖ :=
          Finset.sum_le_sum fun α _ ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le)
              (norm_nonneg _)
        exact (h1.trans h2).trans ((summable_rapidWeight_mul_norm w φ).sum_le_tsum s fun _ _ ↦
          mul_nonneg (w.2.1 _).le (norm_nonneg _)))
  exact Seminorm.continuous_of_le
    ((withSeminorms_strongDual_rapidDecaySeq d).continuous_seminorm w) hp_le

end RapidDecayDual

/-! ### Strong dual of Euclidean Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` -/

section EuclideanStrongDual

private theorem montelSpace_of_cle {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [hF : MontelSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    MontelSpace 𝕜 E := by
  refine ⟨fun s hs_cl hs_bdd ↦ ?_⟩
  have himg_comp : IsCompact (e '' s) :=
    hF.heine_borel (e '' s) (e.toHomeomorph.isClosedMap s hs_cl)
      (hs_bdd.image e.toContinuousLinearMap)
  have hpre : e.symm '' (e '' s) = s := by ext x; simp
  rw [← hpre]; exact himg_comp.image e.symm.continuous

private theorem barrelledSpace_of_cle {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [hF : BarrelledSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    BarrelledSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  have hcont : Continuous (p.comp e.symm.toLinearMap) :=
    hF.continuous_of_lowerSemicontinuous _ (hp.comp e.symm.continuous)
  have hcomp : (p.comp e.symm.toLinearMap) ∘ e = p := by funext x; simp
  rw [← hcomp]; exact hcont.comp e.continuous

/-- Continuous linear equivalence between `StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` and
`StrongDual ℂ (RapidDecaySeq d)`. -/
noncomputable def strongDualEquivRapidDecaySeqDualCLE (d : ℕ) :
    StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ] StrongDual ℂ (RapidDecaySeq d) :=
  (schwartzEquivRapidDecaySeqCLE d).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)

@[simp, grind =]
theorem strongDualEquivRapidDecaySeqDualCLE_apply (d : ℕ)
    (φ : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (a : RapidDecaySeq d) :
    strongDualEquivRapidDecaySeqDualCLE d φ a = φ ((schwartzEquivRapidDecaySeqCLE d).symm a) := rfl

@[simp, grind =]
theorem strongDualEquivRapidDecaySeqDualCLE_symm_apply (d : ℕ)
    (ψ : StrongDual ℂ (RapidDecaySeq d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (strongDualEquivRapidDecaySeqDualCLE d).symm ψ f = ψ (schwartzEquivRapidDecaySeqCLE d f) := rfl

/-- `StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is Hausdorff (`T2Space`). -/
theorem t2Space_strongDual (d : ℕ) :
    T2Space (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := inferInstance

/-- `StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a complete uniform space. -/
theorem completeSpace_strongDual (d : ℕ) :
    CompleteSpace (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := inferInstance

/-- **Nuclearity of tempered distributions**. -/
theorem isNuclearSpace_strongDual (d : ℕ) :
    IsNuclearSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
  have : IsNuclearSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
    isNuclearSpace_strongDual_rapidDecaySeq d
  IsNuclearSpace.of_continuousLinearEquiv (strongDualEquivRapidDecaySeqDualCLE d)

/-- `StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a Schwartz locally convex space. -/
theorem isSchwartzSpace_strongDual (d : ℕ) :
    IsSchwartzSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
  have : IsNuclearSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
    isNuclearSpace_strongDual d
  IsNuclearSpace.toIsSchwartzSpace

/-- **Montel property of tempered distributions**. -/
theorem montelSpace_strongDual (d : ℕ) :
    MontelSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
  have : MontelSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
    montelSpace_strongDual_rapidDecaySeq d
  montelSpace_of_cle (strongDualEquivRapidDecaySeqDualCLE d)

/-- **Barrelledness of tempered distributions**. -/
theorem barrelledSpace_strongDual (d : ℕ) :
    BarrelledSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
  have : BarrelledSpace ℂ (StrongDual ℂ (RapidDecaySeq d)) :=
    barrelledSpace_strongDual_rapidDecaySeq d
  barrelledSpace_of_cle (strongDualEquivRapidDecaySeqDualCLE d)

end EuclideanStrongDual

/-! ### Archimedean Schwartz space `ArchSchwartz F` of a number field -/

attribute [local instance] Classical.propDecidable

/-- The archimedean Schwartz space `𝓢(F_∞, ℂ)` of a number field `F`, realized canonically on
the Minkowski mixed space `NumberField.mixedEmbedding.mixedSpace F ≃ₜ InfiniteAdeleRing F`. -/
abbrev ArchSchwartz (F : Type*) [Field F] [NumberField F] : Type _ :=
  𝓢(NumberField.mixedEmbedding.mixedSpace F, ℂ)

section ArchimedeanEval

variable {F : Type*} [Field F] [NumberField F]

/-- Evaluation of `f : ArchSchwartz F` at `x : NumberField.InfiniteAdeleRing F`. -/
noncomputable def archSchwartzEval (f : ArchSchwartz F)
    (x : NumberField.InfiniteAdeleRing F) : ℂ :=
  f (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F x)

/-- Definitional formula for `NumberField.AdelicSchwartz.archSchwartzEval`. -/
theorem archSchwartzEval_def (f : ArchSchwartz F) (x : NumberField.InfiniteAdeleRing F) :
    archSchwartzEval f x = f (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F x) := rfl

@[simp, grind =]
theorem archSchwartzEval_zero (x : NumberField.InfiniteAdeleRing F) :
    archSchwartzEval (0 : ArchSchwartz F) x = 0 := rfl

@[simp, grind =]
theorem archSchwartzEval_add (f g : ArchSchwartz F) (x : NumberField.InfiniteAdeleRing F) :
    archSchwartzEval (f + g) x = archSchwartzEval f x + archSchwartzEval g x := rfl

@[simp, grind =]
theorem archSchwartzEval_neg (f : ArchSchwartz F) (x : NumberField.InfiniteAdeleRing F) :
    archSchwartzEval (-f) x = -archSchwartzEval f x := rfl

@[simp, grind =]
theorem archSchwartzEval_sub (f g : ArchSchwartz F) (x : NumberField.InfiniteAdeleRing F) :
    archSchwartzEval (f - g) x = archSchwartzEval f x - archSchwartzEval g x := rfl

@[simp, grind =]
theorem archSchwartzEval_smul (c : ℂ) (f : ArchSchwartz F)
    (x : NumberField.InfiniteAdeleRing F) :
    archSchwartzEval (c • f) x = c * archSchwartzEval f x := rfl

/-- Evaluating `archSchwartzEval f` at `(ringEquiv_mixedSpace F).symm y` recovers `f y`. -/
theorem archSchwartzEval_symm (f : ArchSchwartz F)
    (y : NumberField.mixedEmbedding.mixedSpace F) :
    archSchwartzEval f ((NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm y) = f y := by
  rw [archSchwartzEval_def, RingEquiv.apply_symm_apply]

/-- Injectivity of `archSchwartzEval`. -/
theorem archSchwartzEval_injective : Function.Injective (archSchwartzEval (F := F)) :=
  fun f g h ↦ by
    ext y
    have hy := congrFun h ((NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm y)
    simpa only [archSchwartzEval_symm] using hy

end ArchimedeanEval

section ArchimedeanStructure

variable (F : Type*) [Field F] [NumberField F]

/-- Real continuous linear equivalence identifying `mixedEmbedding.mixedSpace F` with
`EuclideanSpace ℝ (Fin (Module.finrank ℚ F))`. -/
noncomputable def mixedSpaceEquivEuclidean :
    NumberField.mixedEmbedding.mixedSpace F ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℚ F)) :=
  have hcard : Fintype.card (NumberField.mixedEmbedding.index F) = Module.finrank ℚ F := by
    rw [Fintype.card_congr (NumberField.mixedEmbedding.indexEquiv F),
      NumberField.Embeddings.card F ℂ]
  let b := (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).reindex
    (Fintype.equivFinOfCardEq hcard)
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm.trans b.repr.toContinuousLinearEquiv

/-- Complex continuous linear equivalence `ArchSchwartz F ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`. -/
noncomputable def archSchwartzEquivEuclideanCLE :
    ArchSchwartz F ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedSpaceEquivEuclidean F).symm)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedSpaceEquivEuclidean F))
    (fun f ↦ by ext x; simp) (fun g ↦ by ext x; simp)

@[simp, grind =]
theorem archSchwartzEquivEuclideanCLE_apply (f : ArchSchwartz F)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℚ F))) :
    archSchwartzEquivEuclideanCLE F f x = f ((mixedSpaceEquivEuclidean F).symm x) := rfl

@[simp, grind =]
theorem archSchwartzEquivEuclideanCLE_symm_apply
    (g : 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ))
    (y : NumberField.mixedEmbedding.mixedSpace F) :
    (archSchwartzEquivEuclideanCLE F).symm g y = g (mixedSpaceEquivEuclidean F y) := rfl

/-- Explicit nonzero witness in `ArchSchwartz F` pulled back from `hermitePiSchwartz _ 0`. -/
noncomputable def archSchwartzNonzero : ArchSchwartz F :=
  (archSchwartzEquivEuclideanCLE F).symm (SchwartzMap.hermitePiSchwartz (Module.finrank ℚ F) 0)

/-- The explicit witness `archSchwartzNonzero F` does not vanish at `0 : InfiniteAdeleRing F`. -/
theorem archSchwartzEval_archSchwartzNonzero_zero_ne_zero :
    archSchwartzEval (archSchwartzNonzero F) 0 ≠ 0 := by
  rw [archSchwartzEval_def, map_zero, archSchwartzNonzero,
    archSchwartzEquivEuclideanCLE_symm_apply, map_zero, SchwartzMap.hermitePiSchwartz_apply]
  refine Finset.prod_ne_zero_iff.2 fun _ _ ↦ ?_
  rw [Pi.zero_apply, TauCeti.hermiteFunction_zero]
  simp only [ne_eq, Complex.ofReal_eq_zero]; positivity

/-- The explicit witness `archSchwartzNonzero F` is nonzero in `ArchSchwartz F`. -/
theorem archSchwartzNonzero_ne_zero : archSchwartzNonzero F ≠ 0 := fun h ↦
  archSchwartzEval_archSchwartzNonzero_zero_ne_zero F (by rw [h, archSchwartzEval_zero])

/-- `ArchSchwartz F` is nontrivial for every number field `F`. -/
theorem nontrivial_archSchwartz : Nontrivial (ArchSchwartz F) :=
  ⟨⟨archSchwartzNonzero F, 0, archSchwartzNonzero_ne_zero F⟩⟩

/-- `ArchSchwartz F` is a complex Fréchet space. -/
theorem isFrechetSpace_archSchwartz : IsFrechetSpace ℂ (ArchSchwartz F) :=
  SchwartzMap.isFrechetSpace

/-- `ArchSchwartz F` is a complex nuclear space. -/
theorem isNuclearSpace_archSchwartz : IsNuclearSpace ℂ (ArchSchwartz F) :=
  have : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ) :=
    SchwartzMap.isNuclearSpace (Module.finrank ℚ F)
  IsNuclearSpace.of_continuousLinearEquiv (archSchwartzEquivEuclideanCLE F)

/-- `ArchSchwartz F` is a complex Schwartz locally convex space. -/
theorem isSchwartzSpace_archSchwartz : IsSchwartzSpace ℂ (ArchSchwartz F) :=
  have : IsNuclearSpace ℂ (ArchSchwartz F) := isNuclearSpace_archSchwartz F
  IsNuclearSpace.toIsSchwartzSpace

/-- `ArchSchwartz F` is a Montel space. -/
theorem montelSpace_archSchwartz : MontelSpace ℂ (ArchSchwartz F) := by
  have : IsFrechetSpace ℂ (ArchSchwartz F) := isFrechetSpace_archSchwartz F
  have : IsSchwartzSpace ℂ (ArchSchwartz F) := isSchwartzSpace_archSchwartz F
  exact ⟨fun _ hcl hbdd ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hcl hbdd⟩

/-- `ArchSchwartz F` is a barrelled space. -/
theorem barrelledSpace_archSchwartz : BarrelledSpace ℂ (ArchSchwartz F) :=
  have : IsFrechetSpace ℂ (ArchSchwartz F) := isFrechetSpace_archSchwartz F
  IsFrechetSpace.barrelledSpace

/-- Continuous linear equivalence between the strong duals of `ArchSchwartz F` and
`𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ)`. -/
noncomputable def strongDualArchSchwartzEquivEuclideanCLE :
    StrongDual ℂ (ArchSchwartz F) ≃L[ℂ]
      StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ) :=
  (archSchwartzEquivEuclideanCLE F).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)

@[simp, grind =]
theorem strongDualArchSchwartzEquivEuclideanCLE_apply (φ : StrongDual ℂ (ArchSchwartz F))
    (g : 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ)) :
    strongDualArchSchwartzEquivEuclideanCLE F φ g =
      φ ((archSchwartzEquivEuclideanCLE F).symm g) := rfl

@[simp, grind =]
theorem strongDualArchSchwartzEquivEuclideanCLE_symm_apply
    (ψ : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ)) (f : ArchSchwartz F) :
    (strongDualArchSchwartzEquivEuclideanCLE F).symm ψ f =
      ψ (archSchwartzEquivEuclideanCLE F f) := rfl

/-- `StrongDual ℂ (ArchSchwartz F)` is Hausdorff (`T2Space`). -/
theorem t2Space_strongDual_archSchwartz : T2Space (StrongDual ℂ (ArchSchwartz F)) := inferInstance

/-- `StrongDual ℂ (ArchSchwartz F)` is a complete uniform space. -/
theorem completeSpace_strongDual_archSchwartz : CompleteSpace (StrongDual ℂ (ArchSchwartz F)) :=
  inferInstance

/-- `StrongDual ℂ (ArchSchwartz F)` is a complex nuclear space. -/
theorem isNuclearSpace_strongDual_archSchwartz :
    IsNuclearSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
  have : IsNuclearSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ)) :=
    isNuclearSpace_strongDual (Module.finrank ℚ F)
  IsNuclearSpace.of_continuousLinearEquiv (strongDualArchSchwartzEquivEuclideanCLE F)

/-- `StrongDual ℂ (ArchSchwartz F)` is a complex Schwartz locally convex space. -/
theorem isSchwartzSpace_strongDual_archSchwartz :
    IsSchwartzSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
  have : IsNuclearSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
    isNuclearSpace_strongDual_archSchwartz F
  IsNuclearSpace.toIsSchwartzSpace

/-- `StrongDual ℂ (ArchSchwartz F)` is a Montel space. -/
theorem montelSpace_strongDual_archSchwartz :
    MontelSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
  have : MontelSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ)) :=
    montelSpace_strongDual (Module.finrank ℚ F)
  montelSpace_of_cle (strongDualArchSchwartzEquivEuclideanCLE F)

/-- `StrongDual ℂ (ArchSchwartz F)` is a barrelled space. -/
theorem barrelledSpace_strongDual_archSchwartz :
    BarrelledSpace ℂ (StrongDual ℂ (ArchSchwartz F)) :=
  have : BarrelledSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ F)), ℂ)) :=
    barrelledSpace_strongDual (Module.finrank ℚ F)
  barrelledSpace_of_cle (strongDualArchSchwartzEquivEuclideanCLE F)

end ArchimedeanStructure

end NumberField.AdelicSchwartz
