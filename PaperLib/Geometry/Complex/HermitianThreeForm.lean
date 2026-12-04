/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Geometry.Symplectic.AlmostComplex

import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NumberOperator
import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-!
# Bidegree Splitting and Primitive Decomposition of Hermitian Three-Forms

Pointwise linear algebra of real alternating `3`-forms and `2`-form-valued `1`-forms on a
finite-dimensional real inner product space `(V, ⟪·, ·⟫)` equipped with an orthogonal almost
complex structure `J`:

1. **Bidegree splitting**: `AlmostHermitian.threeFormMinus` (`Φ⁻`, the `(3, 0) + (0, 3)` part)
   and `AlmostHermitian.threeFormPlus` (`Φ⁺`, the `(2, 1) + (1, 2)` part), mutual orthogonality
   `AlmostHermitian.alternatingFormInner_threeFormMinus_threeFormPlus`, and Pythagorean identity
   `AlmostHermitian.normSq_threeForm_eq`.
2. **Lee covector and primitive component**: `AlmostHermitian.leeCovector`,
   `AlmostHermitian.primitiveThreeFormPlus`, `AlmostHermitian.leeCovector_threeFormMinus_eq_zero`,
   and `AlmostHermitian.normSq_threeFormPlus_eq`.
3. **Bianchi projector on `V* ⊗ Λ² V*`**: `AlmostHermitian.tensorTwoFormInner`,
   `AlmostHermitian.bianchiThreeForm`, and `AlmostHermitian.tracelessTorsionTensor`.
-/

public section
noncomputable section

open scoped RealInnerProductSpace

namespace AlmostHermitian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def jCLM (J : TauCeti.AlmostComplexStructure V) : V →L[ℝ] V :=
  J.toLinearMap.toContinuousLinearMap

@[simp]
private lemma jCLM_apply (J : TauCeti.AlmostComplexStructure V) (v : V) : jCLM J v = J v := rfl

private def jLinearIsometryEquiv (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) : V ≃ₗᵢ[ℝ] V where
  toLinearEquiv :=
    { toFun := fun v ↦ J v
      invFun := fun v ↦ -J v
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp
      map_add' := fun u v ↦ J.apply_add u v
      map_smul' := fun c v ↦ J.apply_smul c v }
  norm_map' := fun v ↦ by
    simp only [norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (hJ v v)

/-- Invariance of an orthonormal-basis bilinear trace under an orthogonal almost complex
structure `J`. -/
theorem sum_orthonormalBasis_bilin_J {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, B (J (b i)) (J (b i)) = ∑ i, B (b i) (b i) := by
  let bJ := b.map (jLinearIsometryEquiv J hJ)
  change ∑ i, B (bJ i) (bJ i) = ∑ i, B (b i) (b i)
  rw [← TauCeti.bilinFormTrace_eq_sum B bJ, ← TauCeti.bilinFormTrace_eq_sum B b]

private def jTwistTwoForm (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (Φ.curryLeft u).compContinuousLinearMap (jCLM J)
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add]
      map_smul' := fun r u ↦ by ext v; simp [map_smul] }
    (‖Φ‖ * ‖jCLM J‖ ^ 2)
    fun u ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff
        (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _))]
      intro v
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.curryLeft_apply_apply, Fin.prod_univ_two]
      calc ‖Φ (Matrix.vecCons u (fun i ↦ jCLM J (v i)))‖
          ≤ ‖Φ‖ * ∏ i : Fin 3, ‖Matrix.vecCons u (fun j ↦ jCLM J (v j)) i‖ :=
            Φ.le_opNorm _
        _ = ‖Φ‖ * (‖u‖ * (‖jCLM J (v 0)‖ * ‖jCLM J (v 1)‖)) := by
            rw [Fin.prod_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
            ring
        _ ≤ ‖Φ‖ * (‖u‖ * ((‖jCLM J‖ * ‖v 0‖) * (‖jCLM J‖ * ‖v 1‖))) := by
            gcongr
            · exact (jCLM J).le_opNorm (v 0)
            · exact (jCLM J).le_opNorm (v 1)
        _ = ‖Φ‖ * ‖jCLM J‖ ^ 2 * ‖u‖ * (‖v 0‖ * ‖v 1‖) := by ring

private lemma jTwistTwoForm_apply (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ)
    (u v w : V) : jTwistTwoForm J Φ u ![v, w] = Φ ![u, J v, J w] := by
  change Φ (Matrix.vecCons u (fun i ↦ J (![v, w] i))) = Φ ![u, J v, J w]
  congr 1
  ext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ V] in
private lemma threeForm_swap_zero_one (α : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    α ![a, b, c] = -α ![b, a, c] := by
  simpa using AlternatingMap.map_swap α.toAlternatingMap ![b, a, c]
    (by decide : (0 : Fin 3) ≠ 1)

omit [FiniteDimensional ℝ V] in
private lemma threeForm_swap_zero_two (α : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    α ![a, b, c] = -α ![c, b, a] := by
  have hvec : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) (2 : Fin 3) = ![c, b, a] := by
    ext i; fin_cases i <;> rfl
  have hs : α.toAlternatingMap (![a, b, c] ∘ Equiv.swap (0 : Fin 3) (2 : Fin 3)) =
      -α.toAlternatingMap ![a, b, c] :=
    AlternatingMap.map_swap α.toAlternatingMap ![a, b, c] (by decide : (0 : Fin 3) ≠ 2)
  rw [hvec] at hs
  exact neg_eq_iff_eq_neg.mp hs.symm

omit [FiniteDimensional ℝ V] in
private lemma threeForm_swap_one_two (α : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    α ![a, b, c] = -α ![a, c, b] := by
  have hvec : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) (2 : Fin 3) = ![a, c, b] := by
    ext i; fin_cases i <;> rfl
  have hs : α.toAlternatingMap (![a, b, c] ∘ Equiv.swap (1 : Fin 3) (2 : Fin 3)) =
      -α.toAlternatingMap ![a, b, c] :=
    AlternatingMap.map_swap α.toAlternatingMap ![a, b, c] (by decide : (1 : Fin 3) ≠ 2)
  rw [hvec] at hs
  exact neg_eq_iff_eq_neg.mp hs.symm

omit [FiniteDimensional ℝ V] in
private lemma twoForm_swap_zero_one (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : V) :
    ω ![a, b] = -ω ![b, a] := by
  simpa using AlternatingMap.map_swap ω.toAlternatingMap ![b, a]
    (by decide : (0 : Fin 2) ≠ 1)

omit [FiniteDimensional ℝ V] in
theorem threeForm_isLinearMap_one (α : V [⋀^Fin 3]→L[ℝ] ℝ) (v w : V) :
    IsLinearMap ℝ (fun u ↦ α ![u, v, w]) where
  map_add u₁ u₂ := by simpa using α.toAlternatingMap.map_vecCons_add ![v, w] u₁ u₂
  map_smul c u := by simpa using α.toAlternatingMap.map_vecCons_smul ![v, w] c u

omit [FiniteDimensional ℝ V] in
theorem threeForm_isLinearMap_two (α : V [⋀^Fin 3]→L[ℝ] ℝ) (u w : V) :
    IsLinearMap ℝ (fun v ↦ α ![u, v, w]) where
  map_add v₁ v₂ := by
    rw [threeForm_swap_zero_one α u (v₁ + v₂) w, threeForm_swap_zero_one α u v₁ w,
      threeForm_swap_zero_one α u v₂ w, (threeForm_isLinearMap_one α u w).map_add]
    ring
  map_smul c v := by
    rw [threeForm_swap_zero_one α u (c • v) w, threeForm_swap_zero_one α u v w,
      (threeForm_isLinearMap_one α u w).map_smul]
    ring

omit [FiniteDimensional ℝ V] in
theorem threeForm_isLinearMap_three (α : V [⋀^Fin 3]→L[ℝ] ℝ) (u v : V) :
    IsLinearMap ℝ (fun w ↦ α ![u, v, w]) where
  map_add w₁ w₂ := by
    rw [threeForm_swap_zero_two α u v (w₁ + w₂), threeForm_swap_zero_two α u v w₁,
      threeForm_swap_zero_two α u v w₂, (threeForm_isLinearMap_one α v u).map_add]
    ring
  map_smul c w := by
    rw [threeForm_swap_zero_two α u v (c • w), threeForm_swap_zero_two α u v w,
      (threeForm_isLinearMap_one α v u).map_smul]
    ring

omit [FiniteDimensional ℝ V] in
theorem threeForm_cyclic_apply (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    Φ ![a, b, c] = Φ ![b, c, a] := by
  have hs1 := threeForm_swap_zero_two Φ a b c
  have hs2 := threeForm_swap_zero_one Φ c b a
  linarith

omit [FiniteDimensional ℝ V] in
theorem twoForm_isLinearMap_one (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V) :
    IsLinearMap ℝ (fun u ↦ ω ![u, v]) where
  map_add u₁ u₂ := by simpa using ω.toAlternatingMap.map_vecCons_add ![v] u₁ u₂
  map_smul c u := by simpa using ω.toAlternatingMap.map_vecCons_smul ![v] c u

omit [FiniteDimensional ℝ V] in
theorem twoForm_isLinearMap_two (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (u : V) :
    IsLinearMap ℝ (fun v ↦ ω ![u, v]) where
  map_add v₁ v₂ := by
    rw [twoForm_swap_zero_one ω u (v₁ + v₂), twoForm_swap_zero_one ω u v₁,
      twoForm_swap_zero_one ω u v₂, (twoForm_isLinearMap_one ω u).map_add]
    ring
  map_smul c v := by
    rw [twoForm_swap_zero_one ω u (c • v), twoForm_swap_zero_one ω u v,
      (twoForm_isLinearMap_one ω u).map_smul]
    ring

private lemma alternatize_jTwistTwoForm_apply (J : TauCeti.AlmostComplexStructure V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    ContinuousAlternatingMap.alternatizeUncurryFin (jTwistTwoForm J Φ) ![u, v, w] =
      Φ ![J u, J v, w] + Φ ![J u, v, J w] + Φ ![u, J v, J w] := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have hr1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  have htail : Fin.tail ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    htail, jTwistTwoForm_apply, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one, hr1, hr2,
    Fin.val_two, neg_one_sq, Matrix.cons_val]
  rw [threeForm_swap_zero_one Φ v (J u) (J w), threeForm_swap_zero_one Φ w (J u) (J v),
    threeForm_swap_one_two Φ (J u) w (J v)]
  ring

/-- The `(3, 0) + (0, 3)` component `Φ⁻` of a real alternating `3`-form `Φ` on `(V, J)`, given by
`Φ⁻(u, v, w) = (1 / 4) (Φ(u, v, w) - Φ(J u, J v, w) - Φ(J u, v, J w) - Φ(u, J v, J w))`. -/
def threeFormMinus (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V [⋀^Fin 3]→L[ℝ] ℝ :=
  (4⁻¹ : ℝ) • (Φ - ContinuousAlternatingMap.alternatizeUncurryFin (jTwistTwoForm J Φ))

/-- Explicit triple evaluation of `threeFormMinus J Φ`. -/
@[simp, grind =]
theorem threeFormMinus_apply (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ)
    (u v w : V) :
    threeFormMinus J Φ ![u, v, w] =
      (4⁻¹ : ℝ) * (Φ ![u, v, w] - Φ ![J u, J v, w] - Φ ![J u, v, J w] - Φ ![u, J v, J w]) := by
  rw [threeFormMinus, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    alternatize_jTwistTwoForm_apply, smul_eq_mul]
  ring

/-- The `(2, 1) + (1, 2)` component `Φ⁺ = Φ - Φ⁻` of a real alternating `3`-form `Φ` on
`(V, J)`. -/
@[expose] def threeFormPlus (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V [⋀^Fin 3]→L[ℝ] ℝ :=
  Φ - threeFormMinus J Φ

/-- Explicit triple evaluation of `threeFormPlus J Φ`. -/
@[simp, grind =]
theorem threeFormPlus_apply (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ)
    (u v w : V) :
    threeFormPlus J Φ ![u, v, w] =
      (4⁻¹ : ℝ) *
        (3 * Φ ![u, v, w] + Φ ![J u, J v, w] + Φ ![J u, v, J w] + Φ ![u, J v, J w]) := by
  rw [threeFormPlus, ContinuousAlternatingMap.sub_apply, threeFormMinus_apply]
  ring

/-- Bidegree decomposition `Φ⁻ + Φ⁺ = Φ` for real alternating `3`-forms. -/
@[simp]
theorem threeFormMinus_add_threeFormPlus (J : TauCeti.AlmostComplexStructure V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) : threeFormMinus J Φ + threeFormPlus J Φ = Φ :=
  add_sub_cancel _ _

@[simp]
theorem threeFormMinus_zero (J : TauCeti.AlmostComplexStructure V) :
    threeFormMinus J (0 : V [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
  ext v; have hv : v = ![v 0, v 1, v 2] := (FinVec.etaExpand_eq v).symm; rw [hv]; simp

@[simp]
theorem threeFormPlus_zero (J : TauCeti.AlmostComplexStructure V) :
    threeFormPlus J (0 : V [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
  ext v; have hv : v = ![v 0, v 1, v 2] := (FinVec.etaExpand_eq v).symm; rw [hv]; simp

theorem threeFormPlus_def (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    threeFormPlus J Φ = Φ - threeFormMinus J Φ := rfl

theorem threeFormMinus_apply_J_left_middle (J : TauCeti.AlmostComplexStructure V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    threeFormMinus J Φ ![J u, J v, w] = -threeFormMinus J Φ ![u, v, w] := by
  simp only [threeFormMinus_apply, J.apply_apply]
  have ha : Φ ![-u, -v, w] = -Φ ![u, -v, w] := (threeForm_isLinearMap_one Φ (-v) w).map_neg u
  have hb : Φ ![u, -v, w] = -Φ ![u, v, w] := (threeForm_isLinearMap_two Φ u w).map_neg v
  have h2 : Φ ![-u, J v, J w] = -Φ ![u, J v, J w] :=
    (threeForm_isLinearMap_one Φ (J v) (J w)).map_neg u
  have h3 : Φ ![J u, -v, J w] = -Φ ![J u, v, J w] :=
    (threeForm_isLinearMap_two Φ (J u) (J w)).map_neg v
  linarith

theorem threeFormMinus_apply_J_left_right (J : TauCeti.AlmostComplexStructure V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    threeFormMinus J Φ ![J u, v, J w] = -threeFormMinus J Φ ![u, v, w] := by
  have hs1 := threeForm_swap_one_two (threeFormMinus J Φ) (J u) v (J w)
  have hs2 := threeForm_swap_one_two (threeFormMinus J Φ) u v w
  rw [hs1, threeFormMinus_apply_J_left_middle, hs2, neg_neg]

theorem threeFormMinus_apply_J_middle_right (J : TauCeti.AlmostComplexStructure V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    threeFormMinus J Φ ![u, J v, J w] = -threeFormMinus J Φ ![u, v, w] := by
  have hs1 := threeForm_swap_zero_one (threeFormMinus J Φ) u (J v) (J w)
  have hs2 := threeForm_swap_zero_one (threeFormMinus J Φ) u v w
  rw [hs1, threeFormMinus_apply_J_left_right, hs2, neg_neg]

theorem threeFormPlus_J_sum_eq_two_mul (J : TauCeti.AlmostComplexStructure V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    threeFormPlus J Φ ![u, v, w] + threeFormPlus J Φ ![J u, J v, w] +
      threeFormPlus J Φ ![J u, v, J w] + threeFormPlus J Φ ![u, J v, J w] =
      2 * threeFormPlus J Φ ![u, v, w] := by
  have h1 : threeFormPlus J Φ ![u, v, w] = Φ ![u, v, w] - threeFormMinus J Φ ![u, v, w] := rfl
  have h2 : threeFormPlus J Φ ![J u, J v, w] =
      Φ ![J u, J v, w] - threeFormMinus J Φ ![J u, J v, w] := rfl
  have h3 : threeFormPlus J Φ ![J u, v, J w] =
      Φ ![J u, v, J w] - threeFormMinus J Φ ![J u, v, J w] := rfl
  have h4 : threeFormPlus J Φ ![u, J v, J w] =
      Φ ![u, J v, J w] - threeFormMinus J Φ ![u, J v, J w] := rfl
  rw [h1, h2, h3, h4, threeFormMinus_apply_J_left_middle, threeFormMinus_apply_J_left_right,
    threeFormMinus_apply_J_middle_right, threeFormMinus_apply]
  ring

private lemma alternatingFormInner_zero_eq (β : V [⋀^Fin 0]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 0 β β = β ![] ^ 2 := by
  have hbasis : TauCeti.alternatingFormEquiv V 0 (exteriorPower.ιMulti ℝ 0 ![]) ![] = 1 := by
    rw [TauCeti.alternatingFormEquiv_ιMulti_apply]
    simp [Matrix.det_isEmpty]
  have hβ : TauCeti.alternatingFormEquiv V 0
      ((β ![]) • exteriorPower.ιMulti ℝ 0 ![]) = β := by
    ext v
    have hv : v = ![] := by ext i; exact Fin.elim0 i
    rw [hv, map_smul, ContinuousAlternatingMap.smul_apply, hbasis, smul_eq_mul, mul_one]
  conv_lhs => rw [← hβ]
  rw [TauCeti.alternatingFormInner_alternatingFormEquiv, inner_smul_left, inner_smul_right,
    exteriorPower.inner_ιMulti_ιMulti]
  simp [Matrix.det_isEmpty, sq]

theorem alternatingFormInner_one_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin 1]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 1 α α = ∑ i, α ![b i] ^ 2 := by
  have h1 := b.sum_alternatingFormInner_curryLeft (n := 0) α
  simp only [Nat.cast_zero, zero_add, one_mul] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alternatingFormInner_zero_eq]
  congr 1

theorem alternatingFormInner_two_self_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 2 α α =
      (2⁻¹ : ℝ) * ∑ i, ∑ j, α ![b i, b j] ^ 2 := by
  have h1 := b.sum_sum_alternatingFormInner_curryLeft_curryLeft (n := 0) α
  simp only [Nat.cast_zero, zero_add] at h1
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h1
  have h1' : ∑ j, ∑ i, TauCeti.alternatingFormInner V 0 ((α.curryLeft (b j)).curryLeft (b i))
      ((α.curryLeft (b j)).curryLeft (b i)) =
      2 * TauCeti.alternatingFormInner V 2 α α := h1
  have h2 : ∑ j, ∑ i, TauCeti.alternatingFormInner V 0 ((α.curryLeft (b j)).curryLeft (b i))
      ((α.curryLeft (b j)).curryLeft (b i)) =
      ∑ i, ∑ j, α ![b i, b j] ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alternatingFormInner_zero_eq]
    have hc : ((α.curryLeft (b j)).curryLeft (b i)) ![] = α ![b j, b i] := by
      simp [ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [hc, twoForm_swap_zero_one α (b j) (b i)]
    ring
  linarith

theorem alternatingFormInner_two_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 2 α β =
      (2⁻¹ : ℝ) * ∑ i, ∑ j, α ![b i, b j] * β ![b i, b j] := by
  have hpol : 4 * TauCeti.alternatingFormInner V 2 α β =
      TauCeti.alternatingFormInner V 2 (α + β) (α + β) -
        TauCeti.alternatingFormInner V 2 (α - β) (α - β) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [TauCeti.alternatingFormInner_comm β α]
    ring
  rw [alternatingFormInner_two_self_eq_sum b (α + β),
    alternatingFormInner_two_self_eq_sum b (α - β)] at hpol
  have hsum : (∑ i, ∑ j, (α + β) ![b i, b j] ^ 2) -
      (∑ i, ∑ j, (α - β) ![b i, b j] ^ 2) =
      4 * ∑ i, ∑ j, α ![b i, b j] * β ![b i, b j] := by
    simp only [← Finset.sum_sub_distrib, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

theorem alternatingFormInner_three_self_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin 3]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 3 α α =
      (6⁻¹ : ℝ) * ∑ i, ∑ j, ∑ k, α ![b i, b j, b k] ^ 2 := by
  have h1 := b.sum_sum_alternatingFormInner_curryLeft_curryLeft (n := 1) α
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h1
  have h1' : ∑ j, ∑ i, TauCeti.alternatingFormInner V 1 ((α.curryLeft (b j)).curryLeft (b i))
      ((α.curryLeft (b j)).curryLeft (b i)) =
      6 * TauCeti.alternatingFormInner V 3 α α := h1
  have h2 : ∑ j, ∑ i, TauCeti.alternatingFormInner V 1 ((α.curryLeft (b j)).curryLeft (b i))
      ((α.curryLeft (b j)).curryLeft (b i)) =
      ∑ i, ∑ j, ∑ k, α ![b i, b j, b k] ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alternatingFormInner_one_eq_sum b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : ((α.curryLeft (b j)).curryLeft (b i)) ![b k] = α ![b j, b i, b k] := by
      simp [ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [hc, threeForm_swap_zero_one α (b j) (b i) (b k)]
    ring
  linarith

theorem alternatingFormInner_three_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin 3]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 3 α β =
      (6⁻¹ : ℝ) * ∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![b i, b j, b k] := by
  have hpol : 4 * TauCeti.alternatingFormInner V 3 α β =
      TauCeti.alternatingFormInner V 3 (α + β) (α + β) -
        TauCeti.alternatingFormInner V 3 (α - β) (α - β) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [TauCeti.alternatingFormInner_comm β α]
    ring
  rw [alternatingFormInner_three_self_eq_sum b (α + β),
    alternatingFormInner_three_self_eq_sum b (α - β)] at hpol
  have hsum : (∑ i, ∑ j, ∑ k, (α + β) ![b i, b j, b k] ^ 2) -
      (∑ i, ∑ j, ∑ k, (α - β) ![b i, b j, b k] ^ 2) =
      4 * ∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![b i, b j, b k] := by
    simp only [← Finset.sum_sub_distrib, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

theorem sum_three_apply_J_left_middle (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (f g : V → V → V → ℝ)
    (hf1 : ∀ v w, IsLinearMap ℝ (fun u ↦ f u v w)) (hf2 : ∀ u w, IsLinearMap ℝ (fun v ↦ f u v w))
    (hg1 : ∀ v w, IsLinearMap ℝ (fun u ↦ g u v w)) (hg2 : ∀ u w, IsLinearMap ℝ (fun v ↦ g u v w)) :
    let b := stdOrthonormalBasis ℝ V
    ∑ i, ∑ j, ∑ k, f (J (b i)) (J (b j)) (b k) * g (J (b i)) (J (b j)) (b k) =
      ∑ i, ∑ j, ∑ k, f (b i) (b j) (b k) * g (b i) (b j) (b k) := by
  intro b
  have hstep1 :
      (∑ i, ∑ j, ∑ k,
        f (J (b i)) (J (b j)) (b k) * g (J (b i)) (J (b j)) (b k)) =
        ∑ i, ∑ j, ∑ k,
          f (b i) (J (b j)) (b k) * g (b i) (J (b j)) (b k) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun u' ↦ f u (J (b j)) (b k) * g u' (J (b j)) (b k)
            map_add' := fun a c ↦ by rw [(hg1 _ _).map_add]; ring
            map_smul' := fun r a ↦ by simp [(hg1 _ _).map_smul]; ring }
        map_add' := fun a c ↦ LinearMap.ext fun u' ↦ by simp [(hf1 _ _).map_add]; ring
        map_smul' := fun r a ↦ LinearMap.ext fun u' ↦ by simp [(hf1 _ _).map_smul]; ring }
    simpa [B] using sum_orthonormalBasis_bilin_J b J hJ B
  rw [hstep1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        { toFun := fun v' ↦ f (b i) v (b k) * g (b i) v' (b k)
          map_add' := fun a c ↦ by rw [(hg2 _ _).map_add]; ring
          map_smul' := fun r a ↦ by simp [(hg2 _ _).map_smul]; ring }
      map_add' := fun a c ↦ LinearMap.ext fun v' ↦ by simp [(hf2 _ _).map_add]; ring
      map_smul' := fun r a ↦ LinearMap.ext fun v' ↦ by simp [(hf2 _ _).map_smul]; ring }
  simpa [B] using sum_orthonormalBasis_bilin_J b J hJ B

theorem sum_three_apply_J_left_right (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (f g : V → V → V → ℝ)
    (hf1 : ∀ v w, IsLinearMap ℝ (fun u ↦ f u v w)) (hf3 : ∀ u v, IsLinearMap ℝ (fun w ↦ f u v w))
    (hg1 : ∀ v w, IsLinearMap ℝ (fun u ↦ g u v w)) (hg3 : ∀ u v, IsLinearMap ℝ (fun w ↦ g u v w)) :
    let b := stdOrthonormalBasis ℝ V
    ∑ i, ∑ j, ∑ k, f (J (b i)) (b j) (J (b k)) * g (J (b i)) (b j) (J (b k)) =
      ∑ i, ∑ j, ∑ k, f (b i) (b j) (b k) * g (b i) (b j) (b k) := by
  intro b
  have hstep1 :
      (∑ i, ∑ j, ∑ k,
        f (J (b i)) (b j) (J (b k)) * g (J (b i)) (b j) (J (b k))) =
        ∑ i, ∑ j, ∑ k,
          f (b i) (b j) (J (b k)) * g (b i) (b j) (J (b k)) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun u' ↦ f u (b j) (J (b k)) * g u' (b j) (J (b k))
            map_add' := fun a c ↦ by rw [(hg1 _ _).map_add]; ring
            map_smul' := fun r a ↦ by simp [(hg1 _ _).map_smul]; ring }
        map_add' := fun a c ↦ LinearMap.ext fun u' ↦ by simp [(hf1 _ _).map_add]; ring
        map_smul' := fun r a ↦ LinearMap.ext fun u' ↦ by simp [(hf1 _ _).map_smul]; ring }
    simpa [B] using sum_orthonormalBasis_bilin_J b J hJ B
  rw [hstep1]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦
        { toFun := fun w' ↦ f (b i) (b j) w * g (b i) (b j) w'
          map_add' := fun a c ↦ by rw [(hg3 _ _).map_add]; ring
          map_smul' := fun r a ↦ by simp [(hg3 _ _).map_smul]; ring }
      map_add' := fun a c ↦ LinearMap.ext fun w' ↦ by simp [(hf3 _ _).map_add]; ring
      map_smul' := fun r a ↦ LinearMap.ext fun w' ↦ by simp [(hf3 _ _).map_smul]; ring }
  simpa [B] using sum_orthonormalBasis_bilin_J b J hJ B

theorem sum_three_apply_J_middle_right (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (f g : V → V → V → ℝ)
    (hf2 : ∀ u w, IsLinearMap ℝ (fun v ↦ f u v w)) (hf3 : ∀ u v, IsLinearMap ℝ (fun w ↦ f u v w))
    (hg2 : ∀ u w, IsLinearMap ℝ (fun v ↦ g u v w)) (hg3 : ∀ u v, IsLinearMap ℝ (fun w ↦ g u v w)) :
    let b := stdOrthonormalBasis ℝ V
    ∑ i, ∑ j, ∑ k, f (b i) (J (b j)) (J (b k)) * g (b i) (J (b j)) (J (b k)) =
      ∑ i, ∑ j, ∑ k, f (b i) (b j) (b k) * g (b i) (b j) (b k) := by
  intro b
  have hstep1 :
      (∑ i, ∑ j, ∑ k,
        f (b i) (J (b j)) (J (b k)) * g (b i) (J (b j)) (J (b k))) =
        ∑ i, ∑ j, ∑ k,
          f (b i) (b j) (J (b k)) * g (b i) (b j) (J (b k)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦
          { toFun := fun v' ↦ f (b i) v (J (b k)) * g (b i) v' (J (b k))
            map_add' := fun a c ↦ by rw [(hg2 _ _).map_add]; ring
            map_smul' := fun r a ↦ by simp [(hg2 _ _).map_smul]; ring }
        map_add' := fun a c ↦ LinearMap.ext fun v' ↦ by simp [(hf2 _ _).map_add]; ring
        map_smul' := fun r a ↦ LinearMap.ext fun v' ↦ by simp [(hf2 _ _).map_smul]; ring }
    simpa [B] using sum_orthonormalBasis_bilin_J b J hJ B
  rw [hstep1]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦
        { toFun := fun w' ↦ f (b i) (b j) w * g (b i) (b j) w'
          map_add' := fun a c ↦ by rw [(hg3 _ _).map_add]; ring
          map_smul' := fun r a ↦ by simp [(hg3 _ _).map_smul]; ring }
      map_add' := fun a c ↦ LinearMap.ext fun w' ↦ by simp [(hf3 _ _).map_add]; ring
      map_smul' := fun r a ↦ LinearMap.ext fun w' ↦ by simp [(hf3 _ _).map_smul]; ring }
  simpa [B] using sum_orthonormalBasis_bilin_J b J hJ B

/-- Orthogonality of `(3, 0) + (0, 3)` forms and `(2, 1) + (1, 2)` forms under the Gram inner
product `TauCeti.alternatingFormInner V 3`. -/
theorem alternatingFormInner_threeFormMinus_threeFormPlus
    (J : TauCeti.AlmostComplexStructure V) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (Φ Ψ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 3 (threeFormMinus J Φ) (threeFormPlus J Ψ) = 0 := by
  let b := stdOrthonormalBasis ℝ V
  rw [alternatingFormInner_three_eq_sum b]
  set α := threeFormMinus J Φ
  set β := threeFormPlus J Ψ
  have h1 := sum_three_apply_J_left_middle J hJ
    (fun u v w ↦ α ![u, v, w]) (fun u v w ↦ β ![u, v, w])
    (threeForm_isLinearMap_one α) (threeForm_isLinearMap_two α)
    (threeForm_isLinearMap_one β) (threeForm_isLinearMap_two β)
  have h2 := sum_three_apply_J_left_right J hJ
    (fun u v w ↦ α ![u, v, w]) (fun u v w ↦ β ![u, v, w])
    (threeForm_isLinearMap_one α) (threeForm_isLinearMap_three α)
    (threeForm_isLinearMap_one β) (threeForm_isLinearMap_three β)
  have h3 := sum_three_apply_J_middle_right J hJ
    (fun u v w ↦ α ![u, v, w]) (fun u v w ↦ β ![u, v, w])
    (threeForm_isLinearMap_two α) (threeForm_isLinearMap_three α)
    (threeForm_isLinearMap_two β) (threeForm_isLinearMap_three β)
  dsimp only at h1 h2 h3
  have h1' : (∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![b i, b j, b k]) =
      -(∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![J (b i), J (b j), b k]) := by
    dsimp only [b]
    rw [← h1]
    simp only [α, threeFormMinus_apply_J_left_middle, neg_mul, Finset.sum_neg_distrib]
  have h2' : (∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![b i, b j, b k]) =
      -(∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![J (b i), b j, J (b k)]) := by
    dsimp only [b]
    rw [← h2]
    simp only [α, threeFormMinus_apply_J_left_right, neg_mul, Finset.sum_neg_distrib]
  have h3' : (∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![b i, b j, b k]) =
      -(∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![b i, J (b j), J (b k)]) := by
    dsimp only [b]
    rw [← h3]
    simp only [α, threeFormMinus_apply_J_middle_right, neg_mul, Finset.sum_neg_distrib]
  have hsum4 :
      4 * ∑ i, ∑ j, ∑ k, α ![b i, b j, b k] * β ![b i, b j, b k] =
        ∑ i, ∑ j, ∑ k, α ![b i, b j, b k] *
          (β ![b i, b j, b k] - β ![J (b i), J (b j), b k] -
            β ![J (b i), b j, J (b k)] - β ![b i, J (b j), J (b k)]) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hzero :
      (∑ i, ∑ j, ∑ k, α ![b i, b j, b k] *
        (β ![b i, b j, b k] - β ![J (b i), J (b j), b k] -
          β ![J (b i), b j, J (b k)] - β ![b i, J (b j), J (b k)])) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hβ : β ![b i, b j, b k] - β ![J (b i), J (b j), b k] -
        β ![J (b i), b j, J (b k)] - β ![b i, J (b j), J (b k)] = 0 := by
      have hsum := threeFormPlus_J_sum_eq_two_mul J Ψ (b i) (b j) (b k)
      change β ![b i, b j, b k] + β ![J (b i), J (b j), b k] +
        β ![J (b i), b j, J (b k)] + β ![b i, J (b j), J (b k)] = 2 * β ![b i, b j, b k] at hsum
      linarith
    rw [hβ, mul_zero]
  linarith

/-- Pythagorean norm decomposition `‖Φ‖² = ‖Φ⁻‖² + ‖Φ⁺‖²` for real `3`-forms. -/
theorem normSq_threeForm_eq (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 3 Φ Φ =
      TauCeti.alternatingFormInner V 3 (threeFormMinus J Φ) (threeFormMinus J Φ) +
        TauCeti.alternatingFormInner V 3 (threeFormPlus J Φ) (threeFormPlus J Φ) := by
  have hsplit : Φ = threeFormMinus J Φ + threeFormPlus J Φ :=
    (threeFormMinus_add_threeFormPlus J Φ).symm
  conv_lhs => rw [hsplit]
  simp only [map_add, LinearMap.add_apply]
  rw [TauCeti.alternatingFormInner_comm (threeFormPlus J Φ) (threeFormMinus J Φ),
    alternatingFormInner_threeFormMinus_threeFormPlus J hJ Φ Φ]
  ring

private def fundamentalPreForm (J : TauCeti.AlmostComplexStructure V) :
    V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
        (innerSL ℝ (jCLM J u))
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add]
      map_smul' := fun r u ↦ by ext v; simp [map_smul] }
    ‖jCLM J‖
    fun u ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro v
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hev : (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
          (innerSL ℝ (jCLM J u))) v = ⟪jCLM J u, v 0⟫ := rfl
      have hprod : (∏ i : Fin 1, ‖v i‖) = ‖v 0‖ := by
        rw [Fin.prod_univ_succ]; simp
      rw [hev, hprod, Real.norm_eq_abs]
      calc |⟪jCLM J u, v 0⟫| ≤ ‖jCLM J u‖ * ‖v 0‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖jCLM J‖ * ‖u‖) * ‖v 0‖ := by gcongr; exact (jCLM J).le_opNorm u

private lemma fundamentalPreForm_apply (J : TauCeti.AlmostComplexStructure V) (u v : V) :
    fundamentalPreForm J u ![v] = ⟪J u, v⟫ := by
  simp [fundamentalPreForm, jCLM]

/-- Pointwise fundamental `2`-form `F(u, v) = ⟪J u, v⟫` of an orthogonal almost complex
structure `J` on a real inner product space `V`. -/
def fundamentalTwoFormPointwise (J : TauCeti.AlmostComplexStructure V) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin (fundamentalPreForm J)

theorem fundamentalTwoFormPointwise_apply (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (u v : V) :
    fundamentalTwoFormPointwise J ![u, v] = ⟪J u, v⟫ := by
  rw [fundamentalTwoFormPointwise, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr1 : Fin.removeNth 1 ![u, v] = ![u] := by ext i; fin_cases i; rfl
  have htail : Fin.tail ![u, v] = ![v] := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    htail, fundamentalPreForm_apply, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_one, hr1, smul_eq_mul]
  have hskew : ⟪J v, u⟫ = -⟪J u, v⟫ := by
    have h := hJ (J v) u
    rw [J.apply_apply, inner_neg_left, real_inner_comm] at h
    linarith
  linarith

/-- The Lee covector `α_Φ ∈ V*` of an alternating `3`-form `Φ`, defined by
`α_Φ(v) = (1 / 2) ∑_i Φ(v, e_i, J e_i)`. -/
@[expose] def leeCovector (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ∑ i,
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm
      ((Φ.curryLeft (stdOrthonormalBasis ℝ V i)).curryLeft (J (stdOrthonormalBasis ℝ V i)))

/-- Explicit evaluation of `AlmostHermitian.leeCovector`. -/
@[simp, grind =]
theorem leeCovector_apply (J : TauCeti.AlmostComplexStructure V) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ)
    (v : V) :
    leeCovector J Φ v =
      (2⁻¹ : ℝ) * ∑ i, Φ ![v, stdOrthonormalBasis ℝ V i, J (stdOrthonormalBasis ℝ V i)] := by
  rw [leeCovector, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm
      ((Φ.curryLeft (stdOrthonormalBasis ℝ V i)).curryLeft (J (stdOrthonormalBasis ℝ V i))) v =
      ((Φ.curryLeft (stdOrthonormalBasis ℝ V i)).curryLeft (J (stdOrthonormalBasis ℝ V i)))
        ![v] := by
    change ((Φ.curryLeft (stdOrthonormalBasis ℝ V i)).curryLeft (J (stdOrthonormalBasis ℝ V i)))
      (fun _ ↦ v) = _
    congr 1; ext j; fin_cases j; rfl
  rw [h0, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  exact (threeForm_cyclic_apply Φ v _ _).symm

/-- The Lee covector of any `(3, 0) + (0, 3)` form `Φ⁻` vanishes identically. -/
theorem leeCovector_threeFormMinus_eq_zero (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    leeCovector J (threeFormMinus J Φ) = 0 := by
  ext v
  rw [leeCovector_apply, zero_apply, mul_eq_zero]
  right
  let b := stdOrthonormalBasis ℝ V
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun w ↦ threeFormMinus J Φ ![v, u, J w]
          map_add' := fun w₁ w₂ ↦ by
            rw [J.apply_add]
            exact (threeForm_isLinearMap_three (threeFormMinus J Φ) v u).map_add _ _
          map_smul' := fun r w ↦ by
            rw [J.apply_smul]
            exact (threeForm_isLinearMap_three (threeFormMinus J Φ) v u).map_smul r _ }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦
        (threeForm_isLinearMap_two (threeFormMinus J Φ) v (J w)).map_add u₁ u₂
      map_smul' := fun r u ↦ LinearMap.ext fun w ↦
        (threeForm_isLinearMap_two (threeFormMinus J Φ) v (J w)).map_smul r u }
  have hinv := sum_orthonormalBasis_bilin_J b J hJ B
  dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at hinv
  have hneg :
      (∑ i, threeFormMinus J Φ ![v, J (b i), J (J (b i))]) =
        -(∑ i, threeFormMinus J Φ ![v, b i, J (b i)]) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [threeFormMinus_apply_J_middle_right]
  linarith

@[simp]
theorem leeCovector_zero (J : TauCeti.AlmostComplexStructure V) :
    leeCovector J (0 : V [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
  ext v; simp [leeCovector_apply]

/-- View a continuous linear functional `α : V →L[ℝ] ℝ` as a `1`-form `V [⋀^Fin 1]→L[ℝ] ℝ`. -/
@[expose] def covectorToOneForm (α : V →L[ℝ] ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) α

omit [FiniteDimensional ℝ V] in
@[simp]
theorem covectorToOneForm_apply (α : V →L[ℝ] ℝ) (v : V) :
    covectorToOneForm α ![v] = α v := by
  simp [covectorToOneForm]

omit [FiniteDimensional ℝ V] in
@[simp]
theorem covectorToOneForm_zero :
    covectorToOneForm (0 : V →L[ℝ] ℝ) = 0 := by
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, covectorToOneForm_apply]
  simp

/-- The primitive `(2, 1) + (1, 2)` component `Φ₀⁺ = Φ⁺ - (1 / (n - 1)) α_Φ ∧ F` when
`dim V ≥ 4` (`n = dim V / 2 ≥ 2`), and `Φ⁺` when `dim V < 4`. -/
@[expose] def primitiveThreeFormPlus (J : TauCeti.AlmostComplexStructure V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) : V [⋀^Fin 3]→L[ℝ] ℝ :=
  if 4 ≤ Module.finrank ℝ V then
    threeFormPlus J Φ -
      (((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ)⁻¹) •
        (covectorToOneForm (leeCovector J Φ)).wedge (fundamentalTwoFormPointwise J)
  else
    threeFormPlus J Φ

omit [FiniteDimensional ℝ V] in
private lemma wedge_one_two_apply (α : V →L[ℝ] ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    ((covectorToOneForm α).wedge ω) ![u, v, w] =
      α u * ω ![v, w] - α v * ω ![u, w] + α w * ω ![u, v] := by
  have h0 : ((covectorToOneForm α).wedge ω) ![u, v, w] =
      ((covectorToOneForm α).wedge ω).curryLeft u ![v, w] := rfl
  rw [h0, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (covectorToOneForm α) ω u ![v, w]]
  simp only [Nat.zero_add, pow_one, neg_smul, one_smul]
  have h1 : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((covectorToOneForm α).curryLeft u) ω
      (![v, w] ∘ Fin.cast (by omega)) = α u * ω ![v, w] := by
    rw [ContinuousAlternatingMap.pairedWedge_apply]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.factorial_two, Nat.cast_ofNat, one_mul,
      smul_eq_mul, Function.comp_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousLinearMap.mul_apply']
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have h1term : ω (fun j : Fin 2 ↦ ![v, w] (Fin.cast (by omega)
        ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 0 j)))) = ω ![v, w] := by
      congr 1; ext i; fin_cases i <;> rfl
    have h2term : ω (fun j : Fin 2 ↦ ![v, w] (Fin.cast (by omega)
        ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 0 j)))) = -ω ![v, w] := by
      have hvec : (fun j : Fin 2 ↦ ![v, w] (Fin.cast (by omega)
          ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 0 j)))) = ![w, v] := by
        ext i; fin_cases i <;> rfl
      rw [hvec]
      simpa using AlternatingMap.map_swap ω.toAlternatingMap ![v, w]
        (by decide : (0 : Fin 2) ≠ 1)
    have hc1 : ∀ σ : Equiv.Perm (Fin 2),
        (covectorToOneForm α) (Matrix.vecCons u fun i ↦ ![v, w] (Fin.cast (by omega)
          (σ (Fin.castAdd 2 i)))) = α u := by
      intro σ
      have hvec : (Matrix.vecCons u fun i ↦ ![v, w] (Fin.cast (by omega)
          (σ (Fin.castAdd 2 i)))) = ![u] := by
        ext i; fin_cases i; rfl
      rw [hvec, covectorToOneForm_apply]
    rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
      hc1, hc1, h1term, h2term]
    simp only [Equiv.Perm.sign_one, one_smul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.neg_smul]
    ring
  have h2 : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (covectorToOneForm α) (ω.curryLeft u) ![v, w] =
      α v * ω ![u, w] - α w * ω ![u, v] := by
    rw [ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.curryLeft_apply_apply]
  change (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((covectorToOneForm α).curryLeft u) ω
      (![v, w] ∘ Fin.cast (by omega))) +
    -(ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (covectorToOneForm α) (ω.curryLeft u) ![v, w]) = _
  rw [h1, h2]
  ring

@[simp]
theorem primitiveThreeFormPlus_zero (J : TauCeti.AlmostComplexStructure V) :
    primitiveThreeFormPlus J (0 : V [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
  rw [primitiveThreeFormPlus, threeFormPlus_zero, leeCovector_zero]
  split_ifs
  · ext w
    have hw : w = ![w 0, w 1, w 2] := (FinVec.etaExpand_eq w).symm
    rw [hw, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      wedge_one_two_apply]
    simp
  · rfl

omit [FiniteDimensional ℝ V] in
private lemma even_finrank_of_almostComplexStructure (J : TauCeti.AlmostComplexStructure V) :
    Even (Module.finrank ℝ V) := by
  have hcomp := LinearMap.det_comp J.toLinearMap J.toLinearMap
  have hneg : J.toLinearMap.comp J.toLinearMap = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun v ↦ by simp [J.apply_apply v]
  rw [hneg, LinearMap.det_smul, LinearMap.det_id, mul_one, ← sq] at hcomp
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h1 : (-1 : ℝ) ^ Module.finrank ℝ V = -1 := hodd.neg_one_pow
  have h2 : 0 ≤ LinearMap.det J.toLinearMap ^ 2 := sq_nonneg _
  linarith

omit [FiniteDimensional ℝ V] in
private lemma orthonormalBasis_sum_inner_smul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (w : V) :
    (∑ k, ⟪w, b k⟫ • b k) = w := by
  simpa [real_inner_comm, b.repr_apply_apply] using b.sum_repr w

private lemma alternatingFormInner_wedge_fundamentalTwoFormPointwise
    (J : TauCeti.AlmostComplexStructure V) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (η : V →L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 3 Φ
        ((covectorToOneForm η).wedge (fundamentalTwoFormPointwise J)) =
      ∑ i, leeCovector J Φ (stdOrthonormalBasis ℝ V i) * η (stdOrthonormalBasis ℝ V i) := by
  let b := stdOrthonormalBasis ℝ V
  rw [alternatingFormInner_three_eq_sum b]
  simp only [wedge_one_two_apply, fundamentalTwoFormPointwise_apply J hJ]
  have ht2 : (∑ i, ∑ j, ∑ k, Φ ![b i, b j, b k] * (η (b j) * ⟪J (b i), b k⟫)) =
      -(∑ i, ∑ j, ∑ k, Φ ![b i, b j, b k] * (η (b i) * ⟪J (b j), b k⟫)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsw : Φ ![b j, b i, b k] = -Φ ![b i, b j, b k] := by
      simpa using AlternatingMap.map_swap Φ.toAlternatingMap ![b i, b j, b k]
        (by decide : (0 : Fin 3) ≠ 1)
    rw [hsw]; ring
  have ht3 : (∑ i, ∑ j, ∑ k, Φ ![b i, b j, b k] * (η (b k) * ⟪J (b i), b j⟫)) =
      ∑ i, ∑ j, ∑ k, Φ ![b i, b j, b k] * (η (b i) * ⟪J (b j), b k⟫) := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [threeForm_cyclic_apply Φ (b i) (b j) (b k),
      threeForm_cyclic_apply Φ (b j) (b k) (b i)]
  have hcomb : (∑ i, ∑ j, ∑ k, Φ ![b i, b j, b k] *
      (η (b i) * ⟪J (b j), b k⟫ - η (b j) * ⟪J (b i), b k⟫ + η (b k) * ⟪J (b i), b j⟫)) =
      3 * ∑ i, ∑ j, ∑ k, Φ ![b i, b j, b k] * (η (b i) * ⟪J (b j), b k⟫) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  have hinner : ∀ i j,
      (∑ k, Φ ![b i, b j, b k] * (η (b i) * ⟪J (b j), b k⟫)) =
        η (b i) * Φ ![b i, b j, J (b j)] := by
    intro i j
    let L : V →ₗ[ℝ] ℝ := (threeForm_isLinearMap_three Φ (b i) (b j)).mk'
    have hL : ∀ w, L w = Φ ![b i, b j, w] := fun _ ↦ rfl
    calc
      (∑ k, Φ ![b i, b j, b k] * (η (b i) * ⟪J (b j), b k⟫))
        = η (b i) * ∑ k, ⟪J (b j), b k⟫ * L (b k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [hL]; ring
      _ = η (b i) * L (∑ k, ⟪J (b j), b k⟫ • b k) := by
            rw [map_sum]; simp [smul_eq_mul]
      _ = η (b i) * Φ ![b i, b j, J (b j)] := by rw [orthonormalBasis_sum_inner_smul b, hL]
  rw [hcomb]
  simp only [hinner, leeCovector_apply, ← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [b]
  ring

private lemma leeCovector_wedge_fundamentalTwoFormPointwise
    (J : TauCeti.AlmostComplexStructure V) (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (η : V →L[ℝ] ℝ) :
    leeCovector J ((covectorToOneForm η).wedge (fundamentalTwoFormPointwise J)) =
      (((Module.finrank ℝ V : ℝ) / 2 - 1)) • η := by
  ext v
  rw [leeCovector_apply, smul_apply, smul_eq_mul]
  simp only [wedge_one_two_apply, fundamentalTwoFormPointwise_apply J hJ]
  let b := stdOrthonormalBasis ℝ V
  have h1 : (∑ i, η v * ⟪J (b i), J (b i)⟫) = (Module.finrank ℝ V : ℝ) * η v := by
    simp only [hJ, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (∑ i, η (b i) * ⟪J v, J (b i)⟫) = η v := by
    simp only [hJ]
    calc
      (∑ i, η (b i) * ⟪v, b i⟫) = ∑ i, ⟪v, b i⟫ * η (b i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = η (∑ i, ⟪v, b i⟫ • b i) := by rw [map_sum]; simp [smul_eq_mul]
      _ = η v := by rw [orthonormalBasis_sum_inner_smul b]
  have h3 : (∑ i, η (J (b i)) * ⟪J v, b i⟫) = -η v := by
    let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun w ↦ -(η u * ⟪v, w⟫)
            map_add' := fun w₁ w₂ ↦ by rw [inner_add_right]; ring
            map_smul' := fun r w ↦ by simp [inner_smul_right]; ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by simp; ring
        map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by simp; ring }
    have hinv := sum_orthonormalBasis_bilin_J b J hJ B
    dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at hinv
    have hrew : (∑ i, η (J (b i)) * ⟪J v, b i⟫) = ∑ i, -(η (J (b i)) * ⟪v, J (b i)⟫) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : ⟪J v, b i⟫ = -⟪v, J (b i)⟫ := by
        have h := hJ (J v) (b i)
        rw [J.apply_apply, inner_neg_left] at h
        linarith
      rw [hs]; ring
    rw [hrew, hinv, Finset.sum_neg_distrib]
    congr 1
    calc
      (∑ i, η (b i) * ⟪v, b i⟫) = η (∑ i, ⟪v, b i⟫ • b i) := by
        rw [map_sum]; simp [smul_eq_mul, mul_comm]
      _ = η v := by rw [orthonormalBasis_sum_inner_smul b]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

private lemma leeCovector_threeFormPlus_eq (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    leeCovector J (threeFormPlus J Φ) = leeCovector J Φ := by
  have hadd : leeCovector J (threeFormMinus J Φ + threeFormPlus J Φ) =
      leeCovector J (threeFormMinus J Φ) + leeCovector J (threeFormPlus J Φ) := by
    ext v
    simp only [leeCovector_apply, add_apply, ContinuousAlternatingMap.add_apply,
      Finset.sum_add_distrib, mul_add]
  rw [threeFormMinus_add_threeFormPlus, leeCovector_threeFormMinus_eq_zero J hJ Φ, zero_add] at hadd
  exact hadd.symm

/-- Orthogonal norm decomposition `‖Φ⁺‖² = ‖Φ₀⁺‖² + (1 / (n - 1)) ‖α_Φ‖²` in real dimension
`2 n ≥ 4`. -/
theorem normSq_threeFormPlus_eq (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (hdim : 4 ≤ Module.finrank ℝ V)
    (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 3 (threeFormPlus J Φ) (threeFormPlus J Φ) =
      TauCeti.alternatingFormInner V 3 (primitiveThreeFormPlus J Φ) (primitiveThreeFormPlus J Φ) +
        (((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ)⁻¹) *
          TauCeti.alternatingFormInner V 1 (covectorToOneForm (leeCovector J Φ))
            (covectorToOneForm (leeCovector J Φ)) := by
  let b := stdOrthonormalBasis ℝ V
  set α := leeCovector J Φ
  set F := fundamentalTwoFormPointwise J
  set c : ℝ := ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ)⁻¹
  have heven := even_finrank_of_almostComplexStructure J
  obtain ⟨n, hn⟩ := heven
  have hn2 : 2 ≤ n := by omega
  have hdiv : Module.finrank ℝ V / 2 = n := by omega
  have hcast : ((Module.finrank ℝ V : ℝ) / 2 - 1) = ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) := by
    rw [hn, show (n + n) / 2 = n by omega]
    push_cast
    ring
  have hcne : ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) ≠ 0 := by
    rw [hdiv]
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hprim : primitiveThreeFormPlus J Φ =
      threeFormPlus J Φ - c • ((covectorToOneForm α).wedge F) := by
    simp [primitiveThreeFormPlus, hdim, c, α, F]
  have hsplit : threeFormPlus J Φ =
      primitiveThreeFormPlus J Φ + c • ((covectorToOneForm α).wedge F) := by
    rw [hprim]; abel
  have horth : TauCeti.alternatingFormInner V 3 (primitiveThreeFormPlus J Φ)
      ((covectorToOneForm α).wedge F) = 0 := by
    rw [hprim, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      alternatingFormInner_wedge_fundamentalTwoFormPointwise J hJ (threeFormPlus J Φ) α,
      alternatingFormInner_wedge_fundamentalTwoFormPointwise J hJ ((covectorToOneForm α).wedge F) α,
      leeCovector_threeFormPlus_eq J hJ Φ, leeCovector_wedge_fundamentalTwoFormPointwise J hJ α,
      hcast]
    simp only [smul_apply, smul_eq_mul, c]
    have hsum : (∑ i, (((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) * α (b i)) * α (b i)) =
        ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) * ∑ i, α (b i) * α (b i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    dsimp only [b, α]
    field_simp [hcne]
    ring
  have hwedgeNorm : TauCeti.alternatingFormInner V 3 ((covectorToOneForm α).wedge F)
      ((covectorToOneForm α).wedge F) =
      ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) *
        TauCeti.alternatingFormInner V 1 (covectorToOneForm α) (covectorToOneForm α) := by
    rw [alternatingFormInner_wedge_fundamentalTwoFormPointwise J hJ
        ((covectorToOneForm α).wedge F) α,
      leeCovector_wedge_fundamentalTwoFormPointwise J hJ α, hcast,
      alternatingFormInner_one_eq_sum b]
    simp only [smul_apply, smul_eq_mul, covectorToOneForm_apply, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [b]; ring
  conv_lhs => rw [hsplit]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [TauCeti.alternatingFormInner_comm ((covectorToOneForm α).wedge F)
      (primitiveThreeFormPlus J Φ), horth, hwedgeNorm]
  simp only [c]
  field_simp [hcne]
  ring

/-- Standard Gram inner product on `V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ` (representing `T^*M ⊗ Λ^2 T^*M`). -/
@[expose] def tensorTwoFormInner (T₁ T₂ : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  ∑ i, TauCeti.alternatingFormInner V 2
    (T₁ (stdOrthonormalBasis ℝ V i)) (T₂ (stdOrthonormalBasis ℝ V i))

theorem tensorTwoFormInner_eq_sum (T₁ T₂ : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    tensorTwoFormInner T₁ T₂ =
      (2⁻¹ : ℝ) * ∑ i, ∑ j, ∑ k,
        T₁ (stdOrthonormalBasis ℝ V i)
            ![stdOrthonormalBasis ℝ V j, stdOrthonormalBasis ℝ V k] *
          T₂ (stdOrthonormalBasis ℝ V i)
            ![stdOrthonormalBasis ℝ V j, stdOrthonormalBasis ℝ V k] := by
  let b := stdOrthonormalBasis ℝ V
  rw [tensorTwoFormInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ alternatingFormInner_two_eq_sum b (T₁ (b i)) (T₂ (b i))

@[simp]
theorem tensorTwoFormInner_zero_left (T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    tensorTwoFormInner 0 T = 0 := by
  simp [tensorTwoFormInner]

@[simp]
theorem tensorTwoFormInner_zero_right (T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    tensorTwoFormInner T 0 = 0 := by
  simp [tensorTwoFormInner]

/-- The cyclic Bianchi `3`-form projector `(𝔟T)(u, v, w) = (1 / 3)(T(u, v, w) + T(v, w, u) +
T(w, u, v))` on `T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ`. -/
@[expose] def bianchiThreeForm (T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) : V [⋀^Fin 3]→L[ℝ] ℝ :=
  (3⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin T

omit [FiniteDimensional ℝ V] in
@[simp, grind =]
theorem bianchiThreeForm_apply (T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    bianchiThreeForm T ![u, v, w] =
      (3⁻¹ : ℝ) * (T u ![v, w] + T v ![w, u] + T w ![u, v]) := by
  rw [bianchiThreeForm, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have hr1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    Fin.val_one, pow_one, neg_smul, Matrix.cons_val_one, hr1, hr2,
    Matrix.cons_val, smul_eq_mul]
  have htail : Fin.tail ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
  have hsw : T v ![u, w] = -T v ![w, u] := by
    simpa using AlternatingMap.map_swap (T v).toAlternatingMap ![w, u]
      (by decide : (0 : Fin 2) ≠ 1)
  rw [htail, hsw]
  norm_num

/-- View a real `3`-form `Φ : V [⋀^Fin 3]→L[ℝ] ℝ` as a `2`-form-valued `1`-form
`u ↦ Φ.curryLeft u`. -/
@[expose] def threeFormToTensorTwoForm (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ :=
  Φ.curryLeft

omit [FiniteDimensional ℝ V] in
@[simp]
theorem threeFormToTensorTwoForm_apply (Φ : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) :
    threeFormToTensorTwoForm Φ u ![v, w] = Φ ![u, v, w] := by
  simp [threeFormToTensorTwoForm, ContinuousAlternatingMap.curryLeft_apply_apply]

/-- The Bianchi-traceless component `T⁰ = T - 𝔟T` of `T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ`. -/
@[expose] def tracelessTorsionTensor (T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ :=
  T - threeFormToTensorTwoForm (bianchiThreeForm T)

omit [FiniteDimensional ℝ V] in
@[simp, grind =]
theorem tracelessTorsionTensor_apply (T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    tracelessTorsionTensor T u ![v, w] =
      T u ![v, w] - bianchiThreeForm T ![u, v, w] := rfl

omit [FiniteDimensional ℝ V] in
theorem tracelessTorsionTensor_cyclic_sum_eq_zero
    (T : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    tracelessTorsionTensor T u ![v, w] + tracelessTorsionTensor T v ![w, u] +
      tracelessTorsionTensor T w ![u, v] = 0 := by
  simp only [tracelessTorsionTensor_apply]
  rw [← threeForm_cyclic_apply (bianchiThreeForm T) u v w,
    threeForm_cyclic_apply (bianchiThreeForm T) w u v, bianchiThreeForm_apply]
  ring

end AlmostHermitian
