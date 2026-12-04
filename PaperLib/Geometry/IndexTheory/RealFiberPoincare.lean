/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CompactFirst
public import TauCeti.Geometry.Manifold.DeRham.RealLine
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# One-Dimensional Fiber Poincaré Lemma

Proves the one-dimensional Fiber Poincaré Lemma on `(ℝ × M₁) × M₂` for vertically compactly
supported de Rham cohomology `H^•_{c,1}` using Bott–Tu's cylinder homotopy operator
`TauCeti.homotopyOperator`: `H⁰_{c,1}((ℝ × M₁) × M₂) = 0` and exterior wedging with any
`e₁ ∈ H¹_c(ℝ)` satisfying `∫ e₁ = 1` gives `H^k_{c,1}(M₁ × M₂) ≃ₗ H^{1+k}_{c,1}((ℝ × M₁) × M₂)`.

## Main declarations

* `TauCeti.compactFirstDeRhamCohomology.extWedgeReal`: exterior wedge with `H¹_c(ℝ)` in factor `1`.
* `TauCeti.subsingleton_compactFirstDeRhamCohomology_realProd_zero`: vanishing in degree `0`.
* `TauCeti.bijective_extWedgeReal`: the one-dimensional Fiber Poincaré Lemma.
-/

public section

noncomputable section

open CategoryTheory Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold

namespace TauCeti

section OneDimFiberPoincare

variable {E₁ H₁ E₂ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- The derivative of `Subtype.val : [0, 1] → ℝ` sends the unit tangent vector `1` at
`projIcc 0 1 _ t` to `1 : ℝ`, for every `t ∈ [0, 1]`. -/
private theorem mfderiv_subtypeVal_Icc_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (projIcc 0 1 zero_le_one t)
      (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t)) = 1 := by
  have h1 := (mfderivWithin_projIcc_one ht).symm
  have h2 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t :=
    (contMDiffOn_projIcc (n := 1) t ht).mdifferentiableWithinAt one_ne_zero
  have h3 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (projIcc 0 1 zero_le_one t) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hcomp :=
    mfderiv_comp_mfderivWithin t h3 h2 (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  have heq : EqOn ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ projIcc 0 1 zero_le_one) id (Icc 0 1) :=
    fun s hs ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  have h4 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ)
      ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ projIcc 0 1 zero_le_one) (Icc 0 1) t =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderivWithin_congr_of_mem heq ht,
      mfderivWithin_id (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt]
    ext; rfl
  have h5 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ)
      ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ projIcc 0 1 zero_le_one) (Icc 0 1) t 1 =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (projIcc 0 1 zero_le_one t)
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t 1) :=
    congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcomp
  rw [h1, ← h5, h4]
  rfl

/-- Non-dependent alias for `mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val u`. -/
private noncomputable def dSubtypeValIcc (u : Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) u

private theorem dSubtypeValIcc_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dSubtypeValIcc (projIcc 0 1 zero_le_one t)
      (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t)) = 1 :=
  mfderiv_subtypeVal_Icc_one ht

/-- Adding multiples of the first vector `(c, 0, 0)` (with `c ≠ 0`) to subsequent slots does not
change an alternating `(k + 1)`-form on `(ℝ × E₁) × E₂`. -/
private theorem alternating_drop_real_coord {k : ℕ}
    (A : ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (b : Fin k → ℝ) (u : Fin k → E₁) (w : Fin k → E₂) :
    A (Matrix.vecCons ((c, (0 : E₁)), (0 : E₂)) (fun i ↦ ((b i, u i), w i))) =
      c * A (Matrix.vecCons (((1 : ℝ), (0 : E₁)), (0 : E₂)) (fun i ↦ ((0, u i), w i))) := by
  have hdrop : ∀ m : ℕ, m ≤ k →
      A (Matrix.vecCons ((c, (0 : E₁)), (0 : E₂)) (fun i ↦ ((b i, u i), w i))) =
        A (Matrix.vecCons ((c, (0 : E₁)), (0 : E₂))
          (fun i ↦ ((if i.1 < m then 0 else b i, u i), w i))) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih (Nat.le_of_succ_le hm)]
      let i₀ : Fin k := ⟨m, hm⟩
      let v₀ : Fin (k + 1) → (ℝ × E₁) × E₂ :=
        Matrix.vecCons ((c, (0 : E₁)), (0 : E₂))
          (fun i ↦ ((if i.1 < m then 0 else b i, u i), w i))
      have hv_eq : v₀ = Function.update v₀ i₀.succ
          (((0, u i₀), w i₀) + (b i₀ / c) • ((c, (0 : E₁)), (0 : E₂))) := by
        funext j
        by_cases hj : j = i₀.succ
        · subst hj
          simp only [Function.update_self, v₀, Matrix.cons_val_succ, i₀, lt_self_iff_false,
            ↓reduceIte, Prod.smul_mk, smul_eq_mul, smul_zero, Prod.mk_add_mk, zero_add, add_zero,
            div_mul_cancel₀ _ hc]
        · simp [Function.update_of_ne hj]
      have hzero : A (Function.update v₀ i₀.succ ((c, (0 : E₁)), (0 : E₂))) = 0 := by
        refine A.map_eq_zero_of_eq _ (i := 0) (j := i₀.succ) ?_ (Fin.succ_ne_zero i₀).symm
        simp [v₀, Function.update_of_ne (Fin.succ_ne_zero i₀).symm]
      have hnext : Function.update v₀ i₀.succ ((0, u i₀), w i₀) =
          Matrix.vecCons ((c, (0 : E₁)), (0 : E₂))
            (fun i ↦ ((if i.1 < m + 1 then 0 else b i, u i), w i)) := by
        funext j
        cases j using Fin.cases with
        | zero =>
          simp [Function.update_of_ne (Fin.succ_ne_zero i₀).symm, v₀]
        | succ i =>
          by_cases hi : i = i₀
          · subst hi; simp [i₀]
          · have hne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
            have hlt : i.1 ≤ m ↔ i.1 < m := by omega
            simp [Function.update_of_ne (fun h ↦ hi (Fin.succ_injective _ h)), v₀, hlt]
      change A v₀ = _
      rw [hv_eq, A.map_update_add, A.map_update_smul, hzero, smul_zero, add_zero, hnext]
  rw [hdrop k le_rfl]
  have hclean : (fun i : Fin k ↦ ((if i.1 < k then (0 : ℝ) else b i, u i), w i)) =
      fun i ↦ ((0, u i), w i) := by
    funext i; simp [i.2]
  rw [hclean]
  have hsmul : Matrix.vecCons ((c, (0 : E₁)), (0 : E₂)) (fun i ↦ ((0, u i), w i)) =
      Function.update
        (Matrix.vecCons (((1 : ℝ), (0 : E₁)), (0 : E₂)) (fun i ↦ ((0, u i), w i)))
        0 (c • (((1 : ℝ), (0 : E₁)), (0 : E₂))) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [Prod.smul_mk, smul_zero]
    | succ i => simp
  rw [hsmul, A.map_update_smul, smul_eq_mul]
  congr 2
  funext j
  cases j using Fin.cases <;> simp

omit [T2Space M₁] in
/-- Along a real line `s ↦ ((s, x), y)` in `(ℝ × M₁) × M₂`, a smooth form varies continuously in
the operator norm on alternating forms. -/
private theorem continuous_form_realLine {m : ℕ}
    (φ : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ m) (x : M₁) (y : M₂) :
    Continuous (show ℝ → ((ℝ × E₁) × E₂) [⋀^Fin m]→L[ℝ] ℝ from fun s ↦ φ.1 ((s, x), y)) := by
  let p₀ : (ℝ × M₁) × M₂ := (((0 : ℝ), x), y)
  let z : ℝ → (ℝ × E₁) × E₂ := fun s ↦ ((s, extChartAt I₁ x x), extChartAt I₂ y y)
  have hext (s : ℝ) :
      extChartAt ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((s, x), y) =
        extChartAt ((𝓘(ℝ, ℝ).prod I₁).prod I₂) p₀ := by
    simp only [extChartAt_prod, extChartAt_model_space_eq_id, p₀]
  have heval (s : ℝ) :
      (φ.1 ((s, x), y) : ((ℝ × E₁) × E₂) [⋀^Fin m]→L[ℝ] ℝ) =
        RoughForm.inChartAt φ.1 p₀ (z s) := by
    have hself := (RoughForm.inChartAt_extChartAt_self φ.1 ((s, x), y)).symm
    have hchart : RoughForm.inChartAt φ.1 ((s, x), y) = RoughForm.inChartAt φ.1 p₀ := by
      ext z' v; rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply, hext s]
    have hpt : extChartAt ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((s, x), y) ((s, x), y) = z s := by
      simp [z]
    rw [hself, hchart, hpt]
  have hz_mem (s : ℝ) : z s ∈ (extChartAt ((𝓘(ℝ, ℝ).prod I₁).prod I₂) p₀).target := by
    rw [extChartAt_prod, extChartAt_prod, PartialEquiv.prod_target, PartialEquiv.prod_target,
      extChartAt_model_space_eq_id]
    exact ⟨⟨Set.mem_univ _, mem_extChartAt_target x⟩, mem_extChartAt_target y⟩
  have hz_cont : Continuous z :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  rw [continuous_iff_continuousAt]
  intro s₀
  have h1 : ContinuousWithinAt (RoughForm.inChartAt φ.1 p₀)
      (range ((𝓘(ℝ, ℝ).prod I₁).prod I₂)) (z s₀) :=
    ((φ.isSmoothForm.of_le (by simp)).contDiffWithinAt_inChartAt p₀ (hz_mem s₀)).continuousWithinAt
  have hcomp : ContinuousAt (fun s ↦ RoughForm.inChartAt φ.1 p₀ (z s)) s₀ := by
    simpa [ContinuousAt, ContinuousWithinAt, Function.comp_def] using
      h1.comp (hz_cont.continuousAt.continuousWithinAt (s := Set.univ))
        fun s _ ↦ extChartAt_target_subset_range p₀ (hz_mem s)
  exact hcomp.congr (Filter.Eventually.of_forall fun s ↦ (heval s).symm)

/-- Currying the first argument with `u₀` and precomposing with `L` defines a continuous linear
map on continuous alternating forms. -/
private def curryLeftCompCLM {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (u₀ : V) (L : W →L[ℝ] V) :
    (V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin k]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (A.curryLeft u₀).compContinuousLinearMap L
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    (‖u₀‖ * ‖L‖ ^ k)
    fun A ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖A (Matrix.vecCons u₀ (L ∘ v))‖ ≤ (‖u₀‖ * ‖L‖ ^ k) * ‖A‖ * ∏ i : Fin k, ‖v i‖
      calc ‖A (Matrix.vecCons u₀ (L ∘ v))‖
          ≤ ‖A‖ * ∏ i : Fin (k + 1), ‖Matrix.vecCons u₀ (L ∘ v) i‖ := A.le_opNorm _
        _ = ‖A‖ * (‖u₀‖ * ∏ i : Fin k, ‖L (v i)‖) := by rw [Fin.prod_univ_succ]; rfl
        _ ≤ ‖A‖ * (‖u₀‖ * ∏ i : Fin k, (‖L‖ * ‖v i‖)) := by
            gcongr with i _
            exact L.le_opNorm (v i)
        _ = (‖u₀‖ * ‖L‖ ^ k) * ‖A‖ * ∏ i : Fin k, ‖v i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring

omit [IsManifold I₁ ∞ M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂] in
/-- Evaluation of `π_ℝ^* e ∧ π_{M₁×M₂}^* ψ` on the block basis `((c, 0), 0), ((0, u_i), w_i)`. -/
private theorem wedge_real_prod_block_apply {k : ℕ}
    (e : RoughForm 𝓘(ℝ, ℝ) ℝ ℝ 1)
    (ψ : RoughForm (I₁.prod I₂) (M₁ × M₂) ℝ k)
    (t : ℝ) (x : M₁) (y : M₂) (c : ℝ)
    (u : Fin k → TangentSpace I₁ x) (w : Fin k → TangentSpace I₂ y) :
    RoughForm.wedge
        (mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) e)
        (mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂) (fun p ↦ (p.1.2, p.2)) ψ)
        ((t, x), y)
        (Matrix.vecCons ((c, (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
          (fun i ↦ (((0 : ℝ), u i), w i)) ∘ Fin.cast (Nat.add_comm 1 k)) =
      e t (fun _ ↦ c) * ψ (x, y) (fun i ↦ (u i, w i)) := by
  let v : Fin (1 + k) → TangentSpace ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((t, x), y) :=
    Matrix.vecCons ((c, (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
      (fun i ↦ (((0 : ℝ), u i), w i)) ∘ Fin.cast (Nat.add_comm 1 k)
  have hdfst : mfderiv ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ)
      (Prod.fst ∘ Prod.fst : (ℝ × M₁) × M₂ → ℝ) ((t, x), y) =
      (ContinuousLinearMap.fst ℝ ℝ (TangentSpace I₁ x)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × TangentSpace I₁ x) (TangentSpace I₂ y)) := by
    rw [mfderiv_comp ((t, x), y) mdifferentiableAt_fst mdifferentiableAt_fst,
      mfderiv_fst, mfderiv_fst]
    rfl
  have hdrest : mfderiv ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂)
      (fun p : (ℝ × M₁) × M₂ ↦ (p.1.2, p.2)) ((t, x), y) =
      ((ContinuousLinearMap.snd ℝ ℝ (TangentSpace I₁ x)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × TangentSpace I₁ x) (TangentSpace I₂ y))).prod
        (ContinuousLinearMap.snd ℝ (ℝ × TangentSpace I₁ x) (TangentSpace I₂ y)) := by
    have h1 : HasMFDerivAt ((𝓘(ℝ, ℝ).prod I₁).prod I₂) I₁
        (fun p : (ℝ × M₁) × M₂ ↦ p.1.2) ((t, x), y)
        ((ContinuousLinearMap.snd ℝ ℝ (TangentSpace I₁ x)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × TangentSpace I₁ x) (TangentSpace I₂ y))) :=
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I₁) (x := (t, x))).comp ((t, x), y)
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ).prod I₁) (I' := I₂) (x := ((t, x), y)))
    exact (h1.prodMk (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ).prod I₁) (I' := I₂)
      (x := ((t, x), y)))).mfderiv
  rw [RoughForm.wedge_apply]
  have hv_ne0 : ∀ j : Fin (1 + k), j ≠ 0 →
      (mfderiv ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) ((t, x), y))
        (v j) = 0 := by
    intro j hj
    have hj' : Fin.cast (Nat.add_comm 1 k) j ≠ 0 := by
      intro h; exact hj (by ext; simpa using congrArg Fin.val h)
    obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hj'
    rw [hdfst]
    simp only [v, Function.comp_apply, hi]
    rfl
  let eFin : Fin (1 + k) ≃ Fin (k + 1) := finCongr (Nat.add_comm 1 k)
  let ePerm : Equiv.Perm (Fin (1 + k)) ≃ Equiv.Perm (Fin (k + 1)) := Equiv.permCongr eFin
  have hsum : ∑ σ : Equiv.Perm (Fin (1 + k)), Equiv.Perm.sign σ •
      (mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) e ((t, x), y)
          (fun i ↦ v (σ (Fin.castAdd k i))) *
        mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂) (fun p ↦ (p.1.2, p.2)) ψ ((t, x), y)
          (fun j ↦ v (σ (Fin.natAdd 1 j)))) =
      (k.factorial : ℝ) * (e t (fun _ ↦ c) * ψ (x, y) (fun i ↦ (u i, w i))) := by
    have hreind : ∑ σ : Equiv.Perm (Fin (1 + k)), Equiv.Perm.sign σ •
        (mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) e ((t, x), y)
            (fun i ↦ v (σ (Fin.castAdd k i))) *
          mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂) (fun p ↦ (p.1.2, p.2)) ψ ((t, x), y)
            (fun j ↦ v (σ (Fin.natAdd 1 j)))) =
        ∑ τ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign τ •
          (mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) e ((t, x), y)
              (fun i ↦ v (eFin.symm (τ (eFin (Fin.castAdd k i))))) *
            mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂) (fun p ↦ (p.1.2, p.2)) ψ ((t, x), y)
              (fun j ↦ v (eFin.symm (τ (eFin (Fin.natAdd 1 j)))))) :=
      Fintype.sum_equiv ePerm _ _ fun σ ↦ by
        simp only [ePerm, Equiv.Perm.sign_permCongr, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [hreind, Fintype.sum_equiv Equiv.Perm.decomposeFin _
      (fun p : Fin (k + 1) × Equiv.Perm (Fin k) ↦
        Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm p) •
          (mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) e ((t, x), y)
              (fun i ↦ v (eFin.symm ((Equiv.Perm.decomposeFin.symm p)
                (eFin (Fin.castAdd k i))))) *
            mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂) (fun p ↦ (p.1.2, p.2)) ψ
              ((t, x), y)
              (fun j ↦ v (eFin.symm ((Equiv.Perm.decomposeFin.symm p)
                (eFin (Fin.natAdd 1 j)))))))
      (fun τ ↦ by simp only [Equiv.symm_apply_apply]), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have hterm : ∀ ρ : Equiv.Perm (Fin k),
          Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, ρ)) •
            (mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) e ((t, x), y)
                (fun i ↦ v (eFin.symm
                  ((Equiv.Perm.decomposeFin.symm (0, ρ)) (eFin (Fin.castAdd k i))))) *
              mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂) (fun p ↦ (p.1.2, p.2)) ψ
                ((t, x), y)
                (fun j ↦ v (eFin.symm
                  ((Equiv.Perm.decomposeFin.symm (0, ρ)) (eFin (Fin.natAdd 1 j)))))) =
          e t (fun _ ↦ c) * ψ (x, y) (fun i ↦ (u i, w i)) := by
        intro ρ
        have hsign : Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, ρ)) =
            Equiv.Perm.sign ρ := by
          simp [Equiv.Perm.decomposeFin.symm_sign]
        have harg0 : (fun i : Fin 1 ↦
            mfderiv ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) ((t, x), y)
              (v (eFin.symm ((Equiv.Perm.decomposeFin.symm (0, ρ))
                (eFin (Fin.castAdd k i)))))) =
            fun _ ↦ (c : TangentSpace 𝓘(ℝ, ℝ) t) := by
          funext i
          rw [Subsingleton.elim i 0]
          have h0 : eFin (Fin.castAdd k (0 : Fin 1)) = (0 : Fin (k + 1)) := rfl
          rw [h0, Equiv.Perm.decomposeFin_symm_apply_zero, hdfst]
          simp [v, eFin]
          rfl
        have harg1 : (fun j : Fin k ↦
            mfderiv ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (I₁.prod I₂) (fun p ↦ (p.1.2, p.2)) ((t, x), y)
              (v (eFin.symm ((Equiv.Perm.decomposeFin.symm (0, ρ))
                (eFin (Fin.natAdd 1 j)))))) =
            fun j ↦ (u (ρ j), w (ρ j)) := by
          funext j
          have hsucc : eFin (Fin.natAdd 1 j) = j.succ := by
            ext; simp [eFin]
          rw [hsucc, Equiv.Perm.decomposeFin_symm_apply_succ, hdrest]
          simp [v, eFin]
          rfl
        have hperm : ψ (x, y) (fun j ↦ (u (ρ j), w (ρ j))) =
            Equiv.Perm.sign ρ • ψ (x, y) (fun j ↦ (u j, w j)) :=
          (ψ (x, y)).map_perm (fun j ↦ (u j, w j)) ρ
        have halg (a b : ℝ) : Equiv.Perm.sign ρ • (a * (Equiv.Perm.sign ρ • b)) = a * b := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
        rw [mpullback_apply, mpullback_apply, harg0, harg1, hsign]
        change Equiv.Perm.sign ρ •
            ((e t (fun _ ↦ c) : ℝ) * (ψ (x, y) (fun j ↦ (u (ρ j), w (ρ j))) : ℝ)) =
          (e t (fun _ ↦ c) : ℝ) * (ψ (x, y) (fun i ↦ (u i, w i)) : ℝ)
        rw [hperm]; exact halg _ _
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    · intro a _ ha
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      have h0 : eFin (Fin.castAdd k (0 : Fin 1)) = (0 : Fin (k + 1)) := rfl
      have hne : eFin.symm ((Equiv.Perm.decomposeFin.symm (a, ρ))
          (eFin (Fin.castAdd k 0))) ≠ 0 := by
        rw [h0, Equiv.Perm.decomposeFin_symm_apply_zero]
        intro h
        exact ha (by ext; simpa [eFin] using congrArg Fin.val h)
      have hz : mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) e ((t, x), y)
          (fun i ↦ v (eFin.symm ((Equiv.Perm.decomposeFin.symm (a, ρ))
            (eFin (Fin.castAdd k i))))) = 0 := by
        rw [mpullback_apply]
        have harg : (fun i : Fin 1 ↦
            mfderiv ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.fst) ((t, x), y)
              (v (eFin.symm ((Equiv.Perm.decomposeFin.symm (a, ρ))
                (eFin (Fin.castAdd k i)))))) = 0 := by
          funext i
          rw [Subsingleton.elim i 0]
          exact hv_ne0 _ hne
        rw [harg]
        exact (e t).map_coord_zero (0 : Fin 1) rfl
      rw [hz, zero_mul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, smul_eq_mul, Nat.factorial_one, Nat.cast_one, one_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- Form-level exterior wedge of a `1`-form on `ℝ` with a `j`-form on `M₁ × M₂`. -/
private def rawRealWedge {j : ℕ} (e : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1)
    (ψ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ j) :
    SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ (1 + j) :=
  SmoothForm.wedge
    (SmoothForm.mpullback (Prod.fst ∘ Prod.fst) (contMDiff_fst.comp contMDiff_fst) e)
    (SmoothForm.mpullback (fun p ↦ (p.1.2, p.2))
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) ψ)

omit [T2Space M₁] in
/-- Wedging a compactly supported `1`-form on `ℝ` with a compact-first `j`-form on `M₁ × M₂`
gives a compact-first `(1 + j)`-form on `(ℝ × M₁) × M₂`. -/
theorem rawRealWedge_mem_compactFirstForms {j : ℕ} {e : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1}
    (he : e ∈ compactlySupportedForms 𝓘(ℝ, ℝ) ℝ 1)
    {ψ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ j}
    (hψ : ψ ∈ compactFirstForms I₁ I₂ M₁ M₂ j) :
    SmoothForm.wedge
      (SmoothForm.mpullback (Prod.fst ∘ Prod.fst : (ℝ × M₁) × M₂ → ℝ)
        (contMDiff_fst.comp contMDiff_fst) e)
      (SmoothForm.mpullback (fun p : (ℝ × M₁) × M₂ ↦ (p.1.2, p.2))
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) ψ) ∈
      compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + j) := by
  obtain ⟨K₁, hK₁, hψK⟩ := (mem_compactFirstForms I₁ I₂).mp hψ
  refine (mem_compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂).mpr
    ⟨_root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) e.1 ×ˢ K₁,
      ((mem_compactlySupportedForms _).mp he).prod hK₁, ?_⟩
  intro ⟨⟨t, x⟩, y⟩ hpt
  have hL : ((t, x), y) ∈ _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin 1]→L[ℝ] ℝ)
      (SmoothForm.mpullback (I := (𝓘(ℝ, ℝ).prod I₁).prod I₂) (I' := 𝓘(ℝ, ℝ))
        (Prod.fst ∘ Prod.fst : (ℝ × M₁) × M₂ → ℝ) (contMDiff_fst.comp contMDiff_fst) e).1 := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def] at hpt
    exact RoughForm.tsupport_wedgeWith_subset_left _ _ _ hpt
  have hR' : ((t, x), y) ∈ _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin j]→L[ℝ] ℝ)
      (SmoothForm.mpullback (I := (𝓘(ℝ, ℝ).prod I₁).prod I₂) (I' := I₁.prod I₂)
        (fun p : (ℝ × M₁) × M₂ ↦ (p.1.2, p.2))
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) ψ).1 := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def] at hpt
    exact RoughForm.tsupport_wedgeWith_subset_right _ _ _ hpt
  rw [SmoothForm.coe_mpullback] at hL hR'
  have ht := RoughForm.tsupport_mpullback_subset_preimage
    (continuous_fst.comp continuous_fst) e.1 hL
  have hxy := hψK (RoughForm.tsupport_mpullback_subset_preimage
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd) ψ.1 hR')
  exact ⟨⟨ht, hxy.1⟩, trivial⟩

private def rawRealWedgeClosed (k : ℕ) :
    compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1 →ₗ[ℝ]
      compactFirstClosedForms I₁ I₂ M₁ M₂ k →ₗ[ℝ]
        compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + k) :=
  LinearMap.mk₂ ℝ
    (fun e ψ ↦ ⟨rawRealWedge e.1 ψ.1,
      (mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂).mpr
        ⟨rawRealWedge_mem_compactFirstForms
            ((mem_compactlySupportedClosedForms _).mp e.2).1
            ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).1,
          SmoothForm.wedge_mem_closedForms
            (mpullback_mem_closedForms _ ((mem_compactlySupportedClosedForms _).mp e.2).2)
            (mpullback_mem_closedForms _ ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).2)⟩⟩)
    (fun e₁ e₂ ψ ↦ Subtype.ext <| by
      change rawRealWedge (e₁.1 + e₂.1) ψ.1 = rawRealWedge e₁.1 ψ.1 + rawRealWedge e₂.1 ψ.1
      rw [rawRealWedge, rawRealWedge, rawRealWedge, map_add, map_add, LinearMap.add_apply])
    (fun r e ψ ↦ Subtype.ext <| by
      change rawRealWedge (r • e.1) ψ.1 = r • rawRealWedge e.1 ψ.1
      rw [rawRealWedge, rawRealWedge, map_smul, map_smul, LinearMap.smul_apply])
    (fun e ψ₁ ψ₂ ↦ Subtype.ext <| by
      change rawRealWedge e.1 (ψ₁.1 + ψ₂.1) = rawRealWedge e.1 ψ₁.1 + rawRealWedge e.1 ψ₂.1
      rw [rawRealWedge, rawRealWedge, rawRealWedge, map_add, map_add])
    (fun r e ψ ↦ Subtype.ext <| by
      change rawRealWedge e.1 (r • ψ.1) = r • rawRealWedge e.1 ψ.1
      rw [rawRealWedge, rawRealWedge, map_smul, map_smul])

private def compactFirstDeRhamCohomology.extWedgeRealClass (k : ℕ) :
    compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1 →ₗ[ℝ]
      compactFirstClosedForms I₁ I₂ M₁ M₂ k →ₗ[ℝ]
        compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + k) :=
  (rawRealWedgeClosed (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k).compr₂
    (compactFirstDeRhamCohomology.mk (𝓘(ℝ, ℝ).prod I₁) I₂ (1 + k))

omit [T2Space M₁] in
private theorem compactFirstDeRhamCohomology.extWedgeRealClass_apply {k : ℕ}
    (e : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (ψ : compactFirstClosedForms I₁ I₂ M₁ M₂ k) :
    compactFirstDeRhamCohomology.extWedgeRealClass (I₁ := I₁) (I₂ := I₂)
        (M₁ := M₁) (M₂ := M₂) k e ψ =
      compactFirstDeRhamCohomology.mk (𝓘(ℝ, ℝ).prod I₁) I₂ (1 + k)
        ⟨rawRealWedge e.1 ψ.1,
          (mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂).mpr
            ⟨rawRealWedge_mem_compactFirstForms
                ((mem_compactlySupportedClosedForms _).mp e.2).1
                ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).1,
              SmoothForm.wedge_mem_closedForms
                (mpullback_mem_closedForms _ ((mem_compactlySupportedClosedForms _).mp e.2).2)
                (mpullback_mem_closedForms _ ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).2)⟩⟩ :=
  rfl

omit [T2Space M₁] in
private theorem compactFirstDeRhamCohomology.ker_mk_le_ker_extWedgeRealClass_flip (k : ℕ) :
    LinearMap.ker (compactFirstDeRhamCohomology.mk I₁ I₂ (M₁ := M₁) (M₂ := M₂) k) ≤
      LinearMap.ker
        (compactFirstDeRhamCohomology.extWedgeRealClass (I₁ := I₁) (I₂ := I₂)
          (M₁ := M₁) (M₂ := M₂) k).flip := by
  intro ψ hψ
  rw [LinearMap.mem_ker, compactFirstDeRhamCohomology.mk_eq_zero_iff] at hψ
  rw [LinearMap.mem_ker]
  ext e
  rw [LinearMap.flip_apply, extWedgeRealClass_apply, LinearMap.zero_apply,
    compactFirstDeRhamCohomology.mk_eq_zero_iff]
  cases k with
  | zero =>
    rw [exactCompactFirstForms_zero, Submodule.mem_bot] at hψ
    change rawRealWedge e.1 ψ.1 ∈
      exactCompactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + 0)
    rw [hψ]
    simp only [rawRealWedge, map_zero, zero_mem]
  | succ k' =>
    rw [exactCompactFirstForms_succ, Submodule.mem_map] at hψ
    obtain ⟨η, hη, hηψ⟩ := hψ
    change rawRealWedge e.1 ψ.1 ∈
      exactCompactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ ((1 + k') + 1)
    rw [exactCompactFirstForms_succ]
    refine ⟨-(rawRealWedge e.1 η), Submodule.neg_mem _
      (rawRealWedge_mem_compactFirstForms
        ((mem_compactlySupportedClosedForms _).mp e.2).1 hη), ?_⟩
    rw [map_neg, rawRealWedge, SmoothForm.mextDerivₗ_wedge]
    have hde : mextDerivₗ ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 1
        (SmoothForm.mpullback (Prod.fst ∘ Prod.fst : (ℝ × M₁) × M₂ → ℝ)
          (contMDiff_fst.comp contMDiff_fst) e.1) = 0 := by
      rw [SmoothForm.mextDerivₗ_mpullback,
        (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, ℝ) e.1).mp
          ((mem_compactlySupportedClosedForms _).mp e.2).2, map_zero]
    rw [hde, LinearMap.map_zero₂, map_zero, zero_add, pow_one, neg_one_smul, neg_neg,
      SmoothForm.mextDerivₗ_mpullback, hηψ]
    rfl

private def compactFirstDeRhamCohomology.extWedgeRealClassRight (k : ℕ) :
    compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k →ₗ[ℝ]
      compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1 →ₗ[ℝ]
        compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + k) :=
  LinearMap.liftOfSurjective (R := ℝ) (M := compactFirstClosedForms I₁ I₂ M₁ M₂ k)
    (M₂ := compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k)
    (M₃ := compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1 →ₗ[ℝ]
      compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + k))
    (f := compactFirstDeRhamCohomology.mk I₁ I₂ (M₁ := M₁) (M₂ := M₂) k)
    (compactFirstDeRhamCohomology.mk_surjective I₁ I₂ k)
    ⟨(extWedgeRealClass (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k).flip,
      ker_mk_le_ker_extWedgeRealClass_flip (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k⟩

omit [T2Space M₁] in
private theorem compactFirstDeRhamCohomology.extWedgeRealClassRight_mk {k : ℕ}
    (e : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (ψ : compactFirstClosedForms I₁ I₂ M₁ M₂ k) :
    compactFirstDeRhamCohomology.extWedgeRealClassRight (I₁ := I₁) (I₂ := I₂)
        (M₁ := M₁) (M₂ := M₂) k (compactFirstDeRhamCohomology.mk I₁ I₂ k ψ) e =
      compactFirstDeRhamCohomology.extWedgeRealClass (I₁ := I₁) (I₂ := I₂)
        (M₁ := M₁) (M₂ := M₂) k e ψ := by
  rw [extWedgeRealClassRight, LinearMap.equivOfSurjective_apply, LinearMap.flip_apply]

omit [T2Space M₁] in
private theorem compactFirstDeRhamCohomology.ker_mk_le_ker_extWedgeRealClassRight_flip (k : ℕ) :
    LinearMap.ker (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) (M := ℝ) 1) ≤
      LinearMap.ker
        (compactFirstDeRhamCohomology.extWedgeRealClassRight (I₁ := I₁) (I₂ := I₂)
          (M₁ := M₁) (M₂ := M₂) k).flip := by
  intro e he
  rw [LinearMap.mem_ker, compactlySupportedDeRhamCohomology.mk_eq_zero_iff,
    exactCompactlySupportedForms_succ, Submodule.mem_map] at he
  obtain ⟨g, hg, hge⟩ := he
  rw [LinearMap.mem_ker]
  ext d
  obtain ⟨ψ, rfl⟩ := compactFirstDeRhamCohomology.mk_surjective I₁ I₂ k d
  rw [LinearMap.flip_apply, extWedgeRealClassRight_mk, extWedgeRealClass_apply,
    LinearMap.zero_apply, compactFirstDeRhamCohomology.mk_eq_zero_iff]
  let η : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ (0 + k) :=
    SmoothForm.wedge
      (SmoothForm.mpullback (Prod.fst ∘ Prod.fst : (ℝ × M₁) × M₂ → ℝ)
        (contMDiff_fst.comp contMDiff_fst) g)
      (SmoothForm.mpullback (fun p : (ℝ × M₁) × M₂ ↦ (p.1.2, p.2))
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) ψ.1)
  have hη_cf : η ∈ compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (0 + k) := by
    obtain ⟨K₁, hK₁, hψK⟩ := (mem_compactFirstForms I₁ I₂).mp
      ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).1
    refine (mem_compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂).mpr
      ⟨_root_.tsupport (α := ℝ [⋀^Fin 0]→L[ℝ] ℝ) g.1 ×ˢ K₁,
        ((mem_compactlySupportedForms _).mp hg).prod hK₁, fun ⟨⟨t, x⟩, y⟩ hpt ↦ ?_⟩
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def] at hpt
    have hL := RoughForm.tsupport_wedgeWith_subset_left _ _ _ hpt
    have hR' := RoughForm.tsupport_wedgeWith_subset_right _ _ _ hpt
    rw [SmoothForm.coe_mpullback] at hL hR'
    exact ⟨⟨RoughForm.tsupport_mpullback_subset_preimage
        (continuous_fst.comp continuous_fst) g.1 hL,
      (hψK (RoughForm.tsupport_mpullback_subset_preimage
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd) ψ.1.1 hR')).1⟩, trivial⟩
  have hcast : 1 + k = 0 + k + 1 := by omega
  have hd : mextDerivₗ ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (0 + k) η =
      LinearEquiv.cast (R := ℝ)
        (M := fun r ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ r)
        hcast (rawRealWedge e.1 ψ.1) := by
    rw [SmoothForm.mextDerivₗ_wedge]
    have hdψ : mextDerivₗ ((𝓘(ℝ, ℝ).prod I₁).prod I₂) k
        (SmoothForm.mpullback (fun p : (ℝ × M₁) × M₂ ↦ (p.1.2, p.2))
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) ψ.1) = 0 := by
      rw [SmoothForm.mextDerivₗ_mpullback,
        (mem_closedForms_iff_mextDerivₗ_eq_zero (I₁.prod I₂) ψ.1).mp
          ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).2, map_zero]
    rw [hdψ, map_zero, map_zero, smul_zero, add_zero, SmoothForm.mextDerivₗ_mpullback, hge]
    rfl
  rw [← cast_mem_exactCompactFirstForms_iff (𝓘(ℝ, ℝ).prod I₁) I₂ hcast, ← hd,
    exactCompactFirstForms_succ]
  exact Submodule.mem_map_of_mem hη_cf

/-- Exterior wedge with a compactly supported `1`-form on `ℝ` in the first factor:
`H¹_c(ℝ) →ₗ H^k_{c,1}(M₁ × M₂) →ₗ H^{1+k}_{c,1}((ℝ × M₁) × M₂)`. -/
def compactFirstDeRhamCohomology.extWedgeReal (k : ℕ) :
    compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) ℝ 1 →ₗ[ℝ]
      compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k →ₗ[ℝ]
        compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + k) :=
  LinearMap.liftOfSurjective (R := ℝ) (M := compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (M₂ := compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) ℝ 1)
    (M₃ := compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k →ₗ[ℝ]
      compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + k))
    (f := compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) (M := ℝ) 1)
    (compactlySupportedDeRhamCohomology.mk_surjective 𝓘(ℝ, ℝ) 1)
    ⟨(extWedgeRealClassRight (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k).flip,
      ker_mk_le_ker_extWedgeRealClassRight_flip (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) k⟩

omit [T2Space M₁] in
/-- Action of `compactFirstDeRhamCohomology.extWedgeReal` on closed-form representatives. -/
theorem compactFirstDeRhamCohomology.extWedgeReal_mk {k : ℕ}
    (e : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1)
    (ψ : compactFirstClosedForms I₁ I₂ M₁ M₂ k) :
    compactFirstDeRhamCohomology.extWedgeReal (I₁ := I₁) (I₂ := I₂) k
        (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 e)
        (compactFirstDeRhamCohomology.mk I₁ I₂ k ψ) =
      compactFirstDeRhamCohomology.mk (𝓘(ℝ, ℝ).prod I₁) I₂ (1 + k)
        ⟨SmoothForm.wedge
            (SmoothForm.mpullback (Prod.fst ∘ Prod.fst) (contMDiff_fst.comp contMDiff_fst) e.1)
            (SmoothForm.mpullback (fun p ↦ (p.1.2, p.2))
              ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) ψ.1),
          (mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂).mpr
            ⟨rawRealWedge_mem_compactFirstForms
                ((mem_compactlySupportedClosedForms _).mp e.2).1
                ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).1,
              SmoothForm.wedge_mem_closedForms
                (mpullback_mem_closedForms _ ((mem_compactlySupportedClosedForms _).mp e.2).2)
                (mpullback_mem_closedForms _ ((mem_compactFirstClosedForms I₁ I₂).mp ψ.2).2)⟩⟩ := by
  rw [compactFirstDeRhamCohomology.extWedgeReal, LinearMap.equivOfSurjective_apply,
    LinearMap.flip_apply, extWedgeRealClassRight_mk]
  exact (extWedgeRealClass_apply e ψ).trans
    (congrArg (compactFirstDeRhamCohomology.mk (𝓘(ℝ, ℝ).prod I₁) I₂ (1 + k)) (Subtype.ext rfl))

omit [T2Space M₁] in
/-- In degree `0`, `H⁰_{c,1}((ℝ × M₁) × M₂)` vanishes. -/
theorem subsingleton_compactFirstDeRhamCohomology_realProd_zero :
    Subsingleton (compactFirstDeRhamCohomology (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ 0) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := compactFirstDeRhamCohomology.mk_surjective (𝓘(ℝ, ℝ).prod I₁) I₂ 0 c
  obtain ⟨K, hK, hsub⟩ := (mem_compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂).mp
    ((mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂).mp φ.2).1
  obtain ⟨r, hr⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
  have hφ0 : φ = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext ⟨⟨t, x⟩, y⟩
    ext v
    rw [Subsingleton.elim v 0]
    let R := |r| + 1
    let γ : ℝ → (ℝ × M₁) × M₂ := fun s ↦ ((s, x), y)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 1 γ :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have hpath := pathIntegral_mextDeriv (φ.1.isSmoothForm.of_le (by simp)) hγ (-R) t
    have hcl : mextDeriv φ.1.1 = 0 :=
      (mem_closedForms _ _).mp ((mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂).mp φ.2).2
    rw [hcl, pathIntegral_zero] at hpath
    have hvan : φ.1.1 ((-R, x), y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have h1 : (-R, x) ∈ K := (hsub hmem).1
      have h2 := hr ⟨(-R, x), h1, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)] at h2
      linarith [le_abs_self r]
    change 0 = φ.1.1 ((t, x), y) 0 - φ.1.1 ((-R, x), y) 0 at hpath
    rw [hvan] at hpath
    change 0 = φ.1.1 ((t, x), y) 0 - 0 at hpath
    rw [sub_zero] at hpath
    exact hpath.symm
  rw [hφ0, map_zero]

/-! #### Cylinder fiber integration helpers -/

/-- The cylinder parametrization `((x, y), u) ↦ ((-R + 2*R*u, x), y)` for fiber integration. -/
private def fiberCylMap (R : ℝ) : (M₁ × M₂) × Icc (0 : ℝ) 1 → (ℝ × M₁) × M₂ :=
  fun p ↦ ((-R + 2 * R * (p.2 : ℝ), p.1.1), p.1.2)

omit [IsManifold I₁ ∞ M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂] in
private theorem contMDiff_fiberCylMap (R : ℝ) :
    ContMDiff ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ∞
      (fiberCylMap (M₁ := M₁) (M₂ := M₂) R) :=
  ((contMDiff_const.add
    (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).prodMk
    (contMDiff_fst.comp contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_fst)

omit [IsManifold I₁ ∞ M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂] in
private theorem hasMFDerivAt_fiberCylMap (R : ℝ) (x : M₁) (y : M₂) (t : Icc (0 : ℝ) 1) :
    HasMFDerivAt ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
      (fiberCylMap (M₁ := M₁) (M₂ := M₂) R) ((x, y), t)
      ((((2 * R) • ((dSubtypeValIcc t).comp
          (ContinuousLinearMap.snd ℝ (E₁ × E₂) (EuclideanSpace ℝ (Fin 1))))).prod
        ((ContinuousLinearMap.fst ℝ E₁ E₂).comp
          (ContinuousLinearMap.fst ℝ (E₁ × E₂) (EuclideanSpace ℝ (Fin 1))))).prod
        ((ContinuousLinearMap.snd ℝ E₁ E₂).comp
          (ContinuousLinearMap.fst ℝ (E₁ × E₂) (EuclideanSpace ℝ (Fin 1))))) := by
  let p : (M₁ × M₂) × Icc (0 : ℝ) 1 := ((x, y), t)
  let fst12 : (E₁ × E₂) × EuclideanSpace ℝ (Fin 1) →L[ℝ] E₁ × E₂ :=
    ContinuousLinearMap.fst ℝ (E₁ × E₂) (EuclideanSpace ℝ (Fin 1))
  let snd12 : (E₁ × E₂) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.snd ℝ (E₁ × E₂) (EuclideanSpace ℝ (Fin 1))
  have hfst12 : HasMFDerivAt ((I₁.prod I₂).prod (𝓡∂ 1)) (I₁.prod I₂) Prod.fst p fst12 :=
    hasMFDerivAt_fst (I := I₁.prod I₂) (I' := 𝓡∂ 1) (x := p)
  have hsub : HasMFDerivAt ((I₁.prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (fun q ↦ (q.2 : ℝ)) p
      ((dSubtypeValIcc t).comp snd12) :=
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := I₁.prod I₂) (I' := 𝓡∂ 1) (x := p))
  have hmul : HasMFDerivAt ((I₁.prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q ↦ 2 * R * (q.2 : ℝ)) p ((2 * R) • ((dSubtypeValIcc t).comp snd12)) := by
    have hzero : (2 * R) • ((dSubtypeValIcc t).comp snd12) =
        (2 * R) • ((dSubtypeValIcc t).comp snd12) +
          (t : ℝ) • (0 : ((E₁ × E₂) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) := by
      simp
    rw [hzero]
    exact (hasMFDerivAt_const (2 * R) p).mul hsub
  have hgt : HasMFDerivAt ((I₁.prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q ↦ -R + 2 * R * (q.2 : ℝ)) p ((2 * R) • ((dSubtypeValIcc t).comp snd12)) := by
    rw [← zero_add ((2 * R) • ((dSubtypeValIcc t).comp snd12))]
    exact (hasMFDerivAt_const (-R) p).add hmul
  have hx : HasMFDerivAt ((I₁.prod I₂).prod (𝓡∂ 1)) I₁ (fun q ↦ q.1.1) p
      ((ContinuousLinearMap.fst ℝ E₁ E₂).comp fst12) :=
    (hasMFDerivAt_fst (I := I₁) (I' := I₂) (x := (x, y))).comp p hfst12
  have hy : HasMFDerivAt ((I₁.prod I₂).prod (𝓡∂ 1)) I₂ (fun q ↦ q.1.2) p
      ((ContinuousLinearMap.snd ℝ E₁ E₂).comp fst12) :=
    (hasMFDerivAt_snd (I := I₁) (I' := I₂) (x := (x, y))).comp p hfst12
  exact (hgt.prodMk hx).prodMk hy

omit [T2Space M₁] in
private theorem fiberInt_eval {j : ℕ} (R : ℝ)
    (φ : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ (j + 1))
    (x : M₁) (y : M₂) (v : Fin j → TangentSpace (I₁.prod I₂) (x, y)) :
    homotopyOperator (mpullback ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
      (fiberCylMap R) φ.1) (x, y) v =
      ∫ s in (-R)..R, φ.1 ((s, x), y)
        (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
          (fun i ↦ ((0, (v i).1), (v i).2))) := by
  let Lsp : (E₁ × E₂) →L[ℝ] ((ℝ × E₁) × E₂) :=
    (ContinuousLinearMap.inr ℝ ℝ E₁).prodMap (ContinuousLinearMap.id ℝ E₂)
  let T := curryLeftCompCLM (k := j) (((2 * R : ℝ), (0 : E₁)), (0 : E₂)) Lsp
  let g : ℝ → ((E₁ × E₂) [⋀^Fin j]→L[ℝ] ℝ) := fun s ↦ T (φ.1 ((-R + 2 * R * s, x), y))
  have hg_cont : Continuous g :=
    T.continuous.comp ((continuous_form_realLine φ x y).comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  have hcongr : EqOn (fun s ↦
      (ContinuousAlternatingMap.curryLeft (E := (E₁ × E₂) × EuclideanSpace ℝ (Fin 1))
        (mpullback ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R) φ.1
          ((x, y), projIcc 0 1 zero_le_one s))
        ((0 : E₁ × E₂),
          (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s)))).compContinuousLinearMap
          (.inl ℝ (E₁ × E₂) (EuclideanSpace ℝ (Fin 1)))) g (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    ext w
    change mpullback ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R) φ.1
        ((x, y), projIcc 0 1 zero_le_one s)
        (Matrix.vecCons ((0 : E₁ × E₂),
          (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s)))
          (fun i ↦ (w i, (0 : EuclideanSpace ℝ (Fin 1))))) =
      φ.1 ((-R + 2 * R * s, x), y)
        (Matrix.vecCons (((2 * R : ℝ), (0 : E₁)), (0 : E₂))
          (fun i ↦ (((0 : ℝ), (w i).1), (w i).2)))
    rw [mpullback_apply]
    have hσpt : fiberCylMap R ((x, y), projIcc 0 1 zero_le_one s) = ((-R + 2 * R * s, x), y) := by
      simp [fiberCylMap, projIcc_of_mem zero_le_one hs]
    have harg : (fun i : Fin (j + 1) ↦
        mfderiv ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R)
          ((x, y), projIcc 0 1 zero_le_one s)
          (Matrix.vecCons ((0 : E₁ × E₂),
            (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s)))
            (fun i ↦ (w i, (0 : EuclideanSpace ℝ (Fin 1)))) i)) =
        Matrix.vecCons (((2 * R : ℝ), (0 : E₁)), (0 : E₂))
          (fun i ↦ (((0 : ℝ), (w i).1), (w i).2)) := by
      funext i
      rw [(hasMFDerivAt_fiberCylMap (I₁ := I₁) (I₂ := I₂) R x y _).mfderiv]
      cases i using Fin.cases with
      | zero =>
        change (((2 * R) • dSubtypeValIcc (projIcc 0 1 zero_le_one s)
              (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one s)), 0), 0) = ((2 * R, 0), 0)
        rw [dSubtypeValIcc_one hs, smul_eq_mul, mul_one]
      | succ i =>
        change (((2 * R) • dSubtypeValIcc (projIcc 0 1 zero_le_one s) 0, (w i).1), (w i).2) =
          ((0, (w i).1), (w i).2)
        rw [map_zero, smul_zero]
    rw [harg, hσpt]
    rfl
  let v' : Fin j → E₁ × E₂ := v
  let ev : ((E₁ × E₂) [⋀^Fin j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (E₁ × E₂) ℝ v'
  have hev : homotopyOperator (mpullback ((I₁.prod I₂).prod (𝓡∂ 1))
      ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R) φ.1) (x, y) v =
      ∫ s in (0 : ℝ)..1, g s v' := by
    change ev (homotopyOperator _ (x, y)) = ∫ s in (0 : ℝ)..1, ev (g s)
    rw [homotopyOperator_apply, intervalIntegral.integral_congr hcongr,
      ← ev.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 1)]
  rw [hev]
  have hscal (s : ℝ) : g s v' = (2 * R) * φ.1 ((2 * R * s + (-R), x), y)
      (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
        (fun i ↦ ((0, (v i).1), (v i).2))) := by
    have hpt : -R + 2 * R * s = 2 * R * s + (-R) := add_comm _ _
    let A : ((ℝ × E₁) × E₂) [⋀^Fin (j + 1)]→L[ℝ] ℝ := φ.1 ((2 * R * s + (-R), x), y)
    have hgs : g s v' = A (Matrix.vecCons (((2 * R : ℝ), (0 : E₁)), (0 : E₂))
        (fun i ↦ (((0 : ℝ), (v i).1), (v i).2))) := by
      change φ.1 ((-R + 2 * R * s, x), y) _ = _
      rw [hpt]
      rfl
    rw [hgs]
    have hupd : Matrix.vecCons (((2 * R : ℝ), (0 : E₁)), (0 : E₂))
          (fun i ↦ (((0 : ℝ), (v i).1), (v i).2)) =
        Function.update
          (Matrix.vecCons (((1 : ℝ), (0 : E₁)), (0 : E₂))
            (fun i ↦ (((0 : ℝ), (v i).1), (v i).2)))
          0 ((2 * R) • (((1 : ℝ), (0 : E₁)), (0 : E₂))) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [Prod.smul_mk, smul_zero]
      | succ i => simp
    rw [hupd, A.map_update_smul, smul_eq_mul]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl
  have hcomp := intervalIntegral.smul_integral_comp_mul_add
    (f := fun s : ℝ ↦ φ.1 ((s, x), y)
      (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
        (fun i ↦ ((0, (v i).1), (v i).2)))) (a := 0) (b := 1) (2 * R) (-R)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomp
  have hhi : 2 * R + -R = R := by ring
  rw [hhi] at hcomp
  calc ∫ s in (0 : ℝ)..1, g s v'
      = ∫ s in (0 : ℝ)..1, (2 * R) * φ.1 ((2 * R * s + (-R), x), y)
          (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
            (fun i ↦ ((0, (v i).1), (v i).2))) :=
        intervalIntegral.integral_congr fun s _ ↦ hscal s
    _ = (2 * R) * ∫ s in (0 : ℝ)..1, φ.1 ((2 * R * s + (-R), x), y)
          (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
            (fun i ↦ ((0, (v i).1), (v i).2))) :=
        intervalIntegral.integral_const_mul _ _
    _ = _ := hcomp

omit [T2Space M₁] in
private theorem fiberInt_rawRealWedge {j : ℕ} {e : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1}
    {rₑ R : ℝ} (hrₑ : _root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) e.1 ⊆ closedBall 0 rₑ)
    (he_int : ∫ t : ℝ, e.1 t (fun _ ↦ 1) = 1) (hR : |rₑ| < R)
    (ψ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ j) :
    homotopyOperator (mpullback ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
      (fiberCylMap R) (LinearEquiv.cast (R := ℝ)
        (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
        (Nat.add_comm 1 j) (rawRealWedge (I₁ := I₁) (I₂ := I₂) e ψ)).1) = ψ.1 := by
  funext ⟨x, y⟩
  ext v
  rw [fiberInt_eval R]
  have hcast_apply (s : ℝ) :
      (LinearEquiv.cast (R := ℝ)
        (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
        (Nat.add_comm 1 j) (rawRealWedge (I₁ := I₁) (I₂ := I₂) e ψ)).1 ((s, x), y)
        (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
          (fun i ↦ ((0, (v i).1), (v i).2))) =
      e.1 s (fun _ ↦ 1) * ψ.1 (x, y) v := by
    have hgen : ∀ (a b : ℕ) (hab : a = b)
        (η : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ a)
        (w : Fin b → TangentSpace ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((s, x), y)),
        (LinearEquiv.cast (R := ℝ)
          (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
          hab η).1 ((s, x), y) w = η.1 ((s, x), y) (w ∘ Fin.cast hab) := by
      rintro a _ rfl η w; rfl
    rw [hgen _ _ (Nat.add_comm 1 j)]
    have hw := wedge_real_prod_block_apply (I₁ := I₁) (I₂ := I₂) e.1 ψ.1 s x y 1
      (fun i ↦ (v i).1) (fun i ↦ (v i).2)
    have hv : (fun i ↦ ((v i).1, (v i).2)) = v := funext fun i ↦ rfl
    rw [hv] at hw
    rw [rawRealWedge, SmoothForm.coe_wedge, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
    exact hw
  have hRpos : 0 < R := lt_of_le_of_lt (abs_nonneg rₑ) hR
  have hint_eq : ∫ s in (-R)..R, e.1 s (fun _ ↦ 1) = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact he_int
    · intro s hs
      have hnot : s ∉ _root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) e.1 := by
        intro hmem
        have hball := hrₑ hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hle | hgt
        · linarith [neg_le_abs s, le_abs_self rₑ]
        · linarith [le_abs_self s, le_abs_self rₑ]
      rw [image_eq_zero_of_notMem_tsupport hnot]
      rfl
  calc ∫ s in (-R)..R, (LinearEquiv.cast (R := ℝ)
          (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
          (Nat.add_comm 1 j) (rawRealWedge (I₁ := I₁) (I₂ := I₂) e ψ)).1 ((s, x), y)
          (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
            (fun i ↦ ((0, (v i).1), (v i).2)))
      = ∫ s in (-R)..R, e.1 s (fun _ ↦ 1) * ψ.1 (x, y) v :=
        intervalIntegral.integral_congr fun s _ ↦ hcast_apply s
    _ = (∫ s in (-R)..R, e.1 s (fun _ ↦ 1)) * ψ.1 (x, y) v :=
        intervalIntegral.integral_mul_const _ _
    _ = ψ.1 (x, y) v := by rw [hint_eq, one_mul]

private theorem fiberInt_support {j : ℕ} (R : ℝ)
    (φ : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ (j + 1))
    {K₀ : Set ℝ} {K₁ : Set M₁} (hK₁ : IsCompact K₁)
    (hsub : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin (j + 1)]→L[ℝ] ℝ) φ.1 ⊆
      (K₀ ×ˢ K₁) ×ˢ Set.univ) :
    _root_.tsupport (α := (E₁ × E₂) [⋀^Fin j]→L[ℝ] ℝ)
      (homotopyOperator (mpullback ((I₁.prod I₂).prod (𝓡∂ 1))
        ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R) φ.1)) ⊆ K₁ ×ˢ Set.univ := by
  refine closure_minimal (fun ⟨x, y⟩ hxy ↦ ?_) (hK₁.isClosed.prod isClosed_univ)
  refine ⟨?_, trivial⟩
  by_contra hx
  refine hxy (homotopyOperator_apply_eq_zero fun t v ↦ ?_)
  rw [mpullback_apply]
  have hzero : φ.1 (fiberCylMap R ((x, y), t)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsub hmem).1.2
  rw [hzero]
  rfl

omit [T2Space M₁] in
private theorem fiberCylMap_slice_zero {j : ℕ} {R r : ℝ} (hRr : |r| < R) {K₁ : Set M₁}
    (φ : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ j)
    (hsub : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin j]→L[ℝ] ℝ) φ.1 ⊆
      (closedBall (0 : ℝ) r ×ˢ K₁) ×ˢ Set.univ)
    (b : Icc (0 : ℝ) 1) (hb : (b : ℝ) = 0 ∨ (b : ℝ) = 1) (p : M₁ × M₂) :
    mpullback (I₁.prod I₂) ((I₁.prod I₂).prod (𝓡∂ 1)) (fun q ↦ (q, b))
      (mpullback ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R) φ.1) p =
      0 := by
  ext v
  rw [mpullback_apply, mpullback_apply]
  have hzero : φ.1 (fiberCylMap R (p, b)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hball : -R + 2 * R * (b : ℝ) ∈ closedBall (0 : ℝ) r := (hsub hmem).1.1
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    rcases hb with h0 | h1
    · rw [h0, mul_zero, add_zero, abs_neg,
        abs_of_pos (lt_of_le_of_lt (abs_nonneg r) hRr)] at hball
      linarith [le_abs_self r]
    · rw [h1, mul_one] at hball
      have hR' : -R + 2 * R = R := by ring
      rw [hR', abs_of_pos (lt_of_le_of_lt (abs_nonneg r) hRr)] at hball
      linarith [le_abs_self r]
  rw [hzero]
  rfl

/-- Straight-line homotopy `(((t, x), y), u) ↦ ((-R + u * (t + R), x), y)` used to contract closed
forms with vanishing fiber integral. -/
private def fiberRetractMap (R : ℝ) :
    ((ℝ × M₁) × M₂) × Icc (0 : ℝ) 1 → (ℝ × M₁) × M₂ :=
  fun p ↦ ((-R + (p.2 : ℝ) * (p.1.1.1 + R), p.1.1.2), p.1.2)

omit [IsManifold I₁ ∞ M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂] in
private theorem contMDiff_fiberRetractMap (R : ℝ) :
    ContMDiff (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ∞
      (fiberRetractMap (M₁ := M₁) (M₂ := M₂) R) :=
  ((contMDiff_const.add ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).mul
    ((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)).add contMDiff_const))).prodMk
    (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst))).prodMk
    (contMDiff_snd.comp contMDiff_fst)

omit [IsManifold I₁ ∞ M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂] in
private theorem hasMFDerivAt_fiberRetractMap (R : ℝ) (t : ℝ) (x : M₁) (y : M₂)
    (u : Icc (0 : ℝ) 1) :
    HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
      (fiberRetractMap (M₁ := M₁) (M₂ := M₂) R) (((t, x), y), u)
      ((((t + R) • ((dSubtypeValIcc u).comp
            (ContinuousLinearMap.snd ℝ ((ℝ × E₁) × E₂) (EuclideanSpace ℝ (Fin 1)))) +
          (u : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ E₁).comp
            ((ContinuousLinearMap.fst ℝ (ℝ × E₁) E₂).comp
              (ContinuousLinearMap.fst ℝ ((ℝ × E₁) × E₂) (EuclideanSpace ℝ (Fin 1)))))).prod
        ((ContinuousLinearMap.snd ℝ ℝ E₁).comp
          ((ContinuousLinearMap.fst ℝ (ℝ × E₁) E₂).comp
            (ContinuousLinearMap.fst ℝ ((ℝ × E₁) × E₂) (EuclideanSpace ℝ (Fin 1)))))).prod
        ((ContinuousLinearMap.snd ℝ (ℝ × E₁) E₂).comp
          (ContinuousLinearMap.fst ℝ ((ℝ × E₁) × E₂) (EuclideanSpace ℝ (Fin 1))))) := by
  let p : ((ℝ × M₁) × M₂) × Icc (0 : ℝ) 1 := (((t, x), y), u)
  let fst12 : ((ℝ × E₁) × E₂) × EuclideanSpace ℝ (Fin 1) →L[ℝ] (ℝ × E₁) × E₂ :=
    ContinuousLinearMap.fst ℝ ((ℝ × E₁) × E₂) (EuclideanSpace ℝ (Fin 1))
  let snd12 : ((ℝ × E₁) × E₂) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.snd ℝ ((ℝ × E₁) × E₂) (EuclideanSpace ℝ (Fin 1))
  let dT : ((ℝ × E₁) × E₂) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ E₁).comp ((ContinuousLinearMap.fst ℝ (ℝ × E₁) E₂).comp fst12)
  have hfst12 : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1))
      ((𝓘(ℝ, ℝ).prod I₁).prod I₂) Prod.fst p fst12 :=
    hasMFDerivAt_fst (I := (𝓘(ℝ, ℝ).prod I₁).prod I₂) (I' := 𝓡∂ 1) (x := p)
  have h12 : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod I₁)
      (fun q ↦ q.1.1) p ((ContinuousLinearMap.fst ℝ (ℝ × E₁) E₂).comp fst12) :=
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ).prod I₁) (I' := I₂) (x := ((t, x), y))).comp p hfst12
  have hu : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q ↦ (q.2 : ℝ)) p ((dSubtypeValIcc u).comp snd12) :=
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := (𝓘(ℝ, ℝ).prod I₁).prod I₂) (I' := 𝓡∂ 1) (x := p))
  have ht : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q ↦ q.1.1.1 + R) p dT := by
    have h1 : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
        (fun q ↦ q.1.1.1) p dT :=
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I₁) (x := (t, x))).comp p h12
    rw [← add_zero dT]
    exact h1.add (hasMFDerivAt_const R p)
  have hmul : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q ↦ (q.2 : ℝ) * (q.1.1.1 + R)) p
      ((t + R) • ((dSubtypeValIcc u).comp snd12) + (u : ℝ) • dT) := by
    rw [add_comm]
    exact hu.mul ht
  have hcoord : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q ↦ -R + (q.2 : ℝ) * (q.1.1.1 + R)) p
      ((t + R) • ((dSubtypeValIcc u).comp snd12) + (u : ℝ) • dT) := by
    rw [← zero_add ((t + R) • ((dSubtypeValIcc u).comp snd12) + (u : ℝ) • dT)]
    exact (hasMFDerivAt_const (-R) p).add hmul
  have hx : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) I₁
      (fun q ↦ q.1.1.2) p
      ((ContinuousLinearMap.snd ℝ ℝ E₁).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × E₁) E₂).comp fst12)) :=
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I₁) (x := (t, x))).comp p h12
  have hy : HasMFDerivAt (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) I₂
      (fun q ↦ q.1.2) p
      ((ContinuousLinearMap.snd ℝ (ℝ × E₁) E₂).comp fst12) :=
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ).prod I₁) (I' := I₂) (x := ((t, x), y))).comp p hfst12
  exact (hcoord.prodMk hx).prodMk hy

/-- A closed `(k + 1)`-form on `(ℝ × M₁) × M₂` supported in `(closedBall 0 rθ ×ˢ K₁) ×ˢ univ`
whose fiber integral over `[-R, R]` (`rθ < R`) vanishes is exact in `compactFirstForms`. -/
private theorem mem_exactCompactFirstForms_of_fiberInt_eq_zero {k : ℕ} {rθ R : ℝ}
    (hRrθ : rθ < R) (hRpos : 0 < R) {K₁ : Set M₁} (hK₁ : IsCompact K₁)
    (θ : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ (k + 1))
    (hθ_closed : mextDeriv θ.1 = 0)
    (hθ_prod : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ) θ.1 ⊆
      (closedBall (0 : ℝ) rθ ×ˢ K₁) ×ˢ Set.univ)
    (hθ_fib : homotopyOperator (mpullback ((I₁.prod I₂).prod (𝓡∂ 1))
      ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R) θ.1) = 0) :
    θ ∈ exactCompactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (k + 1) := by
  have : IsManifold ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ((ℝ × M₁) × M₂) :=
    IsManifold.of_le (n := ∞) (by simp)
  let θ_ret := SmoothForm.mpullback (fiberRetractMap R) (contMDiff_fiberRetractMap R) θ
  let K_sf : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ k :=
    ⟨homotopyOperator θ_ret.1, θ_ret.isSmoothForm.homotopyOperator.mem_smoothBundleForms⟩
  rw [exactCompactFirstForms_succ, Submodule.mem_map]
  refine ⟨K_sf, ?_, ?_⟩
  · -- Support of `K_sf` lies in `(Icc (-R) R ×ˢ K₁) ×ˢ univ`.
    refine (mem_compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂).mpr
      ⟨Icc (-R) R ×ˢ K₁, isCompact_Icc.prod hK₁, ?_⟩
    refine closure_minimal (fun ⟨⟨t, x⟩, y⟩ hpt ↦ ?_)
      ((isCompact_Icc.prod hK₁).isClosed.prod isClosed_univ)
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · by_contra ht_not
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht_not
      rcases ht_not with ht_lt | ht_gt
      · refine hpt (homotopyOperator_apply_eq_zero fun u v ↦ ?_)
        rw [SmoothForm.coe_mpullback, mpullback_apply]
        have hzero : θ.1 (fiberRetractMap R (((t, x), y), u)) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
          have hball := (hθ_prod hmem).1.1
          simp only [fiberRetractMap, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
          have hle : -R + (u : ℝ) * (t + R) ≤ -R := by nlinarith [u.2.1]
          linarith [neg_le_abs (-R + (u : ℝ) * (t + R))]
        rw [hzero]
        rfl
      · refine hpt ?_
        ext v
        let P : ((ℝ × E₁) × E₂) →L[ℝ] ((ℝ × E₁) × E₂) :=
          ((ContinuousLinearMap.inr ℝ ℝ E₁).comp
            (ContinuousLinearMap.snd ℝ ℝ E₁)).prodMap (ContinuousLinearMap.id ℝ E₂)
        let T_H := (t + R) • curryLeftCompCLM (k := k) (((1 : ℝ), (0 : E₁)), (0 : E₂)) P
        let gH : ℝ → (((ℝ × E₁) × E₂) [⋀^Fin k]→L[ℝ] ℝ) :=
          fun u ↦ T_H (θ.1 ((-R + u * (t + R), x), y))
        have hgH_cont : Continuous gH :=
          T_H.continuous.comp ((continuous_form_realLine θ x y).comp
            (continuous_const.add (continuous_id.mul continuous_const)))
        have htr_ne : t + R ≠ 0 := by linarith
        have hcongr : EqOn (fun u ↦
            (ContinuousAlternatingMap.curryLeft
              (E := ((ℝ × E₁) × E₂) × EuclideanSpace ℝ (Fin 1))
              (θ_ret.1 (((t, x), y), projIcc 0 1 zero_le_one u))
              ((0 : (ℝ × E₁) × E₂),
                (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u)))).compContinuousLinearMap
                (.inl ℝ ((ℝ × E₁) × E₂) (EuclideanSpace ℝ (Fin 1)))) gH (uIcc 0 1) := by
          intro u hu
          rw [uIcc_of_le zero_le_one] at hu
          ext w
          change θ_ret.1 (((t, x), y), projIcc 0 1 zero_le_one u)
              (Matrix.vecCons ((0 : (ℝ × E₁) × E₂),
                (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u)))
                (fun i ↦ (w i, (0 : EuclideanSpace ℝ (Fin 1))))) =
            (t + R) * θ.1 ((-R + u * (t + R), x), y)
              (Matrix.vecCons (((1 : ℝ), (0 : E₁)), (0 : E₂))
                (fun i ↦ (((0 : ℝ), (w i).1.2), (w i).2)))
          rw [SmoothForm.coe_mpullback, mpullback_apply]
          have hHpt : fiberRetractMap R (((t, x), y), projIcc 0 1 zero_le_one u) =
              ((-R + u * (t + R), x), y) := by
            simp [fiberRetractMap, projIcc_of_mem zero_le_one hu]
          have harg : (fun i : Fin (k + 1) ↦
              mfderiv (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1))
                ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberRetractMap R)
                (((t, x), y), projIcc 0 1 zero_le_one u)
                (Matrix.vecCons ((0 : (ℝ × E₁) × E₂),
                  (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u)))
                  (fun i ↦ (w i, (0 : EuclideanSpace ℝ (Fin 1)))) i)) =
              Matrix.vecCons (((t + R : ℝ), (0 : E₁)), (0 : E₂))
                (fun i ↦ ((u * (w i).1.1, (w i).1.2), (w i).2)) := by
            funext i
            rw [(hasMFDerivAt_fiberRetractMap (I₁ := I₁) (I₂ := I₂) R t x y _).mfderiv]
            cases i using Fin.cases with
            | zero =>
              change (((t + R) • dSubtypeValIcc (projIcc 0 1 zero_le_one u)
                    (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u)) +
                  (projIcc 0 1 zero_le_one u : ℝ) • (0 : ℝ), 0), 0) = ((t + R, 0), 0)
              rw [dSubtypeValIcc_one hu, smul_eq_mul, mul_one, smul_zero, add_zero]
            | succ j =>
              change (((t + R) • dSubtypeValIcc (projIcc 0 1 zero_le_one u) 0 +
                  (projIcc 0 1 zero_le_one u : ℝ) • (w j).1.1, (w j).1.2), (w j).2) =
                ((u * (w j).1.1, (w j).1.2), (w j).2)
              rw [map_zero, smul_zero, zero_add, smul_eq_mul,
                congrArg Subtype.val (projIcc_of_mem zero_le_one hu)]
          rw [harg, hHpt]
          exact alternating_drop_real_coord (θ.1 ((-R + u * (t + R), x), y)) htr_ne
            (fun i ↦ u * (w i).1.1) (fun i ↦ (w i).1.2) (fun i ↦ (w i).2)
        let v' : Fin k → (ℝ × E₁) × E₂ := v
        let ev : (((ℝ × E₁) × E₂) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousAlternatingMap.apply ℝ ((ℝ × E₁) × E₂) ℝ v'
        have hev : K_sf.1 ((t, x), y) v = ∫ u in (0 : ℝ)..1, gH u v' := by
          change ev (homotopyOperator θ_ret.1 ((t, x), y)) = ∫ u in (0 : ℝ)..1, ev (gH u)
          rw [homotopyOperator_apply, intervalIntegral.integral_congr hcongr,
            ← ev.intervalIntegral_comp_comm (hgH_cont.intervalIntegrable 0 1)]
        rw [hev]
        let w0 : Fin (k + 1) → (ℝ × E₁) × E₂ :=
          Matrix.vecCons (((1 : ℝ), (0 : E₁)), (0 : E₂))
            (fun i ↦ (((0 : ℝ), (v i).1.2), (v i).2))
        let fθ : ℝ → ℝ := fun s ↦
          (θ.1 ((s, x), y) : ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ) w0
        have hfθ_cont : Continuous fθ :=
          (ContinuousAlternatingMap.apply ℝ ((ℝ × E₁) × E₂) ℝ w0).continuous.comp
            (continuous_form_realLine θ x y)
        have hsub_int : ∫ u in (0 : ℝ)..1, gH u v' = ∫ s in (-R)..t, fθ s := by
          have hcomp := intervalIntegral.smul_integral_comp_mul_add
            (f := fθ) (a := 0) (b := 1) (t + R) (-R)
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomp
          have hhi : t + R + -R = t := by ring
          rw [hhi] at hcomp
          calc ∫ u in (0 : ℝ)..1, gH u v'
              = ∫ u in (0 : ℝ)..1, (t + R) * fθ ((t + R) * u + (-R)) := by
                refine intervalIntegral.integral_congr fun u _ ↦ ?_
                have hpt : -R + u * (t + R) = (t + R) * u + (-R) := by ring
                change (t + R) * fθ (-R + u * (t + R)) = _
                rw [hpt]
            _ = (t + R) * ∫ u in (0 : ℝ)..1, fθ ((t + R) * u + (-R)) :=
                intervalIntegral.integral_const_mul _ _
            _ = ∫ s in (-R)..t, fθ s := hcomp
        rw [hsub_int, ← intervalIntegral.integral_add_adjacent_intervals
          (hfθ_cont.intervalIntegrable (-R) R) (hfθ_cont.intervalIntegrable R t)]
        have hleft : ∫ s in (-R)..R, fθ s = 0 := by
          have h1 := fiberInt_eval R θ x y (fun i ↦ ((v i).1.2, (v i).2))
          rw [hθ_fib] at h1
          exact h1.symm
        have hright : ∫ s in R..t, fθ s = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [uIcc_of_le (le_of_lt ht_gt)] at hs
          have hzero : θ.1 ((s, x), y) = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
            have hball := (hθ_prod hmem).1.1
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
            linarith [le_abs_self s, hs.1]
          simp only [fθ, hzero]
          rfl
        rw [hleft, hright, add_zero]
        rfl
    · by_contra hx
      refine hpt (homotopyOperator_apply_eq_zero fun u v ↦ ?_)
      rw [SmoothForm.coe_mpullback, mpullback_apply]
      have hzero : θ.1 (fiberRetractMap R (((t, x), y), u)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hθ_prod hmem).1.2
      rw [hzero]
      rfl
  · -- Exterior derivative of `K_sf` equals `θ`.
    apply Subtype.ext
    funext p
    rw [mextDerivₗ_apply]
    have hdm : mextDeriv θ_ret.1 = 0 := by
      have h1 := congrArg Subtype.val
        (SmoothForm.mextDerivₗ_mpullback (fiberRetractMap R) (contMDiff_fiberRetractMap R)
          (k + 1) θ)
      simp only [SmoothForm.coe_mpullback, mextDerivₗ_apply] at h1
      rw [SmoothForm.coe_mpullback, h1, hθ_closed, mpullback_zero]
    change mextDeriv (homotopyOperator θ_ret.1) p = θ.1 p
    rw [mextDeriv_homotopyOperator (θ_ret.isSmoothForm.of_le (by simp)) hdm p,
      SmoothForm.coe_mpullback]
    have hslice1 : mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
        (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) (fun q ↦ (q, 1))
        (mpullback (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1))
          ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberRetractMap R) θ.1) p = θ.1 p := by
      have h1 := congrArg (fun η ↦ η.1 p)
        (SmoothForm.mpullback_mpullback (fun q : (ℝ × M₁) × M₂ ↦ (q, (1 : Icc (0 : ℝ) 1)))
          (fiberRetractMap R) (contMDiff_id.prodMk contMDiff_const)
          (contMDiff_fiberRetractMap R) θ)
      have hcomp : fiberRetractMap (M₁ := M₁) (M₂ := M₂) R ∘
          (fun q : (ℝ × M₁) × M₂ ↦ (q, (1 : Icc (0 : ℝ) 1))) = id := by
        ext ⟨⟨t, x⟩, y⟩ <;> simp [fiberRetractMap]
      simpa [SmoothForm.coe_mpullback, hcomp] using h1
    have hslice0 : mpullback ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
        (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1)) (fun q ↦ (q, 0))
        (mpullback (((𝓘(ℝ, ℝ).prod I₁).prod I₂).prod (𝓡∂ 1))
          ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberRetractMap R) θ.1) p = 0 := by
      ext v
      rw [mpullback_apply, mpullback_apply]
      have hzero : θ.1 (fiberRetractMap R (p, 0)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hball := (hθ_prod hmem).1.1
        simp only [fiberRetractMap, Set.Icc.coe_zero, zero_mul, add_zero, Metric.mem_closedBall,
          Real.dist_eq, sub_zero, abs_neg, abs_of_pos hRpos] at hball
        linarith
      rw [hzero]
      rfl
    rw [hslice1, hslice0, sub_zero]

/-- Injectivity half of the one-dimensional fiber Poincaré lemma. -/
private lemma injective_extWedgeReal (k : ℕ)
    (e : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1) {rₑ : ℝ}
    (hrₑ : _root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) e.1.1 ⊆ closedBall 0 rₑ)
    (he_int : ∫ t : ℝ, e.1.1 t (fun _ ↦ 1) = 1) :
    Function.Injective (compactFirstDeRhamCohomology.extWedgeReal (I₁ := I₁) (I₂ := I₂)
      (M₁ := M₁) (M₂ := M₂) k (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 e)) := by
  refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
  obtain ⟨ψ, rfl⟩ := compactFirstDeRhamCohomology.mk_surjective I₁ I₂ k d
  rw [compactFirstDeRhamCohomology.extWedgeReal_mk,
    compactFirstDeRhamCohomology.mk_eq_zero_iff] at hd
  rw [← cast_mem_exactCompactFirstForms_iff (𝓘(ℝ, ℝ).prod I₁) I₂ (Nat.add_comm 1 k),
    exactCompactFirstForms_succ, Submodule.mem_map] at hd
  obtain ⟨α, hα_cf, hαd⟩ := hd
  obtain ⟨Kα, hKα, hα_sub⟩ := (mem_compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂).mp hα_cf
  obtain ⟨rα, hrα⟩ := (hKα.image continuous_fst).isBounded.subset_closedBall 0
  let K₁ := Prod.snd '' Kα
  have hK₁ : IsCompact K₁ := hKα.image continuous_snd
  have hα_prod : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin k]→L[ℝ] ℝ) α.1 ⊆
      (closedBall (0 : ℝ) rα ×ˢ K₁) ×ˢ Set.univ := fun ⟨⟨t, x⟩, y⟩ hpt ↦
    ⟨⟨hrα ⟨(t, x), (hα_sub hpt).1, rfl⟩, ⟨(t, x), (hα_sub hpt).1, rfl⟩⟩, trivial⟩
  let R := max |rα| |rₑ| + 1
  have hRα : |rα| < R := by linarith [le_max_left |rα| |rₑ|]
  have hRe : |rₑ| < R := by linarith [le_max_right |rα| |rₑ|]
  rw [compactFirstDeRhamCohomology.mk_eq_zero_iff]
  cases k with
  | zero =>
    rw [exactCompactFirstForms_zero, Submodule.mem_bot]
    apply Subtype.ext; funext ⟨x, y⟩; ext v
    rw [Subsingleton.elim v 0]
    let γ : ℝ → (ℝ × M₁) × M₂ := fun s ↦ ((s, x), y)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) 1 γ :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have hpath := pathIntegral_mextDeriv (α.isSmoothForm.of_le (by simp)) hγ (-R) R
    have hvan (s : ℝ) (hs : |rα| < |s|) : α.1 ((s, x), y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hball := (hα_prod hmem).1.1
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      linarith [le_abs_self rα]
    have hRpos : 0 < R := lt_of_le_of_lt (abs_nonneg rα) hRα
    have hvanR : α.1 ((R, x), y) = 0 := hvan R (by rw [abs_of_pos hRpos]; exact hRα)
    have hvanNR : α.1 ((-R, x), y) = 0 := hvan (-R) (by rw [abs_neg, abs_of_pos hRpos]; exact hRα)
    change pathIntegral (mextDeriv α.1) γ (-R) R = α.1 ((R, x), y) 0 - α.1 ((-R, x), y) 0 at hpath
    rw [hvanR, hvanNR] at hpath
    change pathIntegral (mextDeriv α.1) γ (-R) R = (0 : ℝ) - 0 at hpath
    rw [sub_self] at hpath
    have hdα_eq : mextDeriv α.1 = (LinearEquiv.cast (R := ℝ)
        (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
        (Nat.add_comm 1 0) (rawRealWedge e.1 ψ.1)).1 := by
      simpa [mextDerivₗ_apply, rawRealWedge] using congrArg Subtype.val hαd
    have hvel (s : ℝ) : Manifold.curveVelocity ((𝓘(ℝ, ℝ).prod I₁).prod I₂) γ s =
        (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y)) := by
      rw [Manifold.curveVelocity_apply]
      have hγd : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) γ s
          (((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] TangentSpace I₁ x)).prod
            (0 : ℝ →L[ℝ] TangentSpace I₂ y)) :=
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk (hasMFDerivAt_const x s)).prodMk
          (hasMFDerivAt_const y s)
      rw [hγd.mfderiv]; rfl
    have hpath_eq : pathIntegral (mextDeriv α.1) γ (-R) R = ψ.1.1 (x, y) 0 := by
      rw [pathIntegral_def, hdα_eq]
      let z0 : Fin 0 → TangentSpace (I₁.prod I₂) (x, y) := 0
      have hfun : (fun s ↦ (LinearEquiv.cast (R := ℝ)
          (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
          (Nat.add_comm 1 0) (rawRealWedge e.1 ψ.1)).1 (γ s)
          (fun _ ↦ Manifold.curveVelocity ((𝓘(ℝ, ℝ).prod I₁).prod I₂) γ s)) =
          fun s ↦ (LinearEquiv.cast (R := ℝ)
            (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
            (Nat.add_comm 1 0) (rawRealWedge e.1 ψ.1)).1 ((s, x), y)
            (Matrix.vecCons (((1 : ℝ), (0 : TangentSpace I₁ x)), (0 : TangentSpace I₂ y))
              (fun i : Fin 0 ↦ ((0, (z0 i).1), (z0 i).2))) := by
        funext s; congr 1; funext i
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi, hvel s]; rfl
      rw [hfun, ← fiberInt_eval R, fiberInt_rawRealWedge hrₑ he_int hRe ψ.1]
    rw [hpath_eq] at hpath; exact hpath
  | succ k' =>
    rw [exactCompactFirstForms_succ, Submodule.mem_map]
    have : IsManifold (I₁.prod I₂) ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) (M₁ × M₂) :=
      IsManifold.of_le (n := ∞) (by simp)
    let α_cyl := SmoothForm.mpullback (fiberCylMap R) (contMDiff_fiberCylMap R) α
    let β : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k' :=
      ⟨homotopyOperator α_cyl.1, α_cyl.isSmoothForm.homotopyOperator.mem_smoothBundleForms⟩
    refine ⟨-β, Submodule.neg_mem _ ((mem_compactFirstForms I₁ I₂).mpr
      ⟨K₁, hK₁, by
        change _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k']→L[ℝ] ℝ) (homotopyOperator α_cyl.1) ⊆ _
        rw [SmoothForm.coe_mpullback]; exact fiberInt_support R α hK₁ hα_prod⟩), ?_⟩
    apply Subtype.ext; funext p
    rw [map_neg, Submodule.coe_neg, Pi.neg_apply, mextDerivₗ_apply]
    have hhom := mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv
      (α_cyl.isSmoothForm.of_le (by simp)) p
    have hs1 : mpullback (I₁.prod I₂) ((I₁.prod I₂).prod (𝓡∂ 1))
        (fun x ↦ (x, 1)) α_cyl.1 p = 0 := by
      rw [SmoothForm.coe_mpullback]; exact fiberCylMap_slice_zero hRα α hα_prod 1 (Or.inr rfl) p
    have hs0 : mpullback (I₁.prod I₂) ((I₁.prod I₂).prod (𝓡∂ 1))
        (fun x ↦ (x, 0)) α_cyl.1 p = 0 := by
      rw [SmoothForm.coe_mpullback]; exact fiberCylMap_slice_zero hRα α hα_prod 0 (Or.inl rfl) p
    rw [hs1, hs0, sub_self] at hhom
    have hdm : mextDeriv α_cyl.1 =
        mpullback ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂) (fiberCylMap R)
          (LinearEquiv.cast (R := ℝ)
            (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
            (Nat.add_comm 1 (k' + 1)) (rawRealWedge e.1 ψ.1)).1 := by
      have h1 := congrArg Subtype.val
        (SmoothForm.mextDerivₗ_mpullback (fiberCylMap R) (contMDiff_fiberCylMap R) (k' + 1) α)
      simp only [SmoothForm.coe_mpullback, mextDerivₗ_apply] at h1
      have hαd' : mextDeriv α.1 = (LinearEquiv.cast (R := ℝ)
          (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
          (Nat.add_comm 1 (k' + 1)) (rawRealWedge e.1 ψ.1)).1 := by
        simpa [mextDerivₗ_apply, rawRealWedge] using congrArg Subtype.val hαd
      rw [SmoothForm.coe_mpullback, h1, hαd']
    change -(mextDeriv β.1 p) = ψ.1.1 p
    have h2 : mextDeriv β.1 p + ψ.1.1 p = 0 := by
      have h3 := hhom
      change mextDeriv β.1 p + homotopyOperator (mextDeriv α_cyl.1) p = 0 at h3
      rw [hdm, fiberInt_rawRealWedge hrₑ he_int hRe ψ.1] at h3; exact h3
    exact (eq_neg_of_add_eq_zero_right h2).symm

/-- Surjectivity half of the one-dimensional fiber Poincaré lemma. -/
private lemma surjective_extWedgeReal (k : ℕ)
    (e : compactlySupportedClosedForms 𝓘(ℝ, ℝ) ℝ 1) {rₑ : ℝ}
    (hrₑ : _root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) e.1.1 ⊆ closedBall 0 rₑ)
    (he_int : ∫ t : ℝ, e.1.1 t (fun _ ↦ 1) = 1) :
    Function.Surjective (compactFirstDeRhamCohomology.extWedgeReal (I₁ := I₁) (I₂ := I₂)
      (M₁ := M₁) (M₂ := M₂) k (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, ℝ) 1 e)) := by
  have he_cl := ((mem_compactlySupportedClosedForms _).mp e.2).2
  intro c
  obtain ⟨φ, rfl⟩ := compactFirstDeRhamCohomology.mk_surjective (𝓘(ℝ, ℝ).prod I₁) I₂ (1 + k) c
  have hφ_cf := ((mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂).mp φ.2).1
  have hφ_cl := ((mem_compactFirstClosedForms (𝓘(ℝ, ℝ).prod I₁) I₂).mp φ.2).2
  let castForm := LinearEquiv.cast (R := ℝ)
    (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q)
    (Nat.add_comm 1 k)
  let φ' : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ (k + 1) := castForm φ.1
  have hcast_cl_gen : ∀ (a b : ℕ) (hab : a = b)
      (η : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ a),
      η ∈ closedForms _ _ a → LinearEquiv.cast (R := ℝ)
        (M := fun q ↦ SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ q) hab η ∈
        closedForms _ _ b := by rintro a _ rfl η h; exact h
  have hφ'_closed := hcast_cl_gen _ _ (Nat.add_comm 1 k) φ.1 hφ_cl
  obtain ⟨Kφ, hKφ, hφ_sub⟩ := (mem_compactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂).mp
    ((cast_mem_compactFirstForms_iff (𝓘(ℝ, ℝ).prod I₁) I₂ (Nat.add_comm 1 k)).mpr hφ_cf)
  obtain ⟨rφ, hrφ⟩ := (hKφ.image continuous_fst).isBounded.subset_closedBall 0
  let K₁ := Prod.snd '' Kφ
  have hK₁ : IsCompact K₁ := hKφ.image continuous_snd
  have hφ'_prod : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ) φ'.1 ⊆
      (closedBall (0 : ℝ) rφ ×ˢ K₁) ×ˢ Set.univ := fun ⟨⟨t, x⟩, y⟩ hpt ↦
    ⟨⟨hrφ ⟨(t, x), (hφ_sub hpt).1, rfl⟩, ⟨(t, x), (hφ_sub hpt).1, rfl⟩⟩, trivial⟩
  let R := max |rφ| |rₑ| + 1
  have hRφ : |rφ| < R := by linarith [le_max_left |rφ| |rₑ|]
  have hRe : |rₑ| < R := by linarith [le_max_right |rφ| |rₑ|]
  have hRpos : 0 < R := lt_of_le_of_lt (abs_nonneg rφ) hRφ
  have : IsManifold (I₁.prod I₂) ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) (M₁ × M₂) :=
    IsManifold.of_le (n := ∞) (by simp)
  let pb := SmoothForm.mpullback (I := (I₁.prod I₂).prod (𝓡∂ 1))
    (I' := (𝓘(ℝ, ℝ).prod I₁).prod I₂) (F := ℝ) (k := k + 1)
    (fiberCylMap (M₁ := M₁) (M₂ := M₂) R) (contMDiff_fiberCylMap (M₁ := M₁) (M₂ := M₂) R)
  let ψ_sf : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k :=
    ⟨homotopyOperator (pb φ').1, (pb φ').isSmoothForm.homotopyOperator.mem_smoothBundleForms⟩
  have hψ_supp : _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) ψ_sf.1 ⊆ K₁ ×ˢ Set.univ := by
    change _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) (homotopyOperator (pb φ').1) ⊆ _
    rw [SmoothForm.coe_mpullback]; exact fiberInt_support R φ' hK₁ hφ'_prod
  have hψ_cf : ψ_sf ∈ compactFirstForms I₁ I₂ M₁ M₂ k :=
    (mem_compactFirstForms I₁ I₂).mpr ⟨K₁, hK₁, hψ_supp⟩
  have hψ_closed : ψ_sf ∈ closedForms (I₁.prod I₂) (M₁ × M₂) k := by
    rw [mem_closedForms]; funext p
    have hhom := mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv
      ((pb φ').isSmoothForm.of_le (by simp)) p
    have hdm : mextDeriv (pb φ').1 = 0 := by
      have h1 := congrArg Subtype.val
        (SmoothForm.mextDerivₗ_mpullback (fiberCylMap R) (contMDiff_fiberCylMap R) (k + 1) φ')
      simp only [SmoothForm.coe_mpullback, mextDerivₗ_apply] at h1
      rw [SmoothForm.coe_mpullback, h1, (mem_closedForms _ _).mp hφ'_closed, mpullback_zero]
    have hs1 : mpullback (I₁.prod I₂) ((I₁.prod I₂).prod (𝓡∂ 1))
        (fun x ↦ (x, 1)) (pb φ').1 p = 0 := by
      rw [SmoothForm.coe_mpullback]; exact fiberCylMap_slice_zero hRφ φ' hφ'_prod 1 (Or.inr rfl) p
    have hs0 : mpullback (I₁.prod I₂) ((I₁.prod I₂).prod (𝓡∂ 1))
        (fun x ↦ (x, 0)) (pb φ').1 p = 0 := by
      rw [SmoothForm.coe_mpullback]; exact fiberCylMap_slice_zero hRφ φ' hφ'_prod 0 (Or.inl rfl) p
    rw [hdm, homotopyOperator_zero, Pi.zero_apply, add_zero, hs1, hs0, sub_self] at hhom
    exact hhom
  let ψ : compactFirstClosedForms I₁ I₂ M₁ M₂ k :=
    ⟨ψ_sf, (mem_compactFirstClosedForms I₁ I₂).mpr ⟨hψ_cf, hψ_closed⟩⟩
  refine ⟨compactFirstDeRhamCohomology.mk I₁ I₂ k ψ, ?_⟩
  rw [compactFirstDeRhamCohomology.extWedgeReal_mk, compactFirstDeRhamCohomology.mk_eq_mk_iff]
  let θ : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ (k + 1) :=
    φ' - castForm (rawRealWedge e.1 ψ_sf)
  have hθ_closed : mextDeriv θ.1 = 0 := by
    have hraw_cl : rawRealWedge e.1 ψ_sf ∈ closedForms ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
        ((ℝ × M₁) × M₂) (1 + k) :=
      SmoothForm.wedge_mem_closedForms (mpullback_mem_closedForms _ he_cl)
        (mpullback_mem_closedForms _ hψ_closed)
    exact (mem_closedForms _ _).mp
      (Submodule.sub_mem _ hφ'_closed (hcast_cl_gen _ _ (Nat.add_comm 1 k) _ hraw_cl))
  let rθ := max |rφ| |rₑ|
  have hRrθ : rθ < R := by linarith
  have hθ_prod : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ) θ.1 ⊆
      (closedBall (0 : ℝ) rθ ×ˢ K₁) ×ˢ Set.univ := by
    have hraw_supp : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin (1 + k)]→L[ℝ] ℝ)
        (rawRealWedge e.1 ψ_sf).1 ⊆ (closedBall (0 : ℝ) rθ ×ˢ K₁) ×ˢ Set.univ := by
      intro ⟨⟨t, x⟩, y⟩ hpt
      rw [rawRealWedge, SmoothForm.coe_wedge, RoughForm.wedge_def] at hpt
      have hL := RoughForm.tsupport_wedgeWith_subset_left _ _ _ hpt
      have hR' := RoughForm.tsupport_wedgeWith_subset_right _ _ _ hpt
      rw [SmoothForm.coe_mpullback] at hL hR'
      have ht := hrₑ (RoughForm.tsupport_mpullback_subset_preimage
        (continuous_fst.comp continuous_fst) e.1.1 hL)
      have hxy := hψ_supp (RoughForm.tsupport_mpullback_subset_preimage
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd) ψ_sf.1 hR')
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
      refine ⟨⟨?_, hxy.1⟩, trivial⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact le_trans ht (le_trans (le_abs_self rₑ) (le_max_right _ _))
    have hcast_supp : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
        (castForm (rawRealWedge e.1 ψ_sf)).1 ⊆ (closedBall (0 : ℝ) rθ ×ˢ K₁) ×ˢ Set.univ :=
      (show ∀ (a b : ℕ) (hab : a = b)
          (η : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ a) (S : Set _),
          _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin a]→L[ℝ] ℝ) η.1 ⊆ S →
          _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin b]→L[ℝ] ℝ)
            (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm _ _ ℝ q) hab η).1 ⊆ S from
        by rintro a _ rfl η S h; exact h) _ _ (Nat.add_comm 1 k) _ _ hraw_supp
    have hφ'_rθ : _root_.tsupport (α := ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ) φ'.1 ⊆
        (closedBall (0 : ℝ) rθ ×ˢ K₁) ×ˢ Set.univ := fun p hp ↦ by
      have h := hφ'_prod hp; refine ⟨⟨?_, h.1.2⟩, trivial⟩
      have ht := h.1.1; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht ⊢
      exact le_trans ht (le_trans (le_abs_self rφ) (le_max_left _ _))
    exact (_root_.tsupport_sub (α := ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
        (f := (show ((ℝ × M₁) × M₂) → ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ from φ'.1))
        (g := (show ((ℝ × M₁) × M₂) → ((ℝ × E₁) × E₂) [⋀^Fin (k + 1)]→L[ℝ] ℝ from
          (castForm (rawRealWedge e.1 ψ_sf)).1))).trans (Set.union_subset hφ'_rθ hcast_supp)
  have hθ_fib_zero :
      homotopyOperator (mpullback ((I₁.prod I₂).prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
        (fiberCylMap R) θ.1) = 0 := by
    rw [← SmoothForm.coe_mpullback (f := fiberCylMap R) (hf := contMDiff_fiberCylMap R)]
    change homotopyOperator (pb θ).1 = 0
    have h1 : (pb θ).1 = (pb φ').1 + (-1 : ℝ) • (pb (castForm (rawRealWedge e.1 ψ_sf))).1 := by
      have h : pb θ = pb φ' + (-1 : ℝ) • pb (castForm (rawRealWedge e.1 ψ_sf)) := by
        have hθ_eq : θ = φ' + (-1 : ℝ) • castForm (rawRealWedge e.1 ψ_sf) := by
          change φ' - castForm (rawRealWedge e.1 ψ_sf) = _
          rw [sub_eq_add_neg, neg_one_smul]
        rw [hθ_eq, map_add, map_smul]
      exact congrArg Subtype.val h
    have h2 : homotopyOperator (pb (castForm (rawRealWedge e.1 ψ_sf))).1 = ψ_sf.1 := by
      rw [SmoothForm.coe_mpullback]; exact fiberInt_rawRealWedge hrₑ he_int hRe ψ_sf
    rw [h1, homotopyOperator_add ((pb φ').isSmoothForm.of_le (by simp))
      (((pb (castForm (rawRealWedge e.1 ψ_sf))).isSmoothForm.of_le (by simp)).smul (-1)),
      homotopyOperator_smul, h2]
    funext p; ext v
    change ψ_sf.1 p v + (-1 : ℝ) * ψ_sf.1 p v = 0
    ring
  have hθ_ex := mem_exactCompactFirstForms_of_fiberInt_eq_zero hRrθ hRpos hK₁ θ hθ_closed
    hθ_prod hθ_fib_zero
  have hcast_sub : ∀ (a b : ℕ) (hab : a = b)
      (η₁ η₂ : SmoothForm ((𝓘(ℝ, ℝ).prod I₁).prod I₂) ((ℝ × M₁) × M₂) ℝ a),
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm _ _ ℝ q) hab (η₁ - η₂) =
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm _ _ ℝ q) hab η₁ -
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm _ _ ℝ q) hab η₂ := by
    rintro a _ rfl η₁ η₂; rfl
  have hmem_pos : φ.1 - rawRealWedge e.1 ψ_sf ∈
      exactCompactFirstForms (𝓘(ℝ, ℝ).prod I₁) I₂ (ℝ × M₁) M₂ (1 + k) := by
    rw [← cast_mem_exactCompactFirstForms_iff (𝓘(ℝ, ℝ).prod I₁) I₂ (Nat.add_comm 1 k),
      hcast_sub _ _ (Nat.add_comm 1 k)]
    exact hθ_ex
  change rawRealWedge e.1 ψ_sf - φ.1 ∈ _
  rw [← neg_sub φ.1 (rawRealWedge e.1 ψ_sf)]
  exact Submodule.neg_mem _ hmem_pos

/-- **One-dimensional Fiber Poincaré Lemma.** For any `e₁ ∈ H¹_c(ℝ)` with `∫ e₁ = 1` and any
Hausdorff smooth manifold `M₁`, wedging with `e₁` induces a linear bijection
`H^k_{c,1}(M₁ × M₂) ≃ₗ H^{1+k}_{c,1}((ℝ × M₁) × M₂)`. -/
theorem bijective_extWedgeReal (k : ℕ)
    (e₁ : compactlySupportedDeRhamCohomology 𝓘(ℝ, ℝ) ℝ 1)
    (he₁ : compactlySupportedDeRhamCohomology.integral Manifold.Orientation.real e₁ = 1) :
    Function.Bijective
      (compactFirstDeRhamCohomology.extWedgeReal (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
        k e₁) := by
  obtain ⟨e, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective 𝓘(ℝ, ℝ) 1 e₁
  have he_supp := ((mem_compactlySupportedClosedForms _).mp e.2).1
  have he_int : ∫ t : ℝ, e.1.1 t (fun _ ↦ 1) = 1 := by
    rw [compactlySupportedDeRhamCohomology.integral_mk,
      integralTopForm_real_eq_integral (e.1.isSmoothForm.of_le (by simp))
        ((mem_compactlySupportedForms _).mp he_supp)] at he₁
    exact he₁
  obtain ⟨rₑ, hrₑ⟩ := ((mem_compactlySupportedForms _).mp he_supp).isBounded.subset_closedBall 0
  exact ⟨injective_extWedgeReal k e hrₑ he_int, surjective_extWedgeReal k e hrₑ he_int⟩

end OneDimFiberPoincare

end TauCeti
