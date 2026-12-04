module

public import PaperLib.Dynamics.Hamiltonian.TorusFourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Symplectic Moving-Frame Linear Algebra and Perturbed Vector Field Bounds

Pointwise symplectic linear algebra for the Moser–Pöschel–Salamon moving frame on $E \times E$,
together with uniform derivative bounds, Lipschitz comparisons, and second-order Taylor remainder
estimates for the perturbed Hamiltonian vector field $X_{h + \varepsilon f}$.

## Main declarations

- `Dynamics.sympJ`, `Dynamics.adjL`, `Dynamics.sympPair`, `Dynamics.flatFrameL`,
  `Dynamics.flatFrameW`, `Dynamics.frameMetric`, `Dynamics.frameNormal`, `Dynamics.frameOmega`,
  `Dynamics.frameProj`, `Dynamics.frame_small_estimates`: pointwise moving-frame operators,
  exact algebraic identities, and small-perturbation operator bounds.
- `Dynamics.perturbedField`, `Dynamics.exists_uniform_bounds_perturbedField`,
  `Dynamics.taylor_second_order_perturbedField`,
  `Dynamics.norm_fderiv_perturbedField_sub_zero_le`,
  `Dynamics.fderiv_perturbedField_zero_apply`: smooth regularity, angle periodicity, uniform
  derivative bounds, and Taylor remainder for $X_{h + \varepsilon f}$.
-/

@[expose] public section

namespace Dynamics

open Set Metric
open scoped InnerProductSpace Topology

/-! ### Symplectic linear algebra on `E × E` -/

section SymplecticAlgebra

variable {ι : Type*}

/-- Flat tangent frame $L_0(a) = (a, 0)$. -/
noncomputable def flatFrameL :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod 0

@[simp]
lemma flatFrameL_apply (a : EuclideanSpace ℝ ι) : flatFrameL a = (a, 0) := rfl

variable [Fintype ι]

/-- Standard almost complex structure $J(q, p) = (-p, q)$ on phase space $E \times E$. -/
noncomputable def sympJ :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).prod
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))

@[simp]
lemma sympJ_apply (y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    sympJ y = (-y.2, y.1) := rfl

@[simp]
lemma sympJ_comp_sympJ : (sympJ (ι := ι)).comp sympJ = -1 := by
  ext y <;> simp

/-- Flat normal frame $W_0(a) = J L_0(a) = (0, a)$. -/
noncomputable def flatFrameW :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  sympJ.comp flatFrameL

@[simp]
lemma flatFrameW_apply (a : EuclideanSpace ℝ ι) : flatFrameW a = (0, a) := by
  simp [flatFrameW]

lemma norm_sympJ_apply (y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖sympJ y‖ = ‖y‖ := by
  rw [sympJ_apply, Prod.norm_def, Prod.norm_def, norm_neg, max_comm]

lemma norm_sympJ_le : ‖sympJ (ι := ι)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul, norm_sympJ_apply]

lemma norm_flatFrameL_le : ‖flatFrameL (ι := ι)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul, flatFrameL_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg a)]

lemma stdSymplecticForm_sympJ_sympJ
    (u v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    TauCeti.stdSymplecticForm (sympJ u) (sympJ v) = TauCeti.stdSymplecticForm u v := by
  simp only [TauCeti.stdSymplecticForm_apply, sympJ_apply, inner_neg_left, inner_neg_right]
  ring

lemma abs_stdSymplecticForm_le
    (u v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    |TauCeti.stdSymplecticForm u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [TauCeti.stdSymplecticForm_apply]
  have h1 : |⟪u.1, v.2⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_fst_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
  have h2 : |⟪u.2, v.1⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_snd_le u) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
  calc |⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ|
      ≤ |⟪u.1, v.2⟫_ℝ| + |⟪u.2, v.1⟫_ℝ| := abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add h1 h2
    _ = 2 * ‖u‖ * ‖v‖ := by ring

/-- The transpose map $L \mapsto L^\top : (E \to E \times E) \to (E \times E \to E)$ with respect
to the product Euclidean inner product on $E \times E$. -/
noncomputable def adjL :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦
        (ContinuousLinearMap.adjoint ((ContinuousLinearMap.fst ℝ _ _).comp L)).coprod
          (ContinuousLinearMap.adjoint ((ContinuousLinearMap.snd ℝ _ _).comp L))
      map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.ext fun y ↦ by
        simp only [ContinuousLinearMap.comp_add, map_add, ContinuousLinearMap.coprod_apply,
          add_apply]
        abel
      map_smul' := fun c L ↦ ContinuousLinearMap.ext fun y ↦ by
        simp only [ContinuousLinearMap.comp_smul, map_smulₛₗ, RingHom.id_apply,
          ContinuousLinearMap.coprod_apply, smul_apply, smul_add, starRingEnd_apply,
          star_trivial] }

@[simp]
lemma adjL_apply (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    adjL L y =
      ContinuousLinearMap.adjoint ((ContinuousLinearMap.fst ℝ _ _).comp L) y.1 +
      ContinuousLinearMap.adjoint ((ContinuousLinearMap.snd ℝ _ _).comp L) y.2 := rfl

lemma inner_adjL_left (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι) :
    ⟪adjL L y, a⟫_ℝ = ⟪y.1, (L a).1⟫_ℝ + ⟪y.2, (L a).2⟫_ℝ := by
  rw [adjL_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma inner_adjL_sympJ_left (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι) :
    ⟪adjL L (sympJ y), a⟫_ℝ = TauCeti.stdSymplecticForm y (L a) := by
  rw [inner_adjL_left, sympJ_apply, inner_neg_left, TauCeti.stdSymplecticForm_apply]
  ring

lemma norm_adjL_apply_le (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖adjL L‖ ≤ 2 * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [adjL_apply]
  have hf : ‖(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp L‖ ≤
      ‖L‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun a ↦
      (norm_fst_le (L a)).trans (L.le_opNorm a)
  have hs : ‖(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp L‖ ≤
      ‖L‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun a ↦
      (norm_snd_le (L a)).trans (L.le_opNorm a)
  have h1 : ‖ContinuousLinearMap.adjoint ((ContinuousLinearMap.fst ℝ _ _).comp L) y.1‖ ≤
      ‖L‖ * ‖y‖ := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint ((ContinuousLinearMap.fst ℝ _ _).comp L)‖ * ‖y.1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(ContinuousLinearMap.fst ℝ _ _).comp L‖ * ‖y.1‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖L‖ * ‖y‖ := mul_le_mul hf (norm_fst_le y) (norm_nonneg _) (norm_nonneg L)
  have h2 : ‖ContinuousLinearMap.adjoint ((ContinuousLinearMap.snd ℝ _ _).comp L) y.2‖ ≤
      ‖L‖ * ‖y‖ := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint ((ContinuousLinearMap.snd ℝ _ _).comp L)‖ * ‖y.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(ContinuousLinearMap.snd ℝ _ _).comp L‖ * ‖y.2‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖L‖ * ‖y‖ := mul_le_mul hs (norm_snd_le y) (norm_nonneg _) (norm_nonneg L)
  calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖y‖ + ‖L‖ * ‖y‖ := add_le_add h1 h2
    _ = 2 * ‖L‖ * ‖y‖ := by ring

lemma norm_adjL_le : ‖adjL (ι := ι)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun L ↦ norm_adjL_apply_le L

/-- Symplectic operator pairing `sympPair A B = (adjL A) ∘ sympJ ∘ B`. -/
noncomputable def sympPair
    (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (adjL A).comp (sympJ.comp B)

@[simp]
lemma sympPair_apply
    (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ ι) :
    sympPair A B a = adjL A (sympJ (B a)) := rfl

lemma inner_sympPair_left
    (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (a b : EuclideanSpace ℝ ι) :
    ⟪sympPair A B a, b⟫_ℝ = TauCeti.stdSymplecticForm (B a) (A b) :=
  inner_adjL_sympJ_left A (B a) b

/-- Bilinear version of `sympPair` for Moser tame product bounds. -/
noncomputable def sympPairBL :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp
      (adjL (ι := ι))).flip).comp
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) sympJ)).flip

@[simp]
lemma sympPairBL_apply
    (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    sympPairBL A B = sympPair A B := rfl

/-- Bilinear symplectic evaluation `(A, y) ↦ adjL A (sympJ y)`. -/
noncomputable def sympEvalBL :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι :=
  ((adjL (ι := ι)).flip.comp sympJ).flip

@[simp]
lemma sympEvalBL_apply
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    sympEvalBL A y = adjL A (sympJ y) := rfl

/-- Bilinear metric pairing `(A, B) ↦ (adjL A) ∘ B`. -/
noncomputable def metricBL :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι)
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp (adjL (ι := ι))

@[simp]
lemma metricBL_apply
    (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    metricBL A B = (adjL A).comp B := rfl

/-- Induced metric operator $G(L) = L^\top L$. -/
noncomputable def frameMetric
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (adjL L).comp L

lemma frameMetric_def
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    frameMetric L = (adjL L).comp L := rfl

/-- Symplectic normal frame $W(L) = J L G(L)^{-1}$. -/
noncomputable def frameNormal
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  sympJ.comp (L.comp (frameMetric L).inverse)

lemma frameNormal_def
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    frameNormal L = sympJ.comp (L.comp (frameMetric L).inverse) := rfl

/-- Symplectic pullback operator $\Omega(L) = L^\top J L$. -/
noncomputable def frameOmega
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  sympPair L L

lemma frameOmega_def
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    frameOmega L = sympPair L L := rfl

/-- Frame coordinate projection $Q(L)(y) = (W(L)^\top J y, -L^\top J y)$. -/
noncomputable def frameProj
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  ((adjL (frameNormal L)).comp sympJ).prod (-((adjL L).comp sympJ))

@[simp]
lemma frameProj_apply
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    frameProj L y = (adjL (frameNormal L) (sympJ y), -(adjL L (sympJ y))) := rfl

private lemma eq_of_inner_right_eq {x y : EuclideanSpace ℝ ι}
    (h : ∀ a : EuclideanSpace ℝ ι, ⟪x, a⟫_ℝ = ⟪y, a⟫_ℝ) : x = y := by
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by rw [inner_sub_left, h, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

@[simp]
lemma frameMetric_flat : frameMetric (flatFrameL (ι := ι)) = 1 := by
  refine ContinuousLinearMap.ext fun a ↦ eq_of_inner_right_eq fun b ↦ ?_
  change ⟪adjL flatFrameL (flatFrameL a), b⟫_ℝ = ⟪a, b⟫_ℝ
  rw [inner_adjL_left]
  simp

@[simp]
lemma frameNormal_flat : frameNormal (flatFrameL (ι := ι)) = flatFrameW := by
  have h1 : (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).inverse = 1 :=
    ContinuousLinearMap.inverse_equiv (e := ContinuousLinearEquiv.refl ℝ _)
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp [frameNormal, flatFrameW, h1]

@[simp]
lemma frameProj_flat : frameProj (flatFrameL (ι := ι)) = 1 := by
  refine ContinuousLinearMap.ext fun y ↦ Prod.ext (eq_of_inner_right_eq fun a ↦ ?_)
    (eq_of_inner_right_eq fun a ↦ ?_)
  · simp only [frameProj_apply, frameNormal_flat, inner_adjL_sympJ_left,
      TauCeti.stdSymplecticForm_apply, flatFrameW_apply, inner_zero_right, sub_zero]
    rfl
  · simp only [frameProj_apply, inner_neg_left, inner_adjL_sympJ_left,
      TauCeti.stdSymplecticForm_apply, flatFrameL_apply, inner_zero_right, zero_sub, neg_neg]
    rfl

lemma frameMetric_selfAdjoint
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (a b : EuclideanSpace ℝ ι) :
    ⟪frameMetric L a, b⟫_ℝ = ⟪a, frameMetric L b⟫_ℝ := by
  change ⟪adjL L (L a), b⟫_ℝ = ⟪a, adjL L (L b)⟫_ℝ
  rw [inner_adjL_left, real_inner_comm (adjL L (L b)) a, inner_adjL_left,
    real_inner_comm (L b).1, real_inner_comm (L b).2]

lemma sympPair_self_frameNormal
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hG : (frameMetric L).IsInvertible) :
    sympPair L (frameNormal L) = -1 := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have hJ : sympJ (frameNormal L a) = -L ((frameMetric L).inverse a) := by
    change (sympJ.comp sympJ) (L ((frameMetric L).inverse a)) = _
    rw [sympJ_comp_sympJ]
    rfl
  simp only [sympPair_apply, hJ, map_neg, neg_apply, one_apply_eq_self]
  change -(frameMetric L ((frameMetric L).inverse a)) = -a
  rw [hG.self_apply_inverse]

lemma sympPair_frameNormal_self
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hG : (frameMetric L).IsInvertible) :
    sympPair (frameNormal L) L = 1 := by
  refine ContinuousLinearMap.ext fun a ↦ eq_of_inner_right_eq fun b ↦ ?_
  rw [inner_sympPair_left, ← TauCeti.stdSymplecticForm.neg_eq, ← inner_sympPair_left,
    sympPair_self_frameNormal hG]
  simp [real_inner_comm]

lemma sympPair_frameNormal_self_self
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hG : (frameMetric L).IsInvertible) :
    sympPair (frameNormal L) (frameNormal L) =
      (frameMetric L).inverse.comp ((frameOmega L).comp (frameMetric L).inverse) := by
  refine ContinuousLinearMap.ext fun a ↦ eq_of_inner_right_eq fun b ↦ ?_
  rw [inner_sympPair_left]
  change TauCeti.stdSymplecticForm (sympJ (L ((frameMetric L).inverse a)))
      (sympJ (L ((frameMetric L).inverse b))) =
    ⟪(frameMetric L).inverse (frameOmega L ((frameMetric L).inverse a)), b⟫_ℝ
  rw [stdSymplecticForm_sympJ_sympJ, ← inner_sympPair_left]
  have hinv_sa : ∀ x y : EuclideanSpace ℝ ι,
      ⟪(frameMetric L).inverse x, y⟫_ℝ = ⟪x, (frameMetric L).inverse y⟫_ℝ := fun x y ↦ by
    calc ⟪(frameMetric L).inverse x, y⟫_ℝ
        = ⟪(frameMetric L).inverse x, frameMetric L ((frameMetric L).inverse y)⟫_ℝ := by
            rw [hG.self_apply_inverse]
      _ = ⟪frameMetric L ((frameMetric L).inverse x), (frameMetric L).inverse y⟫_ℝ :=
            (frameMetric_selfAdjoint L _ _).symm
      _ = ⟪x, (frameMetric L).inverse y⟫_ℝ := by rw [hG.self_apply_inverse]
  exact (hinv_sa _ _).symm

/-- Pointwise invertibility and norm estimates for the moving frame when `‖L - L₀‖ ≤ 1 / 64`. -/
lemma frame_small_estimates
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hL : ‖L - flatFrameL‖ ≤ 1 / 64) :
    ‖L‖ ≤ 2 ∧
      ‖frameMetric L - 1‖ ≤ 6 * ‖L - flatFrameL‖ ∧
      (frameMetric L).IsInvertible ∧
      ‖(frameMetric L).inverse‖ ≤ 2 ∧
      ‖frameNormal L - flatFrameW‖ ≤ 14 * ‖L - flatFrameL‖ ∧
      ‖frameNormal L‖ ≤ 4 ∧
      ‖frameProj L - 1‖ ≤ 28 * ‖L - flatFrameL‖ ∧
      (∀ y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖y‖ ≤ 2 * (‖adjL (frameNormal L) (sympJ y)‖ + ‖adjL L (sympJ y)‖)) := by
  have hL0 : ‖flatFrameL (ι := ι)‖ ≤ 1 := norm_flatFrameL_le
  have hLnorm : ‖L‖ ≤ 2 := by
    have htri : ‖L‖ ≤ ‖flatFrameL (ι := ι)‖ + ‖L - flatFrameL‖ := by
      calc ‖L‖ = ‖(flatFrameL (ι := ι)) + (L - flatFrameL)‖ := by rw [add_sub_cancel]
        _ ≤ ‖flatFrameL (ι := ι)‖ + ‖L - flatFrameL‖ := norm_add_le _ _
    linarith
  have hGdiff : frameMetric L - 1 =
      (adjL (L - flatFrameL)).comp L + (adjL flatFrameL).comp (L - flatFrameL) := by
    rw [← frameMetric_flat (ι := ι)]
    refine ContinuousLinearMap.ext fun a ↦ ?_
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, frameMetric, map_sub]
    abel
  have hGsub : ‖frameMetric L - 1‖ ≤ 6 * ‖L - flatFrameL‖ := by
    rw [hGdiff]
    have h1 : ‖(adjL (L - flatFrameL)).comp L‖ ≤ 2 * ‖L - flatFrameL‖ * 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_adjL_apply_le _) hLnorm (norm_nonneg _) (by positivity))
    have h2 : ‖(adjL (flatFrameL (ι := ι))).comp (L - flatFrameL)‖ ≤ 2 * 1 * ‖L - flatFrameL‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((norm_adjL_apply_le _).trans (by linarith)) le_rfl (norm_nonneg _)
          (by norm_num))
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ 2 * ‖L - flatFrameL‖ * 2 + 2 * 1 * ‖L - flatFrameL‖ := add_le_add h1 h2
      _ = 6 * ‖L - flatFrameL‖ := by ring
  have hGhalf : ‖frameMetric L - 1‖ ≤ 1 / 2 := hGsub.trans (by linarith)
  have hGinv : (frameMetric L).IsInvertible :=
    isInvertible_of_norm_sub_one_lt (lt_of_le_of_lt hGhalf (by norm_num))
  have hGinv_norm : ‖(frameMetric L).inverse‖ ≤ 2 :=
    norm_inverse_le_two_of_norm_sub_one_le_half hGhalf
  have hGinv_sub : ‖(frameMetric L).inverse - 1‖ ≤ 12 * ‖L - flatFrameL‖ := by
    have heq : (frameMetric L).inverse - 1 =
        (frameMetric L).inverse.comp (1 - frameMetric L) := by
      refine ContinuousLinearMap.ext fun a ↦ ?_
      simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub,
        hGinv.inverse_apply_self]
    rw [heq]
    calc ‖(frameMetric L).inverse.comp (1 - frameMetric L)‖
        ≤ ‖(frameMetric L).inverse‖ * ‖1 - frameMetric L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(frameMetric L).inverse‖ * ‖frameMetric L - 1‖ := by rw [norm_sub_rev]
      _ ≤ 2 * (6 * ‖L - flatFrameL‖) :=
          mul_le_mul hGinv_norm hGsub (norm_nonneg _) (by norm_num)
      _ = 12 * ‖L - flatFrameL‖ := by ring
  have hWdiff : frameNormal L - flatFrameW =
      sympJ.comp ((L - flatFrameL).comp (frameMetric L).inverse +
        flatFrameL.comp ((frameMetric L).inverse - 1)) := by
    refine ContinuousLinearMap.ext fun a ↦ ?_
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, frameNormal, flatFrameW,
      one_apply_eq_self, map_add, map_sub]
    abel
  have hWsub : ‖frameNormal L - flatFrameW‖ ≤ 14 * ‖L - flatFrameL‖ := by
    rw [hWdiff]
    have h1 : ‖(L - flatFrameL).comp (frameMetric L).inverse‖ ≤ ‖L - flatFrameL‖ * 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hGinv_norm (norm_nonneg _))
    have h2 : ‖flatFrameL.comp ((frameMetric L).inverse - 1)‖ ≤ 1 * (12 * ‖L - flatFrameL‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hL0 hGinv_sub (norm_nonneg _) zero_le_one)
    calc ‖sympJ.comp _‖
        ≤ ‖sympJ (ι := ι)‖ * ‖_ + _‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖L - flatFrameL‖ * 2 + 1 * (12 * ‖L - flatFrameL‖)) :=
          mul_le_mul norm_sympJ_le ((norm_add_le _ _).trans (add_le_add h1 h2))
            (norm_nonneg _) zero_le_one
      _ = 14 * ‖L - flatFrameL‖ := by ring
  have hWnorm : ‖frameNormal L‖ ≤ 4 := by
    calc ‖frameNormal L‖
        ≤ ‖sympJ (ι := ι)‖ * ‖L.comp (frameMetric L).inverse‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖L‖ * ‖(frameMetric L).inverse‖) :=
          mul_le_mul norm_sympJ_le (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (2 * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hLnorm hGinv_norm (norm_nonneg _) (by norm_num)) zero_le_one
      _ = 4 := by norm_num
  have hQsub : ‖frameProj L - 1‖ ≤ 28 * ‖L - flatFrameL‖ := by
    rw [← frameProj_flat (ι := ι)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have hJy : ‖sympJ y‖ = ‖y‖ := norm_sympJ_apply y
    have h1 : ‖adjL (frameNormal L - flatFrameW) (sympJ y)‖ ≤ 28 * ‖L - flatFrameL‖ * ‖y‖ := by
      have ha : ‖(adjL (ι := ι)) (frameNormal L - flatFrameW)‖ ≤ 28 * ‖L - flatFrameL‖ :=
        (norm_adjL_apply_le (frameNormal L - flatFrameW)).trans (by linarith)
      exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
        rw [hJy]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg y)
    have h2 : ‖-(adjL (L - flatFrameL) (sympJ y))‖ ≤ 28 * ‖L - flatFrameL‖ * ‖y‖ := by
      rw [norm_neg]
      have ha : ‖(adjL (ι := ι)) (L - flatFrameL)‖ ≤ 28 * ‖L - flatFrameL‖ :=
        (norm_adjL_apply_le (L - flatFrameL)).trans (by linarith [norm_nonneg (L - flatFrameL)])
      exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
        rw [hJy]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg y)
    have hsub_y : (frameProj L - frameProj (flatFrameL (ι := ι))) y =
        (adjL (frameNormal L - flatFrameW) (sympJ y), -(adjL (L - flatFrameL) (sympJ y))) := by
      refine Prod.ext ?_ ?_
      · change adjL (frameNormal L) (sympJ y) - adjL (frameNormal flatFrameL) (sympJ y) = _
        rw [frameNormal_flat, map_sub (adjL (ι := ι)), sub_apply]
      · change -(adjL L (sympJ y)) - -(adjL flatFrameL (sympJ y)) = _
        rw [map_sub (adjL (ι := ι)) L flatFrameL, sub_apply]
        abel
    rw [hsub_y, Prod.norm_def]
    exact max_le h1 h2
  have hQhalf : ‖frameProj L - 1‖ ≤ 1 / 2 := hQsub.trans (by linarith)
  have hQinv : (frameProj L).IsInvertible :=
    isInvertible_of_norm_sub_one_lt (lt_of_le_of_lt hQhalf (by norm_num))
  have hQinv_norm : ‖(frameProj L).inverse‖ ≤ 2 :=
    norm_inverse_le_two_of_norm_sub_one_le_half hQhalf
  refine ⟨hLnorm, hGsub, hGinv, hGinv_norm, hWsub, hWnorm, hQsub, fun y ↦ ?_⟩
  have hy : y = (frameProj L).inverse (frameProj L y) := (hQinv.inverse_apply_self y).symm
  calc ‖y‖ = ‖(frameProj L).inverse (frameProj L y)‖ := congrArg norm hy
    _ ≤ ‖(frameProj L).inverse‖ * ‖frameProj L y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * ‖frameProj L y‖ := mul_le_mul_of_nonneg_right hQinv_norm (norm_nonneg _)
    _ ≤ 2 * (‖adjL (frameNormal L) (sympJ y)‖ + ‖adjL L (sympJ y)‖) := by
        rw [frameProj_apply, Prod.norm_def, norm_neg]
        have hmax : max ‖adjL (frameNormal L) (sympJ y)‖ ‖adjL L (sympJ y)‖ ≤
            ‖adjL (frameNormal L) (sympJ y)‖ + ‖adjL L (sympJ y)‖ :=
          max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        linarith

end SymplecticAlgebra

/-! ### Perturbed Hamiltonian vector field bounds and Taylor remainder -/

section PerturbedVectorField

variable {ι : Type*} [Fintype ι]

/-- The Hamiltonian vector field $X_{h + \varepsilon f}$ of the perturbed Hamiltonian. -/
noncomputable def perturbedField (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (ε : ℝ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
    (perturbedHamiltonian h f ε)

lemma perturbedField_zero (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    perturbedField h f 0 x = (gradient h x.2, 0) := by
  simp only [perturbedField, perturbedHamiltonian_zero]
  exact stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian h x

lemma perturbedField_eq_add
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (ε : ℝ) {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ Set.univ ×ˢ D) :
    perturbedField h f ε x =
      perturbedField h f 0 x +
        ε • (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField f x := by
  have hh_at : DifferentiableAt ℝ (integrableHamiltonian h) x :=
    ((hh.contDiffAt (hD.mem_nhds hx.2)).comp x contDiffAt_snd).differentiableAt (by simp)
  have hf_at : DifferentiableAt ℝ f x :=
    (hf_sm.contDiffAt ((isOpen_univ.prod hD).mem_nhds hx)).differentiableAt (by simp)
  have hlin := (TauCeti.stdSymplecticForm
    (V := EuclideanSpace ℝ ι)).hamiltonianVectorField_const_mul_add_const_mul hh_at hf_at 1 ε
  have hfun : (fun y ↦ 1 * integrableHamiltonian h y + ε * f y) = perturbedHamiltonian h f ε := by
    funext y; simp [perturbedHamiltonian_def, integrableHamiltonian_def]
  rw [hfun, one_smul] at hlin
  simpa only [perturbedField, perturbedHamiltonian_zero] using hlin

lemma contDiffOn_hamiltonianVectorField_of_contDiffOn
    {U : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hH : ContDiffOn ℝ (⊤ : ℕ∞) H U) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H) U := by
  intro x hx
  have hHat : ContDiffAt ℝ (⊤ : ℕ∞) H x := hH.contDiffAt (hU.mem_nhds hx)
  let hbil := LinearMap.toContinuousBilinearMap
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).toBilinForm
  have hXeq : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H =
      hbil.inverse ∘ fderiv ℝ H :=
    funext fun y ↦ (TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ ι)).hamiltonianVectorField_def H y
  rw [hXeq]
  exact (hbil.inverse.contDiff.contDiffAt.comp x
    (hHat.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).contDiffWithinAt

lemma contDiffOn_perturbedField
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D)) (ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (perturbedField h f ε) (Set.univ ×ˢ D) := by
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  have hmaps : Set.MapsTo Prod.snd ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) D :=
    fun _ hx ↦ hx.2
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) (perturbedHamiltonian h f ε) (Set.univ ×ˢ D) :=
    (hh.comp contDiffOn_snd hmaps).add (contDiffOn_const.mul hf_sm)
  exact contDiffOn_hamiltonianVectorField_of_contDiffOn hopen hH

lemma isAnglePeriodicOn_hamiltonianVectorField
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hH_per : IsAnglePeriodicOn H D) :
    IsAnglePeriodicOn
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H) D := by
  intro θ I hI k
  rw [TauCeti.SymplecticForm.hamiltonianVectorField_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_def]
  congr 1
  have h1 := hH_per.iteratedFDeriv_self hD 1 θ I hI k
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h2 := congrArg (fun M ↦ M ![v]) h1
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] using h2

lemma isAnglePeriodicOn_perturbedField
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ}
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf_per : IsAnglePeriodicOn f D) (ε : ℝ) :
    IsAnglePeriodicOn (perturbedField h f ε) D := by
  refine isAnglePeriodicOn_hamiltonianVectorField hD fun θ I hI k ↦ ?_
  simp only [perturbedHamiltonian, hf_per θ I hI k]

/-- Uniform derivative bounds on $\mathbb{R}^\iota \times \overline{B}(I_0, r_0)$ for
$X_{h + \varepsilon f}$, uniform in $|\varepsilon| \le 1$. -/
theorem exists_uniform_bounds_perturbedField
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ x ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀,
        ‖iteratedFDeriv ℝ j (perturbedField h f ε) x‖ ≤ C := by
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  have hX0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (perturbedField h f 0) (Set.univ ×ˢ D) :=
    contDiffOn_perturbedField hD hh hf_sm 0
  have hX0_per : IsAnglePeriodicOn (perturbedField h f 0) D :=
    isAnglePeriodicOn_perturbedField hD hf_per 0
  let Xf := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField f
  have hXf_sm : ContDiffOn ℝ (⊤ : ℕ∞) Xf (Set.univ ×ˢ D) :=
    contDiffOn_hamiltonianVectorField_of_contDiffOn hopen hf_sm
  have hXf_per : IsAnglePeriodicOn Xf D := isAnglePeriodicOn_hamiltonianVectorField hD hf_per
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_bound_iteratedFDeriv_of_isAnglePeriodicOn hD
    (isCompact_closedBall I₀ r₀) hr₀_sub hX0_sm hX0_per j
  obtain ⟨Cf, hCf0, hCf⟩ := exists_bound_iteratedFDeriv_of_isAnglePeriodicOn hD
    (isCompact_closedBall I₀ r₀) hr₀_sub hXf_sm hXf_per j
  refine ⟨C₀ + Cf, add_nonneg hC₀0 hCf0, fun ε hε x hx ↦ ?_⟩
  have hxD : x ∈ Set.univ ×ˢ D := ⟨mem_univ _, hr₀_sub hx.2⟩
  have hev : perturbedField h f ε =ᶠ[𝓝 x] (perturbedField h f 0 + ε • Xf) := by
    filter_upwards [hopen.mem_nhds hxD] with y hy
    exact perturbedField_eq_add hD hh hf_sm ε hy
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
  have h1 : ContDiffAt ℝ (j : WithTop ℕ∞) (perturbedField h f 0) x :=
    (hX0_sm.contDiffAt (hopen.mem_nhds hxD)).of_le (by simp)
  have h2 : ContDiffAt ℝ (j : WithTop ℕ∞) (ε • Xf) x :=
    ((hXf_sm.contDiffAt (hopen.mem_nhds hxD)).const_smul ε).of_le (by simp)
  rw [iteratedFDeriv_add_apply h1 h2,
    iteratedFDeriv_const_smul_apply ((hXf_sm.contDiffAt (hopen.mem_nhds hxD)).of_le (by simp))]
  calc ‖iteratedFDeriv ℝ j (perturbedField h f 0) x + ε • iteratedFDeriv ℝ j Xf x‖
      ≤ ‖iteratedFDeriv ℝ j (perturbedField h f 0) x‖ + |ε| * ‖iteratedFDeriv ℝ j Xf x‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ C₀ + 1 * Cf := add_le_add (hC₀ x hx)
        (mul_le_mul hε (hCf x hx) (norm_nonneg _) zero_le_one)
    _ = C₀ + Cf := by ring

/-- Second-order Taylor remainder for $X_{h + \varepsilon f}$, uniform in $|\varepsilon| \le 1$. -/
theorem taylor_second_order_perturbedField
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ x ∈ Set.univ ×ˢ Metric.closedBall I₀ (r₀ / 2),
      ∀ y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖y‖ ≤ r₀ / 2 →
        ‖perturbedField h f ε (x + y) - perturbedField h f ε x -
          fderiv ℝ (perturbedField h f ε) x y‖ ≤ C₂ * ‖y‖ ^ 2 := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_uniform_bounds_perturbedField hD hh hr₀_sub hf_per hf_sm 2
  refine ⟨C₂, hC₂0, fun ε hε x hx y hy ↦ ?_⟩
  let X := perturbedField h f ε
  have hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X (Set.univ ×ˢ D) := contDiffOn_perturbedField hD hh hf_sm ε
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  let S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    Set.univ ×ˢ Metric.closedBall I₀ r₀
  have hS_conv : Convex ℝ S := convex_univ.prod (convex_closedBall I₀ r₀)
  have hS_sub : S ⊆ Set.univ ×ˢ D := Set.prod_mono (subset_univ _) hr₀_sub
  have hxS : x ∈ S := ⟨mem_univ _, by
    have : ‖x.2 - I₀‖ ≤ r₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
    have : 0 ≤ r₀ / 2 := le_trans (norm_nonneg y) hy
    simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖x.2 - I₀‖ ≤ r₀ by linarith⟩
  have hxyS : x + y ∈ S := ⟨mem_univ _, by
    have hx2 : ‖x.2 - I₀‖ ≤ r₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
    have hy2 : ‖y.2‖ ≤ r₀ / 2 := (norm_snd_le y).trans hy
    have htri : ‖(x.2 + y.2) - I₀‖ ≤ ‖x.2 - I₀‖ + ‖y.2‖ := by
      simpa [add_sub_right_comm] using norm_add_le (x.2 - I₀) y.2
    simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖(x.2 + y.2) - I₀‖ ≤ r₀ by linarith⟩
  have hseg : segment ℝ x (x + y) ⊆ S := hS_conv.segment_subset hxS hxyS
  have hseg_dist : ∀ z ∈ segment ℝ x (x + y), ‖z - x‖ ≤ ‖y‖ := fun z hz ↦ by
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have heq : a • x + b • (x + y) - x = b • y := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
    rw [heq, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg y) (by linarith)
  have hfd_lip : ∀ z ∈ segment ℝ x (x + y), ‖fderiv ℝ X z - fderiv ℝ X x‖ ≤ C₂ * ‖y‖ := by
    intro z hz
    have hseg_xz : segment ℝ x z ⊆ S := hS_conv.segment_subset hxS (hseg hz)
    have hdiff : ∀ w ∈ segment ℝ x z,
        HasFDerivWithinAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) w) (segment ℝ x z) w :=
      fun w hw ↦ (((hX_sm.contDiffAt (hopen.mem_nhds (hS_sub (hseg_xz hw)))).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ w ∈ segment ℝ x z, ‖fderiv ℝ (fderiv ℝ X) w‖ ≤ C₂ := fun w hw ↦ by
      have hnorm2 : ‖fderiv ℝ (fderiv ℝ X) w‖ = ‖iteratedFDeriv ℝ 2 X w‖ := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      rw [hnorm2]; exact hC₂ ε hε w (hseg_xz hw)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd
      (convex_segment x z) (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    exact hmvt.trans (mul_le_mul_of_nonneg_left (hseg_dist z hz) hC₂0)
  let g := fun z ↦ X z - fderiv ℝ X x z
  have hg_diff : ∀ z ∈ segment ℝ x (x + y),
      HasFDerivWithinAt g (fderiv ℝ X z - fderiv ℝ X x) (segment ℝ x (x + y)) z := fun z hz ↦
    ((hX_sm.contDiffAt (hopen.mem_nhds (hS_sub (hseg hz)))).differentiableAt
      (by simp)).hasFDerivAt.sub (fderiv ℝ X x).hasFDerivAt |>.hasFDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_diff hfd_lip
    (convex_segment x (x + y)) (left_mem_segment ℝ x (x + y)) (right_mem_segment ℝ x (x + y))
  have hval : g (x + y) - g x = X (x + y) - X x - fderiv ℝ X x y := by
    simp only [g, map_add]; abel
  rw [hval, add_sub_cancel_left] at hmvt
  exact hmvt.trans_eq (by ring)

/-- Lipschitz comparison of `fderiv ℝ (perturbedField h f ε) x` against the unperturbed
derivative at `(x.1, I₀)`. -/
theorem norm_fderiv_perturbedField_sub_zero_le
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ x ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀,
        ‖fderiv ℝ (perturbedField h f ε) x - fderiv ℝ (perturbedField h f 0) (x.1, I₀)‖ ≤
          C * (‖x.2 - I₀‖ + |ε|) := by
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  let X₀ := perturbedField h f 0
  let Xf := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField f
  have hX0_sm : ContDiffOn ℝ (⊤ : ℕ∞) X₀ (Set.univ ×ˢ D) := contDiffOn_perturbedField hD hh hf_sm 0
  have hXf_sm : ContDiffOn ℝ (⊤ : ℕ∞) Xf (Set.univ ×ˢ D) :=
    contDiffOn_hamiltonianVectorField_of_contDiffOn hopen hf_sm
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_bound_iteratedFDeriv_of_isAnglePeriodicOn hD
    (isCompact_closedBall I₀ r₀) hr₀_sub hX0_sm (isAnglePeriodicOn_perturbedField hD hf_per 0) 2
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_iteratedFDeriv_of_isAnglePeriodicOn hD
    (isCompact_closedBall I₀ r₀) hr₀_sub hXf_sm
    (isAnglePeriodicOn_hamiltonianVectorField hD hf_per) 1
  refine ⟨max C₂ C₁, le_trans hC₂0 (le_max_left _ _), fun ε _ x hx ↦ ?_⟩
  have hxD : x ∈ Set.univ ×ˢ D := ⟨mem_univ _, hr₀_sub hx.2⟩
  have hev : perturbedField h f ε =ᶠ[𝓝 x] (X₀ + ε • Xf) := by
    filter_upwards [hopen.mem_nhds hxD] with y hy
    exact perturbedField_eq_add hD hh hf_sm ε hy
  have hfd_eq : fderiv ℝ (perturbedField h f ε) x = fderiv ℝ X₀ x + ε • fderiv ℝ Xf x := by
    rw [hev.fderiv_eq, fderiv_add
      ((hX0_sm.contDiffAt (hopen.mem_nhds hxD)).differentiableAt (by simp))
      (((hXf_sm.contDiffAt (hopen.mem_nhds hxD)).differentiableAt (by simp)).const_smul ε),
      fderiv_const_smul ((hXf_sm.contDiffAt (hopen.mem_nhds hxD)).differentiableAt (by simp))]
  let S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    Set.univ ×ˢ Metric.closedBall I₀ r₀
  have hS_conv : Convex ℝ S := convex_univ.prod (convex_closedBall I₀ r₀)
  have hS_sub : S ⊆ Set.univ ×ˢ D := Set.prod_mono (subset_univ _) hr₀_sub
  have hx0S : (x.1, I₀) ∈ S := ⟨mem_univ _, Metric.mem_closedBall_self hr₀_pos.le⟩
  have hseg : segment ℝ (x.1, I₀) x ⊆ S := hS_conv.segment_subset hx0S hx
  have hlip0 : ‖fderiv ℝ X₀ x - fderiv ℝ X₀ (x.1, I₀)‖ ≤ C₂ * ‖x.2 - I₀‖ := by
    have hdiff : ∀ w ∈ segment ℝ (x.1, I₀) x,
        HasFDerivWithinAt (fderiv ℝ X₀) (fderiv ℝ (fderiv ℝ X₀) w) (segment ℝ (x.1, I₀) x) w :=
      fun w hw ↦ (((hX0_sm.contDiffAt (hopen.mem_nhds (hS_sub (hseg hw)))).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ w ∈ segment ℝ (x.1, I₀) x, ‖fderiv ℝ (fderiv ℝ X₀) w‖ ≤ C₂ := fun w hw ↦ by
      have hnorm2 : ‖fderiv ℝ (fderiv ℝ X₀) w‖ = ‖iteratedFDeriv ℝ 2 X₀ w‖ := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      rw [hnorm2]; exact hC₂ w (hseg hw)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd
      (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have hnorm_sub : ‖x - (x.1, I₀)‖ = ‖x.2 - I₀‖ := by
      rw [Prod.norm_def]; simp
    rwa [hnorm_sub] at hmvt
  have hnormf : ‖fderiv ℝ Xf x‖ ≤ C₁ := by
    rw [← norm_iteratedFDeriv_one]; exact hC₁ x hx
  rw [hfd_eq, add_sub_right_comm]
  calc ‖(fderiv ℝ X₀ x - fderiv ℝ X₀ (x.1, I₀)) + ε • fderiv ℝ Xf x‖
      ≤ ‖fderiv ℝ X₀ x - fderiv ℝ X₀ (x.1, I₀)‖ + |ε| * ‖fderiv ℝ Xf x‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ C₂ * ‖x.2 - I₀‖ + |ε| * C₁ :=
        add_le_add hlip0 (mul_le_mul_of_nonneg_left hnormf (abs_nonneg ε))
    _ ≤ max C₂ C₁ * (‖x.2 - I₀‖ + |ε|) := by
        have h1 : C₂ ≤ max C₂ C₁ := le_max_left _ _
        have h2 : C₁ ≤ max C₂ C₁ := le_max_right _ _
        have := norm_nonneg (x.2 - I₀); have := abs_nonneg ε
        nlinarith

lemma fderiv_perturbedField_zero_apply
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (θ a : EuclideanSpace ℝ ι) :
    fderiv ℝ (perturbedField h f 0) (θ, I₀) (flatFrameW a) =
      (fderiv ℝ (gradient h) I₀ a, 0) := by
  have hgrad_sm : ContDiffAt ℝ (⊤ : ℕ∞) (gradient h) I₀ := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ h) I₀ :=
      (hh.contDiffAt (hD.mem_nhds hI₀)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.contDiff.contDiffAt.comp I₀ hfd
  have hfun : perturbedField h f 0 = fun x ↦ (gradient h x.2, (0 : EuclideanSpace ℝ ι)) :=
    funext (perturbedField_zero h f)
  rw [hfun]
  have hsnd : HasFDerivAt (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ x.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (θ, I₀) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).hasFDerivAt
  have hcomp := (hgrad_sm.differentiableAt (by simp)).hasFDerivAt.comp (θ, I₀) hsnd
  have hfd := hcomp.prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ ι) (θ, I₀))
  have hfun2 : (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (gradient h x.2, (0 : EuclideanSpace ℝ ι))) =
      fun x ↦ ((gradient h ∘ fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.2) x, 0) := rfl
  rw [hfun2, hfd.fderiv]
  simp

end PerturbedVectorField

end Dynamics
