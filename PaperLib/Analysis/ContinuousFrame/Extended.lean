module

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.Prod
public import PaperLib.Analysis.ContinuousFrame.Measurable
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.MeasureTheory.Function.Lp.Norm

import Mathlib.Tactic.TFAE

/-!
# Extended Test-Space Pairings and Block-Diagonal Frame Operators

Extended test-space pairings and block-diagonal operator factorizations for discrete Hilbert frames
on `ℓ²(J; H)` (`lp (fun _ : J ↦ H) 2`) and continuous frames on `L²(Y, ν; H)` (`Lp H 2 ν`) over
`𝕜` (`RCLike 𝕜`), without separability or countability hypotheses on the underlying Hilbert space.

## Main declarations

- Discrete `J`-extended (`InnerProductSpace`): `lpProdEquiv` (`lpProdEquiv_apply_apply`,
  `lpProdEquiv_symm_apply_apply`), `IsExtendedBesselWithBound`, `IsExtendedHilbertFrame`,
  `isBesselFamily_iff_isExtendedBesselWithBound`, `isHilbertFrame_iff_isExtendedHilbertFrame`,
  `isHilbertFrame_tfae_extended`, `IsBesselFamily.extendedAnalysisCLM`,
  `IsBesselFamily.extendedSynthesisCLM`, `IsBesselFamily.hasSum_extendedSynthesisCLM`,
  `IsBesselFamily.extendedFrameCLM`, `IsBesselFamily.extendedFrameCLM_eq_ampliation`,
  `IsHilbertFrame.extendedFrameEquiv`, `IsHilbertFrame.extendedFrameEquiv_symm_eq_ampliation`,
  `IsHilbertFrame.re_inner_extendedFrameCLM_self_bounds`,
  `IsHilbertFrame.antilipschitz_extendedAnalysisCLM`,
  `IsHilbertFrame.isClosed_range_extendedAnalysisCLM`,
  `IsHilbertFrame.surjective_extendedSynthesisCLM`.
- Continuous `(Y, ν)`-extended (`InnerProductSpace`): `aestronglyMeasurable_inner_lp_prod`,
  `exists_measurableSet_zero_lt_measure_lt_top`, `IsLpExtendedBesselWithBound`,
  `IsLpExtendedContinuousFrame`,
  `isMeasurableContinuousBesselWithBound_iff_isLpExtendedBesselWithBound`,
  `isMeasurableContinuousFrameWithBounds_iff_isLpExtendedContinuousFrame`,
  `isMeasurableContinuousFrame_tfae_lpExtended`.
- Continuous `(Y, ν)`-extended dot-API (`PaperLib.InnerProductSpace`):
  `IsMeasurableContinuousBesselWithBound.isLpExtendedBesselWithBound`,
  `IsMeasurableContinuousFrameWithBounds.isLpExtendedContinuousFrame`,
  `IsMeasurableContinuousBesselWithBound.extendedAnalysisCLM`,
  `IsMeasurableContinuousBesselWithBound.extendedSynthesisCLM` (`inner_extendedSynthesisCLM_left`,
  `extendedSynthesisCLM_eq_integral`), `IsMeasurableContinuousBesselWithBound.extendedFrameCLM`
  (`extendedFrameCLM_eq_compLpL`), `IsMeasurableContinuousFrameWithBounds.extendedFrameEquiv`
  (`extendedFrameEquiv_symm_eq_compLpL`, `re_inner_extendedFrameCLM_self_bounds`,
  `antilipschitz_extendedAnalysisCLM`, `isClosed_range_extendedAnalysisCLM`,
  `surjective_extendedSynthesisCLM`).
- Witnesses: `isExtendedHilbertFrame_mercedesBenzFrame_finTwo`,
  `extendedFrameCLM_mercedesBenzFrame_finTwo_apply`,
  `isLpExtendedContinuousFrame_continuousParsevalUnit_unitInterval`,
  `extendedFrameCLM_continuousParsevalUnit_unitInterval`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

open PaperLib.InnerProductSpace

section CoerciveAdjointHelper

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private def coerciveGramEquiv (T : E →L[𝕜] F) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) : E ≃L[𝕜] E :=
  let hu : IsUnit (T.adjoint.comp T) := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (T.adjoint.comp T) (c := ⟨A, hA.le⟩) (by exact_mod_cast hA) fun x ↦ by
      calc ‖x‖ ^ 2 * (⟨A, hA.le⟩ : ℝ≥0) = A * ‖x‖ ^ 2 := by simp [mul_comm]
        _ ≤ ‖T x‖ ^ 2 := hlow x
        _ = RCLike.re ⟪(T.adjoint.comp T) x, x⟫_𝕜 := T.apply_norm_sq_eq_inner_adjoint_left x
        _ ≤ ‖⟪(T.adjoint.comp T) x, x⟫_𝕜‖ := RCLike.re_le_norm _
  let hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  ContinuousLinearEquiv.ofBijective (T.adjoint.comp T)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

end CoerciveAdjointHelper

/-! ### Part A: Discrete `J`-extended frames and block-diagonal operators -/

section LpProdEquiv
variable (𝕜 E I J : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
private lemma memℓp_two_iff {α G : Type*} [NormedAddCommGroup G] {f : α → G} :
    Memℓp f 2 ↔ Summable fun a ↦ ‖f a‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  exact ⟨fun hf ↦ by simpa [h2, Real.rpow_two] using hf.summable (by rw [h2]; positivity),
    fun hs ↦ memℓp_gen (by simpa [h2, Real.rpow_two] using hs)⟩

private lemma lp_norm_sq {α : Type*} {G : α → Type*} [∀ a, NormedAddCommGroup (G a)]
    (f : lp G 2) : ‖f‖ ^ 2 = ∑' a, ‖f a‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
  rw [h2] at h; simpa [Real.rpow_two] using h

private lemma memℓp_uncurry_of_lp (f : lp (fun _ : J ↦ lp (fun _ : I ↦ E) 2) 2) :
    Memℓp (fun p : I × J ↦ f p.2 p.1) 2 := by
  rw [memℓp_two_iff]
  have hs : Summable fun q : J × I ↦ ‖f q.1 q.2‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
      ⟨fun j ↦ memℓp_two_iff.mp (lp.memℓp (f j)),
        by simpa [lp_norm_sq] using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)⟩
  exact hs.prod_symm

private lemma memℓp_slice_of_lp (g : lp (fun _ : I × J ↦ E) 2) (j : J) :
    Memℓp (fun i : I ↦ g (i, j)) 2 :=
  memℓp_two_iff.mpr ((memℓp_two_iff.mp (lp.memℓp g)).prod_symm.prod_factor j)

private lemma memℓp_curry_of_lp (g : lp (fun _ : I × J ↦ E) 2) :
    Memℓp (fun j : J ↦ (⟨fun i : I ↦ g (i, j), memℓp_slice_of_lp E I J g j⟩ :
      lp (fun _ : I ↦ E) 2)) 2 := by
  rw [memℓp_two_iff]
  have hs := (memℓp_two_iff.mp (lp.memℓp g)).prod_symm
  simpa [lp_norm_sq] using ((summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mp hs).2

/-- Canonical unitary identification `ℓ²(J; ℓ²(I; E)) ≃ₗᵢ[𝕜] ℓ²(I × J; E)` sending `f` to
`(i, j) ↦ f j i`. -/
def lpProdEquiv : lp (fun _ : J ↦ lp (fun _ : I ↦ E) 2) 2 ≃ₗᵢ[𝕜] lp (fun _ : I × J ↦ E) 2 where
  toFun f := ⟨fun p ↦ f p.2 p.1, memℓp_uncurry_of_lp E I J f⟩
  invFun g := ⟨fun j ↦ ⟨fun i ↦ g (i, j), memℓp_slice_of_lp E I J g j⟩, memℓp_curry_of_lp E I J g⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [lp_norm_sq, lp_norm_sq]
    have hs : Summable fun q : J × I ↦ ‖f q.1 q.2‖ ^ 2 :=
      (memℓp_two_iff.mp (memℓp_uncurry_of_lp E I J f)).prod_symm
    calc (∑' p : I × J, ‖f p.2 p.1‖ ^ 2) = ∑' q : J × I, ‖f q.1 q.2‖ ^ 2 :=
          ((Equiv.prodComm J I).tsum_eq fun p : I × J ↦ ‖f p.2 p.1‖ ^ 2).symm
      _ = ∑' j : J, ‖f j‖ ^ 2 := by simp_rw [hs.tsum_prod, lp_norm_sq]

variable {𝕜 E I J}

@[simp, grind =]
theorem lpProdEquiv_apply_apply (f : lp (fun _ : J ↦ lp (fun _ : I ↦ E) 2) 2) (p : I × J) :
    lpProdEquiv 𝕜 E I J f p = f p.2 p.1 := by rfl

@[simp, grind =]
theorem lpProdEquiv_symm_apply_apply (g : lp (fun _ : I × J ↦ E) 2) (j : J) (i : I) :
    (lpProdEquiv 𝕜 E I J).symm g j i = g (i, j) := by rfl

end LpProdEquiv

section ExtendedDiscreteDefs

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A family `u : I → H` is a `J`-extended `B`-Bessel family over `𝕜` if `0 ≤ B` and for every
`v : ℓ²(J; H)`, `‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2` is summable on `I × J` with sum at most `B * ‖v‖ ^ 2`. -/
def IsExtendedBesselWithBound (u : I → H) (J : Type*) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : lp (fun _ : J ↦ H) 2, Summable (fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
    (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2

variable (𝕜) in
theorem isExtendedBesselWithBound_def (u : I → H) (J : Type*) (B : ℝ) :
    IsExtendedBesselWithBound 𝕜 u J B = (0 ≤ B ∧ ∀ v : lp (fun _ : J ↦ H) 2,
      Summable (fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
        (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2) := by rfl

theorem isExtendedBesselWithBound_iff {u : I → H} {J : Type*} {B : ℝ} :
    IsExtendedBesselWithBound 𝕜 u J B ↔ 0 ≤ B ∧ ∀ v : lp (fun _ : J ↦ H) 2,
      Summable (fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
        (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2 := by rfl

variable (𝕜) in
/-- A family `u : I → H` is a `J`-extended `(A, B)`-Hilbert frame over `𝕜` if `0 < A ≤ B` and for
every `v : ℓ²(J; H)`, `‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2` is summable on `I × J` with sum in
`[A * ‖v‖ ^ 2, B * ‖v‖ ^ 2]`. -/
def IsExtendedHilbertFrame (u : I → H) (J : Type*) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ v : lp (fun _ : J ↦ H) 2, Summable (fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
    A * ‖v‖ ^ 2 ≤ (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
      (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2

variable (𝕜) in
theorem isExtendedHilbertFrame_def (u : I → H) (J : Type*) (A B : ℝ) :
    IsExtendedHilbertFrame 𝕜 u J A B = (0 < A ∧ A ≤ B ∧ ∀ v : lp (fun _ : J ↦ H) 2,
      Summable (fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧ A * ‖v‖ ^ 2 ≤
        (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
          (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2) := by rfl

theorem isExtendedHilbertFrame_iff {u : I → H} {J : Type*} {A B : ℝ} :
    IsExtendedHilbertFrame 𝕜 u J A B ↔ 0 < A ∧ A ≤ B ∧ ∀ v : lp (fun _ : J ↦ H) 2,
      Summable (fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧ A * ‖v‖ ^ 2 ≤
        (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
          (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2 := by rfl

/-- Every `J`-extended `(A, B)`-Hilbert frame is a `J`-extended `B`-Bessel family. -/
theorem IsExtendedHilbertFrame.isExtendedBesselWithBound {u : I → H} {J : Type*} {A B : ℝ}
    (hf : IsExtendedHilbertFrame 𝕜 u J A B) : IsExtendedBesselWithBound 𝕜 u J B :=
  ⟨(hf.1.trans_le hf.2.1).le, fun v ↦ ⟨(hf.2.2 v).1, (hf.2.2 v).2.2⟩⟩

private lemma summable_and_tsum_extended_of_isBesselFamily {u : I → H} {J : Type*} {B : ℝ}
    (hu : IsBesselFamily 𝕜 u B) (v : lp (fun _ : J ↦ H) 2) :
    Summable (fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) ∧
      (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) = ∑' j : J, ∑' i : I, ‖⟪u i, v j⟫_𝕜‖ ^ 2 := by
  have hs_swap : Summable fun q : J × I ↦ ‖⟪u q.2, v q.1⟫_𝕜‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun j ↦ hu.summable (v j),
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (fun j ↦ hu.tsum_le (v j)) ((memℓp_two_iff.mp (lp.memℓp v)).mul_left B)⟩
  exact ⟨hs_swap.prod_symm,
    ((Equiv.prodComm J I).tsum_eq fun p : I × J ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2).symm.trans
      hs_swap.tsum_prod⟩

private lemma exists_single_tsum_of_extended {J : Type*} [Nonempty J] (w : H) :
    ∃ s : lp (fun _ : J ↦ H) 2, ‖s‖ = ‖w‖ ∧ ∀ u : I → H,
      Summable (fun p : I × J ↦ ‖⟪u p.1, s p.2⟫_𝕜‖ ^ 2) →
      Summable (fun i : I ↦ ‖⟪u i, w⟫_𝕜‖ ^ 2) ∧
        (∑' p : I × J, ‖⟪u p.1, s p.2⟫_𝕜‖ ^ 2) = ∑' i : I, ‖⟪u i, w⟫_𝕜‖ ^ 2 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›; refine ⟨lp.single (E := fun _ : J ↦ H) 2 j₀ w,
    lp.norm_single (E := fun _ : J ↦ H) (by norm_num : (0 : ℝ≥0∞) < 2) j₀ w, fun u hs ↦ ?_⟩
  refine ⟨by simpa using hs.prod_symm.prod_factor j₀, ?_⟩
  calc (∑' p : I × J, ‖⟪u p.1, lp.single (E := fun _ : J ↦ H) 2 j₀ w p.2⟫_𝕜‖ ^ 2)
      = ∑' q : J × I, ‖⟪u q.2, lp.single (E := fun _ : J ↦ H) 2 j₀ w q.1⟫_𝕜‖ ^ 2 :=
        ((Equiv.prodComm J I).tsum_eq _).symm
    _ = ∑' j : J, ∑' i : I, ‖⟪u i, lp.single (E := fun _ : J ↦ H) 2 j₀ w j⟫_𝕜‖ ^ 2 :=
        hs.prod_symm.tsum_prod
    _ = ∑' i : I, ‖⟪u i, w⟫_𝕜‖ ^ 2 := by
        rw [tsum_eq_single j₀ fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]; simp

/-- Every `B`-Bessel family is a `J`-extended `B`-Bessel family for any index type `J`. -/
theorem IsBesselFamily.isExtendedBesselWithBound {u : I → H} {B : ℝ}
    (hu : IsBesselFamily 𝕜 u B) (J : Type*) : IsExtendedBesselWithBound 𝕜 u J B := by
  refine ⟨hu.nonneg, fun v ↦ ?_⟩
  obtain ⟨hs, htsum⟩ := summable_and_tsum_extended_of_isBesselFamily hu v
  refine ⟨hs, ?_⟩
  calc (∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) = ∑' j : J, ∑' i : I, ‖⟪u i, v j⟫_𝕜‖ ^ 2 := htsum
    _ ≤ ∑' j : J, B * ‖v j‖ ^ 2 :=
        ((summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mp hs.prod_symm).2.tsum_le_tsum
          (fun j ↦ hu.tsum_le (v j)) ((memℓp_two_iff.mp (lp.memℓp v)).mul_left B)
    _ = B * ‖v‖ ^ 2 := by rw [tsum_mul_left, lp_norm_sq]

/-- Equivalence between `B`-Bessel families in `H` and `J`-extended `B`-Bessel families on
`ℓ²(J; H)` for any nonempty index type `J`. -/
theorem isBesselFamily_iff_isExtendedBesselWithBound {u : I → H} {J : Type*} [Nonempty J]
    {B : ℝ} : IsBesselFamily 𝕜 u B ↔ IsExtendedBesselWithBound 𝕜 u J B := by
  refine ⟨fun hu ↦ hu.isExtendedBesselWithBound J, fun ⟨hB, hv⟩ ↦ ?_⟩
  rw [isBesselFamily_iff]; refine ⟨hB, fun w ↦ ?_⟩
  obtain ⟨s, hnorm, htest⟩ := exists_single_tsum_of_extended (𝕜 := 𝕜) (I := I) (J := J) w
  obtain ⟨hsp, hle⟩ := hv s; obtain ⟨hsw, htsum⟩ := htest u hsp
  exact ⟨hsw, by simpa only [htsum, hnorm] using hle⟩

/-- Every `(A, B)`-Hilbert frame is a `J`-extended `(A, B)`-Hilbert frame for any index type `J`. -/
theorem IsHilbertFrame.isExtendedHilbertFrame {u : I → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 u A B) (J : Type*) : IsExtendedHilbertFrame 𝕜 u J A B := by
  have hb := hf.isBesselFamily.isExtendedBesselWithBound J
  obtain ⟨hA, hAB, hfw⟩ := isHilbertFrame_iff.mp hf
  refine ⟨hA, hAB, fun v ↦ ⟨(hb.2 v).1, ?_, (hb.2 v).2⟩⟩
  obtain ⟨hs, htsum⟩ := summable_and_tsum_extended_of_isBesselFamily hf.isBesselFamily v
  calc A * ‖v‖ ^ 2 = ∑' j : J, A * ‖v j‖ ^ 2 := by rw [lp_norm_sq, tsum_mul_left]
    _ ≤ ∑' j : J, ∑' i : I, ‖⟪u i, v j⟫_𝕜‖ ^ 2 :=
        ((memℓp_two_iff.mp (lp.memℓp v)).mul_left A).tsum_le_tsum (fun j ↦ (hfw (v j)).2.1)
          ((summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mp hs.prod_symm).2
    _ = ∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 := htsum.symm

/-- Equivalence between `(A, B)`-Hilbert frames in `H` and `J`-extended `(A, B)`-Hilbert frames on
`ℓ²(J; H)` for any nonempty index type `J`. -/
theorem isHilbertFrame_iff_isExtendedHilbertFrame {u : I → H} {J : Type*} [Nonempty J]
    {A B : ℝ} : IsHilbertFrame 𝕜 u A B ↔ IsExtendedHilbertFrame 𝕜 u J A B := by
  refine ⟨fun hf ↦ hf.isExtendedHilbertFrame J, fun ⟨hA, hAB, hv⟩ ↦ ?_⟩
  rw [isHilbertFrame_iff]; refine ⟨hA, hAB, fun w ↦ ?_⟩
  obtain ⟨s, hnorm, htest⟩ := exists_single_tsum_of_extended (𝕜 := 𝕜) (I := I) (J := J) w
  obtain ⟨hsp, hlow, hup⟩ := hv s; obtain ⟨hsw, htsum⟩ := htest u hsp
  exact ⟨hsw, by simpa only [htsum, hnorm] using hlow, by simpa only [htsum, hnorm] using hup⟩

/-- Equivalence of classical `I`-frames and `J`-extended `I`-frames across one or every nonempty
index type `J : Type w`. -/
theorem isHilbertFrame_tfae_extended.{w} (u : I → H) :
    List.TFAE
      [∃ A B, IsHilbertFrame 𝕜 u A B,
       ∃ A B, ∀ (J : Type w) [Nonempty J], IsExtendedHilbertFrame 𝕜 u J A B,
       ∀ (J : Type w) [Nonempty J], ∃ A B, IsExtendedHilbertFrame 𝕜 u J A B,
       ∃ (J : Type w), Nonempty J ∧ ∃ A B, IsExtendedHilbertFrame 𝕜 u J A B] := by
  tfae_have 1 → 2
  | ⟨A, B, hf⟩ => ⟨A, B, fun J _ ↦ hf.isExtendedHilbertFrame J⟩
  tfae_have 2 → 3
  | ⟨A, B, h⟩, J, hJ => ⟨A, B, @h J hJ⟩
  tfae_have 3 → 4
  | h => ⟨PUnit.{w + 1}, inferInstance, @h PUnit.{w + 1} inferInstance⟩
  tfae_have 4 → 1
  | ⟨J, hJ, A, B, hf⟩ =>
    ⟨A, B, (@isHilbertFrame_iff_isExtendedHilbertFrame _ _ _ _ _ _ u J hJ A B).mpr hf⟩
  tfae_finish

end ExtendedDiscreteDefs

section ExtendedDiscreteOperators
variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {u : I → H} {A B : ℝ}
/-- Bounded linear `J`-extended analysis operator `T_u^J : ℓ²(J; H) →L[𝕜] ℓ²(I × J; 𝕜)`. -/
def IsBesselFamily.extendedAnalysisCLM (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    lp (fun _ : J ↦ H) 2 →L[𝕜] lp (fun _ : I × J ↦ 𝕜) 2 :=
  ((lpProdEquiv 𝕜 𝕜 I J :
    lp (fun _ : J ↦ lp (fun _ : I ↦ 𝕜) 2) 2 →L[𝕜] lp (fun _ : I × J ↦ 𝕜) 2)).comp
    (lp.ampliation J 2 hu.analysisCLM)

theorem IsBesselFamily.extendedAnalysisCLM_def (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    hu.extendedAnalysisCLM J = ((lpProdEquiv 𝕜 𝕜 I J :
      lp (fun _ : J ↦ lp (fun _ : I ↦ 𝕜) 2) 2 →L[𝕜] lp (fun _ : I × J ↦ 𝕜) 2)).comp
      (lp.ampliation J 2 hu.analysisCLM) := by rfl

@[simp, grind =]
theorem IsBesselFamily.extendedAnalysisCLM_apply (hu : IsBesselFamily 𝕜 u B) (J : Type*)
    (v : lp (fun _ : J ↦ H) 2) (p : I × J) : hu.extendedAnalysisCLM J v p = ⟪u p.1, v p.2⟫_𝕜 := by
  simp [IsBesselFamily.extendedAnalysisCLM_def]

/-- Squared `ℓ²(I × J)` norm identity `‖T_u^J v‖ ^ 2 = ∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2`. -/
theorem IsBesselFamily.norm_extendedAnalysisCLM_apply_sq (hu : IsBesselFamily 𝕜 u B) (J : Type*)
    (v : lp (fun _ : J ↦ H) 2) :
    ‖hu.extendedAnalysisCLM J v‖ ^ 2 = ∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 := by
  rw [lp_norm_sq]; simp_rw [hu.extendedAnalysisCLM_apply]

/-- Operator norm bound `‖T_u^J‖ ≤ √B`. -/
theorem IsBesselFamily.norm_extendedAnalysisCLM_le (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    ‖hu.extendedAnalysisCLM J‖ ≤ √B :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun v ↦ by
    rw [IsBesselFamily.extendedAnalysisCLM_def, ContinuousLinearMap.comp_apply]
    calc ‖((lpProdEquiv 𝕜 𝕜 I J :
          lp (fun _ : J ↦ lp (fun _ : I ↦ 𝕜) 2) 2 →L[𝕜] lp (fun _ : I × J ↦ 𝕜) 2))
          (lp.ampliation J 2 hu.analysisCLM v)‖
        = ‖lp.ampliation J 2 hu.analysisCLM v‖ := (lpProdEquiv 𝕜 𝕜 I J).norm_map _
      _ ≤ ‖lp.ampliation J 2 hu.analysisCLM‖ * ‖v‖ := (lp.ampliation J 2 hu.analysisCLM).le_opNorm v
      _ ≤ ‖hu.analysisCLM‖ * ‖v‖ := mul_le_mul_of_nonneg_right (lp.norm_ampliation_le _)
          (norm_nonneg v)
      _ ≤ √B * ‖v‖ := mul_le_mul_of_nonneg_right hu.norm_analysisCLM_le (norm_nonneg v)

/-- Antilipschitz lower bound of `T_u^J` for an `(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.antilipschitz_extendedAnalysisCLM (hf : IsHilbertFrame 𝕜 u A B)
    (J : Type*) : AntilipschitzWith (⟨√A, Real.sqrt_nonneg A⟩ : ℝ≥0)⁻¹
      (hf.isBesselFamily.extendedAnalysisCLM J) := by
  obtain ⟨hA, _, _⟩ := isHilbertFrame_iff.mp hf; let cA : ℝ≥0 := ⟨√A, Real.sqrt_nonneg A⟩
  refine (hf.isBesselFamily.extendedAnalysisCLM J).antilipschitz_of_bound (K := cA⁻¹) fun v ↦ ?_
  rw [NNReal.coe_inv]; refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mpr ?_
  rw [← Real.sqrt_sq (norm_nonneg (hf.isBesselFamily.extendedAnalysisCLM J v)),
    ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hA.le,
    hf.isBesselFamily.norm_extendedAnalysisCLM_apply_sq]
  exact Real.sqrt_le_sqrt ((hf.isExtendedHilbertFrame J).2.2 v).2.1

/-- Injectivity of the `J`-extended analysis operator for an `(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.injective_extendedAnalysisCLM (hf : IsHilbertFrame 𝕜 u A B) (J : Type*) :
    Function.Injective (hf.isBesselFamily.extendedAnalysisCLM J) :=
  (hf.antilipschitz_extendedAnalysisCLM J).injective

variable [CompleteSpace H]

/-- Bounded linear `J`-extended synthesis operator `(T_u^J)^* : ℓ²(I × J; 𝕜) →L[𝕜] ℓ²(J; H)`. -/
def IsBesselFamily.extendedSynthesisCLM (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    lp (fun _ : I × J ↦ 𝕜) 2 →L[𝕜] lp (fun _ : J ↦ H) 2 := (hu.extendedAnalysisCLM J).adjoint

theorem IsBesselFamily.extendedSynthesisCLM_def (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    hu.extendedSynthesisCLM J = (hu.extendedAnalysisCLM J).adjoint := by rfl

theorem IsBesselFamily.inner_extendedSynthesisCLM_left (hu : IsBesselFamily 𝕜 u B) (J : Type*)
    (c : lp (fun _ : I × J ↦ 𝕜) 2) (v : lp (fun _ : J ↦ H) 2) :
    ⟪hu.extendedSynthesisCLM J c, v⟫_𝕜 = ⟪c, hu.extendedAnalysisCLM J v⟫_𝕜 :=
  (hu.extendedAnalysisCLM J).adjoint_inner_left v c

@[simp]
theorem IsBesselFamily.adjoint_extendedSynthesisCLM (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    (hu.extendedSynthesisCLM J).adjoint = hu.extendedAnalysisCLM J :=
  (hu.extendedAnalysisCLM J).adjoint_adjoint

/-- Operator norm bound `‖(T_u^J)^*‖ ≤ √B`. -/
theorem IsBesselFamily.norm_extendedSynthesisCLM_le (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    ‖hu.extendedSynthesisCLM J‖ ≤ √B := by
  rw [hu.extendedSynthesisCLM_def, LinearIsometryEquiv.norm_map]
  exact hu.norm_extendedAnalysisCLM_le J

/-- Block-diagonal factorization `(T_u^J)^* = (⊕_{j : J} T_u^*) ∘ (lpProdEquiv)⁻¹`. -/
theorem IsBesselFamily.extendedSynthesisCLM_eq_ampliation_comp (hu : IsBesselFamily 𝕜 u B)
    (J : Type*) : hu.extendedSynthesisCLM J = (lp.ampliation J 2 hu.synthesisCLM).comp
      ((lpProdEquiv 𝕜 𝕜 I J).symm :
        lp (fun _ : I × J ↦ 𝕜) 2 →L[𝕜] lp (fun _ : J ↦ lp (fun _ : I ↦ 𝕜) 2) 2) := by
  rw [hu.extendedSynthesisCLM_def, hu.extendedAnalysisCLM_def, ContinuousLinearMap.adjoint_comp,
    lp.adjoint_ampliation, ← hu.synthesisCLM_def, LinearIsometryEquiv.adjoint_eq_symm]

@[simp, grind =]
theorem IsBesselFamily.extendedSynthesisCLM_apply_apply (hu : IsBesselFamily 𝕜 u B) (J : Type*)
    (c : lp (fun _ : I × J ↦ 𝕜) 2) (j : J) :
    hu.extendedSynthesisCLM J c j = hu.synthesisCLM ((lpProdEquiv 𝕜 𝕜 I J).symm c j) := by
  rw [hu.extendedSynthesisCLM_eq_ampliation_comp, ContinuousLinearMap.comp_apply,
    lp.ampliation_apply_apply]; rfl

/-- Unconditional slice convergence `∑' i : I, c (i, j) • u i = ((T_u^J)^* c) j` in `H`. -/
theorem IsBesselFamily.hasSum_extendedSynthesisCLM (hu : IsBesselFamily 𝕜 u B) (J : Type*)
    (c : lp (fun _ : I × J ↦ 𝕜) 2) (j : J) :
    HasSum (fun i : I ↦ c (i, j) • u i) (hu.extendedSynthesisCLM J c j) := by
  rw [hu.extendedSynthesisCLM_apply_apply]
  simpa using hu.hasSum_synthesisCLM ((lpProdEquiv 𝕜 𝕜 I J).symm c j)

/-- Bounded linear `J`-extended frame operator `S_u^J := (T_u^J)^* ∘ T_u^J` on `ℓ²(J; H)`. -/
def IsBesselFamily.extendedFrameCLM (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    lp (fun _ : J ↦ H) 2 →L[𝕜] lp (fun _ : J ↦ H) 2 :=
  (hu.extendedSynthesisCLM J).comp (hu.extendedAnalysisCLM J)

theorem IsBesselFamily.extendedFrameCLM_def (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    hu.extendedFrameCLM J = (hu.extendedSynthesisCLM J).comp (hu.extendedAnalysisCLM J) := by rfl

/-- Block-diagonal ampliation identity `S_u^J = ⊕_{j : J} S_u`. -/
theorem IsBesselFamily.extendedFrameCLM_eq_ampliation (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    hu.extendedFrameCLM J = lp.ampliation J 2 hu.frameCLM := by
  ext v j; rw [hu.extendedFrameCLM_def, ContinuousLinearMap.comp_apply,
    hu.extendedSynthesisCLM_apply_apply, lp.ampliation_apply_apply, hu.frameCLM_apply]
  congr 1; ext i; simp

@[simp, grind =]
theorem IsBesselFamily.extendedFrameCLM_apply_apply (hu : IsBesselFamily 𝕜 u B) (J : Type*)
    (v : lp (fun _ : J ↦ H) 2) (j : J) : hu.extendedFrameCLM J v j = hu.frameCLM (v j) := by
  rw [hu.extendedFrameCLM_eq_ampliation, lp.ampliation_apply_apply]

/-- Self-adjointness of `S_u^J`. -/
theorem IsBesselFamily.isSelfAdjoint_extendedFrameCLM (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    IsSelfAdjoint (hu.extendedFrameCLM J) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (hu.extendedAnalysisCLM J)).isSelfAdjoint

/-- Positivity of `S_u^J`. -/
theorem IsBesselFamily.isPositive_extendedFrameCLM (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    ContinuousLinearMap.IsPositive (hu.extendedFrameCLM J) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (hu.extendedAnalysisCLM J)

/-- Operator norm bound `‖S_u^J‖ ≤ B`. -/
theorem IsBesselFamily.norm_extendedFrameCLM_le (hu : IsBesselFamily 𝕜 u B) (J : Type*) :
    ‖hu.extendedFrameCLM J‖ ≤ B := by
  rw [hu.extendedFrameCLM_eq_ampliation]; exact (lp.norm_ampliation_le _).trans hu.norm_frameCLM_le

/-- Real quadratic form `RCLike.re ⟪S_u^J v, v⟫_𝕜 = ∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2`. -/
theorem IsBesselFamily.re_inner_extendedFrameCLM_self (hu : IsBesselFamily 𝕜 u B) (J : Type*)
    (v : lp (fun _ : J ↦ H) 2) :
    RCLike.re ⟪hu.extendedFrameCLM J v, v⟫_𝕜 = ∑' p : I × J, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 := by
  rw [hu.extendedFrameCLM_def, hu.extendedSynthesisCLM_def,
    ← (hu.extendedAnalysisCLM J).apply_norm_sq_eq_inner_adjoint_left v,
    hu.norm_extendedAnalysisCLM_apply_sq]

/-- Closed range of `T_u^J` for an `(A, B)`-Hilbert frame in a complete Hilbert space `H`. -/
theorem IsHilbertFrame.isClosed_range_extendedAnalysisCLM (hf : IsHilbertFrame 𝕜 u A B)
    (J : Type*) : IsClosed (Set.range (hf.isBesselFamily.extendedAnalysisCLM J)) :=
  (hf.antilipschitz_extendedAnalysisCLM J).isClosed_range
    (hf.isBesselFamily.extendedAnalysisCLM J).uniformContinuous

/-- Quadratic bounds `A * ‖v‖ ^ 2 ≤ RCLike.re ⟪S_u^J v, v⟫_𝕜 ≤ B * ‖v‖ ^ 2` for an
`(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.re_inner_extendedFrameCLM_self_bounds (hf : IsHilbertFrame 𝕜 u A B)
    (J : Type*) (v : lp (fun _ : J ↦ H) 2) :
    A * ‖v‖ ^ 2 ≤ RCLike.re ⟪hf.isBesselFamily.extendedFrameCLM J v, v⟫_𝕜 ∧
      RCLike.re ⟪hf.isBesselFamily.extendedFrameCLM J v, v⟫_𝕜 ≤ B * ‖v‖ ^ 2 := by
  rw [hf.isBesselFamily.re_inner_extendedFrameCLM_self]
  exact ((hf.isExtendedHilbertFrame J).2.2 v).2

/-- Topological linear isomorphism `ℓ²(J; H) ≃L[𝕜] ℓ²(J; H)` induced by `S_u^J`. -/
def IsHilbertFrame.extendedFrameEquiv (hf : IsHilbertFrame 𝕜 u A B) (J : Type*) :
    lp (fun _ : J ↦ H) 2 ≃L[𝕜] lp (fun _ : J ↦ H) 2 :=
  coerciveGramEquiv (hf.isBesselFamily.extendedAnalysisCLM J) (isHilbertFrame_iff.mp hf).1 fun v ↦
    by rw [hf.isBesselFamily.norm_extendedAnalysisCLM_apply_sq]
       exact ((hf.isExtendedHilbertFrame J).2.2 v).2.1

@[simp] theorem IsHilbertFrame.coe_extendedFrameEquiv (hf : IsHilbertFrame 𝕜 u A B) (J : Type*) :
    (hf.extendedFrameEquiv J : lp (fun _ : J ↦ H) 2 →L[𝕜] lp (fun _ : J ↦ H) 2) =
      hf.isBesselFamily.extendedFrameCLM J := by ext v j; rfl

@[simp] theorem IsHilbertFrame.extendedFrameEquiv_apply (hf : IsHilbertFrame 𝕜 u A B) (J : Type*)
    (v : lp (fun _ : J ↦ H) 2) :
    hf.extendedFrameEquiv J v = hf.isBesselFamily.extendedFrameCLM J v := by rfl

/-- Block-diagonal inverse identity `(S_u^J)⁻¹ = ⊕_{j : J} S_u⁻¹`. -/
theorem IsHilbertFrame.extendedFrameEquiv_symm_eq_ampliation (hf : IsHilbertFrame 𝕜 u A B)
    (J : Type*) :
    ((hf.extendedFrameEquiv J).symm : lp (fun _ : J ↦ H) 2 →L[𝕜] lp (fun _ : J ↦ H) 2) =
      lp.ampliation J 2 (hf.frameEquiv.symm : H →L[𝕜] H) := by
  ext v j
  have h1 : hf.extendedFrameEquiv J (lp.ampliation J 2 (hf.frameEquiv.symm : H →L[𝕜] H) v) = v := by
    ext k; simp [IsHilbertFrame.extendedFrameEquiv_apply]
  exact congrArg (fun w : lp (fun _ : J ↦ H) 2 ↦ w j)
    ((hf.extendedFrameEquiv J).symm_apply_eq.mpr h1.symm)

/-- Surjectivity of `(T_u^J)^*` for an `(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.surjective_extendedSynthesisCLM (hf : IsHilbertFrame 𝕜 u A B) (J : Type*) :
    Function.Surjective (hf.isBesselFamily.extendedSynthesisCLM J) :=
  fun v ↦ ⟨hf.isBesselFamily.extendedAnalysisCLM J ((hf.extendedFrameEquiv J).symm v),
    (hf.extendedFrameEquiv J).apply_symm_apply v⟩

end ExtendedDiscreteOperators

/-! ### Part B: Continuous `(Y, ν)`-extended frames and direct-integral operators -/

section ContinuousExtendedMeasurability

variable {𝕜 H X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] [MeasurableSpace Y]

private lemma measurable_inner_simpleFunc {u : X → H}
    (hmeas : ∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) (s : SimpleFunc Y H) :
    Measurable fun p : X × Y ↦ ⟪u p.1, s p.2⟫_𝕜 := by
  induction s using SimpleFunc.induction with
  | @const w E hE =>
    have heq : (fun p : X × Y ↦ ⟪u p.1,
        (SimpleFunc.piecewise E hE (SimpleFunc.const Y w) (SimpleFunc.const Y 0)) p.2⟫_𝕜) =
        (Set.univ ×ˢ E).indicator (fun p : X × Y ↦ ⟪u p.1, w⟫_𝕜) := by
      ext ⟨x, y⟩; by_cases hy : y ∈ E <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, hy]
    rw [heq]; exact ((hmeas w).comp measurable_fst).indicator (MeasurableSet.univ.prod hE)
  | @add f g _ hf hg =>
    convert hf.add hg using 1; ext ⟨x, y⟩; simp [inner_add_right]

/-- Joint `(μ.prod ν)`-almost-everywhere strong measurability of `(x, y) ↦ ⟪u x, v y⟫_𝕜` for a
weakly measurable family `u : X → H` and `v : Lp H 2 ν`, proved via simple-function approximation
without any separability assumption on `H`. -/
theorem aestronglyMeasurable_inner_lp_prod {μ : Measure X} {ν : Measure Y}
    {u : X → H} (hmeas : ∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) (v : Lp H 2 ν) :
    AEStronglyMeasurable (fun p : X × Y ↦ ⟪u p.1, v p.2⟫_𝕜) (μ.prod ν) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let g := (Lp.aestronglyMeasurable v).mk v
  have hg : StronglyMeasurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk
  have hm_g : Measurable fun p : X × Y ↦ ⟪u p.1, g p.2⟫_𝕜 :=
    measurable_of_tendsto_metrizable (fun n ↦ measurable_inner_simpleFunc hmeas (hg.approx n))
      (tendsto_pi_nhds.mpr fun p ↦
        ((continuous_const.inner continuous_id).tendsto (g p.2)).comp (hg.tendsto_approx p.2))
  refine hm_g.stronglyMeasurable.aestronglyMeasurable.congr ?_
  have hae_snd : ∀ᵐ p : X × Y ∂(μ.prod ν), g p.2 = v p.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.aestronglyMeasurable v).ae_eq_mk.symm
  filter_upwards [hae_snd] with p hp; rw [hp]

/-- Every nonzero σ-finite measure admits a measurable set of strictly positive finite measure. -/
theorem exists_measurableSet_zero_lt_measure_lt_top {ν : Measure Y} [SigmaFinite ν]
    (hν : ν ≠ 0) : ∃ D : Set Y, MeasurableSet D ∧ 0 < ν D ∧ ν D < ⊤ := by
  have huniv : ν (⋃ n, spanningSets ν n) ≠ 0 := by
    rw [iUnion_spanningSets]; exact Measure.measure_univ_ne_zero.mpr hν
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null huniv
  exact ⟨spanningSets ν n, measurableSet_spanningSets ν n, hn, measure_spanningSets_lt_top ν n⟩

end ContinuousExtendedMeasurability

section ContinuousExtendedDefs
variable {𝕜 H X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] [MeasurableSpace Y]
variable (𝕜) in
/-- A family `u : X → H` is a `(Y, ν)`-extended continuous `B`-Bessel family with respect to `μ`
if `0 ≤ B`, `u` is weakly measurable, and for every `v : Lp H 2 ν`, `‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2` is
`(μ.prod ν)`-integrable with integral at most `B * ∫ y, ‖v y‖ ^ 2 ∂ν`. -/
def IsLpExtendedBesselWithBound (u : X → H) (μ : Measure X) (ν : Measure Y) (B : ℝ) : Prop :=
  0 ≤ B ∧ (∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) ∧
    ∀ v : Lp H 2 ν, Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) ∧
      (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ≤ B * ∫ y, ‖v y‖ ^ 2 ∂ν

variable (𝕜) in
theorem isLpExtendedBesselWithBound_def (u : X → H) (μ : Measure X) (ν : Measure Y) (B : ℝ) :
    IsLpExtendedBesselWithBound 𝕜 u μ ν B = (0 ≤ B ∧ (∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) ∧
      ∀ v : Lp H 2 ν, Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) ∧
        (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ≤ B * ∫ y, ‖v y‖ ^ 2 ∂ν) := by rfl

theorem isLpExtendedBesselWithBound_iff
    {u : X → H} {μ : Measure X} {ν : Measure Y} {B : ℝ} :
    IsLpExtendedBesselWithBound 𝕜 u μ ν B ↔ 0 ≤ B ∧ (∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) ∧
      ∀ v : Lp H 2 ν, Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) ∧
        (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ≤ B * ∫ y, ‖v y‖ ^ 2 ∂ν := by rfl

variable (𝕜) in
/-- A family `u : X → H` is a `(Y, ν)`-extended continuous `(A, B)`-frame with respect to `μ`
if `0 < A ≤ B`, `u` is weakly measurable, and for every `v : Lp H 2 ν`, `‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2`
is `(μ.prod ν)`-integrable with integral in `[A * ∫ y, ‖v y‖ ^ 2 ∂ν, B * ∫ y, ‖v y‖ ^ 2 ∂ν]`. -/
def IsLpExtendedContinuousFrame (u : X → H) (μ : Measure X) (ν : Measure Y) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ (∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) ∧
    ∀ v : Lp H 2 ν, Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) ∧
      A * (∫ y, ‖v y‖ ^ 2 ∂ν) ≤ (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ∧
        (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ≤ B * ∫ y, ‖v y‖ ^ 2 ∂ν

variable (𝕜) in
theorem isLpExtendedContinuousFrame_def (u : X → H) (μ : Measure X) (ν : Measure Y) (A B : ℝ) :
    IsLpExtendedContinuousFrame 𝕜 u μ ν A B = (0 < A ∧ A ≤ B ∧
      (∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) ∧ ∀ v : Lp H 2 ν,
        Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) ∧ A * (∫ y, ‖v y‖ ^ 2 ∂ν) ≤
          (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ∧
            (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ≤ B * ∫ y, ‖v y‖ ^ 2 ∂ν) := by rfl

theorem isLpExtendedContinuousFrame_iff
    {u : X → H} {μ : Measure X} {ν : Measure Y} {A B : ℝ} :
    IsLpExtendedContinuousFrame 𝕜 u μ ν A B ↔ 0 < A ∧ A ≤ B ∧
      (∀ w : H, Measurable fun x ↦ ⟪u x, w⟫_𝕜) ∧ ∀ v : Lp H 2 ν,
        Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) ∧ A * (∫ y, ‖v y‖ ^ 2 ∂ν) ≤
          (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ∧
            (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) ≤ B * ∫ y, ‖v y‖ ^ 2 ∂ν := by rfl

/-- Every `(Y, ν)`-extended continuous `(A, B)`-frame is a `(Y, ν)`-extended continuous
`B`-Bessel family. -/
theorem IsLpExtendedContinuousFrame.isLpExtendedBesselWithBound {u : X → H} {μ : Measure X}
    {ν : Measure Y} {A B : ℝ} (hf : IsLpExtendedContinuousFrame 𝕜 u μ ν A B) :
    IsLpExtendedBesselWithBound 𝕜 u μ ν B :=
  ⟨(hf.1.trans_le hf.2.1).le, hf.2.2.1, fun v ↦ ⟨(hf.2.2.2 v).1, (hf.2.2.2 v).2.2⟩⟩

end ContinuousExtendedDefs

end InnerProductSpace

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section ContinuousExtendedEquivalence

variable {𝕜 H X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SigmaFinite μ]

private lemma integrable_and_integral_prod_of_isMeasurableContinuousBesselWithBound {ν : Measure Y}
    [SigmaFinite ν] {u : X → H} {B : ℝ} (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (v : Lp H 2 ν) : Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) ∧
      (∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) =
        ∫ y, (∫ x, ‖⟪u x, v y⟫_𝕜‖ ^ 2 ∂μ) ∂ν := by
  have haesm : AEStronglyMeasurable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) :=
    (aestronglyMeasurable_inner_lp_prod (μ := μ) hu.measurable v).norm.pow 2
  have hv_int : Integrable (fun y ↦ ‖v y‖ ^ 2) ν := (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hint_outer : Integrable (fun y ↦ ∫ x, ‖⟪u x, v y⟫_𝕜‖ ^ 2 ∂μ) ν := by
    refine Integrable.mono' (hv_int.const_mul B) haesm.prod_swap.integral_prod_right'
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hu.integral_le (v y)
  have hint : Integrable (fun p : X × Y ↦ ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2) (μ.prod ν) := by
    rw [integrable_prod_iff' haesm]
    exact ⟨Eventually.of_forall fun y ↦ hu.integrable (v y),
      by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hint_outer⟩
  exact ⟨hint, integral_prod_symm _ hint⟩

/-- Every continuous `B`-Bessel family on `(X, μ)` extends to a `(Y, ν)`-extended continuous
`B`-Bessel family on `Lp H 2 ν` for any σ-finite `μ, ν`. -/
theorem IsMeasurableContinuousBesselWithBound.isLpExtendedBesselWithBound {u : X → H} {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    IsLpExtendedBesselWithBound 𝕜 u μ ν B := by
  refine ⟨hu.nonneg, hu.measurable, fun v ↦ ?_⟩
  obtain ⟨hint, heq⟩ := integrable_and_integral_prod_of_isMeasurableContinuousBesselWithBound hu v
  refine ⟨hint, ?_⟩; rw [heq, ← integral_const_mul]
  exact integral_mono hint.integral_prod_right
    (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul B) fun y ↦ hu.integral_le (v y)

/-- Every continuous `(A, B)`-frame on `(X, μ)` extends to a `(Y, ν)`-extended continuous
`(A, B)`-frame on `Lp H 2 ν` for any σ-finite `μ, ν`. -/
theorem IsMeasurableContinuousFrameWithBounds.isLpExtendedContinuousFrame {u : X → H} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] :
    IsLpExtendedContinuousFrame 𝕜 u μ ν A B := by
  have hb := hf.isMeasurableContinuousBesselWithBound.isLpExtendedBesselWithBound ν
  refine ⟨hf.lower_pos, hf.le, hf.measurable, fun v ↦ ⟨(hb.2.2 v).1, ?_, (hb.2.2 v).2⟩⟩
  obtain ⟨hint, heq⟩ :=
    integrable_and_integral_prod_of_isMeasurableContinuousBesselWithBound
      hf.isMeasurableContinuousBesselWithBound v
  rw [heq, ← integral_const_mul]
  exact integral_mono (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul A)
    hint.integral_prod_right fun y ↦ hf.lower_le (v y)

end ContinuousExtendedEquivalence

end PaperLib.InnerProductSpace

namespace InnerProductSpace

open PaperLib.InnerProductSpace

section ContinuousExtendedEquivalence

variable {𝕜 H X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SigmaFinite μ]

private lemma exists_test_indicator_of_ne_zero {ν : Measure Y} [SigmaFinite ν] (hν : ν ≠ 0)
    (w : H) : ∃ v₀ : Lp H 2 ν, (∫ y, ‖v₀ y‖ ^ 2 ∂ν = ‖w‖ ^ 2) ∧ ∀ u : X → H,
      Integrable (fun p : X × Y ↦ ‖⟪u p.1, v₀ p.2⟫_𝕜‖ ^ 2) (μ.prod ν) →
      Integrable (fun x ↦ ‖⟪u x, w⟫_𝕜‖ ^ 2) μ ∧
        (∫ p : X × Y, ‖⟪u p.1, v₀ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) = ∫ x, ‖⟪u x, w⟫_𝕜‖ ^ 2 ∂μ := by
  obtain ⟨D, hD, hD_pos, hD_top⟩ := exists_measurableSet_zero_lt_measure_lt_top hν
  have hreal_pos : 0 < ν.real D := ENNReal.toReal_pos hD_pos.ne' hD_top.ne
  set c : ℝ := (ν.real D)⁻¹ ^ (1 / 2 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hreal_pos) _
  have hc_sq : c ^ 2 * ν.real D = 1 := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul (inv_nonneg.mpr hreal_pos.le)]
    norm_num [inv_mul_cancel₀ hreal_pos.ne']
  let v₀ : Lp H 2 ν := indicatorConstLp 2 hD hD_top.ne ((c : 𝕜) • w)
  refine ⟨v₀, ?_, fun u hint ↦ ?_⟩
  · rw [Lp.integral_norm_sq_eq_norm_sq, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos]
    calc (c * ‖w‖ * ν.real D ^ (1 / 2 : ℝ)) ^ 2 = (c ^ 2 * ν.real D) * ‖w‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (ν.real D ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul hreal_pos.le]; norm_num; ring
      _ = ‖w‖ ^ 2 := by rw [hc_sq, one_mul]
  · have hae_snd : ∀ᵐ p : X × Y ∂(μ.prod ν), v₀ p.2 = D.indicator (fun _ ↦ (c : 𝕜) • w) p.2 :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp indicatorConstLp_coeFn
    have hae_prod : (fun p : X × Y ↦ ‖⟪u p.1, v₀ p.2⟫_𝕜‖ ^ 2) =ᵐ[μ.prod ν]
        fun p : X × Y ↦ (‖⟪u p.1, w⟫_𝕜‖ ^ 2) * (D.indicator (fun _ ↦ c ^ 2) p.2) := by
      filter_upwards [hae_snd] with ⟨x, y⟩ hy; change v₀ y = _ at hy; rw [hy]
      by_cases hyD : y ∈ D
      · simp only [Set.indicator_of_mem hyD, inner_smul_right, norm_mul, RCLike.norm_ofReal,
          mul_pow, sq_abs]; ring
      · simp [Set.indicator_of_notMem hyD]
    have hint_prod : Integrable (fun p : X × Y ↦
        (‖⟪u p.1, w⟫_𝕜‖ ^ 2) * (D.indicator (fun _ ↦ c ^ 2) p.2)) (μ.prod ν) := hint.congr hae_prod
    have hslice := hint_prod.prod_left_ae
    obtain ⟨y, hyD, hy_int⟩ := ((frequently_ae_iff.mpr hD_pos.ne').and_eventually hslice).exists
    simp only [Set.indicator_of_mem hyD] at hy_int
    refine ⟨by convert hy_int.mul_const ((c ^ 2)⁻¹) using 1; ext x; field_simp [hc_pos.ne'], ?_⟩
    rw [integral_congr_ae hae_prod,
      integral_prod_mul (fun x ↦ ‖⟪u x, w⟫_𝕜‖ ^ 2) (fun y ↦ D.indicator (fun _ ↦ c ^ 2) y),
      integral_indicator_const _ hD, smul_eq_mul, mul_comm (ν.real D), hc_sq, mul_one]

/-- Equivalence between continuous `B`-Bessel families on `(X, μ)` and `(Y, ν)`-extended continuous
`B`-Bessel families on `Lp H 2 ν` for σ-finite `μ, ν` with `ν ≠ 0`. -/
theorem isMeasurableContinuousBesselWithBound_iff_isLpExtendedBesselWithBound {ν : Measure Y}
    [SigmaFinite ν]
    {u : X → H} {B : ℝ} (hν : ν ≠ 0) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B ↔ IsLpExtendedBesselWithBound 𝕜 u μ ν B := by
  refine ⟨fun hu ↦ hu.isLpExtendedBesselWithBound ν, fun ⟨hB, hmeas, hv⟩ ↦ ?_⟩
  rw [isMeasurableContinuousBesselWithBound_iff]; refine ⟨hB, hmeas, fun w ↦ ?_⟩
  obtain ⟨v₀, hv₀_norm, htest⟩ := exists_test_indicator_of_ne_zero (𝕜 := 𝕜) (μ := μ) hν w
  obtain ⟨hint₀, hle₀⟩ := hv v₀; obtain ⟨hint_w, hint_eq⟩ := htest u hint₀
  rw [hv₀_norm, hint_eq] at hle₀; exact ⟨hint_w, hle₀⟩

/-- Equivalence between continuous `(A, B)`-frames on `(X, μ)` and `(Y, ν)`-extended continuous
`(A, B)`-frames on `Lp H 2 ν` for σ-finite `μ, ν` with `ν ≠ 0`. -/
theorem isMeasurableContinuousFrameWithBounds_iff_isLpExtendedContinuousFrame {ν : Measure Y}
    [SigmaFinite ν]
    {u : X → H} {A B : ℝ} (hν : ν ≠ 0) :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B ↔ IsLpExtendedContinuousFrame 𝕜 u μ ν A B := by
  refine ⟨fun hf ↦ hf.isLpExtendedContinuousFrame ν, fun ⟨hA, hAB, hmeas, hv⟩ ↦ ?_⟩
  rw [isMeasurableContinuousFrameWithBounds_iff]; refine ⟨hA, hAB, hmeas, fun w ↦ ?_⟩
  obtain ⟨v₀, hv₀_norm, htest⟩ := exists_test_indicator_of_ne_zero (𝕜 := 𝕜) (μ := μ) hν w
  obtain ⟨hint₀, hlow₀, hup₀⟩ := hv v₀; obtain ⟨hint_w, hint_eq⟩ := htest u hint₀
  rw [hv₀_norm, hint_eq] at hlow₀ hup₀; exact ⟨hint_w, hlow₀, hup₀⟩

end ContinuousExtendedEquivalence

section ContinuousExtendedTFAE

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X]

/-- Equivalence of `(X, μ)`-continuous frames and `(Y, ν)`-extended continuous frames across one or
every nonzero σ-finite measure space `(Y : Type w, ν)` when `μ` is σ-finite. -/
theorem isMeasurableContinuousFrame_tfae_lpExtended.{w} {μ : Measure X} [SigmaFinite μ] (u : X → H)
    :
    List.TFAE
      [IsMeasurableContinuousFrame 𝕜 u μ,
       ∃ A B, ∀ (Y : Type w) [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν],
         ν ≠ 0 → IsLpExtendedContinuousFrame 𝕜 u μ ν A B,
       ∀ (Y : Type w) [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν],
         ν ≠ 0 → ∃ A B, IsLpExtendedContinuousFrame 𝕜 u μ ν A B,
       ∃ (Y : Type w) (_ : MeasurableSpace Y) (ν : Measure Y),
         SigmaFinite ν ∧ ν ≠ 0 ∧ ∃ A B, IsLpExtendedContinuousFrame 𝕜 u μ ν A B] := by
  tfae_have 1 → 2
  | hf => let ⟨A, B, h⟩ := isMeasurableContinuousFrame_iff.mp hf
          ⟨A, B, fun _ _ ν _ _ ↦ h.isLpExtendedContinuousFrame ν⟩
  tfae_have 2 → 3
  | ⟨A, B, h⟩, Y, mY, ν, hsf, hν => ⟨A, B, @h Y mY ν hsf hν⟩
  tfae_have 3 → 4
  | h => let Y₀ : Type w := PUnit.{w + 1}; let mY₀ : MeasurableSpace Y₀ := ⊤
         let ν₀ : @Measure Y₀ mY₀ := @Measure.count Y₀ mY₀
         have hsf₀ : @SigmaFinite Y₀ mY₀ ν₀ := by infer_instance
         have hν₀ : ν₀ ≠ 0 := by rw [← Measure.measure_univ_ne_zero]; simp [ν₀, Y₀]
         ⟨Y₀, mY₀, ν₀, hsf₀, hν₀, @h Y₀ mY₀ ν₀ hsf₀ hν₀⟩
  tfae_have 4 → 1
  | ⟨Y, mY, ν, hsf, hν, A, B, hf⟩ => isMeasurableContinuousFrame_iff.mpr ⟨A, B,
    (@isMeasurableContinuousFrameWithBounds_iff_isLpExtendedContinuousFrame 𝕜 H X Y _ _ _ _ mY μ _ ν
      hsf u A B hν).mpr hf⟩
  tfae_finish

end ContinuousExtendedTFAE

end InnerProductSpace

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section ContinuousExtendedOperators
variable {𝕜 H X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SigmaFinite μ] {u : X → H} {A B : ℝ}
/-- For a continuous `B`-Bessel family `u` on σ-finite `(X, μ)` and `v : Lp H 2 ν` on σ-finite
`(Y, ν)`, `(x, y) ↦ ⟪u x, v y⟫_𝕜` belongs to `L²(μ.prod ν)`. -/
theorem IsMeasurableContinuousBesselWithBound.memLp_prod (hu : IsMeasurableContinuousBesselWithBound
    𝕜 u μ B)
    (ν : Measure Y) [SigmaFinite ν] (v : Lp H 2 ν) :
    MemLp (fun p : X × Y ↦ ⟪u p.1, v p.2⟫_𝕜) 2 (μ.prod ν) :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_inner_lp_prod (μ := μ) hu.measurable v)).mpr
    ((hu.isLpExtendedBesselWithBound ν).2.2 v).1

/-- Bounded linear `(Y, ν)`-extended continuous analysis operator
`T_u^{(Y, ν)} : Lp H 2 ν →L[𝕜] Lp 𝕜 2 (μ.prod ν)`. -/
def IsMeasurableContinuousBesselWithBound.extendedAnalysisCLM (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (ν : Measure Y) [SigmaFinite ν] : Lp H 2 ν →L[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun v := (hu.memLp_prod ν v).toLp (fun p ↦ ⟪u p.1, v p.2⟫_𝕜)
      map_add' v w := Lp.ext <| by
        filter_upwards [(hu.memLp_prod ν (v + w)).coeFn_toLp,
          Lp.coeFn_add ((hu.memLp_prod ν v).toLp _) ((hu.memLp_prod ν w).toLp _),
          (hu.memLp_prod ν v).coeFn_toLp, (hu.memLp_prod ν w).coeFn_toLp,
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add v w)] with p hp hadd h1 h2 hvw
        rw [hp, hadd, Pi.add_apply, h1, h2]
        exact (congrArg (inner 𝕜 (u p.1)) hvw).trans (inner_add_right _ _ _)
      map_smul' c v := Lp.ext <| by
        filter_upwards [(hu.memLp_prod ν (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((hu.memLp_prod ν v).toLp _), (hu.memLp_prod ν v).coeFn_toLp,
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c v)] with p hp hsmul h1 hcv
        rw [RingHom.id_apply, hp, hsmul, Pi.smul_apply, h1, smul_eq_mul]
        exact (congrArg (inner 𝕜 (u p.1)) hcv).trans (inner_smul_right _ _ _) }
    (√B) fun v ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [LinearMap.coe_mk, AddHom.coe_mk, MemLp.norm_toLp_sq, mul_pow, Real.sq_sqrt hu.nonneg,
        ← Lp.integral_norm_sq_eq_norm_sq]
      exact ((hu.isLpExtendedBesselWithBound ν).2.2 v).2

/-- Almost-everywhere evaluation `⇑(hu.extendedAnalysisCLM ν v) =ᵐ[μ.prod ν] (⟪u ·.1, v ·.2⟫)`. -/
theorem IsMeasurableContinuousBesselWithBound.coeFn_extendedAnalysisCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] (v : Lp H 2
    ν)
      :
    ⇑(hu.extendedAnalysisCLM ν v) =ᵐ[μ.prod ν] fun p : X × Y ↦ ⟪u p.1, v p.2⟫_𝕜 :=
  (hu.memLp_prod ν v).coeFn_toLp

/-- Squared `L²(μ.prod ν)` norm identity of `hu.extendedAnalysisCLM ν v`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_extendedAnalysisCLM_apply_sq
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] (v : Lp H 2
    ν)
      :
    ‖hu.extendedAnalysisCLM ν v‖ ^ 2 = ∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν) :=
  MemLp.norm_toLp_sq (hu.memLp_prod ν v)

/-- Operator norm bound `‖hu.extendedAnalysisCLM ν‖ ≤ √B`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_extendedAnalysisCLM_le
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    ‖hu.extendedAnalysisCLM ν‖ ≤ √B :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

/-- Antilipschitz lower bound of `T_u^{(Y, ν)}` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.antilipschitz_extendedAnalysisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] :
    AntilipschitzWith (⟨√A, Real.sqrt_nonneg A⟩ : ℝ≥0)⁻¹
      (hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν) := by
  let cA : ℝ≥0 := ⟨√A, Real.sqrt_nonneg A⟩
  refine (hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν).antilipschitz_of_bound
    (K := cA⁻¹) fun v ↦ ?_
  rw [NNReal.coe_inv]; refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hf.lower_pos)).mpr ?_
  rw [← Real.sqrt_sq (norm_nonneg (hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν
    v)),
    ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hf.lower_pos.le,
    hf.isMeasurableContinuousBesselWithBound.norm_extendedAnalysisCLM_apply_sq,
    ← Lp.integral_norm_sq_eq_norm_sq]
  exact Real.sqrt_le_sqrt ((hf.isLpExtendedContinuousFrame ν).2.2.2 v).2.1

/-- Injectivity of `T_u^{(Y, ν)}` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.injective_extendedAnalysisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] :
    Function.Injective (hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν) :=
  (hf.antilipschitz_extendedAnalysisCLM ν).injective

variable [CompleteSpace H]

/-- Bounded linear `(Y, ν)`-extended continuous synthesis operator
`(T_u^{(Y, ν)})^* : Lp 𝕜 2 (μ.prod ν) →L[𝕜] Lp H 2 ν`. -/
def IsMeasurableContinuousBesselWithBound.extendedSynthesisCLM (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (ν : Measure Y) [SigmaFinite ν] : Lp 𝕜 2 (μ.prod ν) →L[𝕜] Lp H 2 ν :=
  (hu.extendedAnalysisCLM ν).adjoint

theorem IsMeasurableContinuousBesselWithBound.extendedSynthesisCLM_def
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    hu.extendedSynthesisCLM ν = (hu.extendedAnalysisCLM ν).adjoint := by rfl

theorem IsMeasurableContinuousBesselWithBound.adjoint_inner_extendedAnalysisCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν]
    (g : Lp 𝕜 2 (μ.prod ν)) (v : Lp H 2 ν) :
    ⟪hu.extendedSynthesisCLM ν g, v⟫_𝕜 = ⟪g, hu.extendedAnalysisCLM ν v⟫_𝕜 :=
  (hu.extendedAnalysisCLM ν).adjoint_inner_left v g

@[simp]
theorem IsMeasurableContinuousBesselWithBound.adjoint_extendedSynthesisCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    (hu.extendedSynthesisCLM ν).adjoint = hu.extendedAnalysisCLM ν :=
  (hu.extendedAnalysisCLM ν).adjoint_adjoint

/-- Operator norm bound `‖hu.extendedSynthesisCLM ν‖ ≤ √B`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_extendedSynthesisCLM_le
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    ‖hu.extendedSynthesisCLM ν‖ ≤ √B := by
  rw [hu.extendedSynthesisCLM_def, LinearIsometryEquiv.norm_map]
  exact hu.norm_extendedAnalysisCLM_le ν

/-- Weak integral characterization of `(T_u^{(Y, ν)})^*`. -/
theorem IsMeasurableContinuousBesselWithBound.inner_extendedSynthesisCLM_left
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν]
    (g : Lp 𝕜 2 (μ.prod ν)) (v : Lp H 2 ν) :
    ⟪hu.extendedSynthesisCLM ν g, v⟫_𝕜 =
      ∫ p : X × Y, conj (g p) * ⟪u p.1, v p.2⟫_𝕜 ∂(μ.prod ν) := by
  rw [hu.extendedSynthesisCLM_def, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_extendedAnalysisCLM ν v] with p hp; rw [hp, RCLike.inner_apply']

/-- Slice Bochner integral representation: `hu.extendedSynthesisCLM ν g` agrees `ν`-a.e. with
`y ↦ ∫ x, g (x, y) • u x ∂μ` when the slice integrals exist and lie in `L²(ν)`. -/
theorem IsMeasurableContinuousBesselWithBound.extendedSynthesisCLM_eq_integral [NormedSpace ℝ H]
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν]
    (g : Lp 𝕜 2 (μ.prod ν)) (hg_slice : ∀ᵐ y ∂ν, Integrable (fun x ↦ g (x, y) • u x) μ)
    (hmem : MemLp (fun y ↦ ∫ x, g (x, y) • u x ∂μ) 2 ν) :
    ⇑(hu.extendedSynthesisCLM ν g) =ᵐ[ν] fun y ↦ ∫ x, g (x, y) • u x ∂μ := by
  have heq : hu.extendedSynthesisCLM ν g = hmem.toLp (fun y ↦ ∫ x, g (x, y) • u x ∂μ) := by
    refine ext_inner_right 𝕜 fun v ↦ ?_; rw [hu.inner_extendedSynthesisCLM_left]
    have hae_int : Integrable (fun p : X × Y ↦ conj (g p) * ⟪u p.1, v p.2⟫_𝕜) (μ.prod ν) :=
      (L2.integrable_inner (𝕜 := 𝕜) g (hu.extendedAnalysisCLM ν v)).congr <| by
        filter_upwards [hu.coeFn_extendedAnalysisCLM ν v] with p hp; rw [hp, RCLike.inner_apply']
    rw [integral_prod_symm _ hae_int, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg_slice, hmem.coeFn_toLp] with y hy hto; rw [hto]
    have hconj : ∫ x, conj (g (x, y)) * ⟪u x, v y⟫_𝕜 ∂μ =
        conj (∫ x, ⟪v y, g (x, y) • u x⟫_𝕜 ∂μ) := by
      rw [← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [inner_smul_right, map_mul, inner_conj_symm]
    rw [hconj, integral_inner hy (v y), inner_conj_symm]
  rw [heq]; exact hmem.coeFn_toLp

/-- Bounded linear `(Y, ν)`-extended continuous frame operator
`S_u^{(Y, ν)} := (T_u^{(Y, ν)})^* ∘ T_u^{(Y, ν)}` on `Lp H 2 ν`. -/
def IsMeasurableContinuousBesselWithBound.extendedFrameCLM (hu :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (ν : Measure Y) [SigmaFinite ν] : Lp H 2 ν →L[𝕜] Lp H 2 ν :=
  (hu.extendedSynthesisCLM ν).comp (hu.extendedAnalysisCLM ν)

theorem IsMeasurableContinuousBesselWithBound.extendedFrameCLM_def
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    hu.extendedFrameCLM ν = (hu.extendedSynthesisCLM ν).comp (hu.extendedAnalysisCLM ν) := by rfl

/-- Direct-integral (block-diagonal) factorization `S_u^{(Y, ν)} = hu.frameCLM.compLpL 2 ν`. -/
theorem IsMeasurableContinuousBesselWithBound.extendedFrameCLM_eq_compLpL
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    hu.extendedFrameCLM ν = hu.frameCLM.compLpL 2 ν := by
  ext1 v; refine ext_inner_right 𝕜 fun w ↦ ?_
  rw [hu.extendedFrameCLM_def, ContinuousLinearMap.comp_apply, hu.inner_extendedSynthesisCLM_left]
  have hint : Integrable
      (fun p : X × Y ↦ conj ((hu.extendedAnalysisCLM ν v) p) * ⟪u p.1, w p.2⟫_𝕜) (μ.prod ν) :=
    (L2.integrable_inner (𝕜 := 𝕜) (hu.extendedAnalysisCLM ν v) (hu.extendedAnalysisCLM ν w)).congr
      <| by filter_upwards [hu.coeFn_extendedAnalysisCLM ν w] with p hp
            rw [hp, RCLike.inner_apply']
  rw [integral_prod_symm _ hint, L2.inner_def]
  have hae_v : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (hu.extendedAnalysisCLM ν v) (x, y) = ⟪u x, v y⟫_𝕜 :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hu.coeFn_extendedAnalysisCLM ν v))
  refine integral_congr_ae ?_
  filter_upwards [hae_v, hu.frameCLM.coeFn_compLpL v] with y hyv hcomp
  rw [hcomp, hu.inner_frameCLM_left, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hyv, hu.coeFn_analysisCLM (v y), hu.coeFn_analysisCLM (w y)]
    with x hxy hvx hwx; rw [hxy, hvx, hwx, RCLike.inner_apply']

/-- Fiberwise almost-everywhere evaluation `⇑(S_u^{(Y, ν)} v) =ᵐ[ν] fun y ↦ S_u (v y)`. -/
theorem IsMeasurableContinuousBesselWithBound.coeFn_extendedFrameCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] (v : Lp H 2
    ν)
      :
    ⇑(hu.extendedFrameCLM ν v) =ᵐ[ν] fun y ↦ hu.frameCLM (v y) := by
  rw [hu.extendedFrameCLM_eq_compLpL]; exact hu.frameCLM.coeFn_compLpL v

/-- Self-adjointness of `S_u^{(Y, ν)}`. -/
theorem IsMeasurableContinuousBesselWithBound.isSelfAdjoint_extendedFrameCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    IsSelfAdjoint (hu.extendedFrameCLM ν) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (hu.extendedAnalysisCLM ν)).isSelfAdjoint

/-- Positivity of `S_u^{(Y, ν)}`. -/
theorem IsMeasurableContinuousBesselWithBound.isPositive_extendedFrameCLM
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    ContinuousLinearMap.IsPositive (hu.extendedFrameCLM ν) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (hu.extendedAnalysisCLM ν)

/-- Operator norm bound `‖hu.extendedFrameCLM ν‖ ≤ B`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_extendedFrameCLM_le
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] :
    ‖hu.extendedFrameCLM ν‖ ≤ B := by
  rw [hu.extendedFrameCLM_eq_compLpL]; exact hu.frameCLM.norm_compLpL_le.trans hu.norm_frameCLM_le

/-- Real quadratic form identity for `S_u^{(Y, ν)}`. -/
theorem IsMeasurableContinuousBesselWithBound.re_inner_extendedFrameCLM_self
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) (ν : Measure Y) [SigmaFinite ν] (v : Lp H 2
    ν)
      :
    RCLike.re ⟪hu.extendedFrameCLM ν v, v⟫_𝕜 =
      ∫ p : X × Y, ‖⟪u p.1, v p.2⟫_𝕜‖ ^ 2 ∂(μ.prod ν) := by
  rw [hu.extendedFrameCLM_def, hu.extendedSynthesisCLM_def,
    ← (hu.extendedAnalysisCLM ν).apply_norm_sq_eq_inner_adjoint_left v,
    hu.norm_extendedAnalysisCLM_apply_sq]

/-- Closed range of `T_u^{(Y, ν)}` in `Lp 𝕜 2 (μ.prod ν)` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.isClosed_range_extendedAnalysisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] :
    IsClosed (Set.range (hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν)) :=
  (hf.antilipschitz_extendedAnalysisCLM ν).isClosed_range
    (hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν).uniformContinuous

/-- Quadratic bounds `A * ‖v‖ ^ 2 ≤ RCLike.re ⟪S_u^{(Y, ν)} v, v⟫_𝕜 ≤ B * ‖v‖ ^ 2`. -/
theorem IsMeasurableContinuousFrameWithBounds.re_inner_extendedFrameCLM_self_bounds
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] (v : Lp H
    2
      ν) :
    A * ‖v‖ ^ 2 ≤ RCLike.re ⟪hf.isMeasurableContinuousBesselWithBound.extendedFrameCLM ν v, v⟫_𝕜 ∧
      RCLike.re ⟪hf.isMeasurableContinuousBesselWithBound.extendedFrameCLM ν v, v⟫_𝕜 ≤ B * ‖v‖ ^ 2
        := by
  rw [hf.isMeasurableContinuousBesselWithBound.re_inner_extendedFrameCLM_self,
    ← Lp.integral_norm_sq_eq_norm_sq]
  exact ((hf.isLpExtendedContinuousFrame ν).2.2.2 v).2

/-- Topological linear isomorphism `Lp H 2 ν ≃L[𝕜] Lp H 2 ν` induced by `S_u^{(Y, ν)}`. -/
def IsMeasurableContinuousFrameWithBounds.extendedFrameEquiv (hf :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B)
    (ν : Measure Y) [SigmaFinite ν] : Lp H 2 ν ≃L[𝕜] Lp H 2 ν :=
  coerciveGramEquiv (hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν) hf.lower_pos
    fun v ↦ by
    rw [hf.isMeasurableContinuousBesselWithBound.norm_extendedAnalysisCLM_apply_sq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    exact ((hf.isLpExtendedContinuousFrame ν).2.2.2 v).2.1

@[simp] theorem IsMeasurableContinuousFrameWithBounds.coe_extendedFrameEquiv
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] :
    (hf.extendedFrameEquiv ν : Lp H 2 ν →L[𝕜] Lp H 2 ν) =
      hf.isMeasurableContinuousBesselWithBound.extendedFrameCLM ν := by ext1 v; rfl

@[simp] theorem IsMeasurableContinuousFrameWithBounds.extendedFrameEquiv_apply
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] (v : Lp H
    2
      ν) :
    hf.extendedFrameEquiv ν v = hf.isMeasurableContinuousBesselWithBound.extendedFrameCLM ν v := by
      rfl

/-- Direct-integral inverse
`(hf.extendedFrameEquiv ν).symm = (hf.frameEquiv.symm : H →L[𝕜] H).compLpL 2 ν`. -/
theorem IsMeasurableContinuousFrameWithBounds.extendedFrameEquiv_symm_eq_compLpL
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] :
    ((hf.extendedFrameEquiv ν).symm : Lp H 2 ν →L[𝕜] Lp H 2 ν) =
      (hf.frameEquiv.symm : H →L[𝕜] H).compLpL 2 ν := by
  ext1 v
  refine (hf.extendedFrameEquiv ν).symm_apply_eq.mpr (.symm ?_)
  rw [hf.extendedFrameEquiv_apply,
    hf.isMeasurableContinuousBesselWithBound.extendedFrameCLM_eq_compLpL]
  refine Lp.ext ?_
  filter_upwards [hf.isMeasurableContinuousBesselWithBound.frameCLM.coeFn_compLpL
    ((hf.frameEquiv.symm : H →L[𝕜] H).compLpL 2 ν v),
    (hf.frameEquiv.symm : H →L[𝕜] H).coeFn_compLpL v] with y hy1 hy2
  rw [hy1, hy2, ContinuousLinearEquiv.coe_coe, hf.frameCLM_frameEquiv_symm]

/-- Surjectivity of `(T_u^{(Y, ν)})^*` for a continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.surjective_extendedSynthesisCLM
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (ν : Measure Y) [SigmaFinite ν] :
    Function.Surjective (hf.isMeasurableContinuousBesselWithBound.extendedSynthesisCLM ν) :=
  fun v ↦ ⟨hf.isMeasurableContinuousBesselWithBound.extendedAnalysisCLM ν ((hf.extendedFrameEquiv
    ν).symm v),
    (hf.extendedFrameEquiv ν).apply_symm_apply v⟩

end ContinuousExtendedOperators

end PaperLib.InnerProductSpace

/-! ### Non-vacuity witnesses for discrete and continuous extended pairings -/

namespace InnerProductSpace

open PaperLib.InnerProductSpace

section ExtendedWitnesses
/-- The Mercedes-Benz `(3 / 2)`-tight frame on `EuclideanSpace ℂ (Fin 2)` defines a `Fin 2`-
extended `(3 / 2, 3 / 2)`-Hilbert frame on `lp (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)) 2`. -/
theorem isExtendedHilbertFrame_mercedesBenzFrame_finTwo :
    IsExtendedHilbertFrame ℂ mercedesBenzFrame (Fin 2) (3 / 2) (3 / 2) :=
  (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).isExtendedHilbertFrame (Fin 2)

/-- On `lp (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)) 2`, the extended frame operator of
`mercedesBenzFrame` acts by scalar multiplication `(3 / 2) • v`. -/
theorem extendedFrameCLM_mercedesBenzFrame_finTwo_apply
    (v : lp (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)) 2) :
    (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).isBesselFamily.extendedFrameCLM
      (Fin 2) v = ((3 / 2 : ℝ) : ℂ) • v := by
  let hf := isTightFrame_iff.mp isTightFrame_mercedesBenzFrame
  have htight_op : hf.isBesselFamily.frameCLM =
      ((3 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    let S := hf.isBesselFamily.frameCLM
    let T := S - ((3 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
    have hsym : (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric :=
      fun x y ↦ by
        change ⟪S x - ((3 / 2 : ℝ) : ℂ) • x, y⟫_ℂ = ⟪x, S y - ((3 / 2 : ℝ) : ℂ) • y⟫_ℂ
        have hs : ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ :=
          hf.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric x y
        rw [inner_sub_left, inner_sub_right, hs, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
    refine sub_eq_zero.mp <| by
      rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
        ← hsym.inner_map_self_eq_zero]
      intro w; obtain ⟨_, _, hfw⟩ := isHilbertFrame_iff.mp hf
      have heq : (∑' i : Fin 3, ‖⟪mercedesBenzFrame i, w⟫_ℂ‖ ^ 2) = (3 / 2) * ‖w‖ ^ 2 :=
        le_antisymm (hfw w).2.2 (hfw w).2.1
      change ⟪S w - ((3 / 2 : ℝ) : ℂ) • w, w⟫_ℂ = 0; dsimp only [S]
      rw [inner_sub_left, inner_smul_left, hf.isBesselFamily.inner_frameCLM_self, heq,
        inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]; push_cast; ring
  ext j k; rw [hf.isBesselFamily.extendedFrameCLM_apply_apply, htight_op]; simp

/-- The trigonometric continuous Parseval frame `continuousParsevalUnit` on `[0, 1]` induces an
`Lp`-extended `(1, 1)`-continuous frame on `Lp ... (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
theorem isLpExtendedContinuousFrame_continuousParsevalUnit_unitInterval :
    IsLpExtendedContinuousFrame ℂ Examples.continuousParsevalUnit
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) 1 1 :=
  (isMeasurableContinuousParsevalFrame_iff.mp
    Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit
      |>.isLpExtendedContinuousFrame _)

/-- On `Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`, the extended
continuous frame operator of `continuousParsevalUnit` equals the identity operator. -/
theorem extendedFrameCLM_continuousParsevalUnit_unitInterval :
    IsMeasurableContinuousBesselWithBound.extendedFrameCLM
      (Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit
        |>.isMeasurableContinuousBesselWithBound)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ContinuousLinearMap.id ℂ
        (Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  rw [IsMeasurableContinuousBesselWithBound.extendedFrameCLM_eq_compLpL,
    frameCLM_eq_id_of_isMeasurableContinuousParsevalFrame
      Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit]
  ext1 v; refine Lp.ext ?_
  filter_upwards [(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).coeFn_compLpL v] with y hy
  simpa using hy

end ExtendedWitnesses

end InnerProductSpace
