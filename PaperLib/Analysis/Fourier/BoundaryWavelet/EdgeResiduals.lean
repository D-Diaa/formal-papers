module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.SplineMultiresolution
import PaperLib.Analysis.Fourier.BoundaryWavelet.AffineRescale
import PaperLib.Analysis.Fourier.BoundaryWavelet.HermiteSplineDensity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Level-1 Cell Fine Space and Edge Residual Subspaces

Given an `OrthogonalSplineSeed m` of refinement exponent `K ≥ 2`, this module decomposes the
level-1 spline multiresolution space `S.mraSubmodule 1` into its two boundary fine knot blocks
and its interior cell fine space `S.cellFineSubmodule`, constructs the left and right edge
residual functions and subspaces `S.leftResFun`, `S.leftResSpline`, `S.leftResSubmodule`,
`S.rightResSpline`, and `S.rightResSubmodule`, and proves their exact dimensions, inclusions into
`S.cellFineSubmodule`, and orthogonality relations against the boundary knot and bubble blocks.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Private linear-algebra and measure helpers -/

private theorem two_pow_mul_zpow_neg_er (N : ℕ) :
    (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)) = 1 := by
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]

private theorem continuousMap_eq_of_toLp_eq_er {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : f.toLp 2 unitIccComapMeasure ℝ = g.toLp 2 unitIccComapMeasure ℝ) : f = g := by
  have hae : (f : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccComapMeasure] g := by
    filter_upwards [ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) f,
      ContinuousMap.coeFn_toLp (μ := unitIccComapMeasure) (p := 2) (𝕜 := ℝ) g] with x hfx hgx
    rw [← hfx, h, hgx]
  exact DFunLike.ext' ((f.continuous.ae_eq_iff_eq unitIccComapMeasure g.continuous).1 hae)

private theorem inner_toLp_eq_zero_of_mul_eq_zero_er {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : ∀ x : Set.Icc (0 : ℝ) 1, f x * g x = 0) :
    ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [inner_toLp_unitIccComapMeasure]; simp_rw [h]; exact integral_zero _ _

private theorem span_orth_of_gen_er {ι₁ ι₂ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ι₁ → H} {v : ι₂ → H} (h : ∀ i j, ⟪u i, v j⟫_ℝ = 0) :
    ∀ x ∈ Submodule.span ℝ (Set.range u), ∀ y ∈ Submodule.span ℝ (Set.range v), ⟪x, y⟫_ℝ = 0 := by
  intro x hx y hy
  refine Submodule.span_induction (p := fun z _ ↦ ⟪z, y⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hx
  rintro _ ⟨i, rfl⟩
  refine Submodule.span_induction (p := fun w _ ↦ ⟪u i, w⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hy
  rintro _ ⟨j, rfl⟩; exact h i j

private theorem orth_sup_right_er {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Submodule ℝ H} {u : H}
    (hU : ∀ x ∈ U, ⟪u, x⟫_ℝ = 0) (hV : ∀ y ∈ V, ⟪u, y⟫_ℝ = 0) :
    ∀ z ∈ (U ⊔ V : Submodule ℝ H), ⟪u, z⟫_ℝ = 0 := fun z hz ↦ by
  rcases Submodule.mem_sup.1 hz with ⟨x, hx, y, hy, rfl⟩
  rw [inner_add_right, hU x hx, hV y hy, add_zero]

private theorem orth_sup_left_er {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V W : Submodule ℝ H}
    (hU : ∀ x ∈ U, ∀ w ∈ W, ⟪x, w⟫_ℝ = 0) (hV : ∀ y ∈ V, ∀ w ∈ W, ⟪y, w⟫_ℝ = 0) :
    ∀ z ∈ (U ⊔ V : Submodule ℝ H), ∀ w ∈ W, ⟪z, w⟫_ℝ = 0 := fun z hz w hw ↦ by
  rw [real_inner_comm]
  exact orth_sup_right_er (fun x hx ↦ by rw [real_inner_comm]; exact hU x hx w hw)
    (fun y hy ↦ by rw [real_inner_comm]; exact hV y hy w hw) z hz

private theorem orth_iSup_right_er {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → Submodule ℝ H} {u : H} (h : ∀ i, ∀ v ∈ W i, ⟪u, v⟫_ℝ = 0) :
    ∀ v ∈ (⨆ i, W i : Submodule ℝ H), ⟪u, v⟫_ℝ = 0 := fun v hv ↦ by
  have hle : (⨆ i, W i : Submodule ℝ H) ≤ (Submodule.span ℝ {u})ᗮ :=
    iSup_le fun i x hx ↦ (Submodule.mem_orthogonal _ _).2 fun z hz ↦ by
      rcases Submodule.mem_span_singleton.1 hz with ⟨c, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real, h i x hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).1 (hle hv) u (Submodule.subset_span (Set.mem_singleton u))

private theorem finrank_sup_eq_add_of_orth_er {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H} [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (horth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℝ = 0) :
    Module.finrank ℝ (U ⊔ V : Submodule ℝ H) = Module.finrank ℝ U + Module.finrank ℝ V := by
  have hinf : (U ⊓ V : Submodule ℝ H) = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ inner_self_eq_zero.1 (horth x hx.1 x hx.2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hinf, finrank_bot, add_zero] at h; exact h

private theorem finrank_iSup_of_orth_er {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : ι → Submodule ℝ H) (hfin : ∀ i, FiniteDimensional ℝ (W i))
    (horth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0) :
    FiniteDimensional ℝ (⨆ i, W i : Submodule ℝ H) ∧
      Module.finrank ℝ (⨆ i, W i : Submodule ℝ H) = ∑ i, Module.finrank ℝ (W i) := by
  classical
  have hgen : ∀ s : Finset ι, FiniteDimensional ℝ (⨆ i ∈ s, W i : Submodule ℝ H) ∧
      Module.finrank ℝ (⨆ i ∈ s, W i : Submodule ℝ H) = ∑ i ∈ s, Module.finrank ℝ (W i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [show (⨆ i ∈ (∅ : Finset ι), W i : Submodule ℝ H) = ⊥ by simp, Finset.sum_empty]
        exact ⟨inferInstance, finrank_bot ℝ H⟩
    | insert a s ha ih =>
        rcases ih with ⟨_, hfr_s⟩; have := hfin a
        rw [show (⨆ i ∈ insert a s, W i : Submodule ℝ H) = W a ⊔ (⨆ i ∈ s, W i) by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left],
          Finset.sum_insert ha]
        have ha_orth : ∀ u ∈ W a, ∀ v ∈ (⨆ i ∈ s, W i : Submodule ℝ H), ⟪u, v⟫_ℝ = 0 :=
          fun u hu v hv ↦ orth_iSup_right_er
            (fun (i : {x // x ∈ s}) w hw ↦ horth a i.1 (fun heq ↦ ha (heq ▸ i.2)) u hu w hw)
            v (by simpa only [iSup_subtype'] using hv)
        exact ⟨inferInstance, by rw [finrank_sup_eq_add_of_orth_er ha_orth, hfr_s]⟩
  rw [show (⨆ i, W i : Submodule ℝ H) = ⨆ i ∈ Finset.univ, W i by simp]
  exact hgen Finset.univ

private theorem mem_right_of_mem_sup_of_orth_er {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H}
    (horth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℝ = 0) {x : H}
    (hx : x ∈ (U ⊔ V : Submodule ℝ H)) (hxU : ∀ u ∈ U, ⟪x, u⟫_ℝ = 0) : x ∈ V := by
  rcases Submodule.mem_sup.1 hx with ⟨u, hu, v, hv, rfl⟩
  have hu0 : u = 0 := inner_self_eq_zero.1 <| by
    have h1 := hxU u hu
    rw [inner_add_left, real_inner_comm u v, horth u hu v hv, add_zero] at h1
    exact h1
  simpa [hu0] using hv

private theorem contDiff_poly_eval_er (p : Polynomial ℝ) (n : ℕ) : ContDiff ℝ n p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
      have : (Polynomial.monomial k a).eval = fun x : ℝ ↦ a * x ^ k := by
        ext x; simp [Polynomial.eval_monomial]
      rw [this]; exact contDiff_const.mul (contDiff_id.pow k)

private theorem reflectUnitIccC_sub_er (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    reflectUnitIccC (f - g) = reflectUnitIccC f - reflectUnitIccC g := by
  ext x; simp [reflectUnitIccC_apply]

private theorem integral_unitIcc_comp_affine_er {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (H F : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hF_mem : ∀ (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ∈ Set.Icc a b),
      F x = (b - a)⁻¹ * H ⟨((x : ℝ) - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hab).le,
         (div_le_one (sub_pos.2 hab)).2 (by linarith [hx.2])⟩⟩)
    (hF_not_mem : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∉ Set.Icc a b → F x = 0) :
    ∫ x : Set.Icc (0 : ℝ) 1, F x ∂unitIccComapMeasure =
      ∫ u : Set.Icc (0 : ℝ) 1, H u ∂unitIccComapMeasure := by
  have hba : 0 < b - a := sub_pos.2 hab
  let H' : ℝ → ℝ := fun u ↦ if hu : u ∈ Set.Icc (0 : ℝ) 1 then H ⟨u, hu⟩ else 0
  let F' : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc a b then (b - a)⁻¹ * H' ((t - a) / (b - a)) else 0
  rw [integral_unitIccComapMeasure_eq_setIntegral (g' := F') fun x ↦ by
    by_cases hx : (x : ℝ) ∈ Set.Icc a b
    · have hu : ((x : ℝ) - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hx.1) hba.le, (div_le_one hba).2 (by linarith [hx.2])⟩
      simp only [F', H', hx, hu, ↓reduceIte, ↓reduceDIte]; exact hF_mem x hx
    · simp only [F', hx, ↓reduceIte]; exact hF_not_mem x hx]
  rw [integral_unitIccComapMeasure_eq_intervalIntegral (g' := H') fun u ↦ by
    simp only [H', u.2, ↓reduceDIte]]
  have hrestr : ∫ x in Set.Icc (0 : ℝ) 1, F' x = ∫ x in Set.Icc a b, F' x :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet
      (Set.Icc_subset_Icc ha hb)
      (Filter.Eventually.of_forall fun t ht ↦ by simp only [F', ht.2, ↓reduceIte])
  rw [hrestr, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_congr (g := fun t ↦ (b - a)⁻¹ * H' ((t - a) / (b - a))) fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht; simp only [F', ht, ↓reduceIte],
    intervalIntegral.integral_const_mul]
  have haff : ∀ t : ℝ, (t - a) / (b - a) = (b - a)⁻¹ * t + (-(a / (b - a))) := fun t ↦ by
    field_simp [hba.ne']; ring
  simp_rw [haff]
  have hsub := intervalIntegral.integral_comp_mul_add H' (inv_ne_zero hba.ne') (-(a / (b - a)))
    (a := a) (b := b)
  rw [show (b - a)⁻¹ * a + -(a / (b - a)) = 0 by field_simp [hba.ne']; ring,
    show (b - a)⁻¹ * b + -(a / (b - a)) = 1 by field_simp [hba.ne']; ring,
    inv_inv, smul_eq_mul] at hsub
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]

namespace OrthogonalSplineSeed

variable {m : ℕ} (S : OrthogonalSplineSeed m)

private theorem four_le_two_pow_K : 4 ≤ 2 ^ S.refinementExp :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ S.refinementExp := Nat.pow_le_pow_right (by norm_num) S.two_le_refinementExp

private theorem dyadicStep_one : S.dyadicStep 1 = (2 : ℝ) ^ (-(S.refinementExp : ℤ)) := by
  simp [dyadicStep_def]

private theorem two_pow_K_mul_step_one : (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 = 1 := by
  rw [S.dyadicStep_one]; exact two_pow_mul_zpow_neg_er S.refinementExp

private theorem scale_one_sq :
    ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) *
      ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ S.refinementExp := by
  rw [← Real.rpow_add (by positivity), Nat.cast_one, show (1 : ℝ) / 2 + 1 / 2 = 1 by ring,
    Real.rpow_one, Real.rpow_natCast]

private theorem inv_step_one : (S.dyadicStep 1)⁻¹ = (2 : ℝ) ^ S.refinementExp := by
  rw [S.dyadicStep_one, zpow_neg, zpow_natCast, inv_inv]

/-! ### 1. Level-1 Cell Fine Space -/

/-- Level-1 interior cell fine space spanned by all `2 ^ K` level-1 cell-bubble blocks and all
`2 ^ K - 1` interior level-1 knot blocks. -/
def cellFineSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  (⨆ j : Fin (2 ^ S.refinementExp),
      S.cellBubbleSubmodule 1 ⟨j.1, by simpa only [mul_one] using j.2⟩) ⊔
    (⨆ j : Fin (2 ^ S.refinementExp - 1),
      S.knotSubmodule 1 ⟨j.1 + 1, by
        have := S.four_le_two_pow_K; rw [mul_one]; omega⟩)

/-- Definitional unfolding of `cellFineSubmodule`. -/
theorem cellFineSubmodule_def :
    S.cellFineSubmodule =
      (⨆ j : Fin (2 ^ S.refinementExp),
          S.cellBubbleSubmodule 1 ⟨j.1, by simpa only [mul_one] using j.2⟩) ⊔
        (⨆ j : Fin (2 ^ S.refinementExp - 1),
          S.knotSubmodule 1 ⟨j.1 + 1, by
            have := S.four_le_two_pow_K; rw [mul_one]; omega⟩) := by rfl

/-- The cell fine space is a subspace of `S.mraSubmodule 1`. -/
theorem cellFineSubmodule_le_mraSubmodule_one : S.cellFineSubmodule ≤ S.mraSubmodule 1 := by
  rw [cellFineSubmodule_def, mraSubmodule_def]
  exact sup_le
    (iSup_le fun j ↦ (le_iSup (S.cellBubbleSubmodule 1) _).trans le_sup_right)
    (iSup_le fun j ↦ (le_iSup (S.knotSubmodule 1) _).trans le_sup_left)

/-- The cell fine space is orthogonal to the left boundary level-1 knot block. -/
theorem cellFineSubmodule_orth_leftFineKnot :
    ∀ u ∈ S.cellFineSubmodule,
      ∀ v ∈ S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩, ⟪u, v⟫_ℝ = 0 := by
  rw [cellFineSubmodule_def]
  refine orth_sup_left_er (fun u hu v hv ↦ ?_) (fun u hu v hv ↦ ?_)
  · rw [real_inner_comm]
    exact orth_iSup_right_er (fun j w hw ↦
      S.knotSubmodule_orth_cellBubbleSubmodule 1 ⟨0, Nat.succ_pos _⟩ _ v hv w hw) u hu
  · rw [real_inner_comm]
    exact orth_iSup_right_er (fun j w hw ↦
      S.knotSubmodule_orth_knotSubmodule 1 (fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega) v hv w hw) u hu

/-- The cell fine space is orthogonal to the right boundary level-1 knot block. -/
theorem cellFineSubmodule_orth_rightFineKnot :
    ∀ u ∈ S.cellFineSubmodule,
      ∀ v ∈ S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩, ⟪u, v⟫_ℝ = 0 := by
  rw [cellFineSubmodule_def]
  refine orth_sup_left_er (fun u hu v hv ↦ ?_) (fun u hu v hv ↦ ?_)
  · rw [real_inner_comm]
    exact orth_iSup_right_er (fun j w hw ↦
      S.knotSubmodule_orth_cellBubbleSubmodule 1 _ _ v hv w hw) u hu
  · rw [real_inner_comm]
    exact orth_iSup_right_er (fun j w hw ↦
      S.knotSubmodule_orth_knotSubmodule 1 (fun heq ↦ by
        have h4 := S.four_le_two_pow_K
        have hM : 2 ^ (S.refinementExp * 1) = 2 ^ S.refinementExp := by rw [mul_one]
        have := congrArg Fin.val heq; dsimp at this; omega) v hv w hw) u hu

/-- Orthogonal decomposition of `S.mraSubmodule 1` into the two boundary fine knot blocks and
`S.cellFineSubmodule`. -/
theorem mraSubmodule_one_eq_sup_cellFine :
    S.mraSubmodule 1 =
      S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔
        S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ ⊔
        S.cellFineSubmodule := by
  have hM : 2 ^ (S.refinementExp * 1) = 2 ^ S.refinementExp := by rw [mul_one]
  refine le_antisymm ?_ ?_
  · rw [mraSubmodule_def]
    refine sup_le (iSup_le fun k ↦ ?_) (iSup_le fun j ↦ ?_)
    · by_cases hk0 : k.1 = 0
      · rw [show k = ⟨0, Nat.succ_pos _⟩ from Fin.ext hk0]; exact le_sup_left.trans le_sup_left
      · by_cases hk1 : k.1 = 2 ^ (S.refinementExp * 1)
        · rw [show k = ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ from Fin.ext hk1]
          exact le_sup_right.trans le_sup_left
        · have hk_lt : k.1 - 1 < 2 ^ S.refinementExp - 1 := by have := k.2; omega
          have hk_eq : k = ⟨(⟨k.1 - 1, hk_lt⟩ : Fin (2 ^ S.refinementExp - 1)).1 + 1, by
              have := S.four_le_two_pow_K; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk_eq, cellFineSubmodule_def]
          exact ((le_iSup (fun j : Fin (2 ^ S.refinementExp - 1) ↦
            S.knotSubmodule 1 ⟨j.1 + 1, by have := S.four_le_two_pow_K; rw [mul_one]; omega⟩)
            ⟨k.1 - 1, hk_lt⟩).trans le_sup_right).trans le_sup_right
    · have hj_eq : j = ⟨(⟨j.1, by simpa only [mul_one] using j.2⟩ :
          Fin (2 ^ S.refinementExp)).1, by simpa only [mul_one] using j.2⟩ := Fin.ext rfl
      rw [hj_eq, cellFineSubmodule_def]
      exact ((le_iSup (fun j : Fin (2 ^ S.refinementExp) ↦
        S.cellBubbleSubmodule 1 ⟨j.1, by simpa only [mul_one] using j.2⟩)
        ⟨j.1, by simpa only [mul_one] using j.2⟩).trans le_sup_left).trans le_sup_right
  · refine sup_le (sup_le ?_ ?_) S.cellFineSubmodule_le_mraSubmodule_one <;>
      (rw [mraSubmodule_def]; exact (le_iSup (S.knotSubmodule 1) _).trans le_sup_left)

private theorem mem_cellFineSubmodule_of_mem_mraOne_of_orth {u : Lp ℝ 2 unitIccComapMeasure}
    (hu : u ∈ S.mraSubmodule 1)
    (hL : ∀ v ∈ S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩, ⟪u, v⟫_ℝ = 0)
    (hR : ∀ v ∈ S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩,
      ⟪u, v⟫_ℝ = 0) : u ∈ S.cellFineSubmodule := by
  rw [S.mraSubmodule_one_eq_sup_cellFine] at hu
  exact mem_right_of_mem_sup_of_orth_er
    (orth_sup_left_er
      (fun a ha b hb ↦ by
        rw [real_inner_comm]; exact S.cellFineSubmodule_orth_leftFineKnot b hb a ha)
      (fun a ha b hb ↦ by
        rw [real_inner_comm]; exact S.cellFineSubmodule_orth_rightFineKnot b hb a ha))
    hu (orth_sup_right_er hL hR)

/-- Exact dimension of `S.cellFineSubmodule`. -/
@[simp]
theorem finrank_cellFineSubmodule :
    Module.finrank ℝ S.cellFineSubmodule =
      2 ^ S.refinementExp * Module.finrank ℝ S.bubbleSubmodule +
        (2 ^ S.refinementExp - 1) * (m + 1) := by
  rw [cellFineSubmodule_def]
  have h1 := finrank_iSup_of_orth_er
    (fun j : Fin (2 ^ S.refinementExp) ↦
      S.cellBubbleSubmodule 1 ⟨j.1, by simpa only [mul_one] using j.2⟩)
    (fun j ↦ by
      rw [cellBubbleSubmodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    (fun j₁ j₂ hne ↦ S.cellBubbleSubmodule_orth_cellBubbleSubmodule 1 fun heq ↦
      hne (Fin.ext (by simpa using congrArg Fin.val heq)))
  have h2 := finrank_iSup_of_orth_er
    (fun j : Fin (2 ^ S.refinementExp - 1) ↦
      S.knotSubmodule 1 ⟨j.1 + 1, by have := S.four_le_two_pow_K; rw [mul_one]; omega⟩)
    (fun j ↦ by
      rw [knotSubmodule_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    (fun j₁ j₂ hne ↦ S.knotSubmodule_orth_knotSubmodule 1 fun heq ↦
      hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))
  have := h1.1; have := h2.1
  have horth :
      ∀ u ∈ (⨆ j : Fin (2 ^ S.refinementExp),
          S.cellBubbleSubmodule 1 ⟨j.1, by simpa only [mul_one] using j.2⟩),
        ∀ v ∈ (⨆ j : Fin (2 ^ S.refinementExp - 1),
          S.knotSubmodule 1 ⟨j.1 + 1, by have := S.four_le_two_pow_K; rw [mul_one]; omega⟩),
        ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦
    orth_iSup_right_er (fun k w hw ↦ by
      rw [real_inner_comm]
      exact orth_iSup_right_er (fun j z hz ↦
        S.knotSubmodule_orth_cellBubbleSubmodule 1 _ _ w hw z hz) u hu) v hv
  rw [finrank_sup_eq_add_of_orth_er horth, h1.2, h2.2]
  simp only [S.finrank_cellBubbleSubmodule, S.finrank_knotSubmodule, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### 2. Left and Right Edge Residual Subspaces -/

/-- The `r`-th left-edge residual function on `ℝ`, vanishing on `(-∞, 0]` and `[1 / 2, ∞)` and
agreeing for `x ≥ 0` with `S.leftSpline r x - (2 ^ K) ^ (-r) * S.leftSpline r (2 ^ K * x)`. -/
def leftResFun (r : Fin (m + 1)) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else
    dyadicHermiteSpline m S.refinementExp (S.leftJets r) x -
      ((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) *
        dyadicHermiteSpline m S.refinementExp (S.leftJets r) ((2 : ℝ) ^ S.refinementExp * x)

/-- Formula for `S.leftResFun r x` at all `x ≥ 0`. -/
theorem leftResFun_of_nonneg (r : Fin (m + 1)) {x : ℝ} (hx : 0 ≤ x) :
    S.leftResFun r x =
      dyadicHermiteSpline m S.refinementExp (S.leftJets r) x -
        ((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) *
          dyadicHermiteSpline m S.refinementExp (S.leftJets r) ((2 : ℝ) ^ S.refinementExp * x) := by
  unfold leftResFun; split_ifs with hle
  · have hx0 : x = 0 := le_antisymm hle hx; subst hx0
    have h0 : dyadicHermiteSpline m S.refinementExp (S.leftJets r) 0 =
        if r = ⟨0, Nat.succ_pos m⟩ then 1 else 0 := by
      have h := iteratedDeriv_dyadicHermiteSpline_knot m S.refinementExp (S.leftJets r)
        ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos m⟩
      simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul] at h
      rw [h, S.leftJets_zero]
    rw [mul_zero, h0]; split_ifs with hr <;> [subst hr; skip] <;> simp
  · rfl

/-- `S.leftResFun r` vanishes on `(-∞, 0]`. -/
theorem leftResFun_eq_zero_of_le_zero (r : Fin (m + 1)) {x : ℝ} (hx : x ≤ 0) :
    S.leftResFun r x = 0 := by
  unfold leftResFun; simp only [hx, ↓reduceIte]

/-- `S.leftResFun r` vanishes on `[1 / 2, ∞)`. -/
theorem leftResFun_eq_zero_of_half_le (r : Fin (m + 1)) {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    S.leftResFun r x = 0 := by
  rw [S.leftResFun_of_nonneg r (by linarith), S.leftSpline_eq_zero_of_half_le r hx]
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp := by exact_mod_cast S.four_le_two_pow_K
  rw [S.leftSpline_eq_zero_of_half_le r (by nlinarith), mul_zero, sub_self]

/-- Every left-edge residual function `S.leftResFun r` is globally `C^m` on `ℝ`. -/
theorem contDiff_leftResFun (r : Fin (m + 1)) : ContDiff ℝ m (S.leftResFun r) := by
  let f := dyadicHermiteSpline m S.refinementExp (S.leftJets r)
  let c : ℝ := ((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ))
  have hf : ContDiff ℝ m f := contDiff_dyadicHermiteSpline m S.refinementExp (S.leftJets r)
  have hfM : ContDiff ℝ m (fun x : ℝ ↦ f ((2 : ℝ) ^ S.refinementExp * x)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  have hmatch : ∀ s ≤ m, iteratedDeriv s (0 : ℝ → ℝ) 0 =
      iteratedDeriv s (fun x ↦ f x - c * f ((2 : ℝ) ^ S.refinementExp * x)) 0 := by
    intro s hs
    have h1 : ContDiff ℝ (s : ℕ) f := hf.of_le (by exact_mod_cast hs)
    have h2 : ContDiff ℝ (s : ℕ) (fun x : ℝ ↦ f ((2 : ℝ) ^ S.refinementExp * x)) :=
      hfM.of_le (by exact_mod_cast hs)
    change iteratedDeriv s (0 : ℝ → ℝ) 0 =
      iteratedDeriv s (f - fun x ↦ c * f ((2 : ℝ) ^ S.refinementExp * x)) 0
    rw [iteratedDeriv_const_zero,
      iteratedDeriv_sub h1.contDiffAt (contDiff_const.mul h2).contDiffAt,
      iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_mul h1 ((2 : ℝ) ^ S.refinementExp)) 0, mul_zero]
    have hknot := iteratedDeriv_dyadicHermiteSpline_knot m S.refinementExp (S.leftJets r)
      ⟨0, Nat.succ_pos _⟩ ⟨s, Nat.lt_succ_of_le hs⟩
    simp only [Nat.cast_zero, zero_mul] at hknot
    change 0 = iteratedDeriv s f 0 - c * (((2 : ℝ) ^ S.refinementExp) ^ s * iteratedDeriv s f 0)
    rw [hknot, S.leftJets_zero]
    split_ifs with hrs
    · have hs_eq : s = r.1 := congrArg Fin.val hrs.symm
      subst hs_eq; dsimp only [c]
      rw [mul_one, ← zpow_natCast ((2 : ℝ) ^ S.refinementExp),
        ← zpow_add₀ (by positivity), neg_add_cancel, zpow_zero, sub_self]
    · simp
  exact contDiff_piecewise_glue contDiff_const (hf.sub (contDiff_const.mul hfM)) hmatch

/-- Continuous restriction of `S.leftResFun r` to `[0, 1]`. -/
def leftResSpline (r : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ S.leftResFun r x,
    (S.contDiff_leftResFun r).continuous.comp continuous_subtype_val⟩

/-- Pointwise evaluation of `S.leftResSpline r`. -/
@[simp]
theorem leftResSpline_apply (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1) :
    S.leftResSpline r x = S.leftResFun r x := by rfl

/-- Exact decomposition expressing `S.leftResSpline r` as the difference of the coarse left spline
and the rescaled fine left knot spline. -/
theorem leftResSpline_eq_sub_knotSpline (r : Fin (m + 1)) :
    S.leftResSpline r = S.leftSpline r -
      (((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) *
        (((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2))⁻¹) •
        S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r := by
  let scale1 : ℝ := ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2)
  have hsc : scale1⁻¹ * scale1 = 1 := inv_mul_cancel₀ (by positivity)
  ext x
  simp only [leftResSpline_apply, ContinuousMap.sub_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, S.leftSpline_apply, S.leftResFun_of_nonneg r x.2.1, S.knotSpline_zero]
  congr 1
  by_cases hmem : (x : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
      ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1)
  · rw [S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩ (S.leftSpline r) _ _ x hmem,
      S.leftSpline_apply]
    dsimp only
    rw [Nat.cast_zero, zero_mul, sub_zero,
      show (x : ℝ) / S.dyadicStep 1 = (2 : ℝ) ^ S.refinementExp * (x : ℝ) by
        rw [div_eq_mul_inv, S.inv_step_one, mul_comm]]
    linear_combination
      (((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) *
        dyadicHermiteSpline m S.refinementExp (S.leftJets r)
          ((2 : ℝ) ^ S.refinementExp * (x : ℝ))) * hsc.symm
  · rw [S.cellDilate_apply_of_not_mem 1 ⟨0, pow_pos (by norm_num) _⟩ (S.leftSpline r) _ _ x hmem,
      mul_zero]
    have hgt : S.dyadicStep 1 < (x : ℝ) := by
      rw [Set.mem_Icc, Nat.cast_zero, zero_mul, zero_add, one_mul] at hmem
      exact lt_of_not_ge fun h ↦ hmem ⟨x.2.1, h⟩
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp * (x : ℝ) := by
      have := mul_le_mul_of_nonneg_left hgt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp)
      rw [S.two_pow_K_mul_step_one] at this; exact this
    rw [S.leftSpline_eq_zero_of_half_le r (by linarith), mul_zero]

/-- `S.leftResFun r` agrees globally on `ℝ` with a level-`(2 * K)` dyadic Hermite spline whose
endpoint jets at `0` and `1` vanish. -/
theorem leftResFun_exists_dyadicHermite (r : Fin (m + 1)) :
    ∃ jets : Fin (2 ^ (2 * S.refinementExp) + 1) → Fin (m + 1) → ℝ,
      jets ⟨0, Nat.succ_pos _⟩ = 0 ∧
      jets ⟨2 ^ (2 * S.refinementExp), Nat.lt_succ_self _⟩ = 0 ∧
      ∀ x : ℝ, dyadicHermiteSpline m (2 * S.refinementExp) jets x = S.leftResFun r x := by
  have hmem1 : (S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule 1 := by
    rw [S.leftResSpline_eq_sub_knotSpline r, map_sub, map_smul]
    refine Submodule.sub_mem _ (S.mraSubmodule_mono (Nat.zero_le 1) (by
        rw [mraSubmodule_def]
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩
          (by rw [S.knotSubmodule_zero_zero, S.leftEdgeSubmodule_def]
              exact Submodule.subset_span ⟨r, rfl⟩))))
      (Submodule.smul_mem _ _ (by
        rw [mraSubmodule_def]
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩
          (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))))
  have hmemH := S.mraSubmodule_le_dyadicHermiteSubmodule 1 hmem1
  rw [show S.refinementExp * (1 + 1) = 2 * S.refinementExp by ring,
    mem_dyadicHermiteSubmodule_iff] at hmemH
  rcases hmemH with ⟨jets, hjets⟩
  rw [dyadicHermiteToLp_apply] at hjets
  have hC := continuousMap_eq_of_toLp_eq_er hjets
  have hIcc : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      dyadicHermiteSpline m (2 * S.refinementExp) jets x = S.leftResFun r x := fun x hx ↦ by
    simpa [dyadicHermiteSplineC_apply] using
      congrArg (fun F : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ F ⟨x, hx⟩) hC
  have hcd_sp := contDiff_dyadicHermiteSpline m (2 * S.refinementExp) jets
  have hcd_lr := S.contDiff_leftResFun r
  have h01 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hjets0 : jets ⟨0, Nat.succ_pos _⟩ = 0 := by
    ext s; simp only [Pi.zero_apply]
    have hk := iteratedDeriv_dyadicHermiteSpline_knot m (2 * S.refinementExp) jets
      ⟨0, Nat.succ_pos _⟩ s
    simp only [Nat.cast_zero, zero_mul] at hk
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hm1 : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 0) := uniqueDiffOn_Icc (by norm_num)
    have h0_m1 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    rw [← hk, ← iteratedDerivWithin_eq_iteratedDeriv h01
        (hcd_sp.of_le (by exact_mod_cast Nat.le_of_lt_succ s.2)).contDiffAt h0_mem,
      iteratedDerivWithin_congr hIcc h0_mem,
      iteratedDerivWithin_eq_iteratedDeriv h01
        (hcd_lr.of_le (by exact_mod_cast Nat.le_of_lt_succ s.2)).contDiffAt h0_mem,
      ← iteratedDerivWithin_eq_iteratedDeriv hm1
        (hcd_lr.of_le (by exact_mod_cast Nat.le_of_lt_succ s.2)).contDiffAt h0_m1,
      iteratedDerivWithin_congr (s := Set.Icc (-1 : ℝ) 0) (g := fun _ ↦ (0 : ℝ))
        (fun y hy ↦ S.leftResFun_eq_zero_of_le_zero r hy.2) h0_m1,
      iteratedDerivWithin_eq_iteratedDeriv hm1 contDiff_const.contDiffAt h0_m1]
    exact iteratedDeriv_const_zero
  have hjets1 : jets ⟨2 ^ (2 * S.refinementExp), Nat.lt_succ_self _⟩ = 0 := by
    ext s; simp only [Pi.zero_apply]
    have hk := iteratedDeriv_dyadicHermiteSpline_knot m (2 * S.refinementExp) jets
      ⟨2 ^ (2 * S.refinementExp), Nat.lt_succ_self _⟩ s
    rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_zpow_neg_er] at hk
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hh1 : UniqueDiffOn ℝ (Set.Icc (1 / 2 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have h1_h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    rw [← hk, ← iteratedDerivWithin_eq_iteratedDeriv h01
        (hcd_sp.of_le (by exact_mod_cast Nat.le_of_lt_succ s.2)).contDiffAt h1_mem,
      iteratedDerivWithin_congr hIcc h1_mem,
      iteratedDerivWithin_eq_iteratedDeriv h01
        (hcd_lr.of_le (by exact_mod_cast Nat.le_of_lt_succ s.2)).contDiffAt h1_mem,
      ← iteratedDerivWithin_eq_iteratedDeriv hh1
        (hcd_lr.of_le (by exact_mod_cast Nat.le_of_lt_succ s.2)).contDiffAt h1_h1,
      iteratedDerivWithin_congr (s := Set.Icc (1 / 2 : ℝ) 1) (g := fun _ ↦ (0 : ℝ))
        (fun y hy ↦ S.leftResFun_eq_zero_of_half_le r hy.1) h1_h1,
      iteratedDerivWithin_eq_iteratedDeriv hh1 contDiff_const.contDiffAt h1_h1]
    exact iteratedDeriv_const_zero
  refine ⟨jets, hjets0, hjets1, fun x ↦ ?_⟩
  rcases le_total x 0 with hx0 | hx0
  · rw [dyadicHermiteSpline_eq_zero_of_le_zero hjets0 hx0, S.leftResFun_eq_zero_of_le_zero r hx0]
  · rcases le_total x 1 with hx1 | hx1
    · exact hIcc x ⟨hx0, hx1⟩
    · rw [dyadicHermiteSpline_eq_zero_of_one_le hjets1 hx1,
        S.leftResFun_eq_zero_of_half_le r (by linarith)]

/-- Left-edge residual subspace spanned by `S.leftResSpline r` (`r : Fin (m + 1)`). -/
def leftResSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
    (S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ)

/-- Definitional unfolding of `leftResSubmodule`. -/
theorem leftResSubmodule_def :
    S.leftResSubmodule =
      Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ) := by rfl

/-- The coarse left-edge subspace is contained in the sum of the fine left knot block and
`S.leftResSubmodule`. -/
theorem leftEdgeSubmodule_le_fineKnot_sup_leftRes :
    S.leftEdgeSubmodule ≤ S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩ ⊔ S.leftResSubmodule := by
  rw [S.leftEdgeSubmodule_def, Submodule.span_le]
  rintro _ ⟨r, rfl⟩; dsimp only
  let α : ℝ := ((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) *
    (((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2))⁻¹
  have heq : S.leftSpline r = α • S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r + S.leftResSpline r := by
    rw [S.leftResSpline_eq_sub_knotSpline r]; abel
  rw [heq, map_add, map_smul]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))
    (by rw [leftResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)

private theorem inner_leftFineKnot_of_first_cell (f H : C(Set.Icc (0 : ℝ) 1, ℝ))
    (s : Fin (m + 1))
    (hf : ∀ (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ∈ Set.Icc 0 (S.dyadicStep 1)),
      f x = H ⟨(2 : ℝ) ^ S.refinementExp * (x : ℝ),
        ⟨mul_nonneg (by positivity) hx.1, by
          calc (2 : ℝ) ^ S.refinementExp * (x : ℝ)
              ≤ (2 : ℝ) ^ S.refinementExp * S.dyadicStep 1 :=
                mul_le_mul_of_nonneg_left hx.2 (by positivity)
            _ = 1 := S.two_pow_K_mul_step_one⟩⟩) :
    ⟪f.toLp 2 unitIccComapMeasure ℝ,
      (S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
      (((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2))⁻¹ *
        ⟪H.toLp 2 unitIccComapMeasure ℝ, (S.leftSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ := by
  let scale1 : ℝ := ((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2)
  have hsc_pos : 0 < scale1 := by positivity
  have hsc_inv : (S.dyadicStep 1)⁻¹ = scale1 * scale1 := by rw [S.inv_step_one, S.scale_one_sq]
  have hstep_le : S.dyadicStep 1 ≤ 1 := by
    rw [S.dyadicStep_one, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [inner_toLp_unitIccComapMeasure, inner_toLp_unitIccComapMeasure, ← integral_const_mul]
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) := f * S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ s
  let G : C(Set.Icc (0 : ℝ) 1, ℝ) := scale1⁻¹ • (H * S.leftSpline s)
  exact integral_unitIcc_comp_affine_er le_rfl (S.dyadicStep_pos 1) hstep_le G F
    (fun x hx ↦ by
      simp only [F, G, ContinuousMap.mul_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        sub_zero]
      have hx' : (x : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
          ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1) := by simpa using hx
      rw [hf x hx, S.knotSpline_zero, S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩
        (S.leftSpline s) _ _ x hx']
      have harg1 : (x : ℝ) / S.dyadicStep 1 = (2 : ℝ) ^ S.refinementExp * (x : ℝ) := by
        rw [div_eq_mul_inv, S.inv_step_one, mul_comm]
      have harg2 : ((x : ℝ) - ((⟨0, pow_pos (by norm_num) _⟩ :
            Fin (2 ^ (S.refinementExp * 1))).1 : ℝ) * S.dyadicStep 1) / S.dyadicStep 1 =
          (2 : ℝ) ^ S.refinementExp * (x : ℝ) := by
        simp only [Nat.cast_zero, zero_mul, sub_zero]; exact harg1
      have hsub1 : ∀ (h1 h2), (⟨(x : ℝ) / S.dyadicStep 1, h1⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨(2 : ℝ) ^ S.refinementExp * (x : ℝ), h2⟩ := fun _ _ ↦ Subtype.ext harg1
      have hsub2 : ∀ (h1 h2), (⟨((x : ℝ) - ((⟨0, pow_pos (by norm_num) _⟩ :
            Fin (2 ^ (S.refinementExp * 1))).1 : ℝ) * S.dyadicStep 1) / S.dyadicStep 1, h1⟩ :
          Set.Icc (0 : ℝ) 1) = ⟨(2 : ℝ) ^ S.refinementExp * (x : ℝ), h2⟩ :=
        fun _ _ ↦ Subtype.ext harg2
      have hMxIcc : (2 : ℝ) ^ S.refinementExp * (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (by positivity) hx.1,
          (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans S.two_pow_K_mul_step_one.le⟩
      rw [hsub1 _ hMxIcc, hsub2 _ hMxIcc, hsc_inv]
      change _ * (scale1 * _) = (scale1 * scale1) * (scale1⁻¹ * _)
      field_simp [hsc_pos.ne'])
    (fun x hx ↦ by
      simp only [F, ContinuousMap.mul_apply, S.knotSpline_zero]
      have hx' : (x : ℝ) ∉ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
          ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1) := by simpa using hx
      rw [S.cellDilate_apply_of_not_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ x hx', mul_zero])

/-- The left-edge residual subspace lies inside `S.cellFineSubmodule`. -/
theorem leftResSubmodule_le_cellFineSubmodule : S.leftResSubmodule ≤ S.cellFineSubmodule := by
  rw [leftResSubmodule_def, Submodule.span_le]
  rintro _ ⟨r, rfl⟩; dsimp only
  have hmem_mra1 : (S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule 1 := by
    rw [S.leftResSpline_eq_sub_knotSpline r, map_sub, map_smul]
    refine Submodule.sub_mem _ (S.mraSubmodule_mono (Nat.zero_le 1) (by
        rw [mraSubmodule_def]
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩
          (by rw [S.knotSubmodule_zero_zero, S.leftEdgeSubmodule_def]
              exact Submodule.subset_span ⟨r, rfl⟩))))
      (Submodule.smul_mem _ _ (by
        rw [mraSubmodule_def]
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩
          (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))))
  have horth_left : ∀ v ∈ S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩,
      ⟪(S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
    intro v hv; rw [knotSubmodule_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪(S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨s, rfl⟩; dsimp only
    let P : Polynomial ℝ := hermiteUnitPoly m
      (fun q ↦ ((2 : ℝ) ^ (-(S.refinementExp : ℤ))) ^ q.1 * S.leftJets r ⟨0, Nat.succ_pos _⟩ q)
      (fun q ↦ ((2 : ℝ) ^ (-(S.refinementExp : ℤ))) ^ q.1 *
        S.leftJets r ⟨1, by have := S.four_le_two_pow_K; omega⟩ q)
    let pC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun u : Set.Icc (0 : ℝ) 1 ↦ P.eval (u : ℝ), P.continuous.comp continuous_subtype_val⟩
    let H : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      pC - ∑ q : Fin (m + 1), (iteratedDeriv q.1 P.eval 0) • S.leftSpline q
    have hsum_eq : ∑ q : Fin (m + 1), (iteratedDeriv q.1 P.eval 0) • S.leftSpline q =
        (((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ))) • S.leftSpline r := by
      have hterm : ∀ q : Fin (m + 1), iteratedDeriv q.1 P.eval 0 =
          if r = q then ((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) else 0 := fun q ↦ by
        simp only [P, iteratedDeriv_hermiteUnitPoly_zero, S.leftJets_zero]
        split_ifs with hrq
        · subst hrq; rw [mul_one, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
        · rw [mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_eq_single r (fun q _ hne ↦ by simp [hne.symm])
        (fun h ↦ (h (Finset.mem_univ r)).elim)]
      simp
    rw [S.inner_leftFineKnot_of_first_cell (S.leftResSpline r) H s fun x hx ↦ by
      simp only [H, hsum_eq, ContinuousMap.sub_apply, ContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, pC, ContinuousMap.coe_mk, leftResSpline_apply,
        S.leftResFun_of_nonneg r x.2.1, S.leftSpline_apply]
      congr 1
      have hx' : (x : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
          (((0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ))) := by
        simpa [S.dyadicStep_one] using hx
      rw [dyadicHermiteSpline_on_cell m S.refinementExp (S.leftJets r)
        (pow_pos (by norm_num) _) hx']
      simp only [P, Nat.cast_zero, sub_zero]]
    have hH_toLp : H.toLp 2 unitIccComapMeasure ℝ =
        pC.toLp 2 unitIccComapMeasure ℝ -
          ∑ q : Fin (m + 1), (iteratedDeriv q.1 P.eval 0) •
            dyadicHermiteToLp m S.refinementExp (S.leftJets q) := by
      simp only [H, map_sub, map_sum, map_smul, S.leftSpline_toLp]
    rw [hH_toLp, S.leftSpline_toLp,
      S.inner_poly_sub_leftEdge P (natDegree_hermiteUnitPoly_le m _ _) s, mul_zero]
  have horth_right : ∀ v ∈ S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩,
      ⟪(S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
    intro v hv; rw [knotSubmodule_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪(S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨s, rfl⟩; dsimp only
    refine inner_toLp_eq_zero_of_mul_eq_zero_er fun x ↦ ?_
    rcases le_total (1 / 2 : ℝ) (x : ℝ) with hx | hx
    · rw [leftResSpline_apply, S.leftResFun_eq_zero_of_half_le r hx, zero_mul]
    · rw [S.knotSpline_last]
      have hlt : (x : ℝ) < ((2 ^ (S.refinementExp * 1) - 1 : ℕ) : ℝ) * S.dyadicStep 1 := by
        have h4 := S.four_le_two_pow_K
        have h1 : (2 ^ S.refinementExp : ℝ) < 2 * ((2 ^ (S.refinementExp * 1) - 1 : ℕ) : ℝ) := by
          rw [mul_one]
          exact_mod_cast (by omega : 2 ^ S.refinementExp < 2 * (2 ^ S.refinementExp - 1))
        have h2 := mul_lt_mul_of_pos_right h1 (S.dyadicStep_pos 1)
        rw [S.two_pow_K_mul_step_one] at h2; linarith
      rw [S.cellDilate_apply_of_not_mem 1 _ _ _ _ x (fun h ↦ not_lt_of_ge h.1 hlt), mul_zero]
  exact S.mem_cellFineSubmodule_of_mem_mraOne_of_orth hmem_mra1 horth_left horth_right

private theorem bubbleSubmodule_orth_leftFineKnot :
    ∀ b ∈ S.bubbleSubmodule, ∀ v ∈ S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩, ⟪b, v⟫_ℝ = 0 := by
  intro b hb v hv
  rcases S.mem_bubbleSubmodule_exists_jets hb with ⟨jets, ⟨h0, _, rfl, _, _⟩, _⟩
  rw [knotSubmodule_def] at hv
  refine Submodule.span_induction (p := fun w _ ↦
      ⟪dyadicHermiteToLp m S.refinementExp jets, w⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
  rintro _ ⟨s, rfl⟩; dsimp only
  let P : Polynomial ℝ := hermiteUnitPoly m 0
    (fun q ↦ ((2 : ℝ) ^ (-(S.refinementExp : ℤ))) ^ q.1 *
      jets ⟨1, by have := S.four_le_two_pow_K; omega⟩ q)
  let pC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u : Set.Icc (0 : ℝ) 1 ↦ P.eval (u : ℝ), P.continuous.comp continuous_subtype_val⟩
  rw [dyadicHermiteToLp_apply, S.inner_leftFineKnot_of_first_cell _ pC s fun x hx ↦ by
    have hx' : (x : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
        (((0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ))) := by
      simpa [S.dyadicStep_one] using hx
    rw [dyadicHermiteSplineC_apply,
      dyadicHermiteSpline_on_cell m S.refinementExp jets (pow_pos (by norm_num) _) hx']
    simp only [pC, ContinuousMap.coe_mk, P, Nat.cast_zero, sub_zero]
    congr 2; ext q
    have h0q := congrFun h0 q
    simp only [Pi.zero_apply] at h0q ⊢
    rw [h0q, mul_zero]]
  rw [S.inner_poly_leftSpline_of_zero_jet P (natDegree_hermiteUnitPoly_le m _ _)
    (fun q ↦ by simp [P, iteratedDeriv_hermiteUnitPoly_zero]) s, mul_zero]

/-- `S.leftResSubmodule` is orthogonal to `S.bubbleSubmodule`. -/
theorem leftResSubmodule_orth_bubbleSubmodule :
    ∀ u ∈ S.leftResSubmodule, ∀ v ∈ S.bubbleSubmodule, ⟪u, v⟫_ℝ = 0 := by
  intro u hu v hv; rw [leftResSubmodule_def] at hu
  refine Submodule.span_induction (p := fun w _ ↦ ⟪w, v⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hu
  rintro _ ⟨r, rfl⟩; dsimp only
  rw [S.leftResSpline_eq_sub_knotSpline r, map_sub, map_smul, inner_sub_left, inner_smul_left]
  have h1 : ⟪(S.leftSpline r).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 ((S.mem_bubbleSubmodule_iff v).1 hv).2 _
      (Submodule.mem_sup_left
        (by rw [S.leftEdgeSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))
  have h2 : ⟪(S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact S.bubbleSubmodule_orth_leftFineKnot v hv _
      (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)
  rw [h1, h2, mul_zero, sub_zero]

/-- Linear independence of the left-edge residual splines in `L^2([0, 1])`. -/
theorem linearIndependent_leftResSpline_toLp :
    LinearIndependent ℝ (fun r : Fin (m + 1) ↦
      (S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hC : ∑ r : Fin (m + 1), c r • S.leftResSpline r = 0 :=
    continuousMap_eq_of_toLp_eq_er (by simpa only [map_sum, map_smul, map_zero] using hc)
  let P : Fin (m + 1) → Polynomial ℝ := fun r ↦ hermiteUnitPoly m
    (fun q ↦ ((2 : ℝ) ^ (-(S.refinementExp : ℤ))) ^ q.1 * S.leftJets r ⟨0, Nat.succ_pos _⟩ q)
    (fun q ↦ ((2 : ℝ) ^ (-(S.refinementExp : ℤ))) ^ q.1 *
      S.leftJets r ⟨1, by have := S.four_le_two_pow_K; omega⟩ q)
  let Q : Polynomial ℝ := ∑ r : Fin (m + 1), c r • P r
  have hQ_eval_eq : ∀ t : ℝ, Q.eval t = ∑ r : Fin (m + 1), c r * (P r).eval t := fun t ↦ by
    change Polynomial.evalRingHom t (∑ r : Fin (m + 1), c r • P r) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp [Polynomial.eval_smul]
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
    ((Set.Icc_infinite (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)).mono fun u hu ↦ by
      let xVal : ℝ := u * S.dyadicStep 1
      have hstep_pos := S.dyadicStep_pos 1
      have hstep_le : S.dyadicStep 1 ≤ 1 := by
        rw [S.dyadicStep_one, zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hxIcc : xVal ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (by linarith [hu.1]) hstep_pos.le,
          (mul_le_mul_of_nonneg_right hu.2 hstep_pos.le).trans (by simpa using hstep_le)⟩
      have hCx := congrArg (fun F : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ F ⟨xVal, hxIcc⟩) hC
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ContinuousMap.zero_apply, leftResSpline_apply] at hCx
      have hMx : (2 : ℝ) ^ S.refinementExp * xVal = u := by
        dsimp only [xVal]; rw [mul_left_comm, S.two_pow_K_mul_step_one, mul_one]
      have hx_cell : xVal ∈ Set.Icc (((0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
          (((0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ))) := by
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, ← S.dyadicStep_one]
        exact ⟨hxIcc.1, (mul_le_mul_of_nonneg_right hu.2 hstep_pos.le).trans (by simp)⟩
      change Q.eval u = 0
      rw [hQ_eval_eq u, ← hCx]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg (c r * ·) ?_
      rw [S.leftResFun_of_nonneg r hxIcc.1, hMx, S.leftSpline_eq_zero_of_half_le r hu.1,
        mul_zero, sub_zero,
        dyadicHermiteSpline_on_cell m S.refinementExp (S.leftJets r) (pow_pos (by norm_num) _)
          hx_cell]
      simp only [P, Nat.cast_zero, sub_zero, hMx])
  intro s
  have hd := congrArg (fun p : Polynomial ℝ ↦ iteratedDeriv s.1 p.eval 0) hQ0
  have hQ_fun : Q.eval = ∑ r : Fin (m + 1), fun t : ℝ ↦ c r * (P r).eval t := by
    ext t; simp [hQ_eval_eq t]
  rw [hQ_fun, iteratedDeriv_sum (fun r _ ↦
    (contDiff_const.mul (contDiff_poly_eval_er (P r) s.1)).contDiffAt)] at hd
  simp only [iteratedDeriv_const_mul_field, P, iteratedDeriv_hermiteUnitPoly_zero,
    S.leftJets_zero] at hd
  rw [show (0 : Polynomial ℝ).eval = (0 : ℝ → ℝ) by ext; simp, iteratedDeriv_const_zero,
    Finset.sum_eq_single s (fun r _ hne ↦ by simp [hne])
      (fun h ↦ (h (Finset.mem_univ s)).elim)] at hd
  simp only [↓reduceIte, mul_one] at hd
  exact mul_right_cancel₀ (by positivity : ((2 : ℝ) ^ (-(S.refinementExp : ℤ))) ^ s.1 ≠ 0)
    (by rw [zero_mul]; exact hd)

/-- Exact dimension of `S.leftResSubmodule`. -/
@[simp]
theorem finrank_leftResSubmodule : Module.finrank ℝ S.leftResSubmodule = m + 1 := by
  rw [leftResSubmodule_def, finrank_span_eq_card S.linearIndependent_leftResSpline_toLp,
    Fintype.card_fin]

/-- Right-edge residual spline defined by reflecting `S.leftResSpline r` with sign `(-1) ^ r`. -/
def rightResSpline (r : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ((-1 : ℝ) ^ r.1) • reflectUnitIccC (S.leftResSpline r)

/-- Definitional unfolding of `rightResSpline`. -/
theorem rightResSpline_def (r : Fin (m + 1)) :
    S.rightResSpline r = ((-1 : ℝ) ^ r.1) • reflectUnitIccC (S.leftResSpline r) := by rfl

/-- Pointwise evaluation of `S.rightResSpline r`. -/
@[simp]
theorem rightResSpline_apply (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1) :
    S.rightResSpline r x = (-1 : ℝ) ^ r.1 * S.leftResFun r (1 - (x : ℝ)) := by
  simp [rightResSpline_def, reflectUnitIccC_apply]

/-- Right-edge residual subspace spanned by `S.rightResSpline r` (`r : Fin (m + 1)`). -/
def rightResSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
    (S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ)

/-- Definitional unfolding of `rightResSubmodule`. -/
theorem rightResSubmodule_def :
    S.rightResSubmodule =
      Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
        (S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ) := by rfl

private theorem reflectUnitIccC_leftFineKnot (r : Fin (m + 1)) :
    ((-1 : ℝ) ^ r.1) • reflectUnitIccC (S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r) =
      S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ r := by
  let km : Fin (2 ^ (S.refinementExp * 1)) :=
    ⟨2 ^ (S.refinementExp * 1) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos⟩
  have hkm_cast : (km.1 : ℝ) * S.dyadicStep 1 = 1 - S.dyadicStep 1 := by
    dsimp only [km]; rw [mul_one, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, sub_mul, S.two_pow_K_mul_step_one, one_mul]
  have hkm1_cast : ((km.1 : ℝ) + 1) * S.dyadicStep 1 = 1 := by
    rw [add_mul, one_mul, hkm_cast]; ring
  ext x
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, reflectUnitIccC_apply,
    S.knotSpline_zero, S.knotSpline_last]
  have hiff : 1 - (x : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * S.dyadicStep 1)
      ((((0 : ℕ) : ℝ) + 1) * S.dyadicStep 1) ↔
      (x : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep 1) (((km.1 : ℝ) + 1) * S.dyadicStep 1) := by
    rw [Set.mem_Icc, Set.mem_Icc, hkm_cast, hkm1_cast]
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hx : (x : ℝ) ∈ Set.Icc ((km.1 : ℝ) * S.dyadicStep 1) (((km.1 : ℝ) + 1) * S.dyadicStep 1)
  · rw [S.cellDilate_apply_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ _ (hiff.2 hx),
      S.cellDilate_apply_mem 1 km _ _ _ x hx, S.rightSpline_eq_smul_reflect r]
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, reflectUnitIccC_apply]
    rw [mul_left_comm]; congr 2; congr 1; apply Subtype.ext; dsimp only
    rw [Nat.cast_zero, zero_mul, sub_zero, hkm_cast]
    field_simp [(S.dyadicStep_pos 1).ne']; ring
  · rw [S.cellDilate_apply_of_not_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ _ (mt hiff.1 hx),
      S.cellDilate_apply_of_not_mem 1 km _ _ _ x hx, mul_zero]

/-- Reflection `reflectUnitIccL2` maps `S.leftResSubmodule` onto `S.rightResSubmodule`. -/
theorem reflectUnitIccL2_map_leftRes :
    S.leftResSubmodule.map reflectUnitIccL2.toLinearMap = S.rightResSubmodule := by
  rw [leftResSubmodule_def, rightResSubmodule_def, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    change reflectUnitIccL2 ((S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ) ∈ _
    rw [reflectUnitIccL2_toLp]
    have hsign : (reflectUnitIccC (S.leftResSpline r)).toLp 2 unitIccComapMeasure ℝ =
        ((-1 : ℝ) ^ r.1) • (S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ := by
      rw [S.rightResSpline_def, map_smul, smul_smul, ← mul_pow,
        show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_smul]
    rw [hsign]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rintro _ ⟨r, rfl⟩; dsimp only
    rw [S.rightResSpline_def, map_smul, ← reflectUnitIccL2_toLp]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ, ⟨r, rfl⟩, rfl⟩)

/-- Reflection `reflectUnitIccL2` maps `S.leftEdgeSubmodule` onto `S.rightEdgeSubmodule`. -/
theorem reflectUnitIccL2_map_leftEdge :
    S.leftEdgeSubmodule.map reflectUnitIccL2.toLinearMap = S.rightEdgeSubmodule := by
  rw [S.leftEdgeSubmodule_def, S.rightEdgeSubmodule_def, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    change reflectUnitIccL2 ((S.leftSpline r).toLp 2 unitIccComapMeasure ℝ) ∈ _
    rw [reflectUnitIccL2_toLp]
    have hsign : (reflectUnitIccC (S.leftSpline r)).toLp 2 unitIccComapMeasure ℝ =
        ((-1 : ℝ) ^ r.1) • (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ := by
      rw [S.rightSpline_eq_smul_reflect r, map_smul, smul_smul, ← mul_pow,
        show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_smul]
    rw [hsign]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rintro _ ⟨r, rfl⟩; dsimp only
    rw [S.rightSpline_eq_smul_reflect r, map_smul, ← reflectUnitIccL2_toLp]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(S.leftSpline r).toLp 2 unitIccComapMeasure ℝ, ⟨r, rfl⟩, rfl⟩)

/-- Reflection `reflectUnitIccL2` maps the fine left knot block onto the fine right knot block. -/
theorem reflectUnitIccL2_map_leftFineKnot :
    (S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩).map reflectUnitIccL2.toLinearMap =
      S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ := by
  rw [knotSubmodule_def, knotSubmodule_def, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    change reflectUnitIccL2
      ((S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r).toLp 2 unitIccComapMeasure ℝ) ∈ _
    rw [reflectUnitIccL2_toLp]
    have hsign : (reflectUnitIccC (S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r)).toLp 2
        unitIccComapMeasure ℝ =
        ((-1 : ℝ) ^ r.1) •
          (S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ r).toLp 2
            unitIccComapMeasure ℝ := by
      rw [← S.reflectUnitIccC_leftFineKnot r, map_smul, smul_smul, ← mul_pow,
        show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_smul]
    rw [hsign]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rintro _ ⟨r, rfl⟩; dsimp only
    rw [← S.reflectUnitIccC_leftFineKnot r, map_smul, ← reflectUnitIccL2_toLp]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(S.knotSpline 1 ⟨0, Nat.succ_pos _⟩ r).toLp 2
        unitIccComapMeasure ℝ, ⟨r, rfl⟩, rfl⟩)

/-- Reflection `reflectUnitIccL2` preserves `S.bubbleSubmodule`. -/
theorem reflectUnitIccL2_mem_bubbleSubmodule {u : Lp ℝ 2 unitIccComapMeasure}
    (hu : u ∈ S.bubbleSubmodule) : reflectUnitIccL2 u ∈ S.bubbleSubmodule := by
  rcases S.mem_bubbleSubmodule_exists_jets hu with ⟨jets, ⟨h0, h1, rfl, _, _⟩, _⟩
  rw [S.mem_bubbleSubmodule_iff]
  refine ⟨(S.mem_zeroJetSubmodule_iff _).2 ⟨reflectJets m S.refinementExp jets, ?_, ?_, ?_⟩, ?_⟩
  · ext s; simp [reflectJets_apply, h1]
  · ext s
    have h0s := congrFun h0 s
    simp only [reflectJets_apply, Nat.sub_self, Pi.zero_apply] at h0s ⊢
    rw [h0s, mul_zero]
  · rw [dyadicHermiteToLp_apply, dyadicHermiteToLp_apply, reflectUnitIccL2_toLp]; congr 1
    ext x; simp [reflectUnitIccC_apply, dyadicHermiteSplineC_apply, dyadicHermiteSpline_reflect]
  · rw [Submodule.mem_orthogonal]; intro w hw
    have hw_ref : reflectUnitIccL2 w ∈ S.leftEdgeSubmodule ⊔ S.rightEdgeSubmodule := by
      rcases Submodule.mem_sup.1 hw with ⟨wL, hwL, wR, hwR, rfl⟩
      rw [map_add]
      have hwL_mem : reflectUnitIccL2 wL ∈ S.rightEdgeSubmodule := by
        rw [← S.reflectUnitIccL2_map_leftEdge]; exact ⟨wL, hwL, rfl⟩
      have hwR_mem : reflectUnitIccL2 wR ∈ S.leftEdgeSubmodule := by
        rw [S.rightEdgeSubmodule_def] at hwR
        refine Submodule.span_induction (p := fun z _ ↦ reflectUnitIccL2 z ∈ S.leftEdgeSubmodule)
          ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
          (fun _ _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ h1) hwR
        rintro _ ⟨r, rfl⟩; dsimp only
        rw [S.rightSpline_eq_smul_reflect r, map_smul, map_smul, reflectUnitIccL2_toLp,
          reflectUnitIccC_reflectUnitIccC]
        exact Submodule.smul_mem _ _
          (by rw [S.leftEdgeSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)
      rw [add_comm]
      exact Submodule.add_mem_sup hwR_mem hwL_mem
    have hback : reflectUnitIccL2 (reflectUnitIccL2 (dyadicHermiteToLp m S.refinementExp jets)) =
        dyadicHermiteToLp m S.refinementExp jets := by
      rw [dyadicHermiteToLp_apply, reflectUnitIccL2_toLp, reflectUnitIccL2_toLp,
        reflectUnitIccC_reflectUnitIccC]
    rw [← reflectUnitIccL2.inner_map_map w _, hback]
    exact (Submodule.mem_orthogonal _ _).1 ((S.mem_bubbleSubmodule_iff _).1 hu).2 _ hw_ref

/-- Exact decomposition expressing `S.rightResSpline r` as the difference of the coarse right
spline and the rescaled fine right knot spline. -/
theorem rightResSpline_eq_sub_knotSpline (r : Fin (m + 1)) :
    S.rightResSpline r = S.rightSpline r -
      (((2 : ℝ) ^ S.refinementExp) ^ (-(r.1 : ℤ)) *
        (((2 : ℝ) ^ (S.refinementExp : ℝ)) ^ (((1 : ℕ) : ℝ) / 2))⁻¹) •
        S.knotSpline 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ r := by
  rw [S.rightResSpline_def, S.leftResSpline_eq_sub_knotSpline r, reflectUnitIccC_sub_er,
    reflectUnitIccC_smul, smul_sub, smul_comm ((-1 : ℝ) ^ r.1), S.rightSpline_eq_smul_reflect r,
    S.reflectUnitIccC_leftFineKnot r]

/-- The coarse right-edge subspace is contained in the sum of the fine right knot block and
`S.rightResSubmodule`. -/
theorem rightEdgeSubmodule_le_fineKnot_sup_rightRes :
    S.rightEdgeSubmodule ≤
      S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩ ⊔ S.rightResSubmodule := by
  rw [← S.reflectUnitIccL2_map_leftEdge, ← S.reflectUnitIccL2_map_leftFineKnot,
    ← S.reflectUnitIccL2_map_leftRes, ← Submodule.map_sup]
  exact Submodule.map_mono S.leftEdgeSubmodule_le_fineKnot_sup_leftRes

/-- The right-edge residual subspace lies inside `S.cellFineSubmodule`. -/
theorem rightResSubmodule_le_cellFineSubmodule : S.rightResSubmodule ≤ S.cellFineSubmodule := by
  rw [rightResSubmodule_def, Submodule.span_le]
  rintro _ ⟨r, rfl⟩; dsimp only
  have hmem_mra1 : (S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ ∈ S.mraSubmodule 1 := by
    rw [S.rightResSpline_eq_sub_knotSpline r, map_sub, map_smul]
    refine Submodule.sub_mem _ (S.mraSubmodule_mono (Nat.zero_le 1) (by
        rw [mraSubmodule_def]
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨1, by simp⟩
          (by rw [S.knotSubmodule_zero_one, S.rightEdgeSubmodule_def]
              exact Submodule.subset_span ⟨r, rfl⟩))))
      (Submodule.smul_mem _ _ (by
        rw [mraSubmodule_def]
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem _
          (by rw [knotSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩))))
  have horth_right : ∀ v ∈ S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩,
      ⟪(S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
    intro v hv; rw [← S.reflectUnitIccL2_map_leftFineKnot] at hv
    rcases hv with ⟨v₀, hv₀, rfl⟩
    rw [S.rightResSpline_def, map_smul, ← reflectUnitIccL2_toLp, inner_smul_left]
    change (starRingEnd ℝ) ((-1 : ℝ) ^ r.1) *
      ⟪reflectUnitIccL2 _, reflectUnitIccL2 v₀⟫_ℝ = 0
    rw [reflectUnitIccL2.inner_map_map,
      S.cellFineSubmodule_orth_leftFineKnot _ (S.leftResSubmodule_le_cellFineSubmodule
        (by rw [leftResSubmodule_def]; exact Submodule.subset_span ⟨r, rfl⟩)) v₀ hv₀, mul_zero]
  have horth_left : ∀ v ∈ S.knotSubmodule 1 ⟨0, Nat.succ_pos _⟩,
      ⟪(S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ, v⟫_ℝ = 0 := by
    intro v hv; rw [knotSubmodule_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪(S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ, w⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hv
    rintro _ ⟨s, rfl⟩; dsimp only
    refine inner_toLp_eq_zero_of_mul_eq_zero_er fun x ↦ ?_
    rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
    · rw [rightResSpline_apply, S.leftResFun_eq_zero_of_half_le r (by linarith), mul_zero, zero_mul]
    · rw [S.knotSpline_zero]
      have hgt : S.dyadicStep 1 < (x : ℝ) := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ S.refinementExp := by exact_mod_cast S.four_le_two_pow_K
        have := mul_le_mul_of_nonneg_right h4 (S.dyadicStep_pos 1).le
        rw [S.two_pow_K_mul_step_one] at this; linarith
      rw [S.cellDilate_apply_of_not_mem 1 ⟨0, pow_pos (by norm_num) _⟩ _ _ _ x
        (fun h ↦ by
          simp only [Set.mem_Icc, Nat.cast_zero, zero_mul, zero_add, one_mul] at h; linarith),
        mul_zero]
  exact S.mem_cellFineSubmodule_of_mem_mraOne_of_orth hmem_mra1 horth_left horth_right

/-- `S.rightResSubmodule` is orthogonal to `S.bubbleSubmodule`. -/
theorem rightResSubmodule_orth_bubbleSubmodule :
    ∀ u ∈ S.rightResSubmodule, ∀ v ∈ S.bubbleSubmodule, ⟪u, v⟫_ℝ = 0 := by
  intro u hu v hv; rw [← S.reflectUnitIccL2_map_leftRes] at hu
  rcases hu with ⟨u₀, hu₀, rfl⟩
  have hv_ref : reflectUnitIccL2 v ∈ S.bubbleSubmodule := S.reflectUnitIccL2_mem_bubbleSubmodule hv
  have hv_inv : reflectUnitIccL2 (reflectUnitIccL2 v) = v := by
    rcases S.mem_bubbleSubmodule_exists_jets hv with ⟨jets, ⟨_, _, rfl, _, _⟩, _⟩
    rw [dyadicHermiteToLp_apply, reflectUnitIccL2_toLp, reflectUnitIccL2_toLp,
      reflectUnitIccC_reflectUnitIccC]
  change ⟪reflectUnitIccL2 u₀, v⟫_ℝ = 0
  rw [← hv_inv, reflectUnitIccL2.inner_map_map]
  exact S.leftResSubmodule_orth_bubbleSubmodule u₀ hu₀ _ hv_ref

/-- `S.leftResSubmodule` and `S.rightResSubmodule` are orthogonal (disjoint half-interval
supports). -/
theorem leftResSubmodule_orth_rightResSubmodule :
    ∀ u ∈ S.leftResSubmodule, ∀ v ∈ S.rightResSubmodule, ⟪u, v⟫_ℝ = 0 := by
  rw [leftResSubmodule_def, rightResSubmodule_def]
  refine span_orth_of_gen_er fun r s ↦ inner_toLp_eq_zero_of_mul_eq_zero_er fun x ↦ ?_
  rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
  · rw [rightResSpline_apply, S.leftResFun_eq_zero_of_half_le s (by linarith), mul_zero, mul_zero]
  · rw [leftResSpline_apply, S.leftResFun_eq_zero_of_half_le r hx, zero_mul]

/-- Linear independence of the right-edge residual splines in `L^2([0, 1])`. -/
theorem linearIndependent_rightResSpline_toLp :
    LinearIndependent ℝ (fun r : Fin (m + 1) ↦
      (S.rightResSpline r).toLp 2 unitIccComapMeasure ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hL : ∑ r : Fin (m + 1), (c r * (-1 : ℝ) ^ r.1) •
      (S.leftResSpline r).toLp 2 unitIccComapMeasure ℝ = 0 := by
    have hmap := congrArg reflectUnitIccL2 hc
    rw [map_sum, map_zero] at hmap
    refine Eq.trans ?_ hmap
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [S.rightResSpline_def, map_smul, map_smul, map_smul, reflectUnitIccL2_toLp,
      reflectUnitIccC_reflectUnitIccC, smul_smul]
  have hzero := (Fintype.linearIndependent_iff.1 S.linearIndependent_leftResSpline_toLp) _ hL
  intro r
  exact mul_right_cancel₀ (pow_ne_zero r.1 (by norm_num : (-1 : ℝ) ≠ 0))
    (by rw [zero_mul]; exact hzero r)

/-- Exact dimension of `S.rightResSubmodule`. -/
@[simp]
theorem finrank_rightResSubmodule : Module.finrank ℝ S.rightResSubmodule = m + 1 := by
  rw [rightResSubmodule_def, finrank_span_eq_card S.linearIndependent_rightResSpline_toLp,
    Fintype.card_fin]

/-- The coarse bubble subspace lies inside `S.cellFineSubmodule`. -/
theorem bubbleSubmodule_le_cellFineSubmodule : S.bubbleSubmodule ≤ S.cellFineSubmodule := by
  intro b hb
  have hmem1 : b ∈ S.mraSubmodule 1 :=
    S.mraSubmodule_mono (Nat.zero_le 1) (by
      rw [mraSubmodule_def]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨0, by positivity⟩
        (by rw [S.cellBubbleSubmodule_zero_zero]; exact hb)))
  have horth_right : ∀ v ∈ S.knotSubmodule 1 ⟨2 ^ (S.refinementExp * 1), Nat.lt_succ_self _⟩,
      ⟪b, v⟫_ℝ = 0 := by
    intro v hv; rw [← S.reflectUnitIccL2_map_leftFineKnot] at hv
    rcases hv with ⟨v₀, hv₀, rfl⟩
    have hb_ref : reflectUnitIccL2 b ∈ S.bubbleSubmodule :=
      S.reflectUnitIccL2_mem_bubbleSubmodule hb
    have hb_inv : reflectUnitIccL2 (reflectUnitIccL2 b) = b := by
      rcases S.mem_bubbleSubmodule_exists_jets hb with ⟨jets, ⟨_, _, rfl, _, _⟩, _⟩
      rw [dyadicHermiteToLp_apply, reflectUnitIccL2_toLp, reflectUnitIccL2_toLp,
        reflectUnitIccC_reflectUnitIccC]
    change ⟪b, reflectUnitIccL2 v₀⟫_ℝ = 0
    rw [← hb_inv, reflectUnitIccL2.inner_map_map]
    exact S.bubbleSubmodule_orth_leftFineKnot _ hb_ref v₀ hv₀
  exact S.mem_cellFineSubmodule_of_mem_mraOne_of_orth hmem1
    (S.bubbleSubmodule_orth_leftFineKnot b hb) horth_right

end OrthogonalSplineSeed

end PaperLib.MeasureTheory

end
