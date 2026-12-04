/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.CompactSmooth
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.MellinTransform

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UniformSpace.Compact

/-!
# Group Actions, Character Multiplication, and Isotypic Projectors

Jointly continuous left-translation actions on `ExpDecaySchwartz I` and `CompactSmoothSub K Γ`,
their Fourier–Mellin intertwiners with character multiplication on `AnalyticRapidDecay I` and
`RapidDecaySeq Γ`, and the spectral `ω`-isotypic projectors on `CompactSmoothSub K Γ`.

## Main declarations

* `ExpDecaySchwartz.leftTranslateCLM`, `leftTranslateCLE`, `seminorm_leftTranslateCLM_le`,
  `continuous_leftTranslate`: jointly continuous action of `ℝ≥0ˣ` on `ExpDecaySchwartz I`.
* `AnalyticRapidDecay.charMulCLM`, `charMulCLE`, `mellinCLM_leftTranslate`: character
  multiplication on `AnalyticRapidDecay I` intertwined by `mellinCLM`.
* `RapidDecaySeq.charMulCLM`, `charMulCLM_extendByZero`, `continuous_charMul`,
  `compactInvFourierCLE_leftTranslateCLM_eq`: character multiplication on `RapidDecaySeq Γ`.
* `CompactSmoothSub.leftTranslateCLE`, `leftTranslateCLM_monoCLM`, `continuous_leftTranslate`:
  jointly continuous action of `K` on `CompactSmoothSub K Γ`.
* `CompactSmoothSub.isotypicProjCLM`, `isotypicProjCLM_apply_eq_integral`, `isotypicProjCLM_idem`,
  `isotypicProjCLM_comp_of_ne`, `isotypicProjCLM_monoCLM`, `isotypicProjCLM_leftTranslateCLM`:
  spectral `ω`-isotypic projectors on `CompactSmoothSub K Γ`.

## Source correspondence

Self-contained action and projector infrastructure for modulated-group Schwartz–Bruhat spaces.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators NNReal Real SchwartzMap

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Left-translation action on `ExpDecaySchwartz I` -/

namespace ExpDecaySchwartz

variable {I : Set ℝ}

private lemma inv_mul_expPosReal (t₀ : ℝ≥0ˣ) (w : ℝ) :
    t₀⁻¹ * expPosReal w = expPosReal (w - Real.log ((t₀ : ℝ≥0) : ℝ)) := by
  conv_lhs => rw [← expPosReal_log t₀]
  rw [← expPosReal_neg, ← expPosReal_add, neg_add_eq_sub]

private lemma iteratedDeriv_weight_shift (a : I) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) (n : ℕ)
    (u : ℝ) :
    iteratedDeriv n (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) * f (t₀⁻¹ * expPosReal w)) u =
      (Real.exp (a.1 * Real.log ((t₀ : ℝ≥0) : ℝ)) : ℂ) *
        iteratedDeriv n (weightSchwartz a f : ℝ → ℂ) (u - Real.log ((t₀ : ℝ≥0) : ℝ)) := by
  set v : ℝ := Real.log ((t₀ : ℝ≥0) : ℝ)
  have hfun : (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) * f (t₀⁻¹ * expPosReal w)) =
      fun w : ℝ ↦ (Real.exp (a.1 * v) : ℂ) * (weightSchwartz a f : ℝ → ℂ) (w - v) := by
    ext w
    rw [inv_mul_expPosReal, weightSchwartz_apply, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, show a.1 * v + a.1 * (w - v) = a.1 * w by ring]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const]

private lemma norm_pow_mul_iteratedDeriv_weight_sub_le (a : I) (f : ExpDecaySchwartz I) (v : ℝ)
    (k n : ℕ) (u : ℝ) :
    ‖u‖ ^ k * ‖iteratedDeriv n (weightSchwartz a f : ℝ → ℂ) (u - v)‖ ≤
      (1 + |v|) ^ k * ((Finset.range (k + 1)).sup (fun j ↦ seminorm a j n)) f := by
  set S := (Finset.range (k + 1)).sup (fun j ↦ seminorm a j n)
  set ψ : ℝ → ℂ := iteratedDeriv n (weightSchwartz a f : ℝ → ℂ)
  have hpow : ‖u‖ ^ k ≤ (|u - v| + |v|) ^ k := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) (by simpa [sub_add_cancel] using abs_add_le (u - v) v) k
  calc ‖u‖ ^ k * ‖ψ (u - v)‖
      ≤ (|u - v| + |v|) ^ k * ‖ψ (u - v)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ∑ j ∈ Finset.range (k + 1), |v| ^ (k - j) * (k.choose j : ℝ) *
          (‖u - v‖ ^ j * ‖ψ (u - v)‖) := by
        rw [add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]; ring
    _ ≤ ∑ j ∈ Finset.range (k + 1), |v| ^ (k - j) * (k.choose j : ℝ) * S f :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          ((le_seminorm a j n f (u - v)).trans
            (Seminorm.le_def.mp (Finset.le_sup (f := fun r ↦ seminorm a r n) hj) f))
          (by positivity)
    _ = (∑ j ∈ Finset.range (k + 1), (1 : ℝ) ^ j * |v| ^ (k - j) * (k.choose j : ℝ)) * S f := by
        rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (1 + |v|) ^ k * S f := by rw [← add_pow]

private lemma norm_pow_mul_iteratedDeriv_shift_le (a : I) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I)
    (k n : ℕ) (u : ℝ) :
    ‖u‖ ^ k * ‖iteratedDeriv n (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) * f (t₀⁻¹ * expPosReal w))
        u‖ ≤
      Real.exp (a.1 * Real.log ((t₀ : ℝ≥0) : ℝ)) * (1 + |Real.log ((t₀ : ℝ≥0) : ℝ)|) ^ k *
        ((Finset.range (k + 1)).sup (fun j ↦ seminorm a j n)) f := by
  rw [iteratedDeriv_weight_shift a t₀ f n u, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_pow_mul_iteratedDeriv_weight_sub_le a f _ k n u) (Real.exp_nonneg _)

/-- Left-translation operator `f ↦ (t ↦ f (t₀⁻¹ * t))` as a continuous linear map on
`ExpDecaySchwartz I`. -/
@[no_expose]
def leftTranslateCLM (t₀ : ℝ≥0ˣ) : ExpDecaySchwartz I →L[ℂ] ExpDecaySchwartz I :=
  let lm : ExpDecaySchwartz I →ₗ[ℂ] ExpDecaySchwartz I :=
    { toFun := fun f ↦
        { toFun := fun t ↦ f (t₀⁻¹ * t)
          smooth' := by
            rw [show (fun u : ℝ ↦ f (t₀⁻¹ * expPosReal u)) =
                fun u : ℝ ↦ f (expPosReal (u - Real.log ((t₀ : ℝ≥0) : ℝ))) from
              funext fun u ↦ by rw [inv_mul_expPosReal]]
            exact f.smooth'.comp (contDiff_id.sub contDiff_const)
          decay' := fun a ha k n ↦ ⟨_, norm_pow_mul_iteratedDeriv_shift_le ⟨a, ha⟩ t₀ f k n⟩ }
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms I) (withSeminorms I) lm
      fun ⟨a, k, n⟩ ↦ by
        set v : ℝ := Real.log ((t₀ : ℝ≥0) : ℝ)
        let S : Finset (I × ℕ × ℕ) := (Finset.range (k + 1)).image fun j ↦ (a, j, n)
        refine ⟨S, ⟨Real.exp (a.1 * v) * (1 + |v|) ^ k, by positivity⟩, fun f ↦ ?_⟩
        have hle := seminorm_le_bound a k n (lm f)
          (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity)) (apply_nonneg _ _))
          (norm_pow_mul_iteratedDeriv_shift_le a t₀ f k n)
        have hsup : (Finset.range (k + 1)).sup (fun j ↦ seminorm a j n) ≤
            S.sup (seminormFamily I) := Finset.sup_le fun j hj ↦ by
          have hmem : (a, j, n) ∈ S := Finset.mem_image.mpr ⟨j, hj, rfl⟩
          exact Finset.le_sup (f := seminormFamily I) hmem
        exact hle.trans (mul_le_mul_of_nonneg_left (Seminorm.le_def.mp hsup f) (by positivity)) }

@[simp] theorem leftTranslateCLM_apply (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    leftTranslateCLM t₀ f t = f (t₀⁻¹ * t) := by rfl

/-- Left translation by `1` is the identity on `ExpDecaySchwartz I`. -/
theorem leftTranslateCLM_one :
    leftTranslateCLM (I := I) 1 = ContinuousLinearMap.id ℂ (ExpDecaySchwartz I) := by
  ext f t; simp

/-- Left translation on `ExpDecaySchwartz I` is multiplicative in the group element. -/
theorem leftTranslateCLM_mul (t₁ t₂ : ℝ≥0ˣ) :
    leftTranslateCLM (I := I) (t₁ * t₂) = (leftTranslateCLM t₁).comp (leftTranslateCLM t₂) := by
  ext f t; simp [mul_assoc]

/-- Left translation on `ExpDecaySchwartz I` as a continuous linear equivalence. -/
def leftTranslateCLE (t₀ : ℝ≥0ˣ) : ExpDecaySchwartz I ≃L[ℂ] ExpDecaySchwartz I :=
  ContinuousLinearEquiv.equivOfInverse (leftTranslateCLM t₀) (leftTranslateCLM t₀⁻¹)
    (fun f ↦ by ext t; simp) (fun f ↦ by ext t; simp)

@[simp] theorem leftTranslateCLE_apply (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    leftTranslateCLE t₀ f = leftTranslateCLM t₀ f := rfl

@[simp] theorem leftTranslateCLE_symm_apply (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    (leftTranslateCLE t₀).symm f = leftTranslateCLM t₀⁻¹ f := rfl

/-- Explicit binomial seminorm bound for `ExpDecaySchwartz.leftTranslateCLM`. -/
theorem seminorm_leftTranslateCLM_le (a : I) (k n : ℕ) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    seminorm a k n (leftTranslateCLM t₀ f) ≤
      Real.exp (a.1 * Real.log ((t₀ : ℝ≥0) : ℝ)) * (1 + |Real.log ((t₀ : ℝ≥0) : ℝ)|) ^ k *
        ((Finset.range (k + 1)).sup (fun j ↦ seminorm a j n)) f :=
  seminorm_le_bound a k n (leftTranslateCLM t₀ f)
    (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity)) (apply_nonneg _ _))
    (norm_pow_mul_iteratedDeriv_shift_le a t₀ f k n)

private lemma exists_delta_schwartz_translate_sub (g : 𝓢(ℝ, ℂ)) (v₀ : ℝ) (k n : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, |v - v₀| < δ → ∀ u : ℝ,
      ‖u‖ ^ k * ‖iteratedDeriv n (g : ℝ → ℂ) (u - v) - iteratedDeriv n (g : ℝ → ℂ) (u - v₀)‖ ≤
        η := by
  set ψ : ℝ → ℂ := iteratedDeriv n (g : ℝ → ℂ)
  set C : ℝ := SchwartzMap.seminorm ℂ (k + 1) n g
  have hC0 : 0 ≤ C := apply_nonneg _ _
  set R : ℝ := max (2 * (|v₀| + 1)) (2 ^ (k + 2) * (C + 1) / η)
  have hR_ge : 2 * (|v₀| + 1) ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (-(R + |v₀| + 1)) (R + |v₀| + 1))
      ((g.smooth ⊤).continuous_iteratedDeriv n (by exact_mod_cast le_top)).continuousOn)
    (η / (R ^ k + 1)) (by positivity)
  refine ⟨min 1 δ', lt_min zero_lt_one hδ'_pos, fun v hv u ↦ ?_⟩
  have hv1 : |v - v₀| < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hvδ' : |v - v₀| < δ' := lt_of_lt_of_le hv (min_le_right _ _)
  have hv_abs : |v| ≤ |v₀| + 1 := by linarith [abs_sub_abs_le_abs_sub v v₀]
  rcases le_or_gt |u| R with hu | hu
  · have hmem (w : ℝ) (hw : |w| ≤ |v₀| + 1) :
        u - w ∈ Set.Icc (-(R + |v₀| + 1)) (R + |v₀| + 1) := abs_le.mp (by linarith [abs_sub u w])
    have hψ_lt : ‖ψ (u - v) - ψ (u - v₀)‖ < η / (R ^ k + 1) := by
      simpa only [dist_eq_norm] using hδ' (u - v) (hmem v hv_abs) (u - v₀) (hmem v₀ (by linarith))
        (by rw [Real.dist_eq, show (u - v) - (u - v₀) = -(v - v₀) by ring, abs_neg]; exact hvδ')
    calc ‖u‖ ^ k * ‖ψ (u - v) - ψ (u - v₀)‖
        ≤ R ^ k * (η / (R ^ k + 1)) := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu k) hψ_lt.le (norm_nonneg _)
            (by positivity)
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [pow_nonneg hR_pos.le k]
  · have htail (w : ℝ) (hw : |w| ≤ |v₀| + 1) : ‖u‖ ^ k * ‖ψ (u - w)‖ ≤ η / 2 := by
      have huv : |u| ≤ 2 * |u - w| := by linarith [abs_sub_abs_le_abs_sub u w]
      have hbd : |u - w| ^ (k + 1) * ‖ψ (u - w)‖ ≤ C := by
        simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
          g.le_seminorm ℂ (k + 1) n (u - w)
      have hR_mul : 2 ^ (k + 1) * C ≤ (η / 2) * |u| := by
        have h1 : 2 ^ (k + 2) * (C + 1) ≤ R * η := (div_le_iff₀ hη).mp (le_max_right _ _)
        rw [pow_succ] at h1
        have h2 : 2 ^ (k + 1) * C ≤ (R * η) / 2 := by
          linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k + 1)]
        nlinarith [hη]
      refine le_of_mul_le_mul_right ?_ (hR_pos.trans hu)
      calc ‖u‖ ^ k * ‖ψ (u - w)‖ * |u|
          = |u| ^ (k + 1) * ‖ψ (u - w)‖ := by rw [Real.norm_eq_abs, pow_succ]; ring
        _ ≤ (2 * |u - w|) ^ (k + 1) * ‖ψ (u - w)‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) huv _) (norm_nonneg _)
        _ = 2 ^ (k + 1) * (|u - w| ^ (k + 1) * ‖ψ (u - w)‖) := by rw [mul_pow, mul_assoc]
        _ ≤ 2 ^ (k + 1) * C := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ ≤ η / 2 * |u| := hR_mul
    calc ‖u‖ ^ k * ‖ψ (u - v) - ψ (u - v₀)‖
        ≤ ‖u‖ ^ k * (‖ψ (u - v)‖ + ‖ψ (u - v₀)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ η / 2 + η / 2 := by
          rw [mul_add]; exact add_le_add (htail v hv_abs) (htail v₀ (by linarith))
      _ = η := add_halves η

/-- The left-translation action `ℝ≥0ˣ × ExpDecaySchwartz I → ExpDecaySchwartz I` is jointly
continuous. -/
theorem continuous_leftTranslate :
    Continuous (fun p : ℝ≥0ˣ × ExpDecaySchwartz I ↦ leftTranslateCLM p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t₀, f₀⟩ ↦
    ((withSeminorms I).tendsto_nhds (fun p : ℝ≥0ˣ × ExpDecaySchwartz I ↦ leftTranslateCLM p.1 p.2)
      (leftTranslateCLM t₀ f₀)).mpr fun ⟨a, k, n⟩ ε hε ↦ ?_
  set v₀ : ℝ := Real.log ((t₀ : ℝ≥0) : ℝ)
  set S : Seminorm ℂ (ExpDecaySchwartz I) := (Finset.range (k + 1)).sup (fun j ↦ seminorm a j n)
  have hlog_cont : Continuous (fun t : ℝ≥0ˣ ↦ Real.log ((t : ℝ≥0) : ℝ)) :=
    continuous_toAdd.comp posRealExp.symm.continuous
  have hlog_near {r : ℝ} (hr : 0 < r) : ∀ᶠ t : ℝ≥0ˣ in 𝓝 t₀,
      |Real.log ((t : ℝ≥0) : ℝ) - v₀| < r :=
    ((hlog_cont.sub continuous_const).abs.tendsto t₀).eventually
      (gt_mem_nhds (by simpa [v₀] using hr))
  set M : ℝ := Real.exp (|a.1| * (|v₀| + 1)) * (1 + (|v₀| + 1)) ^ k
  have hM_pos : 0 < M := by positivity
  have hf_nbhd : ∀ᶠ f : ExpDecaySchwartz I in 𝓝 f₀, S (f - f₀) < ε / (2 * M) :=
    ((Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun j _ ↦
      ((withSeminorms I).tendsto_nhds id f₀).mp tendsto_id (a, j, n) (ε / (2 * M))
        (by positivity)).mono fun f hf ↦ Seminorm.finset_sup_apply_lt (by positivity) hf
  set B₁ : ℝ := (1 + (|v₀| + 1)) ^ k * S f₀ + 1
  have hB₁_pos : 0 < B₁ := by
    linarith [mul_nonneg (show (0 : ℝ) ≤ (1 + (|v₀| + 1)) ^ k by positivity) (apply_nonneg S f₀)]
  have hexp_nbhd : ∀ᶠ t : ℝ≥0ˣ in 𝓝 t₀,
      |Real.exp (a.1 * Real.log ((t : ℝ≥0) : ℝ)) - Real.exp (a.1 * v₀)| < ε / (6 * B₁) :=
    (((Real.continuous_exp.comp (continuous_const.mul hlog_cont)).sub
      continuous_const).abs.tendsto t₀).eventually
      (gt_mem_nhds (by simpa [v₀] using show (0 : ℝ) < ε / (6 * B₁) by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_schwartz_translate_sub (weightSchwartz a f₀) v₀ k n
    (η := ε / (6 * Real.exp (a.1 * v₀))) (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod
    ((hlog_near zero_lt_one).and (hexp_nbhd.and (hlog_near hδ_pos))) hf_nbhd]
  rintro ⟨t, f⟩ ⟨⟨ht1, hexp_t, hδ_t⟩, hf⟩
  have htri : seminorm a k n (leftTranslateCLM t f - leftTranslateCLM t₀ f₀) ≤
      seminorm a k n (leftTranslateCLM t (f - f₀)) +
        seminorm a k n (leftTranslateCLM t f₀ - leftTranslateCLM t₀ f₀) := by
    rw [show leftTranslateCLM t f - leftTranslateCLM t₀ f₀ =
      leftTranslateCLM t (f - f₀) + (leftTranslateCLM t f₀ - leftTranslateCLM t₀ f₀) by
      rw [map_sub]; abel]
    exact map_add_le_add _ _ _
  set v : ℝ := Real.log ((t : ℝ≥0) : ℝ)
  have hv_abs : |v| ≤ |v₀| + 1 := by linarith [abs_sub_abs_le_abs_sub v v₀]
  have hterm1 : seminorm a k n (leftTranslateCLM t (f - f₀)) < ε / 2 := by
    have hcoeff : Real.exp (a.1 * v) * (1 + |v|) ^ k ≤ M :=
      mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))))
        (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity) (by positivity)
    calc seminorm a k n (leftTranslateCLM t (f - f₀))
        ≤ Real.exp (a.1 * v) * (1 + |v|) ^ k * S (f - f₀) :=
          seminorm_leftTranslateCLM_le a k n t (f - f₀)
      _ ≤ M * S (f - f₀) := mul_le_mul_of_nonneg_right hcoeff (apply_nonneg _ _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hf hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have hterm2 : seminorm a k n (leftTranslateCLM t f₀ - leftTranslateCLM t₀ f₀) ≤ ε / 3 := by
    refine seminorm_le_bound a k n _ (by positivity) fun u ↦ ?_
    set ψ : ℝ → ℂ := iteratedDeriv n (weightSchwartz a f₀ : ℝ → ℂ)
    set dE : ℂ := ((Real.exp (a.1 * v) - Real.exp (a.1 * v₀) : ℝ) : ℂ)
    set e₀ : ℂ := (Real.exp (a.1 * v₀) : ℂ)
    have hcd (s : ℝ≥0ˣ) :
        ContDiffAt ℝ n (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) * f₀ (s⁻¹ * expPosReal w)) u := by
      have hfun : (weightSchwartz a (leftTranslateCLM s f₀) : ℝ → ℂ) =
          fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) * f₀ (s⁻¹ * expPosReal w) := funext fun _ ↦ rfl
      rw [← hfun]; exact ((weightSchwartz a (leftTranslateCLM s f₀)).smooth n).contDiffAt
    have hsub_deriv :
        iteratedDeriv n (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) *
          (leftTranslateCLM t f₀ - leftTranslateCLM t₀ f₀) (expPosReal w)) u =
        dE * ψ (u - v) + e₀ * (ψ (u - v) - ψ (u - v₀)) := by
      rw [show (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) *
            (leftTranslateCLM t f₀ - leftTranslateCLM t₀ f₀) (expPosReal w)) =
          (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) * f₀ (t⁻¹ * expPosReal w)) -
            (fun w : ℝ ↦ (Real.exp (a.1 * w) : ℂ) * f₀ (t₀⁻¹ * expPosReal w)) by
        ext w; simp [mul_sub], iteratedDeriv_sub (hcd t) (hcd t₀),
        iteratedDeriv_weight_shift a t f₀ n u, iteratedDeriv_weight_shift a t₀ f₀ n u]
      dsimp only [dE, e₀]; push_cast; ring
    have h1 : ‖u‖ ^ k * ‖dE * ψ (u - v)‖ ≤ ε / 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
      have hψ_le : ‖u‖ ^ k * ‖ψ (u - v)‖ ≤ B₁ := by
        have hle := norm_pow_mul_iteratedDeriv_weight_sub_le a f₀ v k n u
        have hmul := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |v| ≤ 1 + (|v₀| + 1)) k)
          (apply_nonneg S f₀)
        linarith
      calc |Real.exp (a.1 * v) - Real.exp (a.1 * v₀)| * (‖u‖ ^ k * ‖ψ (u - v)‖)
          ≤ (ε / (6 * B₁)) * B₁ := mul_le_mul hexp_t.le hψ_le (by positivity) (by positivity)
        _ = ε / 6 := by field_simp [hB₁_pos.ne']
    have h2 : ‖u‖ ^ k * ‖e₀ * (ψ (u - v) - ψ (u - v₀))‖ ≤ ε / 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm]
      calc Real.exp (a.1 * v₀) * (‖u‖ ^ k * ‖ψ (u - v) - ψ (u - v₀)‖)
          ≤ Real.exp (a.1 * v₀) * (ε / (6 * Real.exp (a.1 * v₀))) :=
            mul_le_mul_of_nonneg_left (hδ v hδ_t u) (Real.exp_nonneg _)
        _ = ε / 6 := by field_simp [(Real.exp_pos _).ne']
    rw [hsub_deriv]
    calc ‖u‖ ^ k * ‖dE * ψ (u - v) + e₀ * (ψ (u - v) - ψ (u - v₀))‖
        ≤ ‖u‖ ^ k * (‖dE * ψ (u - v)‖ + ‖e₀ * (ψ (u - v) - ψ (u - v₀))‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ε / 6 + ε / 6 := by rw [mul_add]; exact add_le_add h1 h2
      _ = ε / 3 := by ring
  change seminorm a k n (leftTranslateCLM t f - leftTranslateCLM t₀ f₀) < ε; linarith

end ExpDecaySchwartz

/-! ### Character multiplication on `AnalyticRapidDecay I` and Mellin intertwining -/

namespace AnalyticRapidDecay

variable {I : Set ℝ}

private lemma norm_exp_mul_log_le {a b : ℝ} (hab : Set.Icc a b ⊆ I) (k : ℕ) (v : ℝ)
    (F : AnalyticRapidDecay I) {s : ℂ} (hs : s.re ∈ Set.Icc a b) :
    (1 + |s.im|) ^ k * ‖Complex.exp (s * (v : ℂ)) * F ⟨s, hab hs⟩‖ ≤
      Real.exp (max (a * v) (b * v)) * seminorm a b hab k F := by
  have hexp : ‖Complex.exp (s * (v : ℂ))‖ ≤ Real.exp (max (a * v) (b * v)) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine Real.exp_le_exp.mpr ?_
    rcases le_total v 0 with hv | hv
    · exact (mul_le_mul_of_nonpos_right hs.1 hv).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonneg_right hs.2 hv).trans (le_max_right _ _)
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul hexp (le_seminorm a b hab k F hs) (by positivity) (Real.exp_nonneg _)

/-- Character-multiplication operator `F ↦ (s ↦ exp(s * log t₀) * F s)` on
`AnalyticRapidDecay I`. -/
@[no_expose]
def charMulCLM (t₀ : ℝ≥0ˣ) : AnalyticRapidDecay I →L[ℂ] AnalyticRapidDecay I :=
  let v : ℝ := Real.log ((t₀ : ℝ≥0) : ℝ)
  let lm : AnalyticRapidDecay I →ₗ[ℂ] AnalyticRapidDecay I :=
    { toFun := fun F ↦
        { toFun := fun s ↦ Complex.exp (s.1 * (v : ℂ)) * F s
          holomorphic' :=
            (((differentiable_id.mul (differentiable_const (v : ℂ))).cexp).differentiableOn.mul
              F.holomorphic').congr fun s hs ↦ by simp only [Pi.mul_apply, hs, ↓reduceDIte]; rfl
          rapidDecay' := fun a b hab k ↦ ⟨_, fun _ hs ↦ norm_exp_mul_log_le hab k v F hs⟩ }
      map_add' := fun F G ↦ ext fun s ↦ by
        change Complex.exp (s.1 * (v : ℂ)) * (F s + G s) =
          Complex.exp (s.1 * (v : ℂ)) * F s + Complex.exp (s.1 * (v : ℂ)) * G s; ring
      map_smul' := fun c F ↦ ext fun s ↦ by
        change Complex.exp (s.1 * (v : ℂ)) * (c * F s) =
          c * (Complex.exp (s.1 * (v : ℂ)) * F s); ring }
  { toLinearMap := lm
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms I) (withSeminorms I) lm fun p ↦
      ⟨{p}, ⟨Real.exp (max (p.1.1.1 * v) (p.1.1.2 * v)), (Real.exp_pos _).le⟩, fun F ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton]
        exact seminorm_le_bound p.1.1.1 p.1.1.2 p.2 p.1.2 (lm F)
          (mul_nonneg (Real.exp_nonneg _) (apply_nonneg _ _))
          fun _ hs ↦ norm_exp_mul_log_le p.2 p.1.2 v F hs⟩ }

@[simp] theorem charMulCLM_apply (t₀ : ℝ≥0ˣ) (F : AnalyticRapidDecay I) (s : verticalStrip I) :
    charMulCLM t₀ F s = Complex.exp (s.1 * (Real.log ((t₀ : ℝ≥0) : ℝ) : ℂ)) * F s := by rfl

/-- Character multiplication by `1` is the identity on `AnalyticRapidDecay I`. -/
theorem charMulCLM_one :
    charMulCLM (I := I) 1 = ContinuousLinearMap.id ℂ (AnalyticRapidDecay I) := by
  ext F s; simp

/-- Character multiplication on `AnalyticRapidDecay I` is multiplicative in `ℝ≥0ˣ`. -/
theorem charMulCLM_mul (t₁ t₂ : ℝ≥0ˣ) :
    charMulCLM (I := I) (t₁ * t₂) = (charMulCLM t₁).comp (charMulCLM t₂) := by
  ext F s
  simp only [charMulCLM_apply, ContinuousLinearMap.comp_apply, Units.val_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_pos.mpr t₁.ne_zero.bot_lt).ne'
    (NNReal.coe_pos.mpr t₂.ne_zero.bot_lt).ne', Complex.ofReal_add, mul_add, Complex.exp_add,
    mul_assoc]

/-- Character multiplication on `AnalyticRapidDecay I` as a continuous linear equivalence. -/
def charMulCLE (t₀ : ℝ≥0ˣ) : AnalyticRapidDecay I ≃L[ℂ] AnalyticRapidDecay I :=
  ContinuousLinearEquiv.equivOfInverse (charMulCLM t₀) (charMulCLM t₀⁻¹)
    (fun F ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← charMulCLM_mul, inv_mul_cancel, charMulCLM_one]; rfl)
    (fun F ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← charMulCLM_mul, mul_inv_cancel, charMulCLM_one]; rfl)

@[simp] theorem charMulCLE_apply (t₀ : ℝ≥0ˣ) (F : AnalyticRapidDecay I) :
    charMulCLE t₀ F = charMulCLM t₀ F := rfl

@[simp] theorem charMulCLE_symm_apply (t₀ : ℝ≥0ˣ) (F : AnalyticRapidDecay I) :
    (charMulCLE t₀).symm F = charMulCLM t₀⁻¹ F := rfl

end AnalyticRapidDecay

/-- The 1D Mellin transform intertwines left translation on `ExpDecaySchwartz I` with character
multiplication on `AnalyticRapidDecay I`. -/
theorem mellinCLM_leftTranslate {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    mellinCLM I hI_open hI_conv hI_ne (ExpDecaySchwartz.leftTranslateCLM t₀ f) =
      AnalyticRapidDecay.charMulCLM t₀ (mellinCLM I hI_open hI_conv hI_ne f) := by
  ext s
  rw [mellinCLM_apply, AnalyticRapidDecay.charMulCLM_apply, mellinCLM_apply]
  set v : ℝ := Real.log ((t₀ : ℝ≥0) : ℝ)
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun u : ℝ ↦ ExpDecaySchwartz.leftTranslateCLM t₀ f (expPosReal u) *
      Complex.exp (s.1 * (u : ℂ))) v
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [ExpDecaySchwartz.leftTranslateCLM_apply, expPosReal_add, expPosReal_log,
    mul_comm (expPosReal u) t₀, inv_mul_cancel_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-! ### Character multiplication on `RapidDecaySeq Γ` and Fourier intertwining -/

namespace RapidDecaySeq

variable {K : Type*} [CommGroup K] [TopologicalSpace K]
variable {Γ : Subgroup (PontryaginDual K)} [Group.FG Γ]

/-- Character-multiplication operator `a ↦ (γ ↦ γ k₀ * a γ)` on `RapidDecaySeq Γ`. -/
def charMulCLM (k₀ : K) : RapidDecaySeq Γ →L[ℂ] RapidDecaySeq Γ :=
  have hpt (m : ℕ) (a : RapidDecaySeq Γ) (γ : Γ) :
      (1 + (fgWordLen Γ γ : ℝ)) ^ m * ‖(γ.1 k₀ : ℂ) * a γ‖ ≤ seminorm m a := by
    rw [norm_mul, Circle.norm_coe, one_mul]; exact weight_mul_norm_le_seminorm m a γ
  let lm : RapidDecaySeq Γ →ₗ[ℂ] RapidDecaySeq Γ :=
    { toFun := fun a ↦ ⟨fun γ ↦ (γ.1 k₀ : ℂ) * a γ, fun m ↦ ⟨seminorm m a, hpt m a⟩⟩
      map_add' := fun a b ↦ DFunLike.ext _ _ fun γ ↦ by
        change (γ.1 k₀ : ℂ) * (a γ + b γ) = (γ.1 k₀ : ℂ) * a γ + (γ.1 k₀ : ℂ) * b γ; ring
      map_smul' := fun z a ↦ DFunLike.ext _ _ fun γ ↦ by
        change (γ.1 k₀ : ℂ) * (z * a γ) = z * ((γ.1 k₀ : ℂ) * a γ); ring }
  { toLinearMap := lm
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms lm fun m ↦
      ⟨{m}, 1, fun a ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        exact (seminorm_le_iff m (lm a)).mpr (hpt m a)⟩ }

@[simp] theorem charMulCLM_apply (k₀ : K) (a : RapidDecaySeq Γ) (γ : Γ) :
    charMulCLM k₀ a γ = (γ.1 k₀ : ℂ) * a γ := rfl

/-- `RapidDecaySeq.charMulCLM k₀` preserves every weighted supremum seminorm. -/
theorem seminorm_charMulCLM (k₀ : K) (m : ℕ) (a : RapidDecaySeq Γ) :
    seminorm m (charMulCLM k₀ a) = seminorm m a := by
  simp only [seminorm_apply, charMulCLM_apply, norm_mul, Circle.norm_coe, one_mul]

/-- Character multiplication by `1` is the identity on `RapidDecaySeq Γ`. -/
theorem charMulCLM_one :
    charMulCLM (K := K) (Γ := Γ) 1 = ContinuousLinearMap.id ℂ (RapidDecaySeq Γ) :=
  ContinuousLinearMap.ext fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp

/-- Character multiplication on `RapidDecaySeq Γ` is multiplicative in `K`. -/
theorem charMulCLM_mul (k₁ k₂ : K) :
    charMulCLM (K := K) (Γ := Γ) (k₁ * k₂) = (charMulCLM k₁).comp (charMulCLM k₂) :=
  ContinuousLinearMap.ext fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [mul_assoc]

/-- Naturality of `RapidDecaySeq.charMulCLM` with respect to subgroup extension by zero. -/
theorem charMulCLM_extendByZero {Γ₁ Γ₂ : Subgroup (PontryaginDual K)} [Group.FG Γ₁] [Group.FG Γ₂]
    (h : Γ₁ ≤ Γ₂) (k₀ : K) (a : RapidDecaySeq Γ₁) :
    charMulCLM k₀ (extendByZeroCLM h a) = extendByZeroCLM h (charMulCLM k₀ a) := by
  classical
  refine DFunLike.ext _ _ fun γ ↦ ?_
  rw [charMulCLM_apply, extendByZeroCLM_apply, extendByZeroCLM_apply]
  by_cases hγ : γ.1 ∈ Γ₁ <;> simp [hγ]

/-- Joint continuity of the character-multiplication action
`K × RapidDecaySeq Γ → RapidDecaySeq Γ`. -/
theorem continuous_charMul :
    Continuous (fun p : K × RapidDecaySeq Γ ↦ charMulCLM p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨k₀, a₀⟩ ↦
    (withSeminorms.tendsto_nhds (fun p : K × RapidDecaySeq Γ ↦ charMulCLM p.1 p.2)
      (charMulCLM k₀ a₀)).mpr fun m ε hε ↦ ?_
  obtain ⟨d, hsum⟩ := summable_one_add_fgWordLen_pow_inv Γ
  have hfin (R : ℝ) : {γ : Γ | (fgWordLen Γ γ : ℝ) ≤ R}.Finite := by
    refine (Filter.eventually_cofinite.mp (hsum.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ((1 + max R 0) ^ d)⁻¹)))).subset fun γ hγ ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hγ ⊢
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith [le_max_left R 0]) d)
  let R : ℝ := 2 * seminorm (m + 1) a₀ / (ε / 3)
  let S : Finset Γ := (hfin R).toFinset
  have hk_nbhd : ∀ᶠ k : K in 𝓝 k₀, ∀ γ ∈ S,
      (1 + (fgWordLen Γ γ : ℝ)) ^ m * ‖((γ.1 k : ℂ) - (γ.1 k₀ : ℂ)) * a₀ γ‖ < ε / 3 := by
    refine (Filter.eventually_all_finset S).mpr fun γ _ ↦ ?_
    have hcont : Continuous (fun k : K ↦
        (1 + (fgWordLen Γ γ : ℝ)) ^ m * ‖((γ.1 k : ℂ) - (γ.1 k₀ : ℂ)) * a₀ γ‖) :=
      continuous_const.mul
        (((continuous_subtype_val.comp (map_continuous γ.1)).sub continuous_const).mul
          continuous_const).norm
    exact (hcont.tendsto k₀).eventually (gt_mem_nhds (by simp [hε]))
  have ha_nbhd : ∀ᶠ a : RapidDecaySeq Γ in 𝓝 a₀, seminorm m (a - a₀) < ε / 2 :=
    (withSeminorms.tendsto_nhds id a₀).mp tendsto_id m (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hk_nbhd ha_nbhd]
  rintro ⟨k, a⟩ ⟨hk, ha⟩
  have htri : seminorm m (charMulCLM k a - charMulCLM k₀ a₀) ≤
      seminorm m (charMulCLM k (a - a₀)) + seminorm m (charMulCLM k a₀ - charMulCLM k₀ a₀) := by
    rw [show charMulCLM k a - charMulCLM k₀ a₀ =
      charMulCLM k (a - a₀) + (charMulCLM k a₀ - charMulCLM k₀ a₀) by rw [map_sub]; abel]
    exact map_add_le_add _ _ _
  have hterm1 : seminorm m (charMulCLM k (a - a₀)) < ε / 2 := by rwa [seminorm_charMulCLM]
  have hterm2 : seminorm m (charMulCLM k a₀ - charMulCLM k₀ a₀) ≤ ε / 3 := by
    refine (seminorm_le_iff m _).mpr fun γ ↦ ?_
    rw [show (charMulCLM k a₀ - charMulCLM k₀ a₀) γ = ((γ.1 k : ℂ) - (γ.1 k₀ : ℂ)) * a₀ γ by
      simp [sub_mul]]
    by_cases hγ : γ ∈ S
    · exact (hk γ hγ).le
    · set w : ℝ := 1 + (fgWordLen Γ γ : ℝ)
      have hgt : R < (fgWordLen Γ γ : ℝ) := by
        by_contra hleR; push Not at hleR; exact hγ ((Set.Finite.mem_toFinset _).mpr hleR)
      have hchar_le : ‖(γ.1 k : ℂ) - (γ.1 k₀ : ℂ)‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)
      have hR_le : 2 * seminorm (m + 1) a₀ ≤ (ε / 3) * w :=
        ((div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mp
          (by dsimp only [R] at hgt; linarith)).le.trans_eq (mul_comm _ _)
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < w)
      calc w ^ m * ‖((γ.1 k : ℂ) - (γ.1 k₀ : ℂ)) * a₀ γ‖ * w
          = ‖(γ.1 k : ℂ) - (γ.1 k₀ : ℂ)‖ * (w ^ (m + 1) * ‖a₀ γ‖) := by
            rw [norm_mul, pow_succ]; ring
        _ ≤ 2 * seminorm (m + 1) a₀ :=
            mul_le_mul hchar_le (weight_mul_norm_le_seminorm (m + 1) a₀ γ) (by positivity)
              zero_le_two
        _ ≤ (ε / 3) * w := hR_le
  linarith

end RapidDecaySeq

/-- The inverted Fourier isomorphism intertwines left translation on `CompactSmoothSub K Γ` with
character multiplication on `RapidDecaySeq Γ`. -/
theorem compactInvFourierCLE_leftTranslateCLM_eq {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {Γ : Subgroup (PontryaginDual K)} [Group.FG Γ]
    (k₀ : K) :
    (compactInvFourierCLE K Γ).toContinuousLinearMap.comp (CompactSmoothSub.leftTranslateCLM k₀) =
      (RapidDecaySeq.charMulCLM k₀).comp (compactInvFourierCLE K Γ).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun h ↦ DFunLike.ext _ _ fun γ ↦
    CompactSmoothSub.compactInvFourierCLE_leftTranslateCLM k₀ h γ

/-! ### Left translation and `ω`-isotypic projectors on `CompactSmoothSub K Γ` -/

namespace CompactSmoothSub

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable {Γ : Subgroup (PontryaginDual K)} [Group.FG Γ]

/-- Left translation by `1` is the identity on `CompactSmoothSub K Γ`. -/
theorem leftTranslateCLM_one :
    leftTranslateCLM (K := K) (Γ := Γ) 1 = ContinuousLinearMap.id ℂ (CompactSmoothSub K Γ) :=
  ContinuousLinearMap.ext fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp

/-- Left translation on `CompactSmoothSub K Γ` is multiplicative in `K`. -/
theorem leftTranslateCLM_mul (k₁ k₂ : K) :
    leftTranslateCLM (K := K) (Γ := Γ) (k₁ * k₂) =
      (leftTranslateCLM k₁).comp (leftTranslateCLM k₂) :=
  ContinuousLinearMap.ext fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [mul_assoc]

/-- Left translation on `CompactSmoothSub K Γ` as a continuous linear equivalence. -/
def leftTranslateCLE (k₀ : K) : CompactSmoothSub K Γ ≃L[ℂ] CompactSmoothSub K Γ :=
  ContinuousLinearEquiv.equivOfInverse (leftTranslateCLM k₀) (leftTranslateCLM k₀⁻¹)
    (fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp) (fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp)

@[simp] theorem leftTranslateCLE_apply (k₀ : K) (h : CompactSmoothSub K Γ) :
    leftTranslateCLE k₀ h = leftTranslateCLM k₀ h := rfl

@[simp] theorem leftTranslateCLE_symm_apply (k₀ : K) (h : CompactSmoothSub K Γ) :
    (leftTranslateCLE k₀).symm h = leftTranslateCLM k₀⁻¹ h := rfl

/-- Naturality of `CompactSmoothSub.leftTranslateCLM` under the functorial inclusion `monoCLM`. -/
theorem leftTranslateCLM_monoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual K)} [Group.FG Γ₁] [Group.FG Γ₂]
    (h : Γ₁ ≤ Γ₂) (k₀ : K) (f : CompactSmoothSub K Γ₁) :
    leftTranslateCLM k₀ (monoCLM h f) = monoCLM h (leftTranslateCLM k₀ f) :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- The left-translation action `K × CompactSmoothSub K Γ → CompactSmoothSub K Γ` is jointly
continuous. -/
theorem continuous_leftTranslate :
    Continuous (fun p : K × CompactSmoothSub K Γ ↦ leftTranslateCLM p.1 p.2) := by
  have heq : (fun p : K × CompactSmoothSub K Γ ↦ leftTranslateCLM p.1 p.2) =
      fun p ↦ (compactInvFourierCLE K Γ).symm
        (RapidDecaySeq.charMulCLM p.1 (compactInvFourierCLE K Γ p.2)) := by
    funext ⟨k, h⟩
    apply (compactInvFourierCLE K Γ).injective
    simpa using congrArg (fun T : CompactSmoothSub K Γ →L[ℂ] RapidDecaySeq Γ ↦ T h)
      (compactInvFourierCLE_leftTranslateCLM_eq (Γ := Γ) k)
  rw [heq]
  exact (compactInvFourierCLE K Γ).symm.continuous.comp
    (RapidDecaySeq.continuous_charMul.comp
      (continuous_fst.prodMk ((compactInvFourierCLE K Γ).continuous.comp continuous_snd)))

omit [IsTopologicalGroup K] [CompactSpace K] in
private lemma ofCoeff_single_apply (γ : Γ) (x : K) :
    ofCoeff (K := K) (Γ := Γ) (RapidDecaySeq.single γ) x = star (γ.1 x : ℂ) := by
  classical
  rw [ofCoeff_apply, fourierSynth_def, tsum_eq_single γ]
  · simp [RapidDecaySeq.single_apply]
  · intro γ' hγ'; simp [RapidDecaySeq.single_apply, hγ']

/-- The spectral `ω`-isotypic projector on `CompactSmoothSub K Γ`, projecting onto the
one-dimensional `ω`-isotypic component when `ω ∈ Γ` and vanishing when `ω ∉ Γ`. -/
def isotypicProjCLM (ω : PontryaginDual K) : CompactSmoothSub K Γ →L[ℂ] CompactSmoothSub K Γ :=
  by classical
  exact if hω : ω ∈ Γ then
    ((RapidDecaySeq.evalCLM (⟨ω, hω⟩ : Γ)).comp
      (compactInvFourierCLE K Γ).toContinuousLinearMap).smulRight
      (ofCoeff (RapidDecaySeq.single ⟨ω, hω⟩))
  else 0

/-- Evaluation of `isotypicProjCLM ω` when `ω ∈ Γ`. -/
theorem isotypicProjCLM_mem {ω : PontryaginDual K} (hω : ω ∈ Γ) (h : CompactSmoothSub K Γ) :
    isotypicProjCLM ω h = h.coeff ⟨ω, hω⟩ • ofCoeff (RapidDecaySeq.single ⟨ω, hω⟩) := by
  classical simp [isotypicProjCLM, hω]

/-- Vanishing of `isotypicProjCLM ω` when `ω ∉ Γ`. -/
theorem isotypicProjCLM_notMem {ω : PontryaginDual K} (hω : ω ∉ Γ) (h : CompactSmoothSub K Γ) :
    isotypicProjCLM ω h = 0 := by
  classical simp [isotypicProjCLM, hω]

/-- Integral representation of `isotypicProjCLM ω` against any Borel probability Haar measure. -/
theorem isotypicProjCLM_apply_eq_integral [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ω : PontryaginDual K) (h : CompactSmoothSub K Γ) (x : K) :
    isotypicProjCLM ω h x = ∫ k : K, (ω k : ℂ) * h (k * x) ∂μ := by
  have hshift := integral_mul_left_eq_self (μ := μ) (fun k : K ↦ (ω k : ℂ) * h (k * x)) x⁻¹
  have hint : ∫ k : K, (ω k : ℂ) * h (k * x) ∂μ =
      star (ω x : ℂ) * ∫ k : K, h k * (ω k : ℂ) ∂μ := by
    rw [← hshift, ← integral_const_mul]
    congr 1; funext k
    rw [show x⁻¹ * k * x = k by rw [mul_comm (x⁻¹ * k) x, mul_inv_cancel_left],
      map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]
    ring
  rw [hint]
  by_cases hω : ω ∈ Γ
  · rw [isotypicProjCLM_mem hω, smul_apply, smul_eq_mul, ofCoeff_single_apply,
      ← compactInvFourierCLE_apply_eq_integral K Γ μ h ⟨ω, hω⟩, compactInvFourierCLE_apply,
      mul_comm]
  · rw [isotypicProjCLM_notMem hω, zero_apply, integral_mul_char_eq_zero_of_notMem K Γ μ h hω,
      mul_zero]

/-- `isotypicProjCLM ω` is idempotent. -/
theorem isotypicProjCLM_idem (ω : PontryaginDual K) (h : CompactSmoothSub K Γ) :
    isotypicProjCLM ω (isotypicProjCLM ω h) = isotypicProjCLM ω h := by
  classical
  by_cases hω : ω ∈ Γ
  · conv_lhs => arg 2; rw [isotypicProjCLM_mem hω]
    rw [map_smul, isotypicProjCLM_mem hω, coeff_ofCoeff, RapidDecaySeq.single_apply,
      isotypicProjCLM_mem hω]
    simp only [↓reduceIte, one_smul]
  · rw [isotypicProjCLM_notMem hω, isotypicProjCLM_notMem hω]

/-- Isotypic projectors for distinct characters `ω₁ ≠ ω₂` are orthogonal. -/
theorem isotypicProjCLM_comp_of_ne {ω₁ ω₂ : PontryaginDual K} (hne : ω₁ ≠ ω₂)
    (h : CompactSmoothSub K Γ) :
    isotypicProjCLM ω₁ (isotypicProjCLM ω₂ h) = 0 := by
  classical
  by_cases hω₂ : ω₂ ∈ Γ
  · rw [isotypicProjCLM_mem hω₂, map_smul]
    by_cases hω₁ : ω₁ ∈ Γ
    · have hne' : (⟨ω₁, hω₁⟩ : Γ) ≠ ⟨ω₂, hω₂⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
      rw [isotypicProjCLM_mem hω₁, coeff_ofCoeff, RapidDecaySeq.single_apply,
        ite_eq_right_iff.mpr fun hc ↦ (hne' hc).elim, zero_smul, smul_zero]
    · rw [isotypicProjCLM_notMem hω₁, smul_zero]
  · rw [isotypicProjCLM_notMem hω₂, map_zero]

/-- Naturality of `isotypicProjCLM` under the functorial inclusion `monoCLM`. -/
theorem isotypicProjCLM_monoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual K)} [Group.FG Γ₁] [Group.FG Γ₂]
    (h : Γ₁ ≤ Γ₂) (ω : PontryaginDual K) (f : CompactSmoothSub K Γ₁) :
    isotypicProjCLM ω (monoCLM h f) = monoCLM h (isotypicProjCLM ω f) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have _ : IsProbabilityMeasure μ :=
    ⟨by simpa [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [isotypicProjCLM_apply_eq_integral μ, monoCLM_apply, isotypicProjCLM_apply_eq_integral μ]
  simp_rw [monoCLM_apply]

/-- Left translation by `k₀` acts on the `ω`-isotypic component by the scalar `ω k₀`. -/
theorem isotypicProjCLM_leftTranslateCLM (ω : PontryaginDual K) (k₀ : K)
    (h : CompactSmoothSub K Γ) :
    leftTranslateCLM k₀ (isotypicProjCLM ω h) = (ω k₀ : ℂ) • isotypicProjCLM ω h := by
  by_cases hω : ω ∈ Γ
  · refine DFunLike.ext _ _ fun x ↦ ?_
    rw [leftTranslateCLM_apply, isotypicProjCLM_mem hω, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ofCoeff_single_apply, ofCoeff_single_apply,
      map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def, map_mul,
      Complex.conj_conj]
    ring
  · rw [isotypicProjCLM_notMem hω, map_zero, smul_zero]

end CompactSmoothSub

end HarmonicAnalysis.SchwartzBruhat
