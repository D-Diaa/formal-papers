module

public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding

/-!
# One-Dimensional Weighted Sobolev Inequalities and Counterexamples on $\mathbb{R}$

Subcritical weighted $L^{p+1}(\mathbb{R}, |x|^{-b}\,dx)$ and mixed
$L^{2(p-1)} \times L^2(\mathbb{R}, |x|^{-b}\,dx)$ bounds on $H^1(\mathbb{R}) = W^{1,2}(\mathbb{R})$
for $1 < p$ and $0 \le b < 1$ via the one-dimensional Morrey embedding
$H^1(\mathbb{R}) \hookrightarrow C_b^{1/2}(\mathbb{R})$, together with translation-invariance
unboundedness of the weighted Rayleigh quotient for $b < 0$.

## Main declarations

* `MeasureTheory.integrable_abs_rpow_mul_rpow_of_oneDim`
* `MeasureTheory.exists_integral_abs_rpow_mul_rpow_le_of_oneDim`
* `MeasureTheory.integrable_abs_rpow_mul_rpow_mul_sq_of_oneDim`
* `MeasureTheory.exists_integral_abs_rpow_mul_rpow_mul_sq_le_of_oneDim`
* `MeasureTheory.not_bddAbove_weighted_rpow_quot_of_oneDim`
* `MeasureTheory.iSup_weighted_rpow_quot_eq_top_of_oneDim`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

namespace MeasureTheory

private theorem finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by
  simp [Module.finrank_self]

private abbrev OneDimHolderSpace : Type :=
  TauCeti.HolderSpace (1 - (Module.finrank ℝ ℝ : ℝ≥0) / (2 : ℝ≥0)) ℝ ℝ

private def morreyEmbeddingOneDim :
    TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2 →L[ℝ] OneDimHolderSpace :=
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  TauCeti.W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two

private def morreyConstOneDim : ℝ :=
  ‖morreyEmbeddingOneDim‖ + 1

private theorem morreyConstOneDim_pos : 0 < morreyConstOneDim :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one

private theorem morreyEmbeddingOneDim_abs_le
    (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) (x : ℝ) :
    |morreyEmbeddingOneDim u x| ≤ morreyConstOneDim * ‖u‖ := by
  have h1 : |morreyEmbeddingOneDim u x| ≤ ‖morreyEmbeddingOneDim u‖ := by
    simpa [Real.norm_eq_abs] using TauCeti.HolderSpace.norm_apply_le (morreyEmbeddingOneDim u) x
  have h2 : ‖morreyEmbeddingOneDim u‖ ≤ ‖morreyEmbeddingOneDim‖ * ‖u‖ :=
    ContinuousLinearMap.le_opNorm morreyEmbeddingOneDim u
  have h3 : ‖morreyEmbeddingOneDim‖ * ‖u‖ ≤ morreyConstOneDim * ‖u‖ :=
    mul_le_mul_of_nonneg_right (by simp [morreyConstOneDim]) (norm_nonneg u)
  exact h1.trans (h2.trans h3)

private theorem integrableOn_abs_rpow_Ioo {b : ℝ} (hb1 : b < 1) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-b)) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-b)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h0 : IntegrableOn (fun x : ℝ ↦ x ^ (-b)) (Set.Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine h0.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos hx.1]
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-b)) (Set.Ioo (-1 : ℝ) 0) volume := by
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hcomp := (hmp.integrableOn_comp_preimage
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding).mpr hpos
    have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    simp [Function.comp_apply, abs_neg]
  have hzero : IntegrableOn (fun x : ℝ ↦ |x| ^ (-b)) ({(0 : ℝ)}) volume := by
    simp [IntegrableOn]
  have hunion : Set.Ioo (-1 : ℝ) 0 ∪ ({(0 : ℝ)} ∪ Set.Ioo (0 : ℝ) 1) = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro (h | rfl | h) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hx, h2⟩)
  rw [← hunion]
  exact hneg.union (hzero.union hpos)

private theorem integral_abs_rpow_Ioo_nonneg {b : ℝ} :
    0 ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b) :=
  setIntegral_nonneg measurableSet_Ioo fun x _ ↦ Real.rpow_nonneg (abs_nonneg x) _

private theorem integrable_abs_value_sq_oneDim
    (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦ |TauCeti.W1p.value u x| ^ (2 : ℝ)) volume := by
  have hmem := (TauCeti.W1p.memLp_value u).integrable_sq
  refine hmem.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp

private theorem integral_abs_value_sq_le_norm_sq_oneDim
    (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    ∫ x : ℝ, |TauCeti.W1p.value u x| ^ (2 : ℝ) ≤ ‖u‖ ^ (2 : ℝ) := by
  have h1 : ∫ x in (⊤ : Opens ℝ), (TauCeti.W1p.value u x) ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq u
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  have h2 : ∫ x : ℝ, |TauCeti.W1p.value u x| ^ (2 : ℝ) = ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [sq_abs]
  rw [h2, Real.rpow_two]
  exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using TauCeti.W1p.norm_value_le u)

private theorem integrable_and_integral_weighted_mul_sq_le
    {b q Mf Mg Eg : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hq : 0 ≤ q) (hMf : 0 ≤ Mf)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∀ x, |f x| ≤ Mf) (hg_bd : ∀ x, |g x| ≤ Mg)
    (hg_int : Integrable (fun x ↦ |g x| ^ (2 : ℝ)) volume)
    (hg_le : ∫ x, |g x| ^ (2 : ℝ) ≤ Eg) :
    Integrable (fun x ↦ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)) volume ∧
    ∫ x, |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ) ≤
      ((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * Mg ^ (2 : ℝ) + Eg) * Mf ^ q := by
  set s : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hs : MeasurableSet s := measurableSet_Ioo
  have haesm : AEStronglyMeasurable
      (fun x : ℝ ↦ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)) volume := by
    have hm1 : Measurable (fun x : ℝ ↦ |x| ^ (-b)) :=
      (continuous_abs.measurable).pow_const (-b)
    have hm2 : Measurable (fun x : ℝ ↦ |f x| ^ q) :=
      (hf_cont.abs.measurable).pow_const q
    have hm3 : Measurable (fun x : ℝ ↦ |g x| ^ (2 : ℝ)) :=
      (hg_cont.abs.measurable).pow_const (2 : ℝ)
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  have hdom_in : IntegrableOn (fun x : ℝ ↦ |x| ^ (-b) * (Mf ^ q * Mg ^ (2 : ℝ))) s volume :=
    (integrableOn_abs_rpow_Ioo hb1).mul_const _
  have hpt_in : ∀ x ∈ s,
      ‖|x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)‖ ≤ |x| ^ (-b) * (Mf ^ q * Mg ^ (2 : ℝ)) := by
    intro x _
    have hnonneg : 0 ≤ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg x) _)
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hf_bd x) hq)
      (Real.rpow_le_rpow (abs_nonneg _) (hg_bd x) (by norm_num))
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hMf _)
  have hint_in : IntegrableOn
      (fun x : ℝ ↦ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)) s volume :=
    hdom_in.mono' haesm.restrict ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall hpt_in))
  have hdom_out : IntegrableOn (fun x : ℝ ↦ Mf ^ q * |g x| ^ (2 : ℝ)) sᶜ volume :=
    (hg_int.const_mul (Mf ^ q)).integrableOn
  have hpt_out : ∀ x ∈ sᶜ,
      ‖|x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)‖ ≤ Mf ^ q * |g x| ^ (2 : ℝ) := by
    intro x hx
    have hnonneg : 0 ≤ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have habs_ge : 1 ≤ |x| := by
      simp only [s, Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx1 | hx2
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans hx2 (le_abs_self x)
    have hweight : |x| ^ (-b) ≤ 1 := by
      calc |x| ^ (-b) ≤ (1 : ℝ) ^ (-b) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one habs_ge (neg_nonpos.mpr hb0)
        _ = 1 := Real.one_rpow _
    have h1 : |x| ^ (-b) * |f x| ^ q ≤ Mf ^ q := by
      calc |x| ^ (-b) * |f x| ^ q ≤ 1 * Mf ^ q :=
            mul_le_mul hweight (Real.rpow_le_rpow (abs_nonneg _) (hf_bd x) hq)
              (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
        _ = Mf ^ q := one_mul _
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_out : IntegrableOn
      (fun x : ℝ ↦ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)) sᶜ volume :=
    hdom_out.mono' haesm.restrict
      ((ae_restrict_iff' hs.compl).mpr (Filter.Eventually.of_forall hpt_out))
  have hint_all : Integrable (fun x : ℝ ↦ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self s]
    exact hint_in.union hint_out
  refine ⟨hint_all, ?_⟩
  have hle_in : ∫ x in s, |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ) ≤
      (∫ x in s, |x| ^ (-b)) * (Mf ^ q * Mg ^ (2 : ℝ)) := by
    calc ∫ x in s, |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)
        ≤ ∫ x in s, |x| ^ (-b) * (Mf ^ q * Mg ^ (2 : ℝ)) := by
          refine setIntegral_mono_on hint_in hdom_in hs fun x hx ↦ ?_
          have hnonneg : 0 ≤ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ) :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
              (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
          have hpt := hpt_in x hx
          rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hpt
      _ = (∫ x in s, |x| ^ (-b)) * (Mf ^ q * Mg ^ (2 : ℝ)) := integral_mul_const _ _
  have hle_out : ∫ x in sᶜ, |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ) ≤ Mf ^ q * Eg := by
    calc ∫ x in sᶜ, |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)
        ≤ ∫ x in sᶜ, Mf ^ q * |g x| ^ (2 : ℝ) := by
          refine setIntegral_mono_on hint_out hdom_out hs.compl fun x hx ↦ ?_
          have hnonneg : 0 ≤ |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ) :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
              (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
          have hpt := hpt_out x hx
          rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hpt
      _ = Mf ^ q * ∫ x in sᶜ, |g x| ^ (2 : ℝ) := integral_const_mul _ _
      _ ≤ Mf ^ q * ∫ x, |g x| ^ (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hMf _)
          exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun x ↦
            Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ Mf ^ q * Eg := mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hMf _)
  rw [← integral_add_compl hs hint_all]
  calc (∫ x in s, |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ)) +
          (∫ x in sᶜ, |x| ^ (-b) * |f x| ^ q * |g x| ^ (2 : ℝ))
      ≤ (∫ x in s, |x| ^ (-b)) * (Mf ^ q * Mg ^ (2 : ℝ)) + Mf ^ q * Eg :=
        add_le_add hle_in hle_out
    _ = ((∫ x in s, |x| ^ (-b)) * Mg ^ (2 : ℝ) + Eg) * Mf ^ q := by ring

private theorem integrable_and_integral_abs_rpow_mul_rpow_le
    {p b : ℝ} (hp : 1 < p) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦ |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1)) volume ∧
    ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1) ≤
      (((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) + 1) *
        morreyConstOneDim ^ (p - 1)) * ‖u‖ ^ (p + 1) := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  set uc := morreyEmbeddingOneDim u
  have hae : TauCeti.W1p.value u =ᵐ[volume] uc :=
    TauCeti.W1p.value_ae_eq_morreyEmbedding finrank_real_lt_two u
  have huc_sq_int : Integrable (fun x : ℝ ↦ |uc x| ^ (2 : ℝ)) volume := by
    refine (integrable_abs_value_sq_oneDim u).congr ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have huc_sq_le : ∫ x : ℝ, |uc x| ^ (2 : ℝ) ≤ ‖u‖ ^ (2 : ℝ) := by
    have heq : ∫ x : ℝ, |uc x| ^ (2 : ℝ) = ∫ x : ℝ, |TauCeti.W1p.value u x| ^ (2 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [heq]
    exact integral_abs_value_sq_le_norm_sq_oneDim u
  have hmain := integrable_and_integral_weighted_mul_sq_le hb0 hb1 (by linarith : 0 ≤ p - 1)
    (mul_nonneg morreyConstOneDim_pos.le (norm_nonneg u))
    uc.continuous uc.continuous
    (morreyEmbeddingOneDim_abs_le u) (morreyEmbeddingOneDim_abs_le u)
    huc_sq_int huc_sq_le
  have hrew : (fun x : ℝ ↦ |x| ^ (-b) * |uc x| ^ (p - 1) * |uc x| ^ (2 : ℝ)) =
      (fun x : ℝ ↦ |x| ^ (-b) * |uc x| ^ (p + 1)) := by
    ext x
    rw [mul_assoc, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)]
    ring_nf
  rw [hrew] at hmain
  have hint : Integrable (fun x : ℝ ↦ |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1)) volume := by
    refine hmain.1.congr ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hint_eq : ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1) =
      ∫ x : ℝ, |x| ^ (-b) * |uc x| ^ (p + 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  refine ⟨hint, ?_⟩
  rw [hint_eq]
  refine hmain.2.trans_eq ?_
  rw [Real.mul_rpow morreyConstOneDim_pos.le (norm_nonneg u),
    Real.mul_rpow morreyConstOneDim_pos.le (norm_nonneg u)]
  have hnorm_pow : ‖u‖ ^ (2 : ℝ) * ‖u‖ ^ (p - 1) = ‖u‖ ^ (p + 1) := by
    rw [← Real.rpow_add_of_nonneg (norm_nonneg u) (by norm_num) (by linarith)]
    ring_nf
  calc ((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) *
          (morreyConstOneDim ^ (2 : ℝ) * ‖u‖ ^ (2 : ℝ)) + ‖u‖ ^ (2 : ℝ)) *
        (morreyConstOneDim ^ (p - 1) * ‖u‖ ^ (p - 1))
      = (((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) + 1) *
          morreyConstOneDim ^ (p - 1)) * (‖u‖ ^ (2 : ℝ) * ‖u‖ ^ (p - 1)) := by ring
    _ = (((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) + 1) *
          morreyConstOneDim ^ (p - 1)) * ‖u‖ ^ (p + 1) := by rw [hnorm_pow]

/-- For `1 < p` and `0 ≤ b < 1`, the weighted power `|x| ^ (-b) * |u x| ^ (p + 1)` is Lebesgue
integrable on `ℝ` for every `u ∈ W^{1,2}(ℝ)`. -/
theorem integrable_abs_rpow_mul_rpow_of_oneDim {p b : ℝ} (hp : 1 < p) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦ |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1)) volume :=
  (integrable_and_integral_abs_rpow_mul_rpow_le hp hb0 hb1 u).1

/-- One-dimensional subcritical weighted Sobolev embedding: for `1 < p` and `0 ≤ b < 1`, there
exists `C > 0` such that `∫ x, |x| ^ (-b) * |u x| ^ (p + 1) ≤ C * ‖u‖ ^ (p + 1)` for every
`u ∈ W^{1,2}(ℝ)`. -/
theorem exists_integral_abs_rpow_mul_rpow_le_of_oneDim {p b : ℝ} (hp : 1 < p) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    ∃ C > 0, ∀ u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2,
      ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1) ≤ C * ‖u‖ ^ (p + 1) := by
  refine ⟨((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) + 1) *
      morreyConstOneDim ^ (p - 1), ?_, fun u ↦
    (integrable_and_integral_abs_rpow_mul_rpow_le hp hb0 hb1 u).2⟩
  refine mul_pos ?_ (Real.rpow_pos_of_pos morreyConstOneDim_pos _)
  have h1 : 0 ≤ (∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) :=
    mul_nonneg integral_abs_rpow_Ioo_nonneg (Real.rpow_nonneg morreyConstOneDim_pos.le _)
  linarith

private theorem integrable_and_integral_abs_rpow_mul_rpow_mul_sq_le
    {p b : ℝ} (hp : 1 < p) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (w z : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦
      |x| ^ (-b) * |TauCeti.W1p.value w x| ^ (2 * (p - 1)) * |TauCeti.W1p.value z x| ^ 2) volume ∧
    ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value w x| ^ (2 * (p - 1)) * |TauCeti.W1p.value z x| ^ 2 ≤
      (((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) + 1) *
        morreyConstOneDim ^ (2 * (p - 1))) * ‖w‖ ^ (2 * (p - 1)) * ‖z‖ ^ 2 := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  set wc := morreyEmbeddingOneDim w
  set zc := morreyEmbeddingOneDim z
  have haew : TauCeti.W1p.value w =ᵐ[volume] wc :=
    TauCeti.W1p.value_ae_eq_morreyEmbedding finrank_real_lt_two w
  have haez : TauCeti.W1p.value z =ᵐ[volume] zc :=
    TauCeti.W1p.value_ae_eq_morreyEmbedding finrank_real_lt_two z
  have hzc_sq_int : Integrable (fun x : ℝ ↦ |zc x| ^ (2 : ℝ)) volume := by
    refine (integrable_abs_value_sq_oneDim z).congr ?_
    filter_upwards [haez] with x hx
    rw [hx]
  have hzc_sq_le : ∫ x : ℝ, |zc x| ^ (2 : ℝ) ≤ ‖z‖ ^ (2 : ℝ) := by
    have heq : ∫ x : ℝ, |zc x| ^ (2 : ℝ) = ∫ x : ℝ, |TauCeti.W1p.value z x| ^ (2 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [haez] with x hx
      rw [hx]
    rw [heq]
    exact integral_abs_value_sq_le_norm_sq_oneDim z
  have hmain := integrable_and_integral_weighted_mul_sq_le hb0 hb1 (by linarith : 0 ≤ 2 * (p - 1))
    (mul_nonneg morreyConstOneDim_pos.le (norm_nonneg w))
    wc.continuous zc.continuous
    (morreyEmbeddingOneDim_abs_le w) (morreyEmbeddingOneDim_abs_le z)
    hzc_sq_int hzc_sq_le
  have hint : Integrable (fun x : ℝ ↦
      |x| ^ (-b) * |TauCeti.W1p.value w x| ^ (2 * (p - 1)) * |TauCeti.W1p.value z x| ^ 2)
      volume := by
    refine hmain.1.congr ?_
    filter_upwards [haew, haez] with x hxw hxz
    simp [hxw, hxz]
  have hint_eq :
      ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value w x| ^ (2 * (p - 1)) * |TauCeti.W1p.value z x| ^ 2 =
      ∫ x : ℝ, |x| ^ (-b) * |wc x| ^ (2 * (p - 1)) * |zc x| ^ (2 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [haew, haez] with x hxw hxz
    simp [hxw, hxz]
  refine ⟨hint, ?_⟩
  rw [hint_eq]
  refine hmain.2.trans_eq ?_
  rw [Real.mul_rpow morreyConstOneDim_pos.le (norm_nonneg z),
    Real.mul_rpow morreyConstOneDim_pos.le (norm_nonneg w)]
  simp only [Real.rpow_two]
  ring

/-- For `1 < p` and `0 ≤ b < 1`, the mixed weighted integrand
`|x| ^ (-b) * |w x| ^ (2 * (p - 1)) * |z x| ^ 2` is Lebesgue integrable on `ℝ` for all
`w, z ∈ W^{1,2}(ℝ)`. -/
theorem integrable_abs_rpow_mul_rpow_mul_sq_of_oneDim {p b : ℝ} (hp : 1 < p) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (w z : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦
      |x| ^ (-b) * |TauCeti.W1p.value w x| ^ (2 * (p - 1)) * |TauCeti.W1p.value z x| ^ 2)
      volume :=
  (integrable_and_integral_abs_rpow_mul_rpow_mul_sq_le hp hb0 hb1 w z).1

/-- One-dimensional mixed weighted Sobolev estimate: for `1 < p` and `0 ≤ b < 1`, there exists
`C > 0` such that for all `w, z ∈ W^{1,2}(ℝ)`, the integrand
`|x| ^ (-b) * |w x| ^ (2 * (p - 1)) * |z x| ^ 2` is integrable and its integral is bounded by
`C * ‖w‖ ^ (2 * (p - 1)) * ‖z‖ ^ 2`. -/
theorem exists_integral_abs_rpow_mul_rpow_mul_sq_le_of_oneDim {p b : ℝ} (hp : 1 < p) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    ∃ C > 0, ∀ w z : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2,
      Integrable (fun x : ℝ ↦
        |x| ^ (-b) * |TauCeti.W1p.value w x| ^ (2 * (p - 1)) * |TauCeti.W1p.value z x| ^ 2)
        volume ∧
      ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value w x| ^ (2 * (p - 1)) * |TauCeti.W1p.value z x| ^ 2 ≤
        C * ‖w‖ ^ (2 * (p - 1)) * ‖z‖ ^ 2 := by
  refine ⟨((∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) + 1) *
      morreyConstOneDim ^ (2 * (p - 1)), ?_, fun w z ↦
    integrable_and_integral_abs_rpow_mul_rpow_mul_sq_le hp hb0 hb1 w z⟩
  refine mul_pos ?_ (Real.rpow_pos_of_pos morreyConstOneDim_pos _)
  have h1 : 0 ≤ (∫ x in Set.Ioo (-1 : ℝ) 1, |x| ^ (-b)) * morreyConstOneDim ^ (2 : ℝ) :=
    mul_nonneg integral_abs_rpow_Ioo_nonneg (Real.rpow_nonneg morreyConstOneDim_pos.le _)
  linarith

private def unitBumpOneDim : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def shiftedBumpOneDim (k : ℕ) (x : ℝ) : ℝ :=
  unitBumpOneDim (x - (k : ℝ))

private theorem contDiff_shiftedBumpOneDim (k : ℕ) : ContDiff ℝ 1 (shiftedBumpOneDim k) :=
  unitBumpOneDim.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem hasCompactSupport_shiftedBumpOneDim (k : ℕ) :
    HasCompactSupport (shiftedBumpOneDim k) := by
  change HasCompactSupport ((unitBumpOneDim : ℝ → ℝ) ∘ Homeomorph.subRight (k : ℝ))
  exact unitBumpOneDim.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (k : ℝ))

private theorem shiftedBumpOneDim_center_eq_one (k : ℕ) :
    shiftedBumpOneDim k ((k : ℝ) + 1 / 2) = 1 := by
  simp only [shiftedBumpOneDim, add_sub_cancel_left]
  exact unitBumpOneDim.one_of_mem_closedBall (by simp [unitBumpOneDim])

private theorem shiftedBumpOneDim_eq_zero_of_not_mem_Icc (k : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (k : ℝ) ((k : ℝ) + 1)) : shiftedBumpOneDim k x = 0 := by
  apply unitBumpOneDim.zero_of_le_dist
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rw [Real.dist_eq]
  rcases hx with hx1 | hx2
  · have : (1 / 4 : ℝ) ≤ -((x - (k : ℝ)) - 1 / 2) := by
      have : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
      linarith
    exact this.trans (neg_le_abs _)
  · have : (1 / 4 : ℝ) ≤ (x - (k : ℝ)) - 1 / 2 := by linarith
    exact this.trans (le_abs_self _)

private theorem gradient_shiftedBumpOneDim (k : ℕ) :
    ∇ (shiftedBumpOneDim k) = fun x : ℝ ↦ (∇ (unitBumpOneDim : ℝ → ℝ)) (x - (k : ℝ)) := by
  ext x
  have hdiff : DifferentiableAt ℝ (unitBumpOneDim : ℝ → ℝ) (x - (k : ℝ)) :=
    ((unitBumpOneDim.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt
  have hfderiv : fderiv ℝ (shiftedBumpOneDim k) x =
      fderiv ℝ (unitBumpOneDim : ℝ → ℝ) (x - (k : ℝ)) := by
    change fderiv ℝ ((unitBumpOneDim : ℝ → ℝ) ∘ fun x : ℝ ↦ x - (k : ℝ)) x = _
    exact (hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (k : ℝ))).fderiv
  simp [gradient, hfderiv]

private theorem exists_shiftedBumpW1p (k : ℕ) :
    ∃ u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2,
      TauCeti.W1p.value u =ᵐ[volume] shiftedBumpOneDim k ∧
      u ≠ 0 ∧
      ‖u‖ ^ 2 = (eLpNorm (unitBumpOneDim : ℝ → ℝ) 2 volume).toReal ^ 2 +
        (eLpNorm (∇ (unitBumpOneDim : ℝ → ℝ)) 2 volume).toReal ^ 2 := by
  obtain ⟨u, hv, _, hnv, hng⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := (volume : Measure ℝ))
      (p := (2 : ℝ≥0∞)) (contDiff_shiftedBumpOneDim k) (hasCompactSupport_shiftedBumpOneDim k)
  have hmp : MeasurePreserving (fun x : ℝ ↦ x - (k : ℝ)) volume volume :=
    measurePreserving_sub_right volume (k : ℝ)
  have he1 : eLpNorm (shiftedBumpOneDim k) 2 volume =
      eLpNorm (unitBumpOneDim : ℝ → ℝ) 2 volume := by
    have haesm : AEStronglyMeasurable (unitBumpOneDim : ℝ → ℝ) volume :=
      (unitBumpOneDim.contDiff (n := 1)).continuous.aestronglyMeasurable
    change eLpNorm ((unitBumpOneDim : ℝ → ℝ) ∘ fun x : ℝ ↦ x - (k : ℝ)) 2 volume = _
    exact eLpNorm_comp_measurePreserving haesm hmp
  have he2 : eLpNorm (∇ (shiftedBumpOneDim k)) 2 volume =
      eLpNorm (∇ (unitBumpOneDim : ℝ → ℝ)) 2 volume := by
    have hcont_grad : Continuous (∇ (unitBumpOneDim : ℝ → ℝ)) := by
      have hc1 : ContDiff ℝ 1 (unitBumpOneDim : ℝ → ℝ) := unitBumpOneDim.contDiff (n := 1)
      have hc0 : Continuous (fderiv ℝ (unitBumpOneDim : ℝ → ℝ)) :=
        hc1.continuous_fderiv (by norm_num)
      exact (InnerProductSpace.toDual ℝ ℝ).symm.continuous.comp hc0
    rw [gradient_shiftedBumpOneDim k]
    change eLpNorm ((∇ (unitBumpOneDim : ℝ → ℝ)) ∘ fun x : ℝ ↦ x - (k : ℝ)) 2 volume = _
    exact eLpNorm_comp_measurePreserving hcont_grad.aestronglyMeasurable hmp
  have hnorm_sq : ‖u‖ ^ 2 = (eLpNorm (unitBumpOneDim : ℝ → ℝ) 2 volume).toReal ^ 2 +
      (eLpNorm (∇ (unitBumpOneDim : ℝ → ℝ)) 2 volume).toReal ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hnv, hng, he1, he2]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval0 : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume] 0 := by
      have h0' : TauCeti.W1p.value u = 0 := by
        rw [← TauCeti.W1p.valueL_apply, h0, map_zero]
      rw [h0']
      simpa [Opens.coe_top, Measure.restrict_univ] using
        (Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    have heq0 : shiftedBumpOneDim k =ᵐ[volume] 0 := hv.symm.trans hval0
    have hfun0 : shiftedBumpOneDim k = 0 :=
      ((contDiff_shiftedBumpOneDim k).continuous.ae_eq_iff_eq volume continuous_zero).mp heq0
    have h1 := shiftedBumpOneDim_center_eq_one k
    rw [hfun0] at h1
    simp at h1
  exact ⟨u, hv, hu_ne, hnorm_sq⟩

private theorem integral_unitBump_rpow_pos {p : ℝ} (hp : 1 < p) :
    0 < ∫ s : ℝ, |unitBumpOneDim s| ^ (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hcont : Continuous (fun s : ℝ ↦ |unitBumpOneDim s| ^ (p + 1)) :=
    ((unitBumpOneDim.contDiff (n := 1)).continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith)
  have hsupp : HasCompactSupport (fun s : ℝ ↦ |unitBumpOneDim s| ^ (p + 1)) := by
    refine unitBumpOneDim.hasCompactSupport.mono' fun s hs ↦ subset_tsupport _ ?_
    intro h0
    simp [Function.mem_support, h0, Real.zero_rpow hp1] at hs
  have hint : Integrable (fun s : ℝ ↦ |unitBumpOneDim s| ^ (p + 1)) volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  rw [integral_pos_iff_support_of_nonneg
    (fun s ↦ Real.rpow_nonneg (abs_nonneg _) _) hint]
  refine (hcont.isOpen_support).measure_pos volume ⟨1 / 2, ?_⟩
  simp only [Function.mem_support, ne_eq]
  have h1 : unitBumpOneDim (1 / 2 : ℝ) = 1 :=
    unitBumpOneDim.one_of_mem_closedBall (by simp [unitBumpOneDim])
  rw [h1]
  norm_num

/-- For `b < 0` and `1 < p`, the weighted Rayleigh quotient
`(∫ x, |x| ^ (-b) * |u x| ^ (p + 1)) / ‖u‖ ^ (p + 1)` is unbounded above on
`W^{1,2}(ℝ) \ {0}`. -/
theorem not_bddAbove_weighted_rpow_quot_of_oneDim {b p : ℝ} (hb : b < 0) (hp : 1 < p) :
    ∀ M : ℝ, ∃ u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2, u ≠ 0 ∧
      M ≤ (∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1)) / ‖u‖ ^ (p + 1) := by
  intro M
  have hp1 : p + 1 ≠ 0 := by linarith
  set E0 : ℝ := (eLpNorm (unitBumpOneDim : ℝ → ℝ) 2 volume).toReal ^ 2 +
    (eLpNorm (∇ (unitBumpOneDim : ℝ → ℝ)) 2 volume).toReal ^ 2
  set N0 : ℝ := Real.sqrt E0
  set I0 : ℝ := ∫ s : ℝ, |unitBumpOneDim s| ^ (p + 1)
  have hI0 : 0 < I0 := integral_unitBump_rpow_pos hp
  obtain ⟨u1, _, hu1_ne, hu1_sq⟩ := exists_shiftedBumpW1p 1
  have hN0_pos : 0 < N0 := by
    have hpos1 : 0 < ‖u1‖ := norm_pos_iff.mpr hu1_ne
    have hE0_pos : 0 < E0 := by
      dsimp only [E0]
      rw [← hu1_sq]
      exact sq_pos_of_pos hpos1
    exact Real.sqrt_pos.mpr hE0_pos
  have hden_pos : 0 < N0 ^ (p + 1) := Real.rpow_pos_of_pos hN0_pos _
  have htend_rpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-b)) atTop atTop :=
    (tendsto_rpow_atTop (neg_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  have htend_num : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-b) * I0) atTop atTop :=
    htend_rpow.atTop_mul_const hI0
  have htend_quot : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (-b) * I0) / N0 ^ (p + 1)) atTop atTop :=
    htend_num.atTop_div_const hden_pos
  obtain ⟨k, _, hkM⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (htend_quot.eventually (eventually_ge_atTop M))).exists
  obtain ⟨uk, hvk, huk_ne, huk_sq⟩ := exists_shiftedBumpW1p k
  have huk_norm : ‖uk‖ = N0 := by
    have hE0_nonneg : 0 ≤ E0 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq : ‖uk‖ ^ 2 = N0 ^ 2 := by
      rw [huk_sq, Real.sq_sqrt hE0_nonneg]
    nlinarith [norm_nonneg uk, hN0_pos]
  have hcont_unit : Continuous (fun s : ℝ ↦ |unitBumpOneDim s| ^ (p + 1)) :=
    ((unitBumpOneDim.contDiff (n := 1)).continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith)
  have hsupp_unit : HasCompactSupport (fun s : ℝ ↦ |unitBumpOneDim s| ^ (p + 1)) := by
    refine unitBumpOneDim.hasCompactSupport.mono' fun s hs ↦ subset_tsupport _ ?_
    intro h0
    simp [Function.mem_support, h0, Real.zero_rpow hp1] at hs
  have hint_unit : Integrable (fun s : ℝ ↦ |unitBumpOneDim s| ^ (p + 1)) volume :=
    hcont_unit.integrable_of_hasCompactSupport hsupp_unit
  have hme : MeasurePreserving (Homeomorph.subRight (k : ℝ)).toMeasurableEquiv volume volume :=
    measurePreserving_sub_right volume (k : ℝ)
  have hint_shift : Integrable (fun x : ℝ ↦ |shiftedBumpOneDim k x| ^ (p + 1)) volume := by
    have hemb : MeasurableEmbedding (Homeomorph.subRight (k : ℝ)).toMeasurableEquiv :=
      (Homeomorph.subRight (k : ℝ)).toMeasurableEquiv.measurableEmbedding
    simpa [shiftedBumpOneDim, Function.comp_def] using
      (hme.integrable_comp_emb hemb).mpr hint_unit
  have hsupp_rhs : HasCompactSupport
      (fun x : ℝ ↦ |x| ^ (-b) * |shiftedBumpOneDim k x| ^ (p + 1)) := by
    refine (hasCompactSupport_shiftedBumpOneDim k).mono' fun x hs ↦ subset_tsupport _ ?_
    intro h0
    simp [Function.mem_support, h0, Real.zero_rpow hp1] at hs
  have hcont_rhs : Continuous
      (fun x : ℝ ↦ |x| ^ (-b) * |shiftedBumpOneDim k x| ^ (p + 1)) := by
    have hcont_shift : Continuous (fun x : ℝ ↦ |shiftedBumpOneDim k x| ^ (p + 1)) :=
      ((contDiff_shiftedBumpOneDim k).continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith)
    have hcont_rpow : Continuous (fun x : ℝ ↦ |x| ^ (-b)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (neg_nonneg.mpr hb.le)
    exact hcont_rpow.mul hcont_shift
  have hint_rhs : Integrable
      (fun x : ℝ ↦ |x| ^ (-b) * |shiftedBumpOneDim k x| ^ (p + 1)) volume :=
    hcont_rhs.integrable_of_hasCompactSupport hsupp_rhs
  have hpt_le : ∀ x : ℝ,
      (k : ℝ) ^ (-b) * |shiftedBumpOneDim k x| ^ (p + 1) ≤
      |x| ^ (-b) * |shiftedBumpOneDim k x| ^ (p + 1) := by
    intro x
    by_cases hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx_ge : (k : ℝ) ≤ |x| := hx.1.trans (le_abs_self x)
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      exact Real.rpow_le_rpow hk_pos.le hx_ge (neg_nonneg.mpr hb.le)
    · rw [shiftedBumpOneDim_eq_zero_of_not_mem_Icc k hx, abs_zero,
        Real.zero_rpow (by linarith), mul_zero, mul_zero]
  have hint_eq_shift :
      ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value uk x| ^ (p + 1) =
      ∫ x : ℝ, |x| ^ (-b) * |shiftedBumpOneDim k x| ^ (p + 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hvk] with x hx
    rw [hx]
  have htrans_int : ∫ x : ℝ, |shiftedBumpOneDim k x| ^ (p + 1) = I0 := by
    simpa [shiftedBumpOneDim, Function.comp_def, I0] using
      hme.integral_comp' (fun s : ℝ ↦ |unitBumpOneDim s| ^ (p + 1))
  have hint_ge : (k : ℝ) ^ (-b) * I0 ≤
      ∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value uk x| ^ (p + 1) := by
    rw [hint_eq_shift, ← htrans_int, ← integral_const_mul]
    exact integral_mono (hint_shift.const_mul _) hint_rhs hpt_le
  refine ⟨uk, huk_ne, hkM.trans ?_⟩
  rw [huk_norm]
  exact div_le_div_of_nonneg_right hint_ge hden_pos.le

/-- For `b < 0` and `1 < p`, the extended-real supremum of the weighted Rayleigh quotient over
`W^{1,2}(ℝ) \ {0}` equals `⊤`. -/
theorem iSup_weighted_rpow_quot_eq_top_of_oneDim {b p : ℝ} (hb : b < 0) (hp : 1 < p) :
    ⨆ (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) (_ : u ≠ 0),
      ENNReal.ofReal
        ((∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1)) / ‖u‖ ^ (p + 1)) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨u, hu, hle⟩ := not_bddAbove_weighted_rpow_quot_of_oneDim hb hp (r : ℝ)
  have h1 : (r : ℝ≥0∞) ≤ ENNReal.ofReal
      ((∫ x : ℝ, |x| ^ (-b) * |TauCeti.W1p.value u x| ^ (p + 1)) / ‖u‖ ^ (p + 1)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  exact h1.trans (le_iSup₂_of_le u hu le_rfl)

end MeasureTheory
