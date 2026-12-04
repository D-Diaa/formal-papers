module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Vector-Valued Riesz--Thorin Interpolation and Dyadic Curve Operators

Interpolation and measure-duality toolbox for the Duoandikoetxea--Rubio de Francia bootstrap along
curves, established entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Scalar `L²`--`Lʳ` Riesz--Thorin interpolation**
   (`PaperLib.MeasureTheory.eLpNorm_apply_le_of_L2_and_Lr`).
2. **Vector-valued `ℓ²` `L²`--`Lʳ` interpolation**
   (`PaperLib.MeasureTheory.eLpNorm_sq_apply_le_of_L2_and_Lr`) via Kahane randomization.
3. **Dyadic curve convolution operators** (`PaperLib.MeasureTheory.curvedDyadicOp`,
   `PaperLib.MeasureTheory.curvedDyadicAbsOp`, `PaperLib.MeasureTheory.curvedDyadicMaximal`), their
   `2 log 2` `Lᵖ` bounds, maximal domination, and Fourier transform identities.
4. **Vector-valued maximal domination**
   (`PaperLib.MeasureTheory.eLpNorm_sq_dyadicCurve_le_of_maximal_gt_two`,
   `PaperLib.MeasureTheory.eLpNorm_sq_dyadicCurve_le_of_maximal_lt_two`, and the corollaries for
   `PaperLib.MeasureTheory.curvedDyadicOp`) at `r₊ = 2 q₀ / (q₀ - 1)` and `r₋ = 2 q₀ / (q₀ + 1)`.
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real

namespace PaperLib.MeasureTheory

/-! ### 1. Scalar `L²`--`Lʳ` Riesz--Thorin Interpolation -/

section ScalarRieszThorin

private lemma exists_linearMap_eq_toLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    ∃ U : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ),
      ∀ (s : SimpleFunc α ℂ) (hs : MemLp s 2 μ), U s = T (hs.toLp s) := by
  let S : Submodule ℂ (SimpleFunc α ℂ) :=
    { carrier := {s | MemLp s 2 μ}, add_mem' := fun ha hb ↦ ha.add hb,
      zero_mem' := MemLp.zero, smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
    { toFun := fun s ↦ (T (s.2.toLp s) : β →ₘ[ν] ℂ)
      map_add' := fun a b ↦ by
        have h : T ((a + b).2.toLp (↑(a + b) : SimpleFunc α ℂ)) =
            T (a.2.toLp a) + T (b.2.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : T ((c • a).2.toLp (↑(c • a) : SimpleFunc α ℂ)) = c • T (a.2.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

private lemma simpleFunc_eLpNorm_eq_top_of_not_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {g : SimpleFunc α ℂ} (hg : ¬ MemLp g p μ) :
    eLpNorm g p μ = ∞ := by
  by_contra hne; exact hg (memLp_iff.mpr (lt_top_iff_ne_top.mpr hne))

/-- **Scalar `L²`--`Lʳ` Riesz--Thorin interpolation.** If `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν` satisfies
`‖T f‖₂ ≤ M₀ ‖f‖₂` on `L²` and `‖T f‖ᵣ ≤ M₁ ‖f‖ᵣ` on `L² ∩ Lʳ` for `1 ≤ r < ∞`, then for every
`θ ∈ (0, 1)` and `p⁻¹ = (1 - θ) / 2 + θ / r`, `‖T f‖ₚ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ₚ` for all
`f ∈ L² ∩ Lᵖ`. -/
theorem eLpNorm_apply_le_of_L2_and_Lr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    {r p : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * r⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp ℂ 2 μ, eLpNorm (T f) 2 ν ≤ (M₀ : ℝ≥0∞) * eLpNorm f 2 μ)
    (h₁ : ∀ f : Lp ℂ 2 μ, MemLp f r μ → eLpNorm (T f) r ν ≤ (M₁ : ℝ≥0∞) * eLpNorm f r μ)
    (f : Lp ℂ 2 μ) (hf : MemLp f p μ) :
    eLpNorm (T f) p ν ≤ ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.inv_le_one, hp]
    calc ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * r⁻¹
        ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 := by
          gcongr
          · exact ENNReal.inv_le_one.mpr one_le_two
          · exact ENNReal.inv_le_one.mpr hr1
      _ = ENNReal.ofReal ((1 - θ) + θ) := by
          rw [mul_one, mul_one, ENNReal.ofReal_add (sub_nonneg.mpr hθ.2.le) hθ.1.le]
      _ = 1 := by simp
  have hp_top : p ≠ ∞ := by
    rw [← ENNReal.inv_ne_zero, hp]
    exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hθ.2)).ne' (by simp)).trans_le
      le_self_add).ne'
  refine ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top T hp1
    hp_top (fun s hs ↦ ?_) f hf
  have hzero : ∀ {q : ℝ≥0∞}, q ≠ 0 → eLpNorm (T (hs.toLp s)) q ν = 0 →
      eLpNorm (T (hs.toLp s)) p ν ≤ ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm s p μ :=
    fun hq h ↦ by rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hq).1 h)]; simp
  have hs_r : ∀ (g : SimpleFunc α ℂ) (hg : MemLp g 2 μ), MemLp (hg.toLp g) r μ := fun g hg ↦
    ((SimpleFunc.memLp_iff_finMeasSupp hr0 hr_top).2
      ((SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).1 hg)).ae_eq
      hg.coeFn_toLp.symm
  rcases eq_or_ne M₀ 0 with rfl | hM₀
  · exact hzero two_ne_zero (nonpos_iff_eq_zero.1 ((h₀ _).trans_eq (by simp)))
  rcases eq_or_ne M₁ 0 with rfl | hM₁
  · exact hzero hr0 (nonpos_iff_eq_zero.1 ((h₁ _ (hs_r s hs)).trans_eq (by simp)))
  obtain ⟨U, hU⟩ := exists_linearMap_eq_toLp T
  have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U) (μ := μ)
    one_le_two hr1 hθ hp hp hp_top (M₀ := M₀) (M₁ := M₁) (fun g ↦ ?_) (fun g ↦ ?_) s
  · rwa [hU s hs] at key
  · by_cases hg : MemLp g 2 μ
    · rw [hU g hg]; exact (h₀ _).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
    · rw [simpleFunc_eLpNorm_eq_top_of_not_memLp hg, ENNReal.mul_top (by exact_mod_cast hM₀)]
      exact le_top
  · by_cases hg : MemLp g 2 μ
    · rw [hU g hg]; exact (h₁ _ (hs_r g hg)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
    · have hnot : ¬ MemLp g r μ := fun hgr ↦ hg <|
        (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).2
          ((SimpleFunc.memLp_iff_finMeasSupp hr0 hr_top).1 hgr)
      rw [simpleFunc_eLpNorm_eq_top_of_not_memLp hnot, ENNReal.mul_top (by exact_mod_cast hM₁)]
      exact le_top

end ScalarRieszThorin

/-! ### 2. Vector-Valued `ℓ²` `L²`--`Lʳ` Interpolation via Kahane Randomization -/

section VectorRieszThorin

private noncomputable def rademacherMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    @Measure (ι → ℤˣ) ⊤ :=
  let : MeasurableSpace (ι → ℤˣ) := ⊤
  ((Fintype.card (ι → ℤˣ) : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_rademacherMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    @IsProbabilityMeasure (ι → ℤˣ) ⊤ (rademacherMeasure ι) := by
  let : MeasurableSpace (ι → ℤˣ) := ⊤
  have : MeasurableSingletonClass (ι → ℤˣ) := ⟨fun _ ↦ trivial⟩
  refine ⟨?_⟩
  rw [rademacherMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma lintegral_rademacherMeasure_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → ℤˣ) → ℝ) (hh : ∀ ε, 0 ≤ h ε) :
    @lintegral (ι → ℤˣ) ⊤ (rademacherMeasure ι) (fun ε ↦ ENNReal.ofReal (h ε)) =
      ENNReal.ofReal (𝔼 ε : ι → ℤˣ, h ε) := by
  let : MeasurableSpace (ι → ℤˣ) := ⊤
  have : MeasurableSingletonClass (ι → ℤˣ) := ⟨fun _ ↦ trivial⟩
  rw [rademacherMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_count,
    tsum_fintype, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun ε _ ↦ hh ε)]

private lemma eLpNorm_rademacherSum_bounds {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] {μ : Measure α}
    (g : ι → α → ℂ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    let : MeasurableSpace (ι → ℤˣ) := ⊤
    eLpNorm (fun x ↦ (∑ i : ι, ‖g i x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) μ ≤
      (TauCeti.kahaneConst q 2 : ℝ≥0∞) *
        eLpNorm (fun z : α × (ι → ℤˣ) ↦ ∑ i : ι, ((z.2 i : ℤ) : ℂ) * g i z.1)
          (ENNReal.ofReal q) (μ.prod (rademacherMeasure ι)) ∧
    eLpNorm (fun z : α × (ι → ℤˣ) ↦ ∑ i : ι, ((z.2 i : ℤ) : ℂ) * g i z.1)
        (ENNReal.ofReal q) (μ.prod (rademacherMeasure ι)) ≤
      eLpNorm (fun x ↦ (∑ i : ι, ‖g i x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) μ := by
  let : MeasurableSpace (ι → ℤˣ) := ⊤
  have : MeasurableSingletonClass (ι → ℤˣ) := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (rademacherMeasure ι) := isProbabilityMeasure_rademacherMeasure ι
  set F : α × (ι → ℤˣ) → ℂ := fun z ↦ ∑ i : ι, ((z.2 i : ℤ) : ℂ) * g i z.1
  set S : α → ℝ := fun x ↦ (∑ i : ι, ‖g i x‖ ^ 2) ^ (1 / 2 : ℝ)
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hF_meas : AEStronglyMeasurable F (μ.prod (rademacherMeasure ι)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((measurable_of_countable (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℂ))).comp
        measurable_snd).aestronglyMeasurable.mul ((hg i).comp_fst)
  have hS_meas : AEStronglyMeasurable S μ :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hg i).norm.pow 2)
  have hS_nonneg : ∀ x, 0 ≤ S x := fun x ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have h_inner : ∀ x : α,
      ‖S x‖ₑ ^ q ≤ (TauCeti.kahaneConst q 2 : ℝ≥0∞) ^ q *
        ∫⁻ ε, ‖F (x, ε)‖ₑ ^ q ∂(rademacherMeasure ι) ∧
      ∫⁻ ε, ‖F (x, ε)‖ₑ ^ q ∂(rademacherMeasure ι) ≤ ‖S x‖ₑ ^ q := fun x ↦ by
    let a : ι → ℂ := fun i ↦ g i x
    have hnorm_a : ‖WithLp.toLp 2 a‖ = S x := by rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    have hFeq (ε : ι → ℤˣ) : ‖F (x, ε)‖ₑ ^ q = ENNReal.ofReal (‖∑ i : ι, ε i • a i‖ ^ q) := by
      have hsum : F (x, ε) = ∑ i : ι, ε i • a i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [a, Units.smul_def, zsmul_eq_mul]
      rw [hsum, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have hint : ∫⁻ ε, ‖F (x, ε)‖ₑ ^ q ∂(rademacherMeasure ι) =
        ENNReal.ofReal (TauCeti.rademacherMoment q a ^ q) := by
      simp_rw [hFeq]
      rw [lintegral_rademacherMeasure_ofReal _ (fun ε ↦ Real.rpow_nonneg (norm_nonneg _) _),
        TauCeti.rademacherMoment_rpow]
    have hlow : S x ≤ (TauCeti.kahaneConst q 2 : ℝ) * TauCeti.rademacherMoment q a := by
      rw [← hnorm_a, ← TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℂ a]
      exact TauCeti.rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment hq0 a
    have hup : TauCeti.rademacherMoment q a ≤ S x := by
      rw [← hnorm_a, ← TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℂ a,
        ← TauCeti.rademacherMoment_two]
      exact TauCeti.rademacherMoment_mono_exponent hq0 hq2 a
    have hS_enorm : ‖S x‖ₑ ^ q = ENNReal.ofReal (S x ^ q) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hS_nonneg x),
        ENNReal.ofReal_rpow_of_nonneg (hS_nonneg x) hq0.le]
    rw [hint, hS_enorm]
    constructor
    · rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hq0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
        ← Real.mul_rpow (NNReal.coe_nonneg _) (TauCeti.rademacherMoment_nonneg q a)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hS_nonneg x) hlow hq0.le)
    · exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg q a) hup hq0.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hS_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hF_meas,
    ENNReal.toReal_ofReal hq0.le, lintegral_prod _ (hF_meas.eNorm.pow_const q)]
  constructor
  · have hstep : ∫⁻ x, ‖S x‖ₑ ^ q ∂μ ≤
        (TauCeti.kahaneConst q 2 : ℝ≥0∞) ^ q *
          ∫⁻ x, ∫⁻ ε, ‖F (x, ε)‖ₑ ^ q ∂(rademacherMeasure ι) ∂μ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top)]
      exact lintegral_mono fun x ↦ (h_inner x).1
    calc (∫⁻ x, ‖S x‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ ((TauCeti.kahaneConst q 2 : ℝ≥0∞) ^ q *
            ∫⁻ x, ∫⁻ ε, ‖F (x, ε)‖ₑ ^ q ∂(rademacherMeasure ι) ∂μ) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hstep (one_div_nonneg.mpr hq0.le)
      _ = (TauCeti.kahaneConst q 2 : ℝ≥0∞) *
            (∫⁻ x, ∫⁻ ε, ‖F (x, ε)‖ₑ ^ q ∂(rademacherMeasure ι) ∂μ) ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  · exact ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ (h_inner x).2) (one_div_nonneg.mpr hq0.le)

/-- **Vector-valued `ℓ²` `L²`--`Lʳ` interpolation.** Let `U : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` be a
finite family of bounded operators on `L²(μ)` whose `ℓ²` square function is bounded on `L²` with
constant `M₀` and on `L² ∩ Lʳ` with constant `M₁` for `1 < r ≤ 2`. Then for `θ ∈ (0, 1)` and
`p⁻¹ = (1 - θ) / 2 + θ / r`, the `ℓ²` square function is bounded on `L² ∩ Lᵖ` with constant
`TauCeti.kahaneConst p 2 * M₀ ^ (1 - θ) * M₁ ^ θ` (independent of `ι`). -/
theorem eLpNorm_sq_apply_le_of_L2_and_Lr {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (U : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {r p : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * r⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp ℂ 2 μ,
      eLpNorm (fun x ↦ (∑ i : ι, ‖U i f x‖ ^ 2) ^ (1 / 2 : ℝ)) 2 μ ≤
        (M₀ : ℝ≥0∞) * eLpNorm f 2 μ)
    (h₁ : ∀ f : Lp ℂ 2 μ, MemLp f (ENNReal.ofReal r) μ →
      eLpNorm (fun x ↦ (∑ i : ι, ‖U i f x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) μ ≤
        (M₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) μ)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (fun x ↦ (∑ i : ι, ‖U i f x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) μ ≤
      ((TauCeti.kahaneConst p 2 * M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  classical
  let : MeasurableSpace (ι → ℤˣ) := ⊤
  have : MeasurableSingletonClass (ι → ℤˣ) := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (rademacherMeasure ι) := isProbabilityMeasure_rademacherMeasure ι
  set ν := μ.prod (rademacherMeasure ι)
  let F : Lp ℂ 2 μ → α × (ι → ℤˣ) → ℂ :=
    fun g z ↦ ∑ i : ι, ((z.2 i : ℤ) : ℂ) * U i g z.1
  have hF_L2 : ∀ g : Lp ℂ 2 μ, eLpNorm (F g) 2 ν ≤ (M₀ : ℝ≥0∞) * eLpNorm g 2 μ := fun g ↦ by
    have hbd := (eLpNorm_rademacherSum_bounds (fun i ↦ (U i g : α → ℂ))
      (fun i ↦ Lp.aestronglyMeasurable _) one_le_two le_rfl).2
    rw [ENNReal.ofReal_ofNat] at hbd; exact hbd.trans (h₀ g)
  have hF_mem2 : ∀ g : Lp ℂ 2 μ, MemLp (F g) 2 ν := fun g ↦
    memLp_iff.mpr ((hF_L2 g).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top g)))
  let Llin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun g ↦ (hF_mem2 g).toLp (F g)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        have h_ae : ∀ᵐ x ∂μ, ∀ i : ι, U i (g₁ + g₂) x = U i g₁ x + U i g₂ x := by
          rw [ae_all_iff]; intro i
          filter_upwards [Lp.coeFn_add (U i g₁) (U i g₂)] with x hx
          rw [map_add, hx, Pi.add_apply]
        have h_prod : ∀ᵐ z ∂ν, F (g₁ + g₂) z = F g₁ z + F g₂ z := by
          filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h_ae]
            with z hz
          simp only [F, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i, mul_add]
        filter_upwards [(hF_mem2 (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((hF_mem2 g₁).toLp (F g₁)) ((hF_mem2 g₂).toLp (F g₂)),
          (hF_mem2 g₁).coeFn_toLp, (hF_mem2 g₂).coeFn_toLp, h_prod] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        have h_ae : ∀ᵐ x ∂μ, ∀ i : ι, U i (c • g) x = c * U i g x := by
          rw [ae_all_iff]; intro i
          filter_upwards [Lp.coeFn_smul c (U i g)] with x hx
          rw [map_smul, hx, Pi.smul_apply, smul_eq_mul]
        have h_prod : ∀ᵐ z ∂ν, F (c • g) z = c * F g z := by
          filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h_ae]
            with z hz
          simp only [F, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]; ring
        filter_upwards [(hF_mem2 (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((hF_mem2 g).toLp (F g)), (hF_mem2 g).coeFn_toLp, h_prod]
          with z h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul, h4] }
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν := Llin.mkContinuous (M₀ : ℝ) fun g ↦ by
    change ‖(hF_mem2 g).toLp (F g)‖ ≤ (M₀ : ℝ) * ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def,
      show (M₀ : ℝ) * (eLpNorm (g : α → ℂ) 2 μ).toReal =
        ((M₀ : ℝ≥0∞) * eLpNorm (g : α → ℂ) 2 μ).toReal by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal]]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top g)) (hF_L2 g)
  have hL_ae (g : Lp ℂ 2 μ) : (L g : α × (ι → ℤˣ) → ℂ) =ᵐ[ν] F g := (hF_mem2 g).coeFn_toLp
  have hL₀ (g : Lp ℂ 2 μ) : eLpNorm (L g) 2 ν ≤ (M₀ : ℝ≥0∞) * eLpNorm g 2 μ := by
    rw [eLpNorm_congr_ae (hL_ae g)]; exact hF_L2 g
  have hL₁ (g : Lp ℂ 2 μ) (hg : MemLp g (ENNReal.ofReal r) μ) :
      eLpNorm (L g) (ENNReal.ofReal r) ν ≤ (M₁ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal r) μ := by
    rw [eLpNorm_congr_ae (hL_ae g)]
    exact ((eLpNorm_rademacherSum_bounds (fun i ↦ (U i g : α → ℂ))
      (fun i ↦ Lp.aestronglyMeasurable _) hr1.le hr2).2).trans (h₁ g hg)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hp0 : 0 < p := inv_pos.mp <| by
    rw [hp]
    have h1 : 0 < (1 - θ) * (2 : ℝ)⁻¹ := mul_pos (sub_pos.mpr hθ.2) (by norm_num)
    have h2 : 0 < θ * r⁻¹ := mul_pos hθ.1 (inv_pos.mpr hr0)
    linarith
  have hp1 : 1 ≤ p := by
    have hlt : p⁻¹ < 1 := by
      rw [hp]; have hr_inv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1; nlinarith [hθ.1, hθ.2]
    exact (inv_le_one_iff₀.mp hlt.le).resolve_left (not_le.mpr hp0)
  have hp2 : p ≤ 2 := by
    have hge : (2 : ℝ)⁻¹ ≤ p⁻¹ := by
      rw [hp]; have hr_inv : (2 : ℝ)⁻¹ ≤ r⁻¹ := (inv_le_inv₀ two_pos hr0).mpr hr2
      nlinarith [hθ.1, hθ.2]
    exact (inv_le_inv₀ two_pos hp0).mp hge
  have hp_enn : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (ENNReal.ofReal r)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, hp,
      ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2.le) (by norm_num))
        (mul_nonneg hθ.1.le (inv_nonneg.mpr hr0.le)),
      ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le), ENNReal.ofReal_mul hθ.1.le,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_inv_of_pos hr0]
  have hrt := eLpNorm_apply_le_of_L2_and_Lr L (r := ENNReal.ofReal r) (p := ENNReal.ofReal p)
    (by simpa using ENNReal.ofReal_le_ofReal hr1.le) ENNReal.ofReal_ne_top hθ hp_enn hL₀ hL₁ f hf
  rw [eLpNorm_congr_ae (hL_ae f)] at hrt
  calc eLpNorm (fun x ↦ (∑ i : ι, ‖U i f x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) μ
      ≤ (TauCeti.kahaneConst p 2 : ℝ≥0∞) * eLpNorm (F f) (ENNReal.ofReal p) ν :=
        (eLpNorm_rademacherSum_bounds (fun i ↦ (U i f : α → ℂ))
          (fun i ↦ Lp.aestronglyMeasurable _) hp1 hp2).1
    _ ≤ (TauCeti.kahaneConst p 2 : ℝ≥0∞) *
          (((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) μ) := by gcongr
    _ = ((TauCeti.kahaneConst p 2 * M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f (ENNReal.ofReal p) μ := by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_assoc]

end VectorRieszThorin

/-! ### 3. Dyadic Curve Operators and Maximal Operator -/

section DyadicCurveOperators

/-- The `k`-th signed dyadic curve convolution operator along `γ`:
`(T_k f)(x) = ∫_{2^k ≤ |t| < 2^{k+1}} f(x - γ(t)) / t dt`. -/
noncomputable def curvedDyadicOp {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}, f (x - γ t) / (t : ℂ)

theorem curvedDyadicOp_def {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    curvedDyadicOp γ k f = fun x ↦
      ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}, f (x - γ t) / (t : ℂ) := by rfl

@[simp]
theorem curvedDyadicOp_apply {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicOp γ k f x =
      ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}, f (x - γ t) / (t : ℂ) := by rfl

/-- The `k`-th unsigned dyadic curve convolution operator along `γ`:
`(|T|_k f)(x) = ∫_{2^k ≤ |t| < 2^{k+1}} f(x - γ(t)) / |t| dt`. -/
noncomputable def curvedDyadicAbsOp {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}, f (x - γ t) / ((|t| : ℝ) : ℂ)

theorem curvedDyadicAbsOp_def {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    curvedDyadicAbsOp γ k f = fun x ↦ ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
      f (x - γ t) / ((|t| : ℝ) : ℂ) := by rfl

@[simp]
theorem curvedDyadicAbsOp_apply {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicAbsOp γ k f x = ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
      f (x - γ t) / ((|t| : ℝ) : ℂ) := by rfl

/-- The dyadic curved maximal operator along `γ`:
`M_γ f(x) = sup_{k ∈ ℤ} ∫_{2^k ≤ |t| < 2^{k+1}} ‖f(x - γ(t))‖ / |t| dt`. -/
noncomputable def curvedDyadicMaximal {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ k : ℤ, ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
    ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|

theorem curvedDyadicMaximal_def {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    curvedDyadicMaximal γ f = fun x ↦ ⨆ k : ℤ, ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧
      |t| < (2 : ℝ) ^ (k + 1)}, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t| := by rfl

@[simp]
theorem curvedDyadicMaximal_apply {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicMaximal γ f x = ⨆ k : ℤ, ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧
      |t| < (2 : ℝ) ^ (k + 1)}, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t| := by rfl

private lemma dyadicShell_eq_union (k : ℤ) :
    {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)} =
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∪ Ioc (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by linarith [h'.2]⟩
  · rw [abs_of_neg ht]
    exact ⟨fun h ↦ Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ h.elim (fun h' ↦ by linarith [h'.1])
        fun h' ↦ ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩

private lemma measurableSet_dyadicShell (k : ℤ) :
    MeasurableSet {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)} := by
  rw [dyadicShell_eq_union]; exact measurableSet_Ico.union measurableSet_Ioc

private lemma integrableOn_inv_abs_dyadicShell (k : ℤ) :
    IntegrableOn (fun t : ℝ ↦ (|t| : ℝ)⁻¹)
      {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)} volume := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hmeas : volume {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)} < ∞ := by
    rw [dyadicShell_eq_union]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)
  exact IntegrableOn.of_bound hmeas continuous_abs.measurable.inv.aestronglyMeasurable
    ((2 : ℝ) ^ k)⁻¹ (ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t ht ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg t))]
      exact (inv_le_inv₀ (ha.trans_le ht.1) ha).mpr ht.1)

/-- The integral of `|t|⁻¹` over the dyadic shell `{t | 2^k ≤ |t| < 2^(k+1)}` equals `2 log 2`. -/
theorem integral_inv_abs_dyadicShell (k : ℤ) :
    ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}, (|t| : ℝ)⁻¹ =
      2 * Real.log 2 := by
  set a : ℝ := (2 : ℝ) ^ k; set b : ℝ := (2 : ℝ) ^ (k + 1)
  have ha : 0 < a := zpow_pos two_pos k; have hb : 0 < b := zpow_pos two_pos (k + 1)
  have hab : a ≤ b := by
    have : b = 2 * a := by simp only [a, b, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
    linarith
  have hIco : ∫ t in Ico a b, (|t| : ℝ)⁻¹ = Real.log 2 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hcongr : ∫ t in a..b, (|t| : ℝ)⁻¹ = ∫ t in a..b, t⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht; rw [abs_of_nonneg (ha.le.trans ht.1)]
    rw [hcongr, integral_inv_of_pos ha hb,
      show b / a = 2 by simp only [a, b, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; field_simp]
  have hIoc_neg : ∫ t in Ioc (-b) (-a), (|t| : ℝ)⁻¹ = Real.log 2 := by
    rw [← intervalIntegral.integral_of_le (neg_le_neg hab)]
    have hneg : ∫ t in (-b)..(-a), (|t| : ℝ)⁻¹ = ∫ t in a..b, (|-t| : ℝ)⁻¹ := by
      simpa using intervalIntegral.integral_comp_neg (fun t : ℝ ↦ (|t| : ℝ)⁻¹) (a := -b) (b := -a)
    rw [hneg]; simp_rw [abs_neg]
    rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc]; exact hIco
  rw [dyadicShell_eq_union, setIntegral_union
    (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.1, ht2.2]) measurableSet_Ioc
    ((integrableOn_inv_abs_dyadicShell k).mono_set
      (by rw [dyadicShell_eq_union]; exact subset_union_left))
    ((integrableOn_inv_abs_dyadicShell k).mono_set
      (by rw [dyadicShell_eq_union]; exact subset_union_right)),
    hIco, hIoc_neg]; ring

/-- The Lebesgue integral of `(ENNReal.ofReal |t|)⁻¹` over the `k`-th dyadic shell equals
`ENNReal.ofReal (2 * Real.log 2)`. -/
theorem lintegral_inv_abs_dyadicShell (k : ℤ) :
    ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
      (ENNReal.ofReal |t|)⁻¹ = ENNReal.ofReal (2 * Real.log 2) := by
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t ht ↦
      (ENNReal.ofReal_inv_of_pos ((zpow_pos two_pos k).trans_le ht.1)).symm),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_abs_dyadicShell k)
      (ae_of_all _ fun t ↦ inv_nonneg.mpr (abs_nonneg t)),
    integral_inv_abs_dyadicShell k]

private lemma quasiMeasurePreserving_sub_gamma {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (ν : Measure ℝ) [SFinite ν] :
    QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - γ p.2) (volume.prod ν) volume := by
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - γ p.2) :=
    measurable_fst.sub (hγ.comp measurable_snd)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs)]
  have hzero (t : ℝ) : volume ((fun x : EuclideanSpace ℝ (Fin d) ↦ (x, t)) ⁻¹'
      ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - γ p.2) ⁻¹' s)) = 0 := by
    change volume ((fun x ↦ x - γ t) ⁻¹' s) = 0
    rw [(measurePreserving_sub_right volume (γ t)).measure_preimage hs.nullMeasurableSet, hvol]
  simp [hzero]

private lemma lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (mem_insert_self a t)), ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma enorm_curvedDyadicOp_le_lintegral {d : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖curvedDyadicOp γ k f x‖ₑ ≤
      ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t| := by
  rw [curvedDyadicOp_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae
    (ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t ht ↦ ?_))
  rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
    ENNReal.ofReal_div_of_pos ((zpow_pos two_pos k).trans_le ht.1), ofReal_norm]

private lemma enorm_curvedDyadicAbsOp_le_lintegral {d : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖curvedDyadicAbsOp γ k f x‖ₑ ≤
      ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t| := by
  rw [curvedDyadicAbsOp_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae
    (ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t ht ↦ ?_))
  rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs,
    ENNReal.ofReal_div_of_pos ((zpow_pos two_pos k).trans_le ht.1), ofReal_norm]

/-- Pointwise domination of `curvedDyadicOp` by the dyadic maximal operator. -/
theorem norm_curvedDyadicOp_le_curvedDyadicMaximal {d : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖curvedDyadicOp γ k f x‖ₑ ≤ curvedDyadicMaximal γ f x :=
  (enorm_curvedDyadicOp_le_lintegral γ k f x).trans (le_iSup_of_le k le_rfl)

/-- Pointwise domination of `curvedDyadicAbsOp` by the dyadic maximal operator. -/
theorem norm_curvedDyadicAbsOp_le_curvedDyadicMaximal {d : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖curvedDyadicAbsOp γ k f x‖ₑ ≤ curvedDyadicMaximal γ f x :=
  (enorm_curvedDyadicAbsOp_le_lintegral γ k f x).trans (le_iSup_of_le k le_rfl)

/-- The signed dyadic curve operator is pointwise dominated in norm by the unsigned operator
applied to `‖f‖`. -/
theorem norm_curvedDyadicOp_le_norm_curvedDyadicAbsOp {d : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖curvedDyadicOp γ k f x‖ ≤ ‖curvedDyadicAbsOp γ k (fun y ↦ (‖f y‖ : ℂ)) x‖ := by
  set S : Set ℝ := {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  by_cases hint : IntegrableOn (fun t : ℝ ↦ f (x - γ t) / (t : ℂ)) S volume
  · have hreal : curvedDyadicAbsOp γ k (fun y ↦ (‖f y‖ : ℂ)) x =
        Complex.ofReal (∫ t in S, ‖f (x - γ t)‖ / |t|) := by
      rw [curvedDyadicAbsOp_apply]; simp_rw [← Complex.ofReal_div]; exact integral_ofReal
    rw [hreal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun t ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)),
      curvedDyadicOp_apply]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    simp [Complex.norm_real, Real.norm_eq_abs]
  · rw [curvedDyadicOp_apply, integral_undef hint, norm_zero]; exact norm_nonneg _

private lemma aestronglyMeasurable_dyadicKernel {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) (k : ℤ) {w : ℝ → ℂ} (hw : Measurable w)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x ↦
      ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}, f (x - γ t) * w t) volume := by
  set ν := volume.restrict {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  have h1 := hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_gamma hγ ν)
  have h2 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ w p.2) (volume.prod ν) :=
    (hw.comp measurable_snd).aestronglyMeasurable
  have hm := h1.mul h2
  rw [show ((f ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - γ p.2) *
      fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ w p.2) =
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (p.1 - γ p.2) * w p.2) by rfl] at hm
  exact hm.integral_prod_right'

/-- `a.e.` strong measurability of `curvedDyadicOp γ k f`. -/
theorem aestronglyMeasurable_curvedDyadicOp {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) (k : ℤ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (curvedDyadicOp γ k f) volume := by
  simpa only [curvedDyadicOp_def, div_eq_mul_inv] using
    aestronglyMeasurable_dyadicKernel hγ k (w := fun t : ℝ ↦ (t : ℂ)⁻¹)
      Complex.continuous_ofReal.measurable.inv hf

/-- `a.e.` strong measurability of `curvedDyadicAbsOp γ k f`. -/
theorem aestronglyMeasurable_curvedDyadicAbsOp {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) (k : ℤ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (curvedDyadicAbsOp γ k f) volume := by
  simpa only [curvedDyadicAbsOp_def, div_eq_mul_inv] using
    aestronglyMeasurable_dyadicKernel hγ k (w := fun t : ℝ ↦ ((|t| : ℝ) : ℂ)⁻¹)
      (Complex.continuous_ofReal.measurable.comp continuous_abs.measurable).inv hf

private lemma aemeasurable_dyadicShell_prod {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) (k : ℤ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ‖f (p.1 - γ p.2)‖ₑ / ENNReal.ofReal |p.2|)
      (volume.prod (volume.restrict {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)})) := by
  set ν := volume.restrict {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  have h1 := (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_gamma hγ ν)).eNorm
  have h2 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (ENNReal.ofReal |p.2|)⁻¹)
      (volume.prod ν) :=
    ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).inv.comp
      measurable_snd).aemeasurable
  have hm := h1.mul h2
  rwa [show ((fun x ↦ ‖(f ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - γ p.2) x‖ₑ) *
      fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (ENNReal.ofReal |p.2|)⁻¹) =
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖f (p.1 - γ p.2)‖ₑ / ENNReal.ofReal |p.2|) by
    ext p; simp [div_eq_mul_inv]] at hm

/-- `a.e.` measurability of `curvedDyadicMaximal γ f`. -/
theorem aemeasurable_curvedDyadicMaximal {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEMeasurable (curvedDyadicMaximal γ f) volume :=
  AEMeasurable.iSup fun k ↦ (aemeasurable_dyadicShell_prod hγ k hf).lintegral_prod_right'

private lemma ae_dyadicShell_lintegral_le_top {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) (k : ℤ) {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    ∀ᵐ x ∂volume,
      ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t| ≤
      ENNReal.ofReal (2 * Real.log 2) * eLpNormEssSup f volume := by
  set S : Set ℝ := {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  have h_prod := QuasiMeasurePreserving.ae (quasiMeasurePreserving_sub_gamma hγ (volume.restrict S))
    (ae_le_eLpNormEssSup (f := f) (μ := volume))
  have hinv_meas : AEMeasurable (fun t : ℝ ↦ (ENNReal.ofReal |t|)⁻¹) (volume.restrict S) :=
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable).inv.aemeasurable
  filter_upwards [Measure.ae_ae_of_ae_prod h_prod] with x hx
  calc ∫⁻ t in S, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|
      ≤ ∫⁻ t in S, eLpNormEssSup f volume * (ENNReal.ofReal |t|)⁻¹ :=
        lintegral_mono_ae (hx.mono fun t ht ↦ by rw [div_eq_mul_inv]; gcongr)
    _ = eLpNormEssSup f volume * ∫⁻ t in S, (ENNReal.ofReal |t|)⁻¹ :=
        lintegral_const_mul'' (eLpNormEssSup f volume) hinv_meas
    _ = ENNReal.ofReal (2 * Real.log 2) * eLpNormEssSup f volume := by
        rw [lintegral_inv_abs_dyadicShell k, mul_comm]

private lemma eLpNorm_dyadicShell_lintegral_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|) p volume ≤
      ENNReal.ofReal (2 * Real.log 2) * eLpNorm f p volume := by
  set S : Set ℝ := {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  have hmeas_prod := aemeasurable_dyadicShell_prod hγ k hf
  have hG_meas : AEStronglyMeasurable
      (fun x ↦ ∫⁻ t in S, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|) volume :=
    hmeas_prod.lintegral_prod_right'.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hG_meas, eLpNorm_exponent_top hf]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_dyadicShell_lintegral_le_top hγ k (f := f)] with x hx
    simpa only [eNorm_eq_self] using hx
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf]
    simp only [eNorm_eq_self]
    refine (TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := volume.restrict S)
      (f := fun x t ↦ ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|) hmeas_prod hq1).trans_eq ?_
    have hinner : ∀ t ∈ S,
        (∫⁻ x, (‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|) ^ p.toReal ∂volume) ^ (1 / p.toReal) =
          (ENNReal.ofReal |t|)⁻¹ * (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
      intro t _
      have h_eq (x : EuclideanSpace ℝ (Fin d)) :
          (‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|) ^ p.toReal =
            ((ENNReal.ofReal |t|)⁻¹) ^ p.toReal * ‖f (x - γ t)‖ₑ ^ p.toReal := by
        rw [div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      have hf_t : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f (x - γ t)‖ₑ ^ p.toReal)
          volume :=
        (hf.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume (γ t)).quasiMeasurePreserving).eNorm.pow_const _
      simp_rw [h_eq]
      rw [lintegral_const_mul'' _ hf_t,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        lintegral_sub_right_eq_self (fun y ↦ ‖f y‖ₑ ^ p.toReal) (γ t)]
    have hinv_meas : AEMeasurable (fun t : ℝ ↦ (ENNReal.ofReal |t|)⁻¹) (volume.restrict S) :=
      (ENNReal.measurable_ofReal.comp continuous_abs.measurable).inv.aemeasurable
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem (measurableSet_dyadicShell k) hinner),
      lintegral_mul_const'' _ hinv_meas, lintegral_inv_abs_dyadicShell k]

/-- `L^∞` bound for `curvedDyadicMaximal` with constant `2 log 2`. -/
theorem eLpNorm_curvedDyadicMaximal_top_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (curvedDyadicMaximal γ f) ∞ volume ≤
      ENNReal.ofReal (2 * Real.log 2) * eLpNorm f ∞ volume := by
  rw [eLpNorm_exponent_top (aemeasurable_curvedDyadicMaximal hγ hf).aestronglyMeasurable,
    eLpNorm_exponent_top hf]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_dyadicShell_lintegral_le_top hγ k (f := f)] with x hx
  simp only [eNorm_eq_self, curvedDyadicMaximal_apply]; exact iSup_le hx

/-- Universal `Lᵖ` bound (`1 ≤ p ≤ ∞`) for `curvedDyadicOp` with constant `2 log 2`. -/
theorem eLpNorm_curvedDyadicOp_le {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    (k : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (curvedDyadicOp γ k f) p volume ≤
      ENNReal.ofReal (2 * Real.log 2) * eLpNorm f p volume :=
  (eLpNorm_mono_eNorm (aestronglyMeasurable_curvedDyadicOp hγ k hf) fun x ↦ by
    simpa only [eNorm_eq_self] using enorm_curvedDyadicOp_le_lintegral γ k f x).trans
    (eLpNorm_dyadicShell_lintegral_le hγ k hp hf)

/-- Universal `Lᵖ` bound (`1 ≤ p ≤ ∞`) for `curvedDyadicAbsOp` with constant `2 log 2`. -/
theorem eLpNorm_curvedDyadicAbsOp_le {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    (k : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (curvedDyadicAbsOp γ k f) p volume ≤
      ENNReal.ofReal (2 * Real.log 2) * eLpNorm f p volume :=
  (eLpNorm_mono_eNorm (aestronglyMeasurable_curvedDyadicAbsOp hγ k hf) fun x ↦ by
    simpa only [eNorm_eq_self] using enorm_curvedDyadicAbsOp_le_lintegral γ k f x).trans
    (eLpNorm_dyadicShell_lintegral_le hγ k hp hf)

private lemma fourier_dyadicKernel_eq {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) (k : ℤ) {w : ℝ → ℂ} (hw_meas : Measurable w)
    (hw_norm : ∀ t ∈ {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}, ‖w t‖ = |t|⁻¹)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        f (x - γ t) * w t) ξ =
      (∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) * w t) * 𝓕 f ξ := by
  set S : Set ℝ := {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  set ν : Measure ℝ := volume.restrict S
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.fourierChar (-inner ℝ p.1 ξ) • (f (p.1 - γ p.2) * w p.2)) (volume.prod ν) := by
    rw [integrable_prod_iff']
    · constructor
      · refine ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t _ ↦ ?_
        exact (Real.fourierIntegral_convergent_iff ξ).mpr
          ((hf.comp_sub_right (γ t)).mul_const (w t))
      · have hnorm_eq : ∀ t ∈ S,
            ∫ x : EuclideanSpace ℝ (Fin d),
              ‖Real.fourierChar (-inner ℝ x ξ) • (f (x - γ t) * w t)‖ ∂volume =
            (|t| : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ∂volume := fun t ht ↦ by
          have h1 (x : EuclideanSpace ℝ (Fin d)) :
              ‖Real.fourierChar (-inner ℝ x ξ) • (f (x - γ t) * w t)‖ =
                ‖f (x - γ t)‖ * |t|⁻¹ := by
            rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul,
              hw_norm t ht]
          simp_rw [h1]
          rw [integral_mul_const,
            show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f (x - γ t)‖) =
              fun x ↦ ‖f (x + (-γ t))‖ by ext x; rw [sub_eq_add_neg],
            integral_add_right_eq_self (fun y ↦ ‖f y‖) (-γ t), mul_comm]
        exact ((integrableOn_inv_abs_dyadicShell k).mul_const _).congr <| by
          filter_upwards [ae_restrict_of_forall_mem (measurableSet_dyadicShell k) hnorm_eq]
            with t ht using ht.symm
    · have h1 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ))
          (volume.prod ν) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_fst.inner continuous_const).neg)).aestronglyMeasurable
      have h2 := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_gamma hγ ν)
      have h3 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ w p.2)
          (volume.prod ν) := (hw_meas.comp measurable_snd).aestronglyMeasurable
      have hm := h1.mul (h2.mul h3)
      rwa [show ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ)) *
          ((f ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - γ p.2) *
            fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ w p.2)) =
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Real.fourierChar (-inner ℝ p.1 ξ) • (f (p.1 - γ p.2) * w p.2)) by
        ext p; simp [Circle.smul_def, smul_eq_mul]] at hm
  rw [Real.fourier_eq]
  have hpush : ∫ x : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-inner ℝ x ξ) • (∫ t in S, f (x - γ t) * w t) ∂volume =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ t in S, Real.fourierChar (-inner ℝ x ξ) • (f (x - γ t) * w t) ∂volume :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp_rw [Circle.smul_def, smul_eq_mul]; exact (integral_const_mul _ _).symm)
  rw [hpush, integral_integral_swap hprod_int]
  have hinner (t : ℝ) :
      ∫ x : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-inner ℝ x ξ) • (f (x - γ t) * w t) ∂volume =
      (Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) * w t) * 𝓕 f ξ := by
    rw [← integral_add_right_eq_self
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-inner ℝ x ξ) • (f (x - γ t) * w t)) (γ t)]
    have hpt (y : EuclideanSpace ℝ (Fin d)) :
        Real.fourierChar (-inner ℝ (y + γ t) ξ) • (f (y + γ t - γ t) * w t) =
          (Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) * w t) *
            (Real.fourierChar (-inner ℝ y ξ) • f y) := by
      rw [add_sub_cancel_right, inner_add_left, neg_add, AddChar.map_add_eq_mul, mul_smul]
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_comm (γ t) ξ]
      push_cast; ring_nf
    simp_rw [hpt, integral_const_mul, Real.fourier_eq]
  simp_rw [hinner, integral_mul_const]; rfl

/-- Fourier transform identity for `curvedDyadicOp` on integrable functions. -/
theorem fourier_curvedDyadicOp {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    (k : ℤ) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (curvedDyadicOp γ k f) ξ =
      (∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / (t : ℂ)) *
        𝓕 f ξ := by
  simpa only [curvedDyadicOp_def, div_eq_mul_inv] using
    fourier_dyadicKernel_eq hγ k (w := fun t : ℝ ↦ (t : ℂ)⁻¹)
      Complex.continuous_ofReal.measurable.inv
      (fun t _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]) hf ξ

/-- Fourier transform identity for `curvedDyadicAbsOp` on integrable functions. -/
theorem fourier_curvedDyadicAbsOp {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    (k : ℤ) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (curvedDyadicAbsOp γ k f) ξ =
      (∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / ((|t| : ℝ) : ℂ)) *
        𝓕 f ξ := by
  simpa only [curvedDyadicAbsOp_def, div_eq_mul_inv] using
    fourier_dyadicKernel_eq hγ k (w := fun t : ℝ ↦ ((|t| : ℝ) : ℂ)⁻¹)
      (Complex.continuous_ofReal.measurable.comp continuous_abs.measurable).inv
      (fun t _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]) hf ξ

end DyadicCurveOperators

/-! ### 4. Vector-Valued Maximal Domination (Key Lemma 1) -/

section VectorMaximalDomination

private lemma maximal_bound_ne_zero {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : Measurable γ) {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume) :
    B ≠ 0 := by
  intro hB0; subst hB0
  set S₀ : Set ℝ := {t : ℝ | (2 : ℝ) ^ (0 : ℤ) ≤ |t| ∧ |t| < (2 : ℝ) ^ ((0 : ℤ) + 1)}
  have hS₀_pos : 0 < volume S₀ :=
    (by simp : (0 : ℝ≥0∞) < volume (Ico (1 : ℝ) 2)).trans_le (measure_mono fun t ht ↦ by
      simp only [S₀, Set.mem_ofPred_eq, zpow_zero, zero_add, zpow_one]
      rw [abs_of_nonneg (zero_le_one.trans ht.1)]; exact ht)
  have hnot_all : ¬ ∀ n : ℕ, volume (S₀ ∩ {t : ℝ | ‖γ t‖ ≤ (n : ℝ)}) = 0 := fun hall ↦
    hS₀_pos.ne' (measure_mono_null (t := ⋃ n : ℕ, S₀ ∩ {t : ℝ | ‖γ t‖ ≤ (n : ℝ)})
      (fun t ht ↦ let ⟨n, hn⟩ := exists_nat_ge ‖γ t‖; Set.mem_iUnion.mpr ⟨n, ht, hn⟩)
      (measure_iUnion_null hall))
  push Not at hnot_all; obtain ⟨N, hN⟩ := hnot_all
  set E₀ : Set ℝ := S₀ ∩ {t : ℝ | ‖γ t‖ ≤ (N : ℝ)}
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_dyadicShell 0).inter (measurableSet_le hγ.norm measurable_const)
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    (Metric.closedBall 0 (2 * (N : ℝ) + 1)).indicator (fun _ ↦ 1)
  have hae0 : curvedDyadicMaximal γ g =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq₀)).ne').mp <|
      nonpos_iff_eq_zero.mp ((hmax g (aestronglyMeasurable_const.indicator
        measurableSet_closedBall)).trans_eq (by simp))
  have hsub_null : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1) ⊆
      {x | curvedDyadicMaximal γ g x ≠ 0} := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hlow : (2 : ℝ≥0∞)⁻¹ * volume E₀ ≤ curvedDyadicMaximal γ g x := by
      rw [curvedDyadicMaximal_apply]
      refine le_iSup_of_le (0 : ℤ) ?_
      calc (2 : ℝ≥0∞)⁻¹ * volume E₀ = ∫⁻ _ in E₀, (2 : ℝ≥0∞)⁻¹ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in E₀, ‖g (x - γ t)‖ₑ / ENNReal.ofReal |t| :=
            lintegral_mono_ae (ae_restrict_of_forall_mem hE₀_meas fun t ht ↦ by
              have hmem : x - γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
                  (2 * (N : ℝ) + 1) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                have hγN : ‖γ t‖ ≤ (N : ℝ) := ht.2
                linarith [norm_sub_le x (γ t), hx.le, hγN]
              have ht2 : ENNReal.ofReal |t| ≤ 2 := by
                have hlt : |t| < 2 := by simpa [S₀] using ht.1.2
                simpa using ENNReal.ofReal_le_ofReal hlt.le
              rw [show ‖g (x - γ t)‖ₑ = 1 by simp [g, Set.indicator_of_mem hmem], one_div]
              exact ENNReal.inv_le_inv.mpr ht2)
        _ ≤ ∫⁻ t in S₀, ‖g (x - γ t)‖ₑ / ENNReal.ofReal |t| :=
            lintegral_mono_set Set.inter_subset_left
    exact (ENNReal.mul_pos (by simp) hN).trans_le hlow |>.ne'
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity)).ne'
    (measure_mono_null hsub_null (measure_eq_zero_iff_ae_notMem.mpr
      (hae0.mono fun _ hx ↦ not_not.mpr hx)))

private lemma eLpNorm_curvedDyadicMaximal_neg_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) {q₀ : ℝ} {B : ℝ≥0}
    (hmax : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (curvedDyadicMaximal (-γ) g) (ENNReal.ofReal q₀) volume ≤
      (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume := by
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → _) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).measurePreserving
  have hg_neg : AEStronglyMeasurable (g ∘ Neg.neg) volume := hg.comp_measurePreserving hmp
  have hpt : curvedDyadicMaximal (-γ) g = (curvedDyadicMaximal γ (g ∘ Neg.neg)) ∘ Neg.neg := by
    ext x; simp only [curvedDyadicMaximal_apply, Function.comp_apply, Pi.neg_apply, sub_neg_eq_add]
    congr 1; ext k; congr 1; ext t; congr 2; rw [sub_eq_add_neg, ← neg_add, neg_neg]
  rw [hpt, eLpNorm_comp_measurePreserving
    (aemeasurable_curvedDyadicMaximal hγ hg_neg).aestronglyMeasurable hmp]
  exact (hmax (g ∘ Neg.neg) hg_neg).trans_eq (by rw [eLpNorm_comp_measurePreserving hg hmp])

private lemma ae_enorm_curvedDyadicAbsOp_sq_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {h : EuclideanSpace ℝ (Fin d) → ℂ} (hh : AEStronglyMeasurable h volume) :
    ∀ᵐ x ∂volume, ‖curvedDyadicAbsOp γ k h x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * Real.log 2) *
        ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
          ‖h (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t| := by
  set S : Set ℝ := {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  set h' := hh.mk h
  filter_upwards [Measure.ae_ae_of_ae_prod (QuasiMeasurePreserving.ae
    (quasiMeasurePreserving_sub_gamma hγ (volume.restrict S)) hh.ae_eq_mk)] with x hx
  have hmeas_t : AEMeasurable (fun t : ℝ ↦ ‖h (x - γ t)‖ₑ) (volume.restrict S) :=
    ((hh.stronglyMeasurable_mk.measurable.comp (measurable_const.sub hγ)).eNorm).aemeasurable.congr
      (hx.mono fun t ht ↦ congrArg eNorm ht.symm)
  have h_half : AEMeasurable (fun t : ℝ ↦ ((ENNReal.ofReal |t|) ^ (1 / 2 : ℝ))⁻¹)
      (volume.restrict S) :=
    ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const _).inv.aemeasurable
  have hu_meas : AEMeasurable (fun t : ℝ ↦ ‖h (x - γ t)‖ₑ *
      ((ENNReal.ofReal |t|) ^ (1 / 2 : ℝ))⁻¹) (volume.restrict S) := hmeas_t.mul h_half
  have hcs : ∫⁻ t in S, ‖h (x - γ t)‖ₑ / ENNReal.ofReal |t| ≤
      (∫⁻ t in S, ‖h (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t|) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (2 * Real.log 2)) ^ (1 / 2 : ℝ) := by
    have hsplit : ∀ᵐ t ∂(volume.restrict S), ‖h (x - γ t)‖ₑ / ENNReal.ofReal |t| =
        (‖h (x - γ t)‖ₑ * ((ENNReal.ofReal |t|) ^ (1 / 2 : ℝ))⁻¹) *
          ((ENNReal.ofReal |t|) ^ (1 / 2 : ℝ))⁻¹ :=
      ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t ht ↦ by
        have hpos : 0 < |t| := (zpow_pos two_pos k).trans_le ht.1
        rw [div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (Or.inl (by positivity))
          (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)),
          ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [lintegral_congr_ae hsplit]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
      Real.HolderConjugate.two_two hu_meas h_half).trans_eq ?_
    have h1 : ∀ᵐ t ∂(volume.restrict S),
        (‖h (x - γ t)‖ₑ * ((ENNReal.ofReal |t|) ^ (1 / 2 : ℝ))⁻¹) ^ (2 : ℝ) =
          ‖h (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t| :=
      ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.inv_rpow, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, div_eq_mul_inv]
    have h2 : ∀ᵐ t ∂(volume.restrict S),
        (((ENNReal.ofReal |t|) ^ (1 / 2 : ℝ))⁻¹) ^ (2 : ℝ) = (ENNReal.ofReal |t|)⁻¹ :=
      ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t _ ↦ by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          ENNReal.rpow_one]
    rw [lintegral_congr_ae h1, lintegral_congr_ae h2, lintegral_inv_abs_dyadicShell k]
  calc ‖curvedDyadicAbsOp γ k h x‖ₑ ^ (2 : ℝ)
      ≤ ((∫⁻ t in S, ‖h (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t|) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (2 * Real.log 2)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow ((enorm_curvedDyadicAbsOp_le_lintegral γ k h x).trans hcs) zero_le_two
    _ = ENNReal.ofReal (2 * Real.log 2) *
          ∫⁻ t in S, ‖h (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t| := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one, mul_comm]

private lemma eLpNorm_rpow_half_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hu0 : ∀ x, 0 ≤ u x)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ (u x) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) μ ^ (2 : ℝ) =
      eLpNorm u (ENNReal.ofReal (r / 2)) μ := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hu_half : AEStronglyMeasurable (fun x ↦ (u x) ^ (1 / 2 : ℝ)) μ :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable hu_meas
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
      hu_half,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr2).ne' ENNReal.ofReal_ne_top
      hu_meas,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hr2.le, ← ENNReal.rpow_mul,
    show 1 / r * 2 = 1 / (r / 2) by field_simp]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hu0 x) _),
    Real.norm_of_nonneg (hu0 x), ← ENNReal.ofReal_rpow_of_nonneg (hu0 x) (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * r = r / 2 by ring]

private lemma eNorm_ofReal_complex (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, Complex.norm_real, ofReal_norm]

private lemma ennreal_holderConjugate_ofReal {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p.HolderConjugate q) : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]

private lemma aemeasurable_dyadicShell_sq_prod {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : AEStronglyMeasurable u volume) :
    AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ‖u (z.1 - γ z.2)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |z.2|)
      (volume.prod (volume.restrict {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)})) := by
  set νk := volume.restrict {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  have hm := ((hu.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_gamma hγ νk)).eNorm.pow_const (2 : ℝ)).mul
    ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).inv.comp
      measurable_snd).aemeasurable
  rwa [show ((fun x ↦ ‖(u ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - γ p.2) x‖ₑ ^ (2 : ℝ)) *
      (ENNReal.ofReal ∘ abs)⁻¹ ∘ Prod.snd) =
    (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖u (z.1 - γ z.2)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |z.2|) by ext z; simp [div_eq_mul_inv]] at hm

private lemma lintegral_dyadicShell_sq_mul_le {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : AEStronglyMeasurable u volume)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, (∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        ‖u (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t|) * ‖g x‖ₑ ∂volume ≤
      ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) * curvedDyadicMaximal (-γ) (fun z ↦ (g z : ℂ)) y ∂volume := by
  let Sk : Set ℝ := {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  let νk : Measure ℝ := volume.restrict Sk
  have hg_c : AEStronglyMeasurable (fun z ↦ (g z : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg
  have hprod_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖u (z.1 - γ z.2)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |z.2| * ‖g z.1‖ₑ) (volume.prod νk) :=
    ((aemeasurable_dyadicShell_sq_prod hγ k hu).mul (hg.comp_fst (ν := νk)).eNorm).congr
      (ae_of_all _ fun _ ↦ rfl)
  rw [lintegral_congr fun x ↦ (lintegral_mul_const' _ _ eNorm_ne_top).symm,
    lintegral_lintegral_swap hprod_meas]
  have hshift (t : ℝ) :
      ∫⁻ x, ‖u (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t| * ‖g x‖ₑ ∂volume =
      ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) * (‖(g (y - (-γ) t) : ℂ)‖ₑ / ENNReal.ofReal |t|) ∂volume := by
    rw [← lintegral_add_right_eq_self
      (fun x ↦ ‖u (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t| * ‖g x‖ₑ) (γ t)]
    refine lintegral_congr fun y ↦ ?_
    rw [add_sub_cancel_right, Pi.neg_apply, sub_neg_eq_add, eNorm_ofReal_complex,
      div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (ENNReal.ofReal |t|)⁻¹]
  rw [lintegral_congr hshift]
  have h2 : AEMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖(g (z.2 - (-γ) z.1) : ℂ)‖ₑ / ENNReal.ofReal |z.1|) (νk.prod volume) :=
    ((aemeasurable_dyadicShell_prod hγ.neg k hg_c).comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := νk) (ν := volume)).quasiMeasurePreserving).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hprod2 : AEMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖u z.2‖ₑ ^ (2 : ℝ) * (‖(g (z.2 - (-γ) z.1) : ℂ)‖ₑ / ENNReal.ofReal |z.1|)) (νk.prod volume) :=
    (((hu.comp_snd (μ := νk)).eNorm.pow_const (2 : ℝ)).mul h2).congr (ae_of_all _ fun _ ↦ rfl)
  rw [lintegral_lintegral_swap hprod2]
  refine lintegral_mono fun y ↦ ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)]
  gcongr; rw [curvedDyadicMaximal_apply]; exact le_iSup_of_le k le_rfl

/-- **Vector-valued maximal domination above `L²`** (Duoandikoetxea--Rubio de Francia Key Lemma 1,
exponent `r₊ = 2 q₀ / (q₀ - 1)`). -/
theorem eLpNorm_sq_dyadicCurve_le_of_maximal_gt_two {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)
    (F : Finset ℤ) (f : ℤ → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ k ∈ F, AEStronglyMeasurable (f k) volume) :
    let r : ℝ := 2 * q₀ / (q₀ - 1)
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal r) volume ≤
      ((Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) volume := by
  intro r
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hr_pos : 0 < r := div_pos (by linarith) hq₀_sub
  set p : ℝ := r / 2
  have hp_eq : p = q₀ / (q₀ - 1) := by dsimp [p, r]; field_simp
  have hp1 : 1 < p := by rw [hp_eq, one_lt_div hq₀_sub]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpq : p.HolderConjugate q₀ :=
    Real.holderConjugate_iff.mpr ⟨hp1, by rw [hp_eq]; field_simp; ring⟩
  have hpq_enn : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q₀) :=
    ennreal_holderConjugate_ofReal hp_pos hq₀_pos hpq
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ k ∈ F, ‖curvedDyadicAbsOp γ k (f k) x‖ ^ 2
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ k ∈ F, ‖f k x‖ ^ 2
  have hH_meas : AEStronglyMeasurable H volume := Finset.aestronglyMeasurable_fun_sum F
    fun k hk ↦ (aestronglyMeasurable_curvedDyadicAbsOp hγ k (hf k hk)).norm.pow 2
  have hG_meas : AEStronglyMeasurable G volume :=
    Finset.aestronglyMeasurable_fun_sum F fun k hk ↦ (hf k hk).norm.pow 2
  have hH_nonneg (x) : 0 ≤ H x := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG_nonneg (x) : 0 ≤ G x := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep : eLpNorm H (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * Real.log 2 * B) * eLpNorm G (ENNReal.ofReal p) volume := by
    refine hH_meas.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le (𝕜 := ℝ)
      (q' := ENNReal.ofReal q₀) ENNReal.ofReal_ne_top fun g _ ↦ ?_
    have hg_meas : AEStronglyMeasurable (fun z ↦ (g z : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable g.aestronglyMeasurable
    have h1 : ‖∫ x, ⟪H x, g x⟫_ℝ ∂volume‖ₑ ≤
        ∫⁻ x, (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (f k) x‖ₑ ^ (2 : ℝ)) * ‖g x‖ₑ ∂volume := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
      rw [RCLike.inner_apply, conj_trivial, eNorm_mul, mul_comm, ← ofReal_norm,
        Real.norm_of_nonneg (hH_nonneg x), ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine le_of_eq (congrArg (· * ‖g x‖ₑ) (Finset.sum_congr rfl fun k _ ↦ ?_))
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
    have h_ae_cs : ∀ᵐ x ∂volume, ∀ k : F,
        ‖curvedDyadicAbsOp γ k.1 (f k.1) x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * Real.log 2) *
          ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k.1 ≤ |t| ∧ |t| < (2 : ℝ) ^ (k.1 + 1)},
            ‖f k.1 (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t| :=
      ae_all_iff.mpr fun k ↦ ae_enorm_curvedDyadicAbsOp_sq_le hγ k.1 (hf k.1 k.2)
    have h2 : ∫⁻ x, (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (f k) x‖ₑ ^ (2 : ℝ)) * ‖g x‖ₑ ∂volume ≤
        ENNReal.ofReal (2 * Real.log 2) * ∑ k ∈ F, ∫⁻ y, ‖f k y‖ₑ ^ (2 : ℝ) *
          curvedDyadicMaximal (-γ) (fun z ↦ (g z : ℂ)) y ∂volume := by
      have hle1 : ∫⁻ x, (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (f k) x‖ₑ ^ (2 : ℝ)) * ‖g x‖ₑ ∂volume ≤
          ∫⁻ x, (∑ k ∈ F, ENNReal.ofReal (2 * Real.log 2) *
            ∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
              ‖f k (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t|) * ‖g x‖ₑ ∂volume :=
        lintegral_mono_ae (h_ae_cs.mono fun x hx ↦ by gcongr with k hk; exact hx ⟨k, hk⟩)
      refine hle1.trans ?_
      simp_rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hterm_meas : ∀ k ∈ F, AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (∫⁻ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
            ‖f k (x - γ t)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal |t|) * ‖g x‖ₑ) volume := fun k hk ↦
        (aemeasurable_dyadicShell_sq_prod hγ k (hf k hk)).lintegral_prod_right'.mul
          g.aestronglyMeasurable.eNorm
      rw [lintegral_finset_sum_ae F hterm_meas]
      exact mul_le_mul_right (Finset.sum_le_sum fun k hk ↦
        lintegral_dyadicShell_sq_mul_le hγ k (hf k hk) g.aestronglyMeasurable) _
    have h3 : ∑ k ∈ F, ∫⁻ y, ‖f k y‖ₑ ^ (2 : ℝ) *
          curvedDyadicMaximal (-γ) (fun z ↦ (g z : ℂ)) y ∂volume ≤
        eLpNorm G (ENNReal.ofReal p) volume *
          ((B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume) := by
      have hsum_meas : ∀ k ∈ F, AEMeasurable (fun y ↦
          ‖f k y‖ₑ ^ (2 : ℝ) * curvedDyadicMaximal (-γ) (fun z ↦ (g z : ℂ)) y) volume :=
        fun k hk ↦ ((hf k hk).eNorm.pow_const (2 : ℝ)).mul
          (aemeasurable_curvedDyadicMaximal hγ.neg hg_meas)
      rw [← lintegral_finset_sum_ae F hsum_meas]
      have heq : (fun y ↦ ∑ k ∈ F, ‖f k y‖ₑ ^ (2 : ℝ) *
            curvedDyadicMaximal (-γ) (fun z ↦ (g z : ℂ)) y) =
          fun y ↦ ‖G y‖ₑ * curvedDyadicMaximal (-γ) (fun z ↦ (g z : ℂ)) y := by
        ext y
        rw [← Finset.sum_mul, ← ofReal_norm, Real.norm_of_nonneg (hG_nonneg y),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [heq]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hG_meas.eNorm
        (aemeasurable_curvedDyadicMaximal hγ.neg hg_meas)).trans ?_
      have hG_lp : eLpNorm G (ENNReal.ofReal p) volume = (∫⁻ y, ‖G y‖ₑ ^ p ∂volume) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hG_meas, ENNReal.toReal_ofReal hp_pos.le]
      have hmax_neg := eLpNorm_curvedDyadicMaximal_neg_le hγ hmax hg_meas
      have hM_meas := (aemeasurable_curvedDyadicMaximal hγ.neg hg_meas).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq₀_pos).ne'
        ENNReal.ofReal_ne_top hM_meas, ENNReal.toReal_ofReal hq₀_pos.le] at hmax_neg
      simp only [eNorm_eq_self] at hmax_neg
      have hg_norm : eLpNorm (fun z ↦ (g z : ℂ)) (ENNReal.ofReal q₀) volume =
          eLpNorm g (ENNReal.ofReal q₀) volume :=
        eLpNorm_congr_eNorm_ae hg_meas g.aestronglyMeasurable
          (ae_of_all _ fun z ↦ eNorm_ofReal_complex (g z))
      rw [hg_norm] at hmax_neg; rw [hG_lp]; gcongr
    calc ‖∫ x, ⟪H x, g x⟫_ℝ ∂volume‖ₑ
        ≤ ENNReal.ofReal (2 * Real.log 2) * (eLpNorm G (ENNReal.ofReal p) volume *
            ((B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)) := (h1.trans h2).trans (by gcongr)
      _ = ENNReal.ofReal (2 * Real.log 2 * B) * eLpNorm G (ENNReal.ofReal p) volume *
            eLpNorm g (ENNReal.ofReal q₀) volume := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.log 2),
            ENNReal.ofReal_coe_nnreal]; ring
  have hsq : eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal r) volume ^ (2 : ℝ) ≤
      (((Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) volume) ^
        (2 : ℝ) := by
    rw [eLpNorm_rpow_half_sq hH_meas hH_nonneg hr_pos,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      eLpNorm_rpow_half_sq hG_meas hG_nonneg hr_pos]
    have hc : (((Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)) : ℝ≥0) : ℝ≥0∞)) ^ (2 : ℝ) =
        ENNReal.ofReal (2 * Real.log 2 * B) := by
      have hnn : 0 ≤ 2 * Real.log 2 * (B : ℝ) := by positivity
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hnn]
    rw [hc]; exact hstep
  exact (ENNReal.rpow_le_rpow_iff zero_lt_two).mp hsq

private lemma integral_inner_curvedDyadicAbsOp {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    {u v : EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemLp u p volume) (hv : MemLp v q volume) :
    ∫ x, ⟪curvedDyadicAbsOp γ k u x, v x⟫_ℂ ∂volume =
      ∫ y, ⟪u y, curvedDyadicAbsOp (-γ) k v y⟫_ℂ ∂volume := by
  set S : Set ℝ := {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}
  set ν : Measure ℝ := volume.restrict S
  have hprod_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      star (u (z.1 - γ z.2)) * v z.1 / ((|z.2| : ℝ) : ℂ)) (volume.prod ν) := by
    have h1 := (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_gamma hγ ν)).star
    have h3 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ((|z.2| : ℝ) : ℂ)⁻¹)
        (volume.prod ν) := ((Complex.continuous_ofReal.measurable.comp
      continuous_abs.measurable).inv.comp measurable_snd).aestronglyMeasurable
    exact ((h1.mul (hv.aestronglyMeasurable.comp_fst (ν := ν))).mul h3).congr
      (ae_of_all _ fun z ↦ by simp [div_eq_mul_inv])
  have hprod_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      star (u (z.1 - γ z.2)) * v z.1 / ((|z.2| : ℝ) : ℂ)) (volume.prod ν) := by
    rw [integrable_prod_iff' hprod_meas]
    constructor
    · refine ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t _ ↦ ?_
      have hut : MemLp (fun x ↦ star (u (x - γ t))) p volume :=
        (hu.comp_measurePreserving (measurePreserving_sub_right volume (γ t))).star
      simpa only [Pi.mul_apply] using (hut.integrable_mul hv).div_const ((|t| : ℝ) : ℂ)
    · have hnorm_le : ∀ t ∈ S, ∫ x, ‖star (u (x - γ t)) * v x / ((|t| : ℝ) : ℂ)‖ ∂volume ≤
          (|t| : ℝ)⁻¹ * (eLpNorm u p volume * eLpNorm v q volume).toReal := fun t _ ↦ by
        simp_rw [show ∀ x : EuclideanSpace ℝ (Fin d),
          ‖star (u (x - γ t)) * v x / ((|t| : ℝ) : ℂ)‖ = |t|⁻¹ * ‖u (x - γ t) * v x‖ from
          fun x ↦ by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs, div_eq_inv_mul,
            norm_mul, norm_mul, norm_star], integral_const_mul]; gcongr
        have hmp := measurePreserving_sub_right volume (γ t)
        have hmul_int : Integrable (fun x ↦ u (x - γ t) * v x) volume :=
          (hu.comp_measurePreserving hmp).integrable_mul hv
        have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) 1 continuous_mul
          (ae_of_all _ fun _ ↦ by simp) zero_lt_one (μ := volume)
          (f := fun x ↦ u (x - γ t)) (g := v) (p := p) (q := q)
        rw [eLpNorm_one_eq_lintegral_eNorm hmul_int.aestronglyMeasurable, ENNReal.coe_one, one_mul,
          show eLpNorm (fun x ↦ u (x - γ t)) p volume = eLpNorm u p volume from
            eLpNorm_comp_measurePreserving hu.aestronglyMeasurable hmp] at hhold
        rw [integral_norm_eq_lintegral_eNorm hmul_int.aestronglyMeasurable]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top) hhold
      have hmeas_norm : AEStronglyMeasurable (fun t : ℝ ↦
          ∫ x, ‖star (u (x - γ t)) * v x / ((|t| : ℝ) : ℂ)‖ ∂volume) ν :=
        (hprod_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      exact ((integrableOn_inv_abs_dyadicShell k).mul_const _).mono' hmeas_norm
        (ae_restrict_of_forall_mem (measurableSet_dyadicShell k) fun t ht ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hnorm_le t ht)
  have hlhs : ∫ x, ⟪curvedDyadicAbsOp γ k u x, v x⟫_ℂ ∂volume =
      ∫ x, ∫ t in S, star (u (x - γ t)) * v x / ((|t| : ℝ) : ℂ) ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply', curvedDyadicAbsOp_apply, ← integral_conj, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [div_eq_mul_inv]; ring)
  have hrhs : ∫ y, ⟪u y, curvedDyadicAbsOp (-γ) k v y⟫_ℂ ∂volume =
      ∫ y, ∫ t in S, star (u y) * (v (y - (-γ) t) / ((|t| : ℝ) : ℂ)) ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [RCLike.inner_apply', curvedDyadicAbsOp_apply, ← integral_const_mul]; rfl
  rw [hlhs, integral_integral_swap hprod_int, hrhs]
  have hshift (t : ℝ) :
      ∫ x, star (u (x - γ t)) * v x / ((|t| : ℝ) : ℂ) ∂volume =
      ∫ y, star (u y) * (v (y - (-γ) t) / ((|t| : ℝ) : ℂ)) ∂volume := by
    rw [← integral_add_right_eq_self
      (fun x ↦ star (u (x - γ t)) * v x / ((|t| : ℝ) : ℂ)) (γ t)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [add_sub_cancel_right, Pi.neg_apply, sub_neg_eq_add, mul_div_assoc]
  simp_rw [hshift]
  have hprod_int2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      star (u z.1) * (v (z.1 - (-γ) z.2) / ((|z.2| : ℝ) : ℂ))) (volume.prod ν) := by
    let e : EuclideanSpace ℝ (Fin d) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin d) × ℝ :=
      { toFun := fun z ↦ (z.1 + γ z.2, z.2), invFun := fun z ↦ (z.1 - γ z.2, z.2),
        left_inv := fun z ↦ by simp, right_inv := fun z ↦ by simp,
        measurable_toFun := (measurable_fst.add (hγ.comp measurable_snd)).prodMk measurable_snd,
        measurable_invFun := (measurable_fst.sub (hγ.comp measurable_snd)).prodMk measurable_snd }
    have hmp : MeasurePreserving e (volume.prod ν) (volume.prod ν) := by
      refine ⟨e.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply_symm (e.measurable hs),
        Measure.prod_apply_symm hs]
      refine lintegral_congr fun t ↦ ?_
      change volume ((fun x ↦ x + γ t) ⁻¹' ((fun x ↦ (x, t)) ⁻¹' s)) = _
      rw [(measurePreserving_add_right volume (γ t)).measure_preimage
        (hs.preimage measurable_prodMk_right).nullMeasurableSet]
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int).congr
      (ae_of_all _ fun z ↦ by simp [e, Pi.neg_apply, sub_neg_eq_add, mul_div_assoc])
  exact (integral_integral_swap hprod_int2).symm

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ ∧ ∫ x, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x, f i x ∂μ := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | insert a u ha ih =>
      intro h; obtain ⟨hi, heq⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
      have ha' := h a (mem_insert_self a u)
      simp_rw [Finset.sum_insert ha]; exact ⟨ha'.add hi, by rw [integral_add ha' hi, heq]⟩
  exact (haux s hf).2

private lemma integrable_inner_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {u v : α → ℂ} (hu : MemLp u p μ) (hv : MemLp v q μ) :
    Integrable (fun x ↦ ⟪u x, v x⟫_ℂ) μ := by
  rw [show (fun x ↦ ⟪u x, v x⟫_ℂ) = fun x ↦ (starRingEnd ℂ) (u x) * v x by
    ext x; simp [RCLike.inner_apply, mul_comm]]
  exact (hu.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simp)).integrable_mul hv

private lemma aestronglyMeasurable_toLp_finset {d : ℕ} {F : Finset ℤ}
    (u : ℤ → EuclideanSpace ℝ (Fin d) → ℂ) (hu : ∀ k ∈ F, AEStronglyMeasurable (u k) volume) :
    AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun k : F ↦ u k.1 x)) volume := by
  rw [show (fun x ↦ WithLp.toLp 2 (fun k : F ↦ u k.1 x)) =
      fun x ↦ ∑ k : F, u k.1 x • EuclideanSpace.single k (1 : ℂ) by
    ext x j; simp [Pi.single_apply]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hu k.1 k.2).smul_const _

private lemma eLpNorm_sq_sum_eq_toLp {d : ℕ} {F : Finset ℤ} (p : ℝ≥0∞)
    (u : ℤ → EuclideanSpace ℝ (Fin d) → ℂ) (hu : ∀ k ∈ F, AEStronglyMeasurable (u k) volume) :
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖u k x‖ ^ 2) ^ (1 / 2 : ℝ)) p volume =
      eLpNorm (fun x ↦ WithLp.toLp 2 (fun k : F ↦ u k.1 x)) p volume := by
  refine eLpNorm_congr_eNorm_ae
    ((continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum F fun k hk ↦ (hu k hk).norm.pow 2))
    (aestronglyMeasurable_toLp_finset u hu) (ae_of_all _ fun x ↦ ?_)
  have hn : ‖WithLp.toLp 2 (fun k : F ↦ u k.1 x)‖ = (∑ k ∈ F, ‖u k x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    congr 1; exact Finset.sum_attach F (fun k ↦ ‖u k x‖ ^ 2)
  rw [← hn, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]

/-- **Vector-valued maximal domination below `L²`** (Duoandikoetxea--Rubio de Francia Key Lemma 1,
exponent `r₋ = 2 q₀ / (q₀ + 1)`). -/
theorem eLpNorm_sq_dyadicCurve_le_of_maximal_lt_two {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)
    (F : Finset ℤ) (f : ℤ → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ k ∈ F, AEStronglyMeasurable (f k) volume) :
    let r : ℝ := 2 * q₀ / (q₀ + 1)
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal r) volume ≤
      ((Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) volume := by
  intro r
  have hB_pos : (0 : ℝ) < B :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (maximal_bound_ne_zero hγ hq₀ hmax))
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hr_gt1 : 1 < r := by dsimp [r]; rw [one_lt_div (by linarith)]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  set rplus : ℝ := 2 * q₀ / (q₀ - 1)
  have hrplus_pos : 0 < rplus := div_pos (by linarith) hq₀_sub
  have hrr : r.HolderConjugate rplus :=
    Real.holderConjugate_iff.mpr ⟨hr_gt1, by dsimp [r, rplus]; field_simp; ring⟩
  have hrr_enn : (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal rplus) :=
    ennreal_holderConjugate_ofReal hr_pos hrplus_pos hrr
  set C : ℝ≥0 := Real.toNNReal (Real.sqrt (2 * Real.log 2 * B))
  have hC_pos : (C : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have hTf_k : ∀ k ∈ F, AEStronglyMeasurable (curvedDyadicAbsOp γ k (f k)) volume :=
    fun k hk ↦ aestronglyMeasurable_curvedDyadicAbsOp hγ k (hf k hk)
  let Tf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ F :=
    fun x ↦ WithLp.toLp 2 (fun k : F ↦ curvedDyadicAbsOp γ k.1 (f k.1) x)
  let Fv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ F :=
    fun x ↦ WithLp.toLp 2 (fun k : F ↦ f k.1 x)
  rw [eLpNorm_sq_sum_eq_toLp _ _ hTf_k, eLpNorm_sq_sum_eq_toLp _ _ hf]
  by_cases hFv_top : eLpNorm Fv (ENNReal.ofReal r) volume = ∞
  · rw [hFv_top, ENNReal.mul_top hC_pos]; exact le_top
  have hFv_mem : MemLp Fv (ENNReal.ofReal r) volume :=
    memLp_iff.mpr (lt_top_iff_ne_top.mpr hFv_top)
  have hfk_mem (k : F) : MemLp (f k.1) (ENNReal.ofReal r) volume :=
    hFv_mem.mono (hf k.1 k.2) (ae_of_all _ fun x ↦ by simpa [Fv] using PiLp.norm_apply_le (Fv x) k)
  have hTf_m := aestronglyMeasurable_toLp_finset _ hTf_k
  refine hTf_m.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le
    (𝕜 := ℂ) (q' := ENNReal.ofReal rplus) ENNReal.ofReal_ne_top fun g hg_int ↦ ?_
  have hg_mem : MemLp g (ENNReal.ofReal rplus) volume :=
    (SimpleFunc.memLp_iff_finMeasSupp (ENNReal.ofReal_pos.mpr hrplus_pos).ne'
      ENNReal.ofReal_ne_top).mpr (SimpleFunc.integrable_iff_finMeasSupp.mp hg_int)
  let g_ext : ℤ → EuclideanSpace ℝ (Fin d) → ℂ := fun k x ↦ if hk : k ∈ F then g x ⟨k, hk⟩ else 0
  have hgk_meas : ∀ k ∈ F, AEStronglyMeasurable (g_ext k) volume := fun k hk ↦ by
    rw [show g_ext k = fun x ↦ g x ⟨k, hk⟩ by ext x; simp [g_ext, hk]]
    exact (PiLp.continuous_apply 2 _ ⟨k, hk⟩).comp_aestronglyMeasurable g.aestronglyMeasurable
  have hgk_mem (k : F) : MemLp (g_ext k.1) (ENNReal.ofReal rplus) volume :=
    hg_mem.mono (hgk_meas k.1 k.2) (ae_of_all _ fun x ↦ by
      simp only [g_ext, k.2, ↓reduceDIte]; exact PiLp.norm_apply_le (g x) k)
  let Tg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ F :=
    fun y ↦ WithLp.toLp 2 (fun k : F ↦ curvedDyadicAbsOp (-γ) k.1 (g_ext k.1) y)
  have hpair : ∫ x, ⟪Tf x, g x⟫_ℂ ∂volume = ∫ y, ⟪Fv y, Tg y⟫_ℂ ∂volume := by
    have hlhs : ∫ x, ⟪Tf x, g x⟫_ℂ ∂volume =
        ∑ k : F, ∫ x, ⟪curvedDyadicAbsOp γ k.1 (f k.1) x, g_ext k.1 x⟫_ℂ ∂volume := by
      simp_rw [show ∀ x, ⟪Tf x, g x⟫_ℂ =
        ∑ k : F, ⟪curvedDyadicAbsOp γ k.1 (f k.1) x, g_ext k.1 x⟫_ℂ from fun x ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Tf, g_ext, k.2]]
      exact integral_finset_sum_fun Finset.univ fun k _ ↦ integrable_inner_complex
        (memLp_iff.mpr <| (eLpNorm_curvedDyadicAbsOp_le hγ k.1
          (by simpa using ENNReal.ofReal_le_ofReal hr_gt1.le) (hf k.1 k.2)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfk_mem k).eLpNorm_lt_top)) (hgk_mem k)
    have hrhs : ∫ y, ⟪Fv y, Tg y⟫_ℂ ∂volume =
        ∑ k : F, ∫ y, ⟪f k.1 y, curvedDyadicAbsOp (-γ) k.1 (g_ext k.1) y⟫_ℂ ∂volume := by
      simp_rw [show ∀ y, ⟪Fv y, Tg y⟫_ℂ =
        ∑ k : F, ⟪f k.1 y, curvedDyadicAbsOp (-γ) k.1 (g_ext k.1) y⟫_ℂ from
        fun y ↦ by rw [PiLp.inner_apply]]
      refine integral_finset_sum_fun Finset.univ fun k _ ↦
        integrable_inner_complex (q := ENNReal.ofReal rplus) (hfk_mem k) ?_
      have hrplus1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal rplus := by
        have : 1 ≤ rplus := by dsimp [rplus]; rw [one_le_div hq₀_sub]; linarith
        simpa using ENNReal.ofReal_le_ofReal this
      exact memLp_iff.mpr <|
        (eLpNorm_curvedDyadicAbsOp_le hγ.neg k.1 hrplus1 (hgk_meas k.1 k.2)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hgk_mem k).eLpNorm_lt_top)
    rw [hlhs, hrhs]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_inner_curvedDyadicAbsOp hγ k.1 (hfk_mem k) (hgk_mem k)
  have hTg_bd : eLpNorm Tg (ENNReal.ofReal rplus) volume ≤
      (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal rplus) volume := by
    have hgt := eLpNorm_sq_dyadicCurve_le_of_maximal_gt_two hγ.neg hq₀
      (fun h hh ↦ eLpNorm_curvedDyadicMaximal_neg_le hγ hmax hh) F g_ext hgk_meas
    dsimp only at hgt
    rw [eLpNorm_sq_sum_eq_toLp _ _ (fun k hk ↦
        aestronglyMeasurable_curvedDyadicAbsOp hγ.neg k (hgk_meas k hk)),
      eLpNorm_sq_sum_eq_toLp _ _ hgk_meas] at hgt
    rwa [show (fun x ↦ WithLp.toLp 2 (fun k : F ↦ g_ext k.1 x)) = (g : _ → _) by
      ext x k; simp [g_ext, k.2]] at hgt
  calc ‖∫ x, ⟪Tf x, g x⟫_ℂ ∂volume‖ₑ = ‖∫ y, ⟪Fv y, Tg y⟫_ℂ ∂volume‖ₑ := by rw [hpair]
    _ ≤ eLpNorm Fv (ENNReal.ofReal r) volume * eLpNorm Tg (ENNReal.ofReal rplus) volume :=
        TauCeti.enorm_integral_inner_le
    _ ≤ eLpNorm Fv (ENNReal.ofReal r) volume *
          ((C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal rplus) volume) := by gcongr
    _ = ((C : ℝ≥0∞) * eLpNorm Fv (ENNReal.ofReal r) volume) *
          eLpNorm g (ENNReal.ofReal rplus) volume := by ring

private lemma eLpNorm_sq_curvedDyadicOp_of_abs_bound {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) {p : ℝ≥0∞} {C : ℝ≥0∞}
    (F : Finset ℤ) (f : ℤ → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ k ∈ F, AEStronglyMeasurable (f k) volume)
    (habs : eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (fun y ↦ (‖f k y‖ : ℂ)) x‖ ^ 2) ^
        (1 / 2 : ℝ)) p volume ≤
      C * eLpNorm (fun x ↦ (∑ k ∈ F, ‖((‖f k x‖ : ℝ) : ℂ)‖ ^ 2) ^ (1 / 2 : ℝ)) p volume) :
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ)) p volume ≤
      C * eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) p volume := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (∑ k ∈ F, ‖curvedDyadicOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum F fun k hk ↦
        (aestronglyMeasurable_curvedDyadicOp hγ k (hf k hk)).norm.pow 2)
  have hmono : eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
        p volume ≤
      eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicAbsOp γ k (fun y ↦ (‖f k y‖ : ℂ)) x‖ ^ 2) ^
        (1 / 2 : ℝ)) p volume := by
    refine eLpNorm_mono_eNorm hmeas fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_curvedDyadicOp_le_norm_curvedDyadicAbsOp γ k (f k) x) 2) (by norm_num))
  refine (hmono.trans habs).trans_eq ?_
  have heq : (fun x ↦ (∑ k ∈ F, ‖((‖f k x‖ : ℝ) : ℂ)‖ ^ 2) ^ (1 / 2 : ℝ)) =
      fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    ext x; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [heq]

/-- Corollary of `eLpNorm_sq_dyadicCurve_le_of_maximal_gt_two` for `curvedDyadicOp` at
`r₊ = 2 q₀ / (q₀ - 1)`. -/
theorem eLpNorm_sq_curvedDyadicOp_le_of_maximal_gt_two {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)
    (F : Finset ℤ) (f : ℤ → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ k ∈ F, AEStronglyMeasurable (f k) volume) :
    let r : ℝ := 2 * q₀ / (q₀ - 1)
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal r) volume ≤
      ((Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) volume :=
  eLpNorm_sq_curvedDyadicOp_of_abs_bound hγ F f hf <|
    eLpNorm_sq_dyadicCurve_le_of_maximal_gt_two hγ hq₀ hmax F (fun k y ↦ (‖f k y‖ : ℂ))
      fun k hk ↦ Complex.continuous_ofReal.comp_aestronglyMeasurable (hf k hk).norm

/-- Corollary of `eLpNorm_sq_dyadicCurve_le_of_maximal_lt_two` for `curvedDyadicOp` at
`r₋ = 2 q₀ / (q₀ + 1)`. -/
theorem eLpNorm_sq_curvedDyadicOp_le_of_maximal_lt_two {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    {q₀ : ℝ} (hq₀ : 1 < q₀) {B : ℝ≥0}
    (hmax : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (curvedDyadicMaximal γ g) (ENNReal.ofReal q₀) volume ≤
        (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q₀) volume)
    (F : Finset ℤ) (f : ℤ → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ k ∈ F, AEStronglyMeasurable (f k) volume) :
    let r : ℝ := 2 * q₀ / (q₀ + 1)
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicOp γ k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal r) volume ≤
      ((Real.toNNReal (Real.sqrt (2 * Real.log 2 * B)) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal r) volume :=
  eLpNorm_sq_curvedDyadicOp_of_abs_bound hγ F f hf <|
    eLpNorm_sq_dyadicCurve_le_of_maximal_lt_two hγ hq₀ hmax F (fun k y ↦ (‖f k y‖ : ℂ))
      fun k hk ↦ Complex.continuous_ofReal.comp_aestronglyMeasurable (hf k hk).norm

end VectorMaximalDomination

end PaperLib.MeasureTheory
