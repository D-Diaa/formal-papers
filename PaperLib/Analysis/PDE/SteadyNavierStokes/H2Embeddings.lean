/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import PaperLib.Analysis.Sobolev.LipschitzMorrey
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Second-Order Sobolev Operators and Embeddings for `H²(Ω; ℝ^d)` on Lipschitz Domains

Under standard Lean axioms, this module provides second-order Sobolev operators and sharp embedding
and interpolation estimates on bounded Lipschitz domains `Ω ⊆ ℝ^d`:

1. **Order lowering, weak partial derivatives, and `L²` vector value embedding**:
   `sobolevH2ToH1L : H²(Ω; ℝ^d) →L[ℝ] H¹(Ω; ℝ^d)`, continuous weak partial derivatives
   `wkp2PartialDerivW1pL i : W^{2,2}(Ω) →L[ℝ] W^{1,2}(Ω)`, and the canonical `L²(Ω; ℝ^d)` value
   embedding `sobolevH1VecValueLp : H¹(Ω; ℝ^d) →L[ℝ] L²(Ω; ℝ^d)`.
2. **Boundary-reaching Morrey and Sobolev embeddings**:
   scalar `W^{2,2}(Ω) ↪ L^∞(Ω)` and vector `H²(Ω; ℝ^d) ↪ L^∞(Ω; ℝ^d)` under the sharp Morrey
   dimension condition `0 < d < 4`, plus `W^{1,2}(Ω) ↪ L^q(Ω)` for `q = 6` (`d ≤ 3`), `q = 4`
   (`d ≤ 4`), and `q = 3` (`d ≤ 6`), derived from the general embeddings in
   `PaperLib.Analysis.Sobolev.LipschitzMorrey`.
3. **First-derivative and divergence interpolation/embedding bounds for `H²(Ω; ℝ^d)`**:
   scalar and `H²`-gradient `L³` Gagliardo--Nirenberg interpolation (`0 < d ≤ 3`), `H²`-gradient
   `L⁴` embedding (`0 < d ≤ 4`), and `H²`-divergence `L³` embedding (`0 < d ≤ 6`).

## Main declarations

* `PaperLib.PDE.sobolevH2ToH1L`, `PaperLib.PDE.sobolevH2ToH1L_apply`,
  `PaperLib.PDE.norm_sobolevH2ToH1L_le`, `PaperLib.PDE.wkp2PartialDerivW1pL`,
  `PaperLib.PDE.value_wkp2PartialDerivW1pL`, `PaperLib.PDE.norm_wkp2PartialDerivW1pL_le`,
  `PaperLib.PDE.sobolevH1VecValFun`, `PaperLib.PDE.sobolevH1VecValFun_apply`,
  `PaperLib.PDE.memLp_two_sobolevH1VecValFun`, `PaperLib.PDE.sobolevH1VecValueLp`,
  `PaperLib.PDE.sobolevH1VecValueLp_ae`, `PaperLib.PDE.norm_sobolevH1VecValueLp_eq`.
* `PaperLib.PDE.exists_wkp2_Linfty_bound`, `PaperLib.PDE.exists_sobolevH2Vec_Linfty_bound`,
  `PaperLib.PDE.exists_w1p_L6_bound`, `PaperLib.PDE.exists_w1p_L4_bound`,
  `PaperLib.PDE.exists_w1p_L3_bound`, `PaperLib.PDE.exists_w1p_L3_interp`,
  `PaperLib.PDE.exists_sobolevH2_grad_L3_interp`,
  `PaperLib.PDE.exists_sobolevH2_grad_L4_bound`,
  `PaperLib.PDE.exists_sobolevH2_div_L3_bound`.
-/

noncomputable section

namespace PaperLib.PDE

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

section Helpers

private abbrev restrictMeas {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

private theorem eLpNorm_three_le_sqrt_two_mul_sqrt_six {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf2 : MemLp f 2 μ) (hf6 : MemLp f 6 μ) :
    (eLpNorm f 3 μ).toReal ≤
      Real.sqrt (eLpNorm f 2 μ).toReal * Real.sqrt (eLpNorm f 6 μ).toReal := by
  have hexp : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - 1 / 2) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (1 / 2) * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
      ← mul_add, show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h31 : (1 : ℝ≥0∞) + (3 : ℝ≥0∞)⁻¹ = 4 * (3 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv_cancel (a := (3 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring
    rw [show (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞)⁻¹ * (1 + (3 : ℝ≥0∞)⁻¹) by rw [mul_add, mul_one],
      h31, ← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      mul_assoc ((2 : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hle := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ)
    (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) hexp
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf2.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf6.eLpNorm_ne_top)) hle
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal

private theorem eLpNorm_finset_sum_le_toReal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ ∧
      (eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ).toReal ≤
        ∑ i ∈ s, (eLpNorm (f i) p μ).toReal := by
  have hfun_eq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by funext x; simp
  rw [hfun_eq]; refine ⟨memLp_finsetSum' s hf, ?_⟩
  have hle := eLpNorm_sum_le (μ := μ) (s := s) (f := f) hp
  have hne : ∀ i ∈ s, eLpNorm (f i) p μ ≠ ⊤ := fun i hi ↦ (hf i hi).eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hle).trans_eq (ENNReal.toReal_sum hne)

private theorem eLpNorm_euclidean_of_components {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {f : Fin d → α → ℝ} (hf : ∀ j : Fin d, MemLp (f j) 2 μ) :
    MemLp (fun x ↦ WithLp.toLp 2 (fun j ↦ f j x)) 2 μ ∧
      (eLpNorm (fun x ↦ WithLp.toLp 2 (fun j ↦ f j x)) 2 μ).toReal ≤
        ∑ j : Fin d, (eLpNorm (f j) 2 μ).toReal := by
  have heq : (fun x ↦ WithLp.toLp 2 (fun j ↦ f j x)) =
      ∑ j : Fin d, fun x ↦ f j x • EuclideanSpace.single j (1 : ℝ) := by
    funext x; rw [Finset.sum_apply]; refine PiLp.ext fun k ↦ ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hterm (j : Fin d) :
        (f j x • EuclideanSpace.single j (1 : ℝ)) k = if k = j then f j x else 0 := by
      rw [PiLp.smul_apply, smul_eq_mul, show (EuclideanSpace.single j (1 : ℝ)).ofLp k =
          Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ) k from rfl, Pi.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]; simp [Finset.sum_ite_eq Finset.univ k]
  have hterm_mem (j : Fin d) :
      MemLp (fun x ↦ f j x • EuclideanSpace.single j (1 : ℝ)) 2 μ := by
    refine (hf j).of_le_mul (c := 1) ((hf j).aestronglyMeasurable.smul_const _)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 j, mul_one, one_mul]
  have hsum_mem : MemLp (fun x ↦ WithLp.toLp 2 (fun j ↦ f j x)) 2 μ := by
    rw [heq]; exact memLp_finsetSum' Finset.univ fun j _ ↦ hterm_mem j
  refine ⟨hsum_mem, ?_⟩
  have hnorm (j : Fin d) :
      eLpNorm (fun x ↦ f j x • EuclideanSpace.single j (1 : ℝ)) 2 μ = eLpNorm (f j) 2 μ :=
    eLpNorm_congr_norm_ae (hterm_mem j).aestronglyMeasurable (hf j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 j, mul_one])
  have hle : eLpNorm (fun x ↦ WithLp.toLp 2 (fun j ↦ f j x)) 2 μ ≤
      ∑ j : Fin d, eLpNorm (f j) 2 μ := by
    rw [heq]; exact (eLpNorm_sum_le one_le_two).trans_eq (Finset.sum_congr rfl fun j _ ↦ hnorm j)
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin d)), eLpNorm (f j) 2 μ ≠ ⊤ :=
    fun j _ ↦ (hf j).eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hle).trans_eq (ENNReal.toReal_sum hne)

private theorem lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i : Lp ℝ 2 μ) x = ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    simp only [Finset.sum_insert ha, hadd, Pi.add_apply, hs]

end Helpers

/-! ### Section 1: Order Lowering, Second-Order Derivatives, and `L²` Vector Value Embedding -/

section SecondOrderOperators

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The continuous linear order-lowering projection `H²(Ω; ℝ^d) → H¹(Ω; ℝ^d)`. -/
public def sobolevH2ToH1L : SobolevHkVec Ω 2 →L[ℝ] SobolevH1Vec Ω :=
  sobolevHkVecCastLEL (Ω := Ω) (by decide : 1 ≤ 2)

/-- Component evaluation of the order-lowering projection `sobolevH2ToH1L`. -/
@[simp, grind =]
public theorem sobolevH2ToH1L_apply (u : SobolevHkVec Ω 2) (i : Fin d) :
    sobolevH2ToH1L u i = Wkp.firstOrder 1 (u i) := by
  change sobolevHkVecCastLEL (Ω := Ω) (Nat.le_succ_of_le (le_refl 1)) u i = _
  rw [sobolevHkVecCastLEL_apply, wkpCastLEL_succ (le_refl 1), wkpCastLEL_refl,
    ContinuousLinearMap.id_comp, Wkp.lowerOrderL_apply, Wkp.firstOrder_one]

/-- `sobolevH2ToH1L` is norm-nonincreasing (`‖u‖_{H¹} ≤ ‖u‖_{H²}`). -/
public theorem norm_sobolevH2ToH1L_le (u : SobolevHkVec Ω 2) : ‖sobolevH2ToH1L u‖ ≤ ‖u‖ :=
  norm_sobolevHkVecCastLEL_le (by decide : 1 ≤ 2) u

private theorem norm_w1pPartialDerivL_le_grad (u : SobolevH1Vec Ω) (i j : Fin d) :
    ‖w1pPartialDerivL i (u j)‖ ≤ ‖sobolevGradL u‖ := by
  refine (norm_w1pPartialDerivL_le i (u j)).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [norm_sobolevGradL_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W1p.gradient (u k)‖) (Finset.mem_univ j)

private def adjointEvalCLM (i : Fin d) :
    IteratedGradient (EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp A)
      map_add' := fun A B ↦ by
        have h : (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (A + B) =
            (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp A +
              (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp B := by
          ext x; simp [inner_add_right]
        rw [h, map_add]
      map_smul' := fun c A ↦ by
        have h : (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (c • A) =
            c • (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp A := by ext x; simp
        rw [RingHom.id_apply, h, map_smul] }
    1 fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [LinearIsometryEquiv.norm_map]
      calc ‖(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp A‖
          ≤ ‖innerSL ℝ (EuclideanSpace.single i (1 : ℝ))‖ * ‖A‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = 1 * ‖A‖ := by
            rw [innerSL_apply_norm, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i]
        _ = ‖A‖ := one_mul _

private theorem norm_adjointEvalCLM_le (i : Fin d) : ‖adjointEvalCLM (d := d) i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem inner_adjointEvalCLM (i : Fin d)
    (A : IteratedGradient (EuclideanSpace ℝ (Fin d)) 1) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪adjointEvalCLM i A, v⟫_ℝ = ⟪EuclideanSpace.single i (1 : ℝ),
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) v⟫_ℝ := by
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp A), v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private theorem wkp2_hasWeakFDerivOn_partialDeriv (i : Fin d) (u : Wkp volume Ω 2 2) :
    HasWeakFDerivOn volume Ω (w1pPartialDerivL i (Wkp.firstOrder 1 u))
      (fun x ↦ innerSL ℝ
        (((adjointEvalCLM i).compLpL 2 (restrictMeas Ω) (Wkp.iteratedGradient 1 u)) x)) := by
  have hw0 := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  rw [Wkp.iteratedGradient_zero] at hw0
  have hw1 := hw0.clm_comp (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
  have hval_ae : (fun x ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (W1p.gradient (Wkp.lowerOrder 1 u) x)) =ᵐ[restrictMeas Ω]
      (w1pPartialDerivL i (Wkp.firstOrder 1 u) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [Wkp.firstOrder_one]
    filter_upwards [w1pPartialDerivL_apply_ae i (Wkp.lowerOrder 1 u)] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm]
  have hderiv_ae : (fun x ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (Wkp.iteratedGradient 1 u x)) =ᵐ[restrictMeas Ω] fun x ↦ innerSL ℝ
        (((adjointEvalCLM i).compLpL 2 (restrictMeas Ω) (Wkp.iteratedGradient 1 u)) x) := by
    filter_upwards [(adjointEvalCLM i).coeFn_compLpL (Wkp.iteratedGradient 1 u)] with x hx
    ext v; rw [hx, ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_adjointEvalCLM]
  exact (hw1.congr_ae hval_ae).congr_ae_deriv hderiv_ae

private def wkp2PartialDerivRaw (i : Fin d) (u : Wkp volume Ω 2 2) : W1p volume Ω 2 :=
  W1p.mk (w1pPartialDerivL i (Wkp.firstOrder 1 u))
    ((adjointEvalCLM i).compLpL 2 (restrictMeas Ω) (Wkp.iteratedGradient 1 u))
    (wkp2_hasWeakFDerivOn_partialDeriv i u)

private theorem wkp2PartialDerivRaw_norm_le (i : Fin d) (u : Wkp volume Ω 2 2) :
    ‖wkp2PartialDerivRaw i u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, wkp2PartialDerivRaw, W1p.value_mk,
    W1p.gradient_mk, Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u]
  have h1 : ‖w1pPartialDerivL i (Wkp.firstOrder 1 u)‖ ≤ ‖Wkp.lowerOrder 1 u‖ := by
    rw [Wkp.firstOrder_one]; exact (norm_w1pPartialDerivL_le i _).trans (W1p.norm_gradient_le _)
  have h2 : ‖(adjointEvalCLM i).compLpL 2 (restrictMeas Ω) (Wkp.iteratedGradient 1 u)‖ ≤
      ‖Wkp.iteratedGradient 1 u‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (((adjointEvalCLM i).norm_compLpL_le).trans (norm_adjointEvalCLM_le i))
      (norm_nonneg _))).trans_eq (one_mul _)
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (pow_le_pow_left₀ (norm_nonneg _) h2 2)

/-- The continuous linear partial-derivative operator `∂_i : W^{2,2}(Ω) → W^{1,2}(Ω)`. -/
public def wkp2PartialDerivW1pL (i : Fin d) : Wkp volume Ω 2 2 →L[ℝ] W1p volume Ω 2 :=
  LinearMap.mkContinuous
    { toFun := wkp2PartialDerivRaw i
      map_add' := fun u v ↦ W1p.ext_value <| by
        have h : W1p.value (wkp2PartialDerivRaw i u + wkp2PartialDerivRaw i v) =
            W1p.value (wkp2PartialDerivRaw i u) + W1p.value (wkp2PartialDerivRaw i v) := by
          simpa only [W1p.valueL_apply] using
            map_add W1p.valueL (wkp2PartialDerivRaw i u) (wkp2PartialDerivRaw i v)
        rw [h]; simp only [wkp2PartialDerivRaw, W1p.value_mk, ← Wkp.firstOrderL_apply, map_add]
      map_smul' := fun c u ↦ W1p.ext_value <| by
        have h : W1p.value (c • wkp2PartialDerivRaw i u) =
            c • W1p.value (wkp2PartialDerivRaw i u) := by
          simpa only [W1p.valueL_apply] using map_smul W1p.valueL c (wkp2PartialDerivRaw i u)
        rw [RingHom.id_apply, h]
        simp only [wkp2PartialDerivRaw, W1p.value_mk, ← Wkp.firstOrderL_apply, map_smul] }
    1 (wkp2PartialDerivRaw_norm_le i)

/-- Value of the weak partial derivative `wkp2PartialDerivW1pL i u` in `L²(Ω)`. -/
@[grind =]
public theorem value_wkp2PartialDerivW1pL (i : Fin d) (u : Wkp volume Ω 2 2) :
    W1p.value (wkp2PartialDerivW1pL i u) = w1pPartialDerivL i (Wkp.firstOrder 1 u) :=
  W1p.value_mk _ _ _

/-- `wkp2PartialDerivW1pL i` is a contraction (`‖∂_i u‖_{W^{1,2}} ≤ ‖u‖_{W^{2,2}}`). -/
public theorem norm_wkp2PartialDerivW1pL_le (i : Fin d) (u : Wkp volume Ω 2 2) :
    ‖wkp2PartialDerivW1pL i u‖ ≤ ‖u‖ :=
  ((wkp2PartialDerivW1pL i).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Pointwise vector representative `x ↦ (u_0(x), ..., u_{d-1}(x)) ∈ ℝ^d` of `u ∈ H¹`. -/
public def sobolevH1VecValFun (u : SobolevH1Vec Ω) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ WithLp.toLp 2 (fun i ↦ W1p.value (u i) x)

/-- Component evaluation of `sobolevH1VecValFun`. -/
@[simp, grind =]
public theorem sobolevH1VecValFun_apply (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : sobolevH1VecValFun u x i = W1p.value (u i) x := by rfl

/-- For every `u : H¹(Ω; ℝ^d)`, `sobolevH1VecValFun u` belongs to `L²(Ω; ℝ^d)`. -/
public theorem memLp_two_sobolevH1VecValFun (u : SobolevH1Vec Ω) :
    MemLp (sobolevH1VecValFun u) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (eLpNorm_euclidean_of_components fun i ↦ Lp.memLp (W1p.value (u i))).1

private theorem w1p_val_add_ae (u v : SobolevH1Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω,
      W1p.value ((u + v) i) x = W1p.value (u i) x + W1p.value (v i) x := by
  have h : W1p.value ((u + v) i) = W1p.value (u i) + W1p.value (v i) := by
    rw [← sobolevH1VecValueL_apply, map_add, PiLp.add_apply, sobolevH1VecValueL_apply,
      sobolevH1VecValueL_apply]
  rw [h]; exact Lp.coeFn_add _ _

private theorem w1p_val_smul_ae (c : ℝ) (u : SobolevH1Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, W1p.value ((c • u) i) x = c * W1p.value (u i) x := by
  have h : W1p.value ((c • u) i) = c • W1p.value (u i) := by
    rw [← sobolevH1VecValueL_apply, map_smul, PiLp.smul_apply, sobolevH1VecValueL_apply]
  rw [h]; filter_upwards [Lp.coeFn_smul c (W1p.value (u i))] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx

private theorem integral_sobolevH1VecValFun_norm_sq (u : SobolevH1Vec Ω) :
    ∫ x, ‖sobolevH1VecValFun u x‖ ^ 2 ∂restrictMeas Ω =
      ‖sobolevH1VecValueL u‖ ^ 2 := by
  simp_rw [show ∀ x, ‖sobolevH1VecValFun u x‖ ^ 2 =
      ∑ i : Fin d, (W1p.value (u i) x) ^ 2 from
    fun x ↦ (EuclideanSpace.norm_sq_eq _).trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [sobolevH1VecValFun_apply, Real.norm_eq_abs, sq_abs])]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((Lp.memLp (W1p.value (u i))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs]),
    norm_sobolevH1VecValueL_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ W1p.integral_value_sq_eq_norm_value_sq (u i)

private def sobolevH1VecValueLpRaw (u : SobolevH1Vec Ω) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (restrictMeas Ω) :=
  (memLp_two_sobolevH1VecValFun u).toLp (sobolevH1VecValFun u)

private theorem sobolevH1VecValueLpRaw_add (u v : SobolevH1Vec Ω) :
    sobolevH1VecValueLpRaw (u + v) = sobolevH1VecValueLpRaw u + sobolevH1VecValueLpRaw v := by
  dsimp only [sobolevH1VecValueLpRaw]; apply Lp.ext
  filter_upwards [(memLp_two_sobolevH1VecValFun (u + v)).coeFn_toLp,
    Lp.coeFn_add ((memLp_two_sobolevH1VecValFun u).toLp (sobolevH1VecValFun u))
      ((memLp_two_sobolevH1VecValFun v).toLp (sobolevH1VecValFun v)),
    (memLp_two_sobolevH1VecValFun u).coeFn_toLp, (memLp_two_sobolevH1VecValFun v).coeFn_toLp,
    ae_all_iff.mpr (w1p_val_add_ae u v)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]; exact PiLp.ext fun i ↦ h5 i

private theorem sobolevH1VecValueLpRaw_smul (c : ℝ) (u : SobolevH1Vec Ω) :
    sobolevH1VecValueLpRaw (c • u) = c • sobolevH1VecValueLpRaw u := by
  dsimp only [sobolevH1VecValueLpRaw]; apply Lp.ext
  filter_upwards [(memLp_two_sobolevH1VecValFun (c • u)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_two_sobolevH1VecValFun u).toLp (sobolevH1VecValFun u)),
    (memLp_two_sobolevH1VecValFun u).coeFn_toLp,
    ae_all_iff.mpr (w1p_val_smul_ae c u)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]; exact PiLp.ext fun i ↦ (h4 i).trans (smul_eq_mul c _).symm

private theorem sobolevH1VecValueLpRaw_norm_le (u : SobolevH1Vec Ω) :
    ‖sobolevH1VecValueLpRaw u‖ ≤ 1 * ‖u‖ := by
  dsimp only [sobolevH1VecValueLpRaw]; rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    integral_congr_ae ((memLp_two_sobolevH1VecValFun u).coeFn_toLp.mono fun _ hx ↦
      congrArg (fun y ↦ ‖y‖ ^ 2) hx),
    integral_sobolevH1VecValFun_norm_sq, norm_sobolevH1Vec_sq_eq]
  linarith [sq_nonneg ‖sobolevGradL u‖]

/-- The canonical `L²(Ω; ℝ^d)` value embedding `H¹(Ω; ℝ^d) → L²(Ω; ℝ^d)` landing in
`Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)`. -/
public def sobolevH1VecValueLp :
    SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.mkContinuous
    { toFun := sobolevH1VecValueLpRaw
      map_add' := sobolevH1VecValueLpRaw_add
      map_smul' := fun c u ↦ by rw [RingHom.id_apply]; exact sobolevH1VecValueLpRaw_smul c u }
    1 sobolevH1VecValueLpRaw_norm_le

/-- Almost-everywhere evaluation of `sobolevH1VecValueLp u`. -/
public theorem sobolevH1VecValueLp_ae (u : SobolevH1Vec Ω) :
    (sobolevH1VecValueLp u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] sobolevH1VecValFun u := by
  change (sobolevH1VecValueLpRaw u : _ → _) =ᵐ[_] sobolevH1VecValFun u
  dsimp only [sobolevH1VecValueLpRaw]; exact (memLp_two_sobolevH1VecValFun u).coeFn_toLp

/-- `sobolevH1VecValueLp` has the same `L²` norm as `sobolevH1VecValueL`. -/
public theorem norm_sobolevH1VecValueLp_eq (u : SobolevH1Vec Ω) :
    ‖sobolevH1VecValueLp u‖ = ‖sobolevH1VecValueL u‖ := by
  have hsq : ‖sobolevH1VecValueLp u‖ ^ 2 = ‖sobolevH1VecValueL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (sobolevH1VecValueLp u),
      integral_congr_ae ((sobolevH1VecValueLp_ae u).mono fun _ hx ↦
        congrArg (fun y ↦ ‖y‖ ^ 2) hx),
      integral_sobolevH1VecValFun_norm_sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-! ### Section 2: Boundary-Reaching `H²` Morrey and `W^{1,2}` Sobolev Embeddings -/

/-- **Scalar `W^{2,2}(Ω) ↪ L^∞(Ω)` Morrey embedding (`0 < d < 4`)** on bounded
Lipschitz `Ω ⊆ ℝ^d`. -/
public theorem exists_wkp2_Linfty_bound (hd : 0 < d) (hd4 : d < 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : Wkp volume Ω 2 2,
      MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ :=
  PaperLib.Sobolev.exists_wkp_Linfty_bound (k := 2) (p := 2) hd
    (by
      rw [show ((2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) = ((4 : ℕ) : ℝ≥0∞) by norm_num]
      exact_mod_cast hd4)
    hΩ

/-- **Vector `H²(Ω; ℝ^d) ↪ L^∞(Ω; ℝ^d)` Morrey embedding (`0 < d < 4`)** on bounded
Lipschitz `Ω ⊆ ℝ^d`. -/
public theorem exists_sobolevH2Vec_Linfty_bound (hd : 0 < d) (hd4 : d < 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : SobolevHkVec Ω 2,
      (∀ i : Fin d,
        MemLp (W1p.value (sobolevH2ToH1L u i) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (eLpNorm (W1p.value (sobolevH2ToH1L u i) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖) ∧
      MemLp (sobolevH1VecValFun (sobolevH2ToH1L u)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (sobolevH1VecValFun (sobolevH2ToH1L u)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    PaperLib.Sobolev.exists_sobolevHkVec_Linfty_bound (Ω := Ω) (k := 2) hd (by omega) hΩ
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨hcomp, hvec_mem, hvec_le⟩ := hbound u
  have hval (i : Fin d) : W1p.value (sobolevH2ToH1L u i) = Wkp.value 2 (u i) := by
    rw [sobolevH2ToH1L_apply, Wkp.value_firstOrder]
  have hfun : sobolevH1VecValFun (sobolevH2ToH1L u) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value 2 (u i) x) := by
    funext x; exact PiLp.ext fun i ↦ by rw [sobolevH1VecValFun_apply, hval]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · simpa only [hval] using hcomp i
  · rwa [hfun]
  · rwa [hfun]

private theorem inv_two_le_inv_add_inv_dim {q : ℝ≥0} {m : ℕ} (hq0 : q ≠ 0) (hm : 0 < m)
    (hdm : d ≤ m) (hd : 0 < d) (hcond : (2 : ℝ≥0)⁻¹ ≤ q⁻¹ + (m : ℝ≥0)⁻¹) :
    (2 : ℝ≥0∞)⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + (d : ℝ≥0∞)⁻¹ := by
  have hd0 : (d : ℝ≥0) ≠ 0 := by exact_mod_cast hd.ne'
  have hm0 : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
  have h20 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + ((d : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv h20, ← ENNReal.coe_inv hq0, ← ENNReal.coe_inv hd0, ← ENNReal.coe_add,
    ENNReal.coe_le_coe]
  refine hcond.trans (add_le_add_right ?_ _)
  exact inv_anti₀ (by exact_mod_cast hd) (by exact_mod_cast hdm)

/-- **Scalar `W^{1,2}(Ω) ↪ L^6(Ω)` Sobolev embedding (`0 < d ≤ 3`)**. -/
public theorem exists_w1p_L6_bound (hd : 0 < d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : W1p volume Ω 2,
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ :=
  PaperLib.Sobolev.exists_w1p_Lp_bound (p := 2) (q := 6) hd hΩ (by norm_num)
    (inv_two_le_inv_add_inv_dim (q := 6) (m := 3) (by norm_num) (by norm_num) hd3 hd
      (by norm_num))

/-- **Scalar `W^{1,2}(Ω) ↪ L^4(Ω)` Sobolev embedding (`0 < d ≤ 4`)**. -/
public theorem exists_w1p_L4_bound (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : W1p volume Ω 2,
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ :=
  PaperLib.Sobolev.exists_w1p_Lp_bound (p := 2) (q := 4) hd hΩ (by norm_num)
    (inv_two_le_inv_add_inv_dim (q := 4) (m := 4) (by norm_num) (by norm_num) hd4 hd
      (by norm_num))

/-- **Scalar `W^{1,2}(Ω) ↪ L^3(Ω)` Sobolev embedding (`0 < d ≤ 6`)**. -/
public theorem exists_w1p_L3_bound (hd : 0 < d) (hd6 : d ≤ 6)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : W1p volume Ω 2,
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ :=
  PaperLib.Sobolev.exists_w1p_Lp_bound (p := 2) (q := 3) hd hΩ (by norm_num)
    (inv_two_le_inv_add_inv_dim (q := 3) (m := 6) (by norm_num) (by norm_num) hd6 hd
      (by norm_num))

/-- **Scalar `W^{1,2}(Ω)` `L^3` Gagliardo--Nirenberg interpolation (`0 < d ≤ 3`)**:
`‖u‖_{L^3(Ω)} ≤ C_3 √‖u‖_{L^2(Ω)} √‖u‖_{W^{1,2}(Ω)}`. -/
public theorem exists_w1p_L3_interp (hd : 0 < d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C3 > 0, ∀ u : W1p volume Ω 2,
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C3 * Real.sqrt ‖W1p.value u‖ * Real.sqrt ‖u‖ := by
  obtain ⟨C6, hC6, hL6⟩ := exists_w1p_L6_bound (Ω := Ω) hd hd3 hΩ
  obtain ⟨_, _, hL3⟩ := exists_w1p_L3_bound (Ω := Ω) hd (by omega) hΩ
  refine ⟨Real.sqrt C6, Real.sqrt_pos.mpr hC6, fun u ↦ ⟨(hL3 u).1, ?_⟩⟩
  obtain ⟨hmem6, hnorm6⟩ := hL6 u
  have hinterp := eLpNorm_three_le_sqrt_two_mul_sqrt_six (Lp.memLp (W1p.value u)) hmem6
  rw [← Lp.norm_def] at hinterp
  have hsqrt6 : Real.sqrt (eLpNorm (W1p.value u : _ → ℝ) 6 (restrictMeas Ω)).toReal ≤
      Real.sqrt C6 * Real.sqrt ‖u‖ := by
    rw [← Real.sqrt_mul hC6.le]; exact Real.sqrt_le_sqrt hnorm6
  exact hinterp.trans ((mul_le_mul_of_nonneg_left hsqrt6 (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- **`H^2(Ω; ℝ^d)` first-derivative `L^3` interpolation (`0 < d ≤ 3`)**:
`‖∂_i v_j‖_{L^3(Ω)} ≤ C √‖∇v‖_{L^2(Ω)} √‖v‖_{H^2(Ω)}`. -/
public theorem exists_sobolevH2_grad_L3_interp (hd : 0 < d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (v : SobolevHkVec Ω 2) (i j : Fin d),
      MemLp (w1pPartialDerivL i (sobolevH2ToH1L v j) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (w1pPartialDerivL i (sobolevH2ToH1L v j) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C * Real.sqrt ‖sobolevGradL (sobolevH2ToH1L v)‖ * Real.sqrt ‖v‖ := by
  obtain ⟨C3, hC3, hinterp⟩ := exists_w1p_L3_interp (Ω := Ω) hd hd3 hΩ
  refine ⟨C3, hC3, fun v i j ↦ ?_⟩
  have hspec := hinterp (wkp2PartialDerivW1pL i (v j))
  rw [value_wkp2PartialDerivW1pL, ← sobolevH2ToH1L_apply] at hspec
  refine ⟨hspec.1, hspec.2.trans ?_⟩
  have hval_le := norm_w1pPartialDerivL_le_grad (sobolevH2ToH1L v) i j
  have hw2_le := (norm_wkp2PartialDerivW1pL_le i (v j)).trans (PiLp.norm_apply_le v j)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hval_le) hC3.le)
    (Real.sqrt_le_sqrt hw2_le) (Real.sqrt_nonneg _) (mul_nonneg hC3.le (Real.sqrt_nonneg _))

/-- **`H^2(Ω; ℝ^d)` first-derivative `L^4` embedding (`0 < d ≤ 4`)**:
`‖∂_i v_j‖_{L^4(Ω)} ≤ C ‖v‖_{H^2(Ω)}`. -/
public theorem exists_sobolevH2_grad_L4_bound (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (v : SobolevHkVec Ω 2) (i j : Fin d),
      MemLp (w1pPartialDerivL i (sobolevH2ToH1L v j) : EuclideanSpace ℝ (Fin d) → ℝ) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (w1pPartialDerivL i (sobolevH2ToH1L v j) : EuclideanSpace ℝ (Fin d) → ℝ) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖v‖ := by
  obtain ⟨C4, hC4, hL4⟩ := exists_w1p_L4_bound (Ω := Ω) hd hd4 hΩ
  refine ⟨C4, hC4, fun v i j ↦ ?_⟩
  have hspec := hL4 (wkp2PartialDerivW1pL i (v j))
  rw [value_wkp2PartialDerivW1pL, ← sobolevH2ToH1L_apply] at hspec
  exact ⟨hspec.1, hspec.2.trans (mul_le_mul_of_nonneg_left
    ((norm_wkp2PartialDerivW1pL_le i (v j)).trans (PiLp.norm_apply_le v j)) hC4.le)⟩

/-- **`H^2(Ω; ℝ^d)` weak divergence `L^3` embedding (`0 < d ≤ 6`)**:
`‖div u‖_{L^3(Ω)} ≤ C ‖u‖_{H^2(Ω)}`. -/
public theorem exists_sobolevH2_div_L3_bound (hd : 0 < d) (hd6 : d ≤ 6)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : SobolevHkVec Ω 2,
      MemLp (sobolevDivL (sobolevH2ToH1L u) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (sobolevDivL (sobolevH2ToH1L u) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  obtain ⟨C3, hC3, hL3⟩ := exists_w1p_L3_bound (Ω := Ω) hd hd6 hΩ
  refine ⟨(d : ℝ) * C3, mul_pos (by exact_mod_cast hd) hC3, fun u ↦ ?_⟩
  have hae : (sobolevDivL (sobolevH2ToH1L u) : _ → ℝ) =ᵐ[restrictMeas Ω]
      fun x ↦ ∑ i : Fin d, (w1pPartialDerivL i (sobolevH2ToH1L u i) : _ → ℝ) x := by
    rw [sobolevDivL_apply]
    exact lp_coeFn_finset_sum Finset.univ fun i ↦ w1pPartialDerivL i (sobolevH2ToH1L u i)
  have hterm (i : Fin d) := hL3 (wkp2PartialDerivW1pL i (u i))
  have hterm_mem (i : Fin d) :
      MemLp (w1pPartialDerivL i (sobolevH2ToH1L u i) : _ → ℝ) 3 (restrictMeas Ω) := by
    have h := (hterm i).1; rwa [value_wkp2PartialDerivW1pL, ← sobolevH2ToH1L_apply] at h
  have hsum := eLpNorm_finset_sum_le_toReal (by norm_num : (1 : ℝ≥0∞) ≤ 3)
    (Finset.univ : Finset (Fin d)) fun i _ ↦ hterm_mem i
  refine ⟨(memLp_congr_ae hae.symm).mp hsum.1, ?_⟩; rw [eLpNorm_congr_ae hae]
  calc _ ≤ ∑ i : Fin d, (eLpNorm (w1pPartialDerivL i (sobolevH2ToH1L u i) : _ → ℝ) 3
          (restrictMeas Ω)).toReal := hsum.2
    _ ≤ ∑ _i : Fin d, C3 * ‖u‖ := Finset.sum_le_sum fun i _ ↦ by
        have h := (hterm i).2; rw [value_wkp2PartialDerivW1pL, ← sobolevH2ToH1L_apply] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          ((norm_wkp2PartialDerivW1pL_le i (u i)).trans (PiLp.norm_apply_le u i)) hC3.le)
    _ = (d : ℝ) * C3 * ‖u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SecondOrderOperators

end PaperLib.PDE
