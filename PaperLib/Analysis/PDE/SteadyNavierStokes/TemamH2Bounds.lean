/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SteadyNavierStokes.H2Embeddings
public import PaperLib.Analysis.PDE.SteadyNavierStokes.TemamForm

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `L²` Convective Operator, Extended Green Identity, and `H²` Temam Product Bounds

standard Lean axioms `L²(Ω; ℝ^d)` convective product `sobolevConvectiveL2` on bounded Lipschitz
domains
`Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`), its pairing with `sobolevConvectiveForm` and `temamTrilinearForm`, the
extended Green identity for `u ∈ H¹(Ω; ℝ^d)` and `v, w ∈ H¹₀(Ω; ℝ^d)`, all five `H¹`/`H²`/`L²`
convective trilinear bounds together with the Gagliardo--Nirenberg interpolation bound, quadratic
`H²` self-convective and difference bounds, and `[Nontrivial]` unit-ball witnesses.

## Main declarations

* **`L²` convective operator, `H¹` trilinear form, and extended Green identity**:
  `sobolevConvectiveComp`, `sobolevConvectiveFun`, `sobolevConvectiveL2`,
  `convective_integrable_L2_of_L6_L3`, `convective_integrable_L2_of_L4_L4`,
  `convective_integrable_L2_of_Linfty_L2`, `convective_integrable_L2_of_H1_H2`,
  `convective_integrable_L2_of_H2_H1`, `convective_integrable_L2`,
  `sobolevConvectiveH1Form`, `inner_sobolevConvectiveL2_eq_convective`,
  `inner_sobolevConvectiveL2_eq_temam`, `integral_div_mul_inner_add_convectiveH1_eq_zero`.
* **Interpolation, all five trilinear product bounds, and quadratic `H²` product bounds**:
  `exists_norm_sobolevConvectiveL2_H1_H2_interp`,
  `exists_abs_inner_sobolevConvectiveL2_H1_H2_interp`,
  `exists_abs_sobolevConvectiveH1Form_le_H1_H1_H1`,
  `exists_abs_sobolevConvectiveL2_ibp_le_H2_L2_H1`,
  `exists_abs_sobolevConvectiveH1Form_le_H2_L2_H1`,
  `exists_abs_temamTrilinearForm_le_H2_L2_H1`,
  `exists_norm_sobolevConvectiveL2_H2_H1`, `exists_abs_inner_sobolevConvectiveL2_H2_H1_L2`,
  `exists_norm_sobolevConvectiveL2_H1_H2`, `exists_abs_inner_sobolevConvectiveL2_H1_H2_L2`,
  `sobolevConvectiveL2Pairing`, `exists_abs_sobolevConvectiveL2Pairing_le_L2_H2_H1`,
  `exists_norm_sq_convective_self_H2`, `exists_norm_sq_convective_self_young`,
  `exists_norm_sq_convective_diff_H2`.
* **Positive and negative unit-ball convective witnesses (`2 ≤ d ≤ 3`)**:
  `exists_ne_zero_convectiveL2_unitBall`, `not_norm_convectiveL2_unitBall_zero_const`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Set TopologicalSpace PaperLib.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section Helpers
private abbrev restrictMeas {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
private theorem holderTriple_3_6_2 : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 := ⟨by
  rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    show (3 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ =
      (1 + (2 : ℝ≥0∞)⁻¹) * (3 : ℝ≥0∞)⁻¹ by rw [add_mul, one_mul],
    show (1 : ℝ≥0∞) + (2 : ℝ≥0∞)⁻¹ = 3 * (2 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring,
    mul_comm (3 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]⟩
private theorem holderTriple_4_4_2 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
private theorem holderTriple_top_2_2 : ENNReal.HolderTriple (⊤ : ℝ≥0∞) 2 2 := ⟨by simp⟩
private theorem holderTriple_2_2_1 : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by rw [inv_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
private theorem integrable_and_abs_integral_mul_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q r s : ℝ≥0∞} [ENNReal.HolderTriple p q s]
    [ENNReal.HolderTriple s r 1] {f g h : α → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (hh : MemLp h r μ) :
    Integrable (fun x ↦ f x * g x * h x) μ ∧ |∫ x, f x * g x * h x ∂μ| ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal * (eLpNorm h r μ).toReal := by
  have hfg : MemLp (f * g) s μ := hf.mul hg
  have hfgh : MemLp ((f * g) * h) 1 μ := hfg.mul hh
  have hint : Integrable (fun x ↦ f x * g x * h x) μ := memLp_one_iff_integrable.mp hfgh
  have h1 : |∫ x, f x * g x * h x ∂μ| ≤ (eLpNorm ((f * g) * h) 1 μ).toReal :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq <| by
      rw [eLpNorm_one_eq_lintegral_eNorm hfgh.aestronglyMeasurable]
      change ∫ x, ‖f x * g x * h x‖ ∂μ = (∫⁻ x, ‖f x * g x * h x‖ₑ ∂μ).toReal
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h2 := (eLpNorm_smul_le_mul_eLpNorm (p := s) (q := r) (r := 1)
    hfg.aestronglyMeasurable hh.aestronglyMeasurable).trans
    (mul_le_mul_left (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := s)
      hf.aestronglyMeasurable hg.aestronglyMeasurable) _)
  exact ⟨hint, h1.trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top) h2).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]))⟩
private theorem integrable_and_abs_integral_mul_mul_le_mid {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q r s : ℝ≥0∞} [ENNReal.HolderTriple p r s]
    [ENNReal.HolderTriple s q 1] {f g h : α → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (hh : MemLp h r μ) :
    Integrable (fun x ↦ f x * g x * h x) μ ∧ |∫ x, f x * g x * h x ∂μ| ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal * (eLpNorm h r μ).toReal := by
  have hres := integrable_and_abs_integral_mul_mul_le (s := s) hf hh hg
  have hcongr : (∫ x, f x * g x * h x ∂μ) = ∫ x, f x * h x * g x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  exact ⟨hres.1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring),
    by rw [hcongr]; exact hres.2.trans_eq (by ring)⟩
private theorem abs_sum_sum_le {ι : Type*} [Fintype ι] (f : ι → ι → ℝ) (B : ℝ)
    (hf : ∀ i j, |f i j| ≤ B) : |∑ i : ι, ∑ j : ι, f i j| ≤ (Fintype.card ι : ℝ) ^ 2 * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf i j).trans_eq <| by
        simp [Finset.sum_const, Finset.card_univ, sq]; ring
private theorem sum_sum_integral_add {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {f g h : ι → ι → α → ℝ}
    (hg : ∀ i j, Integrable (g i j) μ) (hh : ∀ i j, Integrable (h i j) μ)
    (hae : ∀ i j, ∀ᵐ x ∂μ, f i j x = g i j x + h i j x) :
    (∑ i : ι, ∑ j : ι, ∫ x, f i j x ∂μ) =
      (∑ i : ι, ∑ j : ι, ∫ x, g i j x ∂μ) + ∑ i : ι, ∑ j : ι, ∫ x, h i j x ∂μ := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (integral_congr_ae (hae i j)).trans (integral_add (hg i j) (hh i j))
private theorem sum_sum_integral_smul {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} (c : ℝ) {f g : ι → ι → α → ℝ}
    (hae : ∀ i j, ∀ᵐ x ∂μ, f i j x = c * g i j x) :
    (∑ i : ι, ∑ j : ι, ∫ x, f i j x ∂μ) = c * ∑ i : ι, ∑ j : ι, ∫ x, g i j x ∂μ := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (integral_congr_ae (hae i j)).trans (integral_const_mul c _)
private theorem memLp_two_prod_of_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2] {f g : α → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x ↦ f x * g x) 2 μ ∧ (eLpNorm (fun x ↦ f x * g x) 2 μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  refine ⟨hf.mul hg, ?_⟩
  have hle := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 2)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle).trans_eq
    ENNReal.toReal_mul
private theorem eLpNorm_finset_sum_le_toReal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ ∧
      (eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ).toReal ≤ ∑ i ∈ s, (eLpNorm (f i) p μ).toReal := by
  have hfun_eq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by funext x; simp
  rw [hfun_eq]; refine ⟨memLp_finsetSum' s hf, ?_⟩
  have hne : ∀ i ∈ s, eLpNorm (f i) p μ ≠ ⊤ := fun i hi ↦ (hf i hi).eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne)
    (eLpNorm_sum_le (μ := μ) (s := s) (f := f) hp)).trans_eq (ENNReal.toReal_sum hne)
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
  have hterm_mem (j : Fin d) : MemLp (fun x ↦ f j x • EuclideanSpace.single j (1 : ℝ)) 2 μ :=
    (hf j).of_le_mul (c := 1) ((hf j).aestronglyMeasurable.smul_const _)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 j, mul_one, one_mul])
  refine ⟨by rw [heq]; exact memLp_finsetSum' Finset.univ fun j _ ↦ hterm_mem j, ?_⟩
  have hnorm (j : Fin d) :
      eLpNorm (fun x ↦ f j x • EuclideanSpace.single j (1 : ℝ)) 2 μ = eLpNorm (f j) 2 μ :=
    eLpNorm_congr_norm_ae (hterm_mem j).aestronglyMeasurable (hf j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 j, mul_one])
  have hle : eLpNorm (fun x ↦ WithLp.toLp 2 (fun j ↦ f j x)) 2 μ ≤ ∑ j : Fin d, eLpNorm (f j) 2 μ :=
    by rw [heq]; exact (eLpNorm_sum_le one_le_two).trans_eq (Finset.sum_congr rfl fun j _ ↦ hnorm j)
  have hne : ∀ j ∈ Finset.univ, eLpNorm (f j) 2 μ ≠ ⊤ := fun j _ ↦ (hf j).eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hle).trans_eq (ENNReal.toReal_sum hne)
private theorem lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i : Lp ℝ 2 μ) x = ∑ i ∈ s, (f i : α → ℝ) x := by
  classical induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    simp only [Finset.sum_insert ha, hadd, Pi.add_apply, hs]
private theorem euclidean_inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ j : Fin d, x j * y j := by simp [PiLp.inner_apply, mul_comm]
private theorem lp2_euclidean_coord_memLp_and_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} (v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    MemLp (fun x ↦ v x i) 2 μ ∧ (eLpNorm (fun x ↦ v x i) 2 μ).toReal ≤ ‖v‖ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ v x i) μ :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v)
  have hmem : MemLp (fun x ↦ v x i) 2 μ :=
    (Lp.memLp v).of_le_mul (c := 1) hmeas (Filter.Eventually.of_forall fun x ↦ by
      simpa only [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le (v x) i)
  refine ⟨hmem, ?_⟩; rw [Lp.norm_def]
  have hle : eLpNorm (fun x ↦ v x i) 2 μ ≤ 1 * eLpNorm v 2 μ := by
    simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1) hmeas
      (Filter.Eventually.of_forall fun x ↦ by
        simpa only [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le (v x) i) 2
  rw [one_mul] at hle; exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top hle
private theorem norm_sobolevGradL_le_norm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH1Vec Ω) : ‖sobolevGradL u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sobolevH1Vec_sq_eq]; linarith [sq_nonneg ‖sobolevH1VecValueL u‖])
    (norm_nonneg u)
private theorem norm_w1pPartialDerivL_le_grad {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH1Vec Ω) (i j : Fin d) : ‖w1pPartialDerivL i (u j)‖ ≤ ‖sobolevGradL u‖ := by
  refine (norm_w1pPartialDerivL_le i (u j)).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [norm_sobolevGradL_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W1p.gradient (u k)‖) (Finset.mem_univ j)
private theorem w1p_val_add_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : SobolevH1Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, W1p.value ((u + v) i) x = W1p.value (u i) x + W1p.value (v i) x := by
  rw [show W1p.value ((u + v) i) = W1p.value (u i) + W1p.value (v i) by
    rw [← sobolevH1VecValueL_apply, map_add, PiLp.add_apply, sobolevH1VecValueL_apply,
      sobolevH1VecValueL_apply]]
  exact Lp.coeFn_add _ _
private theorem w1p_val_smul_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : SobolevH1Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, W1p.value ((c • u) i) x = c * W1p.value (u i) x := by
  rw [show W1p.value ((c • u) i) = c • W1p.value (u i) by
    rw [← sobolevH1VecValueL_apply, map_smul, PiLp.smul_apply, sobolevH1VecValueL_apply]]
  filter_upwards [Lp.coeFn_smul c (W1p.value (u i))] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx
private theorem w1p_pderiv_add_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : SobolevH1Vec Ω) (i j : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, w1pPartialDerivL i ((u + v) j) x =
      w1pPartialDerivL i (u j) x + w1pPartialDerivL i (v j) x := by
  rw [show w1pPartialDerivL i ((u + v) j) = w1pPartialDerivL i (u j) + w1pPartialDerivL i (v j) by
    rw [← sobolevGradL_apply, map_add, PiLp.add_apply, PiLp.add_apply, sobolevGradL_apply,
      sobolevGradL_apply]]
  exact Lp.coeFn_add _ _
private theorem w1p_pderiv_smul_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : SobolevH1Vec Ω) (i j : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω,
      w1pPartialDerivL i ((c • u) j) x = c * w1pPartialDerivL i (u j) x := by
  rw [show w1pPartialDerivL i ((c • u) j) = c • w1pPartialDerivL i (u j) by
    rw [← sobolevGradL_apply, map_smul, PiLp.smul_apply, PiLp.smul_apply, sobolevGradL_apply]]
  filter_upwards [Lp.coeFn_smul c (w1pPartialDerivL i (u j))] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx
end Helpers

/-! ### Section 1: `L²` Convective Operator, `H¹` Trilinear Form, and Extended Green Identity -/

section ConvectiveL2AndH1
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Componentwise convective derivative `((u · ∇) v)_j = ∑ i, u_i ∂_i v_j` on `H¹`. -/
def sobolevConvectiveComp (u v : SobolevH1Vec Ω) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ ∑ i : Fin d, W1p.value (u i) x * w1pPartialDerivL i (v j) x
/-- Definitional unfolding of `sobolevConvectiveComp`. -/
theorem sobolevConvectiveComp_def (u v : SobolevH1Vec Ω) (j : Fin d) :
    sobolevConvectiveComp u v j =
      fun x ↦ ∑ i : Fin d, W1p.value (u i) x * w1pPartialDerivL i (v j) x := by rfl
@[simp, grind =]
theorem sobolevConvectiveComp_apply (u v : SobolevH1Vec Ω) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevConvectiveComp u v j x =
      ∑ i : Fin d, W1p.value (u i) x * w1pPartialDerivL i (v j) x := by rfl

/-- Pointwise convective vector field `(u · ∇) v : ℝ^d → ℝ^d` on `H¹(Ω; ℝ^d)`. -/
def sobolevConvectiveFun (u v : SobolevH1Vec Ω) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ WithLp.toLp 2 (fun j ↦ sobolevConvectiveComp u v j x)
/-- Definitional unfolding of `sobolevConvectiveFun`. -/
theorem sobolevConvectiveFun_def (u v : SobolevH1Vec Ω) :
    sobolevConvectiveFun u v =
      fun x ↦ WithLp.toLp 2 (fun j ↦ sobolevConvectiveComp u v j x) := by rfl
@[simp, grind =]
theorem sobolevConvectiveFun_apply (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : sobolevConvectiveFun u v x j = sobolevConvectiveComp u v j x := by rfl

/-- The `L²(Ω; ℝ^d)` convective product `(u · ∇) v` guarded by
`MemLp (sobolevConvectiveFun u v) 2` (returning `0` outside the `L²`-regular regime). -/
def sobolevConvectiveL2 (u v : SobolevH1Vec Ω) :
    Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  exact if h : MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    then h.toLp (sobolevConvectiveFun u v) else 0
/-- Evaluation of `sobolevConvectiveL2 u v` when `sobolevConvectiveFun u v ∈ L²(Ω; ℝ^d)`. -/
theorem sobolevConvectiveL2_of_memLp {u v : SobolevH1Vec Ω}
    (h : MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevConvectiveL2 u v = h.toLp (sobolevConvectiveFun u v) := by
  classical exact dite_eq_left_of_eq_true (eq_true h)
/-- Almost-everywhere representative of `sobolevConvectiveL2 u v` when `(u · ∇) v ∈ L²`. -/
theorem sobolevConvectiveL2_ae {u v : SobolevH1Vec Ω}
    (h : MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (sobolevConvectiveL2 u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] sobolevConvectiveFun u v := by
  rw [sobolevConvectiveL2_of_memLp h]; exact h.coeFn_toLp
/-- Componentwise `L²` norm bound for `sobolevConvectiveL2 u v`. -/
theorem norm_sobolevConvectiveL2_le_of_components {u v : SobolevH1Vec Ω}
    (hcomp : ∀ j : Fin d, MemLp (sobolevConvectiveComp u v j) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    ‖sobolevConvectiveL2 u v‖ ≤
      ∑ j : Fin d, (eLpNorm (sobolevConvectiveComp u v j) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  obtain ⟨hmem, hle⟩ := eLpNorm_euclidean_of_components hcomp
  have hmem' : MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [sobolevConvectiveFun_def]; exact hmem
  exact ⟨hmem', by
    rw [sobolevConvectiveL2_of_memLp hmem', Lp.norm_toLp, sobolevConvectiveFun_def]; exact hle⟩

private theorem memLp_and_norm_convectiveL2_of_holder (p q : ℝ≥0∞)
    [ENNReal.HolderTriple p q 2] {u v : SobolevH1Vec Ω} {Au Bv : ℝ} (hAu : 0 ≤ Au)
    (hu : ∀ i : Fin d, MemLp (W1p.value (u i) : _ → ℝ) p (restrictMeas Ω) ∧
      (eLpNorm (W1p.value (u i) : _ → ℝ) p (restrictMeas Ω)).toReal ≤ Au)
    (hv : ∀ i j : Fin d, MemLp (w1pPartialDerivL i (v j) : _ → ℝ) q (restrictMeas Ω) ∧
      (eLpNorm (w1pPartialDerivL i (v j) : _ → ℝ) q (restrictMeas Ω)).toReal ≤ Bv) :
    (MemLp (sobolevConvectiveFun u v) 2 (restrictMeas Ω) ∧
      Integrable (fun x ↦ ‖sobolevConvectiveFun u v x‖ ^ 2) (restrictMeas Ω)) ∧
    ‖sobolevConvectiveL2 u v‖ ≤ (d : ℝ) ^ 2 * Au * Bv := by
  have hprod (i j : Fin d) := memLp_two_prod_of_holder (hu i).1 (hv i j).1
  have hcomp (j : Fin d) : MemLp (sobolevConvectiveComp u v j) 2 (restrictMeas Ω) ∧
      (eLpNorm (sobolevConvectiveComp u v j) 2 (restrictMeas Ω)).toReal ≤
        (d : ℝ) * Au * Bv := by
    have hsum := eLpNorm_finset_sum_le_toReal one_le_two (Finset.univ : Finset (Fin d))
      (f := fun i x ↦ W1p.value (u i) x * w1pPartialDerivL i (v j) x) fun i _ ↦ (hprod i j).1
    refine ⟨hsum.1, (hsum.2.trans (Finset.sum_le_sum (g := fun _ : Fin d ↦ Au * Bv)
      fun i _ ↦ ?_)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)⟩
    exact (hprod i j).2.trans (mul_le_mul (hu i).2 (hv i j).2 ENNReal.toReal_nonneg hAu)
  obtain ⟨hmem, hle⟩ := norm_sobolevConvectiveL2_le_of_components fun j ↦ (hcomp j).1
  exact ⟨⟨hmem, hmem.norm.integrable_sq⟩,
    (hle.trans (Finset.sum_le_sum fun j _ ↦ (hcomp j).2)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)⟩
private theorem convective_memLp_of_holder (p q : ℝ≥0∞) [ENNReal.HolderTriple p q 2]
    {u v : SobolevH1Vec Ω}
    (hu : ∀ i : Fin d, MemLp (W1p.value (u i) : _ → ℝ) p (restrictMeas Ω))
    (hv : ∀ i j : Fin d, MemLp (w1pPartialDerivL i (v j) : _ → ℝ) q (restrictMeas Ω)) :
    MemLp (sobolevConvectiveFun u v) 2 (restrictMeas Ω) ∧
    Integrable (fun x ↦ ‖sobolevConvectiveFun u v x‖ ^ 2) (restrictMeas Ω) := by
  have hcomp (j : Fin d) : MemLp (sobolevConvectiveComp u v j) 2 (restrictMeas Ω) :=
    (eLpNorm_finset_sum_le_toReal one_le_two Finset.univ fun i _ ↦ (hu i).mul (hv i j)).1
  have hmem := (norm_sobolevConvectiveL2_le_of_components hcomp).1
  exact ⟨hmem, hmem.norm.integrable_sq⟩

/-- Whenever `u_i ∈ L^6(Ω)` and `∂_i v_j ∈ L^3(Ω)`, `(u · ∇) v ∈ L²(Ω; ℝ^d)`. -/
theorem convective_integrable_L2_of_L6_L3 {u v : SobolevH1Vec Ω}
    (hu : ∀ i : Fin d, MemLp (W1p.value (u i) : EuclideanSpace ℝ (Fin d) → ℝ) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : ∀ i j : Fin d, MemLp (w1pPartialDerivL i (v j) : EuclideanSpace ℝ (Fin d) → ℝ) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun x ↦ ‖sobolevConvectiveFun u v x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := holderTriple_3_6_2; exact convective_memLp_of_holder 6 3 hu hv

/-- Whenever `u_i ∈ L^4(Ω)` and `∂_i v_j ∈ L^4(Ω)`, `(u · ∇) v ∈ L²(Ω; ℝ^d)`. -/
theorem convective_integrable_L2_of_L4_L4 {u v : SobolevH1Vec Ω}
    (hu : ∀ i : Fin d, MemLp (W1p.value (u i) : EuclideanSpace ℝ (Fin d) → ℝ) 4
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : ∀ i j : Fin d, MemLp (w1pPartialDerivL i (v j) : EuclideanSpace ℝ (Fin d) → ℝ) 4
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun x ↦ ‖sobolevConvectiveFun u v x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := holderTriple_4_4_2; exact convective_memLp_of_holder 4 4 hu hv

/-- Whenever `u_i ∈ L^∞(Ω)` and `v ∈ H¹(Ω; ℝ^d)`, `(u · ∇) v ∈ L²(Ω; ℝ^d)`. -/
theorem convective_integrable_L2_of_Linfty_L2 {u : SobolevH1Vec Ω}
    (hu : ∀ i : Fin d, MemLp (W1p.value (u i) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : SobolevH1Vec Ω) :
    MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun x ↦ ‖sobolevConvectiveFun u v x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := holderTriple_top_2_2
  exact convective_memLp_of_holder ⊤ 2 hu fun i j ↦ Lp.memLp (w1pPartialDerivL i (v j))

/-- On bounded Lipschitz `Ω` (`1 ≤ d ≤ 3`), `(u · ∇) v ∈ L²` for `u ∈ H¹`, `v ∈ H²`. -/
theorem convective_integrable_L2_of_H1_H2 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevH1Vec Ω) (v : SobolevHkVec Ω 2) :
    MemLp (sobolevConvectiveFun u (sobolevH2ToH1L v)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun x ↦ ‖sobolevConvectiveFun u (sobolevH2ToH1L v) x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨_, _, hL4⟩ := exists_w1p_L4_bound (Ω := Ω) hd1 (by omega) hΩ
  obtain ⟨_, _, hG4⟩ := exists_sobolevH2_grad_L4_bound (Ω := Ω) hd1 (by omega) hΩ
  exact convective_integrable_L2_of_L4_L4 (fun i ↦ (hL4 (u i)).1) fun i j ↦ (hG4 v i j).1

/-- On bounded Lipschitz `Ω` (`1 ≤ d ≤ 3`), `(u · ∇) v ∈ L²` for `u ∈ H²`, `v ∈ H¹`. -/
theorem convective_integrable_L2_of_H2_H1 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHkVec Ω 2) (v : SobolevH1Vec Ω) :
    MemLp (sobolevConvectiveFun (sobolevH2ToH1L u) v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun x ↦ ‖sobolevConvectiveFun (sobolevH2ToH1L u) v x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨_, _, hInf⟩ := exists_sobolevH2Vec_Linfty_bound (Ω := Ω) hd1 (by omega) hΩ
  exact convective_integrable_L2_of_Linfty_L2 (fun i ↦ ((hInf u).1 i).1) v

/-- On bounded Lipschitz `Ω` (`1 ≤ d ≤ 3`), `(u · ∇) v ∈ L²` for `u, v ∈ H²(Ω; ℝ^d)`. -/
theorem convective_integrable_L2 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : SobolevHkVec Ω 2) :
    MemLp (sobolevConvectiveFun (sobolevH2ToH1L u) (sobolevH2ToH1L v)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun x ↦ ‖sobolevConvectiveFun (sobolevH2ToH1L u) (sobolevH2ToH1L v) x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  convective_integrable_L2_of_H2_H1 hd1 hd3 hΩ u (sobolevH2ToH1L v)

private theorem integrable_convective_H1_component (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v w : SobolevH1Vec Ω) (i j : Fin d) :
    Integrable (fun x ↦ W1p.value (u i) x * w1pPartialDerivL i (v j) x * W1p.value (w j) x)
      (restrictMeas Ω) := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  obtain ⟨_, _, hL3⟩ := exists_w1p_L3_bound (Ω := Ω) hd1 (by omega) hΩ
  obtain ⟨_, _, hL6⟩ := exists_w1p_L6_bound (Ω := Ω) hd1 hd3 hΩ
  exact (integrable_and_abs_integral_mul_mul_le_mid (s := 2) (hL3 (u i)).1
    (Lp.memLp (w1pPartialDerivL i (v j))) (hL6 (w j)).1).1
private def convH1Raw (u v w : SobolevH1Vec Ω) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    W1p.value (u i) x * w1pPartialDerivL i (v j) x * W1p.value (w j) x
private def convH1Inner (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : SobolevH1Vec Ω) : SobolevH1Vec Ω →ₗ[ℝ] ℝ where
  toFun w := convH1Raw u v w
  map_add' w₁ w₂ := sum_sum_integral_add
    (integrable_convective_H1_component hd1 hd3 hΩ u v w₁)
    (integrable_convective_H1_component hd1 hd3 hΩ u v w₂) fun _ j ↦ by
      filter_upwards [w1p_val_add_ae w₁ w₂ j] with x hx; rw [hx]; ring
  map_smul' c w := by
    rw [RingHom.id_apply, smul_eq_mul]; exact sum_sum_integral_smul c fun _ j ↦ by
      filter_upwards [w1p_val_smul_ae c w j] with x hx; rw [hx]; ring
private def convH1Mid (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevH1Vec Ω) : SobolevH1Vec Ω →ₗ[ℝ] SobolevH1Vec Ω →ₗ[ℝ] ℝ where
  toFun v := convH1Inner hd1 hd3 hΩ u v
  map_add' v₁ v₂ := LinearMap.ext fun w ↦
    sum_sum_integral_add (integrable_convective_H1_component hd1 hd3 hΩ u v₁ w)
      (integrable_convective_H1_component hd1 hd3 hΩ u v₂ w) fun i j ↦ by
        filter_upwards [w1p_pderiv_add_ae v₁ v₂ i j] with x hx; rw [hx]; ring
  map_smul' c v := LinearMap.ext fun w ↦ by
    change convH1Raw u (c • v) w = c * convH1Raw u v w
    exact sum_sum_integral_smul c fun i j ↦ by
      filter_upwards [w1p_pderiv_smul_ae c v i j] with x hx; rw [hx]; ring

/-- Convective trilinear form `b(u, v, w) = ∑_{i,j} ∫_Ω u_i (∂_i v_j) w_j` on
`H¹(Ω; ℝ^d)` for bounded Lipschitz domains `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`). -/
def sobolevConvectiveH1Form (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    SobolevH1Vec Ω →ₗ[ℝ] SobolevH1Vec Ω →ₗ[ℝ] SobolevH1Vec Ω →ₗ[ℝ] ℝ where
  toFun u := convH1Mid hd1 hd3 hΩ u
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦
    sum_sum_integral_add (integrable_convective_H1_component hd1 hd3 hΩ u₁ v w)
      (integrable_convective_H1_component hd1 hd3 hΩ u₂ v w) fun i _ ↦ by
        filter_upwards [w1p_val_add_ae u₁ u₂ i] with x hx; rw [hx]; ring
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change convH1Raw (c • u) v w = c * convH1Raw u v w
    exact sum_sum_integral_smul c fun i _ ↦ by
      filter_upwards [w1p_val_smul_ae c u i] with x hx; rw [hx]; ring
@[simp, grind =]
theorem sobolevConvectiveH1Form_apply
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u v w : SobolevH1Vec Ω) :
    sobolevConvectiveH1Form hΩ hd1 hd3 u v w =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (u i) x * w1pPartialDerivL i (v j) x * W1p.value (w j) x := by rfl
/-- `sobolevConvectiveH1Form` extends `sobolevConvectiveForm` from `H¹₀` to `H¹`. -/
theorem sobolevConvectiveH1Form_eq_sobolevConvectiveForm
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u v w : SobolevH10Vec Ω) :
    sobolevConvectiveH1Form hΩ hd1 hd3
        (sobolevH10VecInclL u) (sobolevH10VecInclL v) (sobolevH10VecInclL w) =
      sobolevConvectiveForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3 u v w := by
  rw [sobolevConvectiveH1Form_apply, sobolevConvectiveForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sobolevH10VecInclL_apply]

/-- Integral representation of `⟪sobolevConvectiveL2 u v, w⟫_{L²}` when
`(u · ∇) v ∈ L²`. -/
theorem inner_sobolevConvectiveL2_eq_integral {u v : SobolevH1Vec Ω}
    (h : MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪sobolevConvectiveL2 u v, w⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪sobolevConvectiveFun u v x, w x⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [sobolevConvectiveL2_ae h] with x hx; rw [hx]

/-- `⟪sobolevConvectiveL2 u v, sobolevH1VecValueLp w⟫_{L²}` equals
`sobolevConvectiveH1Form`. -/
theorem inner_sobolevConvectiveL2_eq_sobolevConvectiveH1Form
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {u v : SobolevH1Vec Ω}
    (h : MemLp (sobolevConvectiveFun u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : SobolevH1Vec Ω) :
    ⟪sobolevConvectiveL2 u v, sobolevH1VecValueLp w⟫_ℝ =
      sobolevConvectiveH1Form hΩ hd1 hd3 u v w := by
  rw [inner_sobolevConvectiveL2_eq_integral h, sobolevConvectiveH1Form_apply]
  have hint := integrable_convective_H1_component hd1 hd3 hΩ u v w
  have hcongr : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪sobolevConvectiveFun u v x, sobolevH1VecValueLp w x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i : Fin d, ∑ j : Fin d,
        W1p.value (u i) x * w1pPartialDerivL i (v j) x * W1p.value (w j) x := by
    refine integral_congr_ae ?_; filter_upwards [sobolevH1VecValueLp_ae w] with x hx
    rw [hx, euclidean_inner_eq_sum]
    simp_rw [sobolevConvectiveFun_apply, sobolevH1VecValFun_apply, sobolevConvectiveComp_apply,
      Finset.sum_mul]
    exact Finset.sum_comm
  rw [hcongr]
  dsimp only [restrictMeas] at hint
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint i j

/-- When `(u · ∇) v ∈ L²` for `u, v ∈ H¹₀`, its `L²` inner product against
`w ∈ H¹₀` coincides with `sobolevConvectiveForm`. -/
theorem inner_sobolevConvectiveL2_eq_convective
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {u v : SobolevH10Vec Ω}
    (h : MemLp (sobolevConvectiveFun (sobolevH10VecInclL u) (sobolevH10VecInclL v)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : SobolevH10Vec Ω) :
    ⟪sobolevConvectiveL2 (sobolevH10VecInclL u) (sobolevH10VecInclL v),
        sobolevH1VecValueLp (sobolevH10VecInclL w)⟫_ℝ =
      sobolevConvectiveForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3 u v w :=
  (inner_sobolevConvectiveL2_eq_sobolevConvectiveH1Form hΩ hd1 hd3 h
    (sobolevH10VecInclL w)).trans
    (sobolevConvectiveH1Form_eq_sobolevConvectiveForm hΩ hd1 hd3 u v w)

/-- When `u ∈ solenoidalH10Submodule Ω` (`div u = 0`) and `(u · ∇) v ∈ L²`, its `L²` inner
product against `w ∈ H¹₀` coincides with `temamTrilinearForm`. -/
theorem inner_sobolevConvectiveL2_eq_temam
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {u v : SobolevH10Vec Ω} (hu : u ∈ solenoidalH10Submodule Ω)
    (h : MemLp (sobolevConvectiveFun (sobolevH10VecInclL u) (sobolevH10VecInclL v)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : SobolevH10Vec Ω) :
    ⟪sobolevConvectiveL2 (sobolevH10VecInclL u) (sobolevH10VecInclL v),
        sobolevH1VecValueLp (sobolevH10VecInclL w)⟫_ℝ =
      temamTrilinearForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3 u v w :=
  (inner_sobolevConvectiveL2_eq_convective hΩ hd1 hd3 h w).trans
    (temamTrilinearForm_eq_convective_of_mem_solenoidal (isBoundedLipschitzDomain_iff.mp hΩ).1
      hd1 hd3 hu v w).symm

section ExtendedIBP
private theorem scalar_triple_ibp_test_local (i : Fin d) (a : W1p volume Ω 2)
    (ψ η : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set _), w1pPartialDerivL i a x * (ψ : _ → ℝ) x * (η : _ → ℝ) x) +
    (∫ x in (Ω : Set _),
      W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i 1) * (η : _ → ℝ) x) +
    (∫ x in (Ω : Set _),
      W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x (EuclideanSpace.single i 1)) = 0 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn ψ.contDiff.contDiffOn η
  have hweak := (W1p.hasWeakFDerivOn a).hasWeakLineDerivOn e
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  have hline (x : EuclideanSpace ℝ (Fin d)) : lineDeriv ℝ (Φ : _ → ℝ) x e =
      fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x + (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e := by
    rw [hΦ, TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (ψ.contDiff.differentiable (by simp)).differentiableOn η x e,
      (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]; simp only [smul_eq_mul]; ring
  have hI1 : ∫ x in (Ω : Set _), w1pPartialDerivL i a x * (ψ : _ → ℝ) x * (η : _ → ℝ) x =
      ∫ x, (Φ : _ → ℝ) x • innerSL ℝ (W1p.gradient a x) e := by
    rw [← setIntegral_smul_eq_integral_smul Φ]; refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae i a] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm, hΦ]; simp only [smul_eq_mul]; ring
  have hint_d (f g : 𝓓(Ω, ℝ)) :
      Integrable (fun x ↦ W1p.value a x * fderiv ℝ (f : _ → ℝ) x e * (g : _ → ℝ) x)
        (restrictMeas Ω) := by
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ (f : _ → ℝ) x e) Ω :=
      (f.contDiff.contDiffOn.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
    obtain ⟨Ψ, hΨ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hd g
    exact (Ψ.integrable_smul hweak.locallyIntegrableOn).integrableOn.congr
      (Filter.Eventually.of_forall fun x ↦ by
        change (Ψ : _ → ℝ) x • W1p.value a x = _; rw [hΨ]; simp only [smul_eq_mul]; ring)
  have hI23 :
      (∫ x in (Ω : Set _), W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x) +
      (∫ x in (Ω : Set _), W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e) =
      ∫ x, lineDeriv ℝ (Φ : _ → ℝ) x e • W1p.value a x := by
    have hη' : Integrable (fun x ↦ W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e)
        (restrictMeas Ω) := (hint_d η ψ).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hsum_int :
        (∫ x in (Ω : Set _), W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x) +
        (∫ x in (Ω : Set _), W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e) =
        ∫ x in (Ω : Set _), (W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x +
          W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e) :=
      (integral_add (hint_d ψ η) hη').symm
    rw [hsum_int, ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul Φ e]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [hline x, smul_eq_mul]; ring)
  linarith
private def ibpTerm (i : Fin d) (a b c : W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set _), w1pPartialDerivL i a x * W1p.value b x * W1p.value c x
private theorem ibpTerm_comm (i : Fin d) (a b c : W1p volume Ω 2) :
    ibpTerm i a b c = ibpTerm i a c b :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
private theorem ibpTerm_int_and_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ C > 0, ∀ (i : Fin d) (a b c : W1p volume Ω 2),
      Integrable (fun x ↦ w1pPartialDerivL i a x * W1p.value b x * W1p.value c x)
        (restrictMeas Ω) ∧ |ibpTerm i a b c| ≤ C * ‖a‖ * ‖b‖ * ‖c‖ := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  obtain ⟨C3, hC3, hL3⟩ := exists_w1p_L3_bound (Ω := Ω) hd1 (by omega) hΩ
  obtain ⟨C6, hC6, hL6⟩ := exists_w1p_L6_bound (Ω := Ω) hd1 hd3 hΩ
  refine ⟨C3 * C6, mul_pos hC3 hC6, fun i a b c ↦ ?_⟩
  have h := integrable_and_abs_integral_mul_mul_le_mid (s := 2)
    (hL3 b).1 (Lp.memLp (w1pPartialDerivL i a)) (hL6 c).1
  have ha2 : (eLpNorm (w1pPartialDerivL i a : _ → ℝ) 2 (restrictMeas Ω)).toReal ≤ ‖a‖ := by
    rw [← Lp.norm_def]; exact (norm_w1pPartialDerivL_le i a).trans (W1p.norm_gradient_le a)
  have hcongr : ibpTerm i a b c = ∫ x in (Ω : Set _),
      W1p.value b x * w1pPartialDerivL i a x * W1p.value c x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  refine ⟨h.1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring), ?_⟩
  rw [hcongr]
  exact (h.2.trans (mul_le_mul (mul_le_mul (hL3 b).2 ha2 ENNReal.toReal_nonneg
    (mul_nonneg hC3.le (norm_nonneg b))) (hL6 c).2 ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hC3.le (norm_nonneg b)) (norm_nonneg a)))).trans_eq (by ring)
private theorem ibpTerm_sub_right
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (i : Fin d) (a b c₁ c₂ : W1p volume Ω 2) :
    ibpTerm i a b (c₁ - c₂) = ibpTerm i a b c₁ - ibpTerm i a b c₂ := by
  obtain ⟨_, _, hint⟩ := ibpTerm_int_and_le hΩ hd1 hd3
  have hc : ∀ᵐ x ∂restrictMeas Ω, W1p.value (c₁ - c₂) x = W1p.value c₁ x - W1p.value c₂ x := by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    exact Lp.coeFn_sub (W1p.value c₁) (W1p.value c₂)
  exact (integral_congr_ae (hc.mono fun _ hx ↦ by rw [hx]; ring)).trans
    (integral_sub (hint i a b c₁).1 (hint i a b c₂).1)
private theorem ibpTerm_sub_first
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (i : Fin d) (a₁ a₂ b c : W1p volume Ω 2) :
    ibpTerm i (a₁ - a₂) b c = ibpTerm i a₁ b c - ibpTerm i a₂ b c := by
  obtain ⟨_, _, hint⟩ := ibpTerm_int_and_le hΩ hd1 hd3
  have ha : ∀ᵐ x ∂restrictMeas Ω, w1pPartialDerivL i (a₁ - a₂) x =
      w1pPartialDerivL i a₁ x - w1pPartialDerivL i a₂ x := by
    rw [map_sub]; exact Lp.coeFn_sub (w1pPartialDerivL i a₁) (w1pPartialDerivL i a₂)
  exact (integral_congr_ae (ha.mono fun _ hx ↦ by rw [hx]; ring)).trans
    (integral_sub (hint i a₁ b c).1 (hint i a₂ b c).1)
private def tripleIBPFun' (i : Fin d) (u v w : W1p volume Ω 2) : ℝ :=
  ibpTerm i u v w + ibpTerm i v u w + ibpTerm i w u v
private theorem tripleIBPFun'_symm (i : Fin d) (u v w : W1p volume Ω 2) :
    tripleIBPFun' i u v w = tripleIBPFun' i u w v := by
  dsimp only [tripleIBPFun']; rw [ibpTerm_comm i u v w]; ring
private theorem tripleIBPFun'_abs_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ C > 0, ∀ (i : Fin d) (u v w : W1p volume Ω 2),
      |tripleIBPFun' i u v w| ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := ibpTerm_int_and_le hΩ hd1 hd3
  refine ⟨3 * C₀, by positivity, fun i u v w ↦ ?_⟩
  have h1 := (hbd i u v w).2
  have h2 : |ibpTerm i v u w| ≤ C₀ * ‖u‖ * ‖v‖ * ‖w‖ := ((hbd i v u w).2).trans_eq (by ring)
  have h3 : |ibpTerm i w u v| ≤ C₀ * ‖u‖ * ‖v‖ * ‖w‖ := ((hbd i w u v).2).trans_eq (by ring)
  dsimp only [tripleIBPFun']
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))
private theorem tripleIBPFun'_sub
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (i : Fin d) (u v w₁ w₂ : W1p volume Ω 2) :
    tripleIBPFun' i u v (w₁ - w₂) = tripleIBPFun' i u v w₁ - tripleIBPFun' i u v w₂ := by
  dsimp only [tripleIBPFun']
  rw [ibpTerm_sub_right hΩ hd1 hd3, ibpTerm_sub_right hΩ hd1 hd3, ibpTerm_sub_first hΩ hd1 hd3]
  ring
private theorem tripleIBPFun'_ofTestFunctionₗ (i : Fin d) (a : W1p volume Ω 2) (ψ η : 𝓓(Ω, ℝ)) :
    tripleIBPFun' i a (W1p.ofTestFunctionₗ volume Ω 2 ψ)
      (W1p.ofTestFunctionₗ volume Ω 2 η) = 0 := by
  have h1 : ibpTerm i a (W1p.ofTestFunctionₗ volume Ω 2 ψ) (W1p.ofTestFunctionₗ volume Ω 2 η) =
      ∫ x in (Ω : Set _), w1pPartialDerivL i a x * (ψ : _ → ℝ) x * (η : _ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) η] with x hψ hη; rw [hψ, hη]
  have h2 (f g : 𝓓(Ω, ℝ)) :
      ibpTerm i (W1p.ofTestFunctionₗ volume Ω 2 f) a (W1p.ofTestFunctionₗ volume Ω 2 g) =
      ∫ x in (Ω : Set _), W1p.value a x *
        fderiv ℝ (f : _ → ℝ) x (EuclideanSpace.single i 1) * (g : _ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i f,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) g] with x hf hg; rw [hf, hg]; ring
  have h3 : (∫ x in (Ω : Set _), W1p.value a x *
      fderiv ℝ (η : _ → ℝ) x (EuclideanSpace.single i 1) * (ψ : _ → ℝ) x) =
      ∫ x in (Ω : Set _), W1p.value a x * (ψ : _ → ℝ) x *
        fderiv ℝ (η : _ → ℝ) x (EuclideanSpace.single i 1) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  dsimp only [tripleIBPFun']; rw [h1, h2 ψ η, h2 η ψ, h3]
  exact scalar_triple_ibp_test_local i a ψ η
private theorem scalar_triple_ibp_w1p_w1p0
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (i : Fin d) (a : W1p volume Ω 2) (b c : W1p0 volume Ω 2) :
    tripleIBPFun' i a (b : W1p volume Ω 2) (c : W1p volume Ω 2) = 0 := by
  obtain ⟨C, hC, habs⟩ := tripleIBPFun'_abs_le hΩ hd1 hd3
  have hzero_third : ∀ u v : W1p volume Ω 2, ∀ w ∈ w1p0Submodule volume Ω 2,
      (∀ ψ : 𝓓(Ω, ℝ), tripleIBPFun' i u v (W1p.ofTestFunctionₗ volume Ω 2 ψ) = 0) →
      tripleIBPFun' i u v w = 0 := by
    intro u v w hw htest
    have hw_mem : w ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
      rwa [← coe_w1p0Submodule]
    rw [Metric.mem_closure_iff] at hw_mem; by_contra hne
    set T := tripleIBPFun' i u v w; set K := C * ‖u‖ * ‖v‖ + 1
    have hK : 0 < K := by positivity
    obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := hw_mem (|T| / K) (div_pos (abs_pos.mpr hne) hK)
    have heq : T = tripleIBPFun' i u v (w - W1p.ofTestFunctionₗ volume Ω 2 ψ) := by
      dsimp only [T]; rw [tripleIBPFun'_sub hΩ hd1 hd3 i u v, htest ψ, sub_zero]
    have hlt : |T| < |T| := calc
      |T| = |tripleIBPFun' i u v (w - W1p.ofTestFunctionₗ volume Ω 2 ψ)| := congrArg abs heq
      _ ≤ C * ‖u‖ * ‖v‖ * ‖w - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ := habs i u v _
      _ ≤ K * ‖w - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < K * (|T| / K) := mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) hK
      _ = |T| := mul_div_cancel₀ _ hK.ne'
    exact hlt.false
  have hb0 : (b : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 b.2
  have hc0 : (c : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 c.2
  have hany1 (ψ : 𝓓(Ω, ℝ)) :
      tripleIBPFun' i a (W1p.ofTestFunctionₗ volume Ω 2 ψ) (c : W1p volume Ω 2) = 0 :=
    hzero_third a (W1p.ofTestFunctionₗ volume Ω 2 ψ) (c : W1p volume Ω 2) hc0
      (tripleIBPFun'_ofTestFunctionₗ i a ψ)
  rw [tripleIBPFun'_symm i a (b : W1p volume Ω 2) (c : W1p volume Ω 2)]
  exact hzero_third a (c : W1p volume Ω 2) (b : W1p volume Ω 2) hb0 fun ψ ↦
    (tripleIBPFun'_symm i a (c : W1p volume Ω 2)
      (W1p.ofTestFunctionₗ volume Ω 2 ψ)).trans (hany1 ψ)
private theorem scalar_triple_ibp_sum
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (i : Fin d) (a : W1p volume Ω 2) (b c : W1p0 volume Ω 2) :
    ibpTerm i a (b : W1p volume Ω 2) (c : W1p volume Ω 2) +
      ibpTerm i (b : W1p volume Ω 2) a (c : W1p volume Ω 2) +
      ibpTerm i (c : W1p volume Ω 2) a (b : W1p volume Ω 2) = 0 :=
  scalar_triple_ibp_w1p_w1p0 hΩ hd1 hd3 i a b c
private theorem sobolevConvectiveH1Form_incl_eq
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u : SobolevH1Vec Ω) (v w : SobolevH10Vec Ω) :
    sobolevConvectiveH1Form hΩ hd1 hd3 u
        (sobolevH10VecInclL (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) w) =
      ∑ i : Fin d, ∑ j : Fin d,
        ibpTerm i (v j : W1p volume Ω 2) (u i) (w j : W1p volume Ω 2) := by
  rw [sobolevConvectiveH1Form_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevH10VecInclL_apply, sobolevH10VecInclL_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
private theorem integral_div_mul_eq_sum_ibpTerm
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u : SobolevH1Vec Ω) (v w : SobolevH10Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u x *
        ∑ j : Fin d, W1p.value (v j : W1p volume Ω 2) x * W1p.value (w j : W1p volume Ω 2) x) =
      ∑ i : Fin d, ∑ j : Fin d,
        ibpTerm i (u i) (v j : W1p volume Ω 2) (w j : W1p volume Ω 2) := by
  obtain ⟨_, _, hint_le⟩ := ibpTerm_int_and_le hΩ hd1 hd3
  have hint (i j : Fin d) := (hint_le i (u i) (v j : W1p volume Ω 2) (w j : W1p volume Ω 2)).1
  have hdiv_ae : ∀ᵐ x ∂restrictMeas Ω,
      sobolevDivL u x = ∑ i : Fin d, w1pPartialDerivL i (u i) x := by
    rw [sobolevDivL_apply]
    exact lp_coeFn_finset_sum Finset.univ fun i ↦ w1pPartialDerivL i (u i)
  have hcongr : (∫ x in (Ω : Set _), sobolevDivL u x *
      ∑ j : Fin d, W1p.value (v j : W1p volume Ω 2) x * W1p.value (w j : W1p volume Ω 2) x) =
      ∫ x in (Ω : Set _), ∑ i : Fin d, ∑ j : Fin d,
        w1pPartialDerivL i (u i) x * W1p.value (v j : W1p volume Ω 2) x *
          W1p.value (w j : W1p volume Ω 2) x := by
    refine integral_congr_ae (hdiv_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.mul_sum, mul_assoc]
  rw [hcongr, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint i j
private theorem sum_sum_ibpTerm_add_eq_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u : SobolevH1Vec Ω) (v w : SobolevH10Vec Ω) :
    (∑ i : Fin d, ∑ j : Fin d, ibpTerm i (u i) (v j : W1p volume Ω 2) (w j : W1p volume Ω 2)) +
      (∑ i : Fin d, ∑ j : Fin d, ibpTerm i (v j : W1p volume Ω 2) (u i) (w j : W1p volume Ω 2)) +
      (∑ i : Fin d, ∑ j : Fin d, ibpTerm i (w j : W1p volume Ω 2) (u i) (v j : W1p volume Ω 2)) =
      0 := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    scalar_triple_ibp_sum hΩ hd1 hd3 i (u i) (v j) (w j)

/-- **Extended Green identity for `u ∈ H¹(Ω; ℝ^d)` and `v, w ∈ H¹₀(Ω; ℝ^d)`**:
`∫_Ω (div u)(v · w) + b(u, v, w) + b(u, w, v) = 0`. -/
theorem integral_div_mul_inner_add_convectiveH1_eq_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u : SobolevH1Vec Ω) (v w : SobolevH10Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u x *
        ∑ j : Fin d, W1p.value (v j : W1p volume Ω 2) x * W1p.value (w j : W1p volume Ω 2) x) +
      sobolevConvectiveH1Form hΩ hd1 hd3 u
          (sobolevH10VecInclL (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) w) +
      sobolevConvectiveH1Form hΩ hd1 hd3 u
          (sobolevH10VecInclL (Ω := Ω) w) (sobolevH10VecInclL (Ω := Ω) v) = 0 := by
  have h1 := integral_div_mul_eq_sum_ibpTerm hΩ hd1 hd3 u v w
  have h2 := sobolevConvectiveH1Form_incl_eq hΩ hd1 hd3 u v w
  have h3 := sobolevConvectiveH1Form_incl_eq hΩ hd1 hd3 u w v
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3).trans
    (sum_sum_ibpTerm_add_eq_zero hΩ hd1 hd3 u v w)
end ExtendedIBP
end ConvectiveL2AndH1

/-! ### Section 2: Interpolation, Trilinear Bounds, and `H²` Quadratic Bounds -/

section ProductAndTemamBounds
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Interpolation convective bound (sharp `∇v` norm version)**:
`‖(u · ∇) v‖_{L²} ≤ C * ‖u‖_{H¹} * √‖∇v‖_{L²} * √‖v‖_{H²}`. -/
theorem exists_norm_sobolevConvectiveL2_H1_H2_interp (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevH1Vec Ω) (v : SobolevHkVec Ω 2),
      ‖sobolevConvectiveL2 u (sobolevH2ToH1L v)‖ ≤
        C * ‖u‖ * Real.sqrt ‖sobolevGradL (sobolevH2ToH1L v)‖ * Real.sqrt ‖v‖ := by
  have := holderTriple_3_6_2
  obtain ⟨C6, hC6, hL6⟩ := exists_w1p_L6_bound (Ω := Ω) hd1 hd3 hΩ
  obtain ⟨C3, hC3, hG3⟩ := exists_sobolevH2_grad_L3_interp (Ω := Ω) hd1 hd3 hΩ
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨(d : ℝ) ^ 2 * C6 * C3,
    mul_pos (mul_pos (sq_pos_of_pos hdpos) hC6) hC3, fun u v ↦ ?_⟩
  have hu6 (i : Fin d) : MemLp (W1p.value (u i) : _ → ℝ) 6 (restrictMeas Ω) ∧
      (eLpNorm (W1p.value (u i) : _ → ℝ) 6 (restrictMeas Ω)).toReal ≤ C6 * ‖u‖ :=
    ⟨(hL6 (u i)).1,
      (hL6 (u i)).2.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) hC6.le)⟩
  exact ((memLp_and_norm_convectiveL2_of_holder 6 3 (mul_nonneg hC6.le (norm_nonneg u)) hu6
    (hG3 v)).2).trans_eq (by ring)

/-- **Trilinear interpolation convective bound**:
`|⟪(u · ∇) v, w⟫_{L²}| ≤ C * ‖u‖_{H¹} * √‖v‖_{H¹} * √‖v‖_{H²} * ‖w‖_{L²}`. -/
theorem exists_abs_inner_sobolevConvectiveL2_H1_H2_interp (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevH1Vec Ω) (v : SobolevHkVec Ω 2)
      (w : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      |⟪sobolevConvectiveL2 u (sobolevH2ToH1L v), w⟫_ℝ| ≤
        C * ‖u‖ * Real.sqrt ‖sobolevH2ToH1L v‖ * Real.sqrt ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_sobolevConvectiveL2_H1_H2_interp (Ω := Ω) hd1 hd3 hΩ
  refine ⟨C, hC, fun u v w ↦ ?_⟩
  have hcs := abs_real_inner_le_norm (sobolevConvectiveL2 u (sobolevH2ToH1L v)) w
  have hg_le := norm_sobolevGradL_le_norm (sobolevH2ToH1L v)
  have h2 : C * ‖u‖ * Real.sqrt ‖sobolevGradL (sobolevH2ToH1L v)‖ * Real.sqrt ‖v‖ ≤
      C * ‖u‖ * Real.sqrt ‖sobolevH2ToH1L v‖ * Real.sqrt ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_le)
      (mul_nonneg hC.le (norm_nonneg u))) (Real.sqrt_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_right ((hbd u v).trans h2) (norm_nonneg w))

/-- **Convective trilinear bound (`H¹ × H¹ × H¹`)**:
`|b(u, v, w)| ≤ C * ‖u‖_{H¹} * ‖∇v‖_{L²} * ‖w‖_{H¹}`. -/
theorem exists_abs_sobolevConvectiveH1Form_le_H1_H1_H1 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u v w : SobolevH1Vec Ω,
      |sobolevConvectiveH1Form hΩ hd1 hd3 u v w| ≤
        C * ‖u‖ * ‖sobolevGradL v‖ * ‖w‖ := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  obtain ⟨C3, hC3, hL3⟩ := exists_w1p_L3_bound (Ω := Ω) hd1 (by omega) hΩ
  obtain ⟨C6, hC6, hL6⟩ := exists_w1p_L6_bound (Ω := Ω) hd1 hd3 hΩ
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨(d : ℝ) ^ 2 * C3 * C6,
    mul_pos (mul_pos (sq_pos_of_pos hdpos) hC3) hC6, fun u v w ↦ ?_⟩
  rw [sobolevConvectiveH1Form_apply]
  have hsum := abs_sum_sum_le
    (fun i j : Fin d ↦ ∫ x in (Ω : Set _),
      W1p.value (u i) x * w1pPartialDerivL i (v j) x * W1p.value (w j) x)
    (C3 * C6 * ‖u‖ * ‖sobolevGradL v‖ * ‖w‖) fun i j ↦ by
    have hhold := (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
      (hL3 (u i)).1 (Lp.memLp (w1pPartialDerivL i (v j))) (hL6 (w j)).1).2
    have hu3 := (hL3 (u i)).2.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) hC3.le)
    have hv2 : (eLpNorm (w1pPartialDerivL i (v j) : _ → ℝ) 2 (restrictMeas Ω)).toReal ≤
        ‖sobolevGradL v‖ := by rw [← Lp.norm_def]; exact norm_w1pPartialDerivL_le_grad v i j
    have hw6 := (hL6 (w j)).2.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) hC6.le)
    exact hhold.trans ((mul_le_mul (mul_le_mul hu3 hv2 ENNReal.toReal_nonneg
      (mul_nonneg hC3.le (norm_nonneg u))) hw6 ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hC3.le (norm_nonneg u)) (norm_nonneg _))).trans_eq (by ring))
  rw [Fintype.card_fin] at hsum; exact hsum.trans_eq (by ring)

/-- **Convective `H² × H¹ → L²` norm bound**:
`‖(u · ∇) v‖_{L²(Ω)} ≤ C * ‖u‖_{H²(Ω)} * ‖∇v‖_{L²(Ω)}`. -/
theorem exists_norm_sobolevConvectiveL2_H2_H1 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevHkVec Ω 2) (v : SobolevH1Vec Ω),
      ‖sobolevConvectiveL2 (sobolevH2ToH1L u) v‖ ≤ C * ‖u‖ * ‖sobolevGradL v‖ := by
  have := holderTriple_top_2_2
  obtain ⟨CInf, hCInf, hInf⟩ := exists_sobolevH2Vec_Linfty_bound (Ω := Ω) hd1 (by omega) hΩ
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨(d : ℝ) ^ 2 * CInf, mul_pos (sq_pos_of_pos hdpos) hCInf, fun u v ↦ ?_⟩
  have hv2 (i j : Fin d) : MemLp (w1pPartialDerivL i (v j) : _ → ℝ) 2 (restrictMeas Ω) ∧
      (eLpNorm (w1pPartialDerivL i (v j) : _ → ℝ) 2 (restrictMeas Ω)).toReal ≤
        ‖sobolevGradL v‖ :=
    ⟨Lp.memLp _, by rw [← Lp.norm_def]; exact norm_w1pPartialDerivL_le_grad v i j⟩
  exact ((memLp_and_norm_convectiveL2_of_holder ⊤ 2 (mul_nonneg hCInf.le (norm_nonneg u))
    (hInf u).1 hv2).2).trans_eq (by ring)

/-- **Convective trilinear bound (`H² × H¹ × L²`)**:
`|⟪(u · ∇) v, w⟫_{L²}| ≤ C * ‖u‖_{H²} * ‖v‖_{H¹} * ‖w‖_{L²}`. -/
theorem exists_abs_inner_sobolevConvectiveL2_H2_H1_L2 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevHkVec Ω 2) (v : SobolevH1Vec Ω)
      (w : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      |⟪sobolevConvectiveL2 (sobolevH2ToH1L u) v, w⟫_ℝ| ≤
        C * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_sobolevConvectiveL2_H2_H1 (Ω := Ω) hd1 hd3 hΩ
  refine ⟨C, hC, fun u v w ↦ ?_⟩
  have h1 := (hbd u v).trans (mul_le_mul_of_nonneg_left (norm_sobolevGradL_le_norm v)
    (mul_nonneg hC.le (norm_nonneg u)))
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg w))

/-- **IBP-extended `L²` bilinear convective bound (`H² × L² × H¹`)**:
`|-⟪(u · ∇) w, v⟫_{L²} - ∫_Ω (div u)(v · w)| ≤ C * ‖u‖_{H²} * ‖v‖_{L²} * ‖w‖_{H¹}`. -/
theorem exists_abs_sobolevConvectiveL2_ibp_le_H2_L2_H1 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevHkVec Ω 2)
      (v : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (w : SobolevH1Vec Ω),
      |-⟪sobolevConvectiveL2 (sobolevH2ToH1L u) w, v⟫_ℝ -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL (sobolevH2ToH1L u) x *
          ∑ j : Fin d, v x j * W1p.value (w j) x| ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  obtain ⟨C1, hC1, hbd3⟩ := exists_abs_inner_sobolevConvectiveL2_H2_H1_L2 (Ω := Ω) hd1 hd3 hΩ
  obtain ⟨Cdiv, hCdiv, hdiv3⟩ := exists_sobolevH2_div_L3_bound (Ω := Ω) hd1 (by omega) hΩ
  obtain ⟨C6, hC6, hL6⟩ := exists_w1p_L6_bound (Ω := Ω) hd1 hd3 hΩ
  refine ⟨C1 + (d : ℝ) * Cdiv * C6, by positivity, fun u v w ↦ ?_⟩
  have h1 : |-⟪sobolevConvectiveL2 (sobolevH2ToH1L u) w, v⟫_ℝ| ≤
      C1 * ‖u‖ * ‖v‖ * ‖w‖ := by rw [abs_neg]; exact (hbd3 u w v).trans_eq (by ring)
  have hvj (j : Fin d) := lp2_euclidean_coord_memLp_and_le v j
  have hterm (j : Fin d) := integrable_and_abs_integral_mul_mul_le_mid (s := 2)
    (hdiv3 u).1 (hvj j).1 (hL6 (w j)).1
  have h2 : |∫ x in (Ω : Set _), sobolevDivL (sobolevH2ToH1L u) x *
      ∑ j : Fin d, v x j * W1p.value (w j) x| ≤
      (d : ℝ) * Cdiv * C6 * ‖u‖ * ‖v‖ * ‖w‖ := by
    have hrew : (∫ x in (Ω : Set _),
        sobolevDivL (sobolevH2ToH1L u) x * ∑ j : Fin d, v x j * W1p.value (w j) x) =
        ∑ j : Fin d, ∫ x in (Ω : Set _),
          sobolevDivL (sobolevH2ToH1L u) x * v x j * W1p.value (w j) x := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ (hterm j).1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Finset.mul_sum, mul_assoc])
    rw [hrew]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ : Fin d ↦ Cdiv * C6 * ‖u‖ * ‖v‖ * ‖w‖)
        fun j _ ↦ ?_)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have hw6 := (hL6 (w j)).2.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) hC6.le)
    exact (hterm j).2.trans ((mul_le_mul (mul_le_mul (hdiv3 u).2 (hvj j).2 ENNReal.toReal_nonneg
      (mul_nonneg hCdiv.le (norm_nonneg u))) hw6 ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hCdiv.le (norm_nonneg u)) (norm_nonneg v))).trans_eq (by ring))
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private theorem integral_div_mul_sobolevH10_eq_lp (u : SobolevH1Vec Ω) (v w : SobolevH10Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u x *
        ∑ j : Fin d, W1p.value (v j : W1p volume Ω 2) x * W1p.value (w j : W1p volume Ω 2) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u x *
        ∑ j : Fin d, sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v) x j *
          W1p.value (sobolevH10VecInclL (Ω := Ω) w j) x := by
  refine integral_congr_ae ((sobolevH1VecValueLp_ae (sobolevH10VecInclL (Ω := Ω) v)).mono
    fun x hx ↦ ?_)
  dsimp only; rw [hx]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevH1VecValFun_apply, sobolevH10VecInclL_apply, sobolevH10VecInclL_apply]
private theorem add_add_eq_zero_congr {a a' b c c' : ℝ}
    (ha : a = a') (hc : c = c') (h : a + b + c = 0) : b = -c' - a' := by
  subst ha; subst hc; linarith
private theorem sobolevConvectiveH1Form_eq_neg_inner_sub_div
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u₁ : SobolevH1Vec Ω) (v w : SobolevH10Vec Ω)
    (hmem : MemLp (sobolevConvectiveFun u₁ (sobolevH10VecInclL (Ω := Ω) w)) 2 (restrictMeas Ω)) :
    sobolevConvectiveH1Form hΩ hd1 hd3 u₁
        (sobolevH10VecInclL (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) w) =
      -⟪sobolevConvectiveL2 u₁ (sobolevH10VecInclL (Ω := Ω) w),
          sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v)⟫_ℝ -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u₁ x *
          ∑ j : Fin d, sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v) x j *
            W1p.value (sobolevH10VecInclL (Ω := Ω) w j) x :=
  add_add_eq_zero_congr (integral_div_mul_sobolevH10_eq_lp u₁ v w)
    (inner_sobolevConvectiveL2_eq_sobolevConvectiveH1Form hΩ hd1 hd3 hmem
      (sobolevH10VecInclL (Ω := Ω) v)).symm
    (integral_div_mul_inner_add_convectiveH1_eq_zero hΩ hd1 hd3 u₁ v w)
private theorem abs_sobolevConvectiveH1Form_le_H2_L2_H1_of
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {C : ℝ} (u : SobolevHkVec Ω 2) (v w : SobolevH10Vec Ω)
    (hibp_bd : |-⟪sobolevConvectiveL2 (sobolevH2ToH1L (Ω := Ω) u)
          (sobolevH10VecInclL (Ω := Ω) w),
          sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v)⟫_ℝ -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          sobolevDivL (sobolevH2ToH1L (Ω := Ω) u) x *
            ∑ j : Fin d, sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v) x j *
              W1p.value (sobolevH10VecInclL (Ω := Ω) w j) x| ≤
      C * ‖u‖ * ‖sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v)‖ *
        ‖sobolevH10VecInclL (Ω := Ω) w‖) :
    |sobolevConvectiveH1Form hΩ hd1 hd3 (sobolevH2ToH1L (Ω := Ω) u)
        (sobolevH10VecInclL (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) w)| ≤
      C * ‖u‖ * ‖sobolevH10VecValueL (Ω := Ω) v‖ * ‖sobolevH10VecInclL (Ω := Ω) w‖ := by
  have hmem := (convective_integrable_L2_of_H2_H1 hd1 hd3 hΩ u (sobolevH10VecInclL (Ω := Ω) w)).1
  have hnorm_v : ‖sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v)‖ =
      ‖sobolevH10VecValueL (Ω := Ω) v‖ :=
    (norm_sobolevH1VecValueLp_eq (sobolevH10VecInclL (Ω := Ω) v)).trans
      (congrArg norm (PiLp.ext fun _ ↦ by simp))
  have heq := sobolevConvectiveH1Form_eq_neg_inner_sub_div hΩ hd1 hd3 (sobolevH2ToH1L (Ω := Ω) u)
    v w hmem
  exact (congrArg abs heq).trans_le (hibp_bd.trans_eq (by rw [hnorm_v]))

/-- **Trilinear `H² × L² × H¹` convective bound via integration by parts**:
for `u ∈ H²` and `v, w ∈ H¹₀`, `|b(u, v, w)| ≤ C * ‖u‖_{H²} * ‖v‖_{L²} * ‖w‖_{H¹}`. -/
theorem exists_abs_sobolevConvectiveH1Form_le_H2_L2_H1 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevHkVec Ω 2) (v w : SobolevH10Vec Ω),
      |sobolevConvectiveH1Form hΩ hd1 hd3 (sobolevH2ToH1L (Ω := Ω) u)
          (sobolevH10VecInclL (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) w)| ≤
        C * ‖u‖ * ‖sobolevH10VecValueL (Ω := Ω) v‖ * ‖sobolevH10VecInclL (Ω := Ω) w‖ := by
  have htmp := exists_abs_sobolevConvectiveL2_ibp_le_H2_L2_H1 (Ω := Ω) hd1 hd3 hΩ
  rcases htmp with ⟨C, hC, hibp_bd⟩
  exact ⟨C, hC, fun u v w ↦ abs_sobolevConvectiveH1Form_le_H2_L2_H1_of hΩ hd1 hd3 u v w
    (hibp_bd u _ _)⟩

private theorem sobolevConvectiveForm_eq_H1_of_eq
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {u₀ : SobolevH10Vec Ω} {u₁ : SobolevH1Vec Ω}
    (hu : sobolevH10VecInclL (Ω := Ω) u₀ = u₁) (v w : SobolevH10Vec Ω) :
    sobolevConvectiveForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3 u₀ v w =
      sobolevConvectiveH1Form hΩ hd1 hd3 u₁
        (sobolevH10VecInclL (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) w) := by
  subst u₁; exact (sobolevConvectiveH1Form_eq_sobolevConvectiveForm hΩ hd1 hd3 u₀ v w).symm
private theorem temamTrilinearForm_eq_convectiveH1Form
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u : SobolevHkVec Ω 2) (u₀ v w : SobolevH10Vec Ω)
    (hu : sobolevH10VecInclL (Ω := Ω) u₀ = sobolevH2ToH1L (Ω := Ω) u) :
    temamTrilinearForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3 u₀ v w =
      (1 / 2 : ℝ) * (sobolevConvectiveH1Form hΩ hd1 hd3 (sobolevH2ToH1L (Ω := Ω) u)
          (sobolevH10VecInclL (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) w) -
        sobolevConvectiveH1Form hΩ hd1 hd3 (sobolevH2ToH1L (Ω := Ω) u)
          (sobolevH10VecInclL (Ω := Ω) w) (sobolevH10VecInclL (Ω := Ω) v)) :=
  (temamTrilinearForm_apply (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3 u₀ v w).trans
    (congrArg₂ (fun x y ↦ (1 / 2 : ℝ) * (x - y))
      (sobolevConvectiveForm_eq_H1_of_eq hΩ hd1 hd3 hu v w)
      (sobolevConvectiveForm_eq_H1_of_eq hΩ hd1 hd3 hu w v))
private theorem abs_convectiveH1Form_swap_le_H2_L2_H1
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {C3 m : ℝ} {u₁ w₁ : SobolevH1Vec Ω} (v : SobolevH10Vec Ω)
    (hmem : MemLp (sobolevConvectiveFun u₁ w₁) 2 (restrictMeas Ω))
    (hbd : |⟪sobolevConvectiveL2 u₁ w₁, sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v)⟫_ℝ| ≤
      C3 * m * ‖w₁‖ * ‖sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v)‖) :
    |sobolevConvectiveH1Form hΩ hd1 hd3 u₁ w₁ (sobolevH10VecInclL (Ω := Ω) v)| ≤
      C3 * m * ‖sobolevH10VecValueL (Ω := Ω) v‖ * ‖w₁‖ := by
  have heq := (inner_sobolevConvectiveL2_eq_sobolevConvectiveH1Form hΩ hd1 hd3 hmem
    (sobolevH10VecInclL (Ω := Ω) v)).symm
  have hnorm_v : ‖sobolevH1VecValueLp (sobolevH10VecInclL (Ω := Ω) v)‖ =
      ‖sobolevH10VecValueL (Ω := Ω) v‖ :=
    (norm_sobolevH1VecValueLp_eq (sobolevH10VecInclL (Ω := Ω) v)).trans
      (congrArg norm (PiLp.ext fun _ ↦ by simp))
  exact (congrArg abs heq).trans_le (hbd.trans_eq (by rw [hnorm_v, mul_right_comm (C3 * m)]))
private theorem real_half_abs_sub_le {a b C2 C3 x y z : ℝ}
    (h1 : |a| ≤ C2 * x * y * z) (h2 : |b| ≤ C3 * x * y * z) :
    |(1 / 2 : ℝ) * (a - b)| ≤ ((1 / 2 : ℝ) * (C2 + C3)) * x * y * z := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub a b).trans (add_le_add h1 h2)) (by norm_num)).trans_eq
    (by ring)

/-- **Temam trilinear `H² × L² × H¹` bound** (`1 ≤ d ≤ 3`): when `u₀ ∈ H¹₀` lies in
`H²`, `|b*(u₀, v, w)| ≤ C * ‖u‖_{H²} * ‖v‖_{L²} * ‖w‖_{H¹}`. -/
theorem exists_abs_temamTrilinearForm_le_H2_L2_H1 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevHkVec Ω 2) (u₀ v w : SobolevH10Vec Ω),
      sobolevH10VecInclL (Ω := Ω) u₀ = sobolevH2ToH1L (Ω := Ω) u →
      |temamTrilinearForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3 u₀ v w| ≤
        C * ‖u‖ * ‖sobolevH10VecValueL (Ω := Ω) v‖ * ‖sobolevH10VecInclL (Ω := Ω) w‖ := by
  have htmp2 := exists_abs_sobolevConvectiveH1Form_le_H2_L2_H1 (Ω := Ω) hd1 hd3 hΩ
  rcases htmp2 with ⟨C2, hC2, hbd2⟩
  have htmp3 := exists_abs_inner_sobolevConvectiveL2_H2_H1_L2 (Ω := Ω) hd1 hd3 hΩ
  rcases htmp3 with ⟨C3, hC3, hbd3⟩
  refine ⟨(1 / 2 : ℝ) * (C2 + C3), by positivity, fun u u₀ v w hu ↦ ?_⟩
  rw [temamTrilinearForm_eq_convectiveH1Form hΩ hd1 hd3 u u₀ v w hu]
  have hmem := (convective_integrable_L2_of_H2_H1 hd1 hd3 hΩ u (sobolevH10VecInclL (Ω := Ω) w)).1
  exact real_half_abs_sub_le (hbd2 u v w)
    (abs_convectiveH1Form_swap_le_H2_L2_H1 hΩ hd1 hd3 v hmem (hbd3 u _ _))

/-- **Convective `H¹ × H² → L²` norm bound**:
`‖(u · ∇) v‖_{L²(Ω)} ≤ C * ‖u‖_{H¹(Ω)} * ‖v‖_{H²(Ω)}`. -/
theorem exists_norm_sobolevConvectiveL2_H1_H2 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevH1Vec Ω) (v : SobolevHkVec Ω 2),
      ‖sobolevConvectiveL2 u (sobolevH2ToH1L v)‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_sobolevConvectiveL2_H1_H2_interp (Ω := Ω) hd1 hd3 hΩ
  refine ⟨C, hC, fun u v ↦ (hbd u v).trans ?_⟩
  have hg_le := (norm_sobolevGradL_le_norm _).trans (norm_sobolevH2ToH1L_le v)
  calc C * ‖u‖ * Real.sqrt ‖sobolevGradL (sobolevH2ToH1L v)‖ * Real.sqrt ‖v‖
      ≤ C * ‖u‖ * Real.sqrt ‖v‖ * Real.sqrt ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_le)
          (mul_nonneg hC.le (norm_nonneg u))) (Real.sqrt_nonneg _)
    _ = C * ‖u‖ * (Real.sqrt ‖v‖ * Real.sqrt ‖v‖) := by ring
    _ = C * ‖u‖ * ‖v‖ := by rw [Real.mul_self_sqrt (norm_nonneg v)]

/-- **Convective `H¹ × H² × L²` inner-product bound**:
`|⟪(u · ∇) v, w⟫_{L²}| ≤ C * ‖u‖_{H¹} * ‖v‖_{H²} * ‖w‖_{L²}`. -/
theorem exists_abs_inner_sobolevConvectiveL2_H1_H2_L2 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : SobolevH1Vec Ω) (v : SobolevHkVec Ω 2)
      (w : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      |⟪sobolevConvectiveL2 u (sobolevH2ToH1L v), w⟫_ℝ| ≤
        C * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_sobolevConvectiveL2_H1_H2 (Ω := Ω) hd1 hd3 hΩ
  refine ⟨C, hC, fun u v w ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd u v) (norm_nonneg w))⟩

/-- The `L² × H² × H¹` convective integral pairing `∫_Ω (u · ∇) v · w`. -/
def sobolevConvectiveL2Pairing
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : SobolevHkVec Ω 2) (w : SobolevH1Vec Ω) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    u x i * w1pPartialDerivL i (sobolevH2ToH1L v j) x * W1p.value (w j) x
/-- Definitional unfolding of `sobolevConvectiveL2Pairing`. -/
theorem sobolevConvectiveL2Pairing_def
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : SobolevHkVec Ω 2) (w : SobolevH1Vec Ω) :
    sobolevConvectiveL2Pairing u v w =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u x i * w1pPartialDerivL i (sobolevH2ToH1L v j) x * W1p.value (w j) x := by rfl
/-- When `u = sobolevH1VecValueLp u₁`, `sobolevConvectiveL2Pairing` agrees with
`sobolevConvectiveH1Form`. -/
theorem sobolevConvectiveL2Pairing_eq_sobolevConvectiveH1Form
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u : SobolevH1Vec Ω) (v : SobolevHkVec Ω 2)
    (w : SobolevH1Vec Ω) :
    sobolevConvectiveL2Pairing (sobolevH1VecValueLp u) v w =
      sobolevConvectiveH1Form hΩ hd1 hd3 u (sobolevH2ToH1L v) w := by
  rw [sobolevConvectiveL2Pairing_def, sobolevConvectiveH1Form_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [sobolevH1VecValueLp_ae u] with x hx; rw [hx, sobolevH1VecValFun_apply]

/-- **Trilinear `L² × H² × H¹` convective pairing bound**:
`|∫_Ω (u · ∇) v · w| ≤ C * ‖u‖_{L²} * ‖v‖_{H²} * ‖w‖_{H¹}`. -/
theorem exists_abs_sobolevConvectiveL2Pairing_le_L2_H2_H1 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (v : SobolevHkVec Ω 2) (w : SobolevH1Vec Ω),
      |sobolevConvectiveL2Pairing u v w| ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  obtain ⟨C3, hC3, hG3⟩ := exists_sobolevH2_grad_L3_interp (Ω := Ω) hd1 hd3 hΩ
  obtain ⟨C6, hC6, hL6⟩ := exists_w1p_L6_bound (Ω := Ω) hd1 hd3 hΩ
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨(d : ℝ) ^ 2 * C3 * C6,
    mul_pos (mul_pos (sq_pos_of_pos hdpos) hC3) hC6, fun u v w ↦ ?_⟩
  rw [sobolevConvectiveL2Pairing_def]
  have hui (i : Fin d) := lp2_euclidean_coord_memLp_and_le u i
  have hsum := abs_sum_sum_le (fun i j : Fin d ↦ ∫ x in (Ω : Set _),
      u x i * w1pPartialDerivL i (sobolevH2ToH1L v j) x * W1p.value (w j) x)
    (C3 * C6 * ‖u‖ * ‖v‖ * ‖w‖) fun i j ↦ by
    have hhold := (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
      (hG3 v i j).1 (hui i).1 (hL6 (w j)).1).2
    have hcongr : (∫ x in (Ω : Set _),
        u x i * w1pPartialDerivL i (sobolevH2ToH1L v j) x * W1p.value (w j) x) =
        ∫ x in (Ω : Set _), w1pPartialDerivL i (sobolevH2ToH1L v j) x * u x i * W1p.value (w j) x :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hcongr]
    have hv3 : (eLpNorm (w1pPartialDerivL i (sobolevH2ToH1L v j) : _ → ℝ) 3
        (restrictMeas Ω)).toReal ≤ C3 * ‖v‖ := by
      have hg_le := (norm_sobolevGradL_le_norm _).trans (norm_sobolevH2ToH1L_le v)
      calc _ ≤ C3 * Real.sqrt ‖sobolevGradL (sobolevH2ToH1L v)‖ * Real.sqrt ‖v‖ :=
            (hG3 v i j).2
        _ ≤ C3 * Real.sqrt ‖v‖ * Real.sqrt ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_le) hC3.le)
              (Real.sqrt_nonneg _)
        _ = C3 * (Real.sqrt ‖v‖ * Real.sqrt ‖v‖) := by ring
        _ = C3 * ‖v‖ := by rw [Real.mul_self_sqrt (norm_nonneg v)]
    have hw6 := (hL6 (w j)).2.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) hC6.le)
    exact hhold.trans ((mul_le_mul (mul_le_mul hv3 (hui i).2 ENNReal.toReal_nonneg
      (mul_nonneg hC3.le (norm_nonneg v))) hw6 ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hC3.le (norm_nonneg v)) (norm_nonneg u))).trans_eq (by ring))
  rw [Fintype.card_fin] at hsum; exact hsum.trans_eq (by ring)

private theorem real_sq_convective_self {a C c0 n g m : ℝ} (hC : 0 ≤ C) (hc0 : 0 < c0)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (ha : 0 ≤ a) (hn : c0 * n ≤ g)
    (h : a ≤ C * n * Real.sqrt g * Real.sqrt m) : a ^ 2 ≤ (C / c0) ^ 2 * g ^ 3 * m := by
  have hn' : C * n ≤ (C / c0) * g := by
    have : n ≤ g / c0 := (le_div_iff₀ hc0).2 (by linarith)
    exact (mul_le_mul_of_nonneg_left this hC).trans_eq (by ring)
  have h1 : a ≤ (C / c0) * g * Real.sqrt g * Real.sqrt m :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ ha h1 2).trans_eq ?_
  calc ((C / c0) * g * Real.sqrt g * Real.sqrt m) ^ 2
      = (C / c0) ^ 2 * (g ^ 2 * (Real.sqrt g) ^ 2) * (Real.sqrt m) ^ 2 := by ring
    _ = (C / c0) ^ 2 * g ^ 3 * m := by rw [Real.sq_sqrt hg, Real.sq_sqrt hm]; ring

private theorem norm_sobolevGradL_sobolevH10VecInclL (u₀ : SobolevH10Vec Ω) :
    ‖sobolevGradL (sobolevH10VecInclL (Ω := Ω) u₀)‖ = ‖sobolevH10VecGradL (Ω := Ω) u₀‖ := by
  rw [← ContinuousLinearMap.comp_apply, ← sobolevH10VecGradL_def]

private theorem real_sq_convective_self_of_eq {a C c0 n n' g g' m : ℝ}
    (hn_eq : n' = n) (hg_eq : g' = g) (hC : 0 ≤ C) (hc0 : 0 < c0)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (ha : 0 ≤ a) (hn : c0 * n ≤ g)
    (h : a ≤ C * n' * Real.sqrt g' * Real.sqrt m) : a ^ 2 ≤ (C / c0) ^ 2 * g ^ 3 * m := by
  subst hn_eq; subst hg_eq; exact real_sq_convective_self hC hc0 hg hm ha hn h

private theorem norm_sq_convective_self_H2_of {C c0 m : ℝ} (hC : 0 < C) (hc0 : 0 < c0)
    (hm : 0 ≤ m) {u₀ : SobolevH10Vec Ω} {u₂H1 : SobolevH1Vec Ω}
    (hu : sobolevH10VecInclL (Ω := Ω) u₀ = u₂H1)
    (h0 : ‖sobolevConvectiveL2 u₂H1 u₂H1‖ ≤
      C * ‖u₂H1‖ * Real.sqrt ‖sobolevGradL u₂H1‖ * Real.sqrt m)
    (hp : c0 * ‖u₀‖ ≤ ‖sobolevH10VecGradL (Ω := Ω) u₀‖) :
    ‖sobolevConvectiveL2 (sobolevH10VecInclL (Ω := Ω) u₀)
        (sobolevH10VecInclL (Ω := Ω) u₀)‖ ^ 2 ≤
      (C / c0) ^ 2 * ‖sobolevH10VecGradL (Ω := Ω) u₀‖ ^ 3 * m := by
  subst u₂H1
  exact real_sq_convective_self_of_eq (norm_sobolevH10VecInclL u₀)
    (norm_sobolevGradL_sobolevH10VecInclL u₀) hC.le hc0 (norm_nonneg _) hm (norm_nonneg _) hp h0

/-- **Self-convective quadratic `H²` bound**:
for `u₀ ∈ H¹₀` lying in `H²`, `‖(u₀ · ∇) u₀‖_{L²}² ≤ C * ‖∇u₀‖_{L²}³ * ‖u₂‖_{H²}`. -/
theorem exists_norm_sq_convective_self_H2 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (u₀ : SobolevH10Vec Ω) (u₂ : SobolevHkVec Ω 2),
      sobolevH10VecInclL (Ω := Ω) u₀ = sobolevH2ToH1L (Ω := Ω) u₂ →
      ‖sobolevConvectiveL2 (sobolevH10VecInclL (Ω := Ω) u₀)
          (sobolevH10VecInclL (Ω := Ω) u₀)‖ ^ 2 ≤
        C * ‖sobolevH10VecGradL (Ω := Ω) u₀‖ ^ 3 * ‖u₂‖ := by
  have htmp1 := exists_norm_sobolevConvectiveL2_H1_H2_interp (Ω := Ω) hd1 hd3 hΩ
  rcases htmp1 with ⟨C, hC, hbd⟩
  have htmp2 :=
    exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) (isBoundedLipschitzDomain_iff.mp hΩ).1
  rcases htmp2 with ⟨c0, hc0, hpoin⟩
  exact ⟨(C / c0) ^ 2, sq_pos_of_pos (div_pos hC hc0), fun u₀ u₂ hu ↦
    norm_sq_convective_self_H2_of hC hc0 (norm_nonneg u₂) hu (hbd _ u₂)
      ((hpoin u₀).trans_eq (formNorm_velocityGradForm_eq u₀))⟩

private theorem real_young_sq {C ε g m : ℝ} (hε : 0 < ε) :
    C * g ^ 3 * m ≤ (C ^ 2 / (4 * ε)) * g ^ 6 + ε * m ^ 2 := by
  have h2 := two_mul_le_add_sq (C / (2 * Real.sqrt ε) * g ^ 3) (Real.sqrt ε * m)
  rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hε.le,
    show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul] at h2
  have hl : 2 * (C / (2 * Real.sqrt ε) * g ^ 3) * (Real.sqrt ε * m) = C * g ^ 3 * m := by
    field_simp [(Real.sqrt_pos.mpr hε).ne']
  linarith

/-- **Young-weighted self-convective `H²` bound**:
`‖(u₀ · ∇) u₀‖_{L²}² ≤ C_ε * ‖∇u₀‖_{L²}⁶ + ε * ‖u₂‖_{H²}²`. -/
theorem exists_norm_sq_convective_self_young (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Cε > 0, ∀ (u₀ : SobolevH10Vec Ω) (u₂ : SobolevHkVec Ω 2),
      sobolevH10VecInclL (Ω := Ω) u₀ = sobolevH2ToH1L (Ω := Ω) u₂ →
      ‖sobolevConvectiveL2 (sobolevH10VecInclL (Ω := Ω) u₀)
          (sobolevH10VecInclL (Ω := Ω) u₀)‖ ^ 2 ≤
        Cε * ‖sobolevH10VecGradL (Ω := Ω) u₀‖ ^ 6 + ε * ‖u₂‖ ^ 2 := by
  have htmp := exists_norm_sq_convective_self_H2 (Ω := Ω) hd1 hd3 hΩ
  rcases htmp with ⟨C, hC, hbd⟩
  exact ⟨C ^ 2 / (4 * ε), div_pos (sq_pos_of_pos hC) (by positivity), fun u₀ u₂ hu ↦
    (hbd u₀ u₂ hu).trans (real_young_sq hε)⟩

private theorem real_sq_convective_diff {s a b C1 C2 c0 n ge u v : ℝ}
    (hC1 : 0 ≤ C1) (hc0 : 0 < c0) (hu : 0 ≤ u) (hv : 0 ≤ v) (hge : 0 ≤ ge) (hs : 0 ≤ s)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (htri : s ≤ a + b) (hn : c0 * n ≤ ge)
    (ha : a ≤ C1 * n * u) (hb : b ≤ C2 * v * ge) :
    s ^ 2 ≤ (2 * (max (C1 / c0) C2) ^ 2) * ge ^ 2 * (u ^ 2 + v ^ 2) := by
  set K := max (C1 / c0) C2
  have ha' : a ≤ K * ge * u := by
    have hn' : C1 * n ≤ (C1 / c0) * ge := by
      have : n ≤ ge / c0 := (le_div_iff₀ hc0).2 (by linarith)
      exact (mul_le_mul_of_nonneg_left this hC1).trans_eq (by ring)
    exact ha.trans (mul_le_mul_of_nonneg_right
      (hn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hge)) hu)
  have hb' : b ≤ K * ge * v :=
    hb.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hv) hge).trans_eq (by ring))
  have ha2 := pow_le_pow_left₀ ha0 ha' 2
  have hb2 := pow_le_pow_left₀ hb0 hb' 2
  calc s ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hs htri 2
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by linarith [sq_nonneg (a - b)]
    _ ≤ 2 * ((K * ge * u) ^ 2 + (K * ge * v) ^ 2) := by linarith
    _ = (2 * K ^ 2) * ge ^ 2 * (u ^ 2 + v ^ 2) := by ring

private theorem norm_sq_convective_diff_H2_of {C1 C2 c0 : ℝ}
    (hC1 : 0 < C1) (hc0 : 0 < c0)
    (hbd1 : ∀ (u : SobolevH1Vec Ω) (v : SobolevHkVec Ω 2),
      ‖sobolevConvectiveL2 u (sobolevH2ToH1L (Ω := Ω) v)‖ ≤ C1 * ‖u‖ * ‖v‖)
    (hbd2 : ∀ (u : SobolevHkVec Ω 2) (v : SobolevH1Vec Ω),
      ‖sobolevConvectiveL2 (sobolevH2ToH1L (Ω := Ω) u) v‖ ≤ C2 * ‖u‖ * ‖sobolevGradL v‖)
    (hpoin : ∀ e : SobolevH10Vec Ω, c0 * ‖e‖ ≤ formNorm (velocityGradForm Ω) e)
    (e : SobolevH10Vec Ω) (u v : SobolevHkVec Ω 2) :
    ‖sobolevConvectiveL2 (sobolevH10VecInclL (Ω := Ω) e) (sobolevH2ToH1L (Ω := Ω) u) +
        sobolevConvectiveL2 (sobolevH2ToH1L (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) e)‖ ^ 2 ≤
      (2 * (max (C1 / c0) C2) ^ 2) * ‖sobolevH10VecGradL (Ω := Ω) e‖ ^ 2 *
        (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have ha := hbd1 (sobolevH10VecInclL (Ω := Ω) e) u
  rw [norm_sobolevH10VecInclL] at ha
  have hb := hbd2 v (sobolevH10VecInclL (Ω := Ω) e)
  rw [← ContinuousLinearMap.comp_apply, ← sobolevH10VecGradL_def] at hb
  exact real_sq_convective_diff hC1.le hc0 (norm_nonneg u) (norm_nonneg v) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _)
    ((hpoin e).trans_eq (formNorm_velocityGradForm_eq e)) ha hb

/-- **Difference convective `H²` product bound (`‖(e · ∇) u + (v · ∇) e‖_{L²}²`)**:
`‖(e · ∇) u + (v · ∇) e‖_{L²}² ≤ C * ‖∇e‖_{L²}² * (‖u‖_{H²}² + ‖v‖_{H²}²)`. -/
theorem exists_norm_sq_convective_diff_H2 (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ (e : SobolevH10Vec Ω) (u v : SobolevHkVec Ω 2),
      ‖sobolevConvectiveL2 (sobolevH10VecInclL (Ω := Ω) e) (sobolevH2ToH1L (Ω := Ω) u) +
          sobolevConvectiveL2 (sobolevH2ToH1L (Ω := Ω) v) (sobolevH10VecInclL (Ω := Ω) e)‖ ^ 2 ≤
        C * ‖sobolevH10VecGradL (Ω := Ω) e‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have htmp1 := exists_norm_sobolevConvectiveL2_H1_H2 (Ω := Ω) hd1 hd3 hΩ
  rcases htmp1 with ⟨C1, hC1, hbd1⟩
  have htmp2 := exists_norm_sobolevConvectiveL2_H2_H1 (Ω := Ω) hd1 hd3 hΩ
  rcases htmp2 with ⟨C2, hC2, hbd2⟩
  have htmp3 :=
    exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) (isBoundedLipschitzDomain_iff.mp hΩ).1
  rcases htmp3 with ⟨c0, hc0, hpoin⟩
  have hK : 0 < max (C1 / c0) C2 := lt_of_lt_of_le hC2 (le_max_right _ _)
  exact ⟨2 * (max (C1 / c0) C2) ^ 2, mul_pos zero_lt_two (sq_pos_of_pos hK), fun e u v ↦
    norm_sq_convective_diff_H2_of hC1 hc0 hbd1 hbd2 hpoin e u v⟩
end ProductAndTemamBounds

/-! ### Section 3: Positive and Negative `[Nontrivial]` Convective Witnesses on the Unit Ball -/

section UnitBallConvectiveWitnesses
private theorem eq_zero_on_opens_of_ae_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hae : ∀ᵐ x ∂restrictMeas Ω, f x = 0) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : f x = 0 := by
  by_contra hne
  let U := (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ {y | f y ≠ 0}
  have hopen : IsOpen U := Ω.isOpen.inter (isOpen_ne.preimage hf)
  have hpos : 0 < restrictMeas Ω U := by
    rw [Measure.restrict_apply hopen.measurableSet, inter_eq_left.mpr inter_subset_left]
    exact hopen.measure_pos volume ⟨x, hx, hne⟩
  exact hpos.ne' (measure_mono_null (fun _ hy ↦ hy.2) hae)
private def piLpSingle0 {d : ℕ} {Y : Type*} [Zero Y] (i₀ : Fin d) (y : Y) :
    PiLp 2 (fun _ : Fin d ↦ Y) := WithLp.toLp 2 (fun i ↦ if i = i₀ then y else 0)
private theorem piLpSingle0_eq {d : ℕ} {Y : Type*} [Zero Y] (i₀ : Fin d) (y : Y) :
    piLpSingle0 i₀ y i₀ = y := by simp [piLpSingle0]
private theorem piLpSingle0_ne {d : ℕ} {Y : Type*} [Zero Y] {i i₀ : Fin d}
    (hi : i ≠ i₀) (y : Y) : piLpSingle0 i₀ y i = 0 := by simp [piLpSingle0, hi]

private theorem convectiveFun_piLpSingle0_ae {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i₀ : Fin d) (φ : 𝓓(Ω, ℝ))
    (u1 : SobolevH1Vec Ω) (hu_i0 : u1 i₀ = W1p.ofTestFunctionₗ volume Ω 2 φ)
    (hu_ne0 : ∀ i : Fin d, i ≠ i₀ → u1 i = 0)
    (hae0 : ∀ᵐ x ∂restrictMeas Ω, sobolevConvectiveFun u1 u1 x i₀ = 0) :
    ∀ᵐ x ∂restrictMeas Ω,
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
  have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  refine (hae0.and ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).and
    ((w1pPartialDerivL_ofTestFunctionₗ_ae i₀ φ).and
      (Lp.coeFn_zero ℝ 2 (restrictMeas Ω))))).mono fun x ⟨hx0, hval, hpd, hz0⟩ ↦ ?_
  rw [sobolevConvectiveFun_apply, sobolevConvectiveComp_apply, Finset.sum_eq_single i₀] at hx0
  · rwa [hu_i0, hval, hpd] at hx0
  · intro i _ hi; rw [hu_ne0 i hi, hv0, hz0, Pi.zero_apply, zero_mul]
  · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))

private theorem bump_mul_fderiv_not_all_zero {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i₀ : Fin d) (φ : 𝓓(Ω, ℝ))
    (hφ0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) 0 = 1)
    (hae_prod : ∀ᵐ x ∂restrictMeas Ω, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i₀ (1 : ℝ)) = 0) :
    False := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x e₀) :=
    φ.contDiff.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hzero_all (x : EuclideanSpace ℝ (Fin d)) :
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x e₀ = 0 := by
    by_cases hx : x ∈ (Ω : Set _)
    · exact eq_zero_on_opens_of_ae_zero hcont hae_prod hx
    · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem), zero_mul]
  let f : ℝ → ℝ := fun t ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) (t • e₀)) ^ 2
  have hf_deriv (t : ℝ) : HasDerivAt f
      (2 * ((φ : _ → ℝ) (t • e₀) * fderiv ℝ (φ : _ → ℝ) (t • e₀) e₀)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (φ : _ → ℝ) (s • e₀))
        (fderiv ℝ (φ : _ → ℝ) (t • e₀) e₀) t :=
      (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const e₀)
    have hfeq : f = fun s ↦ (φ : _ → ℝ) (s • e₀) * (φ : _ → ℝ) (s • e₀) := funext fun _ ↦ sq _
    rw [hfeq]; exact (h1.mul h1).congr_deriv (by ring)
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let t : ℝ := max R 0 + 1
  have hft : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
    (fun s ↦ by rw [(hf_deriv s).deriv, hzero_all, mul_zero]) t 0
  have hnotmem : t • e₀ ∉ tsupport (φ : _ → ℝ) := fun hmem ↦ by
    have hlt := Metric.mem_ball.mp (hR hmem)
    rw [dist_zero_right, norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i₀,
      mul_one, Real.norm_of_nonneg (by positivity)] at hlt
    linarith [le_max_left R 0]
  linarith [show f t = 0 by simp [f, image_eq_zero_of_notMem_tsupport hnotmem],
    show f 0 = 1 by simp [f, hφ0]]

private theorem testFunction_ne_zero_w1p {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓓(Ω, ℝ)) (h0Ω : (0 : EuclideanSpace ℝ (Fin d)) ∈ (Ω : Set _))
    (hφ0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) 0 = 1)
    (h1 : W1p.ofTestFunctionₗ volume Ω 2 φ = 0) : False := by
  have hval0 : W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
    rw [h1, ← W1p.valueL_apply, map_zero]
  have hae : ∀ᵐ x ∂restrictMeas Ω, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    refine ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).and
      (Lp.coeFn_zero ℝ 2 (restrictMeas Ω))).mono fun x ⟨ha, hb⟩ ↦ ?_
    rw [← ha, hval0, hb, Pi.zero_apply]
  linarith [eq_zero_on_opens_of_ae_zero φ.contDiff.continuous hae h0Ω]

private theorem convectiveFun_ae_zero_of_eq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (i₀ : Fin d) {u1 : SobolevH1Vec Ω}
    (hmem : MemLp (sobolevConvectiveFun u1 u1) 2 (restrictMeas Ω))
    (hconv0 : sobolevConvectiveL2 u1 u1 = 0) :
    ∀ᵐ x ∂restrictMeas Ω, sobolevConvectiveFun u1 u1 x i₀ = 0 := by
  refine ((sobolevConvectiveL2_ae hmem).and
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (restrictMeas Ω))).mono fun x ⟨hx1, hx2⟩ ↦ ?_
  rw [← hx1, hconv0, hx2, Pi.zero_apply, PiLp.zero_apply]

private theorem exists_ne_zero_convectiveL2_of_open {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (h0Ω : (0 : EuclideanSpace ℝ (Fin d)) ∈ (Ω : Set _)) :
    ∃ u : SobolevHkVec Ω 2, u ≠ 0 ∧
      (∃ u₀ : SobolevH10Vec Ω, sobolevH10VecInclL (Ω := Ω) u₀ = sobolevH2ToH1L (Ω := Ω) u) ∧
      sobolevConvectiveL2 (sobolevH2ToH1L (Ω := Ω) u) (sobolevH2ToH1L (Ω := Ω) u) ≠ 0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨g, hgs, hgc, hg, _, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds h0Ω)
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let w2 : Wkp volume Ω 2 2 := Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ
  let w10 : W1p0 volume Ω 2 := ⟨W1p.ofTestFunctionₗ volume Ω 2 φ,
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩
  let u : SobolevHkVec Ω 2 := piLpSingle0 i₀ w2
  let u₀ : SobolevH10Vec Ω := piLpSingle0 i₀ w10
  let u1 : SobolevH1Vec Ω := sobolevH2ToH1L (Ω := Ω) u
  have hw2_first : Wkp.firstOrder 1 w2 = W1p.ofTestFunctionₗ volume Ω 2 φ := by
    rw [Wkp.firstOrder_one]
    change Wkp.lowerOrder 1 (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ) = _
    rw [Wkp.lowerOrder_ofTestFunctionₗ 1 φ, Wkp.ofTestFunctionₗ_one]; rfl
  have hw2_zero : Wkp.firstOrder 1 (0 : Wkp volume Ω 2 2) = 0 := by
    rw [← Wkp.firstOrderL_apply, map_zero]
  have hu_i0 : u1 i₀ = W1p.ofTestFunctionₗ volume Ω 2 φ := by
    dsimp only [u1]; rw [sobolevH2ToH1L_apply, piLpSingle0_eq, hw2_first]
  have hu_ne0 (i : Fin d) (hi : i ≠ i₀) : u1 i = 0 := by
    dsimp only [u1]; rw [sobolevH2ToH1L_apply, piLpSingle0_ne hi, hw2_zero]
  have hu_incl : sobolevH10VecInclL (Ω := Ω) u₀ = u1 := by
    refine PiLp.ext fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi; rw [hu_i0, sobolevH10VecInclL_apply, piLpSingle0_eq]
    · rw [hu_ne0 i hi, sobolevH10VecInclL_apply, piLpSingle0_ne hi]; exact Submodule.coe_zero
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hw20 : w2 = 0 := by
      have h := congrArg (fun f : SobolevHkVec Ω 2 ↦ f i₀) hu0
      simpa only [u, piLpSingle0_eq, PiLp.zero_apply] using h
    exact testFunction_ne_zero_w1p Ω φ h0Ω hg0 (by rw [← hw2_first, hw20, hw2_zero])
  refine ⟨u, hu_ne, ⟨u₀, hu_incl⟩, fun hconv0 ↦ ?_⟩
  have hmem := (convective_integrable_L2 hd1 hd3 hΩ u u).1
  exact bump_mul_fderiv_not_all_zero Ω i₀ φ hg0 (convectiveFun_piLpSingle0_ae Ω i₀ φ u1
    hu_i0 hu_ne0 (convectiveFun_ae_zero_of_eq Ω i₀ hmem hconv0))

/-- Positive `[Nontrivial]` witness on `B(0, 1) ⊆ ℝ^d` (`2 ≤ d ≤ 3`): nonzero smooth
compactly supported `u ∈ H²(B(0, 1); ℝ^d)` in `H¹₀` with `(u · ∇) u ≠ 0` in `L²`. -/
theorem exists_ne_zero_convectiveL2_unitBall {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u : SobolevHkVec Ω 2, u ≠ 0 ∧
      (∃ u₀ : SobolevH10Vec Ω, sobolevH10VecInclL u₀ = sobolevH2ToH1L u) ∧
      sobolevConvectiveL2 (sobolevH2ToH1L u) (sobolevH2ToH1L u) ≠ 0 :=
  exists_ne_zero_convectiveL2_of_open hd2 hd3
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ((isBoundedCkHolderDomain_ball (k := 1) (γ := 0) hd2 le_rfl le_rfl zero_le_one
      one_pos 0).isBoundedLipschitzDomain) (by simp)

/-- Negative `[Nontrivial]` witness on `B(0, 1) ⊆ ℝ^d` (`2 ≤ d ≤ 3`): no zero-constant bound
`‖(u · ∇) u‖_{L²} ≤ 0 * ‖u‖_{H²}²` holds on `H²(B(0, 1); ℝ^d)`. -/
theorem not_norm_convectiveL2_unitBall_zero_const {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ¬ ∀ u : SobolevHkVec Ω 2,
        ‖sobolevConvectiveL2 (sobolevH2ToH1L u) (sobolevH2ToH1L u)‖ ≤ 0 * ‖u‖ ^ 2 := by
  intro Ω h
  obtain ⟨u, _, _, hne⟩ := exists_ne_zero_convectiveL2_unitBall hd2 hd3
  exact hne (norm_eq_zero.mp (le_antisymm ((h u).trans_eq (zero_mul _)) (norm_nonneg _)))
end UnitBallConvectiveWitnesses

end TauCeti.PDE
end
