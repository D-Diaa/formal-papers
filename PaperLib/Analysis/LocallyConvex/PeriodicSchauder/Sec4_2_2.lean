/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.PaleyWiener
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.Periodization
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.SchauderLift
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.SmoothPeriodic
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.SupportQuotient
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.TestFunctionEmbedding

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

/-!
# Periodic Schauder Bases, Köthe Isomorphisms, and Split Extensions

This module assembles the complete topological-basis and extension theory for Schwartz spaces
on $\mathbb{R}$ and on $\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$ ($\gamma > 1$):

1. **Hermite Schauder basis and Köthe identification $\mathcal{S}(\mathbb{R}, \mathbb{C})
   \simeqL[\mathbb{C}] s$**: lifts the 1-dimensional Hermite basis (`hermiteSchwartzReal`) and
   coefficient functionals (`hermiteCoeffRealCLM`) to `𝓢(ℝ, ℂ)`, proves the absolute Schauder
   basis property (`isAbsoluteSchauderBasis_hermiteSchwartzReal`), and constructs the topological
   linear isomorphism `schwartzRealEquivRapidlyDecreasing` onto the rapidly decreasing
   $\ell^1$-Köthe Fréchet space
   `KoetheSpace ℂ (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix`.
2. **Product isomorphism $s \times s \simeqL[\mathbb{K}] s$**: constructs the universe-polymorphic
   continuous linear equivalence `rapidlyDecreasingProdEquiv` by even/odd sequence interleaving.
3. **Schwartz difference operator and split extension**: defines translation `shiftSchwartzCLM` and
   the logarithmic difference operator `diffOpSchwartzCLM γ hγ`, proves injectivity
   (`injective_diffOpSchwartzCLM`), identifies `ker (periodizeSchwartzCLM γ hγ)` with
   `range (diffOpSchwartzCLM γ hγ)` (`ker_periodizeSchwartzCLM_eq_range_diffOpSchwartzCLM`),
   deduces `diffOpSchwartzEquivKerPeriodize` and the split topological extension
   `schwartzSplitEquiv : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) × SmoothPosRealQuot γ hγ`
   (`schwartzReal_split_rapidlyDecreasing`).
4. **Compact partition unit on $[1 - \varepsilon, \gamma + \varepsilon]$ and summary witness**:
   constructs `exists_bump_unit_Icc_one_gamma` and combines the full suite of embeddings,
   Paley–Wiener characterizations, lifted bases, and split extensions in
   `periodicSchauder_section_summary`.

## Main declarations

- `PeriodicSchauder.Sec4_2_2.euclidOneCLE`,
  `PeriodicSchauder.Sec4_2_2.schwartzRealEquivEuclideanOne`,
  `PeriodicSchauder.Sec4_2_2.hermiteSchwartzReal`,
  `PeriodicSchauder.Sec4_2_2.hermiteCoeffRealCLM`,
  `PeriodicSchauder.Sec4_2_2.isAbsoluteSchauderBasis_hermiteSchwartzReal`,
  `PeriodicSchauder.Sec4_2_2.schwartzRealEquivRapidlyDecreasing`
- `PeriodicSchauder.Sec4_2_2.rapidlyDecreasingProdEquiv`
- `PeriodicSchauder.Sec4_2_2.shiftSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.diffOpSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.injective_diffOpSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.ker_periodizeSchwartzCLM_eq_range_diffOpSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.diffOpSchwartzEquivKerPeriodize`,
  `PeriodicSchauder.Sec4_2_2.schwartzSplitEquiv`,
  `PeriodicSchauder.Sec4_2_2.schwartzReal_split_rapidlyDecreasing`
- `PeriodicSchauder.Sec4_2_2.exists_bump_unit_Icc_one_gamma`,
  `PeriodicSchauder.Sec4_2_2.periodicSchauder_section_summary`
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology UniformSpace
open scoped BigOperators ContDiff Distributions ENNReal NNReal SchwartzMap

namespace PeriodicSchauder.Sec4_2_2

/-! ### 1. Hermite Schauder basis on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and Köthe isomorphism -/

section HermiteKoethe

/-- Canonical isometric linear equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def euclidOneCLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

@[simp]
theorem euclidOneCLE_apply (x : EuclideanSpace ℝ (Fin 1)) : euclidOneCLE x = x 0 :=
  rfl

@[simp]
theorem euclidOneCLE_symm_apply (u : ℝ) (i : Fin 1) : (euclidOneCLE.symm u) i = u :=
  rfl

/-- Topological `ℂ`-linear equivalence `𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def schwartzRealEquivEuclideanOne :
    𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) where
  toLinearMap := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE).toLinearMap
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE.symm
  left_inv f := by ext x; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  right_inv g := by
    ext y
    exact congrArg g (euclidOneCLE.symm_apply_apply y)
  continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE).continuous
  continuous_invFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE.symm).continuous

@[simp]
theorem schwartzRealEquivEuclideanOne_apply (f : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 1)) :
    schwartzRealEquivEuclideanOne f x = f (x 0) :=
  rfl

@[simp]
theorem schwartzRealEquivEuclideanOne_symm_apply (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (u : ℝ) :
    schwartzRealEquivEuclideanOne.symm g u = g (euclidOneCLE.symm u) :=
  rfl

/-- The `n`-th Hermite function as a complex Schwartz function in `𝓢(ℝ, ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def hermiteSchwartzReal (n : ℕ) : 𝓢(ℝ, ℂ) :=
  schwartzRealEquivEuclideanOne.symm (SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n))

@[simp]
theorem hermiteSchwartzReal_apply (n : ℕ) (u : ℝ) :
    hermiteSchwartzReal n u = ((TauCeti.hermiteFunction n u : ℝ) : ℂ) := by
  simp [hermiteSchwartzReal, SchwartzMap.hermitePiSchwartz_apply]

/-- The `n`-th Hermite coefficient functional on `𝓢(ℝ, ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def hermiteCoeffRealCLM (n : ℕ) : StrongDual ℂ 𝓢(ℝ, ℂ) :=
  (SchwartzMap.hermiteCoeffCLM 1 (fun _ : Fin 1 ↦ n)).comp
    schwartzRealEquivEuclideanOne.toContinuousLinearMap

private lemma volume_preserving_funUnique_finOne :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) := by
  refine ⟨(MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable, ?_⟩
  rw [MeasureTheory.volume_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' Set.univ.pi s = s 0 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    change (∀ i : Fin 1, u ∈ s i) ↔ u ∈ s 0
    exact ⟨fun h ↦ h 0, fun hu i ↦ Subsingleton.elim i 0 ▸ hu⟩
  rw [hpre, Fin.prod_univ_one]

@[simp]
theorem hermiteCoeffRealCLM_apply (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    hermiteCoeffRealCLM n f = ∫ u : ℝ, hermiteSchwartzReal n u * f u := by
  change SchwartzMap.hermiteCoeffCLM 1 (fun _ : Fin 1 ↦ n) (schwartzRealEquivEuclideanOne f) = _
  rw [SchwartzMap.hermiteCoeffCLM_apply]
  have hmp₁ := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have hmp₂ := volume_preserving_funUnique_finOne
  rw [← hmp₁.integral_comp', ← hmp₂.integral_comp']
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp [hermiteSchwartzReal, SchwartzMap.hermitePiSchwartz_apply]

@[grind =]
theorem hermiteCoeffRealCLM_hermiteSchwartzReal (n m : ℕ) :
    hermiteCoeffRealCLM n (hermiteSchwartzReal m) = if n = m then 1 else 0 := by
  change SchwartzMap.hermiteCoeffCLM 1 (fun _ : Fin 1 ↦ n)
      (schwartzRealEquivEuclideanOne (hermiteSchwartzReal m)) = _
  rw [show schwartzRealEquivEuclideanOne (hermiteSchwartzReal m) =
      SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ m) from
    schwartzRealEquivEuclideanOne.apply_symm_apply _]
  rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
  by_cases h : n = m
  · subst h; simp
  · have hne : (fun _ : Fin 1 ↦ n) ≠ (fun _ : Fin 1 ↦ m) := fun hfn ↦ h (congrFun hfn 0)
    simp [h, hne]

private theorem hermitePiSchwartz_single_seminorm_bound (k m : ℕ) :
    ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ,
      SchwartzMap.seminorm ℂ k m (hermiteSchwartzReal n) ≤ C * ((n : ℝ) + 1) ^ N := by
  let p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    (SchwartzMap.seminorm ℂ k m).comp schwartzRealEquivEuclideanOne.symm.toLinearMap
  have hp : Continuous p :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, m)).comp
      schwartzRealEquivEuclideanOne.symm.continuous
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin 1)) ℂ) p hp
  choose Cp hCp Np hpp using fun q : ℕ × ℕ ↦
    SchwartzMap.exists_seminorm_hermitePiSchwartz_le 1 q.1 q.2
  let N : ℕ := s.sup Np
  let C : ℝ := (D : ℝ) * (∑ q ∈ s, Cp q) + 1
  have hsumC : 0 ≤ ∑ q ∈ s, Cp q := Finset.sum_nonneg fun q _ ↦ (hCp q).le
  refine ⟨C, by positivity, N, fun n ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hW : (1 + ∑ _i : Fin 1, (n : ℝ)) = (n : ℝ) + 1 := by simp [add_comm]
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
      (SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n)) ≤
      (∑ q ∈ s, Cp q) * ((n : ℝ) + 1) ^ N :=
    Seminorm.finset_sup_apply_le (mul_nonneg hsumC (by positivity)) fun q hq ↦ by
      have hq' := hpp q (fun _ : Fin 1 ↦ n)
      rw [hW] at hq'
      exact hq'.trans <| (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn1 (Finset.le_sup (f := Np) hq)) (hCp q).le).trans <|
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r _ ↦ (hCp r).le) hq)
          (by positivity)
  have h1 : SchwartzMap.seminorm ℂ k m (hermiteSchwartzReal n) ≤
      (D : ℝ) * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
        (SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n)) := hs _
  refine h1.trans <| (mul_le_mul_of_nonneg_left hsup D.coe_nonneg).trans ?_
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ N := one_le_pow₀ hn1
  dsimp only [C]; nlinarith

private theorem hermiteCoeffRealCLM_decay_bound (N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓢(ℝ, ℂ)) (n : ℕ),
        ((n : ℝ) + 1) ^ N * ‖hermiteCoeffRealCLM n f‖ ≤
          C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
  obtain ⟨s₁, C₁, hC₁, hdecay⟩ := SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le 1 N
  choose s_q D_q _ hs_q using fun q : ℕ × ℕ ↦
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ)
      ((schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ q).comp
        schwartzRealEquivEuclideanOne.toLinearMap)
      (((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin 1)) ℂ).continuous_seminorm q).comp
        schwartzRealEquivEuclideanOne.continuous)
  let s : Finset (ℕ × ℕ) := s₁.biUnion s_q
  let D : ℝ≥0 := s₁.sup D_q
  refine ⟨s, C₁ * D, mul_nonneg hC₁ D.coe_nonneg, fun f n ↦ ?_⟩
  have h1 := hdecay (schwartzRealEquivEuclideanOne f) (fun _ : Fin 1 ↦ n)
  have hW : (1 + ∑ _i : Fin 1, (n : ℝ)) = (n : ℝ) + 1 := by simp [add_comm]
  rw [hW] at h1
  have hsup : (s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
      (schwartzRealEquivEuclideanOne f) ≤
      (D : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f :=
    Seminorm.finset_sup_apply_le (mul_nonneg D.coe_nonneg (apply_nonneg _ _)) fun q hq ↦
      (hs_q q f).trans <| mul_le_mul (NNReal.coe_le_coe.2 (Finset.le_sup (f := D_q) hq))
        (Seminorm.le_def.1 (Finset.sup_le fun r hr ↦
          Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
            (Finset.mem_biUnion.2 ⟨q, hq, hr⟩)) f)
        (apply_nonneg _ _) D.coe_nonneg
  refine h1.trans ?_
  calc C₁ * (s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
          (schwartzRealEquivEuclideanOne f)
      ≤ C₁ * ((D : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) :=
        mul_le_mul_of_nonneg_left hsup hC₁
    _ = C₁ * D * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by ring

/-- `(hermiteSchwartzReal, hermiteCoeffRealCLM)` is an absolute Schauder basis of `𝓢(ℝ, ℂ)`. -/
theorem isAbsoluteSchauderBasis_hermiteSchwartzReal :
    IsAbsoluteSchauderBasis hermiteSchwartzReal hermiteCoeffRealCLM := by
  refine ⟨⟨isBiorthogonalSystem_iff.2 hermiteCoeffRealCLM_hermiteSchwartzReal, fun f ↦ ?_⟩,
    fun p hp f ↦ ?_⟩
  · have hexp := SchwartzMap.hasSum_hermite_expansion (d := 1) (schwartzRealEquivEuclideanOne f)
    let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
    have hexp' : HasSum (fun n : ℕ ↦ hermiteCoeffRealCLM n f •
        SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n))
        (schwartzRealEquivEuclideanOne f) :=
      (e.hasSum_iff.2 hexp).congr_fun fun _ ↦ rfl
    have hmap := ContinuousLinearMap.hasSum schwartzRealEquivEuclideanOne.symm.toContinuousLinearMap
      hexp'
    simpa only [map_smul, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hermiteSchwartzReal] using hmap
  · obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) p hp
    choose Cp hCp Np hpp using fun q : ℕ × ℕ ↦ hermitePiSchwartz_single_seminorm_bound q.1 q.2
    let N : ℕ := s.sup Np
    let C₁ : ℝ := ∑ q ∈ s, Cp q
    obtain ⟨s₂, C₂, hC₂, hdecay⟩ := hermiteCoeffRealCLM_decay_bound (N + 2)
    let K : ℝ := (C : ℝ) * C₁ * (C₂ * (s₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f)
    refine (summable_one_div_nat_add_one_sq.mul_left K).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun n ↦ ?_
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hp_le : p (hermiteSchwartzReal n) ≤ C * C₁ * ((n : ℝ) + 1) ^ N := by
      have hsup : (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (hermiteSchwartzReal n) ≤
          C₁ * ((n : ℝ) + 1) ^ N :=
        Seminorm.finset_sup_apply_le (mul_nonneg (Finset.sum_nonneg fun q _ ↦ (hCp q).le)
          (by positivity)) fun q hq ↦ (hpp q n).trans <| (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
              (Finset.le_sup (f := Np) hq)) (hCp q).le).trans <|
            mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r _ ↦ (hCp r).le) hq)
              (by positivity)
      exact (hC _).trans ((mul_le_mul_of_nonneg_left hsup C.coe_nonneg).trans_eq (by ring))
    have hc_le : ‖hermiteCoeffRealCLM n f‖ ≤
        (C₂ * (s₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) *
          (((n : ℝ) + 1) ^ (N + 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hn1 _), mul_comm]
      exact hdecay f n
    calc ‖hermiteCoeffRealCLM n f‖ * p (hermiteSchwartzReal n)
        ≤ ((C₂ * (s₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) * (((n : ℝ) + 1) ^ (N + 2))⁻¹) *
            (C * C₁ * ((n : ℝ) + 1) ^ N) :=
          mul_le_mul hc_le hp_le (apply_nonneg _ _) (by positivity)
      _ = K * (1 / ((n : ℝ) + 1) ^ 2) := by
          dsimp only [K]; rw [pow_add]; field_simp [hn1.ne']

private lemma lp_one_norm_eq_tsum' {𝕜 : Type*} [RCLike 𝕜] (y : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖y‖ = ∑' n : ℕ, ‖y n‖ := by
  simpa using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) y

private lemma summable_koethe_hermiteSchwartzReal
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :
    Summable fun n : ℕ ↦ x n • hermiteSchwartzReal n := by
  refine WithSeminorms.summable_of_summable_seminorm (schwartz_withSeminorms ℂ ℝ ℂ) fun ⟨k, m⟩ ↦ ?_
  obtain ⟨C, hC, N, hbd⟩ := hermitePiSchwartz_single_seminorm_bound k m
  refine ((koethe_rapidlyDecreasing_lp_summable x N).mul_left C).of_nonneg_of_le
    (fun _ ↦ apply_nonneg _ _) fun n ↦ ?_
  change SchwartzMap.seminorm ℂ k m (x n • hermiteSchwartzReal n) ≤ _
  rw [map_smul_eq_mul, mul_comm]
  have hwnorm : ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x) n‖ = ((n : ℝ) + 1) ^ N * ‖x n‖ := by
    have hw : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
        rapidlyDecreasingMatrix N x) n = (rapidlyDecreasingMatrix n N : ℂ) * x n :=
      KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
        rapidlyDecreasingMatrix N x n
    erw [hw]
    rw [rapidlyDecreasingMatrix_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hwnorm]
  calc SchwartzMap.seminorm ℂ k m (hermiteSchwartzReal n) * ‖x n‖
      ≤ (C * ((n : ℝ) + 1) ^ N) * ‖x n‖ := mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _)
    _ = C * (((n : ℝ) + 1) ^ N * ‖x n‖) := by ring

/-- **Hermite–Köthe topological isomorphism**: `𝓢(ℝ, ℂ)` is linearly and topologically
isomorphic to the rapidly decreasing $\ell^1$-Köthe Fréchet space
`KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def schwartzRealEquivRapidlyDecreasing :
    𝓢(ℝ, ℂ) ≃L[ℂ] KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
  let toLM :
      𝓢(ℝ, ℂ) →ₗ[ℂ] KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
    { toFun f :=
        ⟨fun n ↦ hermiteCoeffRealCLM n f, fun k ↦ by
          obtain ⟨s, C, hC, hdecay⟩ := hermiteCoeffRealCLM_decay_bound (k + 2)
          let M : ℝ := C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f
          have hterm : ∀ n : ℕ,
              ‖(rapidlyDecreasingMatrix n k : ℂ) * hermiteCoeffRealCLM n f‖ ≤
                M * (1 / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
            have hn1 : 0 < (n : ℝ) + 1 := by positivity
            rw [rapidlyDecreasingMatrix_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            have h1 : ((n : ℝ) + 1) ^ k * ‖hermiteCoeffRealCLM n f‖ =
                (((n : ℝ) + 1) ^ (k + 2) * ‖hermiteCoeffRealCLM n f‖) *
                  (1 / ((n : ℝ) + 1) ^ 2) := by
              rw [pow_add]; field_simp [hn1.ne']
            rw [h1]
            exact mul_le_mul_of_nonneg_right (hdecay f n) (by positivity)
          refine ⟨⟨fun n ↦ (rapidlyDecreasingMatrix n k : ℂ) * hermiteCoeffRealCLM n f,
            (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 ?_⟩, fun _ ↦ rfl⟩
          simpa using (summable_one_div_nat_add_one_sq.mul_left M).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) hterm⟩
      map_add' f g := KoetheSpace.ext_of_forall fun n ↦ map_add _ f g
      map_smul' c f := KoetheSpace.ext_of_forall fun n ↦ map_smul _ c f }
  let invLM :
      KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun x := ∑' n : ℕ, x n • hermiteSchwartzReal n
      map_add' x y := by
        have hx := summable_koethe_hermiteSchwartzReal x
        have hy := summable_koethe_hermiteSchwartzReal y
        simpa [KoetheSpace.coe_add, add_smul] using hx.tsum_add hy
      map_smul' c x := by
        have hx := summable_koethe_hermiteSchwartzReal x
        simpa [KoetheSpace.coe_smul, smul_eq_mul, smul_smul] using
          (hx.hasSum.const_smul c).tsum_eq }
  have hcont_to : Continuous toLM :=
    WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
      (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) toLM fun k ↦ by
      obtain ⟨s, C, hC, hdecay⟩ := hermiteCoeffRealCLM_decay_bound (k + 2)
      set S : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2
      have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
      refine ⟨s, ⟨C * S, mul_nonneg hC hS0⟩, fun f ↦ ?_⟩
      change KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k (toLM f) ≤
        C * S * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f
      rw [KoetheSpace.seminorm_apply, lp_one_norm_eq_tsum']
      have hterm : ∀ n : ℕ,
          ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k
            (toLM f)) n‖ ≤
          (C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) * (1 / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
        have hw : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix k (toLM f)) n =
            (rapidlyDecreasingMatrix n k : ℂ) * hermiteCoeffRealCLM n f :=
          KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix k (toLM f) n
        erw [hw]
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        rw [rapidlyDecreasingMatrix_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity),
          show ((n : ℝ) + 1) ^ k * ‖hermiteCoeffRealCLM n f‖ =
            (((n : ℝ) + 1) ^ (k + 2) * ‖hermiteCoeffRealCLM n f‖) *
              (1 / ((n : ℝ) + 1) ^ 2) by rw [pow_add]; field_simp [hn1.ne']]
        exact mul_le_mul_of_nonneg_right (hdecay f n) (by positivity)
      have hsum := (summable_one_div_nat_add_one_sq.mul_left _).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hterm
      calc ∑' n : ℕ, _ ≤ ∑' n : ℕ,
            (C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) * (1 / ((n : ℝ) + 1) ^ 2) :=
            hsum.tsum_le_tsum hterm (summable_one_div_nat_add_one_sq.mul_left _)
        _ = C * S * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
            rw [tsum_mul_left]; dsimp only [S]; ring
  have hcont_inv : Continuous invLM :=
    WithSeminorms.continuous_of_isBounded
      (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix)
      (schwartz_withSeminorms ℂ ℝ ℂ) invLM fun ⟨k, m⟩ ↦ by
      obtain ⟨C, hC, N, hbd⟩ := hermitePiSchwartz_single_seminorm_bound k m
      refine ⟨{N}, ⟨C, hC.le⟩, fun x ↦ ?_⟩
      rw [Seminorm.comp_apply, Finset.sup_singleton]
      change SchwartzMap.seminorm ℂ k m (∑' n : ℕ, x n • hermiteSchwartzReal n) ≤
        C * KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix N x
      have hs := summable_koethe_hermiteSchwartzReal x
      have hq_cont := (schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, m)
      have hsum_q : Summable fun n : ℕ ↦
          SchwartzMap.seminorm ℂ k m (x n • hermiteSchwartzReal n) := by
        refine ((koethe_rapidlyDecreasing_lp_summable x N).mul_left C).of_nonneg_of_le
          (fun _ ↦ apply_nonneg _ _) fun n ↦ ?_
        rw [map_smul_eq_mul]
        have hwnorm : ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix N x) n‖ = ((n : ℝ) + 1) ^ N * ‖x n‖ := by
          have hw : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix N x) n = (rapidlyDecreasingMatrix n N : ℂ) * x n :=
            KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix N x n
          erw [hw]
          rw [rapidlyDecreasingMatrix_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        rw [hwnorm]
        calc ‖x n‖ * SchwartzMap.seminorm ℂ k m (hermiteSchwartzReal n)
            ≤ ‖x n‖ * (C * ((n : ℝ) + 1) ^ N) := mul_le_mul_of_nonneg_left (hbd n) (norm_nonneg _)
          _ = C * (((n : ℝ) + 1) ^ N * ‖x n‖) := by ring
      refine (WithSeminorms.seminorm_le_tsum_of_hasSum hq_cont hs.hasSum hsum_q).trans ?_
      rw [KoetheSpace.seminorm_apply, lp_one_norm_eq_tsum', ← tsum_mul_left]
      refine hsum_q.tsum_le_tsum (fun n ↦ ?_)
        ((koethe_rapidlyDecreasing_lp_summable x N).mul_left C)
      change SchwartzMap.seminorm ℂ k m (x n • hermiteSchwartzReal n) ≤ _
      rw [map_smul_eq_mul]
      have hwnorm : ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
          rapidlyDecreasingMatrix N x) n‖ = ((n : ℝ) + 1) ^ N * ‖x n‖ := by
        have hw : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix N x) n = (rapidlyDecreasingMatrix n N : ℂ) * x n :=
          KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix N x n
        erw [hw]
        rw [rapidlyDecreasingMatrix_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hwnorm]
      calc ‖x n‖ * SchwartzMap.seminorm ℂ k m (hermiteSchwartzReal n)
          ≤ ‖x n‖ * (C * ((n : ℝ) + 1) ^ N) := mul_le_mul_of_nonneg_left (hbd n) (norm_nonneg _)
        _ = C * (((n : ℝ) + 1) ^ N * ‖x n‖) := by ring
  { toFun := toLM
    map_add' := toLM.map_add'
    map_smul' := toLM.map_smul'
    invFun := invLM
    left_inv f := (isAbsoluteSchauderBasis_hermiteSchwartzReal.1.2 f).tsum_eq
    right_inv x := KoetheSpace.ext_of_forall fun n ↦ by
      change hermiteCoeffRealCLM n (∑' m : ℕ, x m • hermiteSchwartzReal m) = x n
      have hs := (hermiteCoeffRealCLM n).hasSum (summable_koethe_hermiteSchwartzReal x).hasSum
      rw [← hs.tsum_eq]
      have hterm : ∀ m : ℕ, hermiteCoeffRealCLM n (x m • hermiteSchwartzReal m) =
          if m = n then x n else 0 := fun m ↦ by
        rw [map_smul, hermiteCoeffRealCLM_hermiteSchwartzReal, smul_eq_mul]
        by_cases hm : m = n
        · subst hm; simp
        · simp [hm, Ne.symm hm]
      simp_rw [hterm]
      exact tsum_ite_eq n (fun _ ↦ x n)
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

@[simp]
theorem schwartzRealEquivRapidlyDecreasing_apply (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    schwartzRealEquivRapidlyDecreasing f n = hermiteCoeffRealCLM n f :=
  rfl

@[simp]
theorem schwartzRealEquivRapidlyDecreasing_symm_apply
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :
    schwartzRealEquivRapidlyDecreasing.symm x = ∑' n : ℕ, x n • hermiteSchwartzReal n :=
  rfl

end HermiteKoethe

/-! ### 2. Product isomorphism $s \times s \simeqL[\mathbb{K}] s$ -/

section KoetheProd

private def natEquivSumNat : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun n := if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv s := by
    rcases s with m | m
    · have h1 : Even (2 * m) := ⟨m, by omega⟩
      have h2 : (2 * m) / 2 = m := by omega
      simp [h1, h2]
    · have h1 : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp [h1, h2]
  right_inv n := by
    by_cases hn : Even n
    · have he : Even n := hn
      obtain ⟨m, hm⟩ := hn
      simp [he]; omega
    · have ho : ¬ Even n := hn
      rw [Nat.not_even_iff_odd] at hn
      obtain ⟨m, hm⟩ := hn
      simp [ho]; omega

private lemma summable_even_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (f : ℕ → α) (hf : Summable f) :
    Summable fun n : ℕ ↦ if Even n then f (n / 2) else 0 := by
  have hsum : Summable (Sum.elim f (fun _ : ℕ ↦ (0 : α))) :=
    Summable.sum (f := Sum.elim f (fun _ : ℕ ↦ (0 : α))) hf summable_zero
  refine (natEquivSumNat.symm.summable_iff.2 hsum).congr fun n ↦ ?_
  by_cases hn : Even n <;> simp [natEquivSumNat, hn]

private lemma summable_odd_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (f : ℕ → α) (hf : Summable f) :
    Summable fun n : ℕ ↦ if Even n then 0 else f (n / 2) := by
  have hsum : Summable (Sum.elim (fun _ : ℕ ↦ (0 : α)) f) :=
    Summable.sum (f := Sum.elim (fun _ : ℕ ↦ (0 : α)) f) summable_zero hf
  refine (natEquivSumNat.symm.summable_iff.2 hsum).congr fun n ↦ ?_
  by_cases hn : Even n <;> simp [natEquivSumNat, hn]

private lemma tsum_even_zero_eq (f : ℕ → ℝ) (hf : Summable f) :
    (∑' n : ℕ, if Even n then f (n / 2) else 0) = ∑' m : ℕ, f m := by
  have h1 := (natEquivSumNat.tsum_eq (fun n : ℕ ↦ if Even n then f (n / 2) else 0)).symm
  have hcomp : (fun s : ℕ ⊕ ℕ ↦
      if Even (natEquivSumNat s) then f (natEquivSumNat s / 2) else 0) =
      Sum.elim f (fun _ : ℕ ↦ (0 : ℝ)) := by
    ext s; rcases s with m | m
    · have he : Even (2 * m) := ⟨m, by omega⟩
      simp [natEquivSumNat, he, show (2 * m) / 2 = m by omega]
    · have ho : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
      simp [natEquivSumNat, ho]
  rw [hcomp] at h1
  have hsum : Summable (Sum.elim f (fun _ : ℕ ↦ (0 : ℝ))) :=
    Summable.sum (f := Sum.elim f (fun _ : ℕ ↦ (0 : ℝ))) hf summable_zero
  rw [h1, (hsum.comp_injective Sum.inl_injective).tsum_sum
    (hsum.comp_injective Sum.inr_injective)]
  simp

private lemma tsum_odd_zero_eq (f : ℕ → ℝ) (hf : Summable f) :
    (∑' n : ℕ, if Even n then 0 else f (n / 2)) = ∑' m : ℕ, f m := by
  have h1 := (natEquivSumNat.tsum_eq (fun n : ℕ ↦ if Even n then 0 else f (n / 2))).symm
  have hcomp : (fun s : ℕ ⊕ ℕ ↦
      if Even (natEquivSumNat s) then 0 else f (natEquivSumNat s / 2)) =
      Sum.elim (fun _ : ℕ ↦ (0 : ℝ)) f := by
    ext s; rcases s with m | m
    · have he : Even (2 * m) := ⟨m, by omega⟩
      simp [natEquivSumNat, he]
    · have ho : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
      simp [natEquivSumNat, ho, show (2 * m + 1) / 2 = m by omega]
  rw [hcomp] at h1
  have hsum : Summable (Sum.elim (fun _ : ℕ ↦ (0 : ℝ)) f) :=
    Summable.sum (f := Sum.elim (fun _ : ℕ ↦ (0 : ℝ)) f) summable_zero hf
  rw [h1, (hsum.comp_injective Sum.inl_injective).tsum_sum
    (hsum.comp_injective Sum.inr_injective)]
  simp

private lemma koethe_lp_one_summable_coord {𝕜 : Type*} [RCLike 𝕜]
    (x : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) (k : ℕ) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * ‖x m‖ := by
  have hlp := lp.memℓp (KoetheSpace.weightMapLM 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
    rapidlyDecreasingMatrix k x)
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal), ENNReal.toReal_one] at hlp
  simp only [Real.rpow_one] at hlp
  refine hlp.congr fun m ↦ ?_
  have hw : (KoetheSpace.weightMapLM 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
      rapidlyDecreasingMatrix k x) m = (rapidlyDecreasingMatrix m k : 𝕜) * x m :=
    KoetheSpace.weightMapLM_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
      rapidlyDecreasingMatrix k x m
  erw [hw]
  rw [rapidlyDecreasingMatrix_apply, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (pow_nonneg (by positivity) k)]

private lemma koethe_lp_one_seminorm_eq {𝕜 : Type*} [RCLike 𝕜]
    (x : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) (k : ℕ) :
    KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k x =
      ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖x n‖ := by
  rw [KoetheSpace.seminorm_apply, lp_one_norm_eq_tsum']
  refine tsum_congr fun n ↦ ?_
  have hw : (KoetheSpace.weightMapLM 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
      rapidlyDecreasingMatrix k x) n = (rapidlyDecreasingMatrix n k : 𝕜) * x n :=
    KoetheSpace.weightMapLM_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
      rapidlyDecreasingMatrix k x n
  erw [hw]
  rw [rapidlyDecreasingMatrix_apply, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (pow_nonneg (by positivity) k)]

/-- **Köthe product isomorphism $s \times s \simeqL[\mathbb{K}] s$**: for any `[RCLike 𝕜]`,
even/odd sequence interleaving defines a topological `𝕜`-linear isomorphism between
`s × s` and `s`, where `s = KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def rapidlyDecreasingProdEquiv (𝕜 : Type*) [RCLike 𝕜] :
    (KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix ×
        KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) ≃L[𝕜]
      KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix :=
  let S := KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix
  let evenEmbedLM : S →ₗ[𝕜] S :=
    { toFun x :=
        ⟨fun n ↦ if Even n then x (n / 2) else 0, fun k ↦ by
          have hbd : ∀ n : ℕ, ‖(rapidlyDecreasingMatrix n k : 𝕜) *
              (if Even n then x (n / 2) else 0)‖ =
              if Even n then ‖(rapidlyDecreasingMatrix n k : 𝕜) * x (n / 2)‖ else 0 :=
            fun n ↦ by split_ifs <;> simp
          have hsum_m : Summable fun m : ℕ ↦ ((2 * (m : ℝ) + 1) ^ k * ‖x m‖) :=
            ((koethe_lp_one_summable_coord x k).mul_left ((2 : ℝ) ^ k)).of_nonneg_of_le
              (fun _ ↦ by positivity) fun m ↦ by
                have h1 : (2 * (m : ℝ) + 1) ^ k ≤ 2 ^ k * ((m : ℝ) + 1) ^ k := by
                  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
                calc (2 * (m : ℝ) + 1) ^ k * ‖x m‖
                    ≤ (2 ^ k * ((m : ℝ) + 1) ^ k) * ‖x m‖ := by gcongr
                  _ = 2 ^ k * (((m : ℝ) + 1) ^ k * ‖x m‖) := by ring
          have hsum_n : Summable fun n : ℕ ↦ ‖(rapidlyDecreasingMatrix n k : 𝕜) *
              (if Even n then x (n / 2) else 0)‖ := by
            simp_rw [hbd]
            exact (summable_even_zero (fun m ↦ (2 * (m : ℝ) + 1) ^ k * ‖x m‖) hsum_m).congr
              fun n ↦ by
                by_cases hn : Even n
                · have hn2 : 2 * (n / 2) = n := by obtain ⟨m, hm⟩ := hn; omega
                  simp only [hn, ↓reduceIte, rapidlyDecreasingMatrix_apply, norm_mul,
                    RCLike.norm_ofReal,
                    abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) k)]
                  rw [show (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) by exact_mod_cast hn2.symm]
                · simp [hn]
          refine ⟨⟨fun n ↦ (rapidlyDecreasingMatrix n k : 𝕜) *
              (if Even n then x (n / 2) else 0),
            (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by simpa using hsum_n)⟩,
            fun _ ↦ rfl⟩⟩
      map_add' x y := KoetheSpace.ext_of_forall fun n ↦ by
        rw [KoetheSpace.coe_add]
        change (if Even n then (x + y) (n / 2) else 0) =
          (if Even n then x (n / 2) else 0) + (if Even n then y (n / 2) else 0)
        rw [KoetheSpace.coe_add]
        by_cases hn : Even n <;> simp [hn]
      map_smul' c x := KoetheSpace.ext_of_forall fun n ↦ by
        rw [KoetheSpace.coe_smul]
        change (if Even n then (c • x) (n / 2) else 0) =
          c • (if Even n then x (n / 2) else 0)
        rw [KoetheSpace.coe_smul]
        by_cases hn : Even n <;> simp [hn] }
  let evenEmbedCLM : S →L[𝕜] S :=
    { toLinearMap := evenEmbedLM
      cont := WithSeminorms.continuous_of_isBounded
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        evenEmbedLM fun k ↦ by
        refine ⟨{k}, ⟨(2 : ℝ) ^ k, by positivity⟩, fun x ↦ ?_⟩
        rw [Seminorm.comp_apply, Finset.sup_singleton]
        change KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k
            (evenEmbedLM x) ≤
          (2 : ℝ) ^ k * KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k x
        rw [koethe_lp_one_seminorm_eq, koethe_lp_one_seminorm_eq]
        have hterm : ∀ n : ℕ, ((n : ℝ) + 1) ^ k * ‖(evenEmbedLM x) n‖ =
            if Even n then (((n / 2 : ℕ) : ℝ) * 2 + 1) ^ k * ‖x (n / 2)‖ else 0 := fun n ↦ by
          by_cases hn : Even n
          · have hn2 : n + 1 = (n / 2) * 2 + 1 := by obtain ⟨m, hm⟩ := hn; omega
            change ((n : ℝ) + 1) ^ k * ‖if Even n then x (n / 2) else 0‖ = _
            simp only [hn, ↓reduceIte]
            rw [show (n : ℝ) + 1 = ((n / 2 : ℕ) : ℝ) * 2 + 1 by exact_mod_cast hn2]
          · change ((n : ℝ) + 1) ^ k * ‖if Even n then x (n / 2) else 0‖ = _
            simp [hn]
        have hsum_m : Summable fun m : ℕ ↦ ((m : ℝ) * 2 + 1) ^ k * ‖x m‖ :=
          ((koethe_lp_one_summable_coord x k).mul_left ((2 : ℝ) ^ k)).of_nonneg_of_le
            (fun _ ↦ by positivity) fun m ↦ by
              have h1 : ((m : ℝ) * 2 + 1) ^ k ≤ 2 ^ k * ((m : ℝ) + 1) ^ k := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
              calc ((m : ℝ) * 2 + 1) ^ k * ‖x m‖
                  ≤ (2 ^ k * ((m : ℝ) + 1) ^ k) * ‖x m‖ := by gcongr
                _ = 2 ^ k * (((m : ℝ) + 1) ^ k * ‖x m‖) := by ring
        simp_rw [hterm]
        rw [tsum_even_zero_eq _ hsum_m, ← tsum_mul_left]
        exact hsum_m.tsum_le_tsum (fun m ↦ by
          have h1 : ((m : ℝ) * 2 + 1) ^ k ≤ 2 ^ k * ((m : ℝ) + 1) ^ k := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
          calc ((m : ℝ) * 2 + 1) ^ k * ‖x m‖
              ≤ (2 ^ k * ((m : ℝ) + 1) ^ k) * ‖x m‖ := by gcongr
            _ = 2 ^ k * (((m : ℝ) + 1) ^ k * ‖x m‖) := by ring)
          ((koethe_lp_one_summable_coord x k).mul_left ((2 : ℝ) ^ k)) }
  let oddEmbedLM : S →ₗ[𝕜] S :=
    { toFun y :=
        ⟨fun n ↦ if Even n then 0 else y (n / 2), fun k ↦ by
          have hbd : ∀ n : ℕ, ‖(rapidlyDecreasingMatrix n k : 𝕜) *
              (if Even n then 0 else y (n / 2))‖ =
              if Even n then 0 else ‖(rapidlyDecreasingMatrix n k : 𝕜) * y (n / 2)‖ :=
            fun n ↦ by split_ifs <;> simp
          have hsum_m : Summable fun m : ℕ ↦ (2 * ((m : ℝ) + 1)) ^ k * ‖y m‖ :=
            ((koethe_lp_one_summable_coord y k).mul_left ((2 : ℝ) ^ k)).of_nonneg_of_le
              (fun _ ↦ by positivity) fun m ↦ le_of_eq (by rw [mul_pow, mul_assoc])
          have hsum_n : Summable fun n : ℕ ↦ ‖(rapidlyDecreasingMatrix n k : 𝕜) *
              (if Even n then 0 else y (n / 2))‖ := by
            simp_rw [hbd]
            refine (summable_odd_zero (fun m ↦ (2 * ((m : ℝ) + 1)) ^ k * ‖y m‖) hsum_m).congr
              fun n ↦ ?_
            by_cases hn : Even n
            · simp [hn]
            · have hno : ¬ Even n := hn
              rw [Nat.not_even_iff_odd] at hn
              have hn2 : n + 1 = 2 * (n / 2 + 1) := by obtain ⟨m, hm⟩ := hn; omega
              simp only [hno, ↓reduceIte, rapidlyDecreasingMatrix_apply, norm_mul,
                RCLike.norm_ofReal,
                abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) k)]
              rw [show (n : ℝ) + 1 = 2 * (((n / 2 : ℕ) : ℝ) + 1) by exact_mod_cast hn2]
          refine ⟨⟨fun n ↦ (rapidlyDecreasingMatrix n k : 𝕜) *
              (if Even n then 0 else y (n / 2)),
            (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by simpa using hsum_n)⟩,
            fun _ ↦ rfl⟩⟩
      map_add' x y := KoetheSpace.ext_of_forall fun n ↦ by
        rw [KoetheSpace.coe_add]
        change (if Even n then 0 else (x + y) (n / 2)) =
          (if Even n then 0 else x (n / 2)) + (if Even n then 0 else y (n / 2))
        rw [KoetheSpace.coe_add]
        by_cases hn : Even n <;> simp [hn]
      map_smul' c x := KoetheSpace.ext_of_forall fun n ↦ by
        rw [KoetheSpace.coe_smul]
        change (if Even n then 0 else (c • x) (n / 2)) =
          c • (if Even n then 0 else x (n / 2))
        rw [KoetheSpace.coe_smul]
        by_cases hn : Even n <;> simp [hn] }
  let oddEmbedCLM : S →L[𝕜] S :=
    { toLinearMap := oddEmbedLM
      cont := WithSeminorms.continuous_of_isBounded
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        oddEmbedLM fun k ↦ by
        refine ⟨{k}, ⟨(2 : ℝ) ^ k, by positivity⟩, fun y ↦ ?_⟩
        rw [Seminorm.comp_apply, Finset.sup_singleton]
        change KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k
            (oddEmbedLM y) ≤
          (2 : ℝ) ^ k * KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k y
        rw [koethe_lp_one_seminorm_eq, koethe_lp_one_seminorm_eq]
        have hterm : ∀ n : ℕ, ((n : ℝ) + 1) ^ k * ‖(oddEmbedLM y) n‖ =
            if Even n then 0 else (2 * (((n / 2 : ℕ) : ℝ) + 1)) ^ k * ‖y (n / 2)‖ := fun n ↦ by
          by_cases hn : Even n
          · change ((n : ℝ) + 1) ^ k * ‖if Even n then 0 else y (n / 2)‖ = _
            simp [hn]
          · have hno : ¬ Even n := hn
            rw [Nat.not_even_iff_odd] at hn
            have hn2 : n + 1 = 2 * (n / 2 + 1) := by obtain ⟨m, hm⟩ := hn; omega
            change ((n : ℝ) + 1) ^ k * ‖if Even n then 0 else y (n / 2)‖ = _
            simp only [hno, ↓reduceIte]
            rw [show (n : ℝ) + 1 = 2 * (((n / 2 : ℕ) : ℝ) + 1) by exact_mod_cast hn2]
        have hsum_m : Summable fun m : ℕ ↦ (2 * ((m : ℝ) + 1)) ^ k * ‖y m‖ :=
          ((koethe_lp_one_summable_coord y k).mul_left ((2 : ℝ) ^ k)).congr fun m ↦ by
            rw [mul_pow, mul_assoc]
        simp_rw [hterm]
        rw [tsum_odd_zero_eq _ hsum_m, ← tsum_mul_left]
        exact le_of_eq (tsum_congr fun m ↦ by rw [mul_pow, mul_assoc]) }
  let evenProjLM : S →ₗ[𝕜] S :=
    { toFun z :=
        ⟨fun m ↦ z (2 * m), fun k ↦ by
          have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
          have hsub : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * ‖z (2 * m)‖ :=
            ((koethe_lp_one_summable_coord z k).comp_injective hinj).of_nonneg_of_le
              (fun _ ↦ by positivity) fun m ↦ by
                have hm : ((m : ℝ) + 1) ^ k ≤ (((2 * m : ℕ) : ℝ) + 1) ^ k :=
                  pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
                exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
          have hsum_m : Summable fun m : ℕ ↦ ‖(rapidlyDecreasingMatrix m k : 𝕜) * z (2 * m)‖ :=
            hsub.congr fun m ↦ by
              rw [rapidlyDecreasingMatrix_apply, norm_mul, RCLike.norm_ofReal,
                abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) k)]
          refine ⟨⟨fun m ↦ (rapidlyDecreasingMatrix m k : 𝕜) * z (2 * m),
            (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by simpa using hsum_m)⟩,
            fun _ ↦ rfl⟩⟩
      map_add' _ _ := KoetheSpace.ext_of_forall fun _ ↦ rfl
      map_smul' _ _ := KoetheSpace.ext_of_forall fun _ ↦ rfl }
  let evenProjCLM : S →L[𝕜] S :=
    { toLinearMap := evenProjLM
      cont := WithSeminorms.continuous_of_isBounded
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        evenProjLM fun k ↦ by
        refine ⟨{k}, 1, fun z ↦ ?_⟩
        rw [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        change KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k
            (evenProjLM z) ≤
          KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k z
        rw [koethe_lp_one_seminorm_eq, koethe_lp_one_seminorm_eq]
        have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
        have hsum_m : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * ‖z (2 * m)‖ :=
          koethe_lp_one_summable_coord (evenProjLM z) k
        have hsum_2m : Summable fun m : ℕ ↦ (((2 * m : ℕ) : ℝ) + 1) ^ k * ‖z (2 * m)‖ :=
          (koethe_lp_one_summable_coord z k).comp_injective hinj
        calc ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖z (2 * m)‖
            ≤ ∑' m : ℕ, (((2 * m : ℕ) : ℝ) + 1) ^ k * ‖z (2 * m)‖ :=
              hsum_m.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k) (norm_nonneg _))
                hsum_2m
          _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖z n‖ :=
              tsum_comp_le_tsum_of_inj (koethe_lp_one_summable_coord z k)
                (fun _ ↦ by positivity) hinj }
  let oddProjLM : S →ₗ[𝕜] S :=
    { toFun z :=
        ⟨fun m ↦ z (2 * m + 1), fun k ↦ by
          have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) :=
            fun a b h ↦ by dsimp at h; omega
          have hsub : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * ‖z (2 * m + 1)‖ :=
            ((koethe_lp_one_summable_coord z k).comp_injective hinj).of_nonneg_of_le
              (fun _ ↦ by positivity) fun m ↦ by
                have hm : ((m : ℝ) + 1) ^ k ≤ (((2 * m + 1 : ℕ) : ℝ) + 1) ^ k :=
                  pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
                exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
          have hsum_m :
              Summable fun m : ℕ ↦ ‖(rapidlyDecreasingMatrix m k : 𝕜) * z (2 * m + 1)‖ :=
            hsub.congr fun m ↦ by
              rw [rapidlyDecreasingMatrix_apply, norm_mul, RCLike.norm_ofReal,
                abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) k)]
          refine ⟨⟨fun m ↦ (rapidlyDecreasingMatrix m k : 𝕜) * z (2 * m + 1),
            (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by simpa using hsum_m)⟩,
            fun _ ↦ rfl⟩⟩
      map_add' _ _ := KoetheSpace.ext_of_forall fun _ ↦ rfl
      map_smul' _ _ := KoetheSpace.ext_of_forall fun _ ↦ rfl }
  let oddProjCLM : S →L[𝕜] S :=
    { toLinearMap := oddProjLM
      cont := WithSeminorms.continuous_of_isBounded
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix)
        oddProjLM fun k ↦ by
        refine ⟨{k}, 1, fun z ↦ ?_⟩
        rw [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        change KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k
            (oddProjLM z) ≤
          KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix k z
        rw [koethe_lp_one_seminorm_eq, koethe_lp_one_seminorm_eq]
        have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) :=
          fun a b h ↦ by dsimp at h; omega
        have hsum_m : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * ‖z (2 * m + 1)‖ :=
          koethe_lp_one_summable_coord (oddProjLM z) k
        have hsum_2m : Summable fun m : ℕ ↦ (((2 * m + 1 : ℕ) : ℝ) + 1) ^ k * ‖z (2 * m + 1)‖ :=
          (koethe_lp_one_summable_coord z k).comp_injective hinj
        calc ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖z (2 * m + 1)‖
            ≤ ∑' m : ℕ, (((2 * m + 1 : ℕ) : ℝ) + 1) ^ k * ‖z (2 * m + 1)‖ :=
              hsum_m.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k) (norm_nonneg _))
                hsum_2m
          _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖z n‖ :=
              tsum_comp_le_tsum_of_inj (koethe_lp_one_summable_coord z k)
                (fun _ ↦ by positivity) hinj }
  let toCLM : S × S →L[𝕜] S :=
    evenEmbedCLM.comp (ContinuousLinearMap.fst 𝕜 S S) +
      oddEmbedCLM.comp (ContinuousLinearMap.snd 𝕜 S S)
  let invCLM : S →L[𝕜] S × S := evenProjCLM.prod oddProjCLM
  { toFun := toCLM
    map_add' := toCLM.map_add
    map_smul' := toCLM.map_smul
    invFun := invCLM
    left_inv p := Prod.ext
      (KoetheSpace.ext_of_forall fun m ↦ by
        have he : Even (2 * m) := ⟨m, by omega⟩
        have hm : (2 * m) / 2 = m := by omega
        change (if Even (2 * m) then p.1 ((2 * m) / 2) else 0) +
          (if Even (2 * m) then 0 else p.2 ((2 * m) / 2)) = p.1 m
        simp [he, hm])
      (KoetheSpace.ext_of_forall fun m ↦ by
        have ho : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
        have hm : (2 * m + 1) / 2 = m := by omega
        change (if Even (2 * m + 1) then p.1 ((2 * m + 1) / 2) else 0) +
          (if Even (2 * m + 1) then 0 else p.2 ((2 * m + 1) / 2)) = p.2 m
        simp [ho, hm])
    right_inv z := KoetheSpace.ext_of_forall fun n ↦ by
      change (if Even n then z (2 * (n / 2)) else 0) +
        (if Even n then 0 else z (2 * (n / 2) + 1)) = z n
      by_cases hn : Even n
      · have hn2 : 2 * (n / 2) = n := by obtain ⟨m, hm⟩ := hn; omega
        simp [hn, hn2]
      · have hno : ¬ Even n := hn
        rw [Nat.not_even_iff_odd] at hn
        have hn2 : 2 * (n / 2) + 1 = n := by obtain ⟨m, hm⟩ := hn; omega
        simp [hno, hn2]
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous }

@[simp]
theorem rapidlyDecreasingProdEquiv_apply_even {𝕜 : Type*} [RCLike 𝕜]
    (p : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix ×
      KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) (m : ℕ) :
    rapidlyDecreasingProdEquiv 𝕜 p (2 * m) = p.1 m := by
  have he : Even (2 * m) := ⟨m, by omega⟩
  have hm : (2 * m) / 2 = m := by omega
  change (if Even (2 * m) then p.1 ((2 * m) / 2) else 0) +
    (if Even (2 * m) then 0 else p.2 ((2 * m) / 2)) = p.1 m
  simp [he, hm]

@[simp]
theorem rapidlyDecreasingProdEquiv_apply_odd {𝕜 : Type*} [RCLike 𝕜]
    (p : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix ×
      KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) (m : ℕ) :
    rapidlyDecreasingProdEquiv 𝕜 p (2 * m + 1) = p.2 m := by
  have ho : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
  have hm : (2 * m + 1) / 2 = m := by omega
  change (if Even (2 * m + 1) then p.1 ((2 * m + 1) / 2) else 0) +
    (if Even (2 * m + 1) then 0 else p.2 ((2 * m + 1) / 2)) = p.2 m
  simp [ho, hm]

@[simp]
theorem rapidlyDecreasingProdEquiv_symm_fst_apply {𝕜 : Type*} [RCLike 𝕜]
    (z : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) (m : ℕ) :
    ((rapidlyDecreasingProdEquiv 𝕜).symm z).1 m = z (2 * m) :=
  rfl

@[simp]
theorem rapidlyDecreasingProdEquiv_symm_snd_apply {𝕜 : Type*} [RCLike 𝕜]
    (z : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) (m : ℕ) :
    ((rapidlyDecreasingProdEquiv 𝕜).symm z).2 m = z (2 * m + 1) :=
  rfl

end KoetheProd

/-! ### 3. Schwartz difference operator and split topological extension -/

section SchwartzSplit

/-- Additive translation operator `f ↦ (u ↦ f (u + c))` on `𝓢(ℝ, ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftSchwartzCLM (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  have hbd : ∀ (k j : ℕ) (f : 𝓢(ℝ, ℂ)) (u : ℝ),
      ‖u‖ ^ k * ‖iteratedFDeriv ℝ j (fun v : ℝ ↦ f (v + c)) u‖ ≤
        2 ^ k * (SchwartzMap.seminorm ℂ k j f + |c| ^ k * SchwartzMap.seminorm ℂ 0 j f) :=
    fun k j f u ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ),
        congrFun (iteratedDeriv_comp_add_const j f c) u,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ), Real.norm_eq_abs]
      have htri : |u| ≤ |u + c| + |c| := by
        simpa [add_sub_cancel_right] using abs_sub_le (u + c) 0 c
      have hpow : |u| ^ k ≤ 2 ^ k * (|u + c| ^ k + |c| ^ k) := by
        have h1 : |u| ^ k ≤ (2 * max |u + c| |c|) ^ k :=
          pow_le_pow_left₀ (abs_nonneg u)
            (by linarith [le_max_left (|u + c|) |c|, le_max_right (|u + c|) |c|]) k
        have h2 : (max |u + c| |c|) ^ k ≤ |u + c| ^ k + |c| ^ k := by
          rcases le_total |u + c| |c| with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) k)
          · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) k)
        calc |u| ^ k ≤ (2 * max |u + c| |c|) ^ k := h1
          _ = 2 ^ k * (max |u + c| |c|) ^ k := mul_pow 2 _ k
          _ ≤ 2 ^ k * (|u + c| ^ k + |c| ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have hk := SchwartzMap.le_seminorm ℂ k j f (u + c)
      have h0 := SchwartzMap.le_seminorm ℂ 0 j f (u + c)
      simp only [pow_zero, one_mul, Real.norm_eq_abs] at hk h0
      calc |u| ^ k * ‖iteratedFDeriv ℝ j f (u + c)‖
          ≤ (2 ^ k * (|u + c| ^ k + |c| ^ k)) * ‖iteratedFDeriv ℝ j f (u + c)‖ := by gcongr
        _ = 2 ^ k * (|u + c| ^ k * ‖iteratedFDeriv ℝ j f (u + c)‖ +
              |c| ^ k * ‖iteratedFDeriv ℝ j f (u + c)‖) := by ring
        _ ≤ 2 ^ k * (SchwartzMap.seminorm ℂ k j f + |c| ^ k * SchwartzMap.seminorm ℂ 0 j f) := by
              gcongr
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun f :=
        ⟨fun u ↦ f (u + c), (f.smooth ⊤).comp (contDiff_id.add contDiff_const),
          fun k j ↦
            ⟨2 ^ k * (SchwartzMap.seminorm ℂ k j f + |c| ^ k * SchwartzMap.seminorm ℂ 0 j f),
              hbd k j f⟩⟩
      map_add' _ _ := SchwartzMap.ext fun _ ↦ rfl
      map_smul' _ _ := SchwartzMap.ext fun _ ↦ rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
      (schwartz_withSeminorms ℂ ℝ ℂ) L fun ⟨k, j⟩ ↦ by
        let Cnn : ℝ≥0 := ⟨2 ^ k * (1 + |c| ^ k), by positivity⟩
        refine ⟨{(k, j), (0, j)}, Cnn, fun f ↦ ?_⟩
        rw [Seminorm.comp_apply]
        refine SchwartzMap.seminorm_le_bound ℂ k j (L f) (by positivity) fun u ↦ ?_
        have hk : schwartzSeminormFamily ℂ ℝ ℂ (k, j) f ≤
            ({(k, j), (0, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f :=
          Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
            (Finset.mem_insert_self _ _)) f
        have h0 : schwartzSeminormFamily ℂ ℝ ℂ (0, j) f ≤
            ({(k, j), (0, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f :=
          Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) f
        have hcomb : SchwartzMap.seminorm ℂ k j f + |c| ^ k * SchwartzMap.seminorm ℂ 0 j f ≤
            ({(k, j), (0, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f +
              |c| ^ k * ({(k, j), (0, j)} : Finset (ℕ × ℕ)).sup
                (schwartzSeminormFamily ℂ ℝ ℂ) f :=
          add_le_add hk (mul_le_mul_of_nonneg_left h0 (by positivity))
        refine (hbd k j f u).trans ?_
        calc 2 ^ k * (SchwartzMap.seminorm ℂ k j f + |c| ^ k * SchwartzMap.seminorm ℂ 0 j f)
            ≤ 2 ^ k * (({(k, j), (0, j)} : Finset (ℕ × ℕ)).sup
                  (schwartzSeminormFamily ℂ ℝ ℂ) f +
                |c| ^ k * ({(k, j), (0, j)} : Finset (ℕ × ℕ)).sup
                  (schwartzSeminormFamily ℂ ℝ ℂ) f) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = (Cnn •
                ({(k, j), (0, j)} : Finset (ℕ × ℕ)).sup
                  (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
            simp only [smul_apply, NNReal.smul_def, smul_eq_mul]
            rw [show (Cnn : ℝ) = 2 ^ k * (1 + |c| ^ k) from rfl]
            ring }

@[simp]
theorem shiftSchwartzCLM_apply (c : ℝ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    shiftSchwartzCLM c f u = f (u + c) :=
  rfl

/-- Difference operator `I - T_{log γ}` on `𝓢(ℝ, ℂ)` for `γ > 1`, sending `g` to
`u ↦ g u - g (u + Real.log γ)`. -/
@[nolint defsWithUnderscore]
noncomputable def diffOpSchwartzCLM (γ : ℝ) (_hγ : 1 < γ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) - shiftSchwartzCLM (Real.log γ)

@[simp]
theorem diffOpSchwartzCLM_apply (γ : ℝ) (hγ : 1 < γ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    diffOpSchwartzCLM γ hγ f u = f u - f (u + Real.log γ) :=
  rfl

theorem diffOpSchwartzCLM_eq (γ : ℝ) (hγ : 1 < γ) (f : 𝓢(ℝ, ℂ)) :
    diffOpSchwartzCLM γ hγ f = f - shiftSchwartzCLM (Real.log γ) f :=
  rfl

/-- `periodizeSchwartzCLM γ hγ` vanishes on `range (diffOpSchwartzCLM γ hγ)`. -/
theorem periodizeSchwartzCLM_diffOpSchwartzCLM (γ : ℝ) (hγ : 1 < γ) (g : 𝓢(ℝ, ℂ)) :
    periodizeSchwartzCLM γ hγ (diffOpSchwartzCLM γ hγ g) = 0 := by
  ext u
  rw [logFun_periodizeSchwartzCLM, SmoothPosRealQuot.logFun_zero, Pi.zero_apply]
  simp_rw [diffOpSchwartzCLM_apply]
  have hbd : ∀ k : ℤ, ‖iteratedDeriv 0 g (u + (k : ℝ) * Real.log γ)‖ ≤ _ := fun k ↦
    schwartz_shift_bound γ hγ 0 g (abs_nonneg u) k le_rfl
  have hsum : Summable fun k : ℤ ↦ g (u + (k : ℝ) * Real.log γ) :=
    Summable.of_norm_bounded (summable_inv_one_add_sq_int.mul_left _) fun k ↦ by
      simpa using hbd k
  have hsh : (∑' k : ℤ, g (u + (k : ℝ) * Real.log γ + Real.log γ)) =
      ∑' k : ℤ, g (u + (k : ℝ) * Real.log γ) := by
    rw [show (fun k : ℤ ↦ g (u + (k : ℝ) * Real.log γ + Real.log γ)) =
        fun k : ℤ ↦ g (u + ((k + 1 : ℤ) : ℝ) * Real.log γ) by
      ext k; congr 1; push_cast; ring]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ g (u + (k : ℝ) * Real.log γ)
  have hsum' : Summable fun k : ℤ ↦ g (u + (k : ℝ) * Real.log γ + Real.log γ) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff.2 hsum).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      change g (u + ((k + 1 : ℤ) : ℝ) * Real.log γ) = g (u + (k : ℝ) * Real.log γ + Real.log γ)
      congr 1; push_cast; ring
  rw [hsum.tsum_sub hsum', hsh, sub_self]

/-- `diffOpSchwartzCLM γ hγ` is injective for every `γ > 1`. -/
theorem injective_diffOpSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    Function.Injective (diffOpSchwartzCLM γ hγ) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hstep : ∀ u : ℝ, g u = g (u + Real.log γ) := fun u ↦ by
    have h0 := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f u) hg
    simpa [diffOpSchwartzCLM_apply, sub_eq_zero] using h0
  have hiter : ∀ (u : ℝ) (n : ℕ), g u = g (u + (n : ℝ) * Real.log γ) := fun u n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hstep _
  ext u
  rw [zero_apply]
  have htend_abs : Tendsto (fun n : ℕ ↦ ‖u + (n : ℝ) * Real.log γ‖) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ u + (n : ℝ) * Real.log γ) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
    exact tendsto_norm_atTop_atTop.comp h1
  have hinv : Tendsto (fun n : ℕ ↦ SchwartzMap.seminorm ℂ 1 0 g / ‖u + (n : ℝ) * Real.log γ‖)
      atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop htend_abs)
  have hbd : ∀ᶠ n : ℕ in atTop,
      ‖g u‖ ≤ SchwartzMap.seminorm ℂ 1 0 g / ‖u + (n : ℝ) * Real.log γ‖ := by
    filter_upwards [htend_abs.eventually_gt_atTop (0 : ℝ)] with n hn
    rw [le_div_iff₀ hn, mul_comm, hiter u n]
    simpa using g.le_seminorm ℂ 1 0 (u + (n : ℝ) * Real.log γ)
  exact norm_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hinv hbd)
    (norm_nonneg _))

private lemma tsum_int_split_nat' {f : ℤ → ℂ} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun k ↦ if 0 ≤ k then Sum.inl k.toNat else Sum.inr (-k - 1).toNat
      left_inv := fun s ↦ by rcases s with n | n <;> simp; omega
      right_inv := fun k ↦ by by_cases hk : 0 ≤ k <;> simp [hk]; omega }
  rw [(e.tsum_eq f).symm]
  have hfe : Summable (f ∘ e) := e.summable_iff.2 hf
  simpa [e] using (hfe.comp_injective Sum.inl_injective).tsum_sum
    (hfe.comp_injective Sum.inr_injective)

private lemma summable_inv_one_add_sq_nat : Summable (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) :=
  (summable_inv_one_add_sq_int.comp_injective Nat.cast_injective).congr fun n ↦ by simp

private lemma schwartz_tail_sum_bound (f : 𝓢(ℝ, ℂ)) {T : ℝ} (hT : 0 < T) (j k : ℕ) (u : ℝ)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, |u| ≤ |a n| ∧ (n : ℝ) * T ≤ |a n|) :
    |u| ^ k * ‖∑' n : ℕ, iteratedDeriv j f (a n)‖ ≤
      ((SchwartzMap.seminorm ℂ k j f + SchwartzMap.seminorm ℂ (k + 2) j f) /
        min 1 (T ^ 2)) * ∑' n : ℕ, ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := by
  have hmin : 0 < min 1 (T ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hT)
  let M : ℝ := (SchwartzMap.seminorm ℂ k j f + SchwartzMap.seminorm ℂ (k + 2) j f) /
    min 1 (T ^ 2)
  have hM : 0 ≤ M := by positivity
  have hbd_gen : ∀ (m : ℕ) (n : ℕ),
      |u| ^ m * ‖iteratedDeriv j f (a n)‖ ≤
        ((SchwartzMap.seminorm ℂ m j f + SchwartzMap.seminorm ℂ (m + 2) j f) /
          min 1 (T ^ 2)) * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := fun m n ↦ by
    have hmin_le : min 1 (T ^ 2) * (1 + (n : ℝ) ^ 2) ≤ 1 + ((n : ℝ) * T) ^ 2 := by
      rw [mul_pow, mul_add, mul_one, mul_comm ((n : ℝ) ^ 2)]
      exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (sq_nonneg _))
    have hpow1 : |u| ^ m ≤ |a n| ^ m := pow_le_pow_left₀ (abs_nonneg u) (ha n).1 m
    have hpow2 : |u| ^ m * ((n : ℝ) * T) ^ 2 ≤ |a n| ^ (m + 2) := by
      rw [pow_add]
      exact mul_le_mul hpow1 (pow_le_pow_left₀ (by positivity) (ha n).2 2) (by positivity)
        (by positivity)
    have hpoly : (|a n| ^ m + |a n| ^ (m + 2)) * ‖iteratedDeriv j f (a n)‖ ≤
        SchwartzMap.seminorm ℂ m j f + SchwartzMap.seminorm ℂ (m + 2) j f := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ), add_mul]
      have hm := SchwartzMap.le_seminorm ℂ m j f (a n)
      have hm2 := SchwartzMap.le_seminorm ℂ (m + 2) j f (a n)
      simp only [Real.norm_eq_abs] at hm hm2
      exact add_le_add hm hm2
    have hcomb : min 1 (T ^ 2) * (1 + (n : ℝ) ^ 2) * (|u| ^ m * ‖iteratedDeriv j f (a n)‖) ≤
        SchwartzMap.seminorm ℂ m j f + SchwartzMap.seminorm ℂ (m + 2) j f := by
      calc min 1 (T ^ 2) * (1 + (n : ℝ) ^ 2) * (|u| ^ m * ‖iteratedDeriv j f (a n)‖)
          ≤ (1 + ((n : ℝ) * T) ^ 2) * (|u| ^ m * ‖iteratedDeriv j f (a n)‖) :=
            mul_le_mul_of_nonneg_right hmin_le (by positivity)
        _ = (|u| ^ m * (1 + ((n : ℝ) * T) ^ 2)) * ‖iteratedDeriv j f (a n)‖ := by ring
        _ = (|u| ^ m + |u| ^ m * ((n : ℝ) * T) ^ 2) * ‖iteratedDeriv j f (a n)‖ := by ring
        _ ≤ (|a n| ^ m + |a n| ^ (m + 2)) * ‖iteratedDeriv j f (a n)‖ :=
            mul_le_mul_of_nonneg_right (add_le_add hpow1 hpow2) (norm_nonneg _)
        _ ≤ SchwartzMap.seminorm ℂ m j f + SchwartzMap.seminorm ℂ (m + 2) j f := hpoly
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (n : ℝ) ^ 2)]
    calc |u| ^ m * ‖iteratedDeriv j f (a n)‖ * (1 + (n : ℝ) ^ 2)
        = (min 1 (T ^ 2) * (1 + (n : ℝ) ^ 2) * (|u| ^ m * ‖iteratedDeriv j f (a n)‖)) /
            min 1 (T ^ 2) := by field_simp [hmin.ne']
      _ ≤ (SchwartzMap.seminorm ℂ m j f + SchwartzMap.seminorm ℂ (m + 2) j f) / min 1 (T ^ 2) :=
          div_le_div_of_nonneg_right hcomb hmin.le
  have hsn0 : Summable fun n : ℕ ↦ ‖iteratedDeriv j f (a n)‖ :=
    (summable_inv_one_add_sq_nat.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ by simpa using hbd_gen 0 n
  have hsnk : Summable fun n : ℕ ↦ |u| ^ k * ‖iteratedDeriv j f (a n)‖ :=
    (summable_inv_one_add_sq_nat.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity) (hbd_gen k)
  calc |u| ^ k * ‖∑' n : ℕ, iteratedDeriv j f (a n)‖
      ≤ |u| ^ k * ∑' n : ℕ, ‖iteratedDeriv j f (a n)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn0) (by positivity)
    _ = ∑' n : ℕ, |u| ^ k * ‖iteratedDeriv j f (a n)‖ := tsum_mul_left.symm
    _ ≤ ∑' n : ℕ, M * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ :=
        hsnk.tsum_le_tsum (hbd_gen k) (summable_inv_one_add_sq_nat.mul_left M)
    _ = M * ∑' n : ℕ, ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := tsum_mul_left

/-- Exact kernel characterization for Schwartz periodization:
`ker (periodizeSchwartzCLM γ hγ) = range (diffOpSchwartzCLM γ hγ)`. -/
theorem ker_periodizeSchwartzCLM_eq_range_diffOpSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap =
      LinearMap.range (diffOpSchwartzCLM γ hγ).toLinearMap := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  ext f; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ periodizeSchwartzCLM_diffOpSchwartzCLM γ hγ g⟩
  have hsum_pos : ∀ (j : ℕ) (R : ℝ), 0 ≤ R →
      ∃ b : ℕ → ℝ, Summable b ∧ ∀ (n : ℕ) (u : ℝ), |u| ≤ R →
        ‖iteratedDeriv j f (u + (n : ℝ) * Real.log γ)‖ ≤ b n := fun j R hR ↦
    ⟨_, summable_inv_one_add_sq_nat.mul_left _, fun n u hu ↦ by
      simpa using schwartz_shift_bound γ hγ j f hR (n : ℤ) hu⟩
  obtain ⟨hgsmooth, hgiter⟩ := contDiff_tsum_shift f.smooth'
    (fun n : ℕ ↦ (n : ℝ) * Real.log γ) hsum_pos
  have hper_deriv_zero : ∀ j u, ∑' k : ℤ, iteratedDeriv j f (u + (k : ℝ) * Real.log γ) = 0 :=
    fun j u ↦ by
      have h1 := (periodizeSchwartz_smooth_and_deriv γ hγ f).2 j u
      have h0 : (periodizeSchwartzCLM γ hγ f).logFun = 0 :=
        congrArg SmoothPosRealQuot.logFun hf
      have h2 : (fun v ↦ ∑' k : ℤ, f (v + (k : ℝ) * Real.log γ)) =
          (periodizeSchwartzCLM γ hγ f).logFun := by
        ext v; simp [logFun_periodizeSchwartzCLM]
      rw [h2, h0] at h1
      have hz : iteratedDeriv j (0 : ℝ → ℂ) u = 0 := by cases j <;> simp
      rw [hz] at h1
      exact h1.symm
  let g : 𝓢(ℝ, ℂ) :=
    { toFun := fun u ↦ ∑' n : ℕ, f (u + (n : ℝ) * Real.log γ)
      smooth' := hgsmooth
      decay' := fun k j ↦
        ⟨((SchwartzMap.seminorm ℂ k j f + SchwartzMap.seminorm ℂ (k + 2) j f) /
            min 1 ((Real.log γ) ^ 2)) * ∑' n : ℕ, ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹, fun u ↦ by
          have hgiter' : iteratedDeriv j (fun v ↦ ∑' n : ℕ, f (v + (n : ℝ) * Real.log γ)) u =
              ∑' n : ℕ, iteratedDeriv j f (u + (n : ℝ) * Real.log γ) := hgiter j u
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ), Real.norm_eq_abs, hgiter']
          by_cases hu : 0 ≤ u
          · exact schwartz_tail_sum_bound f hT j k u (fun n ↦ u + (n : ℝ) * Real.log γ) fun n ↦ by
              rw [abs_of_nonneg (by positivity : 0 ≤ u + (n : ℝ) * Real.log γ), abs_of_nonneg hu]
              exact ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left hu⟩
          · push Not at hu
            have hsumZ : Summable fun m : ℤ ↦ iteratedDeriv j f (u + (m : ℝ) * Real.log γ) :=
              Summable.of_norm_bounded (summable_inv_one_add_sq_int.mul_left _) fun m ↦
                schwartz_shift_bound γ hγ j f (abs_nonneg u) m le_rfl
            have hsp := tsum_int_split_nat' hsumZ
            rw [hper_deriv_zero j u] at hsp
            have hneg : (∑' n : ℕ, iteratedDeriv j f (u + (n : ℝ) * Real.log γ)) =
                -(∑' n : ℕ, iteratedDeriv j f (u - ((n + 1 : ℕ) : ℝ) * Real.log γ)) := by
              simp only [Int.cast_natCast, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hsp
              exact eq_neg_of_add_eq_zero_left hsp.symm
            rw [hneg, norm_neg]
            exact schwartz_tail_sum_bound f hT j k u
              (fun n ↦ u - ((n + 1 : ℕ) : ℝ) * Real.log γ) fun n ↦ by
              have hlt : u - ((n + 1 : ℕ) : ℝ) * Real.log γ < 0 := by
                have : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.log γ := by positivity
                linarith
              rw [abs_of_neg hlt, abs_of_neg hu]
              have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
              constructor
              · linarith [show 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.log γ by positivity]
              · nlinarith [hT]⟩ }
  refine ⟨g, ?_⟩
  ext u; rw [diffOpSchwartzCLM_apply]
  obtain ⟨b, hb, hle⟩ := hsum_pos 0 |u| (abs_nonneg u)
  have hsu : Summable fun n : ℕ ↦ f (u + (n : ℝ) * Real.log γ) :=
    Summable.of_norm_bounded hb fun n ↦ by simpa using hle n u le_rfl
  have hshift_eq : (∑' n : ℕ, f (u + Real.log γ + (n : ℝ) * Real.log γ)) =
      ∑' n : ℕ, f (u + ((n + 1 : ℕ) : ℝ) * Real.log γ) :=
    tsum_congr fun n ↦ by congr 1; push_cast; ring
  change (∑' n : ℕ, f (u + (n : ℝ) * Real.log γ)) -
      (∑' n : ℕ, f (u + Real.log γ + (n : ℝ) * Real.log γ)) = f u
  rw [hshift_eq, hsu.tsum_eq_zero_add]; simp

/-- **Kernel isomorphism for `diffOpSchwartzCLM`**: `𝓢(ℝ, ℂ)` is linearly and topologically
isomorphic to `LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap`. -/
@[nolint defsWithUnderscore]
noncomputable def diffOpSchwartzEquivKerPeriodize (γ : ℝ) (hγ : 1 < γ) :
    𝓢(ℝ, ℂ) ≃L[ℂ] LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap :=
  have _ : IsFrechetSpace ℂ 𝓢(ℝ, ℂ) := SchwartzMap.isFrechetSpace
  let N := LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap
  let ι : 𝓢(ℝ, ℂ) →L[ℂ] N :=
    (diffOpSchwartzCLM γ hγ).codRestrict N fun f ↦ periodizeSchwartzCLM_diffOpSchwartzCLM γ hγ f
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    injective_diffOpSchwartzCLM γ hγ (congrArg Subtype.val h)
  have hι_surj : Function.Surjective ι := fun ⟨f, hf⟩ ↦ by
    have hmem : f ∈ LinearMap.range (diffOpSchwartzCLM γ hγ).toLinearMap := by
      rw [← ker_periodizeSchwartzCLM_eq_range_diffOpSchwartzCLM γ hγ]; exact hf
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext hg⟩
  have hclosed : IsClosed (Set.range (diffOpSchwartzCLM γ hγ)) := by
    have hr : Set.range (diffOpSchwartzCLM γ hγ) = (N : Set 𝓢(ℝ, ℂ)) := by
      ext f
      change f ∈ LinearMap.range (diffOpSchwartzCLM γ hγ).toLinearMap ↔ f ∈ N
      rw [← ker_periodizeSchwartzCLM_eq_range_diffOpSchwartzCLM γ hγ]
    rw [hr]
    exact isClosed_singleton.preimage (periodizeSchwartzCLM γ hγ).continuous
  have hhom := (diffOpSchwartzCLM γ hγ).isInjectiveTopologicalHomomorphism_of_isClosed_range
    (injective_diffOpSchwartzCLM γ hγ) hclosed
  have hι_emb : Topology.IsEmbedding ι := by
    have hcomp : (diffOpSchwartzCLM γ hγ : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) = Subtype.val ∘ ι := rfl
    exact Topology.IsEmbedding.of_comp ι.continuous continuous_subtype_val
      (hcomp ▸ hhom.isEmbedding)
  let hhomeo := hι_emb.toHomeomorphOfSurjective hι_surj
  let leq : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] N := LinearEquiv.ofBijective ι.toLinearMap ⟨hι_inj, hι_surj⟩
  { toLinearEquiv := leq
    continuous_toFun := ι.continuous
    continuous_invFun := by
      have hsymm : leq.invFun = hhomeo.symm := funext fun y ↦
        hι_inj (by
          have h1 : ι (leq.invFun y) = y := leq.right_inv y
          have h2 : ι (hhomeo.symm y) = y := hhomeo.apply_symm_apply y
          exact h1.trans h2.symm)
      change Continuous leq.invFun
      rw [hsymm]
      exact hhomeo.symm.continuous }

@[simp]
theorem diffOpSchwartzEquivKerPeriodize_apply (γ : ℝ) (hγ : 1 < γ) (f : 𝓢(ℝ, ℂ)) :
    ((diffOpSchwartzEquivKerPeriodize γ hγ f :
        LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap) : 𝓢(ℝ, ℂ)) =
      diffOpSchwartzCLM γ hγ f :=
  rfl

/-- **Split topological extension for `𝓢(ℝ, ℂ)`**: `𝓢(ℝ, ℂ)` is linearly and topologically
isomorphic to `𝓢(ℝ, ℂ) × SmoothPosRealQuot γ hγ` for every `γ > 1`. -/
@[nolint defsWithUnderscore]
noncomputable def schwartzSplitEquiv (γ : ℝ) (hγ : 1 < γ) :
    𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) × SmoothPosRealQuot γ hγ :=
  (splitEquivOfRightInverse (periodizeSchwartzCLM γ hγ) (sectionSchwartzCLM γ hγ)
      (periodizeSchwartzCLM_comp_sectionSchwartzCLM γ hγ)).trans
    ((diffOpSchwartzEquivKerPeriodize γ hγ).symm.prodCongr
      (ContinuousLinearEquiv.refl ℂ (SmoothPosRealQuot γ hγ)))

/-- Combined split-extension and Köthe `s` identification for `𝓢(ℝ, ℂ)` and
`SmoothPosRealQuot γ hγ`. -/
theorem schwartzReal_split_rapidlyDecreasing (γ : ℝ) (hγ : 1 < γ) :
    let s := KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix
    Nonempty (𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) × SmoothPosRealQuot γ hγ) ∧
      Nonempty (SmoothPosRealQuot γ hγ ≃L[ℂ] s) ∧
      Nonempty (𝓢(ℝ, ℂ) ≃L[ℂ] s) ∧
      Nonempty ((s × s) ≃L[ℂ] s) :=
  ⟨⟨schwartzSplitEquiv γ hγ⟩,
    ⟨smoothPosRealQuotEquivRapidlyDecreasing γ hγ⟩,
    ⟨schwartzRealEquivRapidlyDecreasing⟩,
    ⟨rapidlyDecreasingProdEquiv ℂ⟩⟩

end SchwartzSplit

/-! ### 4. Compact bump partition unit on $[1 - \varepsilon, \gamma + \varepsilon]$ and summary -/

section BumpUnitAndSummary

/-- Existence of a smooth bump partition unit `u₁ ∈ 𝓓_{[1 - ε, γ + ε]}(ℝ, ℂ)` (`0 < ε < 1`,
`γ > 1`) whose multiplicative periodization equals `1` everywhere (`expBasis γ hγ 0`), together
with the induced continuous `ℂ`-linear right inverse section into `𝓓_{[1 - ε, γ + ε]}(ℝ, ℂ)`. -/
theorem exists_bump_unit_Icc_one_gamma {γ ε : ℝ} (hγ : 1 < γ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let K : Compacts ℝ := ⟨Icc (1 - ε) (γ + ε), isCompact_Icc⟩
    let hK : (K : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (sub_pos.2 hε1) hx.1
    Icc 1 γ ⊆ interior (K : Set ℝ) ∧
      ∃ u₁ : 𝓓_{K}(ℝ, ℂ),
        (periodizeSupportedInCLM K hK γ hγ u₁).logFun = (fun _ ↦ 1) ∧
        periodizeSupportedInCLM K hK γ hγ u₁ = SmoothPosRealQuot.expBasis γ hγ 0 ∧
        ∃ η : SmoothPosRealQuot γ hγ →L[ℂ] 𝓓_{K}(ℝ, ℂ),
          (periodizeSupportedInCLM K hK γ hγ).comp η =
            ContinuousLinearMap.id ℂ (SmoothPosRealQuot γ hγ) := by
  intro K hK
  have hcov : IsQuotientInteriorCover (K : Set ℝ) γ :=
    isQuotientInteriorCover_zpow_smul_Icc (N := 0) hγ hε0 hε1 (by
      rintro _ ⟨t, ht, rfl⟩
      simpa [K] using ht)
  obtain ⟨u₁, hu₁⟩ := exists_supportedIn_periodize_eq_one K hK γ hγ hcov
  have hsub : Icc 1 γ ⊆ interior (K : Set ℝ) :=
    (Icc_subset_Ioo (by linarith) (by linarith)).trans
      (isOpen_Ioo.subset_interior_iff.2 Ioo_subset_Icc_self)
  have h0 : periodizeSupportedInCLM K hK γ hγ u₁ = SmoothPosRealQuot.expBasis γ hγ 0 := by
    ext u
    rw [congrFun hu₁ u, SmoothPosRealQuot.logFun_expBasis_eq_fourier, fourier_zero]
  refine ⟨hsub, u₁, hu₁, h0, sectionOfUnitSupportedInCLM K hK γ hγ u₁ hu₁,
    periodizeSupportedInCLM_comp_sectionOfUnitSupportedInCLM K hK γ hγ u₁ hu₁⟩

/-- **Unified non-vacuity and integration witness**: for `γ = 2`, `K = [1/2, 4]`, and `ε = 1/4`,
every pillar of the periodic Schauder theory holds simultaneously on concrete spaces. -/
theorem periodicSchauder_section_summary :
    let γ : ℝ := 2
    let hγ : 1 < γ := by norm_num
    let K : Compacts ℝ := ⟨Icc (1 / 2 : ℝ) 4, isCompact_Icc⟩
    let hK : (K : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
    Topology.IsClosedEmbedding (TestFunction.ofSupportedIn (E := ℝ) (F := ℂ) (n := ⊤)
        (Ω := posRealOpens) hK) ∧
      IsQuotientInteriorCover (K : Set ℝ) γ ∧
      Nontrivial 𝓓_{K}(ℝ, ℂ) ∧
      IsNuclearSpace ℂ 𝓓_{K}(ℝ, ℂ) ∧
      IsNuclearSpace ℂ (SmoothPosRealQuot γ hγ) ∧
      IsNuclearSpace ℂ (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap) ∧
      Nonempty ((𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) ≃L[ℂ]
        (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap)) ∧
      (∀ hcov : IsQuotientInteriorCover (K : Set ℝ) γ,
        IsAbsoluteSchauderBasis
          (fun m : ℤ ↦ Submodule.Quotient.mk
            (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
            (ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m)))
          (expSchwartzQuotFourierCoeffCLM γ hγ) ∧
        IsAbsoluteSchauderBasis
          (expSchwartzQuotFourierCoeffCLM γ hγ)
          (evalExpSchwartzQuotLiftedDualCLM K hK γ hγ hcov)) ∧
      (∀ (R : ℝ), 1 < R → ∀ (M : Compacts ℝ), (M : Set ℝ) = Icc R⁻¹ R →
          ∀ (hM : (M : Set ℝ) ⊆ Set.Ioi 0) (φ : 𝓓_{M}(ℝ, ℂ)),
        ∃ F : ℝ → ℂ, MemLp F 2 (mulHaarMeasure (Ioo R⁻¹ R)) ∧
          ∀ s : ℂ, (ofSupportedInExpSchwartzCLM M hM φ).mellin s =
            ∫ t in Ioo R⁻¹ R, F t * (t : ℂ) ^ s * (t : ℂ)⁻¹) ∧
      Nonempty (ExpSchwartzPosReal ≃L[ℂ] ExpSchwartzPosReal × SmoothPosRealQuot γ hγ) ∧
      Nonempty (𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) × SmoothPosRealQuot γ hγ) ∧
      Nonempty (𝓢(ℝ, ℂ) ≃L[ℂ]
        KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) := by
  intro γ hγ K hK
  have hcov : IsQuotientInteriorCover (K : Set ℝ) γ :=
    isQuotientInteriorCover_of_Icc_subset (c := 1 / 2) (d := 4) (by norm_num) hγ
      (by norm_num) Subset.rfl
  have hint : (interior (K : Set ℝ)).Nonempty :=
    ⟨1, isOpen_Ioo.subset_interior_iff.2 Ioo_subset_Icc_self ⟨by norm_num, by norm_num⟩⟩
  refine ⟨isClosedEmbedding_ofSupportedIn hK, hcov,
    nontrivial_supportedIn_of_interior_nonempty hint,
    isNuclearSpace_supportedIn K,
    isNuclearSpace_smoothPosRealQuot γ hγ,
    isNuclearSpace_expSchwartz_quot γ hγ,
    ⟨supportedInQuotEquivExpSchwartzQuotCLE K hK γ hγ hcov⟩,
    fun hcov' ↦ ⟨isAbsoluteSchauderBasis_expSchwartzQuot K hK γ hγ hcov',
      isAbsoluteSchauderBasis_strongDual_expSchwartzQuot K hK γ hγ hcov'⟩,
    fun R hR M hM_eq hM φ ↦ ?_,
    ⟨expSchwartzSplitEquiv γ hγ⟩,
    ⟨schwartzSplitEquiv γ hγ⟩,
    ⟨schwartzRealEquivRapidlyDecreasing⟩⟩
  obtain ⟨hf_diff, hgrow, hdec⟩ := mellin_ofSupportedIn_Icc_inv_forward hR M hM_eq hM φ
  refine (paleyWiener_mellin_iff hR hf_diff).2 ⟨hgrow, ?_⟩
  let g : ℝ → ℂ := fun y ↦ (ofSupportedInExpSchwartzCLM M hM φ).mellin (Complex.I * (y : ℂ))
  have hg_cont : Continuous g :=
    hf_diff.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
  obtain ⟨C₀, hC₀⟩ := hdec 0
  obtain ⟨C₂, hC₂⟩ := hdec 2
  let M₀ : ℝ := max C₀ 0
  let M₂ : ℝ := max C₂ 0
  refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr ?_
  refine (integrable_inv_one_add_sq.const_mul (M₀ * (M₀ + M₂))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have h0 : ‖g y‖ ≤ M₀ := by
    simpa only [pow_zero, one_mul] using (hC₀ y).trans (le_max_left C₀ 0)
  have h2 : y ^ 2 * ‖g y‖ ≤ M₂ := by
    have := (hC₂ y).trans (le_max_left C₂ 0)
    rwa [sq_abs] at this
  have hsum : ‖g y‖ ≤ (M₀ + M₂) * (1 + y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
    nlinarith
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  calc ‖g y‖ * ‖g y‖ ≤ M₀ * ((M₀ + M₂) * (1 + y ^ 2)⁻¹) :=
        mul_le_mul h0 hsum (norm_nonneg _) (by positivity)
    _ = M₀ * (M₀ + M₂) * (1 + y ^ 2)⁻¹ := by ring

end BumpUnitAndSummary

end PeriodicSchauder.Sec4_2_2

