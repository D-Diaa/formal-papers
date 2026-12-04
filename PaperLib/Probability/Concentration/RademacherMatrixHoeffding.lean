module

public import PaperLib.Probability.Concentration.LeverageScoreSampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Banach-Space Rademacher Symmetrization and Matrix Rademacher Hoeffding Inequalities

Establishes: (1) finite- and countable-index Banach-space Rademacher symmetrization; (2) Hermitian
matrix Rademacher Hoeffding expectation inequalities over any `RCLike` scalar field `𝕜` under
`Matrix.Norms.L2Operator`; (3) the rank-one Rudelson corollary; and (4) `Fin 2` witnesses.

Main declarations: `ProbabilityTheory.rademacher_symmetrization_finset_sublinear_le`,
`ProbabilityTheory.rademacher_symmetrization_sublinear_le`,
`Matrix.l2_opNorm_le_of_posSemidef_le`, `Matrix.rademacher_hermitian_expectation_norm_le`,
`Matrix.rademacher_hermitian_expectation_norm_le_of_norm_le`, `Matrix.isHermitian_vecMulVec_star`,
`Matrix.vecMulVec_star_sq`, `Matrix.sum_vecMulVec_star_sq_le`,
`Matrix.l2_opNorm_sum_vecMulVec_star_sq_le`, `Matrix.rademacher_rankOne_expectation_norm_le`,
`Matrix.rademacher_symm_witness_fin_two`, `Matrix.rademacher_zero_witness_fin_two`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Banach-Space Rademacher Symmetrization -/

namespace ProbabilityTheory

private lemma abs_units_int_real (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private def coordSwap {S : Type*} {m : ℕ} (ε : Fin m → ℤˣ)
    (p : (Fin m → S) × (Fin m → S)) : (Fin m → S) × (Fin m → S) :=
  (fun k ↦ if ε k = 1 then p.1 k else p.2 k, fun k ↦ if ε k = 1 then p.2 k else p.1 k)

private lemma mp_coordSwap {S : Type*} [MeasurableSpace S] {m : ℕ} (P : Fin m → Measure S)
    [∀ k, IsProbabilityMeasure (P k)] (ε : Fin m → ℤˣ) :
    MeasurePreserving (coordSwap (S := S) ε) ((Measure.pi P).prod (Measure.pi P))
      ((Measure.pi P).prod (Measure.pi P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow S S (Fin m)
  let f (k : Fin m) : S × S → S × S := if ε k = 1 then id else Prod.swap
  have mp_f (k : Fin m) : MeasurePreserving (f k) ((P k).prod (P k)) ((P k).prod (P k)) :=
    if h : ε k = 1 then by simpa [f, h] using MeasurePreserving.id _
    else by simpa [f, h] using Measure.measurePreserving_swap
  have hcomp : (e1 ∘ (fun (z : Fin m → S × S) k ↦ f k (z k)) ∘ e1.symm) = coordSwap ε := by
    ext p k <;> by_cases h : ε k = 1 <;> simp [e1, f, coordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [← hcomp]
  exact (measurePreserving_arrowProdEquivProdArrow S S (Fin m) P P).comp
    ((measurePreserving_pi _ _ mp_f).comp
      (measurePreserving_arrowProdEquivProdArrow S S (Fin m) P P).symm)

private lemma coordSwap_sub_eq_rademacher {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (g : S → E) (ε : Fin m → ℤˣ) (p : (Fin m → S) × (Fin m → S)) :
    ∑ k : Fin m, (g ((coordSwap ε p).1 k) - g ((coordSwap ε p).2 k)) =
      (∑ k : Fin m, ((ε k : ℤ) : ℝ) • g (p.1 k)) -
        (∑ k : Fin m, ((ε k : ℤ) : ℝ) • g (p.2 k)) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Int.units_eq_one_or (ε k) with h | h <;> simp [coordSwap, h, sub_eq_neg_add, add_comm]

private lemma measurable_sup'_real {β ι : Type*} [MeasurableSpace β] (ℱ : Finset ι)
    (hℱ : ℱ.Nonempty) (f : ι → β → ℝ) (hf : ∀ j ∈ ℱ, Measurable (f j)) :
    Measurable (fun x ↦ ℱ.sup' hℱ fun j ↦ f j x) := by
  classical
  induction hℱ using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hf a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma integrable_of_measurable_norm_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {f : β → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private lemma sup'_norm_sum_le {ι E : Type*} [NormedAddCommGroup E] (ℱ : Finset ι)
    (hℱ : ℱ.Nonempty) {m : ℕ} (f : ι → Fin m → E) {C : ℝ}
    (hf : ∀ j ∈ ℱ, ∀ k, ‖f j k‖ ≤ C) :
    ‖ℱ.sup' hℱ (fun j ↦ ‖∑ k : Fin m, f j k‖)‖ ≤ (m : ℝ) * C := by
  obtain ⟨j₀, hj₀, hsup⟩ := ℱ.exists_mem_eq_sup' hℱ fun j ↦ ‖∑ k : Fin m, f j k‖
  rw [Real.norm_of_nonneg (hsup ▸ norm_nonneg _), hsup]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin m, ‖f j₀ k‖ ≤ ∑ _ : Fin m, C := Finset.sum_le_sum fun k _ ↦ hf j₀ hj₀ k
    _ = (m : ℝ) * C := by simp

private lemma norm_integral_le_bound {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → S} (hX : Measurable X) {g : S → E}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : ‖∫ ω, g (X ω) ∂μ‖ ≤ C :=
  (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_of_measurable_norm_le (hg.comp hX).norm fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC (X ω))
    (integrable_const C) fun ω ↦ hC (X ω)).trans_eq (by simp))

private lemma rad_sum_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : Fin m → E) (ε : Fin m → ℤˣ) {C : ℝ} (hf : ∀ k, ‖f k‖ ≤ C) :
    ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • f k‖ ≤ (m : ℝ) * C := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin m, ‖((ε k : ℤ) : ℝ) • f k‖
      ≤ ∑ _ : Fin m, C := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_units_int_real, one_mul]; exact hf k
    _ = (m : ℝ) * C := by simp

private lemma tendsto_finset_sup'_iSup {ι : Type*} [DecidableEq ι] [Nonempty ι] (u : ℕ → ι)
    (hu : Function.Surjective u) (f : ι → ℝ) (hbdd : BddAbove (range f)) :
    Tendsto (fun q ↦ ((Finset.range (q + 1)).image u).sup'
      (Finset.nonempty_range_add_one.image u) f) atTop (𝓝 (⨆ j, f j)) := by
  let S (q : ℕ) : Finset ι := (Finset.range (q + 1)).image u
  have hS (q : ℕ) : (S q).Nonempty := Finset.nonempty_range_add_one.image u
  have hmono : Monotone fun q ↦ (S q).sup' (hS q) f := fun _ _ hab ↦ Finset.sup'_mono f
    (Finset.image_subset_image <| Finset.range_mono <| Nat.add_le_add_right hab 1) _
  have hle (q : ℕ) : (S q).sup' (hS q) f ≤ ⨆ j, f j :=
    (Finset.sup'_le_iff _ _).mpr fun j _ ↦ le_ciSup hbdd j
  have hsup : ⨆ q, (S q).sup' (hS q) f = ⨆ j, f j :=
    le_antisymm (ciSup_le hle) <| ciSup_le fun j ↦ by
      obtain ⟨q, rfl⟩ := hu j
      exact (Finset.le_sup' f (Finset.mem_image_of_mem u
        (Finset.mem_range.mpr (Nat.lt_succ_self q)))).trans
          (le_ciSup ⟨⨆ k, f k, by rintro _ ⟨k, rfl⟩; exact hle k⟩ q)
  rw [← hsup]; exact tendsto_atTop_ciSup hmono ⟨⨆ k, f k, by rintro _ ⟨k, rfl⟩; exact hle k⟩

/-- **Finite-class Banach-space Rademacher symmetrization**: for mutually independent random
variables `X : Fin m → Ω → S` and a finite nonempty family `ℱ : Finset ι` of bounded measurable
maps `g : ι → S → E` into a separable complete real Banach space,
`∫ ω, ℱ.sup' hℱ (fun j ↦ ‖∑ k, (g j (X k ω) - ∫ ω', g j (X k ω') ∂μ)‖) ∂μ ≤`
`2 * (𝔼 ε : Fin m → ℤˣ, ∫ ω, ℱ.sup' hℱ (fun j ↦ ‖∑ k, ((ε k : ℤ) : ℝ) • g j (X k ω)‖) ∂μ)`. -/
theorem rademacher_symmetrization_finset_sublinear_le {Ω S ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {X : Fin m → Ω → S} (hX_meas : ∀ k, Measurable (X k)) (hX_ind : iIndepFun X μ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Finset ι) (hℱ : ℱ.Nonempty) {g : ι → S → E} (hg_meas : ∀ j ∈ ℱ, Measurable (g j))
    {B : ℝ} (hg_bdd : ∀ j ∈ ℱ, ∀ x, ‖g j x‖ ≤ B) :
    ∫ ω, ℱ.sup' hℱ (fun j ↦ ‖∑ k : Fin m, (g j (X k ω) - ∫ ω', g j (X k ω') ∂μ)‖) ∂μ ≤
      2 * (𝔼 ε : Fin m → ℤˣ,
        ∫ ω, ℱ.sup' hℱ (fun j ↦ ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • g j (X k ω)‖) ∂μ) := by
  let B₀ : ℝ := max B 0
  have hg_bdd₀ (j : ι) (hj : j ∈ ℱ) (x : S) : ‖g j x‖ ≤ B₀ :=
    (hg_bdd j hj x).trans (le_max_left B 0)
  let P : Fin m → Measure S := fun k ↦ μ.map (X k)
  have hP (k : Fin m) : IsProbabilityMeasure (P k) :=
    ⟨by rw [Measure.map_apply (hX_meas k) .univ, preimage_univ, measure_univ]⟩
  let ν : Measure (Fin m → S) := Measure.pi P
  have hmp : MeasurePreserving (fun ω k ↦ X k ω) μ ν := ⟨Measurable.of_eval hX_meas,
    (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hX_meas k).aemeasurable).mp hX_ind⟩
  let meanVec (j : ι) (k : Fin m) : E := ∫ ω', g j (X k ω') ∂μ
  have hmean_eq (j : ι) (hj : j ∈ ℱ) (k : Fin m) : meanVec j k = ∫ y', g j (y' k) ∂ν := by
    have hm := integral_map (μ := μ) (φ := fun ω k ↦ X k ω)
      hmp.measurable.aemeasurable ((hg_meas j hj).comp (measurable_pi_apply k)).aestronglyMeasurable
    rw [hmp.map_eq] at hm; exact hm.symm
  have hgy_int (j : ι) (hj : j ∈ ℱ) (k : Fin m) : Integrable (fun y' : Fin m → S ↦ g j (y' k)) ν :=
    Integrable.of_bound ((hg_meas j hj).comp (measurable_pi_apply k)).aestronglyMeasurable B₀
      (ae_of_all _ fun y' ↦ hg_bdd₀ j hj (y' k))
  let lhsFn (x : Fin m → S) : ℝ := ℱ.sup' hℱ fun j ↦ ‖∑ k : Fin m, (g j (x k) - meanVec j k)‖
  let diffSup (p : (Fin m → S) × (Fin m → S)) : ℝ :=
    ℱ.sup' hℱ fun j ↦ ‖∑ k : Fin m, (g j (p.1 k) - g j (p.2 k))‖
  let radSup (ε : Fin m → ℤˣ) (x : Fin m → S) : ℝ :=
    ℱ.sup' hℱ fun j ↦ ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • g j (x k)‖
  have hlhs_meas : Measurable lhsFn := measurable_sup'_real ℱ hℱ _ fun j hj ↦
    (Finset.measurable_sum _ fun k _ ↦
      ((hg_meas j hj).comp (measurable_pi_apply k)).sub_const (meanVec j k)).norm
  have hdiff_meas : Measurable diffSup := measurable_sup'_real ℱ hℱ _ fun j hj ↦
    (Finset.measurable_sum _ fun k _ ↦
      ((hg_meas j hj).comp ((measurable_pi_apply k).comp measurable_fst)).sub
      ((hg_meas j hj).comp ((measurable_pi_apply k).comp measurable_snd))).norm
  have hrad_meas (ε : Fin m → ℤˣ) : Measurable (radSup ε) :=
    measurable_sup'_real ℱ hℱ _ fun j hj ↦ (Finset.measurable_sum _ fun k _ ↦
      ((hg_meas j hj).comp (measurable_pi_apply k)).const_smul ((ε k : ℤ) : ℝ)).norm
  have hlhs_int : Integrable lhsFn ν := integrable_of_measurable_norm_le hlhs_meas fun x ↦
    sup'_norm_sum_le ℱ hℱ (fun j k ↦ g j (x k) - meanVec j k) fun j hj k ↦ (norm_sub_le _ _).trans
      ((add_le_add (hg_bdd₀ j hj (x k))
        (norm_integral_le_bound μ (hX_meas k) (hg_meas j hj) (hg_bdd₀ j hj))).trans_eq
        (two_mul B₀).symm)
  have hdiff_int : Integrable diffSup (ν.prod ν) :=
    integrable_of_measurable_norm_le hdiff_meas fun p ↦
      sup'_norm_sum_le ℱ hℱ (fun j k ↦ g j (p.1 k) - g j (p.2 k)) fun j hj k ↦
        (norm_sub_le _ _).trans
          ((add_le_add (hg_bdd₀ j hj (p.1 k)) (hg_bdd₀ j hj (p.2 k))).trans_eq (two_mul B₀).symm)
  have hrad_int (ε : Fin m → ℤˣ) : Integrable (radSup ε) ν :=
    integrable_of_measurable_norm_le (hrad_meas ε) fun x ↦
      sup'_norm_sum_le ℱ hℱ (fun j k ↦ ((ε k : ℤ) : ℝ) • g j (x k)) fun j hj k ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_units_int_real, one_mul]; exact hg_bdd₀ j hj (x k)
  have hdesym : ∫ x, lhsFn x ∂ν ≤ ∫ p, diffSup p ∂(ν.prod ν) := by
    refine (integral_mono_ae hlhs_int hdiff_int.integral_prod_left ?_).trans_eq
      (integral_prod diffSup hdiff_int).symm
    filter_upwards [hdiff_int.prod_right_ae] with x hx_int
    refine (Finset.sup'_le_iff hℱ _).mpr fun j hj ↦ ?_
    have hsum_eq : ∑ k : Fin m, (g j (x k) - meanVec j k) =
        ∫ y', ∑ k : Fin m, (g j (x k) - g j (y' k)) ∂ν := by
      rw [integral_finsetSum Finset.univ (f := fun k (y' : Fin m → S) ↦ g j (x k) - g j (y' k))
        fun k _ ↦ (integrable_const _).sub (hgy_int j hj k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_sub (integrable_const _) (hgy_int j hj k), integral_const, probReal_univ,
        one_smul, hmean_eq j hj k]
    rw [hsum_eq]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_of_measurable_norm_le (C := (m : ℝ) * (2 * B₀))
        ((Finset.measurable_sum _ fun k _ ↦ measurable_const.sub
          ((hg_meas j hj).comp (measurable_pi_apply k))).norm) fun y' ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ k : Fin m, ‖g j (x k) - g j (y' k)‖
              ≤ ∑ _ : Fin m, (2 * B₀) := Finset.sum_le_sum fun k _ ↦
                (norm_sub_le _ _).trans (by linarith [hg_bdd₀ j hj (x k), hg_bdd₀ j hj (y' k)])
            _ = (m : ℝ) * (2 * B₀) := by simp)
      hx_int fun y' ↦ Finset.le_sup' (fun j' ↦ ‖∑ k : Fin m, (g j' (x k) - g j' (y' k))‖) hj)
  have hswap_le (ε : Fin m → ℤˣ) : ∫ p, diffSup p ∂(ν.prod ν) ≤ 2 * ∫ x, radSup ε x ∂ν := by
    have hmp_sw := mp_coordSwap P ε
    have hi1 := (hrad_int ε).comp_fst ν
    have hi2 := (hrad_int ε).comp_snd ν
    rw [← hmp_sw.map_eq,
      integral_map hmp_sw.measurable.aemeasurable hdiff_meas.aestronglyMeasurable]
    refine (integral_mono (hmp_sw.integrable_comp_of_integrable hdiff_int) (hi1.add hi2)
      fun p ↦ ?_).trans_eq ?_
    · refine (Finset.sup'_le_iff hℱ _).mpr fun j hj ↦ ?_
      rw [coordSwap_sub_eq_rademacher (g j) ε p]
      exact (norm_sub_le _ _).trans (add_le_add
        (Finset.le_sup' (fun j' ↦ ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • g j' (p.1 k)‖) hj)
        (Finset.le_sup' (fun j' ↦ ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • g j' (p.2 k)‖) hj))
    · change ∫ p : (Fin m → S) × (Fin m → S), (radSup ε p.1 + radSup ε p.2) ∂(ν.prod ν) =
        2 * ∫ x, radSup ε x ∂ν
      rw [integral_add hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]
      simp [integral_const, two_mul]
  have havg : ∫ p, diffSup p ∂(ν.prod ν) ≤ 2 * (𝔼 ε : Fin m → ℤˣ, ∫ x, radSup ε x ∂ν) := by
    simpa only [← Finset.mul_expect] using Finset.le_expect Finset.univ_nonempty
      fun ε (_ : ε ∈ Finset.univ) ↦ hswap_le ε
  have map_int {f : (Fin m → S) → ℝ} (hf : Measurable f) :
      ∫ ω, f (fun k ↦ X k ω) ∂μ = ∫ x, f x ∂ν := by
    have hm := integral_map (μ := μ) (φ := fun ω k ↦ X k ω)
      hmp.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hmp.map_eq] at hm; exact hm.symm
  simpa only [lhsFn, radSup, ← map_int hlhs_meas, ← fun ε ↦ map_int (hrad_meas ε)] using
    hdesym.trans havg

/-- **Countable Banach-space Rademacher symmetrization**: for mutually independent random
variables `X : Fin m → Ω → S` and a countable nonempty family `g : ι → S → E` of uniformly bounded
measurable maps into a separable complete real Banach space,
`∫ ω, (⨆ j, ‖∑ k, (g j (X k ω) - ∫ ω', g j (X k ω') ∂μ)‖) ∂μ ≤`
`2 * (𝔼 ε : Fin m → ℤˣ, ∫ ω, (⨆ j, ‖∑ k, ((ε k : ℤ) : ℝ) • g j (X k ω)‖) ∂μ)`. -/
theorem rademacher_symmetrization_sublinear_le {Ω S ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {X : Fin m → Ω → S} (hX_meas : ∀ k, Measurable (X k)) (hX_ind : iIndepFun X μ)
    [Countable ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : ι → S → E} (hg_meas : ∀ j, Measurable (g j)) {B : ℝ} (hg_bdd : ∀ j x, ‖g j x‖ ≤ B) :
    ∫ ω, (⨆ j : ι, ‖∑ k : Fin m, (g j (X k ω) - ∫ ω', g j (X k ω') ∂μ)‖) ∂μ ≤
      2 * (𝔼 ε : Fin m → ℤˣ,
        ∫ ω, (⨆ j : ι, ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • g j (X k ω)‖) ∂μ) := by
  classical
  let B₀ : ℝ := max B 0
  have hg_bdd₀ (j : ι) (x : S) : ‖g j x‖ ≤ B₀ := (hg_bdd j x).trans (le_max_left B 0)
  have hZ_diff_b (j : ι) (x : S) (k : Fin m) : ‖g j x - ∫ ω', g j (X k ω') ∂μ‖ ≤ 2 * B₀ :=
    (norm_sub_le _ _).trans ((add_le_add (hg_bdd₀ j x)
      (norm_integral_le_bound μ (hX_meas k) (hg_meas j) (hg_bdd₀ j))).trans_eq (two_mul B₀).symm)
  obtain ⟨u, hu⟩ := exists_surjective_nat ι
  let sm (q : ℕ) : Finset ι := (Finset.range (q + 1)).image u
  have hsm (q : ℕ) : (sm q).Nonempty := Finset.nonempty_range_add_one.image u
  let Zq (q : ℕ) (ω : Ω) : ℝ :=
    (sm q).sup' (hsm q) fun j ↦ ‖∑ k : Fin m, (g j (X k ω) - ∫ ω', g j (X k ω') ∂μ)‖
  let Z (ω : Ω) : ℝ := ⨆ j : ι, ‖∑ k : Fin m, (g j (X k ω) - ∫ ω', g j (X k ω') ∂μ)‖
  let R (ε : Fin m → ℤˣ) (ω : Ω) : ℝ := ⨆ j : ι, ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • g j (X k ω)‖
  have hZ_bdd (ω : Ω) :
      BddAbove (range fun j : ι ↦ ‖∑ k : Fin m, (g j (X k ω) - ∫ ω', g j (X k ω') ∂μ)‖) := by
    refine ⟨(m : ℝ) * (2 * B₀), ?_⟩; rintro _ ⟨j, rfl⟩
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin m, ‖g j (X k ω) - ∫ ω', g j (X k ω') ∂μ‖
        ≤ ∑ _ : Fin m, (2 * B₀) := Finset.sum_le_sum fun k _ ↦ hZ_diff_b j (X k ω) k
      _ = (m : ℝ) * (2 * B₀) := by simp
  have htend : Tendsto (fun q ↦ ∫ ω, Zq q ω ∂μ) atTop (𝓝 (∫ ω, Z ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (m : ℝ) * (2 * B₀))
      (fun q ↦ (measurable_sup'_real (sm q) (hsm q) _ fun j _ ↦ (Finset.measurable_sum _
        fun k _ ↦ ((hg_meas j).comp (hX_meas k)).sub_const _).norm).aestronglyMeasurable)
      (integrable_const _) (fun q ↦ ae_of_all _ fun ω ↦ sup'_norm_sum_le (sm q) (hsm q)
        (fun j k ↦ g j (X k ω) - ∫ ω', g j (X k ω') ∂μ) fun j _ k ↦ hZ_diff_b j (X k ω) k)
      (ae_of_all _ fun ω ↦ tendsto_finset_sup'_iSup u hu _ (hZ_bdd ω))
  have hR_bdd (ε : Fin m → ℤˣ) (ω : Ω) :
      BddAbove (range fun j : ι ↦ ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • g j (X k ω)‖) :=
    ⟨(m : ℝ) * B₀, by rintro _ ⟨j, rfl⟩; exact rad_sum_norm_le _ ε fun k ↦ hg_bdd₀ j (X k ω)⟩
  have hR_int (ε : Fin m → ℤˣ) : Integrable (R ε) μ := integrable_of_measurable_norm_le
    (Measurable.iSup fun j ↦
      (Finset.measurable_sum _ fun k _ ↦ ((hg_meas j).comp (hX_meas k)).const_smul _).norm)
    fun ω ↦ by
      obtain ⟨j₀⟩ := ‹Nonempty ι›
      rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_ciSup (hR_bdd ε ω) j₀))]
      exact ciSup_le fun j ↦ rad_sum_norm_le _ ε fun k ↦ hg_bdd₀ j (X k ω)
  have hstep (q : ℕ) : ∫ ω, Zq q ω ∂μ ≤ 2 * (𝔼 ε : Fin m → ℤˣ, ∫ ω, R ε ω ∂μ) := by
    refine (rademacher_symmetrization_finset_sublinear_le hX_meas hX_ind (sm q) (hsm q)
      (fun j _ ↦ hg_meas j) (fun j _ ↦ hg_bdd j)).trans
      (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun ε _ ↦ ?_) zero_le_two)
    refine integral_mono (integrable_of_measurable_norm_le (measurable_sup'_real (sm q) (hsm q) _
      fun j _ ↦ (Finset.measurable_sum _ fun k _ ↦
        ((hg_meas j).comp (hX_meas k)).const_smul _).norm)
      fun ω ↦ sup'_norm_sum_le (sm q) (hsm q) (fun j k ↦ ((ε k : ℤ) : ℝ) • g j (X k ω))
        fun j _ k ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_units_int_real, one_mul]; exact hg_bdd₀ j (X k ω))
      (hR_int ε) fun ω ↦ (Finset.sup'_le_iff (hsm q) _).mpr fun j _ ↦ le_ciSup (hR_bdd ε ω) j
  exact le_of_tendsto htend (Eventually.of_forall hstep)

end ProbabilityTheory

/-! ### 2. Hermitian Matrix Rademacher Hoeffding Inequality -/

namespace Matrix

private lemma isHermitian_smul_real_rad {𝕜 d : Type*} [RCLike 𝕜] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma isHermitian_finsetSum_rad {𝕜 d ι : Type*} [RCLike 𝕜] {s : Finset ι}
    {f : ι → Matrix d d 𝕜} (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero hf

private lemma isHermitian_eigenvalue_le_norm {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) (i : d) : hA.eigenvalues i ≤ ‖A‖ := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i))

private lemma isHermitian_le_norm_smul_one {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) : A ≤ ‖A‖ • (1 : Matrix d d 𝕜) := by
  have hf := A.finite_real_spectrum
  nth_rw 1 [← cfc_id' ℝ A hA.isSelfAdjoint]
  rw [show ‖A‖ • (1 : Matrix d d 𝕜) = cfc (fun _ : ℝ ↦ ‖A‖) A by
    rw [cfc_const ‖A‖ A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
  refine cfc_mono (fun x hx ↦ ?_) (hf.continuousOn _) (hf.continuousOn _)
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact isHermitian_eigenvalue_le_norm hA i

/-- **Loewner monotonicity of the Euclidean operator norm** for positive semidefinite matrices
over any `RCLike` scalar field `𝕜`. -/
theorem l2_opNorm_le_of_posSemidef_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A B : Matrix d d 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  by_cases hd : IsEmpty d
  · have : IsEmpty d := hd; rw [Subsingleton.elim A 0, Subsingleton.elim B 0]
  have : Nonempty d := not_isEmpty_iff.mp hd
  have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hA
  have hA_le : A ≤ ‖B‖ • (1 : Matrix d d 𝕜) := hAB.trans (isHermitian_le_norm_smul_one
    (Matrix.nonneg_iff_posSemidef.mp (hA.trans hAB)).isHermitian)
  rw [hA_psd.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i₀, hi₀⟩ := hA_psd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi₀]
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (hA_psd.isHermitian.eigenvectorBasis i₀)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hA_psd.isHermitian.eigenvectorBasis.norm_eq_one i₀,
    dotProduct_comm] at hi
  have h1 : RCLike.re (star (hA_psd.isHermitian.eigenvectorBasis i₀).ofLp ⬝ᵥ
      (hA_psd.isHermitian.eigenvectorBasis i₀).ofLp) = 1 := by
    simpa only [one_pow, RCLike.ofReal_one, RCLike.one_re] using congrArg RCLike.re hi
  simpa only [sub_mulVec, smul_mulVec, one_mulVec, hA_psd.isHermitian.mulVec_eigenvectorBasis i₀,
    dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re, h1, mul_one, sub_nonneg] using
    (Matrix.le_iff.mp hA_le).re_dotProduct_nonneg (hA_psd.isHermitian.eigenvectorBasis i₀).ofLp

private lemma rademacher_hermitian_mgf_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {H : Matrix d d 𝕜} (hH : H.IsHermitian) (θ : ℝ) :
    let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
    (1 / 2 : ℝ) • (exp (θ • H) + exp (-(θ • H))) ≤ exp ((θ ^ 2 / 2 : ℝ) • H ^ 2) := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hf := H.finite_real_spectrum; have hH2 : (H ^ 2).IsHermitian := hH.pow 2
  have h_lhs : (1 / 2 : ℝ) • (exp (θ • H) + exp (-(θ • H))) =
      cfc (fun x : ℝ ↦ Real.cosh (θ * x)) H := by
    rw [← neg_smul θ H,
      ← CFC.real_exp_eq_normedSpace_exp (isHermitian_smul_real_rad hH θ).isSelfAdjoint,
      ← CFC.real_exp_eq_normedSpace_exp (isHermitian_smul_real_rad hH (-θ)).isSelfAdjoint,
      ← cfc_comp_smul θ Real.exp H Real.continuous_exp.continuousOn hH.isSelfAdjoint,
      ← cfc_comp_smul (-θ) Real.exp H Real.continuous_exp.continuousOn hH.isSelfAdjoint,
      ← cfc_add H _ _ (hf.continuousOn _) (hf.continuousOn _),
      ← cfc_const_mul (1 / 2 : ℝ) _ H (hf.continuousOn _)]
    exact cfc_congr fun x _ ↦ by simp only [smul_eq_mul, Real.cosh_eq, neg_mul]; ring
  have h_rhs : exp ((θ ^ 2 / 2 : ℝ) • H ^ 2) =
      cfc (fun x : ℝ ↦ Real.exp ((θ ^ 2 / 2) * x ^ 2)) H := by
    rw [← CFC.real_exp_eq_normedSpace_exp (isHermitian_smul_real_rad hH2 _).isSelfAdjoint,
      ← cfc_comp_smul (θ ^ 2 / 2) Real.exp (H ^ 2) Real.continuous_exp.continuousOn
        hH2.isSelfAdjoint]
    simp_rw [smul_eq_mul]
    exact (cfc_comp_pow (fun y : ℝ ↦ Real.exp ((θ ^ 2 / 2) * y)) 2 H
      (Real.continuous_exp.comp (continuous_const_mul (θ ^ 2 / 2))).continuousOn
      hH.isSelfAdjoint).symm
  rw [h_lhs, h_rhs]
  exact cfc_mono (fun x _ ↦ (Real.cosh_le_exp_half_sq (θ * x)).trans_eq (by ring_nf))
    (hf.continuousOn _) (hf.continuousOn _)

private lemma re_trace_exp_smul_eq_sum_rad {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
    RCLike.re (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  rw [← CFC.real_exp_eq_normedSpace_exp (isHermitian_smul_real_rad hA θ).isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

private lemma exp_mul_l2_opNorm_le_re_trace_exp_add {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [Nonempty d] {A : Matrix d d 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
    Real.exp (θ * ‖A‖) ≤ RCLike.re (exp (θ • A)).trace + RCLike.re (exp (θ • (-A))).trace := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  rw [hA.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
  have hle := hA.minEigenvalue_le_maxEigenvalue
  have hmax_eq : max |hA.minEigenvalue| |hA.maxEigenvalue| =
      max hA.maxEigenvalue hA.neg.maxEigenvalue := by
    rw [hA.maxEigenvalue_neg]
    rcases le_total 0 hA.minEigenvalue with hmin | hmin
    · rw [abs_of_nonneg hmin, abs_of_nonneg (hmin.trans hle), max_eq_right hle,
        max_eq_left (by linarith)]
    · rcases le_total 0 hA.maxEigenvalue with hmax | hmax
      · rw [abs_of_nonpos hmin, abs_of_nonneg hmax, max_comm]
      · rw [abs_of_nonpos hmin, abs_of_nonpos hmax, max_eq_left (by linarith),
          max_eq_right (by linarith)]
  have hnn {B : Matrix d d 𝕜} (hB : B.IsHermitian) : 0 ≤ RCLike.re (exp (θ • B)).trace := by
    rw [re_trace_exp_smul_eq_sum_rad hB θ]; exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  rw [hmax_eq]
  rcases le_total hA.neg.maxEigenvalue hA.maxEigenvalue with hcase | hcase
  · rw [max_eq_left hcase, re_trace_exp_smul_eq_sum_rad hA θ]
    obtain ⟨i₀, hi₀⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact le_add_of_le_of_nonneg (hi₀ ▸ Finset.single_le_sum (f := fun i : d ↦
      Real.exp (θ * hA.eigenvalues i)) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
      (hnn hA.neg)
  · rw [max_eq_right hcase, re_trace_exp_smul_eq_sum_rad hA.neg θ]
    obtain ⟨i₀, hi₀⟩ := hA.neg.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact le_add_of_nonneg_of_le (hnn hA) (hi₀ ▸ Finset.single_le_sum (f := fun i : d ↦
      Real.exp (θ * hA.neg.eigenvalues i)) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))

private lemma ae_rademacherPi {m : ℕ} :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin m ↦ rademacherMeasure), ∀ j : Fin m, ω j = 1 ∨ ω j = -1 :=
  ae_all_iff.mpr fun j ↦
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure ((measurePreserving_eval _ j).map_eq)

private lemma expect_units_eq_integral_rademacherPi :
    ∀ (m : ℕ) (f : (Fin m → ℝ) → ℝ), Continuous f →
      𝔼 ε : Fin m → ℤˣ, f (fun k ↦ ((ε k : ℤ) : ℝ)) =
        ∫ ω : Fin m → ℝ, f ω ∂(Measure.pi fun _ : Fin m ↦ rademacherMeasure)
  | 0, f, _ => by
    have heq : 𝔼 ε : Fin 0 → ℤˣ, f (fun k ↦ ((ε k : ℤ) : ℝ)) = f ![] := by
      rw [Finset.expect_eq_sum_div_card, Fintype.sum_unique, Finset.card_univ, Fintype.card_unique,
        Nat.cast_one, div_one]; exact congrArg f (Subsingleton.elim _ ![])
    rw [heq, show (fun ω : Fin 0 → ℝ ↦ f ω) = fun _ ↦ f ![] from
      funext fun ω ↦ congrArg f (Subsingleton.elim ω ![]), integral_const, probReal_univ, one_smul]
  | m + 1, f, hf => by
    let μ' : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ rademacherMeasure
    have hcons_cont : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
        f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)) := hf.comp (continuous_pi fun i ↦
      Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i)
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun ε : Fin (m + 1) → ℤˣ ↦ ‖f (fun k ↦ ((ε k : ℤ) : ℝ))‖
    have bnd_of {a : ℝ} (ha : a = 1 ∨ a = -1) {w : Fin m → ℝ}
        (hw : ∀ j : Fin m, w j = 1 ∨ w j = -1) : ‖f (Fin.cons (α := fun _ ↦ ℝ) a w)‖ ≤ C := by
      let ε : Fin (m + 1) → ℤˣ := fun k ↦ if Fin.cons (α := fun _ ↦ ℝ) a w k = 1 then 1 else -1
      have hω : Fin.cons (α := fun _ ↦ ℝ) a w = fun k ↦ ((ε k : ℤ) : ℝ) := funext fun k ↦
        Fin.cases (by rcases ha with h | h <;> simp [ε, h, show (-1 : ℝ) ≠ 1 by norm_num])
          (fun j ↦ by rcases hw j with h | h <;> simp [ε, h, show (-1 : ℝ) ≠ 1 by norm_num]) k
      exact hω ▸ Finset.le_sup' (fun δ : Fin (m + 1) → ℤˣ ↦ ‖f (fun k ↦ ((δ k : ℤ) : ℝ))‖)
        (Finset.mem_univ ε)
    have hF_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2))
        (rademacherMeasure.prod μ') := Integrable.of_bound hcons_cont.aestronglyMeasurable C <| by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id),
        Measure.quasiMeasurePreserving_snd.ae ae_rademacherPi] with p hp1 hp2
      exact bnd_of hp1 hp2
    have hcont_c (c : ℝ) : Continuous (fun w : Fin m → ℝ ↦ f (Fin.cons (α := fun _ ↦ ℝ) c w)) :=
      hcons_cont.comp (continuous_const.prodMk continuous_id)
    have hint_c (c : ℝ) (hc : c = 1 ∨ c = -1) :
        Integrable (fun w ↦ f (Fin.cons (α := fun _ ↦ ℝ) c w)) μ' := Integrable.of_bound
      (hcont_c c).aestronglyMeasurable C (ae_rademacherPi.mono fun _ hw ↦ bnd_of hc hw)
    have hrhs_eq : ∫ ω : Fin (m + 1) → ℝ, f ω ∂(Measure.pi fun _ ↦ rademacherMeasure) =
        (1 / 2 : ℝ) * (∫ w, f (Fin.cons (α := fun _ ↦ ℝ) (-1) w) ∂μ') +
          (1 / 2 : ℝ) * (∫ w, f (Fin.cons (α := fun _ ↦ ℝ) 1 w) ∂μ') := by
      rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons rademacherMeasure f hF_int]
      simp_rw [integral_rademacherMeasure, smul_eq_mul]
      rw [integral_add ((hint_c (-1) (.inr rfl)).const_mul _)
        ((hint_c 1 (.inl rfl)).const_mul _), integral_const_mul, integral_const_mul]
    let e : (ℤˣ × (Fin m → ℤˣ)) ≃ (Fin (m + 1) → ℤˣ) :=
      ⟨fun p ↦ Fin.cons (α := fun _ ↦ ℤˣ) p.1 p.2, fun ε ↦ (ε 0, fun j ↦ ε j.succ),
        fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ by simp),
        fun ε ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k⟩
    have hlhs_eq : 𝔼 ε : Fin (m + 1) → ℤˣ, f (fun k ↦ ((ε k : ℤ) : ℝ)) =
        (1 / 2 : ℝ) * (𝔼 δ : Fin m → ℤˣ,
            f (Fin.cons (α := fun _ ↦ ℝ) (-1) (fun j ↦ ((δ j : ℤ) : ℝ)))) +
          (1 / 2 : ℝ) * (𝔼 δ : Fin m → ℤˣ,
            f (Fin.cons (α := fun _ ↦ ℝ) 1 (fun j ↦ ((δ j : ℤ) : ℝ)))) := by
      rw [← Fintype.expect_equiv e (fun p ↦ f (fun k ↦ ((e p k : ℤ) : ℝ))) _ (fun _ ↦ rfl),
        show (Finset.univ : Finset (ℤˣ × (Fin m → ℤˣ))) =
          (Finset.univ : Finset ℤˣ) ×ˢ (Finset.univ : Finset (Fin m → ℤˣ)) from rfl,
        Finset.expect_product, Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_units_int, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
        Finset.sum_pair (by decide)]
      have hcons (a : ℤˣ) (δ : Fin m → ℤˣ) :
          (fun k : Fin (m + 1) ↦ ((e (a, δ) k : ℤ) : ℝ)) =
            Fin.cons (α := fun _ ↦ ℝ) ((a : ℤ) : ℝ) (fun j ↦ ((δ j : ℤ) : ℝ)) :=
        funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
      simp_rw [hcons]; simp [add_comm, div_eq_inv_mul, mul_add]
    rw [hlhs_eq, hrhs_eq, expect_units_eq_integral_rademacherPi m _ (hcont_c (-1)),
      expect_units_eq_integral_rademacherPi m _ (hcont_c 1)]

private lemma continuous_re_trace_rad {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] :
    Continuous (fun M : Matrix d d 𝕜 ↦ RCLike.re M.trace) :=
  RCLike.continuous_re.comp (show Continuous fun M : Matrix d d 𝕜 ↦ ∑ i : d, M i i by fun_prop)

private lemma continuous_exp_rad {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] :
    let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
    Continuous (exp : Matrix d d 𝕜 → Matrix d d 𝕜) := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
  exact NormedSpace.exp_continuous

private lemma norm_sum_rademacherPi_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {m : ℕ} (A : Fin m → Matrix d d 𝕜) {ω : Fin m → ℝ} (hω : ∀ k : Fin m, ω k = 1 ∨ ω k = -1) :
    ‖∑ k : Fin m, ω k • A k‖ ≤ ∑ k : Fin m, ‖A k‖ := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have habs : |ω k| = 1 := by rcases hω k with h | h <;> simp [h]
  rw [norm_smul, Real.norm_eq_abs, habs, one_mul]

private lemma integrable_re_trace_exp_smul_rademacherPi {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {m : ℕ} (A : Fin m → Matrix d d 𝕜) (hA : ∀ k, (A k).IsHermitian) (s : ℝ) :
    let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
    Integrable (fun ω : Fin m → ℝ ↦ RCLike.re (exp (s • ∑ k : Fin m, ω k • A k)).trace)
      (Measure.pi fun _ : Fin m ↦ rademacherMeasure) := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hc : Continuous (fun ω : Fin m → ℝ ↦ RCLike.re (exp (s • ∑ k : Fin m, ω k • A k)).trace) :=
    (continuous_re_trace_rad (𝕜 := 𝕜) (d := d)).comp (continuous_exp_rad.comp
      ((continuous_finsetSum _ fun k _ ↦ (continuous_apply k).smul continuous_const).const_smul s))
  refine Integrable.of_bound hc.aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (|s| * ∑ k : Fin m, ‖A k‖)) ?_
  filter_upwards [ae_rademacherPi] with ω hω
  have hY_h : (s • ∑ k : Fin m, ω k • A k).IsHermitian := isHermitian_smul_real_rad
    (isHermitian_finsetSum_rad fun k _ ↦ isHermitian_smul_real_rad (hA k) (ω k)) s
  have hY_b : ‖s • ∑ k : Fin m, ω k • A k‖ ≤ |s| * ∑ k : Fin m, ‖A k‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sum_rademacherPi_le A hω) (abs_nonneg s)
  rw [Real.norm_eq_abs]
  refine (RCLike.abs_re_le_norm _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  rw [← CFC.real_exp_eq_normedSpace_exp hY_h.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  rw [hY_h.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((isHermitian_eigenvalue_le_norm hY_h i).trans hY_b)

private lemma zero_of_sum_sq_eq_zero {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {m : ℕ} (A : Fin m → Matrix d d 𝕜) (hA : ∀ k, (A k).IsHermitian)
    (h0 : ∑ k : Fin m, A k ^ 2 = 0) (k : Fin m) : A k = 0 := by
  have hpsd (j : Fin m) : (A j ^ 2).PosSemidef := by
    rw [sq]; nth_rw 1 [← (hA j).eq]; exact posSemidef_conjTranspose_mul_self (A j)
  have htr_nn (j : Fin m) : 0 ≤ RCLike.re (A j ^ 2).trace := by
    rw [(hpsd j).isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [RCLike.ofReal_re]; exact (hpsd j).eigenvalues_nonneg i
  have htr_re : RCLike.re (A k ^ 2).trace = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ htr_nn j).mp
      (by rw [← map_sum, ← trace_sum, h0, trace_zero, map_zero]) k (Finset.mem_univ k)
  have htr : (A k ^ 2).trace = 0 := by
    rw [(hpsd k).isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rw [(hpsd k).isHermitian.trace_eq_sum_eigenvalues, map_sum] at htr_re
    simp only [RCLike.ofReal_re] at htr_re; rw [htr_re, RCLike.ofReal_zero]
  exact norm_eq_zero.mp <| mul_self_eq_zero.mp <| by
    rw [← l2_opNorm_conjTranspose_mul_self, (hA k).eq, ← sq, (hpsd k).trace_eq_zero_iff.mp htr,
      norm_zero]

/-- **Hermitian Matrix Rademacher Hoeffding inequality**: for Hermitian matrices
`A : Fin m → Matrix d d 𝕜` over any `RCLike` field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$),
`𝔼 ε : Fin m → ℤˣ, ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • A k‖ ≤`
`Real.sqrt (2 * Real.log (2 * Fintype.card d)) * Real.sqrt ‖∑ k : Fin m, A k ^ 2‖`. -/
theorem rademacher_hermitian_expectation_norm_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {m : ℕ} (A : Fin m → Matrix d d 𝕜) (hA : ∀ k, (A k).IsHermitian) :
    (𝔼 ε : Fin m → ℤˣ, ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • A k‖) ≤
      Real.sqrt (2 * Real.log (2 * Fintype.card d)) * Real.sqrt ‖∑ k : Fin m, A k ^ 2‖ := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  by_cases hd : IsEmpty d
  · have : IsEmpty d := hd
    simp [fun ε : Fin m → ℤˣ ↦ Subsingleton.elim (∑ k : Fin m, ((ε k : ℤ) : ℝ) • A k) 0]
  have : Nonempty d := not_isEmpty_iff.mp hd
  let V : Matrix d d 𝕜 := ∑ k : Fin m, A k ^ 2
  set v : ℝ := ‖V‖
  by_cases hv : v = 0
  · simp [zero_of_sum_sq_eq_zero A hA (norm_eq_zero.mp hv), hv]
  have hv_pos : 0 < v := lt_of_le_of_ne (norm_nonneg V) (Ne.symm hv)
  let L : ℝ := Real.log (2 * Fintype.card d)
  have hc_pos : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr Fintype.card_pos
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set θ : ℝ := Real.sqrt (2 * L / v)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (div_pos (by positivity) hv_pos)
  let μRad : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ rademacherMeasure
  let B : ℝ := ∑ k : Fin m, ‖A k‖
  let Y : (Fin m → ℝ) → Matrix d d 𝕜 := fun ω ↦ ∑ k : Fin m, ω k • A k
  have hY_cont : Continuous Y :=
    continuous_finsetSum _ fun k _ ↦ (continuous_apply k).smul continuous_const
  have hZ_bdd (k : Fin m) : ∀ᵐ ω ∂μRad, ‖(ω k) • (θ • A k)‖ ≤ θ * B := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      ((measurePreserving_eval _ k).map_eq)] with ω hω
    have habs : |ω k| = 1 := by rcases hω with h | h <;> simp [h]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hθ_pos.le, habs, one_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin m ↦ ‖A j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)) hθ_pos.le
  have hZ_herm (k : Fin m) : ∀ᵐ ω ∂μRad, ((ω k) • (θ • A k)).IsHermitian :=
    ae_of_all _ fun ω ↦ isHermitian_smul_real_rad (isHermitian_smul_real_rad (hA k) θ) (ω k)
  have hZ_meas (k : Fin m) : AEMeasurable (fun ω : Fin m → ℝ ↦ (ω k) • (θ • A k)) μRad :=
    ((continuous_apply k).smul continuous_const).measurable.aemeasurable
  have hZ_ind : iIndepFun (fun k (ω : Fin m → ℝ) ↦ (ω k) • (θ • A k)) μRad :=
    (iIndepFun_pi (X := fun (_ : Fin m) ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)).comp
      (fun k x ↦ x • (θ • A k)) (fun k ↦ (continuous_id.smul continuous_const).measurable)
  have h_mgf_step (k : Fin m) :
      cfc Real.log (∫ ω, exp ((ω k) • (θ • A k)) ∂μRad) ≤ (θ ^ 2 / 2 : ℝ) • A k ^ 2 := by
    have hint_eq : ∫ ω, exp ((ω k) • (θ • A k)) ∂μRad =
        (1 / 2 : ℝ) • (exp (θ • A k) + exp (-(θ • A k))) := by
      have hc_exp : Continuous fun x : ℝ ↦ exp (x • (θ • A k)) :=
        continuous_exp_rad.comp (continuous_id.smul continuous_const)
      have hm_eq := integral_map (μ := μRad) (φ := fun ω : Fin m → ℝ ↦ ω k)
        (continuous_apply k).measurable.aemeasurable hc_exp.aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : Fin m ↦ rademacherMeasure) k).map_eq] at hm_eq
      rw [← hm_eq, integral_rademacherMeasure, smul_add]; simp [one_smul, add_comm]
    rw [hint_eq]
    exact (cfc_log_le_cfc_log_of_le
      (hint_eq ▸ posDef_integral_exp_of_norm_le (hZ_meas k) (hZ_herm k) (hZ_bdd k))
      (rademacher_hermitian_mgf_le (hA k) θ)).trans_eq
      (isHermitian_smul_real_rad ((hA k).pow 2) _).cfc_log_exp
  have h_lieb : ∫ ω, RCLike.re (exp (θ • Y ω)).trace ∂μRad ≤
      (Fintype.card d : ℝ) * Real.exp (θ ^ 2 / 2 * v) := by
    have hsmul_sum (ω : Fin m → ℝ) :
        ∑ k : Fin m, (ω k) • (θ • A k) = θ • ∑ k : Fin m, (ω k) • A k := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    have hm' : ∫ ω, RCLike.re (exp (θ • Y ω)).trace ∂μRad ≤
        RCLike.re (exp (∑ k : Fin m, cfc Real.log (∫ ω, exp ((ω k) • (θ • A k)) ∂μRad))).trace := by
      simpa only [zero_add, Y, hsmul_sum] using integral_re_trace_exp_add_sum_le hZ_ind hZ_meas
        (s := Finset.univ) (fun k _ ↦ hZ_herm k) (fun k _ ↦ hZ_bdd k) isHermitian_zero
    have hsum_le : ∑ k : Fin m, cfc Real.log (∫ ω, exp ((ω k) • (θ • A k)) ∂μRad) ≤
        (θ ^ 2 / 2 : ℝ) • V := by
      rw [show (θ ^ 2 / 2 : ℝ) • V = ∑ k : Fin m, (θ ^ 2 / 2 : ℝ) • A k ^ 2 by
        simp only [V, Finset.smul_sum]]
      exact Finset.sum_le_sum fun k _ ↦ h_mgf_step k
    have hV_h : V.IsHermitian := isHermitian_finsetSum_rad fun k _ ↦ (hA k).pow 2
    have hV_le : (θ ^ 2 / 2 : ℝ) • V ≤ ((θ ^ 2 / 2 : ℝ) * v) • (1 : Matrix d d 𝕜) := by
      have h1 := isHermitian_le_norm_smul_one hV_h; rw [Matrix.le_iff] at h1 ⊢
      simpa only [smul_sub, smul_smul] using h1.smul (by positivity : 0 ≤ θ ^ 2 / 2)
    refine hm'.trans ((re_trace_exp_le_of_le (isHermitian_finsetSum_rad fun _ _ ↦
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)) hsum_le).trans
      ((re_trace_exp_le_of_le (isHermitian_smul_real_rad hV_h _) hV_le).trans_eq ?_))
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ, trace_smul, trace_one,
      RCLike.smul_re, RCLike.natCast_re, mul_comm]
  have hcont_exp_tr (s : ℝ) : Continuous (fun ω : Fin m → ℝ ↦ RCLike.re (exp (s • Y ω)).trace) :=
    (continuous_re_trace_rad (𝕜 := 𝕜) (d := d)).comp
      (continuous_exp_rad.comp (hY_cont.const_smul s))
  have h_neg_eq : ∫ ω, RCLike.re (exp (θ • (-Y ω))).trace ∂μRad =
      ∫ ω, RCLike.re (exp (θ • Y ω)).trace ∂μRad := by
    rw [← expect_units_eq_integral_rademacherPi m _ (by
        simpa only [smul_neg, ← neg_smul] using hcont_exp_tr (-θ)),
      ← expect_units_eq_integral_rademacherPi m _ (hcont_exp_tr θ)]
    exact Fintype.expect_equiv (Equiv.neg (Fin m → ℤˣ)) _ _ fun ε ↦ by
      simp [Y, Finset.sum_neg_distrib, neg_smul]
  have hY_ae : ∀ᵐ ω ∂μRad, ‖Y ω‖ ≤ B :=
    ae_rademacherPi.mono fun _ hω ↦ norm_sum_rademacherPi_le A hω
  have h_exp_norm_int : Integrable (fun ω ↦ Real.exp (θ * ‖Y ω‖)) μRad := Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.mul hY_cont.norm)).aestronglyMeasurable
    (Real.exp (θ * B)) (hY_ae.mono fun _ h ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ_pos.le))
  have hjensen : Real.exp (θ * ∫ ω, ‖Y ω‖ ∂μRad) ≤ ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μRad := by
    have hY_norm_int : Integrable (fun ω ↦ ‖Y ω‖) μRad := Integrable.of_bound
      hY_cont.norm.aestronglyMeasurable B
      (hY_ae.mono fun _ h ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le h)
    simpa only [Function.comp_def, integral_const_mul] using convexOn_exp.map_integral_le
      Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ mem_univ _) (hY_norm_int.const_mul θ) h_exp_norm_int
  have h_exp_bound : ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μRad ≤
      2 * (Fintype.card d : ℝ) * Real.exp (θ ^ 2 / 2 * v) := by
    have h_tr_int := integrable_re_trace_exp_smul_rademacherPi A hA θ
    have h_neg_tr_int : Integrable (fun ω ↦ RCLike.re (exp (θ • (-Y ω))).trace) μRad := by
      simpa only [smul_neg, ← neg_smul] using integrable_re_trace_exp_smul_rademacherPi A hA (-θ)
    refine (integral_mono h_exp_norm_int (h_tr_int.add h_neg_tr_int) fun ω ↦
      exp_mul_l2_opNorm_le_re_trace_exp_add (isHermitian_finsetSum_rad fun k _ ↦
        isHermitian_smul_real_rad (hA k) (ω k)) θ).trans ?_
    change (∫ ω, RCLike.re (exp (θ • Y ω)).trace + RCLike.re (exp (θ • (-Y ω))).trace ∂μRad) ≤ _
    rw [integral_add h_tr_int h_neg_tr_int, h_neg_eq, ← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_lieb zero_le_two
  have hexp_L : (2 * (Fintype.card d : ℝ)) * Real.exp (θ ^ 2 / 2 * v) = Real.exp (2 * L) := by
    rw [show θ ^ 2 / 2 * v = L by
        rw [Real.sq_sqrt (div_nonneg (by positivity) hv_pos.le)]; field_simp [hv_pos.ne'],
      two_mul L, Real.exp_add, Real.exp_log (by linarith)]
  have hlin : θ * ∫ ω, ‖Y ω‖ ∂μRad ≤ 2 * L := by
    rw [← Real.exp_le_exp, ← hexp_L]; exact hjensen.trans h_exp_bound
  rw [expect_units_eq_integral_rademacherPi m _ hY_cont.norm]
  refine le_of_mul_le_mul_left (hlin.trans_eq ?_) hθ_pos
  calc 2 * L = Real.sqrt (2 * L) * Real.sqrt (2 * L) := (Real.mul_self_sqrt (by positivity)).symm
    _ = Real.sqrt (2 * L) * (Real.sqrt v * θ) := by
      rw [← Real.sqrt_mul hv_pos.le, mul_div_cancel₀ _ hv_pos.ne']
    _ = θ * (Real.sqrt (2 * L) * Real.sqrt v) := by ring

/-- **Hermitian Matrix Rademacher Hoeffding inequality (norm upper-bound form)**:
whenever `‖∑ k, A k ^ 2‖ ≤ v`,
`𝔼 ε : Fin m → ℤˣ, ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • A k‖ ≤`
`Real.sqrt (2 * Real.log (2 * Fintype.card d)) * Real.sqrt v`. -/
theorem rademacher_hermitian_expectation_norm_le_of_norm_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {m : ℕ} (A : Fin m → Matrix d d 𝕜) (hA : ∀ k, (A k).IsHermitian)
    {v : ℝ} (hv : ‖∑ k : Fin m, A k ^ 2‖ ≤ v) :
    (𝔼 ε : Fin m → ℤˣ, ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • A k‖) ≤
      Real.sqrt (2 * Real.log (2 * Fintype.card d)) * Real.sqrt v :=
  (rademacher_hermitian_expectation_norm_le A hA).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _))

/-! ### 3. Rank-One Rudelson Corollary -/

/-- The rank-one outer product `vecMulVec (star v) v` over an `RCLike` scalar field is Hermitian. -/
theorem isHermitian_vecMulVec_star {𝕜 d : Type*} [RCLike 𝕜] (v : d → 𝕜) :
    (vecMulVec (star v) v).IsHermitian := by
  ext i j; simp [vecMulVec_apply, mul_comm]

/-- Squaring a rank-one Hermitian outer product multiplies it by the squared Euclidean norm:
`(vecMulVec (star v) v) ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 • vecMulVec (star v) v`. -/
theorem vecMulVec_star_sq {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] (v : d → 𝕜) :
    (vecMulVec (star v) v) ^ 2 = (‖WithLp.toLp 2 v‖ ^ 2) • vecMulVec (star v) v := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
    EuclideanSpace.norm_sq_eq]
  simp only [vecMulVec_apply, Pi.star_apply]
  have hsum : (∑ r : d, (star (v i) * v r) * (star (v r) * v j)) =
      (∑ r : d, v r * star (v r)) * (star (v i) * v j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hnorm : (∑ r : d, v r * star (v r)) = ((∑ r : d, ‖v r‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
  rw [hsum, hnorm]

/-- Loewner variance bound for sums of bounded rank-one Hermitian outer products:
if `∀ k, ‖WithLp.toLp 2 (v k)‖ ≤ M`, then
`∑ k, (vecMulVec (star (v k)) (v k)) ^ 2 ≤ (M ^ 2) • ∑ k, vecMulVec (star (v k)) (v k)`. -/
theorem sum_vecMulVec_star_sq_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {m : ℕ} (v : Fin m → d → 𝕜) {M : ℝ} (hM : ∀ k, ‖WithLp.toLp 2 (v k)‖ ≤ M) :
    ∑ k : Fin m, (vecMulVec (star (v k)) (v k)) ^ 2 ≤
      (M ^ 2) • ∑ k : Fin m, vecMulVec (star (v k)) (v k) := by
  rw [Finset.smul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [vecMulVec_star_sq, Matrix.le_iff, ← sub_smul]
  exact (posSemidef_vecMulVec_star_self (v k)).smul
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hM k) 2))

/-- Spectral-norm variance bound for sums of bounded rank-one Hermitian outer products:
if `∀ k, ‖WithLp.toLp 2 (v k)‖ ≤ M`, then
`‖∑ k, (vecMulVec (star (v k)) (v k)) ^ 2‖ ≤ M ^ 2 * ‖∑ k, vecMulVec (star (v k)) (v k)‖`. -/
theorem l2_opNorm_sum_vecMulVec_star_sq_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {m : ℕ} (v : Fin m → d → 𝕜) {M : ℝ} (hM : ∀ k, ‖WithLp.toLp 2 (v k)‖ ≤ M) :
    ‖∑ k : Fin m, (vecMulVec (star (v k)) (v k)) ^ 2‖ ≤
      M ^ 2 * ‖∑ k : Fin m, vecMulVec (star (v k)) (v k)‖ := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hpsd : (0 : Matrix d d 𝕜) ≤ ∑ k : Fin m, (vecMulVec (star (v k)) (v k)) ^ 2 := by
    refine Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_)
    rw [vecMulVec_star_sq]; exact (posSemidef_vecMulVec_star_self (v k)).smul (sq_nonneg _)
  refine (l2_opNorm_le_of_posSemidef_le hpsd (sum_vecMulVec_star_sq_le v hM)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg M)]

/-- **Rank-one Rudelson inequality via Matrix Rademacher Hoeffding**:
for vectors `v : Fin m → d → 𝕜` satisfying `‖WithLp.toLp 2 (v k)‖ ≤ M` with `0 ≤ M`,
`𝔼 ε : Fin m → ℤˣ, ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • vecMulVec (star (v k)) (v k)‖ ≤`
`√(2 * log (2 * Fintype.card d)) * M * √‖∑ k : Fin m, vecMulVec (star (v k)) (v k)‖`. -/
theorem rademacher_rankOne_expectation_norm_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {m : ℕ} (v : Fin m → d → 𝕜) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k, ‖WithLp.toLp 2 (v k)‖ ≤ M) :
    (𝔼 ε : Fin m → ℤˣ,
        ‖∑ k : Fin m, ((ε k : ℤ) : ℝ) • vecMulVec (star (v k)) (v k)‖) ≤
      Real.sqrt (2 * Real.log (2 * Fintype.card d)) * M *
        Real.sqrt ‖∑ k : Fin m, vecMulVec (star (v k)) (v k)‖ := by
  refine (rademacher_hermitian_expectation_norm_le_of_norm_le
    (fun k ↦ vecMulVec (star (v k)) (v k)) (fun k ↦ isHermitian_vecMulVec_star (v k))
    (l2_opNorm_sum_vecMulVec_star_sq_le v hM)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0, mul_assoc]

/-! ### 4. Concrete `Fin 2` Positive and Zero Witnesses -/

/-- **Positive `Fin 2` witness** for `Matrix.rademacher_rankOne_expectation_norm_le` and
`Matrix.rademacher_hermitian_expectation_norm_le`: taking `v 0 = ![1, 0]` and `v 1 = ![0, 1]`
over any `RCLike 𝕜` yields `M = 1`, `‖∑ k, vecMulVec (star (v k)) (v k)‖ = 1`, exact expectation
`1`, and strict bound `1 < √(2 * log (2 * card (Fin 2))) * 1 * √1`. -/
theorem rademacher_symm_witness_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let v : Fin 2 → Fin 2 → 𝕜 := ![ ![1, 0], ![0, 1] ]
    (∀ k : Fin 2, ‖WithLp.toLp 2 (v k)‖ = 1) ∧
      ‖∑ k : Fin 2, vecMulVec (star (v k)) (v k)‖ = 1 ∧
      ‖∑ k : Fin 2, (vecMulVec (star (v k)) (v k)) ^ 2‖ = 1 ∧
      (𝔼 ε : Fin 2 → ℤˣ,
          ‖∑ k : Fin 2, ((ε k : ℤ) : ℝ) • vecMulVec (star (v k)) (v k)‖) = 1 ∧
      1 < Real.sqrt (2 * Real.log (2 * Fintype.card (Fin 2))) * 1 *
        Real.sqrt ‖∑ k : Fin 2, vecMulVec (star (v k)) (v k)‖ := by
  dsimp only
  let v : Fin 2 → Fin 2 → 𝕜 := ![ ![1, 0], ![0, 1] ]
  have hv_norm (k : Fin 2) : ‖WithLp.toLp 2 (v k)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases k <;> simp [v]
  have hsum_one : ∑ k : Fin 2, vecMulVec (star (v k)) (v k) = (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    ext i j; rw [Matrix.sum_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [v]
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) 𝕜)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) (by simp)
  have hsum_sq_one :
      ∑ k : Fin 2, (vecMulVec (star (v k)) (v k)) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    simp_rw [vecMulVec_star_sq, hv_norm, one_pow, one_smul]; exact hsum_one
  have hexp_term (ε : Fin 2 → ℤˣ) :
      ‖∑ k : Fin 2, ((ε k : ℤ) : ℝ) • vecMulVec (star (v k)) (v k)‖ = 1 := by
    have hdiag : ∑ k : Fin 2, ((ε k : ℤ) : ℝ) • vecMulVec (star (v k)) (v k) =
        diagonal (fun i : Fin 2 ↦ ((ε i : ℤ) : 𝕜)) := by
      ext i j; rw [Matrix.sum_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [v, Algebra.smul_def]
    have hpi (i : Fin 2) : ‖((ε i : ℤ) : 𝕜)‖ = 1 := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [hdiag, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ (hpi i).le)
      (by simpa only [hpi 0] using norm_le_pi_norm (fun i : Fin 2 ↦ ((ε i : ℤ) : 𝕜)) 0)
  have hexp_eq : (𝔼 ε : Fin 2 → ℤˣ,
      ‖∑ k : Fin 2, ((ε k : ℤ) : ℝ) • vecMulVec (star (v k)) (v k)‖) = 1 := by
    simp_rw [hexp_term, Finset.expect_const Finset.univ_nonempty]
  have hstrict : 1 < Real.sqrt (2 * Real.log (2 * Fintype.card (Fin 2))) * 1 *
      Real.sqrt ‖∑ k : Fin 2, vecMulVec (star (v k)) (v k)‖ := by
    rw [hsum_one, hnorm_one, Real.sqrt_one, mul_one, mul_one, Fintype.card_fin]
    have hlog4 : (1 : ℝ) < 2 * Real.log (2 * (2 : ℕ)) := by
      rw [show (2 : ℝ) * (2 : ℕ) = 4 by norm_num, Real.log_four_eq]; linarith [Real.log_two_gt_d9]
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hlog4
  exact ⟨hv_norm, by rw [hsum_one, hnorm_one], by rw [hsum_sq_one, hnorm_one], hexp_eq, hstrict⟩

/-- **Degenerate zero-variance `Fin 2` witness**: when `v = 0` (`M = 0`), both the Rademacher
expectation and the upper bounds vanish identically (`0 = 0`). -/
theorem rademacher_zero_witness_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let v : Fin 2 → Fin 2 → 𝕜 := 0
    (∀ k : Fin 2, ‖WithLp.toLp 2 (v k)‖ ≤ (0 : ℝ)) ∧
      (𝔼 ε : Fin 2 → ℤˣ,
          ‖∑ k : Fin 2, ((ε k : ℤ) : ℝ) • vecMulVec (star (v k)) (v k)‖) = 0 ∧
      Real.sqrt (2 * Real.log (2 * Fintype.card (Fin 2))) * (0 : ℝ) *
        Real.sqrt ‖∑ k : Fin 2, vecMulVec (star (v k)) (v k)‖ = 0 ∧
      Real.sqrt (2 * Real.log (2 * Fintype.card (Fin 2))) *
        Real.sqrt ‖∑ k : Fin 2, (vecMulVec (star (v k)) (v k)) ^ 2‖ = 0 := by
  dsimp only; exact ⟨fun _ ↦ by simp, by simp, by simp, by simp⟩

end Matrix
