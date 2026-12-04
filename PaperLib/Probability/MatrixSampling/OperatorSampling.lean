module

public import PaperLib.Probability.MatrixSampling.RademacherMatrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operator-Norm Law of Large Numbers for Random Rank-One Matrices

Building on `PaperLib.Probability.MatrixSampling.RademacherMatrix`, this module establishes the
Rudelson–Vershynin operator-norm law of large numbers and sub-Gaussian tail bound for sums of
independent random rank-one outer products:

1. **Banach-Space Giné–Zinn Symmetrization for Independent Random Matrices**:
   Coordinate-swap measure preservation on `(Measure.pi ν).prod (Measure.pi ν)` combined with
   Bochner–Jensen yields `∫ ‖∑ (X_i - 𝔼 X_i)‖^p ∂μ ≤ 2^(p+1) ∫ 𝔼_ε ‖∑ ε_i X_i‖^p ∂μ`.
2. **Self-Bounding Empirical Covariance $L^p$ Inequality**:
   Combining symmetrization with the dimension-free rank-one matrix Khintchine inequality
   (`Matrix.rademacher_lp_vecMulVec_sum_le_card_index`) proves `E_p ≤ (a √p / 2) √(E_p + 1)` with
   `a = 2048 M √(log d / d)` for `2 ≤ d`, `‖Y_i‖ ≤ M` a.e., and `‖𝔼 Y_i Y_iᵀ‖_2 ≤ 1`.
3. **Expectation and Sub-Gaussian Tail Bounds**:
   Deduces `∫ ‖(1/d) ∑ Y_i Y_iᵀ - E‖_2 ∂μ ≤ a` whenever `a ≤ 1`, and for all `t ∈ [0, 1)`,
   `μ.real {ω | t < ‖(1/d) ∑ Y_i Y_iᵀ - E‖_2} ≤ 2 exp(-t^2 / (2 e a^2))`, plus a `Fin 2` witness.

## Main declarations

* `Matrix.centered_sum_rpow_le_rademacher`
* `Matrix.operator_sampling_moment_le`
* `Matrix.operator_sampling_min_moment_le`
* `Matrix.operator_sampling_expectation_le`
* `Matrix.operator_sampling_probReal_gt_le`
* `Matrix.exists_operator_sampling_witness`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

section Symmetrization

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma integrable_sum_local {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) : Integrable (fun a ↦ ∑ i ∈ s, f i a) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_local {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ a, (∑ i ∈ s, f i a) ∂ν = ∑ i ∈ s, ∫ a, f i a ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := integrable_sum_local s' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma add_rpow_le_two_rpow_local {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 * a) ^ p + (2 * b) ^ p := by
  rcases le_total a b with hab | hba
  · have h1 : (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * a) p]
  · have h1 : (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * b) p]

private lemma measurePreserving_prodFourSwap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μA : Measure A) (μB : Measure B) [SigmaFinite μA] [SigmaFinite μB] :
    ∃ eSwap : ((A × B) × (A × B)) ≃ᵐ ((A × B) × (A × B)),
      (∀ a₁ b₁ a₂ b₂, eSwap ((a₁, b₁), (a₂, b₂)) = ((a₂, b₁), (a₁, b₂))) ∧
      MeasurePreserving eSwap ((μA.prod μB).prod (μA.prod μB))
        ((μA.prod μB).prod (μA.prod μB)) := by
  let e1 : ((A × B) × (A × B)) ≃ᵐ (A × (B × (A × B))) := MeasurableEquiv.prodAssoc
  let e2 : (B × (A × B)) ≃ᵐ (A × (B × B)) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl B)).trans
        MeasurableEquiv.prodAssoc)
  let eRearr : ((A × B) × (A × B)) ≃ᵐ ((A × A) × (B × B)) :=
    e1.trans (((MeasurableEquiv.refl A).prodCongr e2).trans MeasurableEquiv.prodAssoc.symm)
  let eCore : ((A × A) × (B × B)) ≃ᵐ ((A × A) × (B × B)) :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (B × B))
  let eSwap := eRearr.trans (eCore.trans eRearr.symm)
  have hmp1 : MeasurePreserving e1 ((μA.prod μB).prod (μA.prod μB))
      (μA.prod (μB.prod (μA.prod μB))) :=
    measurePreserving_prodAssoc μA μB (μA.prod μB)
  have hmp2 : MeasurePreserving e2 (μB.prod (μA.prod μB)) (μA.prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μB μB).comp
      (((Measure.measurePreserving_swap (μ := μB) (ν := μA)).prod (MeasurePreserving.id μB)).comp
        (measurePreserving_prodAssoc μB μA μB).symm)
  have hmpRearr : MeasurePreserving eRearr ((μA.prod μB).prod (μA.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μA (μB.prod μB)).symm.comp
      (((MeasurePreserving.id μA).prod hmp2).comp hmp1)
  have hmpCore : MeasurePreserving eCore ((μA.prod μA).prod (μB.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (Measure.measurePreserving_swap (μ := μA) (ν := μA)).prod (MeasurePreserving.id _)
  refine ⟨eSwap, fun a₁ b₁ a₂ b₂ ↦ rfl, hmpRearr.symm.comp (hmpCore.comp hmpRearr)⟩

private def swapCoordAt {d : ℕ} {E : Type*} (k : Fin (d + 1))
    (q : (Fin (d + 1) → E) × (Fin (d + 1) → E)) : (Fin (d + 1) → E) × (Fin (d + 1) → E) :=
  (Function.update q.1 k (q.2 k), Function.update q.2 k (q.1 k))

private lemma measurePreserving_swapCoordAt {d : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin (d + 1) → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (k : Fin (d + 1)) :
    MeasurePreserving (swapCoordAt k) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let π' := Measure.pi (fun j : Fin d ↦ ν (k.succAbove j))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ E) k
  have hmp_e : MeasurePreserving e (Measure.pi ν) ((ν k).prod π') :=
    measurePreserving_piFinSuccAbove ν k
  obtain ⟨eSwap, heSwap, hmp_mid⟩ := measurePreserving_prodFourSwap (ν k) π'
  have htot : MeasurePreserving
      (fun q : (Fin (d + 1) → E) × (Fin (d + 1) → E) ↦
        (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2))
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) :=
    (hmp_e.symm.prod hmp_e.symm).comp (hmp_mid.comp (hmp_e.prod hmp_e))
  have heq : (swapCoordAt k : ((Fin (d + 1) → E) × (Fin (d + 1) → E)) → _) =
      fun q ↦ (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2) := by
    ext ⟨x, y⟩ i <;> simp only [heSwap, swapCoordAt]
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
  rwa [heq]

private def flipCoordSet {d : ℕ} {E : Type*} (s : Finset (Fin d))
    (q : (Fin d → E) × (Fin d → E)) : (Fin d → E) × (Fin d → E) :=
  (fun i ↦ if i ∈ s then q.2 i else q.1 i, fun i ↦ if i ∈ s then q.1 i else q.2 i)

private lemma measurePreserving_flipCoordSet {d : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin d → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (s : Finset (Fin d)) :
    MeasurePreserving (flipCoordSet s) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  rcases d with _ | d'
  · have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs
    have heq : (flipCoordSet (∅ : Finset (Fin 0)) : ((Fin 0 → E) × (Fin 0 → E)) → _) = id := by
      ext ⟨x, y⟩ i <;> exact Fin.elim0 i
    rw [heq]; exact MeasurePreserving.id _
  · classical
    induction s using Finset.induction with
    | empty =>
      have heq : (flipCoordSet (∅ : Finset (Fin (d' + 1))) :
          ((Fin (d' + 1) → E) × (Fin (d' + 1) → E)) → _) = id := by
        ext ⟨x, y⟩ i <;> simp [flipCoordSet]
      rw [heq]; exact MeasurePreserving.id _
    | @insert k s' hk ih =>
      have heq : flipCoordSet (insert k s') =
          (swapCoordAt k : ((Fin (d' + 1) → E) × _) → _) ∘ flipCoordSet s' := by
        ext ⟨x, y⟩ i <;> simp only [Function.comp_apply, flipCoordSet, swapCoordAt,
          Finset.mem_insert]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
      rw [heq]
      exact (measurePreserving_swapCoordAt ν k).comp ih

private lemma jensen_pi_norm_rpow_le {d : ℕ} [MeasurableSpace (Matrix n n ℝ)]
    [BorelSpace (Matrix n n ℝ)] (ν : Fin d → Measure (Matrix n n ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {B : ℝ}
    (hcoord_bdd : ∀ᵐ x ∂Measure.pi ν, ∀ i : Fin d, ‖x i‖ ≤ B)
    {m : Fin d → Matrix n n ℝ} (hm_eq : ∀ i, ∫ x, x i ∂Measure.pi ν = m i)
    (hm_bdd : ∀ i, ‖m i‖ ≤ B) {p : ℝ} (hp : 1 ≤ p)
    (hprod_int : Integrable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
        ‖∑ i, (q.1 i - q.2 i)‖ ^ p) ((Measure.pi ν).prod (Measure.pi ν))) :
    ∫ x, ‖∑ i, (x i - m i)‖ ^ p ∂Measure.pi ν ≤
      ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ p ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  let piM := Measure.pi ν
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcoord_int (i : Fin d) : Integrable (fun y : Fin d → Matrix n n ℝ ↦ y i) piM := by
    refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable B ?_
    filter_upwards [hcoord_bdd] with y hy; exact hy i
  have hpt : ∀ᵐ x ∂piM, ‖∑ i, (x i - m i)‖ ^ p ≤ ∫ y, ‖∑ i, (x i - y i)‖ ^ p ∂piM := by
    filter_upwards [hcoord_bdd, hprod_int.prod_right_ae] with x _ hy_int
    have hdiff_i (i : Fin d) : Integrable (fun y : Fin d → Matrix n n ℝ ↦ x i - y i) piM :=
      (integrable_const (x i)).sub (hcoord_int i)
    have hsec_int : Integrable (fun y : Fin d → Matrix n n ℝ ↦ ∑ i, (x i - y i)) piM :=
      integrable_sum_local _ fun i _ ↦ hdiff_i i
    have hint_eq : ∫ y, (∑ i, (x i - y i)) ∂piM = ∑ i, (x i - m i) := by
      rw [integral_sum_local _ fun i _ ↦ hdiff_i i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_sub (integrable_const (x i)) (hcoord_int i), integral_const, probReal_univ,
        one_smul, hm_eq i]
    have h1 : ‖∑ i, (x i - m i)‖ ≤ ∫ y, ‖∑ i, (x i - y i)‖ ∂piM := by
      rw [← hint_eq]; exact norm_integral_le_integral_norm _
    have h2 : (∫ y, ‖∑ i, (x i - y i)‖ ∂piM) ^ p ≤ ∫ y, ‖∑ i, (x i - y i)‖ ^ p ∂piM := by
      have hj := (convexOn_rpow hp).map_integral_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)
        isClosed_Ici (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hsec_int.norm hy_int
      exact hj
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le).trans h2
  have hlhs_int : Integrable (fun x : Fin d → Matrix n n ℝ ↦ ‖∑ i, (x i - m i)‖ ^ p) piM := by
    have hm_meas : Measurable (fun x : Fin d → Matrix n n ℝ ↦ ‖∑ i, (x i - m i)‖ ^ p) := by
      fun_prop
    refine Integrable.of_bound hm_meas.aestronglyMeasurable ((2 * (d : ℝ) * B) ^ p) ?_
    filter_upwards [hcoord_bdd] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans ?_) hp0.le
    calc ∑ i : Fin d, ‖x i - m i‖
        ≤ ∑ _i : Fin d, (B + B) :=
          Finset.sum_le_sum fun i _ ↦ (norm_sub_le _ _).trans (add_le_add (hx i) (hm_bdd i))
      _ = 2 * (d : ℝ) * B := by simp [Finset.sum_const]; ring
  exact (integral_mono_ae hlhs_int hprod_int.integral_prod_left hpt).trans_eq
    (integral_prod _ hprod_int).symm

private lemma pi_signed_diff_rpow_le {d : ℕ} [MeasurableSpace (Matrix n n ℝ)]
    (ν : Fin d → Measure (Matrix n n ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {p : ℝ} (hp0 : 0 < p)
    (hprod_int : Integrable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
      ‖∑ i, (q.1 i - q.2 i)‖ ^ p) ((Measure.pi ν).prod (Measure.pi ν)))
    (hrad_int : ∀ ε : Fin d → ℤˣ, Integrable (fun x : Fin d → Matrix n n ℝ ↦
      ‖∑ i, (ε i : ℝ) • x i‖ ^ p) (Measure.pi ν))
    (ε : Fin d → ℤˣ) :
    ∫ q, ‖∑ i, (ε i : ℝ) • (q.1 i - q.2 i)‖ ^ p ∂((Measure.pi ν).prod (Measure.pi ν)) ≤
      (2 : ℝ) ^ (p + 1) * ∫ x, ‖∑ i, (ε i : ℝ) • x i‖ ^ p ∂(Measure.pi ν) := by
  let piM : Measure (Fin d → Matrix n n ℝ) := Measure.pi ν
  have hpt (q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ)) :
      ‖∑ i, (ε i : ℝ) • (q.1 i - q.2 i)‖ ^ p ≤
        (2 : ℝ) ^ p * ‖∑ i, (ε i : ℝ) • q.1 i‖ ^ p +
          (2 : ℝ) ^ p * ‖∑ i, (ε i : ℝ) • q.2 i‖ ^ p := by
    have htri : ‖∑ i, (ε i : ℝ) • (q.1 i - q.2 i)‖ ≤
        ‖∑ i, (ε i : ℝ) • q.1 i‖ + ‖∑ i, (ε i : ℝ) • q.2 i‖ := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]; exact norm_sub_le _ _
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
      ((add_rpow_le_two_rpow_local (norm_nonneg _) (norm_nonneg _) hp0.le).trans_eq
        (by rw [Real.mul_rpow zero_le_two (norm_nonneg _),
          Real.mul_rpow zero_le_two (norm_nonneg _)]))
  have hl_int : Integrable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
      ‖∑ i, (ε i : ℝ) • (q.1 i - q.2 i)‖ ^ p) (piM.prod piM) := by
    classical
    have hmp := measurePreserving_flipCoordSet ν (Finset.univ.filter fun i ↦ ε i = -1)
    refine (hmp.integrable_comp_of_integrable hprod_int).congr
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hsum_eq : ∑ i, ((flipCoordSet (Finset.univ.filter fun i ↦ ε i = -1) q).1 i -
          (flipCoordSet (Finset.univ.filter fun i ↦ ε i = -1) q).2 i) =
        ∑ i, (ε i : ℝ) • (q.1 i - q.2 i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [flipCoordSet, h, neg_sub]
    dsimp only [Function.comp_apply]
    rw [hsum_eq]
  have hr1 : Integrable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
      (2 : ℝ) ^ p * ‖∑ i, (ε i : ℝ) • q.1 i‖ ^ p) (piM.prod piM) :=
    ((hrad_int ε).comp_fst piM).const_mul ((2 : ℝ) ^ p)
  have hr2 : Integrable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
      (2 : ℝ) ^ p * ‖∑ i, (ε i : ℝ) • q.2 i‖ ^ p) (piM.prod piM) :=
    ((hrad_int ε).comp_snd piM).const_mul ((2 : ℝ) ^ p)
  have hint := integral_mono hl_int (hr1.add hr2) hpt
  dsimp only [Pi.add_apply] at hint
  have hfst : ∫ a : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ),
      ‖∑ i, (ε i : ℝ) • a.1 i‖ ^ p ∂(piM.prod piM) =
    ∫ x, ‖∑ i, (ε i : ℝ) • x i‖ ^ p ∂piM := by
    simpa using integral_fun_fst (μ := piM) (ν := piM) (fun x ↦ ‖∑ i, (ε i : ℝ) • x i‖ ^ p)
  have hsnd : ∫ a : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ),
      ‖∑ i, (ε i : ℝ) • a.2 i‖ ^ p ∂(piM.prod piM) =
    ∫ y, ‖∑ i, (ε i : ℝ) • y i‖ ^ p ∂piM := by
    simpa using integral_fun_snd (μ := piM) (ν := piM) (fun y ↦ ‖∑ i, (ε i : ℝ) • y i‖ ^ p)
  rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul, hfst, hsnd] at hint
  rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  linarith

/-- **Matrix Giné–Zinn Rademacher symmetrization.** For mutually independent bounded random
matrices `X : Fin d → Ω → Matrix n n ℝ` and `p ≥ 1`,
`∫ ω, ‖∑ i, (X i ω - ∫ ω', X i ω' ∂μ)‖ ^ p ∂μ ≤
  2 ^ (p + 1) * ∫ ω, 𝔼 ε, ‖∑ i, (ε i : ℝ) • X i ω‖ ^ p ∂μ`. -/
theorem centered_sum_rpow_le_rademacher {d : ℕ} {X : Fin d → Ω → Matrix n n ℝ}
    [MeasurableSpace (Matrix n n ℝ)] [BorelSpace (Matrix n n ℝ)]
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i)) {B : ℝ}
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, ‖∑ i, (X i ω - ∫ ω', X i ω' ∂μ)‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (p + 1) * ∫ ω, (𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • X i ω‖ ^ p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let ν : Fin d → Measure (Matrix n n ℝ) := fun i ↦ μ.map (X i)
  have inst_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas i).aemeasurable).mpr inferInstance
  let piM : Measure (Fin d → Matrix n n ℝ) := Measure.pi ν
  have hvec_m : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hmap : μ.map (fun ω i ↦ X i ω) = piM :=
    hX_ind.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable
  have hX_int (i : Fin d) : Integrable (X i) μ :=
    Integrable.of_bound (hX_meas i).aestronglyMeasurable B (hX_bdd i)
  have hcoord_bdd : ∀ᵐ x ∂piM, ∀ i : Fin d, ‖x i‖ ≤ B := by
    have hms : MeasurableSet {x : Fin d → Matrix n n ℝ | ∀ i : Fin d, ‖x i‖ ≤ B} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (continuous_norm.measurable.comp (measurable_pi_apply i)) measurable_const
    rw [← hmap, ae_map_iff hvec_m.aemeasurable hms]
    exact ae_all_iff.mpr hX_bdd
  have hmean_eq (i : Fin d) : ∫ x, x i ∂piM = ∫ ω', X i ω' ∂μ := by
    have hmp := measurePreserving_eval ν i
    have h1 := integral_map (μ := piM) (measurable_pi_apply i).aemeasurable
      (f := id) aestronglyMeasurable_id
    rw [show piM.map (Function.eval i) = ν i from hmp.map_eq] at h1
    exact h1.symm.trans (integral_map (hX_meas i).aemeasurable aestronglyMeasurable_id)
  have hmean_bdd (i : Fin d) : ‖∫ ω', X i ω' ∂μ‖ ≤ B :=
    (norm_integral_le_integral_norm _).trans (by
      have := integral_mono_ae (hX_int i).norm (integrable_const B) (hX_bdd i)
      simpa using this)
  have hprod_int : Integrable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
      ‖∑ i, (q.1 i - q.2 i)‖ ^ p) (piM.prod piM) := by
    have hm : Measurable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
        ‖∑ i, (q.1 i - q.2 i)‖ ^ p) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * (d : ℝ) * B) ^ p) ?_
    have hprod_bdd : ∀ᵐ q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ∂(piM.prod piM),
        (∀ i, ‖q.1 i‖ ≤ B) ∧ (∀ i, ‖q.2 i‖ ≤ B) :=
      Filter.Eventually.and
        ((MeasureTheory.measurePreserving_fst (μ := piM)
          (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)
        ((MeasureTheory.measurePreserving_snd (μ := piM)
          (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)
    filter_upwards [hprod_bdd] with q ⟨hx, hy⟩
    let x := q.1
    let y := q.2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans ?_) hp0.le
    calc ∑ i : Fin d, ‖x i - y i‖
        ≤ ∑ _i : Fin d, (B + B) :=
          Finset.sum_le_sum fun i _ ↦ (norm_sub_le _ _).trans (add_le_add (hx i) (hy i))
      _ = 2 * (d : ℝ) * B := by simp [Finset.sum_const]; ring
  have hjensen := jensen_pi_norm_rpow_le ν hcoord_bdd hmean_eq hmean_bdd hp hprod_int
  have hflip_eq (ε : Fin d → ℤˣ) :
      ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ p ∂(piM.prod piM) =
        ∫ q, ‖∑ i, (ε i : ℝ) • (q.1 i - q.2 i)‖ ^ p ∂(piM.prod piM) := by
    classical
    let s : Finset (Fin d) := Finset.univ.filter fun i ↦ ε i = -1
    have hmp := measurePreserving_flipCoordSet ν s
    have hm_q : Measurable (fun q : (Fin d → Matrix n n ℝ) × (Fin d → Matrix n n ℝ) ↦
        ‖∑ i, (q.1 i - q.2 i)‖ ^ p) := by fun_prop
    have hmap_f := integral_map (μ := piM.prod piM) hmp.measurable.aemeasurable
      hm_q.aestronglyMeasurable
    rw [hmp.map_eq] at hmap_f
    rw [hmap_f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have hsum_eq : ∑ i, ((flipCoordSet s q).1 i - (flipCoordSet s q).2 i) =
        ∑ i, (ε i : ℝ) • (q.1 i - q.2 i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [flipCoordSet, s, h, neg_sub]
    dsimp only
    rw [hsum_eq]
  have hrad_int (ε : Fin d → ℤˣ) : Integrable (fun x : Fin d → Matrix n n ℝ ↦
      ‖∑ i, (ε i : ℝ) • x i‖ ^ p) piM := by
    have hm : Measurable (fun x : Fin d → Matrix n n ℝ ↦ ‖∑ i, (ε i : ℝ) • x i‖ ^ p) := by
      fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (((d : ℝ) * B) ^ p) ?_
    filter_upwards [hcoord_bdd] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans ?_) hp0.le
    calc ∑ i : Fin d, ‖(ε i : ℝ) • x i‖
        ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ ↦ by
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hx i]
      _ = (d : ℝ) * B := by simp [Finset.sum_const]
  have hsymm_le (ε : Fin d → ℤˣ) := pi_signed_diff_rpow_le ν hp0 hprod_int hrad_int ε
  have hexp_bound : ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ p ∂(piM.prod piM) ≤
      (2 : ℝ) ^ (p + 1) * ∫ x, (𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • x i‖ ^ p) ∂piM := by
    have hconst : ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ p ∂(piM.prod piM) =
        𝔼 ε : Fin d → ℤˣ, ∫ q, ‖∑ i, (ε i : ℝ) • (q.1 i - q.2 i)‖ ^ p ∂(piM.prod piM) := by
      simp_rw [← hflip_eq]; rw [Finset.expect_const Finset.univ_nonempty]
    rw [hconst]
    refine (Finset.expect_le_expect fun ε _ ↦ hsymm_le ε).trans_eq ?_
    rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card]
    congr 1
    simp_rw [Fintype.expect_eq_sum_div_card]
    rw [← integral_sum_local _ fun ε _ ↦ hrad_int ε, div_eq_mul_inv, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hlhs_map : ∫ ω, ‖∑ i, (X i ω - ∫ ω', X i ω' ∂μ)‖ ^ p ∂μ =
      ∫ x, ‖∑ i, (x i - ∫ ω', X i ω' ∂μ)‖ ^ p ∂piM := by
    have hm : Measurable (fun x : Fin d → Matrix n n ℝ ↦
        ‖∑ i, (x i - ∫ ω', X i ω' ∂μ)‖ ^ p) := by fun_prop
    rw [← hmap, integral_map hvec_m.aemeasurable hm.aestronglyMeasurable]
  have hrhs_map : ∫ ω, (𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • X i ω‖ ^ p) ∂μ =
      ∫ x, (𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • x i‖ ^ p) ∂piM := by
    have hm : Measurable (fun x : Fin d → Matrix n n ℝ ↦
        𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • x i‖ ^ p) := by
      simp_rw [Fintype.expect_eq_sum_div_card]; fun_prop
    rw [← hmap, integral_map hvec_m.aemeasurable hm.aestronglyMeasurable]
  rw [hlhs_map, hrhs_map]
  exact hjensen.trans hexp_bound

private lemma integral_add_one_rpow_half_le {Z : Ω → ℝ} (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_meas : Measurable Z) {K : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ, Z ω ≤ K) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, (Z ω + 1) ^ (p / 2) ∂μ ≤ (2 : ℝ) ^ p * ((∫ ω, Z ω ^ p ∂μ) ^ (1 / p) + 1) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set Ep : ℝ := (∫ ω, Z ω ^ p ∂μ) ^ (1 / p)
  have hEp0 : 0 ≤ Ep := Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p) _
  have hZp_int : Integrable (fun ω ↦ Z ω ^ p) μ := by
    refine Integrable.of_bound (hZ_meas.pow_const p).aestronglyMeasurable (max K 0 ^ p) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_nn ω) p)]
    exact Real.rpow_le_rpow (hZ_nn ω) (hω.trans (le_max_left _ _)) hp0.le
  have hZhalf_int : Integrable (fun ω ↦ (Z ω + 1) ^ (p / 2)) μ := by
    refine Integrable.of_bound ((hZ_meas.add_const 1).pow_const (p / 2)).aestronglyMeasurable
      ((max K 0 + 1) ^ (p / 2)) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hZ_nn ω]) _)]
    exact Real.rpow_le_rpow (by linarith [hZ_nn ω])
      (by linarith [le_max_left K 0]) (by positivity)
  have hZ1p_int : Integrable (fun ω ↦ (Z ω + 1) ^ p) μ := by
    refine Integrable.of_bound ((hZ_meas.add_const 1).pow_const p).aestronglyMeasurable
      ((max K 0 + 1) ^ p) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hZ_nn ω]) _)]
    exact Real.rpow_le_rpow (by linarith [hZ_nn ω]) (by linarith [le_max_left K 0]) hp0.le
  have hsq_eq : ∀ ω : Ω, ((fun x : ℝ ↦ x ^ 2) ∘ fun ω' ↦ (Z ω' + 1) ^ (p / 2)) ω = (Z ω + 1) ^ p :=
    fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [sq, ← Real.rpow_add (by linarith [hZ_nn ω] : 0 < Z ω + 1),
        show p / 2 + p / 2 = p by ring]
  have hsq_jensen : (∫ ω, (Z ω + 1) ^ (p / 2) ∂μ) ^ 2 ≤ ∫ ω, (Z ω + 1) ^ p ∂μ := by
    have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (by linarith [hZ_nn ω]) _)
      hZhalf_int (hZ1p_int.congr (Filter.Eventually.of_forall fun ω ↦ (hsq_eq ω).symm))
    exact hj.trans_eq (integral_congr_ae (Filter.Eventually.of_forall hsq_eq))
  have hZ1p_le : ∫ ω, (Z ω + 1) ^ p ∂μ ≤ (4 : ℝ) ^ p * (Ep + 1) ^ p := by
    have hpt (ω : Ω) : (Z ω + 1) ^ p ≤ (2 : ℝ) ^ p * Z ω ^ p + (2 : ℝ) ^ p := by
      simpa [Real.mul_rpow zero_le_two (hZ_nn ω), Real.one_rpow] using
        add_rpow_le_two_rpow_local (hZ_nn ω) zero_le_one hp0.le
    have hr1 : Integrable (fun ω ↦ (2 : ℝ) ^ p * Z ω ^ p) μ := hZp_int.const_mul _
    have hr2 : Integrable (fun _ : Ω ↦ (2 : ℝ) ^ p) μ := integrable_const _
    have hint : ∫ ω, (Z ω + 1) ^ p ∂μ ≤ ∫ ω, ((2 : ℝ) ^ p * Z ω ^ p + (2 : ℝ) ^ p) ∂μ :=
      integral_mono hZ1p_int (hr1.add hr2) hpt
    rw [integral_add hr1 hr2, integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hint
    have hEp_p : ∫ ω, Z ω ^ p ∂μ = Ep ^ p := by
      dsimp only [Ep]
      rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p),
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hEp_le : Ep ^ p + 1 ≤ 2 * (Ep + 1) ^ p := by
      linarith [Real.rpow_le_rpow hEp0 (by linarith : Ep ≤ Ep + 1) hp0.le,
        Real.one_le_rpow (by linarith : (1 : ℝ) ≤ Ep + 1) hp0.le]
    have h2_le_2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hp
    calc ∫ ω, (Z ω + 1) ^ p ∂μ ≤ (2 : ℝ) ^ p * (Ep ^ p + 1) := by rw [← hEp_p]; linarith
      _ ≤ (2 : ℝ) ^ p * (2 * (Ep + 1) ^ p) :=
          mul_le_mul_of_nonneg_left hEp_le (Real.rpow_nonneg zero_le_two p)
      _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (Ep + 1) ^ p) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2_le_2p (Real.rpow_nonneg (by positivity) p))
            (Real.rpow_nonneg zero_le_two p)
      _ = (4 : ℝ) ^ p * (Ep + 1) ^ p := by
          rw [← mul_assoc, ← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  have hrhs_sq : (4 : ℝ) ^ p * (Ep + 1) ^ p = ((2 : ℝ) ^ p * (Ep + 1) ^ (p / 2)) ^ 2 := by
    rw [mul_pow, sq ((2 : ℝ) ^ p), ← Real.mul_rpow zero_le_two zero_le_two,
      sq ((Ep + 1) ^ (p / 2)), ← Real.rpow_add (by positivity : 0 < Ep + 1),
      show p / 2 + p / 2 = p by ring]
    norm_num
  rw [hrhs_sq] at hZ1p_le
  exact (sq_le_sq₀ (integral_nonneg fun ω ↦ Real.rpow_nonneg (by linarith [hZ_nn ω]) _)
    (by positivity)).mp (hsq_jensen.trans hZ1p_le)

private lemma algebra_rpow_combine {d : ℕ} (hd_real : (0 : ℝ) < d) {M p Ep : ℝ}
    (hM : 0 ≤ M) (hp : 1 ≤ p) (hEp0 : 0 ≤ Ep) (hlog0 : 0 ≤ Real.log (d : ℝ)) :
    let a : ℝ := 2048 * M * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))
    (1 / (d : ℝ)) ^ p * ((2 : ℝ) ^ (p + 1) *
      ((128 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) * M * Real.sqrt (d : ℝ)) ^ p *
        ((2 : ℝ) ^ p * (Ep + 1) ^ (p / 2)))) ≤
      ((a * Real.sqrt p / 2) * Real.sqrt (Ep + 1)) ^ p := by
  intro a
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p1 : (2 : ℝ) ^ (p + 1) ≤ (4 : ℝ) ^ p := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one,
      show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hp)
      (Real.rpow_nonneg zero_le_two p)
  set C1 : ℝ := 128 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) * M * Real.sqrt (d : ℝ)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hbase_eq : (1 / (d : ℝ)) * (4 * C1 * 2) = a * Real.sqrt p / 2 := by
    dsimp only [a, C1]
    rw [Real.sqrt_div hlog0]
    have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_real).ne'
    field_simp [hd_real.ne', hsd]
    rw [Real.sq_sqrt hd_real.le]; ring
  have hpow_eq : (1 / (d : ℝ)) ^ p * ((4 : ℝ) ^ p * (C1 ^ p * ((2 : ℝ) ^ p * (Ep + 1) ^ (p / 2)))) =
      ((a * Real.sqrt p / 2) * Real.sqrt (Ep + 1)) ^ p := by
    have hE_eq : (Ep + 1) ^ (p / 2) = (Real.sqrt (Ep + 1)) ^ p := by
      rw [Real.sqrt_eq_rpow (Ep + 1), ← Real.rpow_mul (by positivity : 0 ≤ Ep + 1),
        show (1 / 2 : ℝ) * p = p / 2 by ring]
    symm
    rw [← hbase_eq, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) zero_le_two,
      Real.mul_rpow (by norm_num) hC1_nn, ← hE_eq]
    ring
  calc (1 / (d : ℝ)) ^ p * ((2 : ℝ) ^ (p + 1) * (C1 ^ p * ((2 : ℝ) ^ p * (Ep + 1) ^ (p / 2))))
      ≤ (1 / (d : ℝ)) ^ p * ((4 : ℝ) ^ p * (C1 ^ p * ((2 : ℝ) ^ p * (Ep + 1) ^ (p / 2)))) := by
        gcongr
    _ = ((a * Real.sqrt p / 2) * Real.sqrt (Ep + 1)) ^ p := hpow_eq

private lemma rademacher_vecMulVec_pointwise_le {d : ℕ} (hd_pos : 0 < d) {M p : ℝ}
    (hM : 0 ≤ M) (hp : 1 ≤ p)
    (hplog : Real.sqrt (p + Real.log (d : ℝ)) ≤ 2 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)))
    {E : Matrix n n ℝ} (hE_norm : ‖E‖ ≤ 1)
    (y : Fin d → EuclideanSpace ℝ n) (hy_bdd : ∀ i, ‖y i‖ ≤ M) :
    let z := ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (y i).ofLp (y i).ofLp - E‖
    (𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ≤
      (128 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) * M * Real.sqrt (d : ℝ)) ^ p *
        (z + 1) ^ (p / 2) := by
  intro z
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have inst_ne : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hlog0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd_pos)
  have hkh := rademacher_lp_vecMulVec_sum_le_card_index y hp
  simp only [Fintype.card_fin] at hkh
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦ ‖y i‖) ≤ M :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hy_bdd i
  have hsum_le : ‖∑ i : Fin d, vecMulVec (y i).ofLp (y i).ofLp‖ ≤ (d : ℝ) * (z + 1) := by
    have htri : ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (y i).ofLp (y i).ofLp‖ ≤ z + ‖E‖ := by
      have hadd := norm_add_le ((1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (y i).ofLp (y i).ofLp - E) E
      rwa [sub_add_cancel] at hadd
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div,
      div_le_iff₀ hd_real] at htri
    nlinarith
  have h1 : (𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) ≤
      128 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) * M * Real.sqrt (d : ℝ) *
        Real.sqrt (z + 1) := by
    let i0 : Fin d := ⟨0, hd_pos⟩
    have hsq_sum :
        Real.sqrt ‖∑ i, vecMulVec (y i).ofLp (y i).ofLp‖ ≤ Real.sqrt ((d : ℝ) * (z + 1)) :=
      Real.sqrt_le_sqrt hsum_le
    have hsup0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦ ‖y i‖ :=
      le_trans (norm_nonneg (y i0)) (Finset.le_sup' (fun i ↦ ‖y i‖) (Finset.mem_univ i0))
    have hm1 : 64 * Real.sqrt (p + Real.log (d : ℝ)) ≤
        128 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) := by linarith
    have hm2 : 64 * Real.sqrt (p + Real.log (d : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦ ‖y i‖) ≤
        128 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) * M :=
      mul_le_mul hm1 hsup_le hsup0 (by positivity)
    have hm3 := mul_le_mul hm2 hsq_sum (Real.sqrt_nonneg _) (by positivity)
    exact hkh.trans (hm3.trans_eq (by rw [Real.sqrt_mul hd_real.le]; ring))
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
    h1 hp0.le
  rw [← Real.rpow_mul (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow (z + 1), ← Real.rpow_mul (by positivity : 0 ≤ z + 1),
    show (1 / 2 : ℝ) * p = p / 2 by ring] at hrpow
  exact hrpow

/-- **Self-bounding $L^p$ inequality for empirical covariance deviation (`2 ≤ d`).** For `d ≥ 2`
independent vectors `Y_i : Ω → EuclideanSpace ℝ n` with `‖Y_i‖ ≤ M` a.e. and common mean outer
product `E` satisfying `‖E‖_2 ≤ 1`, the `p`-th moment `E_p` (`1 ≤ p`) of
`Z = ‖(1/d) ∑ Y_i Y_iᵀ - E‖_2` satisfies `E_p ≤ (a √p / 2) √(E_p + 1)` with
`a = 2048 M √(log d / d)`. -/
theorem operator_sampling_moment_le {d : ℕ} (hd : 2 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    {Y : Fin d → Ω → EuclideanSpace ℝ n} (hY_ind : iIndepFun Y μ) (hY_meas : ∀ i, Measurable (Y i))
    (hY_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M) {E : Matrix n n ℝ}
    (hE_eq : ∀ i, ∫ ω, vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂μ = E) (hE_norm : ‖E‖ ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    let Z : Ω → ℝ := fun ω ↦
      ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (Y i ω).ofLp (Y i ω).ofLp - E‖
    let a : ℝ := 2048 * M * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))
    (∫ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤
      (a * Real.sqrt p / 2) * Real.sqrt ((∫ ω, Z ω ^ p ∂μ) ^ (1 / p) + 1) := by
  intro Z a
  let inst_ms : MeasurableSpace (Matrix n n ℝ) := borel (Matrix n n ℝ)
  have inst_bs : BorelSpace (Matrix n n ℝ) := ⟨rfl⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have inst_ne : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let g : EuclideanSpace ℝ n → Matrix n n ℝ := fun v ↦ vecMulVec v.ofLp v.ofLp
  have hg_cont : Continuous g := by
    apply continuous_matrix; intro r c
    exact ((continuous_apply r).comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ))).mul
      ((continuous_apply c).comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)))
  let X : Fin d → Ω → Matrix n n ℝ := fun i ω ↦ g (Y i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hg_cont.measurable.comp (hY_meas i)
  have hX_ind : iIndepFun X μ := hY_ind.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
  have hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M ^ 2 := fun i ↦ by
    filter_upwards [hY_bdd i] with ω hω
    rw [show X i ω = vecMulVec (Y i ω).ofLp (Y i ω).ofLp from rfl, l2_opNorm_vecMulVec_self]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hZ_eq (ω : Ω) : Z ω = (1 / (d : ℝ)) * ‖∑ i : Fin d, (X i ω - ∫ ω', X i ω' ∂μ)‖ := by
    have hsum_sub : (1 / (d : ℝ)) • ∑ i : Fin d, X i ω - E =
        (1 / (d : ℝ)) • ∑ i : Fin d, (X i ω - ∫ ω', X i ω' ∂μ) := by
      have hcongr : ∑ i : Fin d, (X i ω - ∫ ω', X i ω' ∂μ) =
          (∑ i : Fin d, X i ω) - (d : ℝ) • E := by
        rw [Finset.sum_sub_distrib]
        have hmean_sum : ∑ i : Fin d, ∫ ω', X i ω' ∂μ = (d : ℝ) • E := by
          rw [Finset.sum_congr rfl fun i _ ↦ hE_eq i, Finset.sum_const, Finset.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ d E]
        rw [hmean_sum]
      rw [hcongr, smul_sub, smul_smul, one_div_mul_cancel hd_real.ne', one_smul]
    dsimp only [Z]
    rw [hsum_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsymm := centered_sum_rpow_le_rademacher hX_ind hX_meas hX_bdd hp
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hinv : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / 2) hinv
      simpa [Real.exp_neg] using this
    exact ((Real.le_log_iff_exp_le zero_lt_two).mpr hexp).trans (Real.log_le_log zero_lt_two hd2)
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hplog : Real.sqrt (p + Real.log (d : ℝ)) ≤
      2 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) := by
    have hsum : p + Real.log (d : ℝ) ≤ 4 * p * Real.log (d : ℝ) := by
      linarith [show p ≤ 2 * p * Real.log (d : ℝ) by nlinarith,
        le_mul_of_one_le_left hlog0 hp]
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ p + Real.log (d : ℝ)),
      Real.sq_sqrt hp0.le, Real.sq_sqrt hlog0]
  have hinner_ae : ∀ᵐ ω ∂μ, (𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • X i ω‖ ^ p) ≤
      (128 * Real.sqrt p * Real.sqrt (Real.log (d : ℝ)) * M * Real.sqrt (d : ℝ)) ^ p *
        (Z ω + 1) ^ (p / 2) := by
    filter_upwards [ae_all_iff.mpr hY_bdd] with ω hω
    exact rademacher_vecMulVec_pointwise_le hd_pos hM hp hplog hE_norm (fun i ↦ Y i ω) hω
  have hZ_meas : Measurable Z := by
    let inst_na : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    have hc : Continuous (fun M : Matrix n n ℝ ↦ ‖(1 / (d : ℝ)) • M - E‖) :=
      by fun_prop
    exact hc.measurable.comp (Finset.measurable_sum _ fun i _ ↦ hX_meas i)
  have hZ_bdd : ∀ᵐ ω ∂μ, Z ω ≤ M ^ 2 + 1 := by
    filter_upwards [ae_all_iff.mpr hX_bdd] with ω hω
    calc Z ω ≤ ‖(1 / (d : ℝ)) • ∑ i : Fin d, X i ω‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ (1 / (d : ℝ)) * (∑ _i : Fin d, M ^ 2) + 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact add_le_add (mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hω i)) (by positivity)) hE_norm
      _ = M ^ 2 + 1 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hd_real.ne']
  have hrad_int_ω : Integrable (fun ω ↦ 𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • X i ω‖ ^ p) μ := by
    have hm : Measurable (fun ω ↦ 𝔼 ε : Fin d → ℤˣ, ‖∑ i, (ε i : ℝ) • X i ω‖ ^ p) := by
      simp_rw [Fintype.expect_eq_sum_div_card]; fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (((d : ℝ) * M ^ 2) ^ p) ?_
    filter_upwards [ae_all_iff.mpr hX_bdd] with ω hω
    rw [Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine (Finset.expect_le_expect fun ε _ ↦ ?_).trans_eq
      (Finset.expect_const Finset.univ_nonempty _)
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans ?_) hp0.le
    calc ∑ i : Fin d, ‖(ε i : ℝ) • X i ω‖
        ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hω i]
      _ = (d : ℝ) * M ^ 2 := by simp [Finset.sum_const]
  have hZhalf_int : Integrable (fun ω ↦ (Z ω + 1) ^ (p / 2)) μ := by
    refine Integrable.of_bound ((hZ_meas.add_const 1).pow_const (p / 2)).aestronglyMeasurable
      ((M ^ 2 + 2) ^ (p / 2)) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  set Ep : ℝ := (∫ ω, Z ω ^ p ∂μ) ^ (1 / p)
  have hEp0 : 0 ≤ Ep :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  have hZhalf_le := integral_add_one_rpow_half_le (fun _ ↦ norm_nonneg _) hZ_meas hZ_bdd hp
  have hEp_pow : ∫ ω, Z ω ^ p ∂μ ≤ ((a * Real.sqrt p / 2) * Real.sqrt (Ep + 1)) ^ p := by
    have hlhs : ∫ ω, Z ω ^ p ∂μ =
        (1 / (d : ℝ)) ^ p * ∫ ω, ‖∑ i, (X i ω - ∫ ω', X i ω' ∂μ)‖ ^ p ∂μ := by
      have hcongr : ∫ ω, Z ω ^ p ∂μ =
          ∫ ω, ((1 / (d : ℝ)) ^ p * ‖∑ i, (X i ω - ∫ ω', X i ω' ∂μ)‖ ^ p) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only
          rw [hZ_eq ω, Real.mul_rpow (by positivity) (norm_nonneg _)])
      rw [hcongr, integral_const_mul]
    rw [hlhs]
    have h1 := mul_le_mul_of_nonneg_left hsymm
      (Real.rpow_nonneg (by positivity : 0 ≤ 1 / (d : ℝ)) p)
    have h2 := integral_mono_ae hrad_int_ω (hZhalf_int.const_mul _) hinner_ae
    rw [integral_const_mul] at h2
    have h3 := algebra_rpow_combine hd_real hM hp hEp0 hlog0
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hZhalf_le (by positivity)))
        (by positivity)) (by positivity)).trans h3)
  calc Ep ≤ (((a * Real.sqrt p / 2) * Real.sqrt (Ep + 1)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hEp_pow
          (by positivity)
    _ = (a * Real.sqrt p / 2) * Real.sqrt (Ep + 1) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma min_le_of_self_bounding {e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b)
    (h : e ≤ (b / 2) * Real.sqrt (e + 1)) :
    min e 1 ≤ b ∧ (b ≤ 1 → e ≤ b) := by
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  by_cases he1 : e < 1
  · have heb : e ≤ b := by
      have h1 : Real.sqrt (e + 1) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
      have h2 : e ≤ (b / 2) * Real.sqrt 2 := h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      nlinarith
    exact ⟨(min_le_left e 1).trans heb, fun _ ↦ heb⟩
  · push Not at he1
    have hsq : e ^ 2 ≤ (b ^ 2 / 4) * (2 * e) := by
      have h1 := pow_le_pow_left₀ he h 2
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith)] at h1
      nlinarith
    have hb2 : 2 ≤ b ^ 2 := by
      have he_pos : 0 < e := by linarith
      have hmul : 2 * e ≤ b ^ 2 * e := by nlinarith
      exact le_of_mul_le_mul_right hmul he_pos
    have hb1 : 1 < b := by
      by_contra hle; push Not at hle; nlinarith
    exact ⟨(min_le_right e 1).trans hb1.le, fun hle ↦ absurd hb1 (not_lt.mpr hle)⟩

/-- **Truncated $L^p$-moment bound for random rank-one operator sampling.** For `2 ≤ d`, `0 ≤ M`,
`‖E‖_2 ≤ 1`, and every `1 ≤ p`, with `a = 2048 M √(log d / d)`,
`min ((∫ ω, ‖(1/d) ∑ Y_i Y_iᵀ - E‖_2 ^ p ∂μ) ^ (1 / p)) 1 ≤ a * √p`. -/
theorem operator_sampling_min_moment_le {d : ℕ} (hd : 2 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    {Y : Fin d → Ω → EuclideanSpace ℝ n} (hY_ind : iIndepFun Y μ) (hY_meas : ∀ i, Measurable (Y i))
    (hY_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M) {E : Matrix n n ℝ}
    (hE_eq : ∀ i, ∫ ω, vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂μ = E) (hE_norm : ‖E‖ ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    let a : ℝ := 2048 * M * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))
    min ((∫ ω, ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (Y i ω).ofLp (Y i ω).ofLp - E‖ ^ p ∂μ) ^
        (1 / p)) 1 ≤ a * Real.sqrt p := by
  intro a
  have hm := operator_sampling_moment_le hd hM hY_ind hY_meas hY_bdd hE_eq hE_norm hp
  have hd2 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog : 0 ≤ Real.log (d : ℝ) := (Real.log_pos hd2).le
  have he_nn : 0 ≤ (∫ ω,
      ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (Y i ω).ofLp (Y i ω).ofLp - E‖ ^ p ∂μ) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  exact (min_le_of_self_bounding he_nn (by positivity) hm).1

/-- **Rudelson–Vershynin Operator-Norm Law of Large Numbers (Expectation Bound).** When `2 ≤ d`
and `a = 2048 M √(log d / d) ≤ 1`, `∫ ω, ‖(1/d) ∑ Y_i Y_iᵀ - E‖_2 ∂μ ≤ a`. -/
theorem operator_sampling_expectation_le {d : ℕ} (hd : 2 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    {Y : Fin d → Ω → EuclideanSpace ℝ n} (hY_ind : iIndepFun Y μ) (hY_meas : ∀ i, Measurable (Y i))
    (hY_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M) {E : Matrix n n ℝ}
    (hE_eq : ∀ i, ∫ ω, vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂μ = E) (hE_norm : ‖E‖ ≤ 1)
    (ha : 2048 * M * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) ≤ 1) :
    ∫ ω, ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (Y i ω).ofLp (Y i ω).ofLp - E‖ ∂μ ≤
      2048 * M * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  have hm := operator_sampling_moment_le hd hM hY_ind hY_meas hY_bdd hE_eq hE_norm le_rfl
  simp only [div_one, Real.rpow_one, Real.sqrt_one, mul_one] at hm
  have hd2 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog : 0 ≤ Real.log (d : ℝ) := (Real.log_pos hd2).le
  exact (min_le_of_self_bounding (integral_nonneg fun _ ↦ norm_nonneg _)
    (by positivity) hm).2 ha

/-- **Rudelson–Vershynin Operator-Norm Sampling Sub-Gaussian Tail (`0 ≤ t < 1`).** For `2 ≤ d`,
`0 < M`, and every `t ∈ [0, 1)`, with `a = 2048 M √(log d / d)`,
`μ.real {ω | t < ‖(1/d) ∑ Y_i Y_iᵀ - E‖_2} ≤ 2 * exp(-t^2 / (2 * e * a^2))`. -/
theorem operator_sampling_probReal_gt_le {d : ℕ} (hd : 2 ≤ d) {M : ℝ} (hM : 0 < M)
    {Y : Fin d → Ω → EuclideanSpace ℝ n} (hY_ind : iIndepFun Y μ) (hY_meas : ∀ i, Measurable (Y i))
    (hY_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M) {E : Matrix n n ℝ}
    (hE_eq : ∀ i, ∫ ω, vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂μ = E) (hE_norm : ‖E‖ ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let a : ℝ := 2048 * M * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))
    μ.real {ω | t < ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (Y i ω).ofLp (Y i ω).ofLp - E‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * Real.exp 1 * a ^ 2)) := by
  intro a
  let inst_ms : MeasurableSpace (Matrix n n ℝ) := borel (Matrix n n ℝ)
  have inst_bs : BorelSpace (Matrix n n ℝ) := ⟨rfl⟩
  let Z : Ω → ℝ := fun ω ↦
    ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (Y i ω).ofLp (Y i ω).ofLp - E‖
  let W : Ω → ℝ := fun ω ↦ min (Z ω) 1
  have hd2 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd2
  have hd_real : (0 : ℝ) < d := by positivity
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hZ_meas : Measurable Z := by
    have hg : Continuous (fun v : EuclideanSpace ℝ n ↦ vecMulVec v.ofLp v.ofLp) := by
      apply continuous_matrix; intro r c
      exact ((continuous_apply r).comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ))).mul
        ((continuous_apply c).comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)))
    let inst_na : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    have hc : Continuous (fun M : Matrix n n ℝ ↦ ‖(1 / (d : ℝ)) • M - E‖) :=
      by fun_prop
    exact hc.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hg.measurable.comp (hY_meas i))
  have hW_meas : Measurable W := hZ_meas.min measurable_const
  have hW_nonneg (ω : Ω) : 0 ≤ W ω := le_min (norm_nonneg _) zero_le_one
  have hW_int (p : ℝ) (hp : 1 ≤ p) : Integrable (fun ω ↦ |W ω| ^ p) μ := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp hW_meas).pow_const p).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), abs_of_nonneg (hW_nonneg ω)]
    exact Real.rpow_le_one (hW_nonneg ω) (min_le_right _ _) (zero_le_one.trans hp)
  have hW_mom (p : ℝ) (hp : 1 ≤ p) : (∫ ω, |W ω| ^ p ∂μ) ^ (1 / p) ≤ a * Real.sqrt p := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hZp_int : Integrable (fun ω ↦ Z ω ^ p) μ := by
      refine Integrable.of_bound (hZ_meas.pow_const p).aestronglyMeasurable ((M ^ 2 + 1) ^ p) ?_
      filter_upwards [ae_all_iff.mpr hY_bdd] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      calc Z ω ≤ ‖(1 / (d : ℝ)) • ∑ i : Fin d, vecMulVec (Y i ω).ofLp (Y i ω).ofLp‖ + ‖E‖ :=
            norm_sub_le _ _
        _ ≤ (1 / (d : ℝ)) * (∑ i : Fin d, ‖vecMulVec (Y i ω).ofLp (Y i ω).ofLp‖) + 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) hE_norm
        _ ≤ (1 / (d : ℝ)) * (∑ _i : Fin d, M ^ 2) + 1 := by
            gcongr with i _
            rw [l2_opNorm_vecMulVec_self]
            exact pow_le_pow_left₀ (norm_nonneg _) (hω i) 2
        _ = M ^ 2 + 1 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hd_real.ne']
    have h1 : (∫ ω, |W ω| ^ p ∂μ) ^ (1 / p) ≤ min ((∫ ω, Z ω ^ p ∂μ) ^ (1 / p)) 1 := by
      refine le_min ?_ ?_
      · refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          (integral_mono (hW_int p hp) hZp_int fun ω ↦ ?_) (by positivity)
        rw [abs_of_nonneg (hW_nonneg ω)]
        exact Real.rpow_le_rpow (hW_nonneg ω) (min_le_left _ _) hp0.le
      · have hle1 : ∫ ω, |W ω| ^ p ∂μ ≤ 1 := by
          calc ∫ ω, |W ω| ^ p ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
                integral_mono (hW_int p hp) (integrable_const 1) fun ω ↦ by
                  rw [abs_of_nonneg (hW_nonneg ω)]
                  exact Real.rpow_le_one (hW_nonneg ω) (min_le_right _ _) hp0.le
            _ = 1 := by simp
        exact Real.rpow_le_one (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hle1
          (by positivity)
    have hm := operator_sampling_moment_le hd hM.le hY_ind hY_meas hY_bdd hE_eq hE_norm hp
    exact h1.trans (min_le_of_self_bounding
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
      (by positivity) hm).1
  have hset_eq : {ω | t < Z ω} = {ω | t < |W ω|} := by
    ext ω
    simp only [mem_ofPred_eq, abs_of_nonneg (hW_nonneg ω), W, lt_min_iff]
    exact ⟨fun h ↦ ⟨h, ht1⟩, fun h ↦ h.1⟩
  rw [hset_eq]
  exact measureReal_gt_le_of_rpow_moment_le hW_meas.aemeasurable ha_pos hW_int hW_mom ht0

/-- Non-vacuity witness for `operator_sampling_probReal_gt_le` on nontrivial `Fin 2 → Bool` with
two independent random basis vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_operator_sampling_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (Y : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2))
      (E : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial (Fin 2 → Bool) ∧
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      IsProbabilityMeasure μ ∧
      iIndepFun Y μ ∧
      (∀ i, Measurable (Y i)) ∧
      (∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ (1 : ℝ)) ∧
      (∀ i, ∫ ω, vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂μ = E) ∧
      ‖E‖ ≤ 1 ∧
      μ.real {ω | (1 / 2 : ℝ) <
          ‖(1 / (2 : ℝ)) • ∑ i : Fin 2, vecMulVec (Y i ω).ofLp (Y i ω).ofLp - E‖} ≤
        2 * Real.exp (-(1 / 2 : ℝ) ^ 2 /
          (2 * Real.exp 1 * (2048 * 1 * Real.sqrt (Real.log 2 / 2)) ^ 2)) := by
  let ν0 : Measure Bool := Measure.dirac true
  let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ ν0
  let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let Y : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ if ω i then v0 else v0
  let E : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec v0.ofLp v0.ofLp
  have hY_eq (i : Fin 2) : Y i = fun _ ↦ v0 := by ext ω; simp [Y]
  have hY_meas (i : Fin 2) : Measurable (Y i) := by rw [hY_eq i]; exact measurable_const
  have hY_ind : iIndepFun Y μ := by
    have heq : Y = fun i (ω : Fin 2 → Bool) ↦ (fun _ : Bool ↦ v0) (ω i) := by
      ext i ω; simp [Y]
    rw [heq]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ _ ↦ v0) (fun _ ↦ measurable_const)
  have hv0_norm : ‖v0‖ = 1 := by
    have hsq : ‖v0‖ ^ 2 = 1 := by
      rw [show ‖v0‖ ^ 2 = ∑ k : Fin 2, v0.ofLp k ^ 2 by
        simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) v0,
        Fin.sum_univ_two]
      norm_num [v0]
    nlinarith [norm_nonneg v0]
  have hY_bdd (i : Fin 2) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by simp [Y, hv0_norm]
  have hE_eq (i : Fin 2) : ∫ ω, vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂μ = E := by
    simp [Y, E]
  have hE_norm : ‖E‖ ≤ 1 := by rw [l2_opNorm_vecMulVec_self, hv0_norm, one_pow]
  have htail := operator_sampling_probReal_gt_le (μ := μ) (by decide : 2 ≤ 2) zero_lt_one
    hY_ind hY_meas hY_bdd hE_eq hE_norm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  simp only [Nat.cast_ofNat] at htail
  exact ⟨μ, Y, E, inferInstance, inferInstance, inferInstance, hY_ind, hY_meas, hY_bdd,
    hE_eq, hE_norm, htail⟩

end Symmetrization

end Matrix

end
