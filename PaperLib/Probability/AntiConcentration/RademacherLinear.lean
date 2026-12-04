/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Linear Forms of Independent Rademacher Variables: Anti-Concentration and Extremal Bounds

This module bridges `ProbabilityTheory.rademacherProductMeasure` and
`ProbabilityTheory.uniformBoolCubeMeasure`, proves reflection symmetry of linear Rademacher forms
$\langle v, \varepsilon\rangle$, computes exact second moments and fourth-moment Khintchine bounds,
establishes unconditional Paley–Zygmund two-sided and one-sided anti-concentration inequalities for
every threshold $t \in [0, 1]$, and evaluates the exact extremal probabilities on $\mathbb{R}^6$ at
the normalized all-ones vector $v = (1/\sqrt{6}, \dots, 1/\sqrt{6})$. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.ProbabilityTheory.rademacherProductMeasure_eq_uniformBoolCubeMeasure`,
  `PaperLib.ProbabilityTheory.rademacherProductMeasure_map_neg`,
  `PaperLib.ProbabilityTheory.rademacherLinear_oneSided_ge_half_twoSided`: identification of
  `rademacherProductMeasure` with `uniformBoolCubeMeasure`, invariance under bitwise negation, and
  comparison between one-sided and two-sided tail probabilities.
- `PaperLib.ProbabilityTheory.integral_inner_rademacherEuclideanVec_sq`,
  `PaperLib.ProbabilityTheory.integral_inner_rademacherEuclideanVec_pow_four_le`: second-moment
  identity $\mathbb{E}[\langle v, \varepsilon\rangle^2] = \|v\|_2^2$ and fourth-moment bound
  $\mathbb{E}[\langle v, \varepsilon\rangle^4] \le 3\|v\|_2^4$.
- `PaperLib.ProbabilityTheory.rademacherLinear_twoSided_antiConcentration`,
  `PaperLib.ProbabilityTheory.rademacherLinear_oneSided_antiConcentration`,
  `PaperLib.ProbabilityTheory.rademacherLinear_half_antiConcentration`: unconditional Paley–Zygmund
  lower bounds $(1 - t^2)^2 / 3$ (two-sided) and $(1 - t^2)^2 / 6$ (one-sided) for all
  $t \in [0, 1]$, with the specialization $t = 1/2$ giving $3/32$.
- `PaperLib.ProbabilityTheory.rademacherLinear_fin6_extremal`: exact values $7/32$ (two-sided)
  and $7/64$ (one-sided) on `Fin 6` for $v = (1/\sqrt{6}, \dots, 1/\sqrt{6})$.

## References

- Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018. DOI: `10.1017/9781108231596`.
- Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013.
  DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
- Stephen J. Montgomery-Smith, "The Distribution of Rademacher Sums", *Proceedings of the American
  Mathematical Society* (1990). DOI: `10.1090/s0002-9939-1990-1013975-0`.
- Nathan Keller and Ohad Klein, "Proof of Tomaszewski's conjecture on randomly signed sums",
  *Advances in Mathematics* (2022). DOI: `10.1016/j.aim.2022.108558`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Measure equivalence and reflection symmetry on the Boolean hypercube -/

/-- `rademacherProductMeasure ι` coincides with `uniformBoolCubeMeasure ι`. -/
theorem rademacherProductMeasure_eq_uniformBoolCubeMeasure (ι : Type*) [Fintype ι] :
    rademacherProductMeasure ι = uniformBoolCubeMeasure ι := by
  classical
  rw [rademacherProductMeasure_def, uniformBoolCubeMeasure_def]
  congr 1
  funext _
  rw [Measure.ext_iff_singleton]
  have hcard : (Finset.univ : Finset Bool).card = 2 := by decide
  rintro (_ | _)
  · simp only [bernoulliMeasure_apply, measurableSet_singleton, Measure.uniformOfFinset_apply,
      Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte,
      hcard, Nat.cast_ofNat, ENNReal.div_eq_inv_mul]
    have hcard1 : (Finset.univ.filter (fun x : Bool ↦ x = false)).card = 1 := by decide
    rw [hcard1]
    simp only [Nat.cast_one, mul_one, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    norm_num only
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  · simp only [bernoulliMeasure_apply, measurableSet_singleton, Measure.uniformOfFinset_apply,
      Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true,
      hcard, Nat.cast_ofNat, ENNReal.div_eq_inv_mul]
    have hcard1 : (Finset.univ.filter (fun x : Bool ↦ x = true)).card = 1 := by decide
    rw [hcard1]
    simp only [Nat.cast_one, mul_one, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- Bitwise negation `ω ↦ fun i ↦ !ω i` preserves `rademacherProductMeasure ι`. -/
theorem rademacherProductMeasure_map_neg (ι : Type*) [Fintype ι] :
    (rademacherProductMeasure ι).map (fun ω : ι → Bool ↦ fun i ↦ !ω i) =
      rademacherProductMeasure ι := by
  rw [rademacherProductMeasure_eq_uniformBoolCubeMeasure]
  refine Measure.ext fun s hs ↦ ?_
  have hmeas : Measurable (fun ω : ι → Bool ↦ fun i ↦ !ω i) :=
    measurable_pi_iff.mpr fun i ↦ Measurable.comp (by fun_prop) (measurable_pi_apply i)
  rw [Measure.map_apply hmeas hs,
    uniformBoolCubeMeasure_apply, uniformBoolCubeMeasure_apply]
  congr 2
  have hbij : Set.BijOn (fun ω : ι → Bool ↦ fun i ↦ !ω i)
      ((fun ω : ι → Bool ↦ fun i ↦ !ω i) ⁻¹' s) s := by
    refine ⟨fun _ h ↦ h, fun ω₁ _ ω₂ _ h ↦ ?_, fun ω hω ↦ ⟨fun i ↦ !ω i, ?_, ?_⟩⟩
    · ext i
      have hi := congr_fun h i
      cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp_all
    · simp only [Set.mem_preimage, Bool.not_not]
      exact hω
    · ext i; simp
  exact hbij.ncard_eq

/-- Sign symmetry of linear Rademacher projections: the one-sided upper tail at threshold `t` is
at least half of the two-sided tail. -/
theorem rademacherLinear_oneSided_ge_half_twoSided {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (t : ℝ) :
    (1 / 2 : ℝ) * (rademacherProductMeasure ι).real
        {ω | t ≤ |⟪v, rademacherEuclideanVec ι ω⟫|} ≤
      (rademacherProductMeasure ι).real
        {ω | t ≤ ⟪v, rademacherEuclideanVec ι ω⟫} := by
  classical
  let S : (ι → Bool) → ℝ := fun ω ↦ ⟪v, rademacherEuclideanVec ι ω⟫
  let negBool : (ι → Bool) → (ι → Bool) := fun ω i ↦ !ω i
  have hmeas_S : Measurable S := by
    have hcont : Continuous (fun ω : ι → Bool ↦ rademacherEuclideanVec ι ω) :=
      continuous_of_discreteTopology
    exact (continuous_const.inner hcont).measurable
  have hmeas_neg : Measurable negBool :=
    measurable_pi_iff.mpr fun i ↦ Measurable.comp (by fun_prop) (measurable_pi_apply i)
  have hS_neg : ∀ ω, S (negBool ω) = -S ω := by
    intro ω
    simp only [S, negBool, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      rademacherEuclideanVec_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hω : ω i = true <;> simp [hω]
  have hmap := rademacherProductMeasure_map_neg ι
  have hmeas_Ici : MeasurableSet {ω | t ≤ S ω} := measurableSet_Ici.preimage hmeas_S
  have hsymm : (rademacherProductMeasure ι).real {ω | t ≤ -S ω} =
      (rademacherProductMeasure ι).real {ω | t ≤ S ω} := by
    have hpre : negBool ⁻¹' {ω | t ≤ S ω} = {ω | t ≤ -S ω} := by
      ext ω
      simp [hS_neg]
    calc
      (rademacherProductMeasure ι).real {ω | t ≤ -S ω}
        = (rademacherProductMeasure ι).real (negBool ⁻¹' {ω | t ≤ S ω}) := by rw [hpre]
      _ = ((rademacherProductMeasure ι).map negBool).real {ω | t ≤ S ω} := by
        rw [map_measureReal_apply hmeas_neg hmeas_Ici]
      _ = (rademacherProductMeasure ι).real {ω | t ≤ S ω} := by rw [hmap]
  have hsub : {ω | t ≤ |S ω|} ⊆ {ω | t ≤ S ω} ∪ {ω | t ≤ -S ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, le_abs] at hω ⊢
    exact hω
  have hunion : (rademacherProductMeasure ι).real {ω | t ≤ |S ω|} ≤
      (rademacherProductMeasure ι).real {ω | t ≤ S ω} +
        (rademacherProductMeasure ι).real {ω | t ≤ -S ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

/-! ### 2. Second and fourth moments and Paley–Zygmund anti-concentration -/

private lemma sum_bool_flip_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : (ι → Bool) → ℝ) (hg : ∀ ω, g (Function.update ω i (!ω i)) = g ω) :
    (∑ ω : ι → Bool, (if ω i then (1 : ℝ) else -1) * g ω) = 0 := by
  let flip : (ι → Bool) → (ι → Bool) := fun ω ↦ Function.update ω i (!ω i)
  have hsum_eq : (∑ ω : ι → Bool, (if ω i then (1 : ℝ) else -1) * g ω) =
      ∑ ω : ι → Bool, (if (flip ω) i then (1 : ℝ) else -1) * g (flip ω) := by
    refine (Finset.sum_bij (fun ω _ ↦ flip ω) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
    · intro ω₁ _ ω₂ _ h
      ext k
      by_cases hki : k = i
      · subst hki
        have hk := congr_fun h k
        simp only [flip, Function.update_self] at hk
        cases h1 : ω₁ k <;> cases h2 : ω₂ k <;> simp_all
      · have hk := congr_fun h k
        simpa [flip, Function.update_of_ne hki] using hk
    · intro ω _
      refine ⟨flip ω, Finset.mem_univ _, ?_⟩
      ext k
      by_cases hki : k = i
      · subst hki; simp [flip]
      · simp [flip, hki]
    · intro _ _; rfl
  have hneg : (∑ ω : ι → Bool, (if (flip ω) i then (1 : ℝ) else -1) * g (flip ω)) =
      -(∑ ω : ι → Bool, (if ω i then (1 : ℝ) else -1) * g ω) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [hg ω]
    by_cases hω : ω i = true <;> simp [flip, hω]
  linarith

/-- Second moment of a linear Rademacher form: $\mathbb{E}[\langle v, \varepsilon\rangle^2] =
\|v\|_2^2$. -/
theorem integral_inner_rademacherEuclideanVec_sq {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪v, rademacherEuclideanVec ι ω⟫ ^ 2 ∂rademacherProductMeasure ι = ‖v‖ ^ 2 := by
  classical
  let s : (ι → Bool) → ι → ℝ := fun ω i ↦ if ω i then (1 : ℝ) else -1
  have hinner : ∀ ω, ⟪v, rademacherEuclideanVec ι ω⟫ = ∑ i, v i * s ω i := by
    intro ω
    simp [s, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, rademacherEuclideanVec_apply]
  rw [rademacherProductMeasure_eq_uniformBoolCubeMeasure,
    integral_uniformBoolCubeMeasure, smul_eq_mul]
  simp_rw [hinner, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hdiag : ∀ i : ι,
      (∑ ω : ι → Bool, ∑ j : ι, v i * s ω i * (v j * s ω j)) =
        (2 : ℝ) ^ Fintype.card ι * (v i * v i) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have hrew : ∀ ω : ι → Bool, v i * s ω i * (v i * s ω i) = v i * v i := by
        intro ω
        dsimp [s]
        cases hω : ω i <;> simp
      simp_rw [hrew, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · intro j _ hji
      have hrew : ∀ ω : ι → Bool, v i * s ω i * (v j * s ω j) =
          (v i * v j) * (s ω i * s ω j) := fun ω ↦ by ring
      simp_rw [hrew, ← Finset.mul_sum]
      have h0 := sum_bool_flip_mul_eq_zero i (fun ω ↦ s ω j) fun ω ↦ by
        simp [s, Function.update_of_ne hji]
      rw [h0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, ← Finset.mul_sum]
  have h2ne : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, ← sq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq]

/-- Fourth moment of a linear Rademacher form: $\mathbb{E}[\langle v, \varepsilon\rangle^4] \le
3 \|v\|_2^4$. -/
theorem integral_inner_rademacherEuclideanVec_pow_four_le {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪v, rademacherEuclideanVec ι ω⟫ ^ 4 ∂rademacherProductMeasure ι ≤ 3 * ‖v‖ ^ 4 := by
  classical
  let s : (ι → Bool) → ι → ℝ := fun ω i ↦ if ω i then (1 : ℝ) else -1
  have hinner : ∀ ω, ⟪v, rademacherEuclideanVec ι ω⟫ = ∑ i, v i * s ω i := by
    intro ω
    simp [s, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, rademacherEuclideanVec_apply]
  have hfour : ∀ ω, (∑ i, v i * s ω i) ^ 4 =
      ∑ i, ∑ j, ∑ k, ∑ l, (v i * v j * v k * v l) * (s ω i * s ω j * s ω k * s ω l) := by
    intro ω
    calc
      (∑ i, v i * s ω i) ^ 4
        = ((∑ i, v i * s ω i) * (∑ j, v j * s ω j)) *
            ((∑ k, v k * s ω k) * (∑ l, v l * s ω l)) := by ring
      _ = (∑ i, ∑ j, (v i * s ω i) * (v j * s ω j)) *
            (∑ k, ∑ l, (v k * s ω k) * (v l * s ω l)) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      _ = ∑ i, ∑ j, ∑ k, ∑ l, (v i * v j * v k * v l) * (s ω i * s ω j * s ω k * s ω l) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hsum_pair : ∀ (a b : ι),
      (∑ ω : ι → Bool, s ω a * s ω b) = if a = b then (2 : ℝ) ^ Fintype.card ι else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hsq : ∀ ω : ι → Bool, s ω a * s ω a = 1 := fun ω ↦ by
        dsimp [s]; cases hω : ω a <;> simp
      simp [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_bool]
    · simp only [hab, ↓reduceIte]
      exact sum_bool_flip_mul_eq_zero a (fun ω ↦ s ω b) fun ω ↦ by
        simp [s, Function.update_of_ne (Ne.symm hab)]
  have hprod_sum : ∀ i j k l : ι,
      (∑ ω : ι → Bool, s ω i * s ω j * s ω k * s ω l) =
        if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
          (2 : ℝ) ^ Fintype.card ι
        else 0 := by
    intro i j k l
    have hsq : ∀ (a : ι) (ω : ι → Bool), s ω a * s ω a = 1 := fun a ω ↦ by
      dsimp [s]; cases hω : ω a <;> simp
    by_cases hij : i = j
    · subst hij
      have hrew : ∀ ω : ι → Bool, s ω i * s ω i * s ω k * s ω l = s ω k * s ω l := fun ω ↦ by
        rw [mul_assoc (s ω i * s ω i), hsq i ω, one_mul]
      simp_rw [hrew]
      rw [hsum_pair k l]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp only [hkl, true_and, false_or, ↓reduceIte]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hkl
        · rfl
    · by_cases hik : i = k
      · subst hik
        have hrew : ∀ ω : ι → Bool, s ω i * s ω j * s ω i * s ω l = s ω j * s ω l := fun ω ↦ by
          calc
            s ω i * s ω j * s ω i * s ω l = (s ω i * s ω i) * (s ω j * s ω l) := by ring
            _ = s ω j * s ω l := by rw [hsq i ω, one_mul]
        simp_rw [hrew]
        rw [hsum_pair j l]
        by_cases hjl : j = l
        · subst hjl; simp
        · simp only [hjl, true_and, false_or, ↓reduceIte]
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hjl
          · rfl
      · by_cases hil : i = l
        · subst hil
          have hrew : ∀ ω : ι → Bool, s ω i * s ω j * s ω k * s ω i = s ω j * s ω k := fun ω ↦ by
            calc
              s ω i * s ω j * s ω k * s ω i = (s ω i * s ω i) * (s ω j * s ω k) := by ring
              _ = s ω j * s ω k := by rw [hsq i ω, one_mul]
          simp_rw [hrew]
          rw [hsum_pair j k]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp only [hjk, true_and, or_false, ↓reduceIte]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hjk
            · rfl
        · simp only [hij, hik, hil, false_and, or_self, ↓reduceIte]
          have hrew : ∀ ω : ι → Bool, s ω i * s ω j * s ω k * s ω l =
              s ω i * (s ω j * s ω k * s ω l) := fun ω ↦ by ring
          simp_rw [hrew]
          exact sum_bool_flip_mul_eq_zero i (fun ω ↦ s ω j * s ω k * s ω l) fun ω ↦ by
            simp [s, Function.update_of_ne (Ne.symm hij),
              Function.update_of_ne (Ne.symm hik), Function.update_of_ne (Ne.symm hil)]
  rw [rademacherProductMeasure_eq_uniformBoolCubeMeasure,
    integral_uniformBoolCubeMeasure, smul_eq_mul]
  simp_rw [hinner, hfour]
  have hcomm_all :
      (∑ ω : ι → Bool, ∑ i, ∑ j, ∑ k, ∑ l,
        (v i * v j * v k * v l) * (s ω i * s ω j * s ω k * s ω l)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (v i * v j * v k * v l) *
        (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
          (2 : ℝ) ^ Fintype.card ι
        else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, hprod_sum]
  rw [hcomm_all]
  have hterm_le : ∀ i j k l : ι,
      (v i * v j * v k * v l) *
          (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
            (2 : ℝ) ^ Fintype.card ι
          else 0) ≤
        ((2 : ℝ) ^ Fintype.card ι) *
          ((if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) +
            (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) +
            (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0)) := by
    intro i j k l
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by positivity
    have hnonneg_rhs : 0 ≤
        (if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) +
          (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) +
          (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0) := by
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity
    by_cases hcond : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · simp only [hcond, ↓reduceIte]
      have hsq : v i * v j * v k * v l ≤
          (if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) +
            (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) +
            (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0) := by
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [true_and, ↓reduceIte]
          have h1 : 0 ≤ (if i = k ∧ i = k then v i ^ 2 * v i ^ 2 else 0) := by
            split_ifs <;> positivity
          nlinarith [sq_nonneg (v i), sq_nonneg (v k)]
        · simp only [true_and, ↓reduceIte]
          have h1 : 0 ≤ (if i = j ∧ i = j then v i ^ 2 * v i ^ 2 else 0) := by
            split_ifs <;> positivity
          have h2 : 0 ≤ (if i = j ∧ j = i then v i ^ 2 * v j ^ 2 else 0) := by
            split_ifs <;> positivity
          nlinarith [sq_nonneg (v i), sq_nonneg (v j)]
        · simp only [true_and, ↓reduceIte]
          have h1 : 0 ≤ (if i = j ∧ j = i then v i ^ 2 * v j ^ 2 else 0) := by
            split_ifs <;> positivity
          nlinarith [sq_nonneg (v i), sq_nonneg (v j)]
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hsq h2pos)
    · simp only [hcond, ↓reduceIte, mul_zero]
      exact mul_nonneg h2pos hnonneg_rhs
  have h2ne : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  have hsum_bound :
      (∑ i, ∑ j, ∑ k, ∑ l, (v i * v j * v k * v l) *
        (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
          (2 : ℝ) ^ Fintype.card ι
        else 0)) ≤
      ((2 : ℝ) ^ Fintype.card ι) * (3 * (∑ i, v i ^ 2) ^ 2) := by
    calc
      ∑ i, ∑ j, ∑ k, ∑ l, (v i * v j * v k * v l) *
          (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
            (2 : ℝ) ^ Fintype.card ι
          else 0)
        ≤ ∑ i, ∑ j, ∑ k, ∑ l, ((2 : ℝ) ^ Fintype.card ι) *
            ((if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) +
              (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) +
              (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm_le i j k l
      _ = ((2 : ℝ) ^ Fintype.card ι) *
            ∑ i, ∑ j, ∑ k, ∑ l,
              ((if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) +
                (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) +
                (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0)) := by
          simp_rw [← Finset.mul_sum]
      _ = ((2 : ℝ) ^ Fintype.card ι) * (3 * (∑ i, v i ^ 2) ^ 2) := by
          congr 1
          simp_rw [Finset.sum_add_distrib]
          have hs1 : (∑ i, ∑ j, ∑ k, ∑ l, if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) =
              (∑ i, v i ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hlk; simp [Ne.symm hlk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            · intro j _ hji
              refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
              simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hs2 : (∑ i, ∑ j, ∑ k, ∑ l, if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) =
              (∑ i, v i ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro l _ hlj; simp [Ne.symm hlj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro k _ hki
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              simp [Ne.symm hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hs3 : (∑ i, ∑ j, ∑ k, ∑ l, if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0) =
              (∑ i, v i ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single i]
              · simp
              · intro l _ hli; simp [Ne.symm hli]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · intro k _ hkj
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              simp [Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hs1, hs2, hs3]
          ring
  calc
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ i, ∑ j, ∑ k, ∑ l, (v i * v j * v k * v l) *
          (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
            (2 : ℝ) ^ Fintype.card ι
          else 0)
      ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          (((2 : ℝ) ^ Fintype.card ι) * (3 * (∑ i, v i ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = 3 * (∑ i, v i ^ 2) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    _ = 3 * ‖v‖ ^ 4 := by
        rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]

/-- **Two-sided Paley–Zygmund anti-concentration for linear Rademacher forms**: for every finite
index type `ι`, every unit vector `v : EuclideanSpace ℝ ι`, and every `t ∈ [0, 1]`,
$$
  \mathbb{P}_{\varepsilon \sim \mathcal{U}(\{\pm 1\}^\iota)}\!\left(|\langle v, \varepsilon\rangle|
  \ge t\right) \ge \frac{(1 - t^2)^2}{3}.
$$ -/
theorem rademacherLinear_twoSided_antiConcentration {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t ^ 2) ^ 2 / 3 ≤ (rademacherProductMeasure ι).real
      {ω | t ≤ |⟪v, rademacherEuclideanVec ι ω⟫|} := by
  let μ := rademacherProductMeasure ι
  let S : (ι → Bool) → ℝ := fun ω ↦ ⟪v, rademacherEuclideanVec ι ω⟫
  let A : Set (ι → Bool) := {ω | t ≤ |S ω|}
  have hmeas_S : Measurable S := by
    have hcont : Continuous (fun ω : ι → Bool ↦ rademacherEuclideanVec ι ω) :=
      continuous_of_discreteTopology
    exact (continuous_const.inner hcont).measurable
  have hA_meas : MeasurableSet A :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp hmeas_S)
  have hint_all : ∀ f : (ι → Bool) → ℝ, Integrable f μ := by
    intro f
    dsimp [μ]
    rw [rademacherProductMeasure_eq_uniformBoolCubeMeasure]
    exact integrable_uniformBoolCubeMeasure f
  have hES2 : ∫ ω, S ω ^ 2 ∂μ = 1 := by
    rw [integral_inner_rademacherEuclideanVec_sq, hv, one_pow]
  have hES4 : ∫ ω, S ω ^ 4 ∂μ ≤ 3 := by
    simpa [hv] using integral_inner_rademacherEuclideanVec_pow_four_le v
  have hsplit : ∫ ω, S ω ^ 2 ∂μ =
      (∫ ω in A, S ω ^ 2 ∂μ) + ∫ ω in Aᶜ, S ω ^ 2 ∂μ :=
    (integral_add_compl hA_meas (hint_all _)).symm
  have hcompl_le : ∫ ω in Aᶜ, S ω ^ 2 ∂μ ≤ t ^ 2 := by
    have h1 : ∫ ω in Aᶜ, S ω ^ 2 ∂μ ≤ ∫ _ in Aᶜ, t ^ 2 ∂μ := by
      refine setIntegral_mono_on (hint_all _).integrableOn (hint_all _).integrableOn
        hA_meas.compl fun ω hω ↦ ?_
      simp only [A, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have hsq : |S ω| ^ 2 ≤ t ^ 2 := by nlinarith [abs_nonneg (S ω)]
      rwa [sq_abs] at hsq
    rw [setIntegral_const, smul_eq_mul] at h1
    have hle1 : μ.real Aᶜ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hA_int_ge : 1 - t ^ 2 ≤ ∫ ω in A, S ω ^ 2 ∂μ := by linarith
  have hc_nonneg : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hquad : 0 ≤ ∫ ω, (3 * A.indicator (fun _ ↦ (1 : ℝ)) ω - (1 - t ^ 2) * S ω ^ 2) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∀ ω, (3 * A.indicator (fun _ ↦ (1 : ℝ)) ω - (1 - t ^ 2) * S ω ^ 2) ^ 2 =
      9 * A.indicator (fun _ ↦ (1 : ℝ)) ω -
        6 * (1 - t ^ 2) * A.indicator (fun _ ↦ S ω ^ 2) ω + (1 - t ^ 2) ^ 2 * S ω ^ 4 := by
    intro ω
    by_cases hω : ω ∈ A <;> simp [hω] <;> ring
  simp_rw [hexpand] at hquad
  have hsub := integral_sub
    (hint_all fun ω ↦ 9 * A.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hint_all fun ω ↦ 6 * (1 - t ^ 2) * A.indicator (fun _ ↦ S ω ^ 2) ω)
  have hadd := integral_add
    (hint_all fun ω ↦ 9 * A.indicator (fun _ ↦ (1 : ℝ)) ω -
      6 * (1 - t ^ 2) * A.indicator (fun _ ↦ S ω ^ 2) ω)
    (hint_all fun ω ↦ (1 - t ^ 2) ^ 2 * S ω ^ 4)
  have hind2 : ∫ a : ι → Bool, A.indicator (fun _ ↦ S a ^ 2) a ∂μ = ∫ a in A, S a ^ 2 ∂μ :=
    integral_indicator hA_meas
  rw [hadd, hsub,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator hA_meas, hind2,
    setIntegral_const, smul_eq_mul, mul_one] at hquad
  have hmul_int : 6 * (1 - t ^ 2) ^ 2 ≤ 6 * (1 - t ^ 2) * ∫ a in A, S a ^ 2 ∂μ := by
    nlinarith
  have hmul_fourth : (1 - t ^ 2) ^ 2 * ∫ a, S a ^ 4 ∂μ ≤ 3 * (1 - t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (1 - t ^ 2)]
  linarith

/-- **One-sided Paley–Zygmund anti-concentration for linear Rademacher forms**: for every finite
index type `ι`, every unit vector `v : EuclideanSpace ℝ ι`, and every `t ∈ [0, 1]`,
$$
  \mathbb{P}_{\varepsilon \sim \mathcal{U}(\{\pm 1\}^\iota)}\!\left(\langle v, \varepsilon\rangle
  \ge t\right) \ge \frac{(1 - t^2)^2}{6}.
$$ -/
theorem rademacherLinear_oneSided_antiConcentration {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t ^ 2) ^ 2 / 6 ≤ (rademacherProductMeasure ι).real
      {ω | t ≤ ⟪v, rademacherEuclideanVec ι ω⟫} := by
  have h2 := rademacherLinear_twoSided_antiConcentration v hv t ht0 ht1
  have hsymm := rademacherLinear_oneSided_ge_half_twoSided v t
  linarith

/-- **Unconditional Paley–Zygmund anti-concentration at threshold `1 / 2`**: for every finite
index type `ι` and every unit vector `v : EuclideanSpace ℝ ι`,
$$
  \mathbb{P}_{\varepsilon \sim \mathcal{U}(\{\pm 1\}^\iota)}\!\left(\langle v, \varepsilon\rangle
  \ge \frac{1}{2}\right) \ge \frac{3}{32}.
$$ -/
theorem rademacherLinear_half_antiConcentration {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) :
    (3 / 32 : ℝ) ≤ (rademacherProductMeasure ι).real
      {ω | 1 / 2 ≤ ⟪v, rademacherEuclideanVec ι ω⟫} := by
  have h := rademacherLinear_oneSided_antiConcentration v hv (1 / 2) (by norm_num) (by norm_num)
  linarith

/-! ### 3. Extremal `Fin 6` evaluation -/

/-- Exact extremal probabilities on `Fin 6` for the normalized all-ones vector
$v = (1/\sqrt{6}, \dots, 1/\sqrt{6})$: $\|v\|_2 = 1$, the two-sided probability
$\mathbb{P}(|\langle v, \varepsilon\rangle| \ge 1)$ equals $7 / 32$, and the one-sided
probability $\mathbb{P}(\langle v, \varepsilon\rangle \ge 1)$ equals $7 / 64$. -/
theorem rademacherLinear_fin6_extremal :
    let v : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ 1 / Real.sqrt 6
    ‖v‖ = 1 ∧
      (rademacherProductMeasure (Fin 6)).real
        {ω | 1 ≤ |⟪v, rademacherEuclideanVec (Fin 6) ω⟫|} = 7 / 32 ∧
      (rademacherProductMeasure (Fin 6)).real
        {ω | 1 ≤ ⟪v, rademacherEuclideanVec (Fin 6) ω⟫} = 7 / 64 := by
  intro v
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
    nlinarith [norm_nonneg v]
  have hinner : ∀ ω : Fin 6 → Bool,
      ⟪v, rademacherEuclideanVec (Fin 6) ω⟫ =
        (∑ i : Fin 6, if ω i then (1 : ℝ) else -1) / Real.sqrt 6 := by
    intro ω
    simp only [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      rademacherEuclideanVec_apply, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hge_iff : ∀ ω : Fin 6 → Bool,
      (1 ≤ ⟪v, rademacherEuclideanVec (Fin 6) ω⟫) ↔
        (3 ≤ ∑ i : Fin 6, if ω i then (1 : ℤ) else -1) := by
    intro ω
    rw [hinner, one_le_div hs6_pos]
    have hcast : (∑ i : Fin 6, if ω i then (1 : ℝ) else -1) =
        ((∑ i : Fin 6, if ω i then (1 : ℤ) else -1 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases ω i <;> simp
    rw [hcast]
    constructor
    · intro h
      have hsq : (6 : ℝ) ≤ ((∑ i : Fin 6, if ω i then (1 : ℤ) else -1 : ℤ) : ℝ) ^ 2 := by
        have h1 : Real.sqrt 6 ^ 2 ≤ ((∑ i : Fin 6, if ω i then (1 : ℤ) else -1 : ℤ) : ℝ) ^ 2 := by
          nlinarith
        rwa [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)] at h1
      have hsq_int : (6 : ℤ) ≤ (∑ i : Fin 6, if ω i then (1 : ℤ) else -1) ^ 2 := by
        exact_mod_cast hsq
      have hpos : (0 : ℝ) < ((∑ i : Fin 6, if ω i then (1 : ℤ) else -1 : ℤ) : ℝ) :=
        lt_of_lt_of_le hs6_pos h
      have hpos_int : (0 : ℤ) < ∑ i : Fin 6, if ω i then (1 : ℤ) else -1 := by
        exact_mod_cast hpos
      nlinarith
    · intro h3
      have h3r : (3 : ℝ) ≤ ((∑ i : Fin 6, if ω i then (1 : ℤ) else -1 : ℤ) : ℝ) := by
        exact_mod_cast h3
      have hsqrt_lt : Real.sqrt 6 < 3 := by
        have h1 : Real.sqrt 6 ^ 2 < (3 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
          norm_num
        nlinarith
      linarith
  have habs_iff : ∀ ω : Fin 6 → Bool,
      (1 ≤ |⟪v, rademacherEuclideanVec (Fin 6) ω⟫|) ↔
        (3 ≤ |∑ i : Fin 6, if ω i then (1 : ℤ) else -1|) := by
    intro ω
    rw [hinner, abs_div, abs_of_pos hs6_pos, one_le_div hs6_pos]
    have hcast : |∑ i : Fin 6, if ω i then (1 : ℝ) else -1| =
        ((|∑ i : Fin 6, if ω i then (1 : ℤ) else -1| : ℤ) : ℝ) := by
      have hsum : (∑ i : Fin 6, if ω i then (1 : ℝ) else -1) =
          ((∑ i : Fin 6, if ω i then (1 : ℤ) else -1 : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases ω i <;> simp
      rw [hsum, Int.cast_abs]
    rw [hcast]
    constructor
    · intro h
      have hsq : (6 : ℝ) ≤ ((|∑ i : Fin 6, if ω i then (1 : ℤ) else -1| : ℤ) : ℝ) ^ 2 := by
        have h1 : Real.sqrt 6 ^ 2 ≤
            ((|∑ i : Fin 6, if ω i then (1 : ℤ) else -1| : ℤ) : ℝ) ^ 2 := by
          nlinarith
        rwa [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)] at h1
      have hsq_int : (6 : ℤ) ≤ |∑ i : Fin 6, if ω i then (1 : ℤ) else -1| ^ 2 := by
        exact_mod_cast hsq
      nlinarith [abs_nonneg (∑ i : Fin 6, if ω i then (1 : ℤ) else -1)]
    · intro h3
      have h3r : (3 : ℝ) ≤ ((|∑ i : Fin 6, if ω i then (1 : ℤ) else -1| : ℤ) : ℝ) := by
        exact_mod_cast h3
      have hsqrt_lt : Real.sqrt 6 < 3 := by
        have h1 : Real.sqrt 6 ^ 2 < (3 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
          norm_num
        nlinarith
      linarith
  have hcount1 : (Finset.univ.filter fun ω : Fin 6 → Bool ↦
      3 ≤ ∑ i : Fin 6, if ω i then (1 : ℤ) else -1).card = 7 := by decide
  have hcount2 : (Finset.univ.filter fun ω : Fin 6 → Bool ↦
      3 ≤ |∑ i : Fin 6, if ω i then (1 : ℤ) else -1|).card = 14 := by decide
  refine ⟨hnorm, ?_, ?_⟩
  · have hset : {ω : Fin 6 → Bool | 1 ≤ |⟪v, rademacherEuclideanVec (Fin 6) ω⟫|} =
        ((Finset.univ.filter fun ω : Fin 6 → Bool ↦
          3 ≤ |∑ i : Fin 6, if ω i then (1 : ℤ) else -1|) : Set (Fin 6 → Bool)) := by
      ext ω; simp [habs_iff]
    rw [hset, rademacherProductMeasure_eq_uniformBoolCubeMeasure,
      uniformBoolCubeMeasure_real_finset, hcount2]
    norm_num
  · have hset : {ω : Fin 6 → Bool | 1 ≤ ⟪v, rademacherEuclideanVec (Fin 6) ω⟫} =
        ((Finset.univ.filter fun ω : Fin 6 → Bool ↦
          3 ≤ ∑ i : Fin 6, if ω i then (1 : ℤ) else -1) : Set (Fin 6 → Bool)) := by
      ext ω; simp [hge_iff]
    rw [hset, rademacherProductMeasure_eq_uniformBoolCubeMeasure,
      uniformBoolCubeMeasure_real_finset, hcount1]
    norm_num

end PaperLib.ProbabilityTheory
