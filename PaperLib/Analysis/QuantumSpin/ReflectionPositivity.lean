/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.MatrixReflectionPositivity
public import PaperLib.Analysis.QuantumSpin.TorusLattice
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Reflection-Positive Periodic Lattice Kernels

Reflection-positive periodic interaction kernels on `d`-dimensional discrete tori:

* `QuantumSpin.IsReflectionPositiveKernel`: even, flip-invariant, summable interaction admitting
  bounded finite-measure integral representations on every even torus `2 * m`.
* `QuantumSpin.IsReflectionPositiveKernel.of_integrable_sq`: constructor from `L²(μ)` witnesses.
* `QuantumSpin.IsReflectionPositiveKernel.zero`, `.smul_nonneg`, `.add`, `.finset_sum`:
  convex cone and finite-sum closure.
* `QuantumSpin.nnKernel`, `QuantumSpin.isReflectionPositiveKernel_nn`: nearest-neighbour kernel.
* `QuantumSpin.yukawaKernel`, `QuantumSpin.isReflectionPositiveKernel_yukawa`: Yukawa kernel.
* `QuantumSpin.l1PowerKernel`, `QuantumSpin.isReflectionPositiveKernel_l1Power`: $\ell^1$ power-law.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace QuantumSpin

private lemma integrable_sum_over {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_prod_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (s : Set ℝ) (hf : ∀ j ∈ S, ContinuousOn (f j) s) :
    ContinuousOn (fun b ↦ ∏ j ∈ S, f j b) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_mul_of_le_one {I X : Type*} [MeasurableSpace I] {μ : Measure I}
    [IsFiniteMeasure μ] (φ : I → X → ℝ) (hmeas : ∀ x, Measurable (fun i ↦ φ i x))
    (hbd : ∀ i x, |φ i x| ≤ 1) (x y : X) :
    Integrable (fun i ↦ φ i x * φ i y) μ :=
  Integrable.of_bound ((hmeas x).mul (hmeas y)).aestronglyMeasurable 1
    (Eventually.of_forall fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hbd i x) (hbd i y) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))

private lemma sum_natAbs_update_neg (d : ℕ) (dir : Fin d) (z : Fin d → ℤ) :
    (∑ j : Fin d, (Function.update z dir (-z dir) j).natAbs) =
      ∑ j : Fin d, (z j).natAbs := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ dir),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (z j).natAbs) (Finset.mem_univ dir)]
  simp only [Function.update_self, Int.natAbs_neg]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma prod_le_pow_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ) {C : ℝ}
    (h0 : ∀ j ∈ S, 0 ≤ f j) (hC : ∀ j ∈ S, f j ≤ C) : (∏ j ∈ S, f j) ≤ C ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hC a (Finset.mem_insert_self a S))
      (ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hC j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
      ((h0 a (Finset.mem_insert_self a S)).trans (hC a (Finset.mem_insert_self a S)))

/-- Reflection positivity for periodic lattice kernels on even discrete tori `2 * m`. -/
structure IsReflectionPositiveKernel (d ℓ : ℕ) (J : (Fin d → ℤ) → ℝ) : Prop where
  even : ∀ z, J (-z) = J z
  flip_invariant : ∀ dir z, J (Function.update z dir (-z dir)) = J z
  summable : Summable J
  exists_integral_rep :
    ∀ (m : ℕ), ℓ = 2 * m → 0 < m → ∀ (dir : Fin d) (cut : Fin m),
      ∃ (I : Type) (_ : MeasurableSpace I) (μ : Measure I) (_ : IsFiniteMeasure μ)
        (φ : I → TorusHalf d m dir cut → ℝ),
        (∀ x, Measurable (fun i ↦ φ i x)) ∧
        (∀ i x, |φ i x| ≤ 1) ∧
        (∀ x y, periodicCoupling d (2 * m) J (x.1 - torusReflect dir cut y.1) =
          ∫ i, φ i x * φ i y ∂μ)

/-- Constructor for `IsReflectionPositiveKernel` from an `L²(μ)`-integrable family `φ`. -/
theorem IsReflectionPositiveKernel.of_integrable_sq {d ℓ : ℕ} {J : (Fin d → ℤ) → ℝ}
    (heven : ∀ z, J (-z) = J z)
    (hflip : ∀ dir z, J (Function.update z dir (-z dir)) = J z)
    (hsumm : Summable J)
    (hrep : ∀ (m : ℕ), ℓ = 2 * m → 0 < m → ∀ (dir : Fin d) (cut : Fin m),
      ∃ (I : Type) (_ : MeasurableSpace I) (μ : Measure I) (_ : IsFiniteMeasure μ)
        (φ : I → TorusHalf d m dir cut → ℝ),
        (∀ x, Measurable (fun i ↦ φ i x)) ∧
        (∀ x, Integrable (fun i ↦ φ i x ^ 2) μ) ∧
        (∀ x y, periodicCoupling d (2 * m) J (x.1 - torusReflect dir cut y.1) =
          ∫ i, φ i x * φ i y ∂μ)) :
    IsReflectionPositiveKernel d ℓ J := by
  refine ⟨heven, hflip, hsumm, fun m hℓ hm dir cut ↦ ?_⟩
  obtain ⟨I, _, μ, _, φ, hmeas, hsq, heq⟩ := hrep m hℓ hm dir cut
  let w : I → ℝ := fun i ↦ 1 + ∑ x : TorusHalf d m dir cut, φ i x ^ 2
  have hw_ge : ∀ i, 1 ≤ w i := fun i ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hw_meas : Measurable w :=
    measurable_const.add (Finset.measurable_sum _ fun x _ ↦ (hmeas x).pow_const 2)
  have hw_int : Integrable w μ :=
    (integrable_const 1).add (integrable_sum_over _ fun x _ ↦ hsq x)
  let μ' : Measure I := μ.withDensity (fun i ↦ ENNReal.ofReal (w i))
  have hfin' : IsFiniteMeasure μ' := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hw_int.lintegral_lt_top⟩
  let φ' : I → TorusHalf d m dir cut → ℝ := fun i x ↦ φ i x / Real.sqrt (w i)
  have hbd : ∀ i (z : TorusHalf d m dir cut), |φ' i z| ≤ 1 := fun i z ↦ by
    have hle_w : φ i z ^ 2 ≤ w i := le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun u _ ↦ sq_nonneg (φ i u)) (Finset.mem_univ z))
    have hsqrt_pos : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (by linarith [hw_ge i])
    rw [abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_one hsqrt_pos).mpr (Real.abs_le_sqrt hle_w)
  refine ⟨I, inferInstance, μ', hfin', φ',
    fun x ↦ (hmeas x).div hw_meas.sqrt, hbd, fun x y ↦ ?_⟩
  rw [heq x y]
  have hwd : (∫ i : I, φ' i x * φ' i y ∂μ') =
      ∫ i : I, (ENNReal.ofReal (w i)).toReal • (φ' i x * φ' i y) ∂μ :=
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hw_meas)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun i ↦ φ' i x * φ' i y)
  rw [hwd]
  refine integral_congr_ae (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  have hw_pos : 0 < w i := by linarith [hw_ge i]
  rw [ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul]
  dsimp only [φ']
  field_simp
  rw [Real.sq_sqrt hw_pos.le]

/-- The identically zero interaction kernel is reflection positive. -/
theorem IsReflectionPositiveKernel.zero (d ℓ : ℕ) : IsReflectionPositiveKernel d ℓ 0 := by
  refine ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, summable_zero, fun m _ _ dir cut ↦ ?_⟩
  let : MeasurableSpace Empty := ⊤
  refine ⟨Empty, inferInstance, 0, ⟨by simp⟩, Empty.elim,
    fun _ _ _ ↦ trivial, fun i ↦ Empty.elim i, fun x y ↦ ?_⟩
  simp [periodicCoupling_def]

/-- Scaling a reflection-positive kernel by `0 ≤ a` preserves reflection positivity. -/
theorem IsReflectionPositiveKernel.smul_nonneg {d ℓ : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {J : (Fin d → ℤ) → ℝ} (hJ : IsReflectionPositiveKernel d ℓ J) :
    IsReflectionPositiveKernel d ℓ (a • J) := by
  refine ⟨fun z ↦ by simp [hJ.even z], fun dir z ↦ by simp [hJ.flip_invariant dir z],
    hJ.summable.const_smul a, fun m hℓ hm dir cut ↦ ?_⟩
  obtain ⟨I, _, μ, _, φ, hmeas, hbd, heq⟩ := hJ.exists_integral_rep m hℓ hm dir cut
  have hfin : IsFiniteMeasure (ENNReal.ofReal a • μ) := ⟨by simp [ENNReal.mul_lt_top]⟩
  refine ⟨I, inferInstance, ENNReal.ofReal a • μ, hfin, φ, hmeas, hbd, fun x y ↦ ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha, ← heq x y]
  simp [periodicCoupling_def, tsum_mul_left]

/-- The sum of two reflection-positive kernels is reflection positive. -/
theorem IsReflectionPositiveKernel.add {d ℓ : ℕ} {J₁ J₂ : (Fin d → ℤ) → ℝ}
    (hJ₁ : IsReflectionPositiveKernel d ℓ J₁) (hJ₂ : IsReflectionPositiveKernel d ℓ J₂) :
    IsReflectionPositiveKernel d ℓ (J₁ + J₂) := by
  refine ⟨fun z ↦ by simp [hJ₁.even z, hJ₂.even z],
    fun dir z ↦ by simp [hJ₁.flip_invariant dir z, hJ₂.flip_invariant dir z],
    hJ₁.summable.add hJ₂.summable, fun m hℓ hm dir cut ↦ ?_⟩
  obtain ⟨I₁, _, μ₁, _, φ₁, hmeas₁, hbd₁, heq₁⟩ := hJ₁.exists_integral_rep m hℓ hm dir cut
  obtain ⟨I₂, _, μ₂, _, φ₂, hmeas₂, hbd₂, heq₂⟩ := hJ₂.exists_integral_rep m hℓ hm dir cut
  let μ : Measure (I₁ ⊕ I₂) := μ₁.map Sum.inl + μ₂.map Sum.inr
  let φ : I₁ ⊕ I₂ → TorusHalf d m dir cut → ℝ := Sum.elim φ₁ φ₂
  have hmeas_φ : ∀ x, Measurable (fun i ↦ φ i x) := fun x ↦ (hmeas₁ x).sumElim (hmeas₂ x)
  refine ⟨I₁ ⊕ I₂, inferInstance, μ, inferInstance, φ, hmeas_φ,
    fun i x ↦ by rcases i with i₁ | i₂ <;> simp [φ, hbd₁, hbd₂], fun x y ↦ ?_⟩
  have hprod_meas : Measurable (fun i ↦ φ i x * φ i y) := (hmeas_φ x).mul (hmeas_φ y)
  have hmap₁ : Integrable (fun i ↦ φ i x * φ i y) (μ₁.map Sum.inl) :=
    (integrable_map_measure hprod_meas.aestronglyMeasurable measurable_inl.aemeasurable).2
      (integrable_mul_of_le_one φ₁ hmeas₁ hbd₁ x y)
  have hmap₂ : Integrable (fun i ↦ φ i x * φ i y) (μ₂.map Sum.inr) :=
    (integrable_map_measure hprod_meas.aestronglyMeasurable measurable_inr.aemeasurable).2
      (integrable_mul_of_le_one φ₂ hmeas₂ hbd₂ x y)
  rw [integral_add_measure hmap₁ hmap₂, integral_map measurable_inl.aemeasurable hmap₁.1,
    integral_map measurable_inr.aemeasurable hmap₂.1, periodicCoupling_def]
  simp only [φ, Sum.elim_inl, Sum.elim_inr]
  rw [← (periodicCoupling_def d (2 * m) J₁ (x.1 - torusReflect dir cut y.1)).symm.trans (heq₁ x y),
    ← (periodicCoupling_def d (2 * m) J₂ (x.1 - torusReflect dir cut y.1)).symm.trans (heq₂ x y)]
  exact (summable_periodicCoupling_of_summable (by omega : 0 < 2 * m) hJ₁.summable _).tsum_add
    (summable_periodicCoupling_of_summable (by omega : 0 < 2 * m) hJ₂.summable _)

/-- A nonnegative finite linear combination of reflection-positive kernels is reflection
positive. -/
theorem IsReflectionPositiveKernel.finset_sum {d ℓ : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (J : ι → (Fin d → ℤ) → ℝ)
    (hJ : ∀ i ∈ s, IsReflectionPositiveKernel d ℓ (J i)) :
    IsReflectionPositiveKernel d ℓ (∑ i ∈ s, w i • J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsReflectionPositiveKernel.zero d ℓ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hJ a (Finset.mem_insert_self a s)).smul_nonneg (hw a (Finset.mem_insert_self a s))
      |>.add (ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)))

/-- Nearest-neighbour lattice interaction kernel on `ℤ^d` with coupling strength `c`. -/
def nnKernel (d : ℕ) (c : ℝ) (z : Fin d → ℤ) : ℝ :=
  if (∑ j : Fin d, (z j).natAbs) = 1 then c else 0

@[simp]
theorem nnKernel_apply (d : ℕ) (c : ℝ) (z : Fin d → ℤ) :
    nnKernel d c z = if (∑ j : Fin d, (z j).natAbs) = 1 then c else 0 :=
  rfl

private lemma summable_nnKernel (d : ℕ) (c : ℝ) : Summable (nnKernel d c) := by
  refine summable_of_ne_finset_zero
    (s := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) 1) fun z hz ↦ ?_
  have hex : ∃ j : Fin d, ¬ (-1 ≤ z j ∧ z j ≤ 1) := by
    by_contra h
    push Not at h
    exact hz (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (h j))
  obtain ⟨j₀, hj₀⟩ := hex
  have h2 : 2 ≤ (z j₀).natAbs := by omega
  have hsum : 2 ≤ ∑ j : Fin d, (z j).natAbs :=
    h2.trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (z j).natAbs) (Finset.mem_univ j₀))
  have hne1 : (∑ j : Fin d, (z j).natAbs) ≠ 1 := by omega
  simp [nnKernel, hne1]

/-- Nearest-neighbour interaction `nnKernel d c` is reflection positive for `0 ≤ c`. -/
theorem isReflectionPositiveKernel_nn {d ℓ : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsReflectionPositiveKernel d ℓ (nnKernel d c) := by
  refine ⟨fun z ↦ by simp [nnKernel],
    fun dir z ↦ by simp [nnKernel, sum_natAbs_update_neg d dir z], summable_nnKernel d c,
    fun m hℓ hm dir cut ↦ ?_⟩
  · let P := { j : Fin d // j ≠ dir } → Fin (2 * m)
    let I := P × Bool
    let : MeasurableSpace I := ⊤
    let μ : Measure I := ∑ i : I, ENNReal.ofReal c • Measure.dirac i
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_finset_sum_dirac Finset.univ _
    let φ : I → TorusHalf d m dir cut → ℝ := fun (p, b) x ↦
      if (if b then torusHalfCoord dir cut x.1 = 0 else torusHalfCoord dir cut x.1 = m - 1) ∧
          (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = p j) then 1 else 0
    refine ⟨I, inferInstance, μ, hfin, φ, fun _ _ _ ↦ trivial,
      fun ⟨p, b⟩ x ↦ by dsimp only [φ]; split_ifs <;> norm_num, fun x y ↦ ?_⟩
    rw [(finset_sum_dirac_measure_integral Finset.univ (fun _ : I ↦ c)
      (fun _ _ ↦ hc) (fun i ↦ φ i x * φ i y)).2, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, Finset.sum_add_distrib, smul_eq_mul, ← Finset.mul_sum, ← mul_add]
    have hP_sum : ∀ (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂],
        (∑ p : P, (if P₁ ∧ (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = p j) then (1 : ℝ) else 0) *
          (if P₂ ∧ (∀ j : { j : Fin d // j ≠ dir }, y.1 j.1 = p j) then (1 : ℝ) else 0)) =
        if P₁ ∧ P₂ ∧ (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = y.1 j.1) then 1 else 0 := by
      intro P₁ P₂ _ _
      let p₀ : P := fun j ↦ x.1 j.1
      have hsingle : ∀ p : P,
          (if P₁ ∧ (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = p j) then (1 : ℝ) else 0) *
            (if P₂ ∧ (∀ j : { j : Fin d // j ≠ dir }, y.1 j.1 = p j) then (1 : ℝ) else 0) =
          if p = p₀ then
            (if P₁ ∧ P₂ ∧ (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = y.1 j.1) then 1 else 0)
          else 0 := fun p ↦ by
        by_cases hp : p = p₀
        · subst hp
          by_cases h1 : P₁ <;> by_cases h2 : P₂ <;>
            by_cases hxy : ∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = y.1 j.1 <;>
            simp [p₀, h1, h2, hxy, eq_comm]
        · have hne : ¬ (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = p j) :=
            fun h ↦ hp (funext fun j ↦ (h j).symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto)), zero_mul,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp_rw [hsingle]; rw [Finset.sum_ite_eq' Finset.univ p₀]; simp
    have hR_eq : c * ((∑ p : P, φ (p, true) x * φ (p, true) y) +
        (∑ p : P, φ (p, false) x * φ (p, false) y)) =
        (if (torusHalfCoord dir cut x.1 = 0 ∧ torusHalfCoord dir cut y.1 = 0) ∧
            (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = y.1 j.1) then c else 0) +
        (if (torusHalfCoord dir cut x.1 = m - 1 ∧ torusHalfCoord dir cut y.1 = m - 1) ∧
            (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = y.1 j.1) then c else 0) := by
      dsimp only [φ]; simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [hP_sum, hP_sum]; simp only [and_assoc]; split_ifs <;> ring
    rw [hR_eq]
    let w : (Fin d → ℤ) → Fin d → ℤ := fun z j ↦
      (((x.1 - torusReflect dir cut y.1) j : Fin (2 * m)) : ℤ) + ((2 * m : ℕ) : ℤ) * z j
    let zPlus : Fin d → ℤ := fun _ ↦ 0
    let zMinus : Fin d → ℤ := Function.update (fun _ ↦ 0 : Fin d → ℤ) dir (-1)
    have hz_ne : zPlus ≠ zMinus := fun h ↦ by
      have := congr_fun h dir; simp [zPlus, zMinus] at this
    have hdir_val : (((x.1 - torusReflect dir cut y.1) dir : Fin (2 * m)) : ℤ) =
        (torusHalfCoord dir cut x.1 : ℤ) + (torusHalfCoord dir cut y.1 : ℤ) + 1 := by
      exact_mod_cast sub_torusReflect_dir_val dir cut x y
    have hux : (torusHalfCoord dir cut x.1 : ℤ) < (m : ℤ) := by
      exact_mod_cast torusHalf_lt dir cut x
    have huy : (torusHalfCoord dir cut y.1 : ℤ) < (m : ℤ) := by
      exact_mod_cast torusHalf_lt dir cut y
    have hdir_pos : ∀ z : Fin d → ℤ, 1 ≤ (w z dir).natAbs := fun z ↦ by
      have hw_eq : w z dir =
          (torusHalfCoord dir cut x.1 : ℤ) + (torusHalfCoord dir cut y.1 : ℤ) + 1 +
            2 * (m : ℤ) * z dir := by
        dsimp only [w]; rw [hdir_val]; push_cast; ring
      rcases le_or_gt 0 (z dir) with hz | hz
      · have hmul : 0 ≤ 2 * (m : ℤ) * z dir := mul_nonneg (by positivity) hz
        omega
      · have hmul : 2 * (m : ℤ) * z dir ≤ -2 * (m : ℤ) := by nlinarith
        omega
    have hzero_out : ∀ z ∉ ({zPlus, zMinus} : Finset (Fin d → ℤ)),
        nnKernel d c (w z) = 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      obtain ⟨hzp, hzm⟩ := hz
      have hd1 := hdir_pos z
      rw [nnKernel_apply, ite_eq_right_iff]
      intro hsum1
      by_cases hj_other : ∃ j : Fin d, j ≠ dir ∧ z j ≠ 0
      · obtain ⟨j, hj_ne, hzj⟩ := hj_other
        have hj_pos : 1 ≤ (w z j).natAbs := by
          have hlt : (((x.1 - torusReflect dir cut y.1) j : Fin (2 * m)) : ℤ) < 2 * (m : ℤ) := by
            exact_mod_cast ((x.1 - torusReflect dir cut y.1) j).isLt
          have hw_eq : w z j =
              (((x.1 - torusReflect dir cut y.1) j : Fin (2 * m)) : ℤ) + 2 * (m : ℤ) * z j := by
            dsimp only [w]; push_cast; ring
          rcases lt_trichotomy (z j) 0 with hneg | h0 | hpos
          · have hmul : 2 * (m : ℤ) * z j ≤ -2 * (m : ℤ) := by nlinarith
            omega
          · exact absurd h0 hzj
          · have hmul : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * z j := by nlinarith
            omega
        rw [← Finset.add_sum_erase Finset.univ (fun j' ↦ (w z j').natAbs)
          (Finset.mem_univ dir)] at hsum1
        have hle := Finset.single_le_sum (fun j' _ ↦ Nat.zero_le (w z j').natAbs)
          (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)
        omega
      · push Not at hj_other
        have hzdir_ne0 : z dir ≠ 0 :=
          fun h0 ↦ hzp (funext fun j ↦ if hj : j = dir then hj ▸ h0 else hj_other j hj)
        have hzdir_nem1 : z dir ≠ -1 := fun hm1 ↦ hzm (funext fun j ↦ by
          by_cases hj : j = dir <;> simp [zMinus, hj, hm1, hj_other j])
        have hw_eq : w z dir =
            (torusHalfCoord dir cut x.1 : ℤ) + (torusHalfCoord dir cut y.1 : ℤ) + 1 +
              2 * (m : ℤ) * z dir := by
          dsimp only [w]; rw [hdir_val]; push_cast; ring
        have hdir_ge2 : 2 ≤ (w z dir).natAbs := by
          rcases lt_or_gt_of_ne hzdir_ne0 with hneg | hpos
          · have hle_m2 : z dir ≤ -2 := by omega
            have hmul : 2 * (m : ℤ) * z dir ≤ -4 * (m : ℤ) := by nlinarith
            omega
          · have hmul : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * z dir := by nlinarith
            omega
        have hle := Finset.single_le_sum (fun j' _ ↦ Nat.zero_le (w z j').natAbs)
          (Finset.mem_univ dir)
        omega
    rw [periodicCoupling_def]
    change (∑' z : Fin d → ℤ, nnKernel d c (w z)) = _
    rw [tsum_eq_sum hzero_out, Finset.sum_pair hz_ne]
    have hsub_card : ∀ z : Fin d → ℤ,
        ((∑ j : Fin d, (w z j).natAbs) = 1) ↔
          ((w z dir).natAbs = 1 ∧ ∀ j : { j : Fin d // j ≠ dir }, w z j.1 = 0) := by
      intro z
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (w z j).natAbs) (Finset.mem_univ dir)]
      have hd1 := hdir_pos z
      refine ⟨fun h1 ↦ ⟨by omega, fun j ↦ Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp
        (by omega : ∑ j ∈ Finset.univ.erase dir, (w z j).natAbs = 0) j.1
        (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩))⟩, fun ⟨hd1, hrest⟩ ↦ ?_⟩
      have h0 : ∑ j ∈ Finset.univ.erase dir, (w z j).natAbs = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hrest ⟨j, (Finset.mem_erase.mp hj).1⟩, Int.natAbs_zero]
      omega
    have hxy_iff : ∀ j : { j : Fin d // j ≠ dir },
        (((x.1 - torusReflect dir cut y.1) j.1 : Fin (2 * m)) : ℤ) = 0 ↔ x.1 j.1 = y.1 j.1 := by
      intro j
      have hj_eq : (x.1 - torusReflect dir cut y.1) j.1 = x.1 j.1 - y.1 j.1 := by
        simp [Pi.sub_apply, torusReflect_apply_ne dir cut y.1 j.2]
      rw [hj_eq]
      let : NeZero (2 * m) := ⟨by omega⟩
      rw [Int.natCast_eq_zero, Fin.val_eq_zero_iff, sub_eq_zero]
    have hp_cond : ((∑ j : Fin d, (w zPlus j).natAbs) = 1) ↔
        ((torusHalfCoord dir cut x.1 = 0 ∧ torusHalfCoord dir cut y.1 = 0) ∧
          (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = y.1 j.1)) := by
      rw [hsub_card]
      exact and_congr (by dsimp only [w, zPlus]; rw [hdir_val]; omega)
        (forall_congr' fun j ↦ by dsimp only [w, zPlus]; simpa using hxy_iff j)
    have hm_cond : ((∑ j : Fin d, (w zMinus j).natAbs) = 1) ↔
        ((torusHalfCoord dir cut x.1 = m - 1 ∧ torusHalfCoord dir cut y.1 = m - 1) ∧
          (∀ j : { j : Fin d // j ≠ dir }, x.1 j.1 = y.1 j.1)) := by
      rw [hsub_card]
      exact and_congr (by
          dsimp only [w, zMinus]; rw [hdir_val, Function.update_self]; push_cast; omega)
        (forall_congr' fun j ↦ by
          dsimp only [w, zMinus]; rw [Function.update_of_ne j.2]; simpa using hxy_iff j)
    simp only [nnKernel_apply, hp_cond, hm_cond]

/-- Yukawa lattice interaction kernel `a * exp (-b * ‖z‖₁)` on `ℤ^d`. -/
def yukawaKernel (d : ℕ) (a b : ℝ) (z : Fin d → ℤ) : ℝ :=
  a * Real.exp (-b * ∑ j : Fin d, ((z j).natAbs : ℝ))

@[simp]
theorem yukawaKernel_apply (d : ℕ) (a b : ℝ) (z : Fin d → ℤ) :
    yukawaKernel d a b z = a * Real.exp (-b * ∑ j : Fin d, ((z j).natAbs : ℝ)) :=
  rfl

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Nat.cast (fun n ↦ -((n + 1 : ℕ) : ℤ))
  invFun k := if 0 ≤ k then Sum.inl k.toNat else Sum.inr (k.natAbs - 1)
  left_inv x := by
    rcases x with n | n
    · simp
    · have hneg : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)) := by omega
      simp only [Sum.elim_inr, hneg, ite_false, Int.natAbs_neg, Int.natAbs_natCast,
        Nat.add_sub_cancel]
  right_inv k := by
    by_cases hk : 0 ≤ k
    · simp [hk]
    · simp only [hk, ite_false, Sum.elim_inr]; omega

private lemma summable_exp_neg_mul_natAbs_int {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℤ ↦ Real.exp (-b * ((k.natAbs : ℕ) : ℝ))) := by
  have hgeo : Summable (fun n : ℕ ↦ (Real.exp (-b)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb))
  have h1 : Summable (fun n : ℕ ↦ Real.exp (-b * (n : ℝ))) :=
    hgeo.congr fun n ↦ by simp [← Real.exp_nat_mul, mul_comm]
  have h2 : Summable (fun n : ℕ ↦ Real.exp (-b * (((-((n + 1 : ℕ) : ℤ)).natAbs : ℕ) : ℝ))) :=
    (hgeo.mul_left (Real.exp (-b))).congr fun n ↦ by
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  let g : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n : ℕ ↦ Real.exp (-b * (n : ℝ)))
    (fun n : ℕ ↦ Real.exp (-b * (((-((n + 1 : ℕ) : ℤ)).natAbs : ℕ) : ℝ)))
  have hsum : Summable g := Summable.sum (f := g) h1 h2
  exact (natSumNatEquivInt.summable_iff).1
    (hsum.congr fun x ↦ by rcases x with n | n <;> rfl)

private lemma tsum_fin_prod {d : ℕ} (f : Fin d → ℤ → ℝ)
    (hf0 : ∀ j k, 0 ≤ f j k) (hf : ∀ j, Summable (f j)) :
    Summable (fun z : Fin d → ℤ ↦ ∏ j : Fin d, f j (z j)) ∧
      ∑' z : Fin d → ℤ, (∏ j : Fin d, f j (z j)) = ∏ j : Fin d, ∑' k : ℤ, f j k := by
  induction d with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ d ih =>
    obtain ⟨ih_summ, ih_eq⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf0 j.succ) (fun j ↦ hf j.succ)
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cases p.1 p.2
        invFun := fun z ↦ (z 0, fun j ↦ z j.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun z ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl }
    have hprod : ((fun z : Fin (d + 1) → ℤ ↦ ∏ j : Fin (d + 1), f j (z j)) ∘ e) =
        fun p : ℤ × (Fin d → ℤ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      ext ⟨k, z'⟩
      exact Fin.prod_univ_succ (fun j : Fin (d + 1) ↦ f j (Fin.cases k z' j))
    have hsumm_prod : Summable
        (fun p : ℤ × (Fin d → ℤ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) := by
      rw [summable_prod_of_nonneg (fun p : ℤ × (Fin d → ℤ) ↦ mul_nonneg (hf0 0 p.1)
        (Finset.prod_nonneg fun j _ ↦ hf0 j.succ (p.2 j)))]
      refine ⟨fun k ↦ ih_summ.mul_left (f 0 k), ?_⟩
      simpa only [tsum_mul_left] using (hf 0).mul_right _
    have hsumm : Summable (fun z : Fin (d + 1) → ℤ ↦ ∏ j : Fin (d + 1), f j (z j)) := by
      rw [← e.summable_iff, hprod]
      exact hsumm_prod
    refine ⟨hsumm, ?_⟩
    rw [← e.tsum_eq]
    have hprod_apply : ∀ p : ℤ × (Fin d → ℤ),
        (∏ j : Fin (d + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) :=
      fun p ↦ congr_fun hprod p
    simp_rw [hprod_apply]
    rw [hsumm_prod.tsum_prod]
    simp_rw [tsum_mul_left, ih_eq, tsum_mul_right, Fin.prod_univ_succ]

private lemma summable_yukawaKernel {d : ℕ} (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Summable (yukawaKernel d a b) := by
  have hprod := (tsum_fin_prod (fun (_ : Fin d) (k : ℤ) ↦ Real.exp (-b * ((k.natAbs : ℕ) : ℝ)))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ summable_exp_neg_mul_natAbs_int hb)).1
  exact (hprod.const_smul a).congr fun z ↦ by
    rw [smul_eq_mul]; simp only [yukawaKernel_apply, Finset.mul_sum, Real.exp_sum]

private lemma tsum_exp_neg_abs_add_mul {b : ℝ} (hb : 0 < b) {L r : ℕ} (hL : 0 < L)
    (hr : r < L) :
    ∑' k : ℤ, Real.exp (-b * (((r : ℤ) + (L : ℤ) * k).natAbs : ℝ)) =
      (Real.exp (-b * (r : ℝ)) + Real.exp (-b * ((L - r : ℕ) : ℝ))) /
        (1 - Real.exp (-b * (L : ℝ))) := by
  let q : ℝ := Real.exp (-b * (L : ℝ))
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt : q < 1 :=
    Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hb) (Nat.cast_pos.2 hL))
  have hgeo := summable_geometric_of_lt_one hq_nonneg hq_lt
  have h1_term : ∀ n : ℕ,
      Real.exp (-b * (((r : ℤ) + (L : ℤ) * (n : ℤ)).natAbs : ℝ)) =
        Real.exp (-b * (r : ℝ)) * q ^ n := fun n ↦ by
    rw [(by omega : ((r : ℤ) + (L : ℤ) * (n : ℤ)).natAbs = r + L * n)]
    dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h2_term : ∀ n : ℕ,
      Real.exp (-b * (((r : ℤ) + (L : ℤ) * (-((n + 1 : ℕ) : ℤ))).natAbs : ℝ)) =
        Real.exp (-b * ((L - r : ℕ) : ℝ)) * q ^ n := fun n ↦ by
    have hneg : (r : ℤ) + (L : ℤ) * (-((n + 1 : ℕ) : ℤ)) =
        -(((L - r + L * n : ℕ) : ℤ)) := by
      push_cast [hr.le]; ring
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
    dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hs1 : Summable (fun n : ℕ ↦
      Real.exp (-b * (((r : ℤ) + (L : ℤ) * (n : ℤ)).natAbs : ℝ))) :=
    (hgeo.mul_left _).congr fun n ↦ (h1_term n).symm
  have hs2 : Summable (fun n : ℕ ↦
      Real.exp (-b * (((r : ℤ) + (L : ℤ) * (-((n + 1 : ℕ) : ℤ))).natAbs : ℝ))) :=
    (hgeo.mul_left _).congr fun n ↦ (h2_term n).symm
  rw [← natSumNatEquivInt.tsum_eq]
  have helim : (fun x : ℕ ⊕ ℕ ↦
      Real.exp (-b * (((r : ℤ) + (L : ℤ) * natSumNatEquivInt x).natAbs : ℝ))) =
      Sum.elim
        (fun n : ℕ ↦ Real.exp (-b * (((r : ℤ) + (L : ℤ) * (n : ℤ)).natAbs : ℝ)))
        (fun n : ℕ ↦ Real.exp (-b * (((r : ℤ) + (L : ℤ) * (-((n + 1 : ℕ) : ℤ))).natAbs : ℝ))) :=
    funext fun x ↦ by rcases x with n | n <;> rfl
  rw [helim, hs1.tsum_sum hs2, funext h1_term, funext h2_term]
  dsimp only [Sum.elim]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]; ring

private def yukawaModeWeight (b : ℝ) (L : ℕ) (q : Fin L) : ℝ :=
  (1 / (L : ℝ)) * ((1 - Real.exp (-2 * b)) /
    ‖1 - (Real.exp (-b) : ℂ) * Complex.exp (-Complex.I * (dualAngle L q : ℂ))‖ ^ 2)

private lemma yukawaModeWeight_pos {b : ℝ} (hb : 0 < b) {L : ℕ} (hL : 0 < L) (q : Fin L) :
    0 < yukawaModeWeight b L q := by
  have h1 : 0 < 1 - Real.exp (-2 * b) := sub_pos.mpr (Real.exp_lt_one_iff.2 (by linarith))
  have hnorm_lt : ‖(Real.exp (-b) : ℂ) * Complex.exp (-Complex.I * (dualAngle L q : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      show -Complex.I * (dualAngle L q : ℂ) =
        (((-dualAngle L q : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb)
  have hne : (1 : ℂ) - (Real.exp (-b) : ℂ) * Complex.exp (-Complex.I * (dualAngle L q : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ by linarith [h ▸ hnorm_lt, norm_one (α := ℂ)])
  dsimp only [yukawaModeWeight]; positivity

private lemma yukawa1D_fourier_rep {b : ℝ} (hb : 0 < b) {L : ℕ} (hL : 0 < L)
    (u v : Fin L) :
    (Real.exp (-b * ((u - v : Fin L) : ℕ)) +
        Real.exp (-b * ((L - ((u - v : Fin L) : ℕ) : ℕ) : ℝ))) /
      (1 - Real.exp (-b * (L : ℝ))) =
      ∑ q : Fin L, yukawaModeWeight b L q *
        (Real.cos (dualAngle L q * (u : ℝ)) * Real.cos (dualAngle L q * (v : ℝ)) +
          Real.sin (dualAngle L q * (u : ℝ)) * Real.sin (dualAngle L q * (v : ℝ))) := by
  let : NeZero L := ⟨hL.ne'⟩
  let g : TorusSite 1 L → ℂ := fun r ↦
    ((Real.exp (-b * ((r 0 : ℕ) : ℝ)) + Real.exp (-b * ((L - (r 0 : ℕ) : ℕ) : ℝ))) /
      (1 - Real.exp (-b * (L : ℝ))) : ℝ)
  have hcoeff : ∀ m : TorusSite 1 L,
      (∑ y : TorusSite 1 L, g y * Complex.exp
        (-Complex.I * ∑ j : Fin 1, (dualSite 1 L m j : ℂ) * (y j : ℂ))) = ((1 - Real.exp (-2 * b)) /
        ‖1 - (Real.exp (-b) : ℂ) *
          Complex.exp (-Complex.I * (dualAngle L (m 0) : ℂ))‖ ^ 2 : ℝ) := by
    intro m
    let q := m 0
    let ζ : ℂ := Complex.exp (-Complex.I * (dualAngle L q : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [show -Complex.I * (dualAngle L q : ℂ) =
        (((-dualAngle L q : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hζL : ζ ^ L = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hda : (dualAngle L q : ℂ) =
          (2 * Real.pi : ℂ) * ((((q : ℕ) : ℂ) + 1 - ((L / 2 : ℕ) : ℂ)) / (L : ℂ)) := by
        rw [dualAngle_def]; push_cast [Int.subNatNat_eq_coe]; ring
      have hexp : (L : ℂ) * (-Complex.I * (dualAngle L q : ℂ)) =
          ((-(((q : ℕ) : ℤ) + 1 - ((L / 2 : ℕ) : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hda]; simp only [Int.cast_neg, Int.cast_sub, Int.cast_add, Int.cast_natCast,
          Int.cast_one]; field_simp
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have h1z : (1 : ℂ) - (Real.exp (-b) : ℂ) * ζ ≠ 0 := fun h0 ↦ by
      have hnorm : ‖(Real.exp (-b) : ℂ) * ζ‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, hζ_norm, mul_one] at hnorm
      linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb)]
    have h2z : (1 : ℂ) - (Real.exp b : ℂ) * ζ ≠ 0 := fun h0 ↦ by
      have hnorm : ‖(Real.exp b : ℂ) * ζ‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, hζ_norm, mul_one] at hnorm
      linarith [Real.one_lt_exp_iff.2 hb]
    have hsum1 : ∑ r : Fin L, ((Real.exp (-b) : ℂ) * ζ) ^ (r : ℕ) =
        (1 - (Real.exp (-b * (L : ℝ)) : ℂ)) / (1 - (Real.exp (-b) : ℂ) * ζ) := by
      have hne : (Real.exp (-b) : ℂ) * ζ - 1 ≠ 0 :=
        sub_ne_zero.2 fun h ↦ h1z (sub_eq_zero.2 h.symm)
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((Real.exp (-b) : ℂ) * ζ) ^ r),
        geom_sum_eq (fun h ↦ h1z (sub_eq_zero.2 h.symm)), mul_pow, hζL, mul_one,
        ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_comm (L : ℝ) (-b),
        div_eq_div_iff hne h1z]; ring
    have hsum2 : ∑ r : Fin L, ((Real.exp b : ℂ) * ζ) ^ (r : ℕ) =
        (1 - (Real.exp (b * (L : ℝ)) : ℂ)) / (1 - (Real.exp b : ℂ) * ζ) := by
      have hne : (Real.exp b : ℂ) * ζ - 1 ≠ 0 :=
        sub_ne_zero.2 fun h ↦ h2z (sub_eq_zero.2 h.symm)
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((Real.exp b : ℂ) * ζ) ^ r),
        geom_sum_eq (fun h ↦ h2z (sub_eq_zero.2 h.symm)), mul_pow, hζL, mul_one,
        ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_comm (L : ℝ) b,
        div_eq_div_iff hne h2z]; ring
    let e1 : TorusSite 1 L ≃ Fin L :=
      { toFun := fun r ↦ r 0, invFun := fun r _ ↦ r,
        left_inv := fun r ↦ by ext i; rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
    rw [← e1.symm.sum_comp]
    have hterm : ∀ r : Fin L,
        g (e1.symm r) * Complex.exp
          (-Complex.I * ∑ j : Fin 1, (dualSite 1 L m j : ℂ) * (e1.symm r j : ℂ)) =
        ((1 - Real.exp (-b * (L : ℝ)) : ℝ) : ℂ)⁻¹ *
          (((Real.exp (-b) : ℂ) * ζ) ^ (r : ℕ) +
            (Real.exp (-b * (L : ℝ)) : ℂ) * ((Real.exp b : ℂ) * ζ) ^ (r : ℕ)) := fun r ↦ by
      have hexp_sub : Real.exp (-b * ((L - (r : ℕ) : ℕ) : ℝ)) =
          Real.exp (-b * (L : ℝ)) * Real.exp (b * (r : ℝ)) := by
        rw [Nat.cast_sub r.isLt.le, ← Real.exp_add]; congr 1; ring
      have hpow1 : ((Real.exp (-b) : ℂ) * ζ) ^ (r : ℕ) = (Real.exp (-b * (r : ℝ)) : ℂ) *
          Complex.exp (-Complex.I * (dualAngle L q : ℂ) * (r : ℂ)) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_comm (r : ℝ) (-b)]
        dsimp only [ζ]; rw [← Complex.exp_nat_mul, mul_comm ((r : ℕ) : ℂ)]
      have hpow2 : ((Real.exp b : ℂ) * ζ) ^ (r : ℕ) = (Real.exp (b * (r : ℝ)) : ℂ) *
          Complex.exp (-Complex.I * (dualAngle L q : ℂ) * (r : ℂ)) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_comm (r : ℝ) b]
        dsimp only [ζ]; rw [← Complex.exp_nat_mul, mul_comm ((r : ℕ) : ℂ)]
      have hsum_j : (-Complex.I * ∑ j : Fin 1, (dualSite 1 L m j : ℂ) * (e1.symm r j : ℂ)) =
          -Complex.I * (dualAngle L q : ℂ) * (r : ℂ) := by
        simp only [Fin.sum_univ_one, e1, Equiv.coe_fn_symm_mk, dualSite_apply, q]; ring
      have he1 : e1.symm r 0 = r := rfl
      dsimp only [g]; rw [he1, hsum_j, hexp_sub, hpow1, hpow2, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hsum2]
    have hden_ne : (1 : ℂ) - (Real.exp (-b * (L : ℝ)) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr
        (Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hb) (Nat.cast_pos.2 hL)))).ne'
    have heb_ne : (Real.exp (-b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hζ_inv : ζ⁻¹ = starRingEnd ℂ ζ := by
      dsimp only [ζ]; rw [← Complex.exp_neg, ← Complex.exp_conj]; simp
    have hnorm_sq : ((‖1 - (Real.exp (-b) : ℂ) * ζ‖ ^ 2 : ℝ) : ℂ) =
        (1 - (Real.exp (-b) : ℂ) * ζ) * (1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub, map_one, map_mul,
        Complex.conj_ofReal, mul_comm]
    have heb_prod : (Real.exp (-b) : ℂ) * (Real.exp b : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have hebL_prod : (Real.exp (-b * (L : ℝ)) : ℂ) * (Real.exp (b * (L : ℝ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add,
        show -b * (L : ℝ) + b * (L : ℝ) = 0 by ring, Real.exp_zero, Complex.ofReal_one]
    have heb2 : (Real.exp (-2 * b) : ℂ) = (Real.exp (-b) : ℂ) * (Real.exp (-b) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have h1z_conj : (1 : ℂ) - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ ≠ 0 := by
      rw [← hζ_inv]; intro h0; apply h2z
      have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
      have hb1 : (Real.exp b : ℂ) * (Real.exp (-b) : ℂ) = 1 := by rw [mul_comm, heb_prod]
      have hz1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
      have hmul := congr_arg (fun w : ℂ ↦ -(Real.exp b : ℂ) * ζ * w) h0
      have hlhs : -(Real.exp b : ℂ) * ζ * ((1 : ℂ) - (Real.exp (-b) : ℂ) * ζ⁻¹) =
          (1 : ℂ) - (Real.exp b : ℂ) * ζ := by
        calc -(Real.exp b : ℂ) * ζ * ((1 : ℂ) - (Real.exp (-b) : ℂ) * ζ⁻¹)
            = ((Real.exp b : ℂ) * (Real.exp (-b) : ℂ)) * (ζ * ζ⁻¹) -
                (Real.exp b : ℂ) * ζ := by ring
          _ = (1 : ℂ) - (Real.exp b : ℂ) * ζ := by rw [hb1, hz1, one_mul]
      exact hlhs.symm.trans (hmul.trans (mul_zero _))
    have hfrac2 : (Real.exp (-b * (L : ℝ)) : ℂ) *
        ((1 - (Real.exp (b * (L : ℝ)) : ℂ)) / (1 - (Real.exp b : ℂ) * ζ)) =
        (1 - (Real.exp (-b * (L : ℝ)) : ℂ)) *
          (((Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) /
            (1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ)) := by
      have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
      have hzz : starRingEnd ℂ ζ * ζ = 1 := by rw [← hζ_inv, inv_mul_cancel₀ hζ0]
      have hconj_ne : starRingEnd ℂ ζ ≠ 0 := by rw [← hζ_inv]; exact inv_ne_zero hζ0
      have hc_ne : -((Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero heb_ne hconj_ne)
      rw [← mul_div_assoc (Real.exp (-b * (L : ℝ)) : ℂ), ← mul_div_mul_left _ _ hc_ne,
        ← mul_div_assoc (1 - (Real.exp (-b * (L : ℝ)) : ℂ))]
      congr 1
      · calc -((Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) *
              ((Real.exp (-b * (L : ℝ)) : ℂ) * (1 - (Real.exp (b * (L : ℝ)) : ℂ)))
            = -((Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) *
                ((Real.exp (-b * (L : ℝ)) : ℂ) -
                  (Real.exp (-b * (L : ℝ)) : ℂ) * (Real.exp (b * (L : ℝ)) : ℂ)) := by ring
          _ = (1 - (Real.exp (-b * (L : ℝ)) : ℂ)) *
                ((Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) := by rw [hebL_prod]; ring
      · calc -((Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) * (1 - (Real.exp b : ℂ) * ζ)
            = ((Real.exp (-b) : ℂ) * (Real.exp b : ℂ)) * (starRingEnd ℂ ζ * ζ) -
                (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ := by ring
          _ = 1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ := by rw [heb_prod, hzz, one_mul]
    rw [hfrac2, div_eq_mul_inv (1 - (Real.exp (-b * (L : ℝ)) : ℂ)), ← mul_add,
      Complex.ofReal_sub, Complex.ofReal_one, ← mul_assoc,
      inv_mul_cancel₀ hden_ne, one_mul, Complex.ofReal_div, hnorm_sq,
      ← one_div (1 - (Real.exp (-b) : ℂ) * ζ)]
    have hprod_den : (1 - (Real.exp (-b) : ℂ) * ζ) *
        (1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) ≠ 0 := mul_ne_zero h1z h1z_conj
    have hzz : starRingEnd ℂ ζ * ζ = 1 := by
      rw [← hζ_inv, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
    rw [div_add_div _ _ h1z h1z_conj, div_eq_div_iff (mul_ne_zero h1z h1z_conj) hprod_den,
      Complex.ofReal_sub, Complex.ofReal_one]
    calc (1 * (1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ) +
            (1 - (Real.exp (-b) : ℂ) * ζ) * ((Real.exp (-b) : ℂ) * starRingEnd ℂ ζ)) *
          ((1 - (Real.exp (-b) : ℂ) * ζ) * (1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ))
        = (1 - (Real.exp (-b) : ℂ) * (Real.exp (-b) : ℂ) * (starRingEnd ℂ ζ * ζ)) *
            ((1 - (Real.exp (-b) : ℂ) * ζ) * (1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ)) := by ring
      _ = (1 - (Real.exp (-2 * b) : ℂ)) *
            ((1 - (Real.exp (-b) : ℂ) * ζ) * (1 - (Real.exp (-b) : ℂ) * starRingEnd ℂ ζ)) := by
          rw [hzz, mul_one, ← heb2]
  have hinv := congr_arg Complex.re (torusFourier_inversion (d := 1) hL g (fun _ ↦ u - v))
  have hL_re : (((((L : ℂ) ^ 1)⁻¹ : ℂ) : ℂ)).re = 1 / (L : ℝ) := by
    simp [Complex.inv_re, Complex.normSq_natCast]
  have hLHS_re : (g (fun _ ↦ u - v)).re =
      (Real.exp (-b * ((u - v : Fin L) : ℕ)) +
        Real.exp (-b * ((L - ((u - v : Fin L) : ℕ) : ℕ) : ℝ))) /
      (1 - Real.exp (-b * (L : ℝ))) := rfl
  rw [hLHS_re] at hinv; rw [← hinv, Complex.mul_re]
  have hL_im : (((L : ℂ) ^ 1)⁻¹).im = 0 := by simp
  rw [hL_re, hL_im, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
  let e1 : TorusSite 1 L ≃ Fin L :=
    { toFun := fun r ↦ r 0, invFun := fun r _ ↦ r,
      left_inv := fun r ↦ by ext i; rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
  rw [← e1.symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hcoeff (e1.symm q)]
  have hq0 : e1.symm q 0 = q := rfl
  rw [hq0]
  have hexp_uv : Complex.exp (Complex.I * ∑ j : Fin 1, (dualSite 1 L (e1.symm q) j : ℂ) *
      (((u - v : Fin L) : ℕ) : ℂ)) =
      Complex.exp (Complex.I * ((dualAngle L q : ℂ) * (u : ℂ))) *
        Complex.exp (-Complex.I * ((dualAngle L q : ℂ) * (v : ℂ))) := by
    obtain ⟨k, hk⟩ := dualSite_sub_eq_mod_two_pi (d := 1) hL (e1.symm q) (fun _ ↦ u) (fun _ ↦ v)
    have hk' : dualAngle L q * (((u - v : Fin L) : ℕ) : ℝ) =
        dualAngle L q * (u : ℝ) - dualAngle L q * (v : ℝ) + 2 * Real.pi * (k : ℝ) := by
      simpa [e1] using hk
    have hsum1 : (∑ j : Fin 1, (dualSite 1 L (e1.symm q) j : ℂ) * (((u - v : Fin L) : ℕ) : ℂ)) =
        ((dualAngle L q * (((u - v : Fin L) : ℕ) : ℝ) : ℝ) : ℂ) := by simp [e1]
    rw [hsum1, hk', ← Complex.exp_add]
    have harg : Complex.I * (((dualAngle L q * (u : ℝ) - dualAngle L q * (v : ℝ) +
        2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
        (Complex.I * ((dualAngle L q : ℂ) * (u : ℂ)) +
          -Complex.I * ((dualAngle L q : ℂ) * (v : ℂ))) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_uv, Complex.re_ofReal_mul]
  have hre_uv : (Complex.exp (Complex.I * ((dualAngle L q : ℂ) * (u : ℂ))) *
      Complex.exp (-Complex.I * ((dualAngle L q : ℂ) * (v : ℂ)))).re =
      Real.cos (dualAngle L q * (u : ℝ)) * Real.cos (dualAngle L q * (v : ℝ)) +
        Real.sin (dualAngle L q * (u : ℝ)) * Real.sin (dualAngle L q * (v : ℝ)) := by
    rw [show Complex.I * ((dualAngle L q : ℂ) * (u : ℂ)) =
        ((dualAngle L q * (u : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * ((dualAngle L q : ℂ) * (v : ℂ)) =
        ((-(dualAngle L q * (v : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
    ring
  rw [hre_uv]; dsimp only [yukawaModeWeight]; ring

private abbrev YukawaIndex (d m : ℕ) (dir : Fin d) :=
  ({ j : Fin d // j ≠ dir } → Fin (2 * m) × Bool) × Bool

private def yukawaWeight (b : ℝ) {d m : ℕ} (dir : Fin d) (i : YukawaIndex d m dir) : ℝ :=
  (Real.exp (-b) / (1 - Real.exp (-b * (2 * m : ℝ)))) *
    ∏ j : { j : Fin d // j ≠ dir }, yukawaModeWeight b (2 * m) (i.1 j).1

private def yukawaFeature (b : ℝ) {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (i : YukawaIndex d m dir) (x : TorusHalf d m dir cut) : ℝ :=
  (if i.2 then Real.exp (-b * (torusHalfCoord dir cut x.1 : ℝ))
    else Real.exp (-b * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ))) *
    ∏ j : { j : Fin d // j ≠ dir },
      if (i.1 j).2 then Real.cos (dualAngle (2 * m) (i.1 j).1 * (x.1 j.1 : ℝ))
      else Real.sin (dualAngle (2 * m) (i.1 j).1 * (x.1 j.1 : ℝ))

private lemma yukawaWeight_pos {b : ℝ} (hb : 0 < b) {d m : ℕ} (hm : 0 < m)
    (dir : Fin d) (i : YukawaIndex d m dir) :
    0 < yukawaWeight b dir i := by
  have h1 : 0 < 1 - Real.exp (-b * (2 * m : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hb) (by positivity)))
  have h2 : 0 < Real.exp (-b) := Real.exp_pos _
  have h3 : 0 < ∏ j : { j : Fin d // j ≠ dir }, yukawaModeWeight b (2 * m) (i.1 j).1 :=
    Finset.prod_pos fun j _ ↦ yukawaModeWeight_pos hb (by omega) _
  exact mul_pos (div_pos h2 h1) h3

private lemma abs_yukawaFeature_le_one {b : ℝ} (hb : 0 < b) {d m : ℕ} (dir : Fin d)
    (cut : Fin m) (i : YukawaIndex d m dir) (x : TorusHalf d m dir cut) :
    |yukawaFeature b dir cut i x| ≤ 1 := by
  dsimp only [yukawaFeature]
  rw [abs_mul, Finset.abs_prod]
  refine (mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one).trans_eq
    (mul_one 1)
  · split_ifs
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Nat.cast_nonneg _)
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Nat.cast_nonneg _)
  · refine (prod_le_pow_nonneg Finset.univ _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_).trans_eq
      (one_pow _)
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _

private lemma periodicCoupling_yukawa_eq {b : ℝ} (hb : 0 < b) {d m : ℕ} (hm : 0 < m)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) :
    periodicCoupling d (2 * m) (yukawaKernel d 1 b) (x.1 - torusReflect dir cut y.1) =
      ∑ i : YukawaIndex d m dir,
        yukawaWeight b dir i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y) := by
  let u : TorusSite d (2 * m) := x.1 - torusReflect dir cut y.1
  have hm2 : 0 < 2 * m := by omega
  let f : Fin d → ℤ → ℝ :=
    fun j k ↦ Real.exp (-b * (((u j : ℤ) + ((2 * m : ℕ) : ℤ) * k).natAbs : ℝ))
  have hf0 : ∀ j k, 0 ≤ f j k := fun _ _ ↦ (Real.exp_pos _).le
  have hf_sum : ∀ j, Summable (f j) := fun j ↦ by
    have h1 := summable_exp_neg_mul_natAbs_int (by positivity : 0 < b * (2 * m : ℝ))
    have hdom : Summable (fun k : ℤ ↦ Real.exp (b * (2 * m : ℝ)) *
        Real.exp (-(b * (2 * m : ℝ)) * ((k.natAbs : ℕ) : ℝ))) := h1.mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ hf0 j k) (fun k ↦ ?_) hdom
    rw [← Real.exp_add, Real.exp_le_exp]
    have huj : (u j : ℕ) < 2 * m := (u j).isLt
    have hrev : |((2 * m : ℤ) * k)| - |((u j : ℤ))| ≤ |((u j : ℤ) + (2 * m : ℤ) * k)| := by
      simpa [add_comm] using abs_sub_abs_le_abs_sub ((2 * m : ℤ) * k) (-((u j : ℤ)))
    have habs_int : (2 * (m : ℤ)) * (k.natAbs : ℤ) ≤
        (((u j : ℤ) + ((2 * m : ℕ) : ℤ) * k).natAbs : ℤ) + 2 * (m : ℤ) := by
      zify
      simp only [Nat.cast_mul, Int.natAbs_mul, Int.abs_eq_natAbs, Int.natAbs_natCast] at hrev ⊢
      change (2 : ℤ) * (m : ℤ) * (k.natAbs : ℤ) - ((u j : ℕ) : ℤ) ≤
        (((u j : ℤ) + 2 * (m : ℤ) * k).natAbs : ℤ) at hrev
      linarith
    have habs : (2 * (m : ℝ)) * ((k.natAbs : ℕ) : ℝ) ≤
        (((u j : ℤ) + ((2 * m : ℕ) : ℤ) * k).natAbs : ℝ) + 2 * (m : ℝ) := by
      exact_mod_cast habs_int
    nlinarith
  have htsum_prod : periodicCoupling d (2 * m) (yukawaKernel d 1 b) u =
      ∏ j : Fin d, ∑' k : ℤ, f j k := by
    have heq : (fun z : Fin d → ℤ ↦
          yukawaKernel d 1 b (fun j ↦ (u j : ℤ) + ((2 * m : ℕ) : ℤ) * z j)) =
        fun z ↦ ∏ j : Fin d, f j (z j) := by
      ext z; simp only [yukawaKernel_apply, one_mul, Finset.mul_sum, Real.exp_sum, f]
    rw [periodicCoupling_def, heq]; exact (tsum_fin_prod f hf0 hf_sum).2
  have hprod_split : (∏ j : Fin d, ∑' k : ℤ, f j k) =
      (∑' k : ℤ, f dir k) * ∏ j : { j : Fin d // j ≠ dir }, ∑' k : ℤ, f j.1 k := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ ∑' k : ℤ, f j k)
      (Finset.mem_univ dir)]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase dir)
      (fun j ↦ Finset.mem_erase.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_univ j⟩⟩)
      (fun j ↦ ∑' k : ℤ, f j k)
  rw [htsum_prod, hprod_split]
  have hdir_tsum : (∑' k : ℤ, f dir k) =
      (Real.exp (-b) / (1 - Real.exp (-b * (2 * m : ℝ)))) *
        ((if true then Real.exp (-b * (torusHalfCoord dir cut x.1 : ℝ))
          else Real.exp (-b * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ))) *
         (if true then Real.exp (-b * (torusHalfCoord dir cut y.1 : ℝ))
          else Real.exp (-b * ((m - 1 - torusHalfCoord dir cut y.1 : ℕ) : ℝ))) +
         (if false then Real.exp (-b * (torusHalfCoord dir cut x.1 : ℝ))
          else Real.exp (-b * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ))) *
         (if false then Real.exp (-b * (torusHalfCoord dir cut y.1 : ℝ))
          else Real.exp (-b * ((m - 1 - torusHalfCoord dir cut y.1 : ℕ) : ℝ)))) := by
    have hdir_val := sub_torusReflect_dir_val dir cut x y
    have hux := torusHalf_lt dir cut x
    have huy := torusHalf_lt dir cut y
    have hlt : (u dir : ℕ) < 2 * m := by omega
    have h1 := tsum_exp_neg_abs_add_mul hb hm2 hlt
    have he1 : Real.exp (-b * ((u dir : ℕ) : ℝ)) =
        Real.exp (-b) * (Real.exp (-b * (torusHalfCoord dir cut x.1 : ℝ)) *
          Real.exp (-b * (torusHalfCoord dir cut y.1 : ℝ))) := by
      rw [hdir_val, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have he2 : Real.exp (-b * ((2 * m - (u dir : ℕ) : ℕ) : ℝ)) =
        Real.exp (-b) * (Real.exp (-b * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ)) *
          Real.exp (-b * ((m - 1 - torusHalfCoord dir cut y.1 : ℕ) : ℝ))) := by
      have hsub_eq : 2 * m - (u dir : ℕ) =
          1 + (m - 1 - torusHalfCoord dir cut x.1) + (m - 1 - torusHalfCoord dir cut y.1) := by
        rw [hdir_val]; omega
      rw [hsub_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    simp only [f]
    rw [h1, he1, he2]
    simp only [ite_true, Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hother_tsum : ∀ j : { j : Fin d // j ≠ dir },
      (∑' k : ℤ, f j.1 k) =
        ∑ p : Fin (2 * m) × Bool, yukawaModeWeight b (2 * m) p.1 *
          ((if p.2 then Real.cos (dualAngle (2 * m) p.1 * (x.1 j.1 : ℝ))
            else Real.sin (dualAngle (2 * m) p.1 * (x.1 j.1 : ℝ))) *
           (if p.2 then Real.cos (dualAngle (2 * m) p.1 * (y.1 j.1 : ℝ))
            else Real.sin (dualAngle (2 * m) p.1 * (y.1 j.1 : ℝ)))) := fun j ↦ by
    have hu_eq : u j.1 = x.1 j.1 - y.1 j.1 := by
      simp [u, Pi.sub_apply, torusReflect_apply_ne dir cut y.1 j.2]
    have h1 := tsum_exp_neg_abs_add_mul hb hm2 (u j.1).isLt
    have h2 := yukawa1D_fourier_rep hb hm2 (x.1 j.1) (y.1 j.1)
    simp only [f]
    rw [h1, hu_eq, h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [hdir_tsum]
  simp_rw [hother_tsum, Fintype.prod_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [yukawaWeight, yukawaFeature, Finset.prod_mul_distrib, ite_true, Bool.false_eq_true,
    ite_false]
  ring

/-- Yukawa interaction `yukawaKernel d a b` is reflection positive for `0 ≤ a` and `0 < b`. -/
theorem isReflectionPositiveKernel_yukawa {d ℓ : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsReflectionPositiveKernel d ℓ (yukawaKernel d a b) := by
  have hflip : ∀ dir (z : Fin d → ℤ),
      yukawaKernel d a b (Function.update z dir (-z dir)) = yukawaKernel d a b z := fun dir z ↦ by
    have hsum : (∑ j : Fin d, ((Function.update z dir (-z dir) j).natAbs : ℝ)) =
        ∑ j : Fin d, ((z j).natAbs : ℝ) := by
      exact_mod_cast sum_natAbs_update_neg d dir z
    rw [yukawaKernel_apply, yukawaKernel_apply, hsum]
  refine ⟨fun z ↦ by simp [yukawaKernel], hflip, summable_yukawaKernel a hb,
    fun m hℓ hm dir cut ↦ ?_⟩
  · let I := YukawaIndex d m dir
    let : MeasurableSpace I := ⊤
    let μ : Measure I := ∑ i : I, ENNReal.ofReal (a * yukawaWeight b dir i) • Measure.dirac i
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_finset_sum_dirac Finset.univ _
    refine ⟨I, inferInstance, μ, hfin, yukawaFeature b dir cut,
      fun _ _ _ ↦ trivial, fun i x ↦ abs_yukawaFeature_le_one hb dir cut i x, fun x y ↦ ?_⟩
    have hw_nn : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ a * yukawaWeight b dir i := fun i _ ↦
      mul_nonneg ha (yukawaWeight_pos hb hm dir i).le
    rw [(finset_sum_dirac_measure_integral Finset.univ (fun i ↦ a * yukawaWeight b dir i) hw_nn
      (fun i ↦ yukawaFeature b dir cut i x * yukawaFeature b dir cut i y)).2]
    have hpc : periodicCoupling d (2 * m) (yukawaKernel d a b) (x.1 - torusReflect dir cut y.1) =
        a * periodicCoupling d (2 * m) (yukawaKernel d 1 b) (x.1 - torusReflect dir cut y.1) := by
      simp [periodicCoupling_def, yukawaKernel, ← tsum_mul_left, mul_assoc]
    rw [hpc, periodicCoupling_yukawa_eq hb hm dir cut x y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_assoc]

/-- $\ell^1$ power-law interaction kernel on `ℤ^d`. -/
def l1PowerKernel (d : ℕ) (a s : ℝ) (z : Fin d → ℤ) : ℝ :=
  if z = 0 then 0 else a * ((∑ j : Fin d, (z j).natAbs : ℕ) : ℝ) ^ (-s)

@[simp]
theorem l1PowerKernel_apply (d : ℕ) (a s : ℝ) (z : Fin d → ℤ) :
    l1PowerKernel d a s z =
      if z = 0 then 0 else a * ((∑ j : Fin d, (z j).natAbs : ℕ) : ℝ) ^ (-s) :=
  rfl

private lemma summable_l1PowerKernel {d : ℕ} {a s : ℝ} (ha : 0 ≤ a) (hs : (d : ℝ) < s) :
    Summable (l1PowerKernel d a s) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact Summable.of_finite
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  let C : ℝ := a * 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)
  have hC0 : 0 ≤ C := by positivity
  have hp_summ : Summable (fun k : ℕ ↦ C * (k : ℝ) ^ ((d - 1 : ℝ) - s)) :=
    ((Real.summable_nat_rpow (p := (d - 1 : ℝ) - s)).2 (by linarith)).mul_left C
  refine summable_of_sum_le (c := ∑' k : ℕ, C * (k : ℝ) ^ ((d - 1 : ℝ) - s))
    (fun z ↦ ?_) fun F ↦ ?_
  · dsimp only [l1PowerKernel]; split_ifs <;> positivity
  · let shell : (Fin d → ℤ) → ℕ := fun z ↦ Finset.univ.sup (fun j ↦ (z j).natAbs)
    let box : ℕ → Finset (Fin d → ℤ) :=
      fun k ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)
    let shellSet : ℕ → Finset (Fin d → ℤ) := fun k ↦ (box k).filter (fun z ↦ shell z = k)
    let K : ℕ := F.sup shell
    have hF_sub : F ⊆ (Finset.Icc 1 K).biUnion shellSet ∪ {0} := by
      intro z hz
      by_cases hz0 : z = 0
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hz0)
      · refine Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨shell z, Finset.mem_Icc.mpr ⟨?_, Finset.le_sup hz⟩,
            Finset.mem_filter.mpr
              ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_, rfl⟩⟩)
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp hz0
          exact Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr hj)
            (Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ j))
        · have hle : (z j).natAbs ≤ shell z :=
            Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ j)
          omega
    have hshell_card : ∀ k : ℕ, 1 ≤ k →
        ((shellSet k).card : ℝ) ≤ 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
      intro k hk
      let face : Fin d → Finset (Fin d → ℤ) :=
        fun j₀ ↦ (box k).filter (fun z ↦ (z j₀).natAbs = k)
      have hsub : shellSet k ⊆ Finset.univ.biUnion face := fun z hz ↦ by
        obtain ⟨hbox, hsh⟩ := Finset.mem_filter.mp hz
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun j ↦ (z j).natAbs)
        exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
          Finset.mem_filter.mpr ⟨hbox, hj₀.symm.trans hsh⟩⟩
      have hface_card : ∀ j₀ : Fin d, (face j₀).card ≤ 2 * (2 * k + 1) ^ (d - 1) := fun j₀ ↦ by
        let T := ({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ
          (Fintype.piFinset fun _ : { j : Fin d // j ≠ j₀ } ↦ Finset.Icc (-(k : ℤ)) (k : ℤ))
        have hinj : Set.InjOn
            (fun z : Fin d → ℤ ↦ (z j₀, fun j : { j : Fin d // j ≠ j₀ } ↦ z j.1))
            (face j₀) := fun z₁ _ z₂ _ h ↦ funext fun j ↦
          if hj : j = j₀ then hj ▸ (Prod.ext_iff.mp h).1
          else congr_fun (Prod.ext_iff.mp h).2 ⟨j, hj⟩
        have hmap : ∀ z ∈ face j₀,
            (z j₀, fun j : { j : Fin d // j ≠ j₀ } ↦ z j.1) ∈ T := fun z hz ↦ by
          obtain ⟨hbox, hj₀⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr fun j ↦
            Fintype.mem_piFinset.mp hbox j.1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        calc (face j₀).card ≤ T.card := Finset.card_le_card_of_injOn _ hmap hinj
          _ ≤ 2 * (2 * k + 1) ^ (d - 1) := by
              rw [Finset.card_product, Fintype.card_piFinset]
              have hrest : (∏ _j : { j : Fin d // j ≠ j₀ },
                  (Finset.Icc (-(k : ℤ)) (k : ℤ)).card) = (2 * k + 1) ^ (d - 1) := by
                simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ,
                  Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
                congr 1; omega
              rw [hrest]; exact Nat.mul_le_mul_right _ Finset.card_le_two
      have hcard_nat : (shellSet k).card ≤ 2 * d * (2 * k + 1) ^ (d - 1) :=
        calc (shellSet k).card ≤ (Finset.univ.biUnion face).card := Finset.card_le_card hsub
          _ ≤ ∑ j₀ : Fin d, (face j₀).card := Finset.card_biUnion_le
          _ ≤ ∑ _j₀ : Fin d, 2 * (2 * k + 1) ^ (d - 1) :=
              Finset.sum_le_sum fun j₀ _ ↦ hface_card j₀
          _ = 2 * d * (2 * k + 1) ^ (d - 1) := by simp [mul_comm, mul_assoc]
      have hle3 : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      calc ((shellSet k).card : ℝ)
          ≤ 2 * (d : ℝ) * (2 * (k : ℝ) + 1) ^ (d - 1) := by exact_mod_cast hcard_nat
        _ ≤ 2 * (d : ℝ) * (3 * (k : ℝ)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle3 _) (by positivity)
        _ = 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
    have hsum_union_le : ∀ A B : Finset (Fin d → ℤ),
        ∑ z ∈ A ∪ B, l1PowerKernel d a s z ≤
          (∑ z ∈ A, l1PowerKernel d a s z) + ∑ z ∈ B, l1PowerKernel d a s z := fun A B ↦ by
      have hinter : 0 ≤ ∑ z ∈ A ∩ B, l1PowerKernel d a s z :=
        Finset.sum_nonneg fun z _ ↦ by dsimp only [l1PowerKernel]; split_ifs <;> positivity
      linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := l1PowerKernel d a s)]
    have hbiUnion_le : ∀ S : Finset ℕ,
        ∑ z ∈ S.biUnion shellSet, l1PowerKernel d a s z ≤
          ∑ k ∈ S, ∑ z ∈ shellSet k, l1PowerKernel d a s z := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert k S hk ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hk]
        exact (hsum_union_le (shellSet k) (S.biUnion shellSet)).trans (by gcongr)
    calc ∑ z ∈ F, l1PowerKernel d a s z
        ≤ ∑ z ∈ (Finset.Icc 1 K).biUnion shellSet ∪ {0}, l1PowerKernel d a s z :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun z _ _ ↦ by
            dsimp only [l1PowerKernel]; split_ifs <;> positivity
      _ ≤ (∑ z ∈ (Finset.Icc 1 K).biUnion shellSet, l1PowerKernel d a s z) +
            l1PowerKernel d a s 0 := by
          simpa only [Finset.sum_singleton] using
            hsum_union_le ((Finset.Icc 1 K).biUnion shellSet) {0}
      _ = ∑ z ∈ (Finset.Icc 1 K).biUnion shellSet, l1PowerKernel d a s z := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ z ∈ shellSet k, l1PowerKernel d a s z :=
          hbiUnion_le (Finset.Icc 1 K)
      _ ≤ ∑ k ∈ Finset.Icc 1 K, C * (k : ℝ) ^ ((d - 1 : ℝ) - s) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hsub_le : ∑ z ∈ shellSet k, l1PowerKernel d a s z ≤
              ∑ _z ∈ shellSet k, a * (k : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            obtain ⟨_, hsh⟩ := Finset.mem_filter.mp hz
            obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun j ↦ (z j).natAbs)
            have h0_shell : shell (0 : Fin d → ℤ) = 0 :=
              Finset.sup_const (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) 0
            have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, h0_shell] at hsh; omega
            have hjk : (z j₀).natAbs = k := hj₀.symm.trans hsh
            have hle_sum : (k : ℝ) ≤ ((∑ j : Fin d, (z j).natAbs : ℕ) : ℝ) := by
              exact_mod_cast (hjk ▸ Finset.single_le_sum
                (fun j _ ↦ Nat.zero_le (z j).natAbs) (Finset.mem_univ j₀))
            rw [l1PowerKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hz0)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hk_pos hle_sum (neg_nonpos.mpr hs_pos.le)) ha
          calc ∑ z ∈ shellSet k, l1PowerKernel d a s z
              ≤ ((shellSet k).card : ℝ) * (a * (k : ℝ) ^ (-s)) := by
                simpa [Finset.sum_const, nsmul_eq_mul] using hsub_le
            _ ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1)) * (a * (k : ℝ) ^ (-s)) :=
                mul_le_mul_of_nonneg_right (hshell_card k hk1) (by positivity)
            _ = C * ((k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-s)) := by dsimp only [C]; ring
            _ = C * (k : ℝ) ^ ((d - 1 : ℝ) - s) := by
                rw [← Real.rpow_natCast (k : ℝ) (d - 1), Nat.cast_sub hd, Nat.cast_one,
                  ← Real.rpow_add hk_pos]
                simp_rw [sub_eq_add_neg]
      _ ≤ ∑' k : ℕ, C * (k : ℝ) ^ ((d - 1 : ℝ) - s) :=
          hp_summ.sum_le_tsum (Finset.Icc 1 K) fun k _ ↦ by positivity

private lemma one_sub_exp_neg_ge {x : ℝ} : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith

private lemma yukawaWeight_integrableOn {a s : ℝ} (hs : 0 < s) {d m : ℕ} (hd : 0 < d)
    (hds : (d : ℝ) < s) (hm : 0 < m) (dir : Fin d) (i : YukawaIndex d m dir) :
    IntegrableOn (fun b : ℝ ↦ (a / Real.Gamma s) * b ^ (s - 1) * yukawaWeight b dir i)
      (Ioi 0) volume := by
  have hcont : ContinuousOn
      (fun b : ℝ ↦ (a / Real.Gamma s) * b ^ (s - 1) * yukawaWeight b dir i) (Ioi 0) := by
    refine ContinuousOn.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun b (hb : 0 < b) ↦ Or.inl hb.ne')) ?_
    refine ContinuousOn.mul ?_ (continuousOn_prod_finset Finset.univ _ (Ioi 0) fun j _ ↦ ?_)
    · refine ContinuousOn.div continuous_neg.rexp.continuousOn
        (continuousOn_const.sub (continuous_neg.mul continuous_const).rexp.continuousOn)
        fun b (hb : 0 < b) ↦ (sub_pos.mpr (Real.exp_lt_one_iff.2
          (mul_neg_of_neg_of_pos (neg_lt_zero.2 hb) (by positivity)))).ne'
    · refine continuousOn_const.mul (ContinuousOn.div
        (continuousOn_const.sub (continuous_const.mul continuous_id).rexp.continuousOn)
        (((continuousOn_const.sub ((Complex.continuous_ofReal.comp
          continuous_neg.rexp).continuousOn.mul continuousOn_const)).norm).pow 2)
        fun b (hb : 0 < b) ↦ ?_)
      have hlt : ‖(Real.exp (-b) : ℂ) *
          Complex.exp (-Complex.I * (dualAngle (2 * m) (i.1 j).1 : ℂ))‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
          show -Complex.I * (dualAngle (2 * m) (i.1 j).1 : ℂ) =
            (((-dualAngle (2 * m) (i.1 j).1 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb)
      refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hmode_le : ∀ {b : ℝ}, 0 < b → ∀ q : Fin (2 * m),
      yukawaModeWeight b (2 * m) q ≤ (1 / (m : ℝ)) * (1 - Real.exp (-b))⁻¹ := fun {b} hb q ↦ by
    let ζ : ℂ := Complex.exp (-Complex.I * (dualAngle (2 * m) q : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [show -Complex.I * (dualAngle (2 * m) q : ℂ) =
        (((-dualAngle (2 * m) q : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have h1eb : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb))
    have hnorm_ge : 1 - Real.exp (-b) ≤ ‖(1 : ℂ) - (Real.exp (-b) : ℂ) * ζ‖ := by
      calc 1 - Real.exp (-b) = ‖(1 : ℂ)‖ - ‖(Real.exp (-b) : ℂ) * ζ‖ := by
            rw [norm_one, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, hζ_norm, mul_one]
        _ ≤ ‖(1 : ℂ) - (Real.exp (-b) : ℂ) * ζ‖ := norm_sub_norm_le _ _
    have hnum_le : 1 - Real.exp (-2 * b) ≤ 2 * (1 - Real.exp (-b)) := by
      have hsq : Real.exp (-2 * b) = Real.exp (-b) * Real.exp (-b) := by
        rw [← Real.exp_add]; congr 1; ring
      have heb_le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le); nlinarith
    have hden_ge := pow_le_pow_left₀ h1eb.le hnorm_ge 2
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
    dsimp only [yukawaModeWeight]
    calc (1 / ((2 * m : ℕ) : ℝ)) * ((1 - Real.exp (-2 * b)) /
          ‖(1 : ℂ) - (Real.exp (-b) : ℂ) * ζ‖ ^ 2)
        ≤ (1 / (2 * (m : ℝ))) * ((2 * (1 - Real.exp (-b))) / (1 - Real.exp (-b)) ^ 2) := by
          rw [h2m]; gcongr
      _ = (1 / (m : ℝ)) * (1 - Real.exp (-b))⁻¹ := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp
  have hcard_ne : Fintype.card { j : Fin d // j ≠ dir } = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let C_mode₁ : ℝ := (1 / (m : ℝ)) * Real.exp 1
  let C_dir₁ : ℝ := Real.exp (2 * (m : ℝ)) / (2 * (m : ℝ))
  let C₁ : ℝ := |a / Real.Gamma s| * (C_dir₁ * C_mode₁ ^ (d - 1))
  have hIoc : IntegrableOn (fun b : ℝ ↦ (a / Real.Gamma s) * b ^ (s - 1) * yukawaWeight b dir i)
      (Ioc 0 1) volume := by
    refine ((intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < s - (d : ℝ) - 1)).1.const_mul C₁).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun b ⟨hb0, hb1⟩ ↦ ?_))
    have hmode_b : ∀ q : Fin (2 * m), yukawaModeWeight b (2 * m) q ≤ C_mode₁ * b⁻¹ := fun q ↦ by
      have hge : b * Real.exp (-1) ≤ 1 - Real.exp (-b) :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb0.le).trans
          one_sub_exp_neg_ge
      have hinv : (1 - Real.exp (-b))⁻¹ ≤ Real.exp 1 * b⁻¹ := by
        simpa [mul_inv, Real.exp_neg, mul_comm] using inv_anti₀ (by positivity) hge
      exact (hmode_le hb0 q).trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq
        (by dsimp only [C_mode₁]; ring))
    have hdir_b : Real.exp (-b) / (1 - Real.exp (-b * (2 * m : ℝ))) ≤ C_dir₁ * b⁻¹ := by
      have hge : (2 * (m : ℝ) * b) * Real.exp (-(2 * (m : ℝ))) ≤
          1 - Real.exp (-b * (2 * m : ℝ)) := by
        simpa [mul_comm, mul_assoc] using (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith : -(2 * (m : ℝ)) ≤ -(2 * (m : ℝ) * b)))
          (by positivity : 0 ≤ 2 * (m : ℝ) * b)).trans one_sub_exp_neg_ge
      refine (div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb0.le))
        (by positivity) hge).trans_eq ?_
      dsimp only [C_dir₁]; rw [Real.exp_neg]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp
    have hw_b : yukawaWeight b dir i ≤ (C_dir₁ * C_mode₁ ^ (d - 1)) * b ^ (-(d : ℝ)) := by
      have hprod_le : (∏ j : { j : Fin d // j ≠ dir }, yukawaModeWeight b (2 * m) (i.1 j).1) ≤
          (C_mode₁ * b⁻¹) ^ (d - 1) := by
        simpa [hcard_ne] using prod_le_pow_nonneg Finset.univ
          (fun j : { j : Fin d // j ≠ dir } ↦ yukawaModeWeight b (2 * m) (i.1 j).1)
          (fun j _ ↦ (yukawaModeWeight_pos hb0 (by omega) _).le) (fun j _ ↦ hmode_b _)
      have hpow_d : (b⁻¹) ^ (d - 1) * b⁻¹ = b ^ (-(d : ℝ)) := by rw [← pow_succ,
        Nat.sub_add_cancel hd, inv_pow, ← Real.rpow_natCast b d, Real.rpow_neg hb0.le]
      exact (mul_le_mul hdir_b hprod_le
        (Finset.prod_nonneg fun j _ ↦ (yukawaModeWeight_pos hb0 (by omega) _).le)
        (by positivity)).trans_eq (by rw [← hpow_d, mul_pow]; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 _),
      abs_of_pos (yukawaWeight_pos hb0 hm dir i)]
    refine (mul_le_mul_of_nonneg_left hw_b (by positivity)).trans_eq ?_
    rw [mul_assoc, mul_left_comm (b ^ (s - 1)), ← Real.rpow_add hb0]; dsimp only [C₁]; ring_nf
  let C_mode₂ : ℝ := (1 / (m : ℝ)) * (1 - Real.exp (-1))⁻¹
  let C_dir₂ : ℝ := (1 - Real.exp (-1))⁻¹
  let C₂ : ℝ := |a / Real.Gamma s| * (C_dir₂ * C_mode₂ ^ (d - 1))
  have hIoi1 : IntegrableOn (fun b : ℝ ↦ (a / Real.Gamma s) * b ^ (s - 1) * yukawaWeight b dir i)
      (Ioi 1) volume := by
    refine ((Real.GammaIntegral_convergent hs).mono_set
      (Ioi_subset_Ioi zero_le_one) |>.const_mul C₂).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun b (hb1 : 1 < b) ↦ ?_))
    have hb0 : 0 < b := zero_lt_one.trans hb1
    have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.2 (by norm_num))
    have hmode_b : ∀ q : Fin (2 * m), yukawaModeWeight b (2 * m) q ≤ C_mode₂ := fun q ↦
      (hmode_le hb0 q).trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ h1e_pos (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1))
        (by positivity))
    have hdir_b : Real.exp (-b) / (1 - Real.exp (-b * (2 * m : ℝ))) ≤ C_dir₂ * Real.exp (-b) := by
      have hge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-b * (2 * m : ℝ)) := by
        refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
        have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
        nlinarith
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le h1e_pos hge).trans_eq
        (by dsimp only [C_dir₂]; ring)
    have hw_b : yukawaWeight b dir i ≤ (C_dir₂ * C_mode₂ ^ (d - 1)) * Real.exp (-b) := by
      have hprod_le : (∏ j : { j : Fin d // j ≠ dir }, yukawaModeWeight b (2 * m) (i.1 j).1) ≤
          C_mode₂ ^ (d - 1) := by
        simpa [hcard_ne] using prod_le_pow_nonneg Finset.univ
          (fun j : { j : Fin d // j ≠ dir } ↦ yukawaModeWeight b (2 * m) (i.1 j).1)
          (fun j _ ↦ (yukawaModeWeight_pos hb0 (by omega) _).le) (fun j _ ↦ hmode_b _)
      exact (mul_le_mul hdir_b hprod_le
        (Finset.prod_nonneg fun j _ ↦ (yukawaModeWeight_pos hb0 (by omega) _).le)
        (by positivity)).trans_eq (by ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 _),
      abs_of_pos (yukawaWeight_pos hb0 hm dir i)]
    exact (mul_le_mul_of_nonneg_left hw_b (by positivity)).trans_eq (by dsimp only [C₂]; ring)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact hIoc.union hIoi1

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {s r : ℝ} (hs : 0 < s) (hr : 1 ≤ r) :
    IntegrableOn (fun b : ℝ ↦ b ^ (s - 1) * Real.exp (-(r * b))) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun b : ℝ ↦ b ^ (s - 1) * Real.exp (-(r * b))) (Ioi 0) :=
    (continuousOn_id.rpow_const fun b (hb : 0 < b) ↦ Or.inl hb.ne').mul
      (continuous_const.mul continuous_id).neg.rexp.continuousOn
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).1.mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun b ⟨hb0, _⟩ ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hb0 _).le
      (Real.exp_le_one_iff.mpr (by nlinarith))
  · refine (Real.GammaIntegral_convergent hs).mono_set (Ioi_subset_Ioi zero_le_one) |>.mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun b (hb1 : 1 < b) ↦ ?_))
    have hb0 : 0 < b := zero_lt_one.trans hb1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 _),
      abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (-b))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (Real.rpow_pos_of_pos hb0 _).le

private lemma integral_rpow_mul_exp_neg_mul_Ioi {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ b : ℝ in Ioi 0, b ^ (s - 1) * Real.exp (-(r * b)) = Real.Gamma s * r ^ (-s) := by
  have h1 : ∫ b : ℝ in Ioi 0, (r * b) ^ (s - 1) * Real.exp (-(r * b)) =
      r⁻¹ * ∫ u : ℝ in Ioi 0, u ^ (s - 1) * Real.exp (-u) := by
    simpa [mul_zero, smul_eq_mul] using
      integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) 0 hr
  have hgam : ∫ u : ℝ in Ioi 0, u ^ (s - 1) * Real.exp (-u) = Real.Gamma s := by
    rw [Real.Gamma_eq_integral hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_comm _ _
  have hscale : ∫ b : ℝ in Ioi 0, (r * b) ^ (s - 1) * Real.exp (-(r * b)) =
      r ^ (s - 1) * ∫ b : ℝ in Ioi 0, b ^ (s - 1) * Real.exp (-(r * b)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) ↦ ?_
    rw [Real.mul_rpow hr.le hb.le, mul_assoc]
  rw [hscale, hgam] at h1
  have hr_ne : r ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  calc ∫ b : ℝ in Ioi 0, b ^ (s - 1) * Real.exp (-(r * b))
      = (r ^ (s - 1))⁻¹ * (r⁻¹ * Real.Gamma s) := by
        rw [← h1, ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
    _ = Real.Gamma s * r ^ (-s) := by
        rw [← Real.rpow_neg hr.le, ← Real.rpow_neg_one, ← mul_assoc, ← Real.rpow_add hr,
          mul_comm _ (Real.Gamma s)]; congr 2; ring

/-- $\ell^1$ power-law interaction `l1PowerKernel d a s` is reflection positive for `0 ≤ a` and
`(d : ℝ) < s`. -/
theorem isReflectionPositiveKernel_l1Power {d ℓ : ℕ} {a s : ℝ} (ha : 0 ≤ a) (hds : (d : ℝ) < s) :
    IsReflectionPositiveKernel d ℓ (l1PowerKernel d a s) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show l1PowerKernel d 0 s = 0 from funext fun z ↦ by simp [l1PowerKernel]]
    exact IsReflectionPositiveKernel.zero d ℓ
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [show l1PowerKernel 0 a s = 0 from funext fun z ↦ by
      simp [l1PowerKernel, Subsingleton.elim z 0]]
    exact IsReflectionPositiveKernel.zero 0 ℓ
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hs : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hds
  refine ⟨fun z ↦ ?_, fun dir z ↦ ?_, summable_l1PowerKernel ha hds, fun m hℓ hm dir cut ↦ ?_⟩
  · simp [l1PowerKernel, neg_eq_zero]
  · have h0 : (Function.update z dir (-z dir) = 0) ↔ (z = 0) :=
      ⟨fun hz ↦ funext fun j ↦ by
          by_cases hj : j = dir
          · subst hj; simpa using congr_fun hz j
          · simpa [hj] using congr_fun hz j,
        fun h ↦ by subst h; ext j; by_cases hj : j = dir <;> simp [hj]⟩
    simp [l1PowerKernel, h0, sum_natAbs_update_neg d dir z]
  · let I₀ := YukawaIndex d m dir
    let : MeasurableSpace I₀ := ⊤
    let W : ℝ → I₀ → ℝ := fun b i ↦ (a / Real.Gamma s) * b ^ (s - 1) * yukawaWeight b dir i
    have hW_int : ∀ i : I₀, IntegrableOn (fun b ↦ W b i) (Ioi 0) volume :=
      yukawaWeight_integrableOn hs hd hds hm dir
    let μ_i : I₀ → Measure (ℝ × I₀) := fun i ↦
      ((volume.restrict (Ioi 0)).withDensity (fun b ↦ ENNReal.ofReal (W b i))).map (fun b ↦ (b, i))
    have hμ_i_fin : ∀ i : I₀, IsFiniteMeasure (μ_i i) := fun i ↦ ⟨by
      have hwd : IsFiniteMeasure
          ((volume.restrict (Ioi 0)).withDensity (fun b ↦ ENNReal.ofReal (W b i))) :=
        ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ];
            exact (hW_int i).lintegral_lt_top⟩
      exact (Measure.map_apply (measurable_id.prodMk measurable_const) MeasurableSet.univ :
        μ_i i Set.univ = _).symm ▸ hwd.measure_univ_lt_top⟩
    let μ : Measure (ℝ × I₀) := ∑ i : I₀, μ_i i
    have hμ_fin : IsFiniteMeasure μ := by
      classical
      have hsf : ∀ S : Finset I₀, IsFiniteMeasure (∑ i ∈ S, μ_i i) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; infer_instance
        | insert a S ha _ => rw [Finset.sum_insert ha]; infer_instance
      exact hsf Finset.univ
    let φ : ℝ × I₀ → TorusHalf d m dir cut → ℝ :=
      fun p x ↦ if 0 < p.1 then yukawaFeature p.1 dir cut p.2 x else 0
    have hφ_meas : ∀ x : TorusHalf d m dir cut, Measurable (fun p : ℝ × I₀ ↦ φ p x) := by
      intro x U hU
      rw [(by ext ⟨b, i⟩; simp : (fun p : ℝ × I₀ ↦ φ p x) ⁻¹' U =
        ⋃ i : I₀, { p : ℝ × I₀ | p.2 = i ∧ φ (p.1, i) x ∈ U })]
      refine MeasurableSet.iUnion fun i ↦ ?_
      have hcont_i : Continuous (fun b : ℝ ↦ yukawaFeature b dir cut i x) := Continuous.mul (by
        by_cases hi2 : i.2 <;> simp only [hi2, ite_true, Bool.false_eq_true, ite_false] <;>
          exact (continuous_neg.mul continuous_const).rexp) continuous_const
      rw [(by ext ⟨b, i'⟩; simp [φ, and_comm] : { p : ℝ × I₀ | p.2 = i ∧ φ (p.1, i) x ∈ U } =
        ((fun b : ℝ ↦ if 0 < b then yukawaFeature b dir cut i x else 0) ⁻¹' U) ×ˢ {i})]
      exact ((Measurable.ite measurableSet_Ioi hcont_i.measurable measurable_const) hU).prod
        (measurableSet_singleton i)
    have hφ_bd : ∀ p x, |φ p x| ≤ 1 := fun ⟨b, i⟩ x ↦ by
      dsimp only [φ]; split_ifs with hb
      · exact abs_yukawaFeature_le_one hb dir cut i x
      · simp
    refine ⟨ℝ × I₀, inferInstance, μ, hμ_fin, φ, hφ_meas, hφ_bd, fun x y ↦ ?_⟩
    have hint_S : ∀ S : Finset I₀,
        Integrable (fun p : ℝ × I₀ ↦ φ p x * φ p y) (∑ i ∈ S, μ_i i) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact (integrable_mul_of_le_one φ hφ_meas hφ_bd x y).add_measure ih
    have hsum_int : ∫ p : ℝ × I₀, φ p x * φ p y ∂μ =
        ∑ i : I₀, ∫ p : ℝ × I₀, φ p x * φ p y ∂(μ_i i) := by
      have hsf : ∀ S : Finset I₀, ∫ p : ℝ × I₀, φ p x * φ p y ∂(∑ i ∈ S, μ_i i) =
          ∑ i ∈ S, ∫ p : ℝ × I₀, φ p x * φ p y ∂(μ_i i) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha,
            integral_add_measure (integrable_mul_of_le_one φ hφ_meas hφ_bd x y) (hint_S S), ih,
            Finset.sum_insert ha]
      exact hsf Finset.univ
    have hW_nn : ∀ (i : I₀) {b : ℝ}, 0 < b → 0 ≤ W b i := fun i b hb ↦
      mul_nonneg (mul_nonneg (div_nonneg ha_pos.le (Real.Gamma_pos_of_pos hs).le)
        (Real.rpow_pos_of_pos hb _).le) (yukawaWeight_pos hb hm dir i).le
    have hterm_i : ∀ i : I₀, (∫ p : ℝ × I₀, φ p x * φ p y ∂(μ_i i)) =
        ∫ b : ℝ in Ioi 0, W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y) := by
      intro i
      have hmap_eq : (∫ p : ℝ × I₀, φ p x * φ p y ∂(μ_i i)) =
          ∫ b : ℝ, φ (b, i) x * φ (b, i) y
            ∂((volume.restrict (Ioi 0)).withDensity (fun b ↦ ENNReal.ofReal (W b i))) :=
        integral_map (measurable_id.prodMk measurable_const).aemeasurable
          ((hφ_meas x).mul (hφ_meas y)).aestronglyMeasurable
      have hW_meas : Measurable (fun b : ℝ ↦ W b i) :=
        (measurable_const.mul (measurable_id.pow_const _)).mul (Measurable.mul
          (measurable_neg.exp.div (measurable_const.sub (measurable_neg.mul measurable_const).exp))
          (Finset.measurable_prod _ fun j _ ↦ measurable_const.mul
            ((measurable_const.sub (measurable_const.mul measurable_id).exp).div
              ((measurable_const.sub (Complex.measurable_ofReal.comp measurable_neg.exp |>.mul
                measurable_const)).norm.pow_const 2))))
      have hwd : (∫ b : ℝ, φ (b, i) x * φ (b, i) y
            ∂((volume.restrict (Ioi 0)).withDensity (fun b ↦ ENNReal.ofReal (W b i)))) =
          ∫ b : ℝ, (ENNReal.ofReal (W b i)).toReal • (φ (b, i) x * φ (b, i) y)
            ∂(volume.restrict (Ioi 0)) :=
        integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hW_meas)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun b : ℝ ↦ φ (b, i) x * φ (b, i) y)
      rw [hmap_eq, hwd]; refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) ↦ ?_
      rw [ENNReal.toReal_ofReal (hW_nn i hb), smul_eq_mul]; simp [φ, hb]
    simp_rw [hterm_i] at hsum_int
    have hint_W_feat : ∀ i : I₀, IntegrableOn
        (fun b : ℝ ↦ W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y))
        (Ioi 0) volume := fun i ↦ by
      refine (hW_int i).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun b (hb : 0 < b) ↦ ?_))
      · have hmx : Measurable (fun b : ℝ ↦ φ (b, i) x) :=
          (hφ_meas x).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ ↦ i)))
        have hmy : Measurable (fun b : ℝ ↦ φ (b, i) y) :=
          (hφ_meas y).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ ↦ i)))
        exact ((hW_int i).1.mul (hmx.mul hmy).aestronglyMeasurable).congr
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun b (hb : 0 < b) ↦ by
            simp only [Pi.mul_apply, φ, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn i hb), abs_mul]
        exact mul_le_of_le_one_right (hW_nn i hb)
          ((mul_le_mul (abs_yukawaFeature_le_one hb dir cut i x)
            (abs_yukawaFeature_le_one hb dir cut i y) (abs_nonneg _) zero_le_one).trans_eq
            (mul_one 1))
    have hsum_feat : (∑ i : I₀, ∫ b : ℝ in Ioi 0,
          W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y)) =
        ∫ b : ℝ in Ioi 0, ∑ i : I₀,
          W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y) := by
      have hsf : ∀ S : Finset I₀, (∑ i ∈ S, ∫ b : ℝ in Ioi 0,
          W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y)) =
          ∫ b : ℝ in Ioi 0, ∑ i ∈ S,
            W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, ih,
            ← integral_add (hint_W_feat a) (integrable_sum_over S fun i _ ↦ hint_W_feat i)]
          exact setIntegral_congr_fun measurableSet_Ioi fun b _ ↦ (Finset.sum_insert (f := fun i ↦
            W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y)) ha).symm
      exact hsf Finset.univ
    rw [hsum_int, hsum_feat]
    let u : TorusSite d (2 * m) := x.1 - torusReflect dir cut y.1
    let w : (Fin d → ℤ) → Fin d → ℤ := fun z j ↦ (u j : ℤ) + ((2 * m : ℕ) : ℤ) * z j
    have hw_ne : ∀ z : Fin d → ℤ, w z ≠ 0 := fun z hz ↦ by
      have hdir_val : ((u dir : ℕ) : ℤ) = (torusHalfCoord dir cut x.1 : ℤ) +
          (torusHalfCoord dir cut y.1 : ℤ) + 1 := mod_cast sub_torusReflect_dir_val dir cut x y
      have hux : (torusHalfCoord dir cut x.1 : ℤ) < (m : ℤ) := mod_cast torusHalf_lt dir cut x
      have huy : (torusHalfCoord dir cut y.1 : ℤ) < (m : ℤ) := mod_cast torusHalf_lt dir cut y
      have h0 : ((u dir : ℕ) : ℤ) + 2 * (m : ℤ) * z dir = 0 := by
        simpa [w, Nat.cast_mul, Nat.cast_ofNat] using congr_fun hz dir
      rcases le_or_gt 0 (z dir) with hz_nn | hz_neg
      · have hmul : 0 ≤ 2 * (m : ℤ) * z dir := mul_nonneg (by positivity) hz_nn; linarith
      · have hmul : 2 * (m : ℤ) * z dir ≤ -2 * (m : ℤ) := by nlinarith
        linarith
    have hw_ge1 : ∀ z : Fin d → ℤ, (1 : ℝ) ≤ ((∑ j : Fin d, (w z j).natAbs : ℕ) : ℝ) := fun z ↦ by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hw_ne z)
      exact_mod_cast Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr hj)
        (Finset.single_le_sum (fun j' _ ↦ Nat.zero_le (w z j').natAbs) (Finset.mem_univ j))
    have hintegrand_eq : ∀ b ∈ Ioi (0 : ℝ),
        (∑ i : I₀, W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y)) =
          ∑' z : Fin d → ℤ, (a / Real.Gamma s) *
            (b ^ (s - 1) * Real.exp (-(((∑ j : Fin d, (w z j).natAbs : ℕ) : ℝ) * b))) := by
      intro b (hb : 0 < b)
      have hsum_eq : (∑ i : I₀,
          W b i * (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y)) =
          (a / Real.Gamma s) * b ^ (s - 1) *
            ∑ i : I₀, yukawaWeight b dir i *
              (yukawaFeature b dir cut i x * yukawaFeature b dir cut i y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [W]; ring
      rw [hsum_eq, ← periodicCoupling_yukawa_eq hb hm dir cut x y, periodicCoupling_def]
      simp only [yukawaKernel, ← tsum_mul_left]; refine tsum_congr fun z ↦ ?_; dsimp only [u, w]
      rw [Nat.cast_sum, mul_comm (∑ j : Fin d, (((((x.1 - torusReflect dir cut y.1) j :
        Fin (2 * m)) : ℤ) + ((2 * m : ℕ) : ℤ) * z j).natAbs : ℝ)) b]
      simp only [one_mul, neg_mul, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hintegrand_eq]
    let g_z : (Fin d → ℤ) → ℝ → ℝ := fun z b ↦
      (a / Real.Gamma s) * (b ^ (s - 1) * Real.exp (-(((∑ j : Fin d, (w z j).natAbs : ℕ) : ℝ) * b)))
    have hgz_nn : ∀ (z : Fin d → ℤ) {b : ℝ}, 0 < b → 0 ≤ g_z z b := fun z b hb ↦
      mul_nonneg (div_nonneg ha_pos.le (Real.Gamma_pos_of_pos hs).le)
        (mul_nonneg (Real.rpow_pos_of_pos hb _).le (Real.exp_pos _).le)
    have hg_meas : ∀ z : Fin d → ℤ, Measurable (fun b : ℝ ↦ ENNReal.ofReal (g_z z b)) := fun z ↦
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_id.pow_const _).mul (measurable_const.mul measurable_id).neg.exp))
    have hg_nn : ∀ z : Fin d → ℤ, ∀ᵐ b ∂(volume.restrict (Ioi 0)), 0 ≤ g_z z b := fun z ↦
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ hb ↦ hgz_nn z hb)
    have hsum_nn : ∀ᵐ b ∂(volume.restrict (Ioi 0)), 0 ≤ ∑' z : Fin d → ℤ, g_z z b :=
      (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun _ hb ↦ tsum_nonneg fun z ↦ hgz_nn z hb)
    have hsum_int_gz : IntegrableOn (fun b : ℝ ↦ ∑' z : Fin d → ℤ, g_z z b) (Ioi 0) volume :=
      Integrable.congr (integrable_sum_over Finset.univ fun i _ ↦ hint_W_feat i)
        ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun b hb ↦ hintegrand_eq b hb))
    have hofReal_tsum : (fun b : ℝ ↦ ENNReal.ofReal (∑' z : Fin d → ℤ, g_z z b)) =ᵐ[
        volume.restrict (Ioi 0)] fun b ↦ ∑' z : Fin d → ℤ, ENNReal.ofReal (g_z z b) :=
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun b (hb : 0 < b) ↦
        ENNReal.ofReal_tsum_of_nonneg (fun z ↦ hgz_nn z hb)
          (((summable_periodicCoupling_of_summable (by omega : 0 < 2 * m)
            (summable_yukawaKernel 1 hb) u).mul_left ((a / Real.Gamma s) * b ^ (s - 1))).congr
            fun z ↦ by
              dsimp only [g_z, yukawaKernel, w]; rw [Nat.cast_sum, mul_comm (∑ j : Fin d,
                (((u j : ℤ) + ((2 * m : ℕ) : ℤ) * z j).natAbs : ℝ)) b]
              simp only [one_mul, neg_mul, mul_assoc]))
    have hlint_eq : ∫⁻ b in Ioi 0, ENNReal.ofReal (∑' z : Fin d → ℤ, g_z z b) =
        ∑' z : Fin d → ℤ, ENNReal.ofReal (l1PowerKernel d a s (w z)) := by
      rw [lintegral_congr_ae hofReal_tsum, lintegral_tsum fun z ↦ (hg_meas z).aemeasurable]
      refine tsum_congr fun z ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi hs (hw_ge1 z)).const_mul (a / Real.Gamma s))
        (hg_nn z)]
      change ENNReal.ofReal (∫ b : ℝ in Ioi 0, (a / Real.Gamma s) *
        (b ^ (s - 1) * Real.exp (-(((∑ j : Fin d, (w z j).natAbs : ℕ) : ℝ) * b)))) = _
      rw [integral_const_mul,
        integral_rpow_mul_exp_neg_mul_Ioi hs (zero_lt_one.trans_le (hw_ge1 z)),
        l1PowerKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hw_ne z))]
      field_simp [(Real.Gamma_pos_of_pos hs).ne']
    have hsumm_l1 : Summable (fun z : Fin d → ℤ ↦ l1PowerKernel d a s (w z)) :=
      summable_periodicCoupling_of_summable (by omega : 0 < 2 * m) (summable_l1PowerKernel ha hds) u
    have hnn_l1 : ∀ z : Fin d → ℤ, 0 ≤ l1PowerKernel d a s (w z) := fun z ↦ by
      dsimp only [l1PowerKernel]; split_ifs <;> positivity
    refine Eq.symm (by
      rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hsum_nn),
        ofReal_integral_eq_lintegral_ofReal hsum_int_gz hsum_nn, hlint_eq,
        ← ENNReal.ofReal_tsum_of_nonneg hnn_l1 hsumm_l1,
        ENNReal.toReal_ofReal (tsum_nonneg hnn_l1), periodicCoupling_def])

end QuantumSpin
