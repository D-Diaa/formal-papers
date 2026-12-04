/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.ResistanceMetricBridge
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.KigamiTraceResistance
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Regular Symmetric Dirichlet Forms and Resolvents on Compact Resistance Spaces

## Main definitions

- `PaperLib.Analysis.kigamiResistanceHarmonicBridge`: explicit global harmonic bridge kernel on a
  resistance space.
- `PaperLib.Analysis.kigamiDirichletDomain`, `PaperLib.Analysis.kigamiDirichletForm`: regular
  symmetric Dirichlet form on a compact Kigami resistance metric space `(K, d, μ)` constructed
  unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Analysis.kigamiResistanceENNReal_clamp_le`, `kigamiResistanceENNReal_unitCutoff_le`,
  `kigamiResistanceENNReal_mul_le`, `continuous_of_kigamiResistanceENNReal_lt_top`: contraction,
  product closure, and continuity for finite-energy functions.
- `PaperLib.Analysis.kigamiResistanceENNReal_harmonicBridge_le`: sharp global energy bound
  for the harmonic bridge via 3-point trace reduction.
- `PaperLib.Analysis.dense_kigamiDirichletDomain`, `kigamiDirichletForm_isRegular`:
  Stone–Weierstrass density, Hilbert completeness, and regularity of the Dirichlet form.
- `PaperLib.Analysis.exists_continuous_resolvent_kigamiDirichletForm`: existence, uniqueness,
  and Euler–Lagrange variational identity for continuous resolvents.

## References

- J. Kigami, *Analysis on Fractals*, Cambridge Tracts in Mathematics 143, Cambridge University
  Press, 2001, Chapter 2, DOI `10.1017/CBO9780511470943`.
- M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., De Gruyter Studies in Mathematics 19, 2011, DOI `10.1515/9783110218091`.
-/

public section

noncomputable section

open Analysis Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.Analysis

/-! ### 1. Contraction, Algebra Closure, and Continuity for `kigamiResistanceENNReal` -/

section ContractionAndAlgebra

private lemma unitCutoff_eq_max_zero_min_one (x : ℝ) :
    unitCutoff x = max 0 (min 1 x) := by
  rw [unitCutoff_def]
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_right hx0, min_eq_right (hx0.trans zero_le_one),
      min_eq_left zero_le_one, max_eq_left hx0]
  · rcases le_total x 1 with hx1 | hx1
    · rw [max_eq_left hx0, min_eq_left hx1, min_eq_right hx1, max_eq_right hx0]
    · rw [max_eq_left (zero_le_one.trans hx1), min_eq_right hx1,
        min_eq_left hx1, max_eq_right zero_le_one]

/-- Unit-interval clamping contracts the extended Kigami resistance energy
`kigamiResistanceENNReal R`. -/
theorem kigamiResistanceENNReal_clamp_le {K : Type*} (R : K → K → ℝ) (f : K → ℝ) :
    kigamiResistanceENNReal R (fun x ↦ max 0 (min 1 (f x))) ≤ kigamiResistanceENNReal R f := by
  rw [kigamiResistanceENNReal_def, kigamiResistanceENNReal_def]
  refine iSup₂_le fun A hA ↦ ?_
  refine le_iSup₂_of_le A hA ?_
  exact ENNReal.ofReal_le_ofReal
    (networkEnergy_clamp_le (traceConductanceWeight R A) (fun a : A ↦ f a.1))

/-- Composition with `Analysis.unitCutoff` contracts `kigamiResistanceENNReal R`. -/
theorem kigamiResistanceENNReal_unitCutoff_le {K : Type*} (R : K → K → ℝ) (f : K → ℝ) :
    kigamiResistanceENNReal R (unitCutoff ∘ f) ≤ kigamiResistanceENNReal R f := by
  simpa only [Function.comp_def, unitCutoff_eq_max_zero_min_one] using
    kigamiResistanceENNReal_clamp_le R f

/-- Additive energy bound: `kigamiResistanceENNReal R (f + g)` is bounded by
`2 * kigamiResistanceENNReal R f + 2 * kigamiResistanceENNReal R g`. -/
theorem kigamiResistanceENNReal_add_le {K : Type*} (R : K → K → ℝ) (f g : K → ℝ) :
    kigamiResistanceENNReal R (f + g) ≤
      2 * kigamiResistanceENNReal R f + 2 * kigamiResistanceENNReal R g := by
  rw [kigamiResistanceENNReal_def]
  refine iSup₂_le fun A hA ↦ ?_
  have hnet : networkEnergy (traceConductanceWeight R A) (fun a : A ↦ (f + g) a.1) ≤
      2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) +
        2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ g a.1) := by
    simp only [networkEnergy_eq_half_sum_sq, Pi.add_apply]
    rw [mul_left_comm 2 (1 / 2), mul_left_comm 2 (1 / 2), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hc : 0 ≤ (traceConductanceWeight R A u v : ℝ) := NNReal.coe_nonneg _
    have hsq : (f u.1 + g u.1 - (f v.1 + g v.1)) ^ 2 ≤
        2 * (f u.1 - f v.1) ^ 2 + 2 * (g u.1 - g v.1) ^ 2 := by
      nlinarith [sq_nonneg ((f u.1 - f v.1) - (g u.1 - g v.1))]
    nlinarith
  have hle1 : ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1)) ≤
      kigamiResistanceENNReal R f := by
    rw [kigamiResistanceENNReal_def]; exact le_iSup₂_of_le A hA le_rfl
  have hle2 : ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ g a.1)) ≤
      kigamiResistanceENNReal R g := by
    rw [kigamiResistanceENNReal_def]; exact le_iSup₂_of_le A hA le_rfl
  refine (ENNReal.ofReal_le_ofReal hnet).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (networkEnergy_nonneg _ _))
      (mul_nonneg (by norm_num) (networkEnergy_nonneg _ _)),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  simpa using add_le_add (mul_le_mul_right hle1 2) (mul_le_mul_right hle2 2)

/-- Product energy bound for bounded functions: if `|f x| ≤ M_f` and `|g x| ≤ M_g` for all
`x : K`, then
`kigamiResistanceENNReal R (f * g) ≤
  ENNReal.ofReal (2 * M_f ^ 2) * kigamiResistanceENNReal R g +
    ENNReal.ofReal (2 * M_g ^ 2) * kigamiResistanceENNReal R f`. -/
theorem kigamiResistanceENNReal_mul_le {K : Type*} (R : K → K → ℝ) {f g : K → ℝ}
    {M_f M_g : ℝ} (hf : ∀ x : K, |f x| ≤ M_f) (hg : ∀ x : K, |g x| ≤ M_g) :
    kigamiResistanceENNReal R (f * g) ≤
      ENNReal.ofReal (2 * M_f ^ 2) * kigamiResistanceENNReal R g +
        ENNReal.ofReal (2 * M_g ^ 2) * kigamiResistanceENNReal R f := by
  rw [kigamiResistanceENNReal_def]
  refine iSup₂_le fun A hA ↦ ?_
  have hnet : networkEnergy (traceConductanceWeight R A) (fun a : A ↦ (f * g) a.1) ≤
      2 * M_f ^ 2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ g a.1) +
        2 * M_g ^ 2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) := by
    simp only [networkEnergy_eq_half_sum_sq, Pi.mul_apply]
    rw [mul_left_comm (2 * M_f ^ 2) (1 / 2), mul_left_comm (2 * M_g ^ 2) (1 / 2), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hc : 0 ≤ (traceConductanceWeight R A u v : ℝ) := NNReal.coe_nonneg _
    have hfu : (f u.1) ^ 2 ≤ M_f ^ 2 :=
      sq_abs (f u.1) ▸ pow_le_pow_left₀ (abs_nonneg _) (hf u.1) 2
    have hgv : (g v.1) ^ 2 ≤ M_g ^ 2 :=
      sq_abs (g v.1) ▸ pow_le_pow_left₀ (abs_nonneg _) (hg v.1) 2
    have hsq1 : (f u.1 * g u.1 - f v.1 * g v.1) ^ 2 ≤
        2 * (f u.1 * (g u.1 - g v.1)) ^ 2 + 2 * (g v.1 * (f u.1 - f v.1)) ^ 2 := by
      rw [show f u.1 * g u.1 - f v.1 * g v.1 =
        f u.1 * (g u.1 - g v.1) + g v.1 * (f u.1 - f v.1) by ring]
      nlinarith [sq_nonneg (f u.1 * (g u.1 - g v.1) - g v.1 * (f u.1 - f v.1))]
    have hsq2 : 2 * (f u.1 * (g u.1 - g v.1)) ^ 2 + 2 * (g v.1 * (f u.1 - f v.1)) ^ 2 ≤
        2 * M_f ^ 2 * (g u.1 - g v.1) ^ 2 + 2 * M_g ^ 2 * (f u.1 - f v.1) ^ 2 := by
      rw [show 2 * (f u.1 * (g u.1 - g v.1)) ^ 2 = 2 * (f u.1) ^ 2 * (g u.1 - g v.1) ^ 2 by ring,
        show 2 * (g v.1 * (f u.1 - f v.1)) ^ 2 = 2 * (g v.1) ^ 2 * (f u.1 - f v.1) ^ 2 by ring]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfu (by norm_num)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgv (by norm_num)) (sq_nonneg _))
    nlinarith [hsq1.trans hsq2]
  have hle_f : ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1)) ≤
      kigamiResistanceENNReal R f := by
    rw [kigamiResistanceENNReal_def]; exact le_iSup₂_of_le A hA le_rfl
  have hle_g : ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ g a.1)) ≤
      kigamiResistanceENNReal R g := by
    rw [kigamiResistanceENNReal_def]; exact le_iSup₂_of_le A hA le_rfl
  refine (ENNReal.ofReal_le_ofReal hnet).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (networkEnergy_nonneg _ _))
      (mul_nonneg (by positivity) (networkEnergy_nonneg _ _)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M_f ^ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M_g ^ 2)]
  exact add_le_add (mul_le_mul_right hle_g _) (mul_le_mul_right hle_f _)

/-- Any function with finite resistance energy `kigamiResistanceENNReal dist f < ⊤` on a Kigami
resistance metric space `(K, d)` is continuous (in fact uniformly continuous). -/
@[fun_prop]
theorem continuous_of_kigamiResistanceENNReal_lt_top {K : Type*} [MetricSpace K]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) {f : K → ℝ}
    (hf : kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  set C : ℝ := (kigamiResistanceENNReal (dist : K → K → ℝ) f).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  refine ⟨ε ^ 2 / (C + 1), div_pos (sq_pos_of_pos hε) (by linarith), fun x hx ↦ ?_⟩
  have hosc := IsKigamiResistanceMetric.sq_sub_le_mul_resistance hd hf x x₀
  have hmul : C * dist x x₀ ≤ (C + 1) * dist x x₀ := by nlinarith [dist_nonneg (x := x) (y := x₀)]
  have hlt : (C + 1) * dist x x₀ < ε ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hx (by linarith : (0 : ℝ) < C + 1)
    rwa [mul_div_cancel₀ _ (by linarith : C + 1 ≠ 0)] at h1
  have hsq : |f x - f x₀| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    linarith
  simpa only [Real.dist_eq] using (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hsq

end ContractionAndAlgebra

/-! ### 2. Global Harmonic Bridge Functions and 3-Point Trace Energy Bound -/

section HarmonicBridge

/-- Global 2-point resistance harmonic bridge function:
`kigamiResistanceHarmonicBridge R x₀ x₁ y = (R x₀ x₁ + R x₀ y - R x₁ y) / (2 * R x₀ x₁)`
for `x₀ ≠ x₁` (and `0` if `x₀ = x₁`). -/
def kigamiResistanceHarmonicBridge {K : Type*} (R : K → K → ℝ) (x₀ x₁ y : K) : ℝ :=
  @ite ℝ (x₀ = x₁) (Classical.propDecidable _) 0
    ((R x₀ x₁ + R x₀ y - R x₁ y) / (2 * R x₀ x₁))

/-- Definitional unfolding of `PaperLib.Analysis.kigamiResistanceHarmonicBridge`. -/
theorem kigamiResistanceHarmonicBridge_def {K : Type*} (R : K → K → ℝ) (x₀ x₁ : K) :
    kigamiResistanceHarmonicBridge R x₀ x₁ = fun y ↦
      @ite ℝ (x₀ = x₁) (Classical.propDecidable _) 0
        ((R x₀ x₁ + R x₀ y - R x₁ y) / (2 * R x₀ x₁)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Analysis.kigamiResistanceHarmonicBridge`. -/
theorem kigamiResistanceHarmonicBridge_apply {K : Type*} (R : K → K → ℝ) (x₀ x₁ y : K) :
    kigamiResistanceHarmonicBridge R x₀ x₁ y =
      @ite ℝ (x₀ = x₁) (Classical.propDecidable _) 0
        ((R x₀ x₁ + R x₀ y - R x₁ y) / (2 * R x₀ x₁)) := by
  rfl

/-- Degenerate harmonic bridge vanishes when the two endpoints coincide. -/
@[simp]
theorem kigamiResistanceHarmonicBridge_self {K : Type*} (R : K → K → ℝ) (x₀ y : K) :
    kigamiResistanceHarmonicBridge R x₀ x₀ y = 0 := by
  classical
  rw [kigamiResistanceHarmonicBridge_apply]
  split_ifs <;> [rfl; contradiction]

/-- Pointwise evaluation formula for the harmonic bridge at distinct endpoints. -/
theorem kigamiResistanceHarmonicBridge_apply_of_ne {K : Type*} (R : K → K → ℝ)
    {x₀ x₁ : K} (hne : x₀ ≠ x₁) (y : K) :
    kigamiResistanceHarmonicBridge R x₀ x₁ y =
      (R x₀ x₁ + R x₀ y - R x₁ y) / (2 * R x₀ x₁) := by
  classical
  rw [kigamiResistanceHarmonicBridge_apply]
  split_ifs <;> [contradiction; rfl]

/-- Left endpoint value: `kigamiResistanceHarmonicBridge R x₀ x₁ x₀ = 0` for any
`IsKigamiResistanceMetric R`. -/
theorem kigamiResistanceHarmonicBridge_left {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) (x₀ x₁ : K) :
    kigamiResistanceHarmonicBridge R x₀ x₁ x₀ = 0 := by
  classical
  rw [kigamiResistanceHarmonicBridge_apply]
  split_ifs with h
  · rfl
  · have h0 : R x₀ x₀ = 0 := (IsKigamiResistanceMetric.eq_zero_iff hR x₀ x₀).mpr rfl
    have hsym : R x₁ x₀ = R x₀ x₁ := IsKigamiResistanceMetric.symm hR x₁ x₀
    rw [h0, hsym, add_zero, sub_self, zero_div]

/-- Right endpoint value: `kigamiResistanceHarmonicBridge R x₀ x₁ x₁ = 1` whenever `x₀ ≠ x₁` and
`IsKigamiResistanceMetric R`. -/
theorem kigamiResistanceHarmonicBridge_right {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {x₀ x₁ : K} (hne : x₀ ≠ x₁) :
    kigamiResistanceHarmonicBridge R x₀ x₁ x₁ = 1 := by
  classical
  rw [kigamiResistanceHarmonicBridge_apply_of_ne R hne]
  have h1 : R x₁ x₁ = 0 := (IsKigamiResistanceMetric.eq_zero_iff hR x₁ x₁).mpr rfl
  have hpos : 0 < R x₀ x₁ := (isKigamiResistanceMetric_def R ▸ hR).2.2.1 x₀ x₁ hne
  rw [h1, sub_zero, ← two_mul, div_self (by positivity)]

/-- Continuity of `kigamiResistanceHarmonicBridge dist x₀ x₁` on any pseudometric space. -/
@[fun_prop]
theorem continuous_kigamiResistanceHarmonicBridge {K : Type*} [PseudoMetricSpace K]
    (x₀ x₁ : K) :
    Continuous (kigamiResistanceHarmonicBridge (dist : K → K → ℝ) x₀ x₁) := by
  classical
  rw [kigamiResistanceHarmonicBridge_def]
  by_cases h : x₀ = x₁
  · simp only [h, ↓reduceIte]
    exact continuous_const
  · simp only [h, ↓reduceIte]
    fun_prop

private lemma networkEnergy_traceConductanceWeight_mono {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {A B : Finset K} (hA : A.Nonempty) (hAB : A ⊆ B)
    (f : K → ℝ) :
    networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) ≤
      networkEnergy (traceConductanceWeight R B) (fun b : B ↦ f b.1) := by
  classical
  have hB : B.Nonempty := hA.mono hAB
  have _ : Nonempty A := Finset.Nonempty.coe_sort hA
  have _ : Nonempty B := Finset.Nonempty.coe_sort hB
  let wB := traceConductanceWeight R B
  have hspecB := traceConductanceWeight_spec hR hB
  have hwB_conn : ∀ x y : B, x ≠ y → 0 < effectiveConductance wB {x} {y} :=
    fun x y h ↦ (hspecB.2 x y h).1
  let incl : A ↪ B :=
    ⟨fun a ↦ ⟨a.1, hAB a.2⟩, fun a₁ a₂ h ↦ Subtype.ext (congrArg (Subtype.val : B → K) h)⟩
  let A_sub : Finset B := A.attach.map incl
  have hA_sub : A_sub.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA
    exact ⟨⟨a₀, hAB ha₀⟩, Finset.mem_map.mpr ⟨⟨a₀, ha₀⟩, Finset.mem_attach A ⟨a₀, ha₀⟩, rfl⟩⟩
  let e : A ≃ A_sub :=
    { toFun := fun a ↦ ⟨incl a, Finset.mem_map.mpr ⟨a, Finset.mem_attach A a, rfl⟩⟩
      invFun := fun s ↦ ⟨s.1.1, by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp s.2
        exact (congrArg Subtype.val ha) ▸ a.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let w_sub : A_sub → A_sub → ℝ≥0 := traceWeight wB A_sub
  let w_pull : A → A → ℝ≥0 := fun a b ↦ w_sub (e a) (e b)
  have hw_sub_zero : IsZeroDiagConductance w_sub :=
    isZeroDiagConductance_traceWeight hspecB.1 hwB_conn hA_sub
  have hw_pull_zero : IsZeroDiagConductance w_pull := by
    rw [isZeroDiagConductance_iff] at hw_sub_zero ⊢
    exact ⟨isConductanceNetwork_iff.mpr fun a b ↦
      (isConductanceNetwork_iff.mp hw_sub_zero.1) (e a) (e b),
      fun a ↦ hw_sub_zero.2 (e a)⟩
  have henergy_pull : ∀ φ : A → ℝ,
      networkEnergy w_pull φ = networkEnergy w_sub (fun s : A_sub ↦ φ (e.symm s)) := fun φ ↦ by
    simp only [networkEnergy_eq_half_sum_sq]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [w_pull]
  have hcond_pull : ∀ a b : A,
      effectiveConductance w_pull {a} {b} = effectiveConductance w_sub {e a} {e b} := fun a b ↦ by
    rw [effectiveConductance_def, effectiveConductance_def]
    congr 1
    ext r
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      have hφ' := mem_voltageSet_iff.mp hφ
      refine ⟨fun s ↦ φ (e.symm s), mem_voltageSet_iff.mpr ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩,
        (henergy_pull φ).symm⟩
      · rw [Set.mem_singleton_iff.mp hs, e.symm_apply_apply]; exact hφ'.1 a rfl
      · rw [Set.mem_singleton_iff.mp hs, e.symm_apply_apply]; exact hφ'.2 b rfl
    · rintro ⟨ψ, hψ, rfl⟩
      have hψ' := mem_voltageSet_iff.mp hψ
      refine ⟨fun a' ↦ ψ (e a'), mem_voltageSet_iff.mpr ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_⟩, ?_⟩
      · rw [Set.mem_singleton_iff.mp ha']; exact hψ'.1 (e a) rfl
      · rw [Set.mem_singleton_iff.mp hb']; exact hψ'.2 (e b) rfl
      · rw [henergy_pull]
        congr 1
  have hw_pull_realizes : ∀ a b : A, a ≠ b →
      0 < effectiveConductance w_pull {a} {b} ∧ R a.1 b.1 = effectiveResistance w_pull a b := by
    intro a b hab
    have heab : e a ≠ e b := fun h ↦ hab (e.injective h)
    have hpos_sub : 0 < effectiveConductance w_sub {e a} {e b} := by
      rw [effectiveConductance_traceWeight_eq hspecB.1 hwB_conn hA_sub heab]
      exact hwB_conn (e a).1 (e b).1 fun h ↦ heab (Subtype.ext h)
    refine ⟨(hcond_pull a b).symm ▸ hpos_sub, ?_⟩
    rw [effectiveResistance_def, hcond_pull a b, ← effectiveResistance_def,
      effectiveResistance_traceWeight_eq hspecB.1 hwB_conn hA_sub (e a) (e b),
      ← (hspecB.2 (e a).1 (e b).1 fun h ↦ heab (Subtype.ext h)).2]
    rfl
  have hw_eq : traceConductanceWeight R A = w_pull :=
    (eq_traceConductanceWeight_of_realizes hR hA hw_pull_zero hw_pull_realizes).symm
  rw [hw_eq, henergy_pull]
  have hfun_eq : (fun s : A_sub ↦ f (e.symm s).1) = fun s : A_sub ↦ f s.1.1 := by
    ext s; rfl
  rw [hfun_eq, show w_sub = traceWeight wB A_sub from rfl,
    networkEnergy_traceWeight_eq hspecB.1 hwB_conn hA_sub (fun b : B ↦ f b.1)]
  exact networkEnergy_harmonicExtension_le hwB_conn (Finset.coe_nonempty.mpr hA_sub) fun _ _ ↦ rfl

private lemma three_point_sum {V : Type*} [Fintype V] [DecidableEq V] {p₀ p₁ p₂ : V}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (huniv : (Finset.univ : Finset V) = {p₀, p₁, p₂}) (φ : V → ℝ) :
    ∑ v : V, φ v = φ p₀ + φ p₁ + φ p₂ := by
  rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  ring

private lemma three_point_networkDirichlet {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ≥0} (hw_zero : IsZeroDiagConductance w) {p₀ p₁ p₂ : V}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (huniv : (Finset.univ : Finset V) = {p₀, p₁, p₂}) (f g : V → ℝ) :
    networkDirichlet w f g =
      (w p₀ p₁ : ℝ) * (f p₀ - f p₁) * (g p₀ - g p₁) +
      (w p₀ p₂ : ℝ) * (f p₀ - f p₂) * (g p₀ - g p₂) +
      (w p₁ p₂ : ℝ) * (f p₁ - f p₂) * (g p₁ - g p₂) := by
  have hw' := isZeroDiagConductance_iff.mp hw_zero
  rw [networkDirichlet_def]
  simp_rw [three_point_sum h01 h02 h12 huniv]
  rw [hw'.2 p₀, hw'.2 p₁, hw'.2 p₂, hw'.1.symm p₁ p₀, hw'.1.symm p₂ p₀, hw'.1.symm p₂ p₁]
  simp only [NNReal.coe_zero, sub_self, mul_zero]
  ring

private lemma three_point_networkEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ≥0} (hw_zero : IsZeroDiagConductance w) {p₀ p₁ p₂ : V}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (huniv : (Finset.univ : Finset V) = {p₀, p₁, p₂}) (f : V → ℝ) :
    networkEnergy w f =
      (w p₀ p₁ : ℝ) * (f p₀ - f p₁) ^ 2 +
      (w p₀ p₂ : ℝ) * (f p₀ - f p₂) ^ 2 +
      (w p₁ p₂ : ℝ) * (f p₁ - f p₂) ^ 2 := by
  rw [networkEnergy_def, three_point_networkDirichlet hw_zero h01 h02 h12 huniv f f]
  ring

private lemma three_point_effectiveResistance_and_harmonic {V : Type*} [Fintype V]
    [DecidableEq V] {w : V → V → ℝ≥0} (hw_zero : IsZeroDiagConductance w)
    (hw_conn : ∀ a b : V, a ≠ b → 0 < effectiveConductance w {a} {b})
    {p₀ p₁ p₂ : V} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (huniv : (Finset.univ : Finset V) = {p₀, p₁, p₂})
    (h : V → ℝ) (hh0 : h p₀ = 0) (hh1 : h p₁ = 1)
    (hh_harm : IsHarmonicOn w {p₀, p₁} (fun v ↦ if v = p₁ then (1 : ℝ) else 0) h) :
    h p₂ =
      (effectiveResistance w p₀ p₁ + effectiveResistance w p₀ p₂ - effectiveResistance w p₁ p₂) /
        (2 * effectiveResistance w p₀ p₁) := by
  let c01 : ℝ := w p₀ p₁
  let c02 : ℝ := w p₀ p₂
  let c12 : ℝ := w p₁ p₂
  let S : ℝ := c01 * c02 + c01 * c12 + c02 * c12
  have heff_perm : ∀ {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (Finset.univ : Finset V) = {a, b, c} →
      0 < (w a c : ℝ) + (w b c : ℝ) ∧
      effectiveConductance w {a} {b} =
        ((w a b : ℝ) * (w a c : ℝ) + (w a b : ℝ) * (w b c : ℝ) + (w a c : ℝ) * (w b c : ℝ)) /
          ((w a c : ℝ) + (w b c : ℝ)) := by
    intro a b c hab hac hbc huniv_abc
    let δ : V → ℝ := fun v ↦ if v = c then 1 else 0
    have hδ_mem : δ ∈ voltageSet {c} {a} := by
      rw [mem_voltageSet_iff]
      exact ⟨fun v hv ↦ by simp [δ, Set.mem_singleton_iff.mp hv],
        fun v hv ↦ by simp [δ, Set.mem_singleton_iff.mp hv, hac]⟩
    have hδ_en : networkEnergy w δ = (w a c : ℝ) + (w b c : ℝ) := by
      rw [three_point_networkEnergy hw_zero hab hac hbc huniv_abc]
      simp [δ, hac, hbc]
    have hsum_pos : 0 < (w a c : ℝ) + (w b c : ℝ) :=
      (hw_conn c a hac.symm).trans_le ((effectiveConductance_le_networkEnergy w hδ_mem).trans_eq
        hδ_en)
    let cab : ℝ := w a b
    let cac : ℝ := w a c
    let cbc : ℝ := w b c
    let Sabc : ℝ := cab * cac + cab * cbc + cac * cbc
    have hval_le : ∀ φ ∈ voltageSet {a} {b}, Sabc / (cac + cbc) ≤ networkEnergy w φ := by
      intro φ hφ
      have hφ' := mem_voltageSet_iff.mp hφ
      have hfa : φ a = 1 := hφ'.1 a rfl
      have hfb : φ b = 0 := hφ'.2 b rfl
      rw [three_point_networkEnergy hw_zero hab hac hbc huniv_abc, hfa, hfb]
      change Sabc / (cac + cbc) ≤ cab * (1 - 0) ^ 2 + cac * (1 - φ c) ^ 2 + cbc * (0 - φ c) ^ 2
      rw [div_le_iff₀ hsum_pos]
      nlinarith [sq_nonneg ((cac + cbc) * φ c - cac)]
    let φ₀ : V → ℝ := fun v ↦ if v = a then 1 else if v = b then 0 else cac / (cac + cbc)
    have hφ₀_mem : φ₀ ∈ voltageSet {a} {b} := by
      rw [mem_voltageSet_iff]
      exact ⟨fun v hv ↦ by simp [φ₀, Set.mem_singleton_iff.mp hv],
        fun v hv ↦ by simp [φ₀, Set.mem_singleton_iff.mp hv, hab.symm]⟩
    have hφ₀_en : networkEnergy w φ₀ = Sabc / (cac + cbc) := by
      rw [three_point_networkEnergy hw_zero hab hac hbc huniv_abc]
      have hφa : φ₀ a = 1 := by simp [φ₀]
      have hφb : φ₀ b = 0 := by simp [φ₀, hab.symm]
      have hφc : φ₀ c = cac / (cac + cbc) := by simp [φ₀, hac.symm, hbc.symm]
      rw [hφa, hφb, hφc]
      change cab * (1 - 0) ^ 2 + cac * (1 - cac / (cac + cbc)) ^ 2 +
        cbc * (0 - cac / (cac + cbc)) ^ 2 = Sabc / (cac + cbc)
      have hne : cac + cbc ≠ 0 := hsum_pos.ne'
      rw [one_sub_div hne, zero_sub, neg_sq, div_pow, div_pow]
      dsimp only [Sabc]
      field_simp [hne]
      ring
    have heff_eq : effectiveConductance w {a} {b} = Sabc / (cac + cbc) := by
      rw [effectiveConductance_def]
      refine le_antisymm ?_ (le_csInf ((voltageSet_nonempty (Set.disjoint_singleton.mpr hab)).image
        _) (by rintro _ ⟨φ, hφ, rfl⟩; exact hval_le φ hφ))
      exact (csInf_le (bddBelow_image_networkEnergy w _) ⟨φ₀, hφ₀_mem, rfl⟩).trans_eq hφ₀_en
    exact ⟨hsum_pos, heff_eq⟩
  have hperm01 := heff_perm h01 h02 h12 huniv
  have huniv02 : (Finset.univ : Finset V) = {p₀, p₂, p₁} := by
    rw [huniv]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hperm02 := heff_perm h02 h01 h12.symm huniv02
  have huniv12 : (Finset.univ : Finset V) = {p₁, p₂, p₀} := by
    rw [huniv]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hperm12 := heff_perm h12 h01.symm h02.symm huniv12
  have hS02 : (w p₀ p₂ : ℝ) * (w p₀ p₁ : ℝ) + (w p₀ p₂ : ℝ) * (w p₂ p₁ : ℝ) +
      (w p₀ p₁ : ℝ) * (w p₂ p₁ : ℝ) = S := by
    have hsym := congrArg NNReal.toReal ((isZeroDiagConductance_iff.mp hw_zero).1.symm p₂ p₁)
    dsimp only [S, c01, c02, c12] at *; rw [hsym]; ring
  have hS12 : (w p₁ p₂ : ℝ) * (w p₁ p₀ : ℝ) + (w p₁ p₂ : ℝ) * (w p₂ p₀ : ℝ) +
      (w p₁ p₀ : ℝ) * (w p₂ p₀ : ℝ) = S := by
    have hs1 := congrArg NNReal.toReal ((isZeroDiagConductance_iff.mp hw_zero).1.symm p₁ p₀)
    have hs2 := congrArg NNReal.toReal ((isZeroDiagConductance_iff.mp hw_zero).1.symm p₂ p₀)
    dsimp only [S, c01, c02, c12] at *; rw [hs1, hs2]; ring
  have hsum02 : (w p₀ p₁ : ℝ) + (w p₂ p₁ : ℝ) = c01 + c12 := by
    have hsym := congrArg NNReal.toReal ((isZeroDiagConductance_iff.mp hw_zero).1.symm p₂ p₁)
    dsimp only [c01, c12] at *; rw [hsym]
  have hsum12 : (w p₁ p₀ : ℝ) + (w p₂ p₀ : ℝ) = c01 + c02 := by
    have hs1 := congrArg NNReal.toReal ((isZeroDiagConductance_iff.mp hw_zero).1.symm p₁ p₀)
    have hs2 := congrArg NNReal.toReal ((isZeroDiagConductance_iff.mp hw_zero).1.symm p₂ p₀)
    dsimp only [c01, c02] at *; rw [hs1, hs2]
  have hpos02_12 : 0 < c02 + c12 := hperm01.1
  have hS_pos : 0 < S := by
    have heff_pos := hw_conn p₀ p₁ h01
    rw [hperm01.2] at heff_pos
    exact (div_pos_iff_of_pos_right hpos02_12).mp heff_pos
  have hR01 : effectiveResistance w p₀ p₁ = (c02 + c12) / S := by
    rw [effectiveResistance_def, hperm01.2, inv_div]
  have hR02 : effectiveResistance w p₀ p₂ = (c01 + c12) / S := by
    rw [effectiveResistance_def, hperm02.2, hS02, hsum02, inv_div]
  have hR12 : effectiveResistance w p₁ p₂ = (c01 + c02) / S := by
    rw [effectiveResistance_def, hperm12.2, hS12, hsum12, inv_div]
  let g : V → ℝ := fun v ↦ if v = p₂ then 1 else 0
  have hg_van : ∀ a ∈ ({p₀, p₁} : Set V), g a = 0 := by
    rintro a (rfl | ha) <;> [simp [g, h02]; simp [g, Set.mem_singleton_iff.mp ha, h12]]
  have hdir0 : networkDirichlet w g h = 0 := hh_harm.2 g hg_van
  rw [three_point_networkDirichlet hw_zero h01 h02 h12 huniv g h, hh0, hh1] at hdir0
  simp only [g, h02, h12, ↓reduceIte] at hdir0
  have hhp2 : h p₂ = c12 / (c02 + c12) := by rw [eq_div_iff hpos02_12.ne']; linarith
  rw [hhp2, hR01, hR02, hR12]
  field_simp [hS_pos.ne', hpos02_12.ne']; ring

/-- Global energy upper bound for `kigamiResistanceHarmonicBridge`:
for any `IsKigamiResistanceMetric R` and distinct points `x₀ ≠ x₁`,
`kigamiResistanceENNReal R (kigamiResistanceHarmonicBridge R x₀ x₁) ≤ ENNReal.ofReal (1 / R x₀ x₁)`.
-/
theorem kigamiResistanceENNReal_harmonicBridge_le {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {x₀ x₁ : K} (hne : x₀ ≠ x₁) :
    kigamiResistanceENNReal R (kigamiResistanceHarmonicBridge R x₀ x₁) ≤
      ENNReal.ofReal (1 / R x₀ x₁) := by
  classical
  rw [kigamiResistanceENNReal_def]
  refine iSup₂_le fun A hA ↦ ?_
  let A' : Finset K := insert x₀ (insert x₁ A)
  have hx₀A' : x₀ ∈ A' := Finset.mem_insert_self x₀ _
  have hx₁A' : x₁ ∈ A' := Finset.mem_insert_of_mem (Finset.mem_insert_self x₁ A)
  have hAA' : A ⊆ A' := fun a ha ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
  have hA' : A'.Nonempty := ⟨x₀, hx₀A'⟩
  have _ : Nonempty A' := Finset.Nonempty.coe_sort hA'
  let w' := traceConductanceWeight R A'
  have hspec' := traceConductanceWeight_spec hR hA'
  have hw'_conn : ∀ a b : A', a ≠ b → 0 < effectiveConductance w' {a} {b} :=
    fun a b hab ↦ (hspec'.2 a b hab).1
  let a₀ : A' := ⟨x₀, hx₀A'⟩
  let a₁ : A' := ⟨x₁, hx₁A'⟩
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ hne (congrArg Subtype.val h)
  let S : Set A' := {a₀, a₁}
  have hS : S.Nonempty := ⟨a₀, Set.mem_insert a₀ _⟩
  let u₀ : A' → ℝ := fun a ↦ if a = a₁ then 1 else 0
  let φ : A' → ℝ := harmonicExtension w' S u₀
  have hφ0 : φ a₀ = 0 := by
    have hm := harmonicExtension_mem hw'_conn hS u₀ (Set.mem_insert a₀ _)
    simpa [φ, u₀, ha₀₁] using hm
  have hφ1 : φ a₁ = 1 := by
    have hm := harmonicExtension_mem hw'_conn hS u₀
      (Set.mem_insert_of_mem a₀ (Set.mem_singleton a₁))
    simpa [φ, u₀] using hm
  have hφ_eq : ∀ a : A', φ a = kigamiResistanceHarmonicBridge R x₀ x₁ a.1 := by
    intro a
    by_cases ha0 : a = a₀
    · subst ha0; rw [hφ0, kigamiResistanceHarmonicBridge_left hR x₀ x₁]
    by_cases ha1 : a = a₁
    · subst ha1; rw [hφ1, kigamiResistanceHarmonicBridge_right hR hne]
    let B : Finset A' := {a₀, a₁, a}
    have hB : B.Nonempty := ⟨a₀, by simp [B]⟩
    have _ : Nonempty B := Finset.Nonempty.coe_sort hB
    let p₀ : B := ⟨a₀, by simp [B]⟩
    let p₁ : B := ⟨a₁, by simp [B]⟩
    let p₂ : B := ⟨a, by simp [B]⟩
    have hp01 : p₀ ≠ p₁ := fun h ↦ ha₀₁ (congrArg Subtype.val h)
    have hp02 : p₀ ≠ p₂ := fun h ↦ ha0 (congrArg Subtype.val h).symm
    have hp12 : p₁ ≠ p₂ := fun h ↦ ha1 (congrArg Subtype.val h).symm
    have hunivB : (Finset.univ : Finset B) = {p₀, p₁, p₂} := by
      ext ⟨b, hb⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff, B] at hb ⊢
      exact hb
    let wB := traceWeight w' B
    have hwB_zero : IsZeroDiagConductance wB :=
      isZeroDiagConductance_traceWeight hspec'.1 hw'_conn hB
    have hwB_conn : ∀ x y : B, x ≠ y → 0 < effectiveConductance wB {x} {y} := fun x y hxy ↦ by
      rw [effectiveConductance_traceWeight_eq hspec'.1 hw'_conn hB hxy]
      exact hw'_conn x.1 y.1 fun h ↦ hxy (Subtype.ext h)
    let uB : B → ℝ := fun b ↦ if b = p₁ then 1 else 0
    let hB_ext : B → ℝ := harmonicExtension wB {p₀, p₁} uB
    let φB : B → ℝ := fun b ↦ φ b.1
    have hhB_harm : IsHarmonicOn wB {p₀, p₁} uB hB_ext :=
      harmonicExtension_spec hwB_conn ⟨p₀, Set.mem_insert p₀ _⟩ uB
    have hhB0 : hB_ext p₀ = 0 := by
      have hm := hhB_harm.1 p₀ (Set.mem_insert p₀ _)
      simpa [uB, hp01] using hm
    have hhB1 : hB_ext p₁ = 1 := by
      have hm := hhB_harm.1 p₁ (Set.mem_insert_of_mem p₀ (Set.mem_singleton p₁))
      simpa [uB] using hm
    have hφ_harmB : harmonicExtension w' (B : Set A') φ = φ := by
      refine (eq_harmonicExtension_of_isHarmonicOn hw'_conn (Finset.coe_nonempty.mpr hB)
        ⟨fun _ _ ↦ rfl, fun g hg ↦ ?_⟩).symm
      refine (harmonicExtension_spec hw'_conn hS u₀).2 g ?_
      rintro z (rfl | hz)
      · exact hg a₀ (by simp [B])
      · rw [Set.mem_singleton_iff.mp hz]; exact hg a₁ (by simp [B])
    have hE_φB : networkEnergy wB φB = networkEnergy w' φ := by
      change networkEnergy (traceWeight w' B) (fun b : B ↦ φ b.1) = _
      rw [networkEnergy_traceWeight_eq hspec'.1 hw'_conn hB φ, hφ_harmB]
    let lift_hB : A' → ℝ :=
      harmonicExtension w' (B : Set A') (fun b ↦ if hb : b ∈ B then hB_ext ⟨b, hb⟩ else 0)
    have hE_hB : networkEnergy wB hB_ext = networkEnergy w' lift_hB := by
      have h1 := networkEnergy_traceWeight_eq hspec'.1 hw'_conn hB
        (fun b ↦ if hb : b ∈ B then hB_ext ⟨b, hb⟩ else 0)
      have hsub : (fun b : B ↦ if hb : b.1 ∈ B then hB_ext ⟨b.1, hb⟩ else 0) = hB_ext := by
        ext b; simp [b.2]
      rwa [hsub] at h1
    have hφ_le_lift : networkEnergy w' φ ≤ networkEnergy w' lift_hB := by
      refine networkEnergy_harmonicExtension_le hw'_conn hS ?_
      rintro z (rfl | hz)
      · have hm := harmonicExtension_mem hw'_conn (Finset.coe_nonempty.mpr hB)
          (fun b ↦ if hb : b ∈ B then hB_ext ⟨b, hb⟩ else 0) (by simp [B] : a₀ ∈ (B : Set A'))
        have ha₀B : a₀ ∈ B := by simp [B]
        simp only [ha₀B, ↓reduceDIte] at hm
        simpa [lift_hB, p₀, hhB0, u₀, ha₀₁] using hm
      · rw [Set.mem_singleton_iff.mp hz]
        have hm := harmonicExtension_mem hw'_conn (Finset.coe_nonempty.mpr hB)
          (fun b ↦ if hb : b ∈ B then hB_ext ⟨b, hb⟩ else 0) (by simp [B] : a₁ ∈ (B : Set A'))
        have ha₁B : a₁ ∈ B := by simp [B]
        simp only [ha₁B, ↓reduceDIte] at hm
        simpa [lift_hB, p₁, hhB1, u₀] using hm
    have hpyth := networkEnergy_eq_add_harmonicExtension hwB_conn
      (A := ({p₀, p₁} : Set B)) ⟨p₀, Set.mem_insert p₀ _⟩
      (u := uB) (f := φB) (by
        rintro z (rfl | hz)
        · simp [φB, p₀, hφ0, uB, hp01]
        · rw [Set.mem_singleton_iff.mp hz]; simp [φB, p₁, hφ1, uB])
    have hen_diff0 : networkEnergy wB (φB - hB_ext) = 0 := by
      have hnn := networkEnergy_nonneg wB (φB - hB_ext)
      change networkEnergy wB φB = networkEnergy wB hB_ext + networkEnergy wB (φB - hB_ext) at hpyth
      linarith
    obtain ⟨r, hr⟩ := (networkEnergy_eq_zero_iff_const hwB_conn _).mp hen_diff0
    have hr0 : r = 0 := by
      have hp0 := congr_fun hr p₀
      have h0 : (φB - hB_ext) p₀ = 0 := by
        change φ p₀.1 - hB_ext p₀ = 0
        dsimp only [p₀]
        rw [hφ0, hhB0, sub_self]
      linarith
    have hφ_eq_hB : φ a = hB_ext p₂ := by
      have hp2 := congr_fun hr p₂
      rw [hr0] at hp2
      exact sub_eq_zero.mp hp2
    rw [hφ_eq_hB, three_point_effectiveResistance_and_harmonic hwB_zero hwB_conn hp01 hp02 hp12
      hunivB hB_ext hhB0 hhB1 hhB_harm,
      effectiveResistance_traceWeight_eq hspec'.1 hw'_conn hB p₀ p₁,
      effectiveResistance_traceWeight_eq hspec'.1 hw'_conn hB p₀ p₂,
      effectiveResistance_traceWeight_eq hspec'.1 hw'_conn hB p₁ p₂,
      ← (hspec'.2 a₀ a₁ ha₀₁).2, ← (hspec'.2 a₀ a (Ne.symm ha0)).2,
      ← (hspec'.2 a₁ a (Ne.symm ha1)).2,
      kigamiResistanceHarmonicBridge_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have h1_sub : ∀ ψ : A' → ℝ, networkEnergy w' (fun a ↦ 1 - ψ a) = networkEnergy w' ψ := fun ψ ↦ by
    rw [networkEnergy_def, show (fun a : A' ↦ 1 - ψ a) = fun a ↦ ((-1 : ℝ) • ψ) a + 1 from by
        ext a; simp; ring,
      networkDirichlet_add_const_left, networkDirichlet_add_const_right,
      networkDirichlet_smul_left, networkDirichlet_smul_right, ← networkEnergy_def]
    ring
  have hE_φ : networkEnergy w' φ = 1 / R x₀ x₁ := by
    let ψ : A' → ℝ := fun a ↦ 1 - φ a
    have hψ_mem : ψ ∈ voltageSet {a₀} {a₁} := by
      rw [mem_voltageSet_iff]
      exact ⟨fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; simp [ψ, hφ0],
        fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; simp [ψ, hφ1]⟩
    have heff_le : effectiveConductance w' {a₀} {a₁} ≤ networkEnergy w' φ :=
      (effectiveConductance_le_networkEnergy w' hψ_mem).trans_eq (h1_sub φ)
    have hle_eff : networkEnergy w' φ ≤ effectiveConductance w' {a₀} {a₁} := by
      rw [effectiveConductance_def]
      refine le_csInf ((voltageSet_nonempty (Set.disjoint_singleton.mpr ha₀₁)).image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hg' := mem_voltageSet_iff.mp hg
      rw [← h1_sub g]
      refine networkEnergy_harmonicExtension_le hw'_conn hS ?_
      rintro z (rfl | hz)
      · simp [hg'.1 a₀ rfl, u₀, ha₀₁]
      · rw [Set.mem_singleton_iff.mp hz]; simp [hg'.2 a₁ rfl, u₀]
    rw [le_antisymm hle_eff heff_le, one_div, (hspec'.2 a₀ a₁ ha₀₁).2, effectiveResistance_def,
      inv_inv]
  have hmono := networkEnergy_traceConductanceWeight_mono hR hA hAA'
    (kigamiResistanceHarmonicBridge R x₀ x₁)
  have hfun_A' : (fun a : A' ↦ kigamiResistanceHarmonicBridge R x₀ x₁ a.1) = φ :=
    funext fun a ↦ (hφ_eq a).symm
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    networkEnergy (traceConductanceWeight R A)
        (fun a : A ↦ kigamiResistanceHarmonicBridge R x₀ x₁ a.1)
        ≤ networkEnergy w' (fun a : A' ↦ kigamiResistanceHarmonicBridge R x₀ x₁ a.1) := hmono
    _ = networkEnergy w' φ := by rw [hfun_A']
    _ = 1 / R x₀ x₁ := hE_φ

/-- Finiteness of resistance energy of `kigamiResistanceHarmonicBridge R x₀ x₁` for all
`x₀, x₁ : K`. -/
theorem kigamiResistanceENNReal_harmonicBridge_lt_top {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) (x₀ x₁ : K) :
    kigamiResistanceENNReal R (kigamiResistanceHarmonicBridge R x₀ x₁) < ⊤ := by
  by_cases hne : x₀ = x₁
  · subst hne
    have h0 : kigamiResistanceHarmonicBridge R x₀ x₀ = fun _ ↦ 0 := by ext y; simp
    rw [h0, kigamiResistanceENNReal_const]
    exact ENNReal.zero_lt_top
  · exact (kigamiResistanceENNReal_harmonicBridge_le hR hne).trans_lt ENNReal.ofReal_lt_top

end HarmonicBridge

/-! ### 3. Regular Symmetric Dirichlet Form on Compact Kigami Resistance Spaces -/

section DirichletFormConstruction

private lemma kigamiResistanceENNReal_neg {K : Type*} (R : K → K → ℝ) (f : K → ℝ) :
    kigamiResistanceENNReal R (-f) = kigamiResistanceENNReal R f := by
  have h := kigamiResistanceENNReal_smul R (-1) f
  rw [show (-1 : ℝ) • f = -f by ext x; simp, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    ENNReal.ofReal_one, one_mul] at h
  exact h

private lemma kigamiResistanceENNReal_add_lt_top {K : Type*} (R : K → K → ℝ) {f g : K → ℝ}
    (hf : kigamiResistanceENNReal R f < ⊤) (hg : kigamiResistanceENNReal R g < ⊤) :
    kigamiResistanceENNReal R (f + g) < ⊤ :=
  (kigamiResistanceENNReal_add_le R f g).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hf,
      ENNReal.mul_lt_top (by norm_num) hg⟩)

private lemma kigamiResistanceENNReal_sub_lt_top {K : Type*} (R : K → K → ℝ) {f g : K → ℝ}
    (hf : kigamiResistanceENNReal R f < ⊤) (hg : kigamiResistanceENNReal R g < ⊤) :
    kigamiResistanceENNReal R (f - g) < ⊤ := by
  rw [sub_eq_add_neg]
  exact kigamiResistanceENNReal_add_lt_top R hf (by rwa [kigamiResistanceENNReal_neg])

private lemma kigamiResistanceENNReal_smul_lt_top {K : Type*} (R : K → K → ℝ) (c : ℝ)
    {f : K → ℝ} (hf : kigamiResistanceENNReal R f < ⊤) :
    kigamiResistanceENNReal R (c • f) < ⊤ := by
  rw [kigamiResistanceENNReal_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- Left additivity of the polarized Kigami resistance form on finite-energy functions. -/
theorem kigamiPolarizedEnergy_add_left {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {f g h : K → ℝ}
    (hf : kigamiResistanceENNReal R f < ⊤) (hg : kigamiResistanceENNReal R g < ⊤)
    (hh : kigamiResistanceENNReal R h < ⊤) :
    kigamiPolarizedEnergy R (f + g) h =
      kigamiPolarizedEnergy R f h + kigamiPolarizedEnergy R g h := by
  have hmid : ∀ {u v : K → ℝ}, kigamiResistanceENNReal R u < ⊤ → kigamiResistanceENNReal R v < ⊤ →
      kigamiPolarizedEnergy R (u + v) h + kigamiPolarizedEnergy R (u - v) h =
        2 * kigamiPolarizedEnergy R u h := by
    intro u v hu hv
    have hp1 := kigamiResistanceENNReal_parallelogram hR
      (kigamiResistanceENNReal_add_lt_top R hu hh) hv
    have hp2 := kigamiResistanceENNReal_parallelogram hR
      (kigamiResistanceENNReal_sub_lt_top R hu hh) hv
    rw [show (u + h) + v = (u + v) + h by ext x; simp; ring,
      show (u + h) - v = (u - v) + h by ext x; simp; ring] at hp1
    rw [show (u - h) + v = (u + v) - h by ext x; simp; ring,
      show (u - h) - v = (u - v) - h by ext x; simp; ring] at hp2
    rw [kigamiPolarizedEnergy_def, kigamiPolarizedEnergy_def, kigamiPolarizedEnergy_def]
    linarith
  have h2u : ∀ {u : K → ℝ}, kigamiResistanceENNReal R u < ⊤ →
      kigamiPolarizedEnergy R ((2 : ℝ) • u) h = 2 * kigamiPolarizedEnergy R u h := fun {u} hu ↦ by
    have hm := hmid hu hu
    have h0 : kigamiPolarizedEnergy R (u - u) h = 0 := by
      rw [sub_self, kigamiPolarizedEnergy_def, zero_add, zero_sub, kigamiResistanceENNReal_neg,
        sub_self, mul_zero]
    rwa [show u + u = (2 : ℝ) • u by ext x; simp; ring, h0, add_zero] at hm
  let u : K → ℝ := (1 / 2 : ℝ) • (f + g)
  let v : K → ℝ := (1 / 2 : ℝ) • (f - g)
  have hu :=
    kigamiResistanceENNReal_smul_lt_top R (1 / 2) (kigamiResistanceENNReal_add_lt_top R hf hg)
  have hv :=
    kigamiResistanceENNReal_smul_lt_top R (1 / 2) (kigamiResistanceENNReal_sub_lt_top R hf hg)
  have hm := hmid hu hv
  rw [show u + v = f by ext x; simp [u, v]; ring, show u - v = g by ext x; simp [u, v]; ring,
    ← h2u hu, show (2 : ℝ) • u = f + g by ext x; simp [u]; ring] at hm
  exact hm.symm

/-- Left scalar linearity of the polarized Kigami resistance form on finite-energy functions. -/
theorem kigamiPolarizedEnergy_smul_left {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) (c : ℝ) {f h : K → ℝ}
    (hf : kigamiResistanceENNReal R f < ⊤) (hh : kigamiResistanceENNReal R h < ⊤) :
    kigamiPolarizedEnergy R (c • f) h = c * kigamiPolarizedEnergy R f h := by
  have hneg : ∀ {u : K → ℝ},
      kigamiPolarizedEnergy R (-u) h = -kigamiPolarizedEnergy R u h := fun {u} ↦ by
    rw [kigamiPolarizedEnergy_def, kigamiPolarizedEnergy_def,
      show -u + h = -(u - h) by ext x; simp; ring,
      show -u - h = -(u + h) by ext x; simp; ring,
      kigamiResistanceENNReal_neg, kigamiResistanceENNReal_neg]
    ring
  have hnat : ∀ {u : K → ℝ}, kigamiResistanceENNReal R u < ⊤ → ∀ n : ℕ,
      kigamiPolarizedEnergy R ((n : ℝ) • u) h = n * kigamiPolarizedEnergy R u h := by
    intro u hu n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, zero_mul]
      rw [kigamiPolarizedEnergy_def, zero_add, zero_sub, kigamiResistanceENNReal_neg, sub_self,
        mul_zero]
    | succ n ih =>
      have hsp : ((n + 1 : ℕ) : ℝ) • u = (n : ℝ) • u + u := by ext x; simp [add_mul]
      rw [hsp, kigamiPolarizedEnergy_add_left hR (kigamiResistanceENNReal_smul_lt_top R _ hu) hu hh,
        ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hint : ∀ z : ℤ,
      kigamiPolarizedEnergy R ((z : ℝ) • f) h = z * kigamiPolarizedEnergy R f h := fun z ↦ by
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · simp [hnat hf n]
    · simp only [Int.cast_neg, Int.cast_natCast, neg_smul, hneg, hnat hf n, neg_mul]
  have hrat : ∀ q : ℚ,
      kigamiPolarizedEnergy R ((q : ℝ) • f) h = q * kigamiPolarizedEnergy R f h := fun q ↦ by
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    have hmul : (q.den : ℝ) • ((q : ℝ) • f) = (q.num : ℝ) • f := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, Rat.cast_def, mul_div_cancel₀ _ hden_pos.ne']
    have h2 := hnat (kigamiResistanceENNReal_smul_lt_top R (q : ℝ) hf) q.den
    rw [hmul, hint q.num] at h2
    conv_rhs => rw [Rat.cast_def]
    field_simp [hden_pos.ne']; linarith
  set M := Real.sqrt ((kigamiResistanceENNReal R f).toReal * (kigamiResistanceENNReal R h).toReal)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hdiff_le : ∀ q : ℚ,
      |kigamiPolarizedEnergy R (c • f) h - c * kigamiPolarizedEnergy R f h| ≤
        2 * |c - (q : ℝ)| * M := fun q ↦ by
    have hB : kigamiPolarizedEnergy R (c • f) h =
        kigamiPolarizedEnergy R ((c - (q : ℝ)) • f) h + (q : ℝ) * kigamiPolarizedEnergy R f h := by
      rw [show c • f = (c - (q : ℝ)) • f + (q : ℝ) • f by ext x; simp; ring,
        kigamiPolarizedEnergy_add_left hR (kigamiResistanceENNReal_smul_lt_top R _ hf)
          (kigamiResistanceENNReal_smul_lt_top R _ hf) hh, hrat q]
    have hcs1 : |kigamiPolarizedEnergy R ((c - (q : ℝ)) • f) h| ≤ |c - (q : ℝ)| * M := by
      have hsq :=
        abs_kigamiPolarizedEnergy_le hR (kigamiResistanceENNReal_smul_lt_top R (c - (q : ℝ)) hf) hh
      rw [kigamiResistanceENNReal_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sq_nonneg _), mul_assoc, ← sq_abs (c - (q : ℝ))] at hsq
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (abs_nonneg _)] at hsqrt
    have hcs2 : |(c - (q : ℝ)) * kigamiPolarizedEnergy R f h| ≤ |c - (q : ℝ)| * M := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsqrt := Real.sqrt_le_sqrt (abs_kigamiPolarizedEnergy_le hR hf hh)
      rwa [Real.sqrt_sq (abs_nonneg _)] at hsqrt
    rw [hB, show kigamiPolarizedEnergy R ((c - (q : ℝ)) • f) h +
        (q : ℝ) * kigamiPolarizedEnergy R f h - c * kigamiPolarizedEnergy R f h =
      kigamiPolarizedEnergy R ((c - (q : ℝ)) • f) h -
        (c - (q : ℝ)) * kigamiPolarizedEnergy R f h by ring]
    exact (abs_sub _ _).trans (by linarith)
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set η : ℝ := ε / (2 * (M + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - η < c + η by linarith)
  have hqabs : |c - (q : ℝ)| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
  calc |kigamiPolarizedEnergy R (c • f) h - c * kigamiPolarizedEnergy R f h|
      ≤ 2 * |c - (q : ℝ)| * M := hdiff_le q
    _ ≤ 2 * η * M := by gcongr
    _ ≤ ε := by
      dsimp only [η]
      rw [mul_assoc, mul_comm (ε / (2 * (M + 1))) M, ← mul_assoc, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith

/-- Linear domain of the Kigami resistance Dirichlet form on `(K, d, μ)`: the `Submodule` of
`Lp ℝ 2 μ` consisting of equivalence classes admitting a continuous finite-energy representative.
-/
noncomputable def kigamiDirichletDomain (K : Type*) [MetricSpace K] [MeasurableSpace K]
    (μ : Measure K) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {u : Lp ℝ 2 μ |
    ∃ f : C(K, ℝ), (u : K → ℝ) =ᵐ[μ] f ∧ kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤}
  zero_mem' := ⟨0, Lp.coeFn_zero ℝ 2 μ, by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ 0) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top⟩
  add_mem' {u v} hu hv := by
    obtain ⟨f, hf_ae, hf_en⟩ := hu
    obtain ⟨g, hg_ae, hg_en⟩ := hv
    refine ⟨f + g, ?_, kigamiResistanceENNReal_add_lt_top (dist : K → K → ℝ) hf_en hg_en⟩
    filter_upwards [Lp.coeFn_add u v, hf_ae, hg_ae] with x hadd hfx hgx
    rw [hadd, Pi.add_apply, hfx, hgx, ContinuousMap.add_apply]
  smul_mem' c {u} hu := by
    obtain ⟨f, hf_ae, hf_en⟩ := hu
    refine ⟨c • f, ?_, kigamiResistanceENNReal_smul_lt_top (dist : K → K → ℝ) c hf_en⟩
    filter_upwards [Lp.coeFn_smul c u, hf_ae] with x hsm hfx
    rw [hsm, Pi.smul_apply, smul_eq_mul, hfx, ContinuousMap.smul_apply, smul_eq_mul]

/-- Membership characterization for `PaperLib.Analysis.kigamiDirichletDomain`. -/
theorem mem_kigamiDirichletDomain_iff {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} {u : Lp ℝ 2 μ} :
    u ∈ kigamiDirichletDomain K μ ↔
      ∃ f : C(K, ℝ), (u : K → ℝ) =ᵐ[μ] f ∧ kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤ := by
  rfl

/-- Definitional unfolding of `PaperLib.Analysis.kigamiDirichletDomain`. -/
theorem kigamiDirichletDomain_def (K : Type*) [MetricSpace K] [MeasurableSpace K]
    (μ : Measure K) :
    (kigamiDirichletDomain K μ : Set (Lp ℝ 2 μ)) = {u : Lp ℝ 2 μ |
      ∃ f : C(K, ℝ), (u : K → ℝ) =ᵐ[μ] f ∧ kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤} := by
  ext u
  exact mem_kigamiDirichletDomain_iff

/-- Every finite-energy continuous function `f : C(K, ℝ)` maps into `kigamiDirichletDomain K μ`
via `ContinuousMap.toLp`. -/
theorem continuousMap_toLp_mem_kigamiDirichletDomain {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    {f : C(K, ℝ)} (hf : kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤) :
    ContinuousMap.toLp 2 μ ℝ f ∈ kigamiDirichletDomain K μ :=
  ⟨f, ContinuousMap.coeFn_toLp μ f, hf⟩

private def finiteEnergySubalgebra (K : Type*) [MetricSpace K] [CompactSpace K] :
    Subalgebra ℝ C(K, ℝ) where
  carrier := {f : C(K, ℝ) | kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤}
  mul_mem' {f g} hf hg := by
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    have hmul := kigamiResistanceENNReal_mul_le (dist : K → K → ℝ)
      (fun x ↦ Real.norm_eq_abs _ ▸ hMf x (mem_univ x))
      (fun x ↦ Real.norm_eq_abs _ ▸ hMg x (mem_univ x))
    exact hmul.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf⟩)
  one_mem' := by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ (1 : ℝ)) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := kigamiResistanceENNReal_add_lt_top (dist : K → K → ℝ) hf hg
  zero_mem' := by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ (0 : ℝ)) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top
  algebraMap_mem' r := by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ r) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top

private lemma finiteEnergySubalgebra_separatesPoints {K : Type*} [MetricSpace K] [CompactSpace K]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) :
    (finiteEnergySubalgebra K).SeparatesPoints := by
  intro x y hxy
  refine ⟨kigamiResistanceHarmonicBridge (dist : K → K → ℝ) x y, ?_, ?_⟩
  · exact ⟨⟨kigamiResistanceHarmonicBridge (dist : K → K → ℝ) x y,
      continuous_kigamiResistanceHarmonicBridge x y⟩,
      kigamiResistanceENNReal_harmonicBridge_lt_top hd x y, rfl⟩
  · rw [kigamiResistanceHarmonicBridge_left hd x y, kigamiResistanceHarmonicBridge_right hd hxy]
    exact zero_ne_one

/-- Density of `kigamiDirichletDomain K μ` in `Lp ℝ 2 μ` on any compact Kigami resistance
metric space via Stone–Weierstrass on finite-energy continuous functions. -/
theorem dense_kigamiDirichletDomain {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) :
    Dense (kigamiDirichletDomain K μ : Set (Lp ℝ 2 μ)) := by
  rw [Metric.dense_iff]
  intro u ε hε
  have hdense_cont : DenseRange (ContinuousMap.toLp 2 μ ℝ : C(K, ℝ) →L[ℝ] Lp ℝ 2 μ) :=
    ContinuousMap.toLp_denseRange ℝ μ ℝ (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨f, hf_ball⟩ := Metric.denseRange_iff.mp hdense_cont u (ε / 2) (half_pos hε)
  have htop : (finiteEnergySubalgebra K).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (finiteEnergySubalgebra K) (finiteEnergySubalgebra_separatesPoints hd)
  have hf_clos : f ∈ ((finiteEnergySubalgebra K).topologicalClosure : Set C(K, ℝ)) := by
    rw [htop]; simp
  set C : ℝ := ‖(ContinuousMap.toLp 2 μ ℝ : C(K, ℝ) →L[ℝ] Lp ℝ 2 μ)‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hf_clos (ε / (2 * C)) (by positivity)
  refine ⟨ContinuousMap.toLp 2 μ ℝ g, ?_, continuousMap_toLp_mem_kigamiDirichletDomain μ hg_mem⟩
  rw [dist_comm] at hf_ball hg_dist
  rw [Metric.mem_ball]
  have htoLp_dist : dist (ContinuousMap.toLp 2 μ ℝ g) (ContinuousMap.toLp 2 μ ℝ f) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖ContinuousMap.toLp 2 μ ℝ (g - f)‖
          ≤ ‖(ContinuousMap.toLp 2 μ ℝ : C(K, ℝ) →L[ℝ] Lp ℝ 2 μ)‖ * ‖g - f‖ :=
            (ContinuousMap.toLp 2 μ ℝ : C(K, ℝ) →L[ℝ] Lp ℝ 2 μ).le_opNorm (g - f)
      _ ≤ C * dist g f := by
          rw [dist_eq_norm]
          exact mul_le_mul (by linarith) le_rfl (norm_nonneg _) hC.le
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hg_dist hC
      _ = ε / 2 := by field_simp [hC.ne']
  exact (dist_triangle _ (ContinuousMap.toLp 2 μ ℝ f) _).trans_lt (by linarith)

private noncomputable def domContRep {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} (u : kigamiDirichletDomain K μ) : C(K, ℝ) :=
  Classical.choose u.2

private lemma domContRep_ae {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} (u : kigamiDirichletDomain K μ) :
    ((u : Lp ℝ 2 μ) : K → ℝ) =ᵐ[μ] domContRep u :=
  (Classical.choose_spec u.2).1

private lemma domContRep_fin {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} (u : kigamiDirichletDomain K μ) :
    kigamiResistanceENNReal (dist : K → K → ℝ) (domContRep u) < ⊤ :=
  (Classical.choose_spec u.2).2

private lemma domContRep_eq_of_ae {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} [μ.IsOpenPosMeasure] {u : kigamiDirichletDomain K μ} {f : C(K, ℝ)}
    (hf : ((u : Lp ℝ 2 μ) : K → ℝ) =ᵐ[μ] f) : domContRep u = f :=
  DFunLike.ext' (μ.eq_of_ae_eq ((domContRep_ae u).symm.trans hf)
    (domContRep u).continuous f.continuous)

private lemma domContRep_add {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} [μ.IsOpenPosMeasure] (u₁ u₂ : kigamiDirichletDomain K μ) :
    domContRep (u₁ + u₂) = domContRep u₁ + domContRep u₂ :=
  domContRep_eq_of_ae (by
    filter_upwards [Lp.coeFn_add (u₁ : Lp ℝ 2 μ) (u₂ : Lp ℝ 2 μ),
      domContRep_ae u₁, domContRep_ae u₂] with x hadd h1 h2
    rw [Submodule.coe_add, hadd, Pi.add_apply, h1, h2, ContinuousMap.add_apply])

private lemma domContRep_smul {K : Type*} [MetricSpace K] [MeasurableSpace K]
    {μ : Measure K} [μ.IsOpenPosMeasure] (c : ℝ) (u : kigamiDirichletDomain K μ) :
    domContRep (c • u) = c • domContRep u :=
  domContRep_eq_of_ae (by
    filter_upwards [Lp.coeFn_smul c (u : Lp ℝ 2 μ), domContRep_ae u] with x hsm h1
    rw [Submodule.coe_smul, hsm, Pi.smul_apply, smul_eq_mul, h1, ContinuousMap.smul_apply,
      smul_eq_mul])

private noncomputable def kigamiFormBilin {K : Type*} [MetricSpace K] [MeasurableSpace K]
    (μ : Measure K) [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) :
    kigamiDirichletDomain K μ →ₗ[ℝ] kigamiDirichletDomain K μ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ kigamiPolarizedEnergy (dist : K → K → ℝ) (domContRep u) (domContRep v))
    (fun u₁ u₂ v ↦ by
      rw [domContRep_add, ContinuousMap.coe_add]
      exact kigamiPolarizedEnergy_add_left hd (domContRep_fin u₁) (domContRep_fin u₂)
        (domContRep_fin v))
    (fun c u v ↦ by
      rw [domContRep_smul, ContinuousMap.coe_smul]
      exact kigamiPolarizedEnergy_smul_left hd c (domContRep_fin u) (domContRep_fin v))
    (fun u v₁ v₂ ↦ by
      rw [kigamiPolarizedEnergy_symm, domContRep_add, ContinuousMap.coe_add,
        kigamiPolarizedEnergy_add_left hd (domContRep_fin v₁) (domContRep_fin v₂)
          (domContRep_fin u),
        kigamiPolarizedEnergy_symm _ _ (domContRep v₁),
        kigamiPolarizedEnergy_symm _ _ (domContRep v₂)])
    (fun c u v ↦ by
      rw [kigamiPolarizedEnergy_symm, domContRep_smul, ContinuousMap.coe_smul,
        kigamiPolarizedEnergy_smul_left hd c (domContRep_fin v) (domContRep_fin u),
        kigamiPolarizedEnergy_symm _ _ (domContRep v), smul_eq_mul])

private lemma lp_norm_sq_eq_integral_cont {K : Type*} [TopologicalSpace K]
    [MeasurableSpace K] {μ : Measure K}
    {u : Lp ℝ 2 μ} {f : C(K, ℝ)} (hf : (u : K → ℝ) =ᵐ[μ] f) :
    ‖u‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]

/-- **Canonical symmetric Dirichlet form on a compact Kigami resistance metric space `(K, d, μ)`**:
combines `kigamiDirichletDomain K μ` and the polarized Kigami resistance form into a
`ProbabilityTheory.SymmetricDirichletForm μ`. -/
noncomputable def kigamiDirichletForm {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) :
    ProbabilityTheory.SymmetricDirichletForm μ where
  domain := kigamiDirichletDomain K μ
  form := kigamiFormBilin μ hd
  isBeurlingDeny := by
    rw [isBeurlingDenyDirichletForm_iff]
    refine ⟨dense_kigamiDirichletDomain μ hd, fun u v ↦ ?_, fun u ↦ ?_, fun s hs ↦ ?_,
      fun u ↦ ?_⟩
    · exact kigamiPolarizedEnergy_symm _ (domContRep u) (domContRep v)
    · change 0 ≤ kigamiPolarizedEnergy (dist : K → K → ℝ) (domContRep u) (domContRep u)
      rw [kigamiPolarizedEnergy_self]
      exact ENNReal.toReal_nonneg
    · rcases isEmpty_or_nonempty K with hE | hNE
      · refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)⟩
        have hsub : s n = 0 :=
          Subtype.ext (Lp.ext (ae_of_all _ fun x ↦ False.elim (hE.false x)))
        dsimp only
        simp only [hsub, sub_self, Submodule.coe_zero, norm_zero, zero_pow two_ne_zero, zero_add,
          map_zero]
      · obtain ⟨D, hD0, hD⟩ :=
          (Metric.isBounded_iff_exists_ge (0 : ℝ)).mp
            (isCompact_univ : IsCompact (univ : Set K)).isBounded
        have hμ_pos : 0 < μ.real Set.univ := by
          have hpos : 0 < μ Set.univ := isOpen_univ.measure_pos μ Set.univ_nonempty
          have hne_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
          exact ENNReal.toReal_pos hpos.ne' hne_top
        let f_seq : ℕ → C(K, ℝ) := fun n ↦ domContRep (s n)
        have hdiff_rep : ∀ m n : ℕ, domContRep (s m - s n) = f_seq m - f_seq n := fun m n ↦
          domContRep_eq_of_ae (by
            filter_upwards [Lp.coeFn_sub (s m : Lp ℝ 2 μ) (s n : Lp ℝ 2 μ),
              domContRep_ae (s m), domContRep_ae (s n)] with x hsub hm hn
            rw [Submodule.coe_sub, hsub, Pi.sub_apply, hm, hn, ContinuousMap.sub_apply])
        have hform_diff : ∀ m n : ℕ,
            kigamiFormBilin μ hd (s m - s n) (s m - s n) =
              (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq m - f_seq n)).toReal :=
          fun m n ↦ by
            change kigamiPolarizedEnergy (dist : K → K → ℝ) (domContRep (s m - s n))
              (domContRep (s m - s n)) = _
            rw [kigamiPolarizedEnergy_self, hdiff_rep m n, ContinuousMap.coe_sub]
        have hpt_bound : ∀ m n : ℕ, ∀ x : K,
            (f_seq m x - f_seq n x) ^ 2 ≤
              max (2 * D) (2 / μ.real Set.univ) *
                (‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 +
                  kigamiFormBilin μ hd (s m - s n) (s m - s n)) := by
          intro m n x
          have hfin_mn := kigamiResistanceENNReal_sub_lt_top (dist : K → K → ℝ)
            (domContRep_fin (s m)) (domContRep_fin (s n))
          have hosc : ∀ y : K,
              (f_seq m x - f_seq n x) ^ 2 ≤
                2 * D * (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq m - f_seq n)).toReal +
                  2 * (f_seq m y - f_seq n y) ^ 2 := fun y ↦ by
            have h1 := IsKigamiResistanceMetric.sq_sub_le_mul_resistance hd hfin_mn x y
            have h2 : dist x y *
                (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq m - f_seq n)).toReal ≤
                D * (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq m - f_seq n)).toReal :=
              mul_le_mul_of_nonneg_right (hD (mem_univ x) (mem_univ y)) ENNReal.toReal_nonneg
            have hsq : ((f_seq m - f_seq n) x) ^ 2 ≤
                2 * ((f_seq m - f_seq n) x - (f_seq m - f_seq n) y) ^ 2 +
                  2 * ((f_seq m - f_seq n) y) ^ 2 := by
              nlinarith [sq_nonneg (((f_seq m - f_seq n) x - (f_seq m - f_seq n) y) -
                (f_seq m - f_seq n) y)]
            change ((f_seq m - f_seq n) x - (f_seq m - f_seq n) y) ^ 2 ≤ _ at h1
            dsimp only [f_seq] at h1 h2 hsq ⊢
            have h1' := h1.trans h2
            simp only [ContinuousMap.sub_apply] at hsq h1' ⊢
            nlinarith
          have hint_L : ∫ _ : K, (f_seq m x - f_seq n x) ^ 2 ∂μ =
              μ.real Set.univ * (f_seq m x - f_seq n x) ^ 2 := by
            rw [integral_const, smul_eq_mul]
          have hcont_R : Continuous (fun y : K ↦
              2 * D * (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq m - f_seq n)).toReal +
                2 * (f_seq m y - f_seq n y) ^ 2) := by
            fun_prop
          have hint_mono := integral_mono (μ := μ) (integrable_const _)
            (hcont_R.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hosc
          have hint_R :
              (∫ y : K,
                2 * D * (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq m - f_seq n)).toReal +
                  2 * (f_seq m y - f_seq n y) ^ 2 ∂μ) =
                μ.real Set.univ *
                  (2 * D *
                    (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq m - f_seq n)).toReal) +
                  2 * ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 := by
            have hcont2 : Continuous (fun y : K ↦ 2 * (f_seq m y - f_seq n y) ^ 2) := by fun_prop
            rw [integral_add (integrable_const _ (μ := μ))
              (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
              integral_const, smul_eq_mul, integral_const_mul]
            simp_rw [← ContinuousMap.sub_apply]
            rw [← lp_norm_sq_eq_integral_cont (f := f_seq m - f_seq n) (by
                filter_upwards [Lp.coeFn_sub (s m : Lp ℝ 2 μ) (s n : Lp ℝ 2 μ),
                  domContRep_ae (s m), domContRep_ae (s n)] with y hsub hm hn
                rw [hsub, Pi.sub_apply, hm, hn, ContinuousMap.sub_apply])]
          rw [hint_L, hint_R, ← hform_diff m n] at hint_mono
          have hdiv : (f_seq m x - f_seq n x) ^ 2 ≤
              2 * D * kigamiFormBilin μ hd (s m - s n) (s m - s n) +
                (2 / μ.real Set.univ) * ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hμ_pos.le)
            rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul, mul_add,
              ← mul_assoc _ (μ.real Set.univ) _, inv_mul_cancel₀ hμ_pos.ne', one_mul] at h1
            linarith [show (μ.real Set.univ)⁻¹ * (2 * ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2) =
              2 / μ.real Set.univ * ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 by ring]
          have hK_nn : 0 ≤ kigamiFormBilin μ hd (s m - s n) (s m - s n) :=
            hform_diff m n ▸ ENNReal.toReal_nonneg
          have hL_nn : 0 ≤ ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 := sq_nonneg _
          nlinarith [le_max_left (2 * D) (2 / μ.real Set.univ),
            le_max_right (2 * D) (2 / μ.real Set.univ)]
        have hC_cauchy : CauchySeq f_seq := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          let C₀ := max (2 * D) (2 / μ.real Set.univ)
          have hC₀ : 0 < C₀ := lt_of_lt_of_le (div_pos two_pos hμ_pos) (le_max_right _ _)
          obtain ⟨N, hN⟩ := hs (ε ^ 2 / C₀) (div_pos (sq_pos_of_pos hε) hC₀)
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
          intro x
          have h1 : (f_seq m x - f_seq n x) ^ 2 < ε ^ 2 := by
            calc (f_seq m x - f_seq n x) ^ 2
                ≤ C₀ * (‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 +
                    kigamiFormBilin μ hd (s m - s n) (s m - s n)) := hpt_bound m n x
              _ < C₀ * (ε ^ 2 / C₀) := mul_lt_mul_of_pos_left (hN m hm n hn) hC₀
              _ = ε ^ 2 := mul_div_cancel₀ _ hC₀.ne'
          simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
            (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by rwa [sq_abs])
        obtain ⟨f, hf_tend⟩ := cauchySeq_tendsto_of_complete hC_cauchy
        have hpt_tend : ∀ x : K, Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x)) := fun x ↦
          (ContinuousMap.tendsto_iff_tendstoUniformly.mp hf_tend).tendsto_at x
        have hlim_sub : ∀ n : ℕ, kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq n - f) ≤
            atTop.liminf (fun m ↦ kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq n - f_seq m)) :=
          fun n ↦ kigamiResistanceENNReal_liminf_le (dist : K → K → ℝ) fun x ↦
            tendsto_const_nhds.sub (hpt_tend x)
        have hf_fin : kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤ := by
          obtain ⟨N, hN⟩ := hs 1 zero_lt_one
          have hlim1 : kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq N - f) ≤ 1 := by
            refine (hlim_sub N).trans (Filter.liminf_le_of_le (by isBoundedDefault) ?_)
            intro a ha
            obtain ⟨M, hM⟩ := eventually_atTop.mp ha
            refine (hM (max N M) (le_max_right N M)).trans ?_
            have h1 := hN N le_rfl (max N M) (le_max_left N M)
            rw [hform_diff N (max N M)] at h1
            have hlt1 : (kigamiResistanceENNReal (dist : K → K → ℝ)
                (f_seq N - f_seq (max N M))).toReal < 1 := by
              linarith [sq_nonneg ‖(s N : Lp ℝ 2 μ) - (s (max N M) : Lp ℝ 2 μ)‖]
            rw [← ENNReal.ofReal_toReal (kigamiResistanceENNReal_sub_lt_top (dist : K → K → ℝ)
              (domContRep_fin (s N)) (domContRep_fin (s (max N M)))).ne]
            exact ENNReal.ofReal_le_one.mpr hlt1.le
          rw [show (f : K → ℝ) = (f_seq N : K → ℝ) + -(f_seq N - f : K → ℝ) by ext x; simp]
          exact kigamiResistanceENNReal_add_lt_top (dist : K → K → ℝ) (domContRep_fin (s N))
            (by rw [kigamiResistanceENNReal_neg]; exact hlim1.trans_lt ENNReal.one_lt_top)
        let u : kigamiDirichletDomain K μ :=
          ⟨ContinuousMap.toLp 2 μ ℝ f, continuousMap_toLp_mem_kigamiDirichletDomain μ hf_fin⟩
        refine ⟨u, ?_⟩
        have hsn_eq : ∀ n : ℕ, (s n : Lp ℝ 2 μ) = ContinuousMap.toLp 2 μ ℝ (f_seq n) := fun n ↦
          Lp.ext ((domContRep_ae (s n)).trans (ContinuousMap.coeFn_toLp μ (f_seq n)).symm)
        have hLp_tend : Tendsto (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 (u : Lp ℝ 2 μ)) := by
            simp_rw [hsn_eq]
            exact (ContinuousMap.toLp 2 μ ℝ).continuous.continuousAt.tendsto.comp hf_tend
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h1).pow 2
        have hE_tend : Tendsto (fun n ↦ kigamiFormBilin μ hd (s n - u) (s n - u)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := hs (ε / 2) (half_pos hε)
          refine ⟨N, fun n hn ↦ ?_⟩
          have hrep : domContRep (s n - u) = f_seq n - f := domContRep_eq_of_ae (by
            filter_upwards [Lp.coeFn_sub (s n : Lp ℝ 2 μ) (u : Lp ℝ 2 μ),
              domContRep_ae (s n), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f] with
              x hsub hn' hf'
            rw [Submodule.coe_sub, hsub, Pi.sub_apply, hn', hf', ContinuousMap.sub_apply])
          have heq : kigamiFormBilin μ hd (s n - u) (s n - u) =
              (kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq n - f)).toReal := by
            change kigamiPolarizedEnergy (dist : K → K → ℝ) (domContRep (s n - u))
              (domContRep (s n - u)) = _
            rw [kigamiPolarizedEnergy_self, hrep, ContinuousMap.coe_sub]
          have hle_enn : kigamiResistanceENNReal (dist : K → K → ℝ) (f_seq n - f) ≤
              ENNReal.ofReal (ε / 2) := by
            refine (hlim_sub n).trans (Filter.liminf_le_of_le (by isBoundedDefault) ?_)
            intro a ha
            obtain ⟨M, hM⟩ := eventually_atTop.mp ha
            let k := max N M
            refine (hM k (le_max_right N M)).trans ?_
            have h1 := hN n hn k (le_max_left N M)
            rw [hform_diff n k] at h1
            have hlt : (kigamiResistanceENNReal (dist : K → K → ℝ)
                (f_seq n - f_seq k)).toReal < ε / 2 := by
              linarith [sq_nonneg ‖(s n : Lp ℝ 2 μ) - (s k : Lp ℝ 2 μ)‖]
            rw [← ENNReal.ofReal_toReal (kigamiResistanceENNReal_sub_lt_top (dist : K → K → ℝ)
              (domContRep_fin (s n)) (domContRep_fin (s k))).ne]
            exact ENNReal.ofReal_le_ofReal hlt.le
          have hle_real := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
            (ENNReal.toReal_ofReal (half_pos hε).le)
          rw [Real.dist_eq, sub_zero, heq, abs_of_nonneg ENNReal.toReal_nonneg]
          exact hle_real.trans_lt (half_lt_self hε)
        simpa only [add_zero] using hLp_tend.add hE_tend
    · let g : C(K, ℝ) :=
        ⟨unitCutoff ∘ domContRep u, continuous_unitCutoff.comp (domContRep u).continuous⟩
      have hg_en : kigamiResistanceENNReal (dist : K → K → ℝ) g ≤
          kigamiResistanceENNReal (dist : K → K → ℝ) (domContRep u) :=
        kigamiResistanceENNReal_unitCutoff_le (dist : K → K → ℝ) (domContRep u)
      have hg_fin : kigamiResistanceENNReal (dist : K → K → ℝ) g < ⊤ :=
        hg_en.trans_lt (domContRep_fin u)
      let u_star : kigamiDirichletDomain K μ :=
        ⟨ContinuousMap.toLp 2 μ ℝ g, continuousMap_toLp_mem_kigamiDirichletDomain μ hg_fin⟩
      refine ⟨u_star, ?_, ?_⟩
      · filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g,
          domContRep_ae u] with x hgx hux
        rw [hgx, hux]
        rfl
      · change kigamiPolarizedEnergy (dist : K → K → ℝ) (domContRep u_star) (domContRep u_star) ≤
          kigamiPolarizedEnergy (dist : K → K → ℝ) (domContRep u) (domContRep u)
        have hrep : domContRep u_star = g :=
          domContRep_eq_of_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g)
        rw [hrep, kigamiPolarizedEnergy_self, kigamiPolarizedEnergy_self]
        exact ENNReal.toReal_mono (domContRep_fin u).ne hg_en

/-- Regularity of `kigamiDirichletForm μ hd` on any compact Kigami resistance metric space
`(K, d, μ)`. -/
theorem kigamiDirichletForm_isRegular {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) :
    (kigamiDirichletForm μ hd).IsRegular := by
  rw [ProbabilityTheory.SymmetricDirichletForm.isRegular_iff]
  refine ⟨fun u ε hε ↦ ?_, fun f ε hε ↦ ?_⟩
  · refine ⟨u, ⟨domContRep u, HasCompactSupport.of_compactSpace _⟩, domContRep_ae u, ?_⟩
    simpa only [sub_self, map_zero, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_left,
      add_zero, ProbabilityTheory.SymmetricDirichletForm.innerOne_apply] using hε
  · have htop : (finiteEnergySubalgebra K).topologicalClosure = ⊤ :=
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
        (finiteEnergySubalgebra K) (finiteEnergySubalgebra_separatesPoints hd)
    have hf_clos : f.toContinuousMap ∈
        ((finiteEnergySubalgebra K).topologicalClosure : Set C(K, ℝ)) := by
      rw [htop]; simp
    obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hf_clos ε hε
    refine ⟨⟨ContinuousMap.toLp 2 μ ℝ g, continuousMap_toLp_mem_kigamiDirichletDomain μ hg_mem⟩,
      ⟨g, HasCompactSupport.of_compactSpace _⟩, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g,
      fun x ↦ ?_⟩
    rw [dist_comm, dist_eq_norm] at hg_dist
    exact (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (g - f.toContinuousMap) x).trans_lt
      hg_dist

end DirichletFormConstruction

/-! ### 4. Continuous Variational Resolvents -/

section ContinuousResolvent

private lemma l2_inner_eq_integral_of_ae {K : Type*} [MeasurableSpace K] {μ : Measure K}
    {a b : Lp ℝ 2 μ} {f h : K → ℝ} (ha : (a : K → ℝ) =ᵐ[μ] f) (hb : (b : K → ℝ) =ᵐ[μ] h) :
    ⟪a, b⟫_ℝ = ∫ x, f x * h x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x hax hbx
  simp only [RCLike.inner_apply, conj_trivial, hax, hbx, mul_comm]

private lemma eq_of_sq_integral_le_zero {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {u₁ u₂ : K → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hle : ∫ x, (u₁ x - u₂ x) ^ 2 ∂μ ≤ 0) : u₁ = u₂ := by
  have hcont : Continuous (fun x ↦ (u₁ x - u₂ x) ^ 2) := (hu₁.sub hu₂).pow 2
  have hae : (fun x ↦ (u₁ x - u₂ x) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _))
  exact funext fun x ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    (congrFun (μ.eq_of_ae_eq hae hcont continuous_const) x))

/-- **Existence, uniqueness, Euler–Lagrange identity, and quadratic coercivity of continuous
resolvents** for `kigamiDirichletForm μ hd`. -/
theorem exists_continuous_resolvent_kigamiDirichletForm
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    ∃ u : K → ℝ,
      Continuous u ∧
      kigamiResistanceENNReal (dist : K → K → ℝ) u < ⊤ ∧
      (u =ᵐ[μ] (((kigamiDirichletForm μ hd).resolvent hα
        (ContinuousMap.toLp 2 μ ℝ g) : (kigamiDirichletForm μ hd).domain) : Lp ℝ 2 μ)) ∧
      (∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
        kigamiPolarizedEnergy (dist : K → K → ℝ) u v + α * ∫ x, u x * v x ∂μ =
          ∫ x, g x * v x ∂μ ∧
        (kigamiResistanceENNReal (dist : K → K → ℝ) u).toReal +
            α * ∫ x, (u x) ^ 2 ∂μ - 2 * ∫ x, g x * u x ∂μ +
            α * ∫ x, (v x - u x) ^ 2 ∂μ ≤
          (kigamiResistanceENNReal (dist : K → K → ℝ) v).toReal +
            α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, g x * v x ∂μ) ∧
      (∀ u' : K → ℝ, Continuous u' → kigamiResistanceENNReal (dist : K → K → ℝ) u' < ⊤ →
        ((∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
            kigamiPolarizedEnergy (dist : K → K → ℝ) u' v + α * ∫ x, u' x * v x ∂μ =
              ∫ x, g x * v x ∂μ) ∨
          (∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
            (kigamiResistanceENNReal (dist : K → K → ℝ) u').toReal +
                α * ∫ x, (u' x) ^ 2 ∂μ - 2 * ∫ x, g x * u' x ∂μ +
                α * ∫ x, (v x - u' x) ^ 2 ∂μ ≤
              (kigamiResistanceENNReal (dist : K → K → ℝ) v).toReal +
                α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, g x * v x ∂μ)) →
        u' = u) := by
  let ℰ := kigamiDirichletForm μ hd
  let gLp : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ g
  let u_dom : ℰ.domain := ℰ.resolvent hα gLp
  let u : C(K, ℝ) := domContRep u_dom
  have hu_fin : kigamiResistanceENNReal (dist : K → K → ℝ) u < ⊤ := domContRep_fin u_dom
  have hEL : ∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
      kigamiPolarizedEnergy (dist : K → K → ℝ) u v + α * ∫ x, u x * v x ∂μ =
        ∫ x, g x * v x ∂μ := by
    intro v hv
    let v_dom : ℰ.domain :=
      ⟨ContinuousMap.toLp 2 μ ℝ v, continuousMap_toLp_mem_kigamiDirichletDomain μ hv⟩
    have hv_rep : domContRep v_dom = v :=
      domContRep_eq_of_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v)
    have hform : ℰ.form u_dom v_dom = kigamiPolarizedEnergy (dist : K → K → ℝ) u v := by
      change kigamiPolarizedEnergy (dist : K → K → ℝ) (domContRep u_dom) (domContRep v_dom) = _
      rw [hv_rep]
    have hinner_u : ⟪(u_dom : Lp ℝ 2 μ), (v_dom : Lp ℝ 2 μ)⟫_ℝ = ∫ x, u x * v x ∂μ :=
      l2_inner_eq_integral_of_ae (domContRep_ae u_dom)
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v)
    have hinner_g : ⟪gLp, (v_dom : Lp ℝ 2 μ)⟫_ℝ = ∫ x, g x * v x ∂μ :=
      l2_inner_eq_integral_of_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g)
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v)
    rw [← hform, ← hinner_u, ← hinner_g]
    exact ℰ.resolvent_inner_eq hα gLp v_dom
  have hint_c : ∀ {φ : K → ℝ}, Continuous φ → Integrable φ μ := fun hφ ↦
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCoerc : ∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
      (kigamiResistanceENNReal (dist : K → K → ℝ) u).toReal +
          α * ∫ x, (u x) ^ 2 ∂μ - 2 * ∫ x, g x * u x ∂μ +
          α * ∫ x, (v x - u x) ^ 2 ∂μ ≤
        (kigamiResistanceENNReal (dist : K → K → ℝ) v).toReal +
          α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, g x * v x ∂μ := by
    intro v hv
    let w : C(K, ℝ) := v - u
    have hw_fin : kigamiResistanceENNReal (dist : K → K → ℝ) w < ⊤ :=
      kigamiResistanceENNReal_sub_lt_top _ hv hu_fin
    have hEL_w := hEL w hw_fin
    have hpol_v : (kigamiResistanceENNReal (dist : K → K → ℝ) v).toReal =
        (kigamiResistanceENNReal (dist : K → K → ℝ) u).toReal +
          2 * kigamiPolarizedEnergy (dist : K → K → ℝ) u w +
          (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal := by
      have hvu : (v : K → ℝ) = (u : K → ℝ) + (w : K → ℝ) := by ext x; simp [w]
      rw [← kigamiPolarizedEnergy_self _ v, hvu,
        kigamiPolarizedEnergy_add_left hd hu_fin hw_fin (hvu ▸ hv),
        kigamiPolarizedEnergy_symm _ u _, kigamiPolarizedEnergy_symm _ w _,
        kigamiPolarizedEnergy_add_left hd hu_fin hw_fin hu_fin,
        kigamiPolarizedEnergy_add_left hd hu_fin hw_fin hw_fin,
        kigamiPolarizedEnergy_symm _ w u, kigamiPolarizedEnergy_self, kigamiPolarizedEnergy_self]
      ring
    have hint_sq : ∫ x, (v x) ^ 2 ∂μ =
        ∫ x, (u x) ^ 2 ∂μ + 2 * ∫ x, u x * w x ∂μ + ∫ x, (v x - u x) ^ 2 ∂μ := by
      have hid : (fun x ↦ (v x) ^ 2) =
          fun x ↦ (u x ^ 2 + 2 * (u x * w x)) + (v x - u x) ^ 2 := by
        ext x; simp [w]; ring
      rw [hid, integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)),
        integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)), integral_const_mul]
    have hint_g : ∫ x, g x * w x ∂μ = ∫ x, g x * v x ∂μ - ∫ x, g x * u x ∂μ := by
      have hid : (fun x ↦ g x * w x) = fun x ↦ g x * v x - g x * u x := by
        ext x; simp [w]; ring
      rw [hid, integral_sub (hint_c (by fun_prop)) (hint_c (by fun_prop))]
    have hα_sq := congrArg (α * ·) hint_sq
    have hw_nn : 0 ≤ (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal := ENNReal.toReal_nonneg
    linarith [hpol_v, hEL_w, hα_sq, hint_g]
  refine ⟨u, u.continuous, hu_fin, (domContRep_ae u_dom).symm,
    fun v hv ↦ ⟨hEL v hv, hCoerc v hv⟩, fun u' hu'_cont hu'_fin hcond ↦ ?_⟩
  rcases hcond with hEL' | hCoerc'
  · let d : C(K, ℝ) := ⟨u' - u, hu'_cont.sub u.continuous⟩
    have hd_fin : kigamiResistanceENNReal (dist : K → K → ℝ) d < ⊤ :=
      kigamiResistanceENNReal_sub_lt_top _ hu'_fin hu_fin
    have h1 := hEL' d hd_fin
    have h2 := hEL d hd_fin
    have hpol : kigamiPolarizedEnergy (dist : K → K → ℝ) u' d -
        kigamiPolarizedEnergy (dist : K → K → ℝ) u d =
        (kigamiResistanceENNReal (dist : K → K → ℝ) d).toReal := by
      have hu' : u' = (d : K → ℝ) + (u : K → ℝ) := by ext x; simp [d]
      conv_lhs => rw [hu']
      rw [kigamiPolarizedEnergy_add_left hd hd_fin hu_fin hd_fin, kigamiPolarizedEnergy_self]
      ring
    have hid : (fun x ↦ (u' x - u x) ^ 2) = fun x ↦ u' x * d x - u x * d x := by
      ext x; simp [d]; ring
    have hint : ∫ x, u' x * d x ∂μ - ∫ x, u x * d x ∂μ = ∫ x, (u' x - u x) ^ 2 ∂μ := by
      rw [hid, integral_sub (hint_c (by fun_prop)) (hint_c (by fun_prop))]
    have hα_int := congrArg (α * ·) hint
    have hd_nn : 0 ≤ (kigamiResistanceENNReal (dist : K → K → ℝ) d).toReal := ENNReal.toReal_nonneg
    exact eq_of_sq_integral_le_zero μ hu'_cont u.continuous
      (nonpos_of_mul_nonpos_right (by linarith : α * ∫ x, (u' x - u x) ^ 2 ∂μ ≤ 0) hα)
  · have h1 := hCoerc' u hu_fin
    have h2 := hCoerc ⟨u', hu'_cont⟩ hu'_fin
    have hsym : ∫ x, (u x - u' x) ^ 2 ∂μ = ∫ x, (u' x - u x) ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all μ fun x ↦ by ring)
    have hsum : 2 * α * ∫ x, (u' x - u x) ^ 2 ∂μ =
        α * ∫ x, (u x - u' x) ^ 2 ∂μ + α * ∫ x, (u' x - u x) ^ 2 ∂μ := by rw [hsym]; ring
    have hmul_le : 2 * α * ∫ x, (u' x - u x) ^ 2 ∂μ ≤ 0 := by
      dsimp only [ContinuousMap.coe_mk] at h2; linarith
    exact eq_of_sq_integral_le_zero μ hu'_cont u.continuous
      (nonpos_of_mul_nonpos_right hmul_le (by positivity))

end ContinuousResolvent

/-! ### 5. Non-Degenerate Two-Point Witness -/

section Witness

/-- Non-degenerate 2-point witness on `(Fin 2, Measure.count)` verifying regularity of
`kigamiDirichletForm`, existence of a nonzero continuous `1`-resolvent for `g = 1`, and strictly
positive finite resistance energy on a nonconstant function. -/
private theorem witness_compactResistanceDirichlet :
    let R : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let hR : IsKigamiResistanceMetric R := isKigamiResistanceMetric_twoPoint zero_lt_one
    let m₀ : MetricSpace (Fin 2) := IsKigamiResistanceMetric.toMetricSpace hR
    let htop : (inferInstance : TopologicalSpace (Fin 2)) =
        m₀.toUniformSpace.toTopologicalSpace := TopologicalSpace.ext_iff.mpr fun S ↦
      ⟨fun _ ↦ @Metric.isOpen_iff (Fin 2) m₀.toPseudoMetricSpace S |>.mpr fun x hx ↦
        ⟨1 / 2, by norm_num, fun y hy ↦ by
          by_contra hne
          have hyx : y ≠ x := fun h ↦ hne (h ▸ hx)
          simp only [Metric.mem_ball, m₀, IsKigamiResistanceMetric.toMetricSpace_dist, R,
            ite_eq_right_iff.mpr fun h ↦ absurd h hyx] at hy
          norm_num at hy⟩,
      fun _ ↦ isOpen_discrete S⟩
    let _ : MetricSpace (Fin 2) := m₀.replaceTopology htop
    let hd : IsKigamiResistanceMetric (dist : Fin 2 → Fin 2 → ℝ) := hR
    (kigamiDirichletForm (Measure.count : Measure (Fin 2)) hd).IsRegular ∧
      (∃ u : Fin 2 → ℝ, Continuous u ∧ u ≠ 0 ∧
        (∀ v : C(Fin 2, ℝ), kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) v < ⊤ →
          kigamiPolarizedEnergy (dist : Fin 2 → Fin 2 → ℝ) u v +
            1 * ∫ x, u x * v x ∂Measure.count = ∫ x, (1 : ℝ) * v x ∂Measure.count)) ∧
      (0 < kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) (fun i : Fin 2 ↦ (i : ℝ)) ∧
        kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) (fun i : Fin 2 ↦ (i : ℝ)) < ⊤) := by
  intro R hR m₀ htop _ hd
  let _ : MetricSpace (Fin 2) := m₀.replaceTopology htop
  obtain ⟨u, hu_c, _, _, hu_var, _⟩ :=
    exists_continuous_resolvent_kigamiDirichletForm (Measure.count : Measure (Fin 2)) hd
      zero_lt_one (1 : C(Fin 2, ℝ))
  refine ⟨kigamiDirichletForm_isRegular Measure.count hd,
    ⟨u, hu_c, fun hu0 ↦ ?_, fun v hv ↦ (hu_var v hv).1⟩, ?_⟩
  · have h1_fin : kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) (1 : C(Fin 2, ℝ)) < ⊤ := by
      change kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) (fun _ ↦ (1 : ℝ)) < ⊤
      rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top
    have h1 := (hu_var (1 : C(Fin 2, ℝ)) h1_fin).1
    have hpol0 : kigamiPolarizedEnergy (dist : Fin 2 → Fin 2 → ℝ) u (1 : C(Fin 2, ℝ)) = 0 := by
      rw [kigamiPolarizedEnergy_def, hu0,
        show (0 : Fin 2 → ℝ) + ⇑(1 : C(Fin 2, ℝ)) = fun _ ↦ 1 from by ext; simp,
        show (0 : Fin 2 → ℝ) - ⇑(1 : C(Fin 2, ℝ)) = fun _ ↦ -1 from by ext; simp,
        kigamiResistanceENNReal_const, kigamiResistanceENNReal_const]
      norm_num
    rw [hpol0, hu0] at h1
    simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero, add_zero, ContinuousMap.coe_one,
      Pi.one_apply, one_mul, integral_const, smul_eq_mul, Measure.real_def, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h1
    norm_num at h1
  · have hne0 :
        kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) (fun i : Fin 2 ↦ (i : ℝ)) ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := (IsKigamiResistanceMetric.resistance_eq_zero_iff_const hd _).mp h0
      have h0c := congrFun hc 0; have h1c := congrFun hc 1
      simp at h0c h1c; linarith
    have hbridge : (fun i : Fin 2 ↦ (i : ℝ)) =
        kigamiResistanceHarmonicBridge (dist : Fin 2 → Fin 2 → ℝ) 0 1 := by
      ext i; fin_cases i
      · simpa using (kigamiResistanceHarmonicBridge_left hd 0 1).symm
      · simpa using (kigamiResistanceHarmonicBridge_right hd (by decide : (0 : Fin 2) ≠ 1)).symm
    exact ⟨pos_iff_ne_zero.mpr hne0,
      hbridge ▸ kigamiResistanceENNReal_harmonicBridge_lt_top hd 0 1⟩

end Witness

end PaperLib.Analysis
