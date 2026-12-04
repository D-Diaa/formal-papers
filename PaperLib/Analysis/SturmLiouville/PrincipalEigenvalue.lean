module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Positive Eigenvalue and Eigenfunction of Singular One-Dimensional Sturm–Liouville Operators

This module establishes the existence of a positive eigenvalue `λ₁ > 0` and a nontrivial
classical eigenfunction `φ₁` for one-dimensional Dirichlet Sturm–Liouville operators

`-(P(x) u'(x))' = λ K(x) u(x)` on `(0, 1)`, `u(0) = u(1) = 0`,

where `K` is continuous and strictly positive on `[0, 1]`, and `P` is continuous on `[0, 1]`,
strictly positive on `(0, 1]`, and satisfies the integrability condition `∫₀¹ P(s)⁻¹ ds < ∞`
(which covers both regular operators `P(0) > 0` and power-degenerate operators `P(x) ~ c x^α`
with `0 ≤ α < 1`).

The proof constructs the Green's kernel `G(x, y) = Φ(min x y) (Φ(1) - Φ(max x y)) / Φ(1)` from
`Φ(x) = ∫₀ˣ P(s)⁻¹ ds`, symmetrizes it as `S(x, y) = √K(x) G(x, y) √K(y)` on `L²(0, 1)`, proves
compactness via Arzelà–Ascoli and positivity via the integral representation
`G(x, y) = ∫₀¹ P(s)⁻¹ (1_{s < x} - Φ(x)/Φ(1)) (1_{s < y} - Φ(y)/Φ(1)) ds`, extracts the top
eigenvalue `‖T‖ > 0` of the compact self-adjoint Green's operator `T`, and bootstraps
continuity of `φ₁` on `[0, 1]` together with pointwise differentiability of `φ₁` and `P · φ₁'`
on `(0, 1)` directly from the Green's integral equation.

## Main declarations

- `SturmLiouville.sturmGreenPotential`: the antiderivative `Φ(x) = ∫ s in Ioo 0 x, (P s)⁻¹`.
- `SturmLiouville.sturmGreenKernel`: the symmetric Green's kernel
  `Φ(min x y) * (Φ(1) - Φ(max x y)) / Φ(1)`.
- `SturmLiouville.exists_pos_eigenvalue_interval`: existence of `λ₁ > 0` and a nontrivial
  classical eigenfunction `φ₁` continuous on `[0, 1]` and differentiable on `(0, 1)`, with
  `P · φ₁'` differentiable on `(0, 1)`, solving `(P(x) φ₁'(x))' + λ₁ K(x) φ₁(x) = 0` on `(0, 1)`
  with `φ₁(0) = φ₁(1) = 0`.
- `SturmLiouville.exists_pos_eigenvalue_dirichlet_unit`: specialization to `P = 1, K = 1`.
-/

public section

open Filter MeasureTheory Module.End Real Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace SturmLiouville

/-- The potential `Φ(x) = ∫ s in Ioo 0 x, (P s)⁻¹` associated with the Sturm–Liouville
weight `P`. -/
@[expose]
noncomputable def sturmGreenPotential (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioo 0 x, (P s)⁻¹

/-- The Green's kernel `G(x, y) = Φ(min x y) * (Φ(1) - Φ(max x y)) / Φ(1)` for `-(P u')' = f`
with Dirichlet conditions `u(0) = u(1) = 0`. -/
@[expose]
noncomputable def sturmGreenKernel (P : ℝ → ℝ) (x y : ℝ) : ℝ :=
  sturmGreenPotential P (min x y) *
    (sturmGreenPotential P 1 - sturmGreenPotential P (max x y)) / sturmGreenPotential P 1

section PotentialAndKernel

variable {P : ℝ → ℝ}

@[simp]
theorem sturmGreenPotential_zero : sturmGreenPotential P 0 = 0 := by
  simp [sturmGreenPotential]

theorem sturmGreenPotential_nonneg (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    {x : ℝ} (hx1 : x ≤ 1) : 0 ≤ sturmGreenPotential P x := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro s hs
  exact inv_nonneg.mpr (hP_pos s ⟨hs.1, (hs.2.trans_le hx1).le⟩).le

theorem sturmGreenPotential_mono (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    {x y : ℝ} (hxy : x ≤ y) (hy1 : y ≤ 1) :
    sturmGreenPotential P x ≤ sturmGreenPotential P y := by
  rcases le_or_gt y 0 with hy0 | hypos
  · have hx0 : x ≤ 0 := hxy.trans hy0
    rw [sturmGreenPotential, sturmGreenPotential, Ioo_eq_empty_of_le hx0,
      Ioo_eq_empty_of_le hy0]
  · refine setIntegral_mono_set (hP_inv_int.mono_set (Ioo_subset_Ioo_right hy1))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        inv_nonneg.mpr (hP_pos s ⟨hs.1, (hs.2.trans_le hy1).le⟩).le)
      (Eventually.of_forall (Ioo_subset_Ioo_right hxy))

theorem sturmGreenPotential_pos (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < sturmGreenPotential P x := by
  rw [sturmGreenPotential, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      inv_nonneg.mpr (hP_pos s ⟨hs.1, (hs.2.trans_le hx1).le⟩).le)
    (hP_inv_int.mono_set (Ioo_subset_Ioo_right hx1))]
  have hsub : Ioo 0 x ⊆ Function.support (fun s ↦ (P s)⁻¹) ∩ Ioo 0 x := by
    intro s hs
    exact ⟨Function.mem_support.mpr
      (inv_ne_zero (hP_pos s ⟨hs.1, (hs.2.trans_le hx1).le⟩).ne'), hs⟩
  calc (0 : ℝ≥0∞) < volume (Ioo 0 x) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx0)
    _ ≤ volume (Function.support (fun s ↦ (P s)⁻¹) ∩ Ioo 0 x) := measure_mono hsub

theorem sturmGreenPotential_strictMonoOn (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    StrictMonoOn (sturmGreenPotential P) (Icc 0 1) := by
  intro x hx y hy hxy
  have hdiff : sturmGreenPotential P y - sturmGreenPotential P x =
      ∫ s in Ioc x y, (P s)⁻¹ := by
    simp only [sturmGreenPotential, ← integral_Ioc_eq_integral_Ioo]
    have hunion : Ioc 0 x ∪ Ioc x y = Ioc 0 y := Ioc_union_Ioc_eq_Ioc hx.1 hxy.le
    have hdisj : Disjoint (Ioc 0 x) (Ioc x y) := Ioc_disjoint_Ioc_of_le le_rfl
    have hinty : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioc 0 y) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hP_inv_int.mono_set (Ioo_subset_Ioo_right hy.2)
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
      (hinty.mono_set (Ioc_subset_Ioc_right hxy.le))
      (hinty.mono_set (Ioc_subset_Ioc_left hx.1))]
    ring
  have hpos : 0 < ∫ s in Ioc x y, (P s)⁻¹ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        inv_nonneg.mpr (hP_pos s ⟨hx.1.trans_lt hs.1, hs.2.trans hy.2⟩).le)
      (((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hP_inv_int).mono_set
        (Ioc_subset_Ioc hx.1 hy.2))]
    have hsub : Ioc x y ⊆ Function.support (fun s ↦ (P s)⁻¹) ∩ Ioc x y := by
      intro s hs
      exact ⟨Function.mem_support.mpr
        (inv_ne_zero (hP_pos s ⟨hx.1.trans_lt hs.1, hs.2.trans hy.2⟩).ne'), hs⟩
    calc (0 : ℝ≥0∞) < volume (Ioc x y) := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
      _ ≤ volume (Function.support (fun s ↦ (P s)⁻¹) ∩ Ioc x y) := measure_mono hsub
  linarith

theorem continuousOn_sturmGreenPotential
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    ContinuousOn (sturmGreenPotential P) (Icc 0 1) := by
  have hint_Ioc : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have heq : EqOn (sturmGreenPotential P) (fun x ↦ ∫ s in (0 : ℝ)..x, (P s)⁻¹) (Icc 0 1) := by
    intro x hx
    dsimp only
    rw [sturmGreenPotential, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  have hint_ivl : IntervalIntegrable (fun s ↦ (P s)⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_Ioc
  have hcont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, (P s)⁻¹) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint_ivl left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hcont
  exact hcont.congr heq

theorem hasDerivAt_sturmGreenPotential
    (hP_cont : ContinuousOn P (Icc 0 1))
    (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (sturmGreenPotential P) ((P x)⁻¹) x := by
  have hint_Ioc : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hcont_at : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun s ↦ (P s)⁻¹) t := by
    intro t ht
    have hP_at : ContinuousAt P t := hP_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact hP_at.inv₀ (hP_pos t ⟨ht.1, ht.2.le⟩).ne'
  have hint_x : IntervalIntegrable (fun s ↦ (P s)⁻¹) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr
      (hint_Ioc.mono_set (Ioc_subset_Ioc_right hx.2.le))
  have hd := intervalIntegral.integral_hasDerivAt_right
    hint_x
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcont_at x hx)
    (hcont_at x hx)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  rw [sturmGreenPotential, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]

theorem sturmGreenKernel_symm (x y : ℝ) :
    sturmGreenKernel P x y = sturmGreenKernel P y x := by
  simp [sturmGreenKernel, min_comm, max_comm]

theorem sturmGreenKernel_zero_left (y : ℝ) :
    sturmGreenKernel P 0 y = 0 := by
  rcases le_or_gt y 0 with hy0 | hypos
  · have hΦy : sturmGreenPotential P y = 0 := by
      rw [sturmGreenPotential, Ioo_eq_empty_of_le hy0, setIntegral_empty]
    simp [sturmGreenKernel, min_eq_right hy0, hΦy]
  · simp [sturmGreenKernel, min_eq_left hypos.le]

theorem sturmGreenKernel_one_left {y : ℝ} (hy : y ≤ 1) :
    sturmGreenKernel P 1 y = 0 := by
  simp [sturmGreenKernel, max_eq_left hy]

theorem sturmGreenKernel_nonneg (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ sturmGreenKernel P x y := by
  have hΦ1 : 0 < sturmGreenPotential P 1 :=
    sturmGreenPotential_pos hP_pos hP_inv_int zero_lt_one le_rfl
  have hmin : 0 ≤ sturmGreenPotential P (min x y) :=
    sturmGreenPotential_nonneg hP_pos (min_le_of_left_le hx.2)
  have hmax : sturmGreenPotential P (max x y) ≤ sturmGreenPotential P 1 :=
    sturmGreenPotential_mono hP_pos hP_inv_int (max_le hx.2 hy.2) le_rfl
  unfold sturmGreenKernel
  exact div_nonneg (mul_nonneg hmin (sub_nonneg.mpr hmax)) hΦ1.le

theorem sturmGreenKernel_pos (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < sturmGreenKernel P x y := by
  have hΦ1 : 0 < sturmGreenPotential P 1 :=
    sturmGreenPotential_pos hP_pos hP_inv_int zero_lt_one le_rfl
  have hmin : 0 < sturmGreenPotential P (min x y) :=
    sturmGreenPotential_pos hP_pos hP_inv_int (lt_min hx.1 hy.1) (min_le_of_left_le hx.2.le)
  have hmax_lt : max x y < 1 := max_lt hx.2 hy.2
  have hmax : sturmGreenPotential P (max x y) < sturmGreenPotential P 1 :=
    sturmGreenPotential_strictMonoOn hP_pos hP_inv_int
      ⟨(lt_max_of_lt_left hx.1).le, hmax_lt.le⟩ ⟨zero_le_one, le_rfl⟩ hmax_lt
  unfold sturmGreenKernel
  exact div_pos (mul_pos hmin (sub_pos.mpr hmax)) hΦ1

theorem continuousOn_sturmGreenKernel
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    ContinuousOn (Function.uncurry (sturmGreenKernel P)) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hΦ := continuousOn_sturmGreenPotential hP_inv_int
  have hmin : ContinuousOn (fun p : ℝ × ℝ ↦ sturmGreenPotential P (min p.1 p.2))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hΦ.comp (continuous_fst.min continuous_snd).continuousOn fun p hp ↦
      ⟨le_min hp.1.1 hp.2.1, min_le_of_left_le hp.1.2⟩
  have hmax : ContinuousOn (fun p : ℝ × ℝ ↦ sturmGreenPotential P (max p.1 p.2))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hΦ.comp (continuous_fst.max continuous_snd).continuousOn fun p hp ↦
      ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩
  unfold sturmGreenKernel Function.uncurry
  exact (hmin.mul (continuousOn_const.sub hmax)).div_const _

/-- Energy-factorization identity for the Green's kernel: for `x, y ∈ [0, 1]`,
`G(x, y) = ∫₀¹ P(s)⁻¹ (1_{(0, x)}(s) - Φ(x)/Φ(1)) (1_{(0, y)}(s) - Φ(y)/Φ(1)) ds`. -/
private theorem sturmGreenKernel_eq_integral (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    sturmGreenKernel P x y =
      ∫ s in Ioo 0 1, (P s)⁻¹ *
        ((Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s -
          sturmGreenPotential P x / sturmGreenPotential P 1) *
        ((Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) s -
          sturmGreenPotential P y / sturmGreenPotential P 1) := by
  set Φ := sturmGreenPotential P
  set cx := Φ x / Φ 1
  set cy := Φ y / Φ 1
  have hΦ1_ne : Φ 1 ≠ 0 := (sturmGreenPotential_pos hP_pos hP_inv_int zero_lt_one le_rfl).ne'
  have hint_ind : ∀ z ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun s ↦ (P s)⁻¹ * (Ioo 0 z).indicator (fun _ ↦ (1 : ℝ)) s) (Ioo 0 1) := by
    intro z _
    have heq : (fun s ↦ (P s)⁻¹ * (Ioo 0 z).indicator (fun _ ↦ (1 : ℝ)) s) =
        (Ioo 0 z).indicator (fun s ↦ (P s)⁻¹) := by
      ext s; by_cases hs : s ∈ Ioo 0 z <;> simp [hs]
    rw [heq]
    exact hP_inv_int.indicator measurableSet_Ioo
  have hval_ind : ∀ z ∈ Icc (0 : ℝ) 1,
      ∫ s in Ioo 0 1, (P s)⁻¹ * (Ioo 0 z).indicator (fun _ ↦ (1 : ℝ)) s = Φ z := by
    intro z hz
    have heq : (fun s ↦ (P s)⁻¹ * (Ioo 0 z).indicator (fun _ ↦ (1 : ℝ)) s) =
        (Ioo 0 z).indicator (fun s ↦ (P s)⁻¹) := by
      ext s; by_cases hs : s ∈ Ioo 0 z <;> simp [hs]
    rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right hz.2)]
    dsimp [Φ]; rfl
  have hmem : ∀ s : ℝ, s ∈ Ioo 0 (min x y) ↔ s ∈ Ioo 0 x ∧ s ∈ Ioo 0 y := by
    intro s; simp only [mem_Ioo, lt_min_iff]; tauto
  have heq_both : (fun s ↦ (P s)⁻¹ *
      (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s * (Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) s) =
      (Ioo 0 (min x y)).indicator (fun s ↦ (P s)⁻¹) := by
    ext s
    by_cases hs1 : s ∈ Ioo 0 x <;> by_cases hs2 : s ∈ Ioo 0 y <;>
      simp [hmem, hs1, hs2]
  have hint_both : IntegrableOn (fun s ↦ (P s)⁻¹ *
      (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s *
      (Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) s) (Ioo 0 1) := by
    rw [heq_both]
    exact hP_inv_int.indicator measurableSet_Ioo
  have hval_both : ∫ s in Ioo 0 1, (P s)⁻¹ *
      (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s *
      (Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) s = Φ (min x y) := by
    have hmin_mem : min x y ∈ Icc (0 : ℝ) 1 := ⟨le_min hx.1 hy.1, min_le_of_left_le hx.2⟩
    rw [heq_both, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right hmin_mem.2)]
    dsimp [Φ]; rfl
  let f1 : ℝ → ℝ := fun s ↦ (P s)⁻¹ *
    (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s * (Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) s
  let f2 : ℝ → ℝ := fun s ↦ cy * ((P s)⁻¹ * (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s)
  let f3 : ℝ → ℝ := fun s ↦ cx * ((P s)⁻¹ * (Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) s)
  let f4 : ℝ → ℝ := fun s ↦ (cx * cy) * (P s)⁻¹
  have hexpand : (fun s ↦ (P s)⁻¹ *
      ((Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s - cx) *
      ((Ioo 0 y).indicator (fun _ ↦ (1 : ℝ)) s - cy)) =
      fun s ↦ (f1 - f2) s - (f3 - f4) s := by
    ext s; dsimp [f1, f2, f3, f4]; ring
  have hint1 : IntegrableOn f1 (Ioo 0 1) := hint_both
  have hint2 : IntegrableOn f2 (Ioo 0 1) := (hint_ind x hx).const_mul cy
  have hint3 : IntegrableOn f3 (Ioo 0 1) := (hint_ind y hy).const_mul cx
  have hint4 : IntegrableOn f4 (Ioo 0 1) := hP_inv_int.const_mul (cx * cy)
  have hsub12 : (fun s ↦ (f1 - f2) s) = fun s ↦ f1 s - f2 s := rfl
  have hsub34 : (fun s ↦ (f3 - f4) s) = fun s ↦ f3 s - f4 s := rfl
  rw [hexpand, integral_sub (hint1.sub hint2) (hint3.sub hint4),
    hsub12, hsub34, integral_sub hint1 hint2, integral_sub hint3 hint4]
  dsimp [f1, f2, f3, f4]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    hval_both, hval_ind x hx, hval_ind y hy]
  change sturmGreenKernel P x y = Φ (min x y) - cy * Φ x - (cx * Φ y - cx * cy * Φ 1)
  have hminmax : Φ x * Φ y = Φ (min x y) * Φ (max x y) := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, mul_comm]
  dsimp [sturmGreenKernel, Φ, cx, cy]
  have hPhi1_ne : sturmGreenPotential P 1 ≠ 0 := hΦ1_ne
  have hminmax' : sturmGreenPotential P x * sturmGreenPotential P y =
      sturmGreenPotential P (min x y) * sturmGreenPotential P (max x y) := hminmax
  field_simp [hPhi1_ne]
  linear_combination hminmax'

end PotentialAndKernel

section GreenOperator

private noncomputable abbrev L2Unit := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

private noncomputable def symmKernel (P K : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt (K x) * sturmGreenKernel P x y * Real.sqrt (K y)

private theorem symmKernel_symm (P K : ℝ → ℝ) (x y : ℝ) :
    symmKernel P K x y = symmKernel P K y x := by
  simp only [symmKernel, sturmGreenKernel_symm x y]
  ring

private theorem continuousOn_symmKernel {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    ContinuousOn (Function.uncurry (symmKernel P K)) (Icc 0 1 ×ˢ Icc 0 1) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (K p.1)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hK_cont.comp continuous_fst.continuousOn fun _ hp ↦ (mem_prod.mp hp).1).sqrt
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (K p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hK_cont.comp continuous_snd.continuousOn fun _ hp ↦ (mem_prod.mp hp).2).sqrt
  exact (h1.mul (continuousOn_sturmGreenKernel hP_inv_int)).mul h2

private noncomputable def greenIntegralFn (P K : ℝ → ℝ) (f : L2Unit) (x : ℝ) : ℝ :=
  ∫ y in Ioo 0 1, symmKernel P K x y * f y

private theorem integrableOn_unit_of_memLp (f : L2Unit) :
    IntegrableOn (fun y ↦ (f : ℝ → ℝ) y) (Ioo 0 1) :=
  (Lp.memLp f).integrable one_le_two

private theorem integral_abs_le_norm_unit (f : L2Unit) :
    ∫ y in Ioo 0 1, |(f : ℝ → ℝ) y| ≤ ‖f‖ := by
  have h1 : eLpNorm (f : ℝ → ℝ) 1 (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) *
        ((volume.restrict (Ioo (0 : ℝ) 1)) univ) ^
          ((1 : ℝ) / ENNReal.toReal 1 - 1 / ENNReal.toReal 2) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (Lp.aestronglyMeasurable f)
  have hmeas : ((volume.restrict (Ioo (0 : ℝ) 1)) univ) ^
      ((1 : ℝ) / ENNReal.toReal 1 - 1 / ENNReal.toReal 2) = 1 := by
    simp [Real.volume_Ioo]
  rw [hmeas, mul_one, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_unit_of_memLp f)] at h1
  have hfin : ENNReal.ofReal (∫ y in Ioo 0 1, ‖(f : ℝ → ℝ) y‖) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.toReal_le_toReal hfin (Lp.eLpNorm_ne_top f),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at h1
  simpa only [Real.norm_eq_abs] using h1

private theorem exists_symmKernel_bound {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |symmKernel P K x y| ≤ M := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ :=
    hcomp.exists_bound_of_continuousOn (continuousOn_symmKernel hK_cont hP_inv_int)
  refine ⟨max M₀ 1, by positivity, fun x hx y hy ↦ ?_⟩
  exact (hM₀ (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)

private theorem integrableOn_symmKernel_mul {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    (f : L2Unit) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun y ↦ symmKernel P K x y * f y) (Ioo 0 1) := by
  obtain ⟨M, _, hM⟩ := exists_symmKernel_bound hK_cont hP_inv_int
  have hcont_y : ContinuousOn (fun y ↦ symmKernel P K x y) (Icc 0 1) :=
    (continuousOn_symmKernel hK_cont hP_inv_int).comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  refine ((integrableOn_unit_of_memLp f).norm.const_mul M).mono'
    ((hcont_y.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self).mul
      (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (hM x hx y (Ioo_subset_Icc_self hy)) (norm_nonneg ((f : ℝ → ℝ) y))

private theorem abs_greenIntegralFn_le {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |symmKernel P K x y| ≤ M)
    (f : L2Unit) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |greenIntegralFn P K f x| ≤ M * ‖f‖ := by
  calc |greenIntegralFn P K f x|
      ≤ ∫ y in Ioo 0 1, |symmKernel P K x y * f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioo 0 1, M * |(f : ℝ → ℝ) y| := by
        refine setIntegral_mono_on
          (integrableOn_symmKernel_mul hK_cont hP_inv_int f hx).abs
          ((integrableOn_unit_of_memLp f).abs.const_mul M) measurableSet_Ioo fun y hy ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM x hx y (Ioo_subset_Icc_self hy)) (abs_nonneg _)
    _ = M * ∫ y in Ioo 0 1, |(f : ℝ → ℝ) y| := integral_const_mul _ _
    _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_left (integral_abs_le_norm_unit f) hMpos.le

private theorem continuousOn_greenIntegralFn {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    (f : L2Unit) :
    ContinuousOn (greenIntegralFn P K f) (Icc 0 1) := by
  have hunif : UniformContinuousOn (Function.uncurry (symmKernel P K)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_symmKernel hK_cont hP_inv_int)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have h1 : 0 < ε / (‖f‖ + 1) := div_pos hε (by linarith [norm_nonneg f])
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (‖f‖ + 1)) h1
  refine ⟨δ, hδ, fun x' hx' hdist ↦ ?_⟩
  rw [Real.dist_eq, greenIntegralFn, greenIntegralFn,
    ← integral_sub (integrableOn_symmKernel_mul hK_cont hP_inv_int f hx')
      (integrableOn_symmKernel_mul hK_cont hP_inv_int f hx)]
  have hle : |∫ y in Ioo 0 1, (symmKernel P K x' y * f y - symmKernel P K x y * f y)| ≤
      ∫ y in Ioo 0 1, (ε / (‖f‖ + 1)) * |(f : ℝ → ℝ) y| := by
    calc |∫ y in Ioo 0 1, (symmKernel P K x' y * f y - symmKernel P K x y * f y)|
        ≤ ∫ y in Ioo 0 1, |symmKernel P K x' y * f y - symmKernel P K x y * f y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Ioo 0 1, (ε / (‖f‖ + 1)) * |(f : ℝ → ℝ) y| := by
          refine setIntegral_mono_on
            ((integrableOn_symmKernel_mul hK_cont hP_inv_int f hx').sub
              (integrableOn_symmKernel_mul hK_cont hP_inv_int f hx)).abs
            ((integrableOn_unit_of_memLp f).abs.const_mul _) measurableSet_Ioo fun y hy ↦ ?_
          have hsub : symmKernel P K x' y * f y - symmKernel P K x y * f y =
              (symmKernel P K x' y - symmKernel P K x y) * f y := by ring
          rw [hsub, abs_mul]
          have hpair : dist (x', y) (x, y) < δ := by
            simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hdist
          have hk := hmod (x', y) ⟨hx', Ioo_subset_Icc_self hy⟩
            (x, y) ⟨hx, Ioo_subset_Icc_self hy⟩ hpair
          rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hk
          exact mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)
  rw [integral_const_mul] at hle
  have hstep := hle.trans (mul_le_mul_of_nonneg_left (integral_abs_le_norm_unit f) h1.le)
  have hlt : (ε / (‖f‖ + 1)) * ‖f‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg f])]
    nlinarith [norm_nonneg f]
  exact hstep.trans_lt hlt

private noncomputable def greenOpBCF {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    L2Unit →L[ℝ] (Icc (0 : ℝ) 1 →ᵇ ℝ) := by
  let M := Classical.choose (exists_symmKernel_bound hK_cont hP_inv_int)
  have hMspec := Classical.choose_spec (exists_symmKernel_bound hK_cont hP_inv_int)
  refine LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨⟨fun x ↦ greenIntegralFn P K f x.1,
            continuousOn_iff_continuous_domRestrict.mp
              (continuousOn_greenIntegralFn hK_cont hP_inv_int f)⟩,
          2 * (M * ‖f‖), fun x y ↦ by
            have hx := abs_greenIntegralFn_le hK_cont hP_inv_int hMspec.1 hMspec.2 f x.2
            have hy := abs_greenIntegralFn_le hK_cont hP_inv_int hMspec.1 hMspec.2 f y.2
            calc dist (greenIntegralFn P K f x.1) (greenIntegralFn P K f y.1)
                ≤ |greenIntegralFn P K f x.1| + |greenIntegralFn P K f y.1| := by
                  rw [Real.dist_eq]; exact abs_sub _ _
              _ ≤ M * ‖f‖ + M * ‖f‖ := add_le_add hx hy
              _ = 2 * (M * ‖f‖) := by ring⟩
      map_add' := fun f g ↦ by
        ext x
        simp only [BoundedContinuousFunction.coe_mk, add_apply, greenIntegralFn]
        rw [← integral_add (integrableOn_symmKernel_mul hK_cont hP_inv_int f x.2)
          (integrableOn_symmKernel_mul hK_cont hP_inv_int g x.2)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext x
        simp only [BoundedContinuousFunction.coe_mk, smul_apply, smul_eq_mul,
          RingHom.id_apply, greenIntegralFn, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    M (fun f ↦ by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg hMspec.1.le (norm_nonneg f))]
      intro x
      exact abs_greenIntegralFn_le hK_cont hP_inv_int hMspec.1 hMspec.2 f x.2)

private noncomputable def bcfExt (g : Icc (0 : ℝ) 1 →ᵇ ℝ) : ℝ → ℝ :=
  fun x ↦ if hx : x ∈ Icc (0 : ℝ) 1 then g ⟨x, hx⟩ else 0

private theorem memLp_bcfExt (g : Icc (0 : ℝ) 1 →ᵇ ℝ) :
    MemLp (bcfExt g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine MemLp.of_bound ?_ ‖g‖ (ae_of_all _ fun x ↦ ?_)
  · have hcont : ContinuousOn (bcfExt g) (Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Icc (0 : ℝ) 1).domRestrict (bcfExt g) = g := by
        ext x
        exact dite_eq_left x.2
      rw [heq]
      exact g.continuous
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
  · dsimp [bcfExt]
    split_ifs with hx
    · simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨x, hx⟩
    · simp [norm_nonneg g]

private noncomputable def embedBCFtoL2 : (Icc (0 : ℝ) 1 →ᵇ ℝ) →L[ℝ] L2Unit :=
  LinearMap.mkContinuous
    { toFun := fun g : Icc (0 : ℝ) 1 →ᵇ ℝ ↦ (memLp_bcfExt g).toLp (bcfExt g)
      map_add' := fun (g₁ g₂ : Icc (0 : ℝ) 1 →ᵇ ℝ) ↦ by
        ext
        filter_upwards [(memLp_bcfExt (g₁ + g₂)).coeFn_toLp, (memLp_bcfExt g₁).coeFn_toLp,
          (memLp_bcfExt g₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_bcfExt g₁).toLp (bcfExt g₁))
            ((memLp_bcfExt g₂).toLp (bcfExt g₂))] with x hx12 hx1 hx2 hadd
        simp only [hadd, Pi.add_apply, hx12, hx1, hx2, bcfExt, add_apply]
        split_ifs <;> ring
      map_smul' := fun c (g : Icc (0 : ℝ) 1 →ᵇ ℝ) ↦ by
        ext
        filter_upwards [(memLp_bcfExt (c • g)).coeFn_toLp, (memLp_bcfExt g).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bcfExt g).toLp (bcfExt g))] with x hxc hx hsmul
        simp only [hsmul, Pi.smul_apply, smul_eq_mul, hxc, hx, bcfExt, smul_apply,
          RingHom.id_apply]
        split_ifs <;> ring }
    1 (fun (g : Icc (0 : ℝ) 1 →ᵇ ℝ) ↦ by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg g),
        ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) ENNReal.ofReal_ne_top]
      calc eLpNorm ((memLp_bcfExt g).toLp (bcfExt g)) 2 (volume.restrict (Ioo 0 1))
          ≤ (volume.restrict (Ioo (0 : ℝ) 1)) univ ^ (ENNReal.toReal (2 : ℝ≥0∞))⁻¹ *
              ENNReal.ofReal ‖g‖ := by
            refine eLpNorm_le_of_ae_bound
              (Lp.aestronglyMeasurable ((memLp_bcfExt g).toLp (bcfExt g))) ?_
            filter_upwards [(memLp_bcfExt g).coeFn_toLp] with x hx
            rw [hx]
            dsimp [bcfExt]
            split_ifs with hmem
            · simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨x, hmem⟩
            · simp [norm_nonneg g]
        _ = ENNReal.ofReal ‖g‖ := by
            simp [Real.volume_Ioo])

private noncomputable def greenOp {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    L2Unit →L[ℝ] L2Unit :=
  embedBCFtoL2.comp (greenOpBCF hK_cont hP_inv_int)

private theorem greenOp_coeFn {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    (f : L2Unit) :
    (greenOp hK_cont hP_inv_int f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      greenIntegralFn P K f := by
  simp only [greenOp, ContinuousLinearMap.comp_apply, embedBCFtoL2, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [(memLp_bcfExt _).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [hx, bcfExt, dite_eq_left (Ioo_subset_Icc_self hmem)]
  rfl

private theorem isCompactOperator_greenOp {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    IsCompactOperator (greenOp hK_cont hP_inv_int) := by
  rw [greenOp]
  refine (?_ : IsCompactOperator (greenOpBCF hK_cont hP_inv_int)).clm_comp embedBCFtoL2
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (greenOpBCF hK_cont hP_inv_int).toLinearMap zero_lt_one).2 ?_
  obtain ⟨M, hMpos, hM⟩ := exists_symmKernel_bound hK_cont hP_inv_int
  have hunif : UniformContinuousOn (Function.uncurry (symmKernel P K)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_symmKernel hK_cont hP_inv_int)
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
    (isCompact_closedBall 0 M) _ (fun g x hg ↦ ?_) ?_
  · rcases hg with ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hfnorm : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    calc |greenIntegralFn P K f x.1| ≤ M * ‖f‖ :=
          abs_greenIntegralFn_le hK_cont hP_inv_int hMpos hM f x.2
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hfnorm hMpos.le
      _ = M := mul_one M
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x' hdist ⟨g, f, hf, hg_eq⟩ ↦ ?_⟩
    have hfnorm : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    have hg_apply : ∀ z : Icc (0 : ℝ) 1, g z = greenIntegralFn P K f z.1 := by
      intro z
      rw [← hg_eq]
      rfl
    rw [Real.dist_eq, hg_apply x, hg_apply x', abs_sub_comm]
    have hdiff : greenIntegralFn P K f x'.1 - greenIntegralFn P K f x.1 =
        ∫ y in Ioo 0 1, (symmKernel P K x'.1 y - symmKernel P K x.1 y) * f y := by
      rw [greenIntegralFn, greenIntegralFn,
        ← integral_sub (integrableOn_symmKernel_mul hK_cont hP_inv_int f x'.2)
          (integrableOn_symmKernel_mul hK_cont hP_inv_int f x.2)]
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring
    rw [hdiff]
    have hle : |∫ y in Ioo 0 1, (symmKernel P K x'.1 y - symmKernel P K x.1 y) * f y| ≤
        ∫ y in Ioo 0 1, (ε / 2) * |(f : ℝ → ℝ) y| := by
      calc |∫ y in Ioo 0 1, (symmKernel P K x'.1 y - symmKernel P K x.1 y) * f y|
          ≤ ∫ y in Ioo 0 1, |(symmKernel P K x'.1 y - symmKernel P K x.1 y) * f y| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y in Ioo 0 1, (ε / 2) * |(f : ℝ → ℝ) y| := by
            have hint_diff : IntegrableOn
                (fun y ↦ |(symmKernel P K x'.1 y - symmKernel P K x.1 y) * f y|) (Ioo 0 1) :=
              (((integrableOn_symmKernel_mul hK_cont hP_inv_int f x'.2).sub
                (integrableOn_symmKernel_mul hK_cont hP_inv_int f x.2)).abs).congr
                (Eventually.of_forall fun y ↦ by dsimp; ring_nf)
            refine setIntegral_mono_on hint_diff
              ((integrableOn_unit_of_memLp f).abs.const_mul _) measurableSet_Ioo fun y hy ↦ ?_
            rw [abs_mul]
            have hpair : dist (x'.1, y) (x.1, y) < δ := by
              simpa [Prod.dist_eq, max_eq_left dist_nonneg, Subtype.dist_eq] using hdist
            have hk := hmod (x'.1, y) ⟨x'.2, Ioo_subset_Icc_self hy⟩
              (x.1, y) ⟨x.2, Ioo_subset_Icc_self hy⟩ hpair
            rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hk
            exact mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)
    rw [integral_const_mul] at hle
    calc |∫ y in Ioo 0 1, (symmKernel P K x'.1 y - symmKernel P K x.1 y) * f y|
        ≤ (ε / 2) * ∫ y in Ioo 0 1, |(f : ℝ → ℝ) y| := hle
      _ ≤ (ε / 2) * ‖f‖ := mul_le_mul_of_nonneg_left (integral_abs_le_norm_unit f) (half_pos hε).le
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hfnorm (half_pos hε).le
      _ < ε := by linarith

private theorem isSymmetric_greenOp {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    LinearMap.IsSymmetric (greenOp hK_cont hP_inv_int : L2Unit →ₗ[ℝ] L2Unit) := by
  intro f g
  obtain ⟨M, _, hM⟩ := exists_symmKernel_bound hK_cont hP_inv_int
  have h1 : ⟪greenOp hK_cont hP_inv_int f, g⟫_ℝ =
      ∫ x in Ioo 0 1, greenIntegralFn P K f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [greenOp_coeFn hK_cont hP_inv_int f] with x hx
    simp [hx, mul_comm]
  have h2 : ⟪f, greenOp hK_cont hP_inv_int g⟫_ℝ =
      ∫ y in Ioo 0 1, f y * greenIntegralFn P K g y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [greenOp_coeFn hK_cont hP_inv_int g] with y hy
    simp [hy, mul_comm]
  change ⟪greenOp hK_cont hP_inv_int f, g⟫_ℝ = ⟪f, greenOp hK_cont hP_inv_int g⟫_ℝ
  rw [h1, h2]
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ symmKernel P K p.1 p.2 * f p.2 * g p.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hdom : Integrable
        (fun p : ℝ × ℝ ↦ M * |(f : ℝ → ℝ) p.2| * |(g : ℝ → ℝ) p.1|)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have h1' : Integrable (fun x : ℝ ↦ |(g : ℝ → ℝ) x|) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (integrableOn_unit_of_memLp g).abs
      have h2' : Integrable (fun y : ℝ ↦ M * |(f : ℝ → ℝ) y|) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (integrableOn_unit_of_memLp f).abs.const_mul M
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1'.mul_prod h2'
    refine hdom.mono' ?_ ?_
    · have hmeas_S : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ symmKernel P K p.1 p.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
        have hcont : ContinuousOn
            (fun p : ℝ × ℝ ↦ symmKernel P K p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
          continuousOn_symmKernel hK_cont hP_inv_int
        have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
          prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
        rw [Measure.prod_restrict]
        exact (hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set hsub
      have hmeas_f2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f : ℝ → ℝ) p.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hmeas_g1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (g : ℝ → ℝ) p.1)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
        (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      exact (hmeas_S.mul hmeas_f2).mul hmeas_g1
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
      filter_upwards with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hM p.1 (Ioo_subset_Icc_self hp.1) p.2 (Ioo_subset_Icc_self hp.2))
          (abs_nonneg _)) (abs_nonneg _)
  have hleft : ∫ x in Ioo 0 1, greenIntegralFn P K f x * g x =
      ∫ p : ℝ × ℝ, symmKernel P K p.1 p.2 * f p.2 * g p.1
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [greenIntegralFn]
    rw [← integral_mul_const]
  have hright : ∫ y in Ioo 0 1, f y * greenIntegralFn P K g y =
      ∫ p : ℝ × ℝ, symmKernel P K p.1 p.2 * f p.2 * g p.1
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [integral_prod_symm _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp [greenIntegralFn]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [symmKernel_symm P K x y]
    ring
  exact hleft.trans hright.symm

private theorem inner_greenOp_self_nonneg {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    (f : L2Unit) :
    0 ≤ ⟪f, greenOp hK_cont hP_inv_int f⟫_ℝ := by
  have h1 : ⟪f, greenOp hK_cont hP_inv_int f⟫_ℝ =
      ∫ x in Ioo 0 1, f x * greenIntegralFn P K f x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [greenOp_coeFn hK_cont hP_inv_int f] with x hx
    simp [hx, mul_comm]
  rw [h1]
  set Φ := sturmGreenPotential P
  let ψ : ℝ → ℝ → ℝ := fun x s ↦
    Real.sqrt (K x) * f x * ((Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s - Φ x / Φ 1)
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont.sqrt
  have hΦ_cont := continuousOn_sturmGreenPotential hP_inv_int
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  have hΦ1_pos : 0 < Φ 1 := sturmGreenPotential_pos hP_pos hP_inv_int zero_lt_one le_rfl
  let Cψ : ℝ := max MK 0 * (1 + max MΦ 0 / Φ 1)
  have hCψ_nonneg : 0 ≤ Cψ := by positivity
  have hψ_bound : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, |ψ x s| ≤ Cψ * |(f : ℝ → ℝ) x| := by
    intro x hx s _
    dsimp [ψ]
    rw [abs_mul, abs_mul]
    have hK_le : |Real.sqrt (K x)| ≤ max MK 0 :=
      (hMK x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
    have hind_le : |(Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s - Φ x / Φ 1| ≤
        1 + max MΦ 0 / Φ 1 := by
      calc |(Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s - Φ x / Φ 1|
          ≤ |(Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s| + |Φ x / Φ 1| := abs_sub _ _
        _ ≤ 1 + max MΦ 0 / Φ 1 := by
          refine add_le_add ?_ ?_
          · by_cases hs : s ∈ Ioo 0 x <;> simp [hs]
          · rw [abs_div, abs_of_pos hΦ1_pos]
            exact div_le_div_of_nonneg_right
              ((hMΦ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)) hΦ1_pos.le
    calc |Real.sqrt (K x)| * |(f : ℝ → ℝ) x| *
            |(Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s - Φ x / Φ 1|
        ≤ max MK 0 * |(f : ℝ → ℝ) x| * (1 + max MΦ 0 / Φ 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)) hind_le (abs_nonneg _)
            (mul_nonneg (le_max_right _ _) (abs_nonneg _))
      _ = Cψ * |(f : ℝ → ℝ) x| := by dsimp [Cψ]; ring
  have hint_triple : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (P q.2)⁻¹ * ψ q.1.1 q.2 * ψ q.1.2 q.2)
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
        (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
        (P q.2)⁻¹ * (Cψ * |(f : ℝ → ℝ) q.1.1|) * (Cψ * |(f : ℝ → ℝ) q.1.2|))
        (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
          (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have hf1 : Integrable (fun x : ℝ ↦ Cψ * |(f : ℝ → ℝ) x|)
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (integrableOn_unit_of_memLp f).abs.const_mul Cψ
      have hprod12 : Integrable
          (fun p : ℝ × ℝ ↦ (Cψ * |(f : ℝ → ℝ) p.1|) * (Cψ * |(f : ℝ → ℝ) p.2|))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
        hf1.mul_prod hf1
      simpa [mul_assoc, mul_left_comm, mul_comm] using hprod12.mul_prod hP_inv_int
    refine hdom.mono' ?_ ?_
    · have hmeas_K : AEStronglyMeasurable (fun x : ℝ ↦ Real.sqrt (K x))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (hK_cont.sqrt.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
      have hmeas_Φ : AEStronglyMeasurable (fun x : ℝ ↦ Φ x / Φ 1)
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ((hΦ_cont.div_const (Φ 1)).aestronglyMeasurable measurableSet_Icc).mono_set
          Ioo_subset_Icc_self
      have hmeas_ind : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (Ioo 0 p.1).indicator (fun _ ↦ (1 : ℝ)) p.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
        have hset : {p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1} =
            {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1} := by
          ext p; simp [and_comm]
        have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1} := by
          rw [hset]
          exact (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_fst)
        have heq : (fun p : ℝ × ℝ ↦ (Ioo 0 p.1).indicator (fun _ ↦ (1 : ℝ)) p.2) =
            {p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext p
          by_cases hp : p.2 ∈ Ioo 0 p.1 <;>
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte]
        rw [heq]
        exact (aestronglyMeasurable_const).indicator hmeas_set
      have hmeas_Kf : AEStronglyMeasurable (fun x : ℝ ↦ Real.sqrt (K x) * (f : ℝ → ℝ) x)
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        hmeas_K.mul (Lp.aestronglyMeasurable f)
      have hmeas_ψ1 : AEStronglyMeasurable
          (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.2)
          (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
            (volume.restrict (Ioo (0 : ℝ) 1))) := by
        dsimp [ψ]
        have hm1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ Real.sqrt (K q.1.1) * f q.1.1)
            (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
              (volume.restrict (Ioo (0 : ℝ) 1))) :=
          (hmeas_Kf.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hm2 : AEStronglyMeasurable
            (fun q : (ℝ × ℝ) × ℝ ↦
              (Ioo 0 q.1.1).indicator (fun _ ↦ (1 : ℝ)) q.2 - Φ q.1.1 / Φ 1)
            (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
              (volume.restrict (Ioo (0 : ℝ) 1))) :=
          (hmeas_ind.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.prodMap
              (QuasiMeasurePreserving.id (volume.restrict (Ioo (0 : ℝ) 1))))).sub
            ((hmeas_Φ.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)
        exact hm1.mul hm2
      have hmeas_ψ2 : AEStronglyMeasurable
          (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.2 q.2)
          (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
            (volume.restrict (Ioo (0 : ℝ) 1))) := by
        dsimp [ψ]
        have hm1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ Real.sqrt (K q.1.2) * f q.1.2)
            (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
              (volume.restrict (Ioo (0 : ℝ) 1))) :=
          (hmeas_Kf.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hm2 : AEStronglyMeasurable
            (fun q : (ℝ × ℝ) × ℝ ↦
              (Ioo 0 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 - Φ q.1.2 / Φ 1)
            (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
              (volume.restrict (Ioo (0 : ℝ) 1))) :=
          (hmeas_ind.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd.prodMap
              (QuasiMeasurePreserving.id (volume.restrict (Ioo (0 : ℝ) 1))))).sub
            ((hmeas_Φ.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)
        exact hm1.mul hm2
      have hmeas_P2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ (P q.2)⁻¹)
          (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
            (volume.restrict (Ioo (0 : ℝ) 1))) :=
        hP_inv_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact (hmeas_P2.mul hmeas_ψ1).mul hmeas_ψ2
    · have hmeas_all : MeasurableSet ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1) :=
        (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
      have hprod_eq :
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
            (volume.restrict (Ioo (0 : ℝ) 1)) =
          ((volume.prod volume).prod volume).restrict
            ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
      rw [hprod_eq, ae_restrict_iff' hmeas_all]
      filter_upwards with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (hP_pos q.2 ⟨hq.2.1, hq.2.2.le⟩)), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (b := Cψ * |(f : ℝ → ℝ) q.1.1|) (d := Cψ * |(f : ℝ → ℝ) q.1.2|)
          (hψ_bound q.1.1 hq.1.1 q.2 hq.2) (hψ_bound q.1.2 hq.1.2 q.2 hq.2)
          (abs_nonneg _) (by positivity))
        (inv_nonneg.mpr (hP_pos q.2 ⟨hq.2.1, hq.2.2.le⟩).le)
  have hinner_eq : ∫ x in Ioo 0 1, f x * greenIntegralFn P K f x =
      ∫ s in Ioo 0 1, (P s)⁻¹ * (∫ x in Ioo 0 1, ψ x s) ^ 2 := by
    have hstep1 : ∫ x in Ioo 0 1, f x * greenIntegralFn P K f x =
        ∫ p : ℝ × ℝ, (∫ s in Ioo 0 1, (P s)⁻¹ * ψ p.1 s * ψ p.2 s)
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      rw [integral_prod _ hint_triple.integral_prod_left]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp [greenIntegralFn]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [symmKernel, sturmGreenKernel_eq_integral hP_pos hP_inv_int
        (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)]
      simp only [← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp [ψ]; ring
    rw [hstep1, ← integral_prod _ hint_triple, integral_prod_symm _ hint_triple]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1 : Integrable (fun x : ℝ ↦ ψ x s) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine ((integrableOn_unit_of_memLp f).abs.const_mul Cψ).mono' ?_ ?_
      · have hmeas_K : AEStronglyMeasurable (fun x : ℝ ↦ Real.sqrt (K x))
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (hK_cont.sqrt.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
        have hmeas_Φ : AEStronglyMeasurable (fun x : ℝ ↦ Φ x / Φ 1)
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          ((hΦ_cont.div_const (Φ 1)).aestronglyMeasurable measurableSet_Icc).mono_set
            Ioo_subset_Icc_self
        have hmeas_ind : AEStronglyMeasurable
            (fun x : ℝ ↦ (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s)
            (volume.restrict (Ioo (0 : ℝ) 1)) := by
          have heq : (fun x : ℝ ↦ (Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) s) =
              (Ioi s).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; by_cases hx : s < x <;> simp [hs.1, hx]
          rw [heq]
          exact aestronglyMeasurable_const.indicator measurableSet_Ioi
        exact ((hmeas_K.mul (Lp.aestronglyMeasurable f)).mul (hmeas_ind.sub hmeas_Φ))
      · rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with x hx
        rw [Real.norm_eq_abs]
        exact hψ_bound x hx s hs
    have hint_s : Integrable (fun p : ℝ × ℝ ↦ (P s)⁻¹ * ψ p.1 s * ψ p.2 s)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      simpa [mul_assoc] using (h1.mul_prod h1).const_mul (P s)⁻¹
    rw [integral_prod _ hint_s]
    have hpull : (fun x : ℝ ↦ ∫ y in Ioo 0 1, (P s)⁻¹ * ψ x s * ψ y s) =
        fun x : ℝ ↦ (P s)⁻¹ * ψ x s * ∫ y in Ioo 0 1, ψ y s := by
      ext x
      rw [integral_const_mul]
    rw [hpull, integral_mul_const, integral_const_mul]
    ring
  rw [hinner_eq]
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  exact mul_nonneg (inv_nonneg.mpr (hP_pos s ⟨hs.1, hs.2.le⟩).le) (sq_nonneg _)

private theorem greenOp_ne_zero {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hK_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < K x)
    (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    greenOp hK_cont hP_inv_int ≠ 0 := by
  let f₀ : L2Unit :=
    (MemLp.of_bound (f := fun _ : ℝ ↦ (1 : ℝ)) aestronglyMeasurable_const 1
      (ae_of_all (volume.restrict (Ioo (0 : ℝ) 1)) fun _ ↦ by norm_num)).toLp _
  have hf₀_ae : (f₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp _
  intro hzero
  have hinner : ⟪f₀, greenOp hK_cont hP_inv_int f₀⟫_ℝ = 0 := by
    rw [hzero, zero_apply, inner_zero_right]
  have hpos : 0 < ⟪f₀, greenOp hK_cont hP_inv_int f₀⟫_ℝ := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hae : (fun x ↦ (greenOp hK_cont hP_inv_int f₀ : ℝ → ℝ) x * (f₀ : ℝ → ℝ) x)
        =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ greenIntegralFn P K f₀ x := by
      filter_upwards [greenOp_coeFn hK_cont hP_inv_int f₀, hf₀_ae] with x hx1 hx2
      rw [hx1, hx2, mul_one]
    rw [integral_congr_ae hae, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ ?_))
      ((continuousOn_greenIntegralFn hK_cont hP_inv_int f₀).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)]
    · have hsub : Ioo (0 : ℝ) 1 ⊆
          Function.support (greenIntegralFn P K f₀) ∩ Ioo 0 1 := by
        intro x hx
        refine ⟨Function.mem_support.mpr (ne_of_gt ?_), hx⟩
        dsimp [greenIntegralFn]
        have hae_y : (fun y ↦ symmKernel P K x y * (f₀ : ℝ → ℝ) y)
            =ᵐ[volume.restrict (Ioo 0 1)] fun y ↦ symmKernel P K x y := by
          filter_upwards [hf₀_ae] with y hy; rw [hy, mul_one]
        rw [integral_congr_ae hae_y]
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y hy ↦ ?_))
          ((((continuousOn_symmKernel hK_cont hP_inv_int).comp
            (continuousOn_const.prodMk continuousOn_id)
            fun y hy ↦ ⟨Ioo_subset_Icc_self hx, hy⟩)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)).2 ?_
        · dsimp [symmKernel]
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (sturmGreenKernel_nonneg hP_pos hP_inv_int
              (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)))
            (Real.sqrt_nonneg _)
        · have hsub_y : Ioo (0 : ℝ) 1 ⊆
              Function.support (fun y ↦ symmKernel P K x y) ∩ Ioo 0 1 := by
            intro y hy
            refine ⟨Function.mem_support.mpr (ne_of_gt ?_), hy⟩
            dsimp [symmKernel]
            exact mul_pos (mul_pos (Real.sqrt_pos.mpr (hK_pos x (Ioo_subset_Icc_self hx)))
              (sturmGreenKernel_pos hP_pos hP_inv_int hx hy))
              (Real.sqrt_pos.mpr (hK_pos y (Ioo_subset_Icc_self hy)))
          calc (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; simp
            _ ≤ volume (Function.support (fun y ↦ symmKernel P K x y) ∩ Ioo 0 1) :=
              measure_mono hsub_y
      calc (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; simp
        _ ≤ volume (Function.support (greenIntegralFn P K f₀) ∩ Ioo 0 1) := measure_mono hsub
    · dsimp [greenIntegralFn]
      have hae_y : (fun y ↦ symmKernel P K x y * (f₀ : ℝ → ℝ) y)
          =ᵐ[volume.restrict (Ioo 0 1)] fun y ↦ symmKernel P K x y := by
        filter_upwards [hf₀_ae] with y hy; rw [hy, mul_one]
      rw [integral_congr_ae hae_y]
      refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
      dsimp [symmKernel]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (sturmGreenKernel_nonneg hP_pos hP_inv_int
          (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)))
        (Real.sqrt_nonneg _)
  linarith

private theorem exists_top_eigenvector_greenOp {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hK_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < K x)
    (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    ∃ (ν : ℝ) (w : L2Unit), 0 < ν ∧ w ≠ 0 ∧ greenOp hK_cont hP_inv_int w = ν • w := by
  set T := greenOp hK_cont hP_inv_int
  have hTne : T ≠ 0 := greenOp_ne_zero hK_cont hK_pos hP_pos hP_inv_int
  have hcompact : IsCompactOperator T := isCompactOperator_greenOp hK_cont hP_inv_int
  have hsym : LinearMap.IsSymmetric (T : L2Unit →ₗ[ℝ] L2Unit) :=
    isSymmetric_greenOp hK_cont hP_inv_int
  obtain ⟨s, b, nu, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hcompact hsym
  have heig : ∀ i : s, T (b i) = nu i • b i := by
    intro i
    have hmem : (i : L2Unit) ∈ eigenspace (T : Module.End ℝ L2Unit) (nu i) := (hev i).1
    rw [mem_eigenspace_iff] at hmem
    have hbi : b i = (i : L2Unit) := congr_fun hb i
    simpa [hbi] using hmem
  have hex_i : ∃ i : s, nu i ≠ 0 := by
    by_contra hall_zero
    push Not at hall_zero
    apply hTne
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [zero_apply]
    have hsum := T.hasSum_smul_repr_of_apply_eq_smul b nu heig y
    have hzero_term : (fun i : s ↦ nu i • b.repr y i • b i) = fun _ ↦ (0 : L2Unit) := by
      ext i; simp [hall_zero i]
    rw [hzero_term] at hsum
    exact hsum.unique hasSum_zero
  obtain ⟨i, hnu_ne⟩ := hex_i
  have hweig : T (b i) = nu i • b i := heig i
  have hwne : b i ≠ 0 := by
    have hbi : b i = (i : L2Unit) := congr_fun hb i
    rw [hbi]
    exact (hev i).2
  have hnonneg : 0 ≤ nu i := by
    have h1 : 0 ≤ ⟪b i, T (b i)⟫_ℝ :=
      inner_greenOp_self_nonneg hK_cont hP_pos hP_inv_int (b i)
    rw [hweig, real_inner_smul_right] at h1
    exact nonneg_of_mul_nonneg_left h1 (real_inner_self_pos.mpr hwne)
  exact ⟨nu i, b i, lt_of_le_of_ne hnonneg hnu_ne.symm, hwne, hweig⟩

end GreenOperator

section EigenvalueTheorem

/-- Differentiation of the Green's integral operator `u(x) = ∫₀¹ G(x, y) g(y) dy` for continuous `g`
on `[0, 1]`: `u(0) = u(1) = 0`, `u` is differentiable on `(0, 1)`, `P u'` is differentiable on
`(0, 1)`, and `(P(x) u'(x))' + g(x) = 0` for all `x ∈ (0, 1)`. -/
private theorem hasDerivAt_green_integral {P g : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1))
    (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) :
    let u : ℝ → ℝ := fun x ↦ ∫ y in Ioo 0 1, sturmGreenKernel P x y * g y
    u 0 = 0 ∧ u 1 = 0 ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ u x ∧
      DifferentiableAt ℝ (fun t ↦ P t * deriv u t) x ∧
      deriv (fun t ↦ P t * deriv u t) x + g x = 0 := by
  intro u
  set Φ := sturmGreenPotential P
  have hΦ1_pos : 0 < Φ 1 := sturmGreenPotential_pos hP_pos hP_inv_int zero_lt_one le_rfl
  have hΦ1_ne : Φ 1 ≠ 0 := hΦ1_pos.ne'
  have hΦ_cont := continuousOn_sturmGreenPotential hP_inv_int
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · dsimp [u]; simp [sturmGreenKernel_zero_left]
  · dsimp [u]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [sturmGreenKernel_one_left hy.2.le, zero_mul]
  · -- Split `u(t)` for `t ∈ (0, 1)` into `(1 - Φ(t)/Φ(1)) * A(t) + Φ(t) * B(t)`
    let fA : ℝ → ℝ := fun y ↦ Φ y * g y
    let fB : ℝ → ℝ := fun y ↦ (1 - Φ y / Φ 1) * g y
    have hfA_cont : ContinuousOn fA (Icc 0 1) := hΦ_cont.mul hg_cont
    have hfB_cont : ContinuousOn fB (Icc 0 1) :=
      (continuousOn_const.sub (hΦ_cont.div_const (Φ 1))).mul hg_cont
    let A : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, fA y
    let B : ℝ → ℝ := fun t ↦ ∫ y in t..1, fB y
    have hu_split : ∀ t ∈ Ioo (0 : ℝ) 1,
        u t = (1 - Φ t / Φ 1) * A t + Φ t * B t := by
      intro t ht
      have h1 : IntegrableOn (fun y ↦ sturmGreenKernel P t y * g y) (Ioc 0 1) :=
        (((continuousOn_sturmGreenKernel hP_inv_int).comp
          (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨Ioo_subset_Icc_self ht, hy⟩).mul
          hg_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      dsimp [u]
      rw [← integral_Ioc_eq_integral_Ioo]
      have hunion : Ioc 0 t ∪ Ioc t 1 = Ioc 0 1 := Ioc_union_Ioc_eq_Ioc ht.1.le ht.2.le
      rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (h1.mono_set (Ioc_subset_Ioc_right ht.2.le)) (h1.mono_set (Ioc_subset_Ioc_left ht.1.le))]
      have hleft : ∫ y in Ioc 0 t, sturmGreenKernel P t y * g y = (1 - Φ t / Φ 1) * A t := by
        dsimp [A]
        rw [intervalIntegral.integral_of_le ht.1.le, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        have hty : y ≤ t := hy.2
        have hne : sturmGreenPotential P 1 ≠ 0 := hΦ1_ne
        unfold sturmGreenKernel fA
        rw [min_eq_right hty, max_eq_left hty]
        field_simp [hne]
        ring
      have hright : ∫ y in Ioc t 1, sturmGreenKernel P t y * g y = Φ t * B t := by
        dsimp [B]
        rw [intervalIntegral.integral_of_le ht.2.le, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        have hty : t ≤ y := hy.1.le
        have hne : sturmGreenPotential P 1 ≠ 0 := hΦ1_ne
        unfold sturmGreenKernel fB
        rw [min_eq_left hty, max_eq_right hty]
        field_simp [hne]
        ring
      rw [hleft, hright]
    have hΦ_at : HasDerivAt Φ ((P x)⁻¹) x :=
      hasDerivAt_sturmGreenPotential hP_cont hP_pos hP_inv_int hx
    have hA_at : HasDerivAt A (fA x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hfA_cont.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        ((hfA_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hfA_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hB_at : HasDerivAt B (-fB x) x :=
      intervalIntegral.integral_hasDerivAt_left
        ((hfB_cont.mono (Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le)
        ((hfB_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hfB_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have h1sub_at : HasDerivAt (fun t ↦ 1 - Φ t / Φ 1) (-((P x)⁻¹ / Φ 1)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hΦ_at.div_const (Φ 1)) using 1
      ring
    have hprod_at : HasDerivAt (fun t ↦ (1 - Φ t / Φ 1) * A t + Φ t * B t)
        ((P x)⁻¹ * (-(A x / Φ 1) + B x)) x := by
      have h1 := h1sub_at.mul hA_at
      have h2 := hΦ_at.mul hB_at
      convert h1.add h2 using 1
      dsimp [fA, fB]
      field_simp [hΦ1_ne, (hP_pos x ⟨hx.1, hx.2.le⟩).ne']
      ring
    have hu_at : HasDerivAt u ((P x)⁻¹ * (-(A x / Φ 1) + B x)) x :=
      hprod_at.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hu_split)
    have hP_deriv_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
        P t * deriv u t = -(A t / Φ 1) + B t := by
      intro t ht
      have hPt_pos : 0 < P t := hP_pos t ⟨ht.1, ht.2.le⟩
      have hΦ_t : HasDerivAt Φ ((P t)⁻¹) t :=
        hasDerivAt_sturmGreenPotential hP_cont hP_pos hP_inv_int ht
      have hA_t : HasDerivAt A (fA t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hfA_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          ((hfA_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hfA_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have hB_t : HasDerivAt B (-fB t) t :=
        intervalIntegral.integral_hasDerivAt_left
          ((hfB_cont.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)
          ((hfB_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hfB_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have h1sub_t : HasDerivAt (fun s ↦ 1 - Φ s / Φ 1) (-((P t)⁻¹ / Φ 1)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hΦ_t.div_const (Φ 1)) using 1
        ring
      have hprod_t : HasDerivAt (fun s ↦ (1 - Φ s / Φ 1) * A s + Φ s * B s)
          ((P t)⁻¹ * (-(A t / Φ 1) + B t)) t := by
        convert (h1sub_t.mul hA_t).add (hΦ_t.mul hB_t) using 1
        dsimp [fA, fB]
        field_simp [hΦ1_ne, hPt_pos.ne']
        ring
      have hu_t : HasDerivAt u ((P t)⁻¹ * (-(A t / Φ 1) + B t)) t :=
        hprod_t.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hu_split)
      rw [hu_t.deriv]
      field_simp [hPt_pos.ne']
    have hRHS_at : HasDerivAt (fun t ↦ -(A t / Φ 1) + B t) (-g x) x := by
      convert (hA_at.div_const (Φ 1)).neg.add hB_at using 1
      dsimp [fA, fB]
      field_simp [hΦ1_ne]
      ring
    have hPu_at : HasDerivAt (fun t ↦ P t * deriv u t) (-g x) x :=
      hRHS_at.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hP_deriv_eq)
    refine ⟨hu_at.differentiableAt, hPu_at.differentiableAt, ?_⟩
    rw [hPu_at.deriv]
    ring

/-- **Principal eigenvalue and classical eigenfunction of a singular one-dimensional
Sturm–Liouville operator on `(0, 1)`**:
if `K` is continuous and strictly positive on `[0, 1]`, and `P` is continuous on `[0, 1]`,
strictly positive on `(0, 1]`, and satisfies `∫₀¹ P(s)⁻¹ ds < ∞`, then there exist `λ₁ > 0`
and a nontrivial function `φ₁` continuous on `[0, 1]` with `φ₁(0) = φ₁(1) = 0` such that
`(P(x) φ₁'(x))' + λ₁ K(x) φ₁(x) = 0` for all `x ∈ (0, 1)`. -/
theorem exists_pos_eigenvalue_interval {P K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Icc 0 1))
    (hK_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < K x)
    (hP_cont : ContinuousOn P (Icc 0 1))
    (hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P x)
    (hP_inv_int : IntegrableOn (fun s ↦ (P s)⁻¹) (Ioo 0 1)) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ),
      0 < lam ∧
      ContinuousOn φ (Icc 0 1) ∧
      φ 0 = 0 ∧
      φ 1 = 0 ∧
      (∃ x ∈ Ioo (0 : ℝ) 1, φ x ≠ 0) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ φ x ∧
        DifferentiableAt ℝ (fun t ↦ P t * deriv φ t) x ∧
        deriv (fun t ↦ P t * deriv φ t) x + lam * K x * φ x = 0 := by
  obtain ⟨ν, w, hν_pos, hw_ne, hweig⟩ :=
    exists_top_eigenvector_greenOp hK_cont hK_pos hP_pos hP_inv_int
  set lam : ℝ := ν⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr hν_pos
  let φ : ℝ → ℝ := fun x ↦ lam * (Real.sqrt (K x))⁻¹ * greenIntegralFn P K w x
  have hK_sqrt_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < Real.sqrt (K x) := fun x hx ↦
    Real.sqrt_pos.mpr (hK_pos x hx)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    refine (continuousOn_const.mul ?_).mul (continuousOn_greenIntegralFn hK_cont hP_inv_int w)
    exact hK_cont.sqrt.inv₀ fun x hx ↦ (hK_sqrt_pos x hx).ne'
  have hφ_ae : φ =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ (Real.sqrt (K x))⁻¹ * (w : ℝ → ℝ) x := by
    have h1 : (greenOp hK_cont hP_inv_int w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ ν * (w : ℝ → ℝ) x := by
      rw [hweig]
      exact Lp.coeFn_smul ν w
    filter_upwards [greenOp_coeFn hK_cont hP_inv_int w, h1, ae_restrict_mem measurableSet_Ioo]
      with x hgx hwx hx
    dsimp [φ, lam]
    rw [← hgx, hwx]
    have hK_ne : Real.sqrt (K x) ≠ 0 := (hK_sqrt_pos x (Ioo_subset_Icc_self hx)).ne'
    field_simp [hν_pos.ne', hK_ne]
  have hφ_integral_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      φ x = ∫ y in Ioo 0 1, sturmGreenKernel P x y * (lam * K y * φ y) := by
    intro x hx
    change lam * (Real.sqrt (K x))⁻¹ * (∫ y in Ioo 0 1, symmKernel P K x y * w y) = _
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hφ_ae, ae_restrict_mem measurableSet_Ioo] with y hy hy_mem
    conv_rhs => rw [hy]
    dsimp [symmKernel]
    have hKx_ne : Real.sqrt (K x) ≠ 0 := (hK_sqrt_pos x hx).ne'
    field_simp [hKx_ne, (hK_sqrt_pos y (Ioo_subset_Icc_self hy_mem)).ne']
    rw [Real.sq_sqrt (hK_pos y (Ioo_subset_Icc_self hy_mem)).le]
    ring
  have hg_cont : ContinuousOn (fun y ↦ lam * K y * φ y) (Icc 0 1) :=
    (continuousOn_const.mul hK_cont).mul hφ_cont
  have hgreen := hasDerivAt_green_integral hP_cont hP_pos hP_inv_int hg_cont
  have hu0 := hgreen.1
  have hu1 := hgreen.2.1
  have hudiff := hgreen.2.2
  have hφ0 : φ 0 = 0 := (hφ_integral_eq 0 ⟨le_rfl, zero_le_one⟩).trans hu0
  have hφ1 : φ 1 = 0 := (hφ_integral_eq 1 ⟨zero_le_one, le_rfl⟩).trans hu1
  have hφ_nontriv : ∃ x ∈ Ioo (0 : ℝ) 1, φ x ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ x ∈ Ioo (0 : ℝ) 1, φ x = 0 := fun x hx ↦
      Classical.byContradiction fun hne ↦ hno ⟨x, hx, hne⟩
    apply hw_ne
    refine Lp.ext ?_
    filter_upwards [hφ_ae, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      ae_restrict_mem measurableSet_Ioo] with x hφx hz hx
    rw [hz, Pi.zero_apply]
    have h0 : φ x = 0 := hall x hx
    rw [hφx] at h0
    have hK_ne : Real.sqrt (K x) ≠ 0 := (hK_sqrt_pos x (Ioo_subset_Icc_self hx)).ne'
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hK_ne)
  have h_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ φ x ∧
      DifferentiableAt ℝ (fun t ↦ P t * deriv φ t) x ∧
      deriv (fun t ↦ P t * deriv φ t) x + lam * K x * φ x = 0 := by
    intro x hx
    have hode := hudiff x hx
    have hev : φ =ᶠ[𝓝 x] fun t ↦ ∫ y in Ioo 0 1, sturmGreenKernel P t y * (lam * K y * φ y) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun t ht ↦
        hφ_integral_eq t (Ioo_subset_Icc_self ht))
    have hderiv_ev : (fun t ↦ P t * deriv φ t) =ᶠ[𝓝 x]
        fun t ↦ P t * deriv
          (fun s ↦ ∫ y in Ioo 0 1, sturmGreenKernel P s y * (lam * K y * φ y)) t := by
      filter_upwards [hev.deriv] with t ht
      rw [ht]
    have heq' : deriv (fun t ↦ P t * deriv φ t) x + lam * K x * φ x = 0 := by
      rw [hderiv_ev.deriv_eq]
      exact hode.2.2
    exact ⟨hode.1.congr_of_eventuallyEq hev, hode.2.1.congr_of_eventuallyEq hderiv_ev, heq'⟩
  apply Exists.intro lam
  apply Exists.intro φ
  exact ⟨hlam_pos, hφ_cont, hφ0, hφ1, hφ_nontriv, h_ode⟩

/-- Specialization of `exists_pos_eigenvalue_interval` to the unit Dirichlet Laplacian
`P = 1, K = 1`: there exist `λ₁ > 0` and a nontrivial eigenfunction `φ₁ ∈ C([0, 1]) ∩ C²((0, 1))`
solving `φ₁''(x) + λ₁ φ₁(x) = 0` on `(0, 1)` with `φ₁(0) = φ₁(1) = 0`. -/
theorem exists_pos_eigenvalue_dirichlet_unit :
    ∃ (lam : ℝ) (φ : ℝ → ℝ),
      0 < lam ∧
      ContinuousOn φ (Icc 0 1) ∧
      φ 0 = 0 ∧
      φ 1 = 0 ∧
      (∃ x ∈ Ioo (0 : ℝ) 1, φ x ≠ 0) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ φ x ∧
        DifferentiableAt ℝ (deriv φ) x ∧
        deriv (deriv φ) x + lam * φ x = 0 := by
  obtain ⟨lam, φ, hlam, hcont, h0, h1, hne, heq⟩ :=
    exists_pos_eigenvalue_interval (P := fun _ ↦ (1 : ℝ)) (K := fun _ ↦ (1 : ℝ))
      continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const (fun _ _ ↦ zero_lt_one)
      (by simp)
  refine ⟨lam, φ, hlam, hcont, h0, h1, hne, fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := heq x hx
  refine ⟨hd1, ?_, ?_⟩
  · simpa only [one_mul] using hd2
  · simpa only [one_mul, mul_one] using hode

end EigenvalueTheorem

end SturmLiouville
