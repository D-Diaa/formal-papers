module

public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicFourier

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Periodic Partition of Unity and Weak Derivative Fourier Symbol Multiplication

Constructs a smooth periodic partition of unity supported compactly inside `extPeriodicBox L₁ L₂ h`,
proves that almost-everywhere box periodicity `IsBoxPeriodicAE` is preserved under weak partial
differentiation on `extPeriodicBox L₁ L₂ h`, and proves the Fourier derivative identity
`perFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) j u) k =
(I * modeFreq L₁ L₂ h k j) * perFourierCoeff L₁ L₂ h u k`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

/-! ### 1. Smooth periodic partition of unity on `extPeriodicBox` -/

section PeriodicPartition

/-- Box coordinate anchor `(0, 0, -1/2)` matching `periodicBox L₁ L₂ h`. -/
private def boxAnchor : Fin 3 → ℝ := ![0, 0, -(1 / 2 : ℝ)]

private lemma boxAnchor_zero : boxAnchor 0 = 0 := rfl

private lemma boxAnchor_one : boxAnchor 1 = 0 := rfl

private lemma boxAnchor_two : boxAnchor 2 = -(1 / 2 : ℝ) := rfl

private lemma mem_periodicBox_iff_div_mem_Ioo {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ periodicBox L₁ L₂ h ↔
      ∀ j : Fin 3, x j / boxPeriod L₁ L₂ h j ∈ Ioo (boxAnchor j) (boxAnchor j + 1) := by
  have h2h : 0 < 2 * h := by linarith
  simp only [mem_periodicBox, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩ j
    fin_cases j
    · change boxAnchor 0 < x 0 / boxPeriod L₁ L₂ h 0 ∧
        x 0 / boxPeriod L₁ L₂ h 0 < boxAnchor 0 + 1
      rw [boxAnchor_zero, boxPeriod_zero, lt_div_iff₀ hL₁, div_lt_iff₀ hL₁]
      exact ⟨by linarith, by linarith⟩
    · change boxAnchor 1 < x 1 / boxPeriod L₁ L₂ h 1 ∧
        x 1 / boxPeriod L₁ L₂ h 1 < boxAnchor 1 + 1
      rw [boxAnchor_one, boxPeriod_one, lt_div_iff₀ hL₂, div_lt_iff₀ hL₂]
      exact ⟨by linarith, by linarith⟩
    · change boxAnchor 2 < x 2 / boxPeriod L₁ L₂ h 2 ∧
        x 2 / boxPeriod L₁ L₂ h 2 < boxAnchor 2 + 1
      rw [boxAnchor_two, boxPeriod_two, lt_div_iff₀ h2h, div_lt_iff₀ h2h]
      exact ⟨by linarith, by linarith⟩
  · intro hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    rw [boxAnchor_zero, boxPeriod_zero, lt_div_iff₀ hL₁, div_lt_iff₀ hL₁] at h0
    rw [boxAnchor_one, boxPeriod_one, lt_div_iff₀ hL₂, div_lt_iff₀ hL₂] at h1
    rw [boxAnchor_two, boxPeriod_two, lt_div_iff₀ h2h, div_lt_iff₀ h2h] at h2
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩

/-- One-dimensional smooth bump equal to `1` on `[0, 1]` and supported inside `[-1/4, 5/4]`. -/
private def perBump1D : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- One-dimensional smooth periodic partition of unity supported inside `[-1/4, 5/4]`. -/
private def perPart1D (t : ℝ) : ℝ :=
  perBump1D t / (perBump1D (t - 1) + perBump1D t + perBump1D (t + 1))

private lemma perBump1D_eq_zero_of_outside {t : ℝ} (ht : t ≤ -(1 / 4 : ℝ) ∨ (5 / 4 : ℝ) ≤ t) :
    perBump1D t = 0 := by
  have hnot : t ∉ ball (1 / 2 : ℝ) perBump1D.rOut := by
    simp only [mem_ball, Real.dist_eq, perBump1D, not_lt]
    rcases ht with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  exact Function.notMem_support.mp fun hmem ↦ hnot (by
    rw [perBump1D.support_eq] at hmem; exact hmem)

private lemma perBump1D_eq_one_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    perBump1D t = 1 := by
  apply perBump1D.one_of_mem_closedBall
  simp only [mem_closedBall, Real.dist_eq, perBump1D]
  rw [abs_le]
  constructor <;> linarith

private lemma perPart1D_denom_pos {t : ℝ} (h1 : -(1 / 2 : ℝ) < t) (h2 : t < 3 / 2) :
    0 < perBump1D (t - 1) + perBump1D t + perBump1D (t + 1) := by
  have hn1 : 0 ≤ perBump1D (t - 1) := perBump1D.nonneg
  have hn2 : 0 ≤ perBump1D t := perBump1D.nonneg
  have hn3 : 0 ≤ perBump1D (t + 1) := perBump1D.nonneg
  by_cases hlt0 : t < 0
  · have := perBump1D_eq_one_of_mem_Icc (t := t + 1) (by linarith) (by linarith)
    linarith
  · by_cases hle1 : t ≤ 1
    · have := perBump1D_eq_one_of_mem_Icc (t := t) (by linarith) hle1
      linarith
    · have := perBump1D_eq_one_of_mem_Icc (t := t - 1) (by linarith) (by linarith)
      linarith

private lemma contDiff_perPart1D : ContDiff ℝ ∞ perPart1D := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : -(1 / 2 : ℝ) < t ∧ t < 3 / 2
  · have hden_ne : perBump1D (t - 1) + perBump1D t + perBump1D (t + 1) ≠ 0 :=
      (perPart1D_denom_pos ht.1 ht.2).ne'
    have hnum : ContDiffAt ℝ ∞ (fun s ↦ perBump1D s) t := perBump1D.contDiffAt
    have hden : ContDiffAt ℝ ∞
        (fun s ↦ perBump1D (s - 1) + perBump1D s + perBump1D (s + 1)) t :=
      ((perBump1D.contDiff.comp (contDiff_id.sub contDiff_const)).add perBump1D.contDiff).add
        (perBump1D.contDiff.comp (contDiff_id.add contDiff_const)) |>.contDiffAt
    exact hnum.div hden hden_ne
  · have hopen : IsOpen ({s : ℝ | s < -(1 / 4 : ℝ) ∨ (5 / 4 : ℝ) < s}) :=
      isOpen_Iio.union isOpen_Ioi
    have hmem : t ∈ {s : ℝ | s < -(1 / 4 : ℝ) ∨ (5 / 4 : ℝ) < s} := by
      simp only [Set.mem_ofPred_eq]
      by_cases hle : t ≤ -(1 / 2 : ℝ)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith [not_and.mp ht (not_le.mp hle)])
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have hz : perBump1D s = 0 := perBump1D_eq_zero_of_outside (hs.imp le_of_lt le_of_lt)
    simp [perPart1D, hz]

private lemma perPart1D_eq_zero_of_outside {t : ℝ} (ht : t ≤ -(1 / 4 : ℝ) ∨ (5 / 4 : ℝ) ≤ t) :
    perPart1D t = 0 := by
  simp [perPart1D, perBump1D_eq_zero_of_outside ht]

private lemma perPart1D_sum_three {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    perPart1D (t - 1) + perPart1D t + perPart1D (t + 1) = 1 := by
  by_cases hhalf : t ≤ 1 / 2
  · have hbm1 : perBump1D (t - 1) = 0 := perBump1D_eq_zero_of_outside (Or.inl (by linarith))
    have hbp2 : perBump1D (t + 2) = 0 := perBump1D_eq_zero_of_outside (Or.inr (by linarith))
    have hpos : 0 < perBump1D t + perBump1D (t + 1) := by
      linarith [perBump1D_eq_one_of_mem_Icc h0 h1, perBump1D.nonneg (x := t + 1)]
    unfold perPart1D
    have heq1 : t + 1 - 1 = t := by ring
    have heq2 : t + 1 + 1 = t + 2 := by ring
    rw [hbm1, heq1, heq2, hbp2]
    field_simp [hpos.ne']
    ring
  · have hbp1 : perBump1D (t + 1) = 0 := perBump1D_eq_zero_of_outside (Or.inr (by linarith))
    have hbm2 : perBump1D (t - 2) = 0 := perBump1D_eq_zero_of_outside (Or.inl (by linarith))
    have hpos : 0 < perBump1D (t - 1) + perBump1D t := by
      linarith [perBump1D_eq_one_of_mem_Icc h0 h1, perBump1D.nonneg (x := t - 1)]
    unfold perPart1D
    have heq1 : t - 1 - 1 = t - 2 := by ring
    have heq2 : t - 1 + 1 = t := by ring
    rw [hbp1, heq1, heq2, hbm2]
    field_simp [hpos.ne']
    ring

/-- Finite `{-1, 0, 1}³` cube of integer shifts covering `tsupport (perPart3D L₁ L₂ h)`. -/
private def cube3 : Finset Mode3 :=
  Fintype.piFinset fun _ : Fin 3 ↦ ({-1, 0, 1} : Finset ℤ)

/-- Three-dimensional smooth periodic partition of unity supported compactly inside
`extPeriodicBox L₁ L₂ h`. -/
private def perPart3D (L₁ L₂ h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ j : Fin 3, perPart1D (x j / boxPeriod L₁ L₂ h j - boxAnchor j)

private lemma contDiff_perPart3D (L₁ L₂ h : ℝ) : ContDiff ℝ ∞ (perPart3D L₁ L₂ h) := by
  have hcomp : ∀ j : Fin 3,
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        perPart1D (x j / boxPeriod L₁ L₂ h j - boxAnchor j)) := fun j ↦
    contDiff_perPart1D.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).div_const _).sub contDiff_const)
  have hfun : perPart3D L₁ L₂ h = fun x ↦
      perPart1D (x 0 / boxPeriod L₁ L₂ h 0 - boxAnchor 0) *
        (perPart1D (x 1 / boxPeriod L₁ L₂ h 1 - boxAnchor 1) *
          perPart1D (x 2 / boxPeriod L₁ L₂ h 2 - boxAnchor 2)) := by
    ext x
    simp [perPart3D, Fin.prod_univ_three, mul_assoc]
  rw [hfun]
  exact (hcomp 0).mul ((hcomp 1).mul (hcomp 2))

private lemma perPart3D_eq_zero_of_outside {L₁ L₂ h : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ¬ ∀ j : Fin 3, x j / boxPeriod L₁ L₂ h j ∈
      Ioo (boxAnchor j - 1 / 4) (boxAnchor j + 5 / 4)) :
    perPart3D L₁ L₂ h x = 0 := by
  push Not at hx
  obtain ⟨j, hj⟩ := hx
  unfold perPart3D
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  apply perPart1D_eq_zero_of_outside
  simp only [mem_Ioo, not_and_or, not_lt] at hj
  rcases hj with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private lemma tsupport_perPart3D_subset (L₁ L₂ h : ℝ) :
    tsupport (perPart3D L₁ L₂ h) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3,
        x j / boxPeriod L₁ L₂ h j ∈
          Icc (boxAnchor j - 1 / 4) (boxAnchor j + 5 / 4)} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3,
      x j / boxPeriod L₁ L₂ h j ∈
        Icc (boxAnchor j - 1 / 4) (boxAnchor j + 5 / 4)} := by
    have heq : {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3,
        x j / boxPeriod L₁ L₂ h j ∈
          Icc (boxAnchor j - 1 / 4) (boxAnchor j + 5 / 4)} =
        ⋂ j : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j / boxPeriod L₁ L₂ h j) ⁻¹'
          Icc (boxAnchor j - 1 / 4) (boxAnchor j + 5 / 4) := by
      ext x; simp
    rw [heq]
    refine isClosed_iInter fun j ↦ isClosed_Icc.preimage ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).div_const _
  refine closure_minimal (fun x hx ↦ ?_) hclosed
  by_contra hnot
  apply hx
  apply perPart3D_eq_zero_of_outside
  intro hall
  exact hnot fun j ↦ Ioo_subset_Icc_self (hall j)

private lemma tsupport_perPart3D_subset_extPeriodicBox {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    tsupport (perPart3D L₁ L₂ h) ⊆ extPeriodicBox L₁ L₂ h := by
  refine (tsupport_perPart3D_subset L₁ L₂ h).trans fun x hx ↦ ?_
  have h2h : 0 < 2 * h := by linarith
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  simp only [mem_Icc, boxAnchor_zero, boxAnchor_one, boxAnchor_two,
    boxPeriod_zero, boxPeriod_one, boxPeriod_two] at h0 h1 h2
  rw [le_div_iff₀ hL₁, div_le_iff₀ hL₁] at h0
  rw [le_div_iff₀ hL₂, div_le_iff₀ hL₂] at h1
  rw [le_div_iff₀ h2h, div_le_iff₀ h2h] at h2
  simp only [mem_extPeriodicBox]
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩

private lemma hasCompactSupport_perPart3D {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    HasCompactSupport (perPart3D L₁ L₂ h) := by
  have hbdd : Bornology.IsBounded (tsupport (perPart3D L₁ L₂ h)) :=
    (isBounded_extPeriodicBox L₁ L₂ h).subset (tsupport_perPart3D_subset_extPeriodicBox hL₁ hL₂ hh)
  exact hbdd.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) subset_closure

private lemma perPart3D_sum_cube {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ periodicBox L₁ L₂ h) :
    ∑ m ∈ cube3, perPart3D L₁ L₂ h (x + boxShift L₁ L₂ h m) = 1 := by
  have harg : ∀ (m : Mode3) (j : Fin 3),
      (x + boxShift L₁ L₂ h m) j / boxPeriod L₁ L₂ h j - boxAnchor j =
        (x j / boxPeriod L₁ L₂ h j - boxAnchor j) + (m j : ℝ) := fun m j ↦ by
    have hp : boxPeriod L₁ L₂ h j ≠ 0 := (boxPeriod_pos hL₁ hL₂ hh j).ne'
    rw [PiLp.add_apply, boxShift_apply, add_div, mul_div_cancel_right₀ _ hp]
    ring
  have hfact : ∑ m ∈ cube3, perPart3D L₁ L₂ h (x + boxShift L₁ L₂ h m) =
      ∏ j : Fin 3, ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        perPart1D ((x j / boxPeriod L₁ L₂ h j - boxAnchor j) + (a : ℝ)) := by
    unfold perPart3D cube3
    simp_rw [harg]
    exact Finset.sum_prod_piFinset ({-1, 0, 1} : Finset ℤ)
      (fun j a ↦ perPart1D ((x j / boxPeriod L₁ L₂ h j - boxAnchor j) + (a : ℝ)))
  rw [hfact]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hmem := (mem_periodicBox_iff_div_mem_Ioo hL₁ hL₂ hh).mp hx j
  rw [mem_Ioo] at hmem
  have hsum : ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        perPart1D ((x j / boxPeriod L₁ L₂ h j - boxAnchor j) + (a : ℝ)) =
      perPart1D ((x j / boxPeriod L₁ L₂ h j - boxAnchor j) - 1) +
        perPart1D (x j / boxPeriod L₁ L₂ h j - boxAnchor j) +
        perPart1D ((x j / boxPeriod L₁ L₂ h j - boxAnchor j) + 1) := by
    simp [sub_eq_add_neg, add_assoc]
  rw [hsum]
  exact perPart1D_sum_three (by linarith [hmem.1]) (by linarith [hmem.2])

private lemma fderiv_perPart3D_sum_cube {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ periodicBox L₁ L₂ h) (j : Fin 3) :
    ∑ m ∈ cube3, fderiv ℝ (perPart3D L₁ L₂ h) (x + boxShift L₁ L₂ h m)
      (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  let S : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ ∑ m ∈ cube3, perPart3D L₁ L₂ h (y + boxShift L₁ L₂ h m)
  have hS_const : S =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_periodicBox L₁ L₂ h).mem_nhds hx] with y hy
    exact perPart3D_sum_cube hL₁ hL₂ hh hy
  have hS_deriv : HasFDerivAt S
      (∑ m ∈ cube3, fderiv ℝ (perPart3D L₁ L₂ h) (x + boxShift L₁ L₂ h m)) x := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun m _ ↦ ?_
    have hfd := ((contDiff_perPart3D L₁ L₂ h).differentiable (by simp)).differentiableAt
      (x := x + boxShift L₁ L₂ h m) |>.hasFDerivAt
    have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y + boxShift L₁ L₂ h m)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id x).add_const (boxShift L₁ L₂ h m)
    simpa [Function.comp_def] using hfd.comp x hshift
  have h0 : fderiv ℝ S x = 0 := by
    rw [hS_const.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv]
  rw [hS_deriv.fderiv] at h0
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j (1 : ℝ))) h0
  simpa [FunLike.coe_sum, Finset.sum_apply] using hval

end PeriodicPartition

/-! ### 2. Almost-everywhere periodicity and weak derivative symbol multiplication -/

section WeakDerivFourier

/-- Almost-everywhere box periodicity on pairwise overlaps of `extPeriodicBox L₁ L₂ h`. -/
def IsBoxPeriodicAE (L₁ L₂ h : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ m : Mode3,
    (fun x ↦ u (x + boxShift L₁ L₂ h m)) =ᵐ[volume.restrict
      (extPeriodicBox L₁ L₂ h ∩ (· + boxShift L₁ L₂ h m) ⁻¹' extPeriodicBox L₁ L₂ h)] u

theorem IsBoxPeriodic.add_boxShift {E : Type*} {L₁ L₂ h : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → E} (hper : IsBoxPeriodic L₁ L₂ h u)
    (m : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    u (x + boxShift L₁ L₂ h m) = u x := by
  have hstep : ∀ (j : Fin 3) (n : ℤ) (y : EuclideanSpace ℝ (Fin 3)),
      u (y + EuclideanSpace.single j ((n : ℝ) * boxPeriod L₁ L₂ h j)) = u y := by
    intro j n
    have h1 : ∀ y, u (y + EuclideanSpace.single j (boxPeriod L₁ L₂ h j)) = u y := fun y ↦ by
      fin_cases j
      · exact hper.1 y
      · exact hper.2.1 y
      · exact hper.2.2 y
    have hm1 : ∀ y, u (y + EuclideanSpace.single j (-(boxPeriod L₁ L₂ h j))) = u y := fun y ↦ by
      have hy := h1 (y + EuclideanSpace.single j (-(boxPeriod L₁ L₂ h j)))
      have heq : y + EuclideanSpace.single j (-(boxPeriod L₁ L₂ h j)) +
          EuclideanSpace.single j (boxPeriod L₁ L₂ h j) = y := by
        ext i; fin_cases i <;> fin_cases j <;> simp
      rw [heq] at hy
      exact hy.symm
    induction n using Int.induction_on with
    | zero =>
      intro y
      have heq : y + EuclideanSpace.single j (((0 : ℤ) : ℝ) * boxPeriod L₁ L₂ h j) = y := by
        ext i; fin_cases i <;> fin_cases j <;> simp
      rw [heq]
    | succ k ih =>
      intro y
      have heq : y + EuclideanSpace.single j ((((k : ℤ) + 1 : ℤ) : ℝ) * boxPeriod L₁ L₂ h j) =
          (y + EuclideanSpace.single j (((k : ℤ) : ℝ) * boxPeriod L₁ L₂ h j)) +
            EuclideanSpace.single j (boxPeriod L₁ L₂ h j) := by
        ext i; fin_cases i <;> fin_cases j <;> simp [add_mul] <;> ring
      rw [heq, h1, ih]
    | pred k ih =>
      intro y
      have heq : y + EuclideanSpace.single j (((-(k : ℤ) - 1 : ℤ) : ℝ) * boxPeriod L₁ L₂ h j) =
          (y + EuclideanSpace.single j ((-(k : ℤ) : ℝ) * boxPeriod L₁ L₂ h j)) +
            EuclideanSpace.single j (-(boxPeriod L₁ L₂ h j)) := by
        ext i; fin_cases i <;> fin_cases j <;> simp [sub_mul] <;> ring
      rw [heq, hm1]
      simpa using ih y
  have hdecomp : x + boxShift L₁ L₂ h m =
      ((x + EuclideanSpace.single 0 ((m 0 : ℝ) * boxPeriod L₁ L₂ h 0)) +
        EuclideanSpace.single 1 ((m 1 : ℝ) * boxPeriod L₁ L₂ h 1)) +
        EuclideanSpace.single 2 ((m 2 : ℝ) * boxPeriod L₁ L₂ h 2) := by
    ext i; fin_cases i <;> simp [boxPeriod_zero, boxPeriod_one, boxPeriod_two]
  rw [hdecomp, hstep 2 (m 2), hstep 1 (m 1), hstep 0 (m 0)]

theorem IsBoxPeriodic.isBoxPeriodicAE {L₁ L₂ h : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hper : IsBoxPeriodic L₁ L₂ h u) :
    IsBoxPeriodicAE L₁ L₂ h u := fun m ↦
  ae_of_all _ fun x ↦ hper.add_boxShift m x

/-- Weak directional derivative of `u ∈ H¹(Ω)` along `e_j` equals `weakPartialDeriv Ω j u`. -/
theorem hasWeakLineDerivOn_weakPartialDeriv {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : MemDomainHk Ω 1 u) (j : Fin 3) :
    HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u (weakPartialDeriv Ω j u) (EuclideanSpace.single j 1) := by
  obtain ⟨U, hU⟩ := (memDomainHk_iff_of_isOpen hΩ).mp hu
  have h1 := ((Wkp.hasWeakFDerivOn_value U).hasWeakLineDerivOn
    (EuclideanSpace.single j 1)).congr_ae hU
  have hproj : ∀ y : EuclideanSpace ℝ (Fin 3),
      ⟪y, EuclideanSpace.single j (1 : ℝ)⟫ = y j := fun y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases j <;> simp
  have hU1 : (W1p.value U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u := by
    simpa only [Wkp.value_one] using hU
  have hgrad := weakPartialDeriv_ae_eq_gradient (hΩ := hΩ) j U hU1
  have h2 : (fun x ↦ (innerSL ℝ (Wkp.iteratedGradient 0 U x)) (EuclideanSpace.single j 1))
      =ᵐ[volume.restrict Ω] weakPartialDeriv Ω j u := by
    filter_upwards [hgrad] with x hx
    rw [hx, Wkp.iteratedGradient_zero U, innerSL_apply_apply, hproj]
  exact h1.congr_ae_deriv h2

/-- Weak partial derivatives on `extPeriodicBox` agree a.e. with those on `periodicBox`. -/
theorem weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox {L₁ L₂ h : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_ext : MemDomainHk (extPeriodicBox L₁ L₂ h) 1 u) (j : Fin 3) :
    weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakPartialDeriv (periodicBox L₁ L₂ h) j u := by
  have hsub : periodicBoxOpens L₁ L₂ h ≤ extPeriodicBoxOpens L₁ L₂ h :=
    periodicBox_subset_extPeriodicBox L₁ L₂ h
  have hline_all : ∀ i : Fin 3, HasWeakLineDerivOn volume
      ⟨periodicBox L₁ L₂ h, isOpen_periodicBox L₁ L₂ h⟩ u
      (weakPartialDeriv (extPeriodicBox L₁ L₂ h) i u) (EuclideanSpace.single i 1) := fun i ↦
    (hasWeakLineDerivOn_weakPartialDeriv (isOpen_extPeriodicBox L₁ L₂ h) hu_ext i).mono hsub
  have hu_box : MemDomainHk (periodicBox L₁ L₂ h) 1 u := by
    have hres : MemLp u 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      ((memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp
        (hu_ext.mono (Nat.zero_le 1))).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hgrad_lp : ∀ i : Fin 3, MemLp (weakPartialDeriv (extPeriodicBox L₁ L₂ h) i u) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun i ↦
      ((memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp
        (hu_ext.weakPartialDeriv_mem i)).mono_measure (Measure.restrict_mono hsub le_rfl)
    obtain ⟨Ubox, hUbox⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn
      (mu := volume) (Omega := ⟨periodicBox L₁ L₂ h, isOpen_periodicBox L₁ L₂ h⟩) (p := 2)
      (EuclideanSpace.basisFun (Fin 3) ℝ) (hres.toLp u) 0 fun i ↦ by
        refine ⟨(hgrad_lp i).toLp (weakPartialDeriv (extPeriodicBox L₁ L₂ h) i u), ?_⟩
        rw [Wkp.value_zero]
        have hli := (hline_all i).congr_ae hres.coeFn_toLp.symm
        have hli' := hli.congr_ae_deriv (hgrad_lp i).coeFn_toLp.symm
        simpa [EuclideanSpace.basisFun_apply] using hli'
    exact ⟨isOpen_periodicBox L₁ L₂ h, Ubox,
      by simpa only [Nat.zero_add, hUbox] using hres.coeFn_toLp⟩
  exact (weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn (hΩ := isOpen_periodicBox L₁ L₂ h) j
    hu_box (hline_all j)).symm

/-- `IsBoxPeriodicAE` is preserved under `weakPartialDeriv (extPeriodicBox L₁ L₂ h) j`. -/
theorem IsBoxPeriodicAE.weakPartialDeriv_ext {L₁ L₂ h : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemDomainHk (extPeriodicBox L₁ L₂ h) 1 u)
    (hper : IsBoxPeriodicAE L₁ L₂ h u) (j : Fin 3) :
    IsBoxPeriodicAE L₁ L₂ h (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) := by
  intro m
  let Ωext := extPeriodicBoxOpens L₁ L₂ h
  let shift := boxShift L₁ L₂ h m
  have hV_open : IsOpen (extPeriodicBox L₁ L₂ h ∩ (· + shift) ⁻¹' extPeriodicBox L₁ L₂ h) :=
    (isOpen_extPeriodicBox L₁ L₂ h).inter
      ((isOpen_extPeriodicBox L₁ L₂ h).preimage (continuous_id.add continuous_const))
  let V : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨_, hV_open⟩
  have hline : HasWeakLineDerivOn volume Ωext u
      (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) (EuclideanSpace.single j 1) :=
    hasWeakLineDerivOn_weakPartialDeriv (isOpen_extPeriodicBox L₁ L₂ h) hu j
  have hmaps : MapsTo (· + shift) (V : Set (EuclideanSpace ℝ (Fin 3)))
      (Ωext : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hx ↦ hx.2
  have hsub : V ≤ Ωext := fun _ hx ↦ hx.1
  have htrans := (hline.comp_add_right hmaps).congr_ae (hper m)
  exact htrans.ae_eq (hline.mono hsub)

private lemma integral_mul_eq_setIntegral_periodicBox_of_tsupport_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cont : Continuous g)
    (hg_supp : tsupport g ⊆ extPeriodicBox L₁ L₂ h)
    {F : EuclideanSpace ℝ (Fin 3) → E}
    (hF_int : IntegrableOn F (extPeriodicBox L₁ L₂ h) volume)
    (hF_per : ∀ m ∈ cube3, (fun x ↦ F (x + boxShift L₁ L₂ h m)) =ᵐ[volume.restrict
      (extPeriodicBox L₁ L₂ h ∩ (· + boxShift L₁ L₂ h m) ⁻¹' extPeriodicBox L₁ L₂ h)] F) :
    ∫ x, g x • F x =
      ∫ y in periodicBox L₁ L₂ h, (∑ m ∈ cube3, g (y + boxShift L₁ L₂ h m)) • F y := by
  let B : Mode3 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun m ↦ (· + boxShift L₁ L₂ h m) '' periodicBox L₁ L₂ h
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦
    ((Homeomorph.addRight (boxShift L₁ L₂ h m)).isOpenMap _
      (isOpen_periodicBox L₁ L₂ h)).measurableSet
  have hB_disj : Set.PairwiseDisjoint (cube3 : Set Mode3) B := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hcoord : ∃ j : Fin 3, m₁ j ≠ m₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hcoord
    have h1 := (mem_periodicBox_iff_div_mem_Ioo hL₁ hL₂ hh).mp hy₁ j
    have h2 := (mem_periodicBox_iff_div_mem_Ioo hL₁ hL₂ hh).mp hy₂ j
    rw [mem_Ioo] at h1 h2
    dsimp only at hEq
    have heqj : (y₁ + boxShift L₁ L₂ h m₁) j / boxPeriod L₁ L₂ h j =
        (y₂ + boxShift L₁ L₂ h m₂) j / boxPeriod L₁ L₂ h j := by
      rw [hEq]
    have hsh : ∀ (y : EuclideanSpace ℝ (Fin 3)) (m : Mode3),
        (y + boxShift L₁ L₂ h m) j / boxPeriod L₁ L₂ h j =
          y j / boxPeriod L₁ L₂ h j + (m j : ℝ) := fun y m ↦ by
      have hp : boxPeriod L₁ L₂ h j ≠ 0 := (boxPeriod_pos hL₁ hL₂ hh j).ne'
      rw [PiLp.add_apply, boxShift_apply, add_div, mul_div_cancel_right₀ _ hp]
    rw [hsh y₁ m₁, hsh y₂ m₂] at heqj
    have hlt : |(m₁ j - m₂ j : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hne_int : m₁ j - m₂ j ≠ 0 := sub_ne_zero.mpr hj
    have hge : (1 : ℝ) ≤ |(m₁ j - m₂ j : ℝ)| := by
      have : (1 : ℤ) ≤ |m₁ j - m₂ j| := Int.one_le_abs hne_int
      exact_mod_cast this
    linarith
  have hcover : volume (extPeriodicBox L₁ L₂ h \ ⋃ m ∈ cube3, B m) = 0 := by
    let grid : Set (EuclideanSpace ℝ (Fin 3)) :=
      ⋃ (j : Fin 3) (n ∈ ({-1, 0, 1, 2} : Finset ℤ)),
        {x : EuclideanSpace ℝ (Fin 3) |
          x j = (boxAnchor j + (n : ℝ)) * boxPeriod L₁ L₂ h j}
    have hsub : extPeriodicBox L₁ L₂ h \ ⋃ m ∈ cube3, B m ⊆ grid := by
      intro x ⟨hx_ext, hx_not⟩
      by_contra hx_not_grid
      have hcoord : ∀ j : Fin 3, ∃ a ∈ ({-1, 0, 1} : Finset ℤ),
          x j / boxPeriod L₁ L₂ h j ∈ Ioo (boxAnchor j + (a : ℝ))
            (boxAnchor j + (a : ℝ) + 1) := fun j ↦ by
        have hp : 0 < boxPeriod L₁ L₂ h j := boxPeriod_pos hL₁ hL₂ hh j
        have hnot_eq : ∀ n ∈ ({-1, 0, 1, 2} : Finset ℤ),
            x j / boxPeriod L₁ L₂ h j ≠ boxAnchor j + (n : ℝ) := fun n hn heq ↦ by
          apply hx_not_grid
          simp only [grid, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨j, n, hn, (div_eq_iff hp.ne').mp heq⟩
        have hrange : boxAnchor j - 1 < x j / boxPeriod L₁ L₂ h j ∧
            x j / boxPeriod L₁ L₂ h j < boxAnchor j + 2 := by
          simp only [mem_extPeriodicBox] at hx_ext
          fin_cases j
          · change boxAnchor 0 - 1 < x 0 / boxPeriod L₁ L₂ h 0 ∧
              x 0 / boxPeriod L₁ L₂ h 0 < boxAnchor 0 + 2
            rw [boxAnchor_zero, boxPeriod_zero, lt_div_iff₀ hL₁, div_lt_iff₀ hL₁]
            exact ⟨by linarith [hx_ext.1.1.1], by linarith [hx_ext.1.1.2]⟩
          · change boxAnchor 1 - 1 < x 1 / boxPeriod L₁ L₂ h 1 ∧
              x 1 / boxPeriod L₁ L₂ h 1 < boxAnchor 1 + 2
            rw [boxAnchor_one, boxPeriod_one, lt_div_iff₀ hL₂, div_lt_iff₀ hL₂]
            exact ⟨by linarith [hx_ext.1.2.1], by linarith [hx_ext.1.2.2]⟩
          · change boxAnchor 2 - 1 < x 2 / boxPeriod L₁ L₂ h 2 ∧
              x 2 / boxPeriod L₁ L₂ h 2 < boxAnchor 2 + 2
            have h2h : 0 < 2 * h := by linarith
            rw [boxAnchor_two, boxPeriod_two, lt_div_iff₀ h2h, div_lt_iff₀ h2h]
            exact ⟨by linarith [hx_ext.2.1], by linarith [hx_ext.2.2]⟩
        set t := x j / boxPeriod L₁ L₂ h j - boxAnchor j
        have ht_lo : -1 < t := by linarith [hrange.1]
        have ht_hi : t < 2 := by linarith [hrange.2]
        have ht0 : t ≠ 0 := by intro h0; exact hnot_eq 0 (by simp) (by linarith)
        have ht1 : t ≠ 1 := by intro h1; exact hnot_eq 1 (by simp) (by linarith)
        rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
        · refine ⟨-1, by simp, ?_⟩
          simp only [mem_Ioo, Int.cast_neg, Int.cast_one]
          exact ⟨by linarith, by linarith⟩
        · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
          · refine ⟨0, by simp, ?_⟩
            simp only [mem_Ioo, Int.cast_zero]
            exact ⟨by linarith, by linarith⟩
          · refine ⟨1, by simp, ?_⟩
            simp only [mem_Ioo, Int.cast_one]
            exact ⟨by linarith, by linarith⟩
      choose m hm_mem hm_ioo using hcoord
      have hm_cube : m ∈ cube3 := by
        simp [cube3, hm_mem]
      apply hx_not
      refine Set.mem_biUnion hm_cube ⟨x - boxShift L₁ L₂ h m, ?_, sub_add_cancel x _⟩
      rw [mem_periodicBox_iff_div_mem_Ioo hL₁ hL₂ hh]
      intro j
      have hp : boxPeriod L₁ L₂ h j ≠ 0 := (boxPeriod_pos hL₁ hL₂ hh j).ne'
      have hsub_eq : (x - boxShift L₁ L₂ h m) j / boxPeriod L₁ L₂ h j =
          x j / boxPeriod L₁ L₂ h j - (m j : ℝ) := by
        rw [PiLp.sub_apply, boxShift_apply, sub_div, mul_div_cancel_right₀ _ hp]
      rw [hsub_eq, mem_Ioo]
      have hmj := hm_ioo j
      rw [mem_Ioo] at hmj
      exact ⟨by linarith [hmj.1], by linarith [hmj.2]⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun j ↦ measure_iUnion_null fun n ↦ measure_iUnion_null fun _ ↦ ?_
    let c := (boxAnchor j + (n : ℝ)) * boxPeriod L₁ L₂ h j
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        {x : EuclideanSpace ℝ (Fin 3) | x j = c} =
        Set.univ.pi (fun i : Fin 3 ↦ if i = j then {c} else Set.univ) := by
      ext y; simp
    have hmeas : MeasurableSet ({x : EuclideanSpace ℝ (Fin 3) | x j = c}) :=
      (isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurableSet
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre, volume_pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp
  have hg_bdd : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
    have hcomp : IsCompact (tsupport g) :=
      (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
        (hg_supp.trans subset_closure)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max C 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  obtain ⟨C, hC⟩ := hg_bdd
  have hint_ext : IntegrableOn (fun x ↦ g x • F x) (extPeriodicBox L₁ L₂ h) volume := by
    refine (hF_int.norm.const_mul C).mono'
      (hg_cont.aestronglyMeasurable.smul hF_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hint_all : Integrable (fun x ↦ g x • F x) volume := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp hint_ext
    intro x hx
    exact hg_supp (subset_tsupport g fun h0 ↦ hx (by simp [h0]))
  have hU_meas : MeasurableSet (⋃ m ∈ cube3, B m) :=
    Finset.measurableSet_biUnion cube3 fun m _ ↦ hB_meas m
  have hsplit : ∫ x, g x • F x = ∫ x in (⋃ m ∈ cube3, B m), g x • F x := by
    have h1 : ∫ x, g x • F x = ∫ x in extPeriodicBox L₁ L₂ h, g x • F x := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hg_supp hmem)
        simp [hg0]
    have h2 : ∫ x in extPeriodicBox L₁ L₂ h, g x • F x =
        ∫ x in extPeriodicBox L₁ L₂ h ∩ ⋃ m ∈ cube3, B m, g x • F x := by
      refine setIntegral_congr_set ?_
      exact (ae_eq_set.mpr
        ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty],
         by simpa [Set.sdiff_inter_self_eq_sdiff] using hcover⟩).symm
    have h3 : ∫ x in (⋃ m ∈ cube3, B m), g x • F x =
        ∫ x in extPeriodicBox L₁ L₂ h ∩ ⋃ m ∈ cube3, B m, g x • F x := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU_meas
        Set.inter_subset_right fun x ⟨hx, hnot⟩ ↦ ?_
      have hx_not_ext : x ∉ extPeriodicBox L₁ L₂ h := fun hmem ↦ hnot ⟨hmem, hx⟩
      have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx_not_ext (hg_supp hmem)
      simp [hg0]
    rw [h1, h2, ← h3]
  rw [hsplit, integral_biUnion_finset cube3 (fun m _ ↦ hB_meas m) hB_disj
    (fun m _ ↦ hint_all.integrableOn)]
  have hterm : ∀ m ∈ cube3,
      ∫ x in B m, g x • F x =
        ∫ y in periodicBox L₁ L₂ h, g (y + boxShift L₁ L₂ h m) • F y := fun m hm ↦ by
    have hshift_int : ∫ x in B m, g x • F x =
        ∫ y in periodicBox L₁ L₂ h, g (y + boxShift L₁ L₂ h m) • F (y + boxShift L₁ L₂ h m) := by
      have hemb : MeasurableEmbedding (· + boxShift L₁ L₂ h m) :=
        (Homeomorph.addRight (boxShift L₁ L₂ h m)).measurableEmbedding
      have hmp : MeasurePreserving (· + boxShift L₁ L₂ h m) volume volume :=
        measurePreserving_add_right volume (boxShift L₁ L₂ h m)
      have hpre : (· + boxShift L₁ L₂ h m) ⁻¹' B m = periodicBox L₁ L₂ h := by
        ext y; simp [B]
      rw [← hmp.setIntegral_preimage_emb hemb (fun x ↦ g x • F x) (B m), hpre]
    rw [hshift_int]
    refine setIntegral_congr_ae (isOpen_periodicBox L₁ L₂ h).measurableSet ?_
    have hper_m : ∀ᵐ y ∂volume.restrict (extPeriodicBox L₁ L₂ h ∩
        (fun x ↦ x + boxShift L₁ L₂ h m) ⁻¹' extPeriodicBox L₁ L₂ h),
        F (y + boxShift L₁ L₂ h m) = F y := hF_per m hm
    have hS_meas : MeasurableSet (extPeriodicBox L₁ L₂ h ∩
        (fun x ↦ x + boxShift L₁ L₂ h m) ⁻¹' extPeriodicBox L₁ L₂ h) :=
      (isOpen_extPeriodicBox L₁ L₂ h).measurableSet.inter
        ((isOpen_extPeriodicBox L₁ L₂ h).measurableSet.preimage (measurable_id.add_const _))
    rw [ae_restrict_iff' hS_meas] at hper_m
    filter_upwards [hper_m] with y hy hy_box
    by_cases hy_shift : y + boxShift L₁ L₂ h m ∈ extPeriodicBox L₁ L₂ h
    · rw [hy ⟨periodicBox_subset_extPeriodicBox L₁ L₂ h hy_box, hy_shift⟩]
    · have hg0 : g (y + boxShift L₁ L₂ h m) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_shift (hg_supp hmem)
      simp [hg0]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum cube3]
  · refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun y _ ↦ ?_
    rw [Finset.sum_smul]
  · intro m _
    have hF_box : IntegrableOn F (periodicBox L₁ L₂ h) volume :=
      hF_int.mono_set (periodicBox_subset_extPeriodicBox L₁ L₂ h)
    refine (hF_box.norm.const_mul C).mono'
      ((hg_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.smul
        hF_box.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

/-- **Weak partial derivative symbol multiplication** on `periodicBox L₁ L₂ h`: for any
`u ∈ H¹(extPeriodicBox L₁ L₂ h)` satisfying `IsBoxPeriodicAE L₁ L₂ h u`,
`(∂_j u)^ (k) = i ξ_j(k) û(k)`. -/
theorem perFourierCoeff_weakPartialDeriv {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemDomainHk (extPeriodicBox L₁ L₂ h) 1 u)
    (hper : IsBoxPeriodicAE L₁ L₂ h u) (j : Fin 3) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) j u) k =
      (Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) * perFourierCoeff L₁ L₂ h u k := by
  rw [← perFourierCoeff_congr_ae (weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox hu j)]
  have hline : HasWeakLineDerivOn volume (extPeriodicBoxOpens L₁ L₂ h) u
      (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) (EuclideanSpace.single j 1) :=
    hasWeakLineDerivOn_weakPartialDeriv (isOpen_extPeriodicBox L₁ L₂ h) hu j
  let Ψ := perPart3D L₁ L₂ h
  let φ_re_fn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Ψ x * (perMode L₁ L₂ h (-k) x).re
  let φ_im_fn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Ψ x * (perMode L₁ L₂ h (-k) x).im
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contDiff_perPart3D L₁ L₂ h
  have hΨ_cs : HasCompactSupport Ψ := hasCompactSupport_perPart3D hL₁ hL₂ hh
  have hΨ_sub : tsupport Ψ ⊆ extPeriodicBox L₁ L₂ h :=
    tsupport_perPart3D_subset_extPeriodicBox hL₁ hL₂ hh
  have hre_cd : ContDiff ℝ ∞ φ_re_fn :=
    hΨ_cd.mul (Complex.reCLM.contDiff.comp (contDiff_perMode (-k)))
  have him_cd : ContDiff ℝ ∞ φ_im_fn :=
    hΨ_cd.mul (Complex.imCLM.contDiff.comp (contDiff_perMode (-k)))
  have hre_sub : tsupport φ_re_fn ⊆ tsupport Ψ := tsupport_mul_subset_left
  have him_sub : tsupport φ_im_fn ⊆ tsupport Ψ := tsupport_mul_subset_left
  have hre_cs : HasCompactSupport φ_re_fn :=
    hΨ_cs.of_isClosed_subset (isClosed_tsupport _) hre_sub
  have him_cs : HasCompactSupport φ_im_fn :=
    hΨ_cs.of_isClosed_subset (isClosed_tsupport _) him_sub
  let φ_re : 𝓓(extPeriodicBoxOpens L₁ L₂ h, ℝ) := ⟨φ_re_fn, hre_cd, hre_cs, hre_sub.trans hΨ_sub⟩
  let φ_im : 𝓓(extPeriodicBoxOpens L₁ L₂ h, ℝ) := ⟨φ_im_fn, him_cd, him_cs, him_sub.trans hΨ_sub⟩
  have hibp_re := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ_re
  have hibp_im := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ_im
  have hderiv_split : ∀ (x : EuclideanSpace ℝ (Fin 3)),
      (((lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
        Complex.I * ((lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ)) =
      (fderiv ℝ Ψ x (EuclideanSpace.single j 1) : ℂ) * perMode L₁ L₂ h (-k) x +
        (Ψ x : ℂ) * ((-Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) * perMode L₁ L₂ h (-k) x) := by
    intro x
    have hΨ_d : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
      (hΨ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hem_d : HasFDerivAt (perMode L₁ L₂ h (-k)) (fderiv ℝ (perMode L₁ L₂ h (-k)) x) x :=
      ((contDiff_perMode (-k)).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hre_d : HasFDerivAt (fun y ↦ (perMode L₁ L₂ h (-k) y).re)
        (Complex.reCLM.comp (fderiv ℝ (perMode L₁ L₂ h (-k)) x)) x :=
      Complex.reCLM.hasFDerivAt.comp x hem_d
    have him_d : HasFDerivAt (fun y ↦ (perMode L₁ L₂ h (-k) y).im)
        (Complex.imCLM.comp (fderiv ℝ (perMode L₁ L₂ h (-k)) x)) x :=
      Complex.imCLM.hasFDerivAt.comp x hem_d
    have hprod_re : HasFDerivAt φ_re_fn
        (Ψ x • Complex.reCLM.comp (fderiv ℝ (perMode L₁ L₂ h (-k)) x) +
          (perMode L₁ L₂ h (-k) x).re • fderiv ℝ Ψ x) x := hΨ_d.mul hre_d
    have hprod_im : HasFDerivAt φ_im_fn
        (Ψ x • Complex.imCLM.comp (fderiv ℝ (perMode L₁ L₂ h (-k)) x) +
          (perMode L₁ L₂ h (-k) x).im • fderiv ℝ Ψ x) x := hΨ_d.mul him_d
    rw [hprod_re.differentiableAt.lineDeriv_eq_fderiv,
      hprod_im.differentiableAt.lineDeriv_eq_fderiv, hprod_re.fderiv, hprod_im.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      lineDeriv_perMode, modeFreq_neg, Complex.ofReal_neg]
    apply Complex.ext <;> simp <;> ring
  have hfin_ext : IsFiniteMeasure (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    ⟨by simp [volume_extPeriodicBox_lt_top]⟩
  have hu_lp_ext : MemLp u 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp (hu.mono (Nat.zero_le 1))
  have hdu_lp_ext : MemLp (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) 2
      (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp (hu.weakPartialDeriv_mem j)
  have hu_int_ext : IntegrableOn (fun x ↦ (u x : ℂ) * perMode L₁ L₂ h (-k) x)
      (extPeriodicBox L₁ L₂ h) volume := by
    have hu1 : IntegrableOn u (extPeriodicBox L₁ L₂ h) volume := hu_lp_ext.integrable one_le_two
    refine hu1.norm.mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hu_lp_ext.aestronglyMeasurable).mul
        (contDiff_perMode (-k)).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp [norm_perMode])
  have hdu_int_ext : IntegrableOn
      (fun x ↦ (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) * perMode L₁ L₂ h (-k) x)
      (extPeriodicBox L₁ L₂ h) volume := by
    have hdu1 : IntegrableOn (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u)
        (extPeriodicBox L₁ L₂ h) volume := hdu_lp_ext.integrable one_le_two
    refine hdu1.norm.mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hdu_lp_ext.aestronglyMeasurable).mul
        (contDiff_perMode (-k)).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp [norm_perMode])
  have hu_per_c : ∀ m ∈ cube3,
      (fun x ↦ (u (x + boxShift L₁ L₂ h m) : ℂ) *
          perMode L₁ L₂ h (-k) (x + boxShift L₁ L₂ h m)) =ᵐ[volume.restrict
        (extPeriodicBox L₁ L₂ h ∩ (· + boxShift L₁ L₂ h m) ⁻¹' extPeriodicBox L₁ L₂ h)]
      (fun x ↦ (u x : ℂ) * perMode L₁ L₂ h (-k) x) := fun m _ ↦ by
    filter_upwards [hper m] with x hx
    rw [hx, perMode_add_boxShift hL₁.ne' hL₂.ne' hh.ne']
  have hdu_per_c : ∀ m ∈ cube3,
      (fun x ↦ (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u (x + boxShift L₁ L₂ h m) : ℂ) *
          perMode L₁ L₂ h (-k) (x + boxShift L₁ L₂ h m)) =ᵐ[volume.restrict
        (extPeriodicBox L₁ L₂ h ∩ (· + boxShift L₁ L₂ h m) ⁻¹' extPeriodicBox L₁ L₂ h)]
      (fun x ↦ (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) *
          perMode L₁ L₂ h (-k) x) := fun m _ ↦ by
    filter_upwards [hper.weakPartialDeriv_ext hu j m] with x hx
    rw [hx, perMode_add_boxShift hL₁.ne' hL₂.ne' hh.ne']
  have h_rhs_eval : ∫ x, (Ψ x : ℂ) *
        ((weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) * perMode L₁ L₂ h (-k) x) =
      ∫ x in periodicBox L₁ L₂ h,
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) * perMode L₁ L₂ h (-k) x := by
    have h1 := integral_mul_eq_setIntegral_periodicBox_of_tsupport_subset hL₁ hL₂ hh
      hΨ_cd.continuous hΨ_sub hdu_int_ext hdu_per_c
    simp only [Complex.real_smul] at h1
    rw [h1]
    refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun y hy ↦ ?_
    rw [perPart3D_sum_cube hL₁ hL₂ hh hy, Complex.ofReal_one, one_mul]
  have hdΨ_cont : Continuous (fun x ↦ fderiv ℝ Ψ x (EuclideanSpace.single j 1)) :=
    (hΨ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdΨ_sub : tsupport (fun x ↦ fderiv ℝ Ψ x (EuclideanSpace.single j 1)) ⊆
      extPeriodicBox L₁ L₂ h := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hΨ_sub
    by_contra hnot
    apply hx
    have h0 : Ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simp [h0.fderiv_eq]
  have h_lhs1_eval : ∫ x, (fderiv ℝ Ψ x (EuclideanSpace.single j 1) : ℂ) *
        ((u x : ℂ) * perMode L₁ L₂ h (-k) x) = 0 := by
    have h1 := integral_mul_eq_setIntegral_periodicBox_of_tsupport_subset hL₁ hL₂ hh
      hdΨ_cont hdΨ_sub hu_int_ext hu_per_c
    simp only [Complex.real_smul] at h1
    rw [h1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [fderiv_perPart3D_sum_cube hL₁ hL₂ hh hy j, Complex.ofReal_zero, zero_mul]
  have h_lhs2_eval : ∫ x, (Ψ x : ℂ) * ((u x : ℂ) * perMode L₁ L₂ h (-k) x) =
      ∫ x in periodicBox L₁ L₂ h, (u x : ℂ) * perMode L₁ L₂ h (-k) x := by
    have h1 := integral_mul_eq_setIntegral_periodicBox_of_tsupport_subset hL₁ hL₂ hh
      hΨ_cd.continuous hΨ_sub hu_int_ext hu_per_c
    simp only [Complex.real_smul] at h1
    rw [h1]
    refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun y hy ↦ ?_
    rw [perPart3D_sum_cube hL₁ hL₂ hh hy, Complex.ofReal_one, one_mul]
  have hint_prod : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cd : ContDiff ℝ ∞ g)
      (hg_sub : tsupport g ⊆ extPeriodicBox L₁ L₂ h)
      {w : EuclideanSpace ℝ (Fin 3) → ℝ}
      (hw : MemLp w 2 (volume.restrict (extPeriodicBox L₁ L₂ h))),
      Integrable (fun x ↦ g x * w x) volume := by
    intro g hg_cd hg_sub w hw
    have hw1 : IntegrableOn w (extPeriodicBox L₁ L₂ h) volume := hw.integrable one_le_two
    have hcomp : IsCompact (tsupport g) :=
      (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
        (hg_sub.trans subset_closure)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
    have hC' : ∀ x, ‖g x‖ ≤ max C 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport g
      · exact (hC x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    refine (integrableOn_iff_integrable_of_support_subset (fun x hx ↦
      hg_sub (subset_tsupport g fun h0 ↦ hx (by simp [h0])))).mp ?_
    refine (hw1.norm.const_mul (max C 0)).mono'
      (hg_cd.continuous.aestronglyMeasurable.mul hw1.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC' x) (norm_nonneg _)
  have hld_sub : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ},
      tsupport g ⊆ extPeriodicBox L₁ L₂ h →
      tsupport (fun x ↦ lineDeriv ℝ g x (EuclideanSpace.single j 1)) ⊆
        extPeriodicBox L₁ L₂ h := by
    intro g hg_sub
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans hg_sub
    by_contra hnot
    apply hx
    have h0 : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h1 : lineDeriv ℝ g x (EuclideanSpace.single j 1) =
        lineDeriv ℝ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1) := by
      rw [h0.lineDeriv_eq]
    simpa using h1
  have hld_cd : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ g x (EuclideanSpace.single j 1)) := by
    intro g hg
    have heq : (fun x ↦ lineDeriv ℝ g x (EuclideanSpace.single j 1)) =
        fun x ↦ fderiv ℝ g x (EuclideanSpace.single j 1) := by
      ext x; exact (hg.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
    rw [heq]
    exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hint_lhs_re : Integrable
      (fun x ↦ lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) * u x) volume :=
    hint_prod (hld_cd hre_cd) (hld_sub (hre_sub.trans hΨ_sub)) hu_lp_ext
  have hint_lhs_im : Integrable
      (fun x ↦ lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) * u x) volume :=
    hint_prod (hld_cd him_cd) (hld_sub (him_sub.trans hΨ_sub)) hu_lp_ext
  have hint_rhs_re : Integrable
      (fun x ↦ φ_re_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x) volume :=
    hint_prod hre_cd (hre_sub.trans hΨ_sub) hdu_lp_ext
  have hint_rhs_im : Integrable
      (fun x ↦ φ_im_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x) volume :=
    hint_prod him_cd (him_sub.trans hΨ_sub) hdu_lp_ext
  have hcomb : ∫ x, ((((lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
        Complex.I * ((lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ)) * (u x : ℂ)) =
      -∫ x, (Ψ x : ℂ) * ((weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) *
        perMode L₁ L₂ h (-k) x) := by
    have hL : ∫ x, ((((lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
          Complex.I * ((lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ)) * (u x : ℂ)) =
        ((∫ x, lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) * u x : ℝ) : ℂ) +
          Complex.I *
            ((∫ x, lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) * u x : ℝ) : ℂ) := by
      have hfn : (fun x ↦
            ((((lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
              Complex.I * ((lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ)) *
              (u x : ℂ))) =
          fun x ↦ Complex.ofRealCLM (lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) * u x) +
            Complex.I *
              Complex.ofRealCLM (lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) * u x) := by
        ext x; simp only [Complex.ofRealCLM_apply]; push_cast; ring
      rw [hfn, integral_add (Complex.ofRealCLM.integrable_comp hint_lhs_re)
        ((Complex.ofRealCLM.integrable_comp hint_lhs_im).const_mul Complex.I),
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_lhs_re,
        Complex.ofRealCLM.integral_comp_comm hint_lhs_im]
      rfl
    have hR : ∫ x, (Ψ x : ℂ) * ((weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) *
          perMode L₁ L₂ h (-k) x) =
        ((∫ x, φ_re_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℝ) : ℂ) +
          Complex.I *
            ((∫ x, φ_im_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℝ) : ℂ) := by
      have hfn : (fun x ↦ (Ψ x : ℂ) * ((weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) *
            perMode L₁ L₂ h (-k) x)) =
          fun x ↦ Complex.ofRealCLM (φ_re_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x) +
            Complex.I *
              Complex.ofRealCLM (φ_im_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x) := by
        ext x
        apply Complex.ext <;> simp [φ_re_fn, φ_im_fn] <;> ring
      rw [hfn, integral_add (Complex.ofRealCLM.integrable_comp hint_rhs_re)
        ((Complex.ofRealCLM.integrable_comp hint_rhs_im).const_mul Complex.I),
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_rhs_re,
        Complex.ofRealCLM.integral_comp_comm hint_rhs_im]
      rfl
    rw [hL, hR]
    simp only [smul_eq_mul] at hibp_re hibp_im
    change ∫ x, lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) * u x =
      -∫ x, φ_re_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x at hibp_re
    change ∫ x, lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) * u x =
      -∫ x, φ_im_fn x * weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x at hibp_im
    rw [hibp_re, hibp_im]
    push_cast; ring
  have hint_cprod : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ},
      Continuous g → tsupport g ⊆ extPeriodicBox L₁ L₂ h →
      Integrable (fun x ↦ (g x : ℂ) * ((u x : ℂ) * perMode L₁ L₂ h (-k) x)) volume := by
    intro g hg_cont hg_sub
    have hcomp : IsCompact (tsupport g) :=
      (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
        (hg_sub.trans subset_closure)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
    have hC' : ∀ x, ‖(g x : ℂ)‖ ≤ max C 0 := fun x ↦ by
      rw [Complex.norm_real]
      by_cases hx : x ∈ tsupport g
      · exact (hC x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    refine (integrableOn_iff_integrable_of_support_subset (fun x hx ↦
      hg_sub (subset_tsupport g fun h0 ↦ hx (by simp [h0])))).mp ?_
    refine (hu_int_ext.norm.const_mul (max C 0)).mono'
      ((Complex.continuous_ofReal.comp hg_cont).aestronglyMeasurable.mul
        hu_int_ext.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC' x) (norm_nonneg _)
  have hL_eval : ∫ x, ((((lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
        Complex.I * ((lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ)) * (u x : ℂ)) =
      (-Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) *
        ∫ x in periodicBox L₁ L₂ h, (u x : ℂ) * perMode L₁ L₂ h (-k) x := by
    have hfn : (fun x ↦
          ((((lineDeriv ℝ φ_re_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
            Complex.I * ((lineDeriv ℝ φ_im_fn x (EuclideanSpace.single j 1) : ℝ) : ℂ)) *
            (u x : ℂ))) =
        fun x ↦ (fderiv ℝ Ψ x (EuclideanSpace.single j 1) : ℂ) *
            ((u x : ℂ) * perMode L₁ L₂ h (-k) x) +
          (-Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) *
            ((Ψ x : ℂ) * ((u x : ℂ) * perMode L₁ L₂ h (-k) x)) := by
      ext x; rw [hderiv_split x]; ring
    have hint1 := hint_cprod hdΨ_cont hdΨ_sub
    have hint2 := hint_cprod hΨ_cd.continuous hΨ_sub
    rw [hfn, integral_add hint1 (hint2.const_mul _), h_lhs1_eval, zero_add,
      integral_const_mul, h_lhs2_eval]
  rw [hL_eval, h_rhs_eval] at hcomb
  simp only [perFourierCoeff_def]
  have heq : ∫ x in periodicBox L₁ L₂ h,
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u x : ℂ) * perMode L₁ L₂ h (-k) x =
      (Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) *
        ∫ x in periodicBox L₁ L₂ h, (u x : ℂ) * perMode L₁ L₂ h (-k) x := by
    have hneg := congrArg Neg.neg hcomb
    simpa [neg_mul] using hneg.symm
  rw [heq]
  ring

end WeakDerivFourier

end TauCeti.PDE
