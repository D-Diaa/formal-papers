module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.BanachHolomorphic.CarathFinsler

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.Analysis.BanachHolomorphic.Analyticity

/-!
# Carathéodory--Reiffen Integrated Distance and the Earle--Hamilton Fixed-Point Theorem

This module develops the Carathéodory--Reiffen integrated pseudometric and metric on open bounded
connected subsets of a complex Banach space, and proves the Earle--Hamilton holomorphic fixed-point
theorem:

1. **Smooth cubic-plateau concatenation and Carathéodory--Reiffen distance (`Complex.carathLength`,
   `Complex.carathEDist`, `Complex.carathDist`)**: integrating `Complex.carathFinsler` along
   $C^1$ curves in $D$ on $[0, 1]$ yields an invariant metric `Complex.carathDist D` on $D$ via
   cubic-plateau smooth concatenation (`Complex.cubicPlateau`), equivalent to the Euclidean metric
   from below (`dist x y ≤ (Metric.diam D + 1) * carathDist D x y`) and controlled locally from
   above (`carathDist D x y ≤ (2 / r) * dist x y`).
2. **Earle--Hamilton fixed-point theorem (`Complex.existsUnique_fixedPoint_earleHamilton`,
   `Complex.tendsto_iterate_earleHamilton`, `Complex.dist_iterate_fixedPoint_le_earleHamilton`)**:
   if $D$ is a nonempty open bounded connected subset of a complex Banach space $E$ and
   $f : E \to E$ is holomorphic on $D$ with $\exists \delta > 0,\; \forall x \in D,\;
   B_E(f(x), \delta) \subseteq D$, then $f$ has a unique fixed point $x_* \in D$, and
   $f^n(y_0) \to x_*$ geometrically from every $y_0 \in D$.
3. **Active examples and sharpness witnesses**: an explicit nonlinear holomorphic strict self-map
   of the unit ball on any nontrivial complex Banach space with fixed point $(2 - \sqrt{3}) u$, a
   counterexample showing necessity of the strict-inclusion radius $\delta > 0$ (`id`), and a
   unit-disc Möbius witness showing that `MapsTo f D D` alone need not have a fixed point.

## Main declarations

- `Complex.carathLength`, `Complex.carathEDist`, `Complex.carathDist`,
  `Complex.intervalIntegrable_carathFinsler_deriv`, `Complex.carathEDist_lt_top`,
  `Complex.carathDist_triangle`, `Complex.dist_le_diam_add_one_mul_carathDist`,
  `Complex.carathDist_le_two_div_mul_dist_of_ball_subset`, `Complex.carathDist_comp_le`,
  `Complex.carathDist_le_of_ball_subset`.
- `Complex.existsUnique_fixedPoint_earleHamilton`, `Complex.tendsto_iterate_earleHamilton`,
  `Complex.existsUnique_fixedPoint_and_tendsto_earleHamilton`,
  `Complex.dist_iterate_fixedPoint_le_earleHamilton`.
- `Complex.exists_earleHamilton_quadratic_ball_witness`,
  `Complex.not_existsUnique_fixedPoint_id_unitBall`,
  `Complex.moebiusUnitDiscShift_mapsTo_and_no_fixedPoint`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal

/-! ### Part 1: Smooth cubic-plateau concatenation and the Carathéodory--Reiffen distance -/

section CarathDist

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Complex

private def cubicPlateau (t : ℝ) : ℝ :=
  3 * (max 0 (min t 1)) ^ 2 - 2 * (max 0 (min t 1)) ^ 3

private def cubicPlateauDeriv (t : ℝ) : ℝ :=
  6 * max 0 (min t 1) * (1 - max 0 (min t 1))

private lemma cubicPlateau_of_nonpos {t : ℝ} (ht : t ≤ 0) : cubicPlateau t = 0 := by
  have hmin : min t 1 = t := min_eq_left (ht.trans zero_le_one)
  have hmax : max 0 (min t 1) = 0 := by rw [hmin]; exact max_eq_left ht
  simp [cubicPlateau, hmax]

private lemma cubicPlateau_of_one_le {t : ℝ} (ht : 1 ≤ t) : cubicPlateau t = 1 := by
  have hmin : min t 1 = 1 := min_eq_right ht
  have hmax : max 0 (min t 1) = 1 := by rw [hmin]; exact max_eq_right zero_le_one
  rw [cubicPlateau, hmax]
  norm_num

private lemma cubicPlateau_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cubicPlateau t = 3 * t ^ 2 - 2 * t ^ 3 := by
  have hmin : min t 1 = t := min_eq_left ht1
  have hmax : max 0 (min t 1) = t := by rw [hmin]; exact max_eq_right ht0
  rw [cubicPlateau, hmax]

private lemma cubicPlateau_mem_Icc (t : ℝ) : cubicPlateau t ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [cubicPlateau_of_nonpos ht0]
    exact ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [cubicPlateau_of_one_le ht1]
    exact ⟨zero_le_one, le_rfl⟩
  rw [cubicPlateau_of_mem_Icc ht0.le ht1.le]
  have h0 : 0 ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
  have h1 : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  constructor <;> linarith

private lemma cubicPlateauDeriv_nonneg (t : ℝ) : 0 ≤ cubicPlateauDeriv t := by
  have h1 : 0 ≤ max 0 (min t 1) := le_max_left _ _
  have h2 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  dsimp [cubicPlateauDeriv]
  nlinarith

private lemma continuous_cubicPlateauDeriv : Continuous cubicPlateauDeriv := by
  unfold cubicPlateauDeriv
  fun_prop

private lemma hasDerivAt_cubicPlateau (t : ℝ) :
    HasDerivAt cubicPlateau (cubicPlateauDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hEq : cubicPlateau =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs ↦ cubicPlateau_of_nonpos (le_of_lt hs)
    have hd : cubicPlateauDeriv t = 0 := by
      have hmin : min t 1 = t := min_eq_left (ht0.le.trans zero_le_one)
      have hmax : max 0 (min t 1) = 0 := by rw [hmin]; exact max_eq_left ht0.le
      simp [cubicPlateauDeriv, hmax]
    rw [hd]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · have hleft : HasDerivWithinAt cubicPlateau 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr ?_
        (cubicPlateau_of_nonpos le_rfl)
      intro s hs
      exact cubicPlateau_of_nonpos hs
    have hpoly : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 0 := by
      have hp : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3)
          (3 * (2 * (0 : ℝ) ^ 1) - 2 * (3 * (0 : ℝ) ^ 2)) 0 :=
        ((hasDerivAt_pow 2 0).const_mul 3).sub ((hasDerivAt_pow 3 0).const_mul 2)
      simpa using hp
    have hright : HasDerivWithinAt cubicPlateau 0 (Ici 0) 0 := by
      have hco : HasDerivWithinAt cubicPlateau 0 (Ico 0 1) 0 := by
        refine hpoly.hasDerivWithinAt.congr ?_ (by simp [cubicPlateau_of_nonpos le_rfl])
        intro s hs
        exact cubicPlateau_of_mem_Icc hs.1 hs.2.le
      exact hco.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE zero_lt_one)
    have hu := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [cubicPlateauDeriv] using hu
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hEq : cubicPlateau =ᶠ[𝓝 t] fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht1) fun s hs ↦
        cubicPlateau_of_mem_Icc hs.1.le hs.2.le
    have hpoly : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3)
          (3 * (2 * t ^ 1) - 2 * (3 * t ^ 2)) t :=
        ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
      convert hp using 1
      ring
    have hd : cubicPlateauDeriv t = 6 * t * (1 - t) := by
      have hmin : min t 1 = t := min_eq_left ht1.le
      have hmax : max 0 (min t 1) = t := by rw [hmin]; exact max_eq_right ht0.le
      simp [cubicPlateauDeriv, hmax]
    rw [hd]
    exact hpoly.congr_of_eventuallyEq hEq
  · have hpoly : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 1 := by
      have hp : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3)
          (3 * (2 * (1 : ℝ) ^ 1) - 2 * (3 * (1 : ℝ) ^ 2)) 1 :=
        ((hasDerivAt_pow 2 1).const_mul 3).sub ((hasDerivAt_pow 3 1).const_mul 2)
      convert hp using 1
      ring
    have hleft : HasDerivWithinAt cubicPlateau 0 (Iic 1) 1 := by
      have hoc : HasDerivWithinAt cubicPlateau 0 (Ioc 0 1) 1 := by
        refine hpoly.hasDerivWithinAt.congr ?_ (by rw [cubicPlateau_of_one_le le_rfl]; norm_num)
        intro s hs
        exact cubicPlateau_of_mem_Icc hs.1.le hs.2
      exact hoc.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE zero_lt_one)
    have hright : HasDerivWithinAt cubicPlateau 0 (Ici 1) 1 := by
      refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr ?_
        (cubicPlateau_of_one_le le_rfl)
      intro s hs
      exact cubicPlateau_of_one_le hs
    have hu := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [cubicPlateauDeriv] using hu
  · have hEq : cubicPlateau =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs ↦ cubicPlateau_of_one_le (le_of_lt hs)
    have hd : cubicPlateauDeriv t = 0 := by
      have hmin : min t 1 = 1 := min_eq_right ht1.le
      have hmax : max 0 (min t 1) = 1 := by rw [hmin]; exact max_eq_right zero_le_one
      simp [cubicPlateauDeriv, hmax]
    rw [hd]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq

private lemma contDiff_cubicPlateau : ContDiff ℝ 1 cubicPlateau := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_cubicPlateau t).differentiableAt, ?_⟩
  have hderiv : deriv cubicPlateau = cubicPlateauDeriv :=
    funext fun t ↦ (hasDerivAt_cubicPlateau t).deriv
  rw [hderiv]
  exact continuous_cubicPlateauDeriv

/-- Smooth `C¹` concatenation of two `C¹` paths `γ₁, γ₂` on `[0, 1]` using the cubic-plateau
reparametrization. -/
private def glueCubic (γ₁ γ₂ : ℝ → E) (t : ℝ) : E :=
  if t ≤ 1 / 2 then γ₁ (cubicPlateau (2 * t)) else γ₂ (cubicPlateau (2 * t - 1))

private lemma contDiffOn_reparamCubic {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    ContDiff ℝ 1 (fun t ↦ γ (cubicPlateau t)) :=
  contDiffOn_univ.mp (hγ.comp contDiff_cubicPlateau.contDiffOn fun t _ ↦ cubicPlateau_mem_Icc t)

private lemma hasDerivAt_reparamCubic_zero {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    HasDerivAt (fun t ↦ γ (cubicPlateau t)) 0 0 := by
  have hdiff : DifferentiableWithinAt ℝ γ (Icc 0 1) 0 :=
    (hγ.differentiableOn one_ne_zero) 0 (left_mem_Icc.mpr zero_le_one)
  have hd_γ : HasDerivWithinAt γ (derivWithin γ (Icc 0 1) 0) (Icc 0 1) 0 :=
    hdiff.hasDerivWithinAt
  have hd_c : HasDerivWithinAt cubicPlateau 0 univ 0 := by
    rw [hasDerivWithinAt_univ]
    simpa [cubicPlateauDeriv] using hasDerivAt_cubicPlateau 0
  have hcomp := hd_γ.scomp_of_eq 0 hd_c (fun t _ ↦ cubicPlateau_mem_Icc t)
    (cubicPlateau_of_nonpos le_rfl).symm
  rw [zero_smul, hasDerivWithinAt_univ] at hcomp
  exact hcomp

private lemma hasDerivAt_reparamCubic_one {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    HasDerivAt (fun t ↦ γ (cubicPlateau t)) 0 1 := by
  have hdiff : DifferentiableWithinAt ℝ γ (Icc 0 1) 1 :=
    (hγ.differentiableOn one_ne_zero) 1 (right_mem_Icc.mpr zero_le_one)
  have hd_γ : HasDerivWithinAt γ (derivWithin γ (Icc 0 1) 1) (Icc 0 1) 1 :=
    hdiff.hasDerivWithinAt
  have hd_c : HasDerivWithinAt cubicPlateau 0 univ 1 := by
    rw [hasDerivWithinAt_univ]
    simpa [cubicPlateauDeriv] using hasDerivAt_cubicPlateau 1
  have hcomp := hd_γ.scomp_of_eq 1 hd_c (fun t _ ↦ cubicPlateau_mem_Icc t)
    (cubicPlateau_of_one_le le_rfl).symm
  rw [zero_smul, hasDerivWithinAt_univ] at hcomp
  exact hcomp

private lemma contDiffOn_glueCubic {γ₁ γ₂ : ℝ → E} (h₁ : ContDiffOn ℝ 1 γ₁ (Icc 0 1))
    (h₂ : ContDiffOn ℝ 1 γ₂ (Icc 0 1)) (hmeet : γ₁ 1 = γ₂ 0) :
    ContDiffOn ℝ 1 (glueCubic γ₁ γ₂) (Icc 0 1) := by
  let α : ℝ → E := fun t ↦ γ₁ (cubicPlateau (2 * t))
  let β : ℝ → E := fun t ↦ γ₂ (cubicPlateau (2 * t - 1))
  have hα_cd : ContDiff ℝ 1 α :=
    (contDiffOn_reparamCubic h₁).comp (contDiff_const.mul contDiff_id)
  have hβ_cd : ContDiff ℝ 1 β :=
    (contDiffOn_reparamCubic h₂).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hα_dmid : HasDerivAt α 0 (1 / 2) := by
    have hline : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 2
    have hcomp := (hasDerivAt_reparamCubic_one h₁).scomp_of_eq (1 / 2) hline (by norm_num)
    simpa [α, Function.comp_def] using hcomp
  have hβ_dmid : HasDerivAt β 0 (1 / 2) := by
    have hline : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
    have hcomp := (hasDerivAt_reparamCubic_zero h₂).scomp_of_eq (1 / 2) hline (by norm_num)
    simpa [β, Function.comp_def] using hcomp
  have hmid_val : γ₁ (cubicPlateau 1) = γ₂ (cubicPlateau 0) := by
    rw [cubicPlateau_of_one_le le_rfl, cubicPlateau_of_nonpos le_rfl, hmeet]
  have hderiv_all : ∀ t : ℝ,
      HasDerivAt (glueCubic γ₁ γ₂) (if t ≤ 1 / 2 then deriv α t else deriv β t) t := by
    intro t
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · have hEq : glueCubic γ₁ γ₂ =ᶠ[𝓝 t] α :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
          ite_eq_left_iff.mpr fun hnot ↦ absurd (le_of_lt hs) hnot
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ht.le hnot]
      exact (hα_cd.differentiable one_ne_zero t).hasDerivAt.congr_of_eventuallyEq hEq
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot, hα_dmid.deriv]
      have hleft : HasDerivWithinAt (glueCubic γ₁ γ₂) 0 (Iic (1 / 2)) (1 / 2) := by
        refine hα_dmid.hasDerivWithinAt.congr ?_
          (ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot)
        intro s hs
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot
      have hright : HasDerivWithinAt (glueCubic γ₁ γ₂) 0 (Ici (1 / 2)) (1 / 2) := by
        refine hβ_dmid.hasDerivWithinAt.congr ?_ ?_
        · intro s hs
          rcases eq_or_lt_of_le hs with rfl | hgt
          · dsimp [glueCubic, β]
            rw [ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]
            norm_num [hmid_val]
          · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)
        · dsimp [glueCubic, β]
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]
          norm_num [hmid_val]
      have hu := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · have hEq : glueCubic γ₁ γ₂ =ᶠ[𝓝 t] β :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
          ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs)
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht)]
      exact (hβ_cd.differentiable one_ne_zero t).hasDerivAt.congr_of_eventuallyEq hEq
  have hcd_all : ContDiff ℝ 1 (glueCubic γ₁ γ₂) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hderiv_all t).differentiableAt, ?_⟩
    have hderiv_eq : deriv (glueCubic γ₁ γ₂) = fun t ↦ if t ≤ 1 / 2 then deriv α t else deriv β t :=
      funext fun t ↦ (hderiv_all t).deriv
    rw [hderiv_eq]
    exact (hα_cd.continuous_deriv le_rfl).if_le (hβ_cd.continuous_deriv le_rfl)
      continuous_id continuous_const fun t ht ↦ by simp only [ht, hα_dmid.deriv, hβ_dmid.deriv]
  exact hcd_all.contDiffOn

/-- The **Carathéodory--Reiffen length** of a curve `γ : ℝ → E` on `[0, 1]` relative to `D`:
`∫ t in (0 : ℝ)..1, carathFinsler D (γ t) (deriv γ t)`. -/
def carathLength (D : Set E) (γ : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..1, carathFinsler D (γ t) (deriv γ t)

/-- Definitional formula for `Complex.carathLength`. -/
theorem carathLength_def (D : Set E) (γ : ℝ → E) :
    carathLength D γ = ∫ t in (0 : ℝ)..1, carathFinsler D (γ t) (deriv γ t) :=
  rfl

/-- Carathéodory--Reiffen path length is nonnegative. -/
theorem carathLength_nonneg (D : Set E) (γ : ℝ → E) : 0 ≤ carathLength D γ :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ carathFinsler_nonneg D (γ t) (deriv γ t)

/-- A constant path has zero Carathéodory--Reiffen length. -/
@[simp]
theorem carathLength_const (D : Set E) (x : E) : carathLength D (fun _ ↦ x) = 0 := by
  simp [carathLength_def]

/-- Interval-integrability of the Carathéodory--Reiffen speed along any `C¹` curve in an open
set `D`. -/
theorem intervalIntegrable_carathFinsler_deriv {D : Set E} (hD : IsOpen D) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) :
    IntervalIntegrable (fun t ↦ carathFinsler D (γ t) (deriv γ t)) MeasureTheory.volume 0 1 := by
  have hint : IntervalIntegrable
      (fun t ↦ carathFinsler D (γ t) (derivWithin γ (Icc 0 1) t)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hpair : ContinuousOn (fun t ↦ (γ t, derivWithin γ (Icc 0 1) t)) (Icc 0 1) :=
      hγ.continuousOn.prodMk (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    exact (continuousOn_carathFinsler hD).comp hpair fun t ht ↦ ⟨hmem t ht, mem_univ _⟩
  rw [intervalIntegrable_iff] at hint ⊢
  refine hint.congr ?_
  rw [uIoc, ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
  rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private lemma integral_carathFinsler_comp_cubicPlateau {D : Set E}
    {γ g : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    {a b s d : ℝ} (hab : a ≤ b) (hs : 0 < s) (ha : s * a + d = 0) (hb : s * b + d = 1)
    (hEq : ∀ t ∈ Ioo a b, g =ᶠ[𝓝 t] fun u ↦ γ (cubicPlateau (s * u + d))) :
    (∫ t in a..b, carathFinsler D (g t) (deriv g t)) = carathLength D γ := by
  let φ : ℝ → ℝ := fun t ↦ cubicPlateau (s * t + d)
  let φ' : ℝ → ℝ := fun t ↦ s * cubicPlateauDeriv (s * t + d)
  have hφ_cont : ContinuousOn φ (uIcc a b) :=
    (contDiff_cubicPlateau.continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
  have hφ_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun u : ℝ ↦ s * u + d) s t := by
      simpa using ((hasDerivAt_id t).const_mul s).add_const d
    have hc := (hasDerivAt_cubicPlateau (s * t + d)).comp t hline
    simpa [φ, φ', mul_comm, Function.comp_def] using hc
  have hφ_nonneg : ∀ t ∈ Ioo (min a b) (max a b), 0 ≤ φ' t := fun t _ ↦
    mul_nonneg hs.le (cubicPlateauDeriv_nonneg (s * t + d))
  have h_eq : EqOn (fun t ↦ carathFinsler D (g t) (deriv g t))
      (fun t ↦ φ' t • ((fun u ↦ carathFinsler D (γ u) (deriv γ u)) ∘ φ) t)
      (Ioo a b) := fun t ht ↦ by
    have hst : 0 < s * t + d ∧ s * t + d < 1 := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hφ_mem : φ t ∈ Ioo (0 : ℝ) 1 := by
      rw [show φ t = 3 * (s * t + d) ^ 2 - 2 * (s * t + d) ^ 3 from
        cubicPlateau_of_mem_Icc hst.1.le hst.2.le]
      have hpos : 0 < (s * t + d) ^ 2 * (3 - 2 * (s * t + d)) :=
        mul_pos (sq_pos_of_pos hst.1) (by linarith)
      have hlt1 : 0 < (1 - (s * t + d)) ^ 2 * (1 + 2 * (s * t + d)) :=
        mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
      constructor <;> linarith
    have hγ_diff : DifferentiableAt ℝ γ (φ t) :=
      (hγ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hφ_mem.1 hφ_mem.2)
    have hcomp := hγ_diff.hasDerivAt.scomp t
      (hφ_deriv t (by simpa [min_eq_left hab, max_eq_right hab] using ht))
    have hderiv_g : deriv g t = φ' t • deriv γ (φ t) := by
      rw [(hEq t ht).deriv_eq]
      change deriv (γ ∘ φ) t = _
      rw [hcomp.deriv]
    have hφ'_nn : 0 ≤ φ' t :=
      hφ_nonneg t (by simpa [min_eq_left hab, max_eq_right hab] using ht)
    have hg_val : g t = γ (φ t) := (hEq t ht).self_of_nhds
    dsimp only
    rw [hg_val, hderiv_g, ← Complex.coe_smul, carathFinsler_smul, Complex.norm_real,
      Real.norm_of_nonneg hφ'_nn, smul_eq_mul, Function.comp_apply]
  have hcongr : (∫ t in a..b, carathFinsler D (g t) (deriv g t)) =
      ∫ t in a..b, φ' t • ((fun u ↦ carathFinsler D (γ u) (deriv γ u)) ∘ φ) t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_eq
  have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hφ_cont hφ_deriv hφ_nonneg
    (g := fun u ↦ carathFinsler D (γ u) (deriv γ u))
  have ha0 : φ a = 0 := by dsimp [φ]; rw [ha]; exact cubicPlateau_of_nonpos le_rfl
  have hb1 : φ b = 1 := by dsimp [φ]; rw [hb]; exact cubicPlateau_of_one_le le_rfl
  rw [ha0, hb1] at hcov
  exact hcongr.trans hcov

private lemma carathLength_glueCubic {D : Set E} (hD : IsOpen D) {γ₁ γ₂ : ℝ → E}
    (h₁ : ContDiffOn ℝ 1 γ₁ (Icc 0 1)) (h₂ : ContDiffOn ℝ 1 γ₂ (Icc 0 1))
    (hmem₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ D) (hmem₂ : ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ D)
    (hmeet : γ₁ 1 = γ₂ 0) :
    carathLength D (glueCubic γ₁ γ₂) = carathLength D γ₁ + carathLength D γ₂ := by
  have hmem_g : ∀ t ∈ Icc (0 : ℝ) 1, glueCubic γ₁ γ₂ t ∈ D := fun t _ ↦ by
    dsimp [glueCubic]
    split_ifs
    · exact hmem₁ _ (cubicPlateau_mem_Icc _)
    · exact hmem₂ _ (cubicPlateau_mem_Icc _)
  have hint_g := intervalIntegrable_carathFinsler_deriv hD (contDiffOn_glueCubic h₁ h₂ hmeet) hmem_g
  have hsplit : carathLength D (glueCubic γ₁ γ₂) =
      (∫ t in (0 : ℝ)..(1 / 2), carathFinsler D (glueCubic γ₁ γ₂ t) (deriv (glueCubic γ₁ γ₂) t)) +
        (∫ t in (1 / 2 : ℝ)..1,
          carathFinsler D (glueCubic γ₁ γ₂ t) (deriv (glueCubic γ₁ γ₂) t)) := by
    rw [carathLength_def, intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (uIcc_subset_uIcc_left (by norm_num)))
      (hint_g.mono_set (uIcc_subset_uIcc_right (by norm_num)))]
  have hleft := integral_carathFinsler_comp_cubicPlateau (D := D) (g := glueCubic γ₁ γ₂) h₁
    (a := 0) (b := 1 / 2) (s := 2) (d := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fun t ht ↦ Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun u hu ↦ by
      dsimp [glueCubic]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hu.le hnot, add_zero]
  have hright := integral_carathFinsler_comp_cubicPlateau (D := D) (g := glueCubic γ₁ γ₂) h₂
    (a := 1 / 2) (b := 1) (s := 2) (d := -1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fun t ht ↦ Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun u hu ↦ by
      dsimp [glueCubic]
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hu), sub_eq_add_neg]
  rw [hsplit, hleft, hright]

/-- The **extended Carathéodory--Reiffen integrated distance** between `x` and `y` in `D`:
infimum of `carathLength D γ` over `C¹` paths `γ : ℝ → E` on `[0, 1]` staying in `D` with
`γ 0 = x` and `γ 1 = y`. -/
def carathEDist (D : Set E) (x y : E) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → E) (_ : γ 0 = x) (_ : γ 1 = y) (_ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D), ENNReal.ofReal (carathLength D γ)

/-- Definitional formula for `Complex.carathEDist`. -/
theorem carathEDist_def (D : Set E) (x y : E) :
    carathEDist D x y =
      ⨅ (γ : ℝ → E) (_ : γ 0 = x) (_ : γ 1 = y) (_ : ContDiffOn ℝ 1 γ (Icc 0 1))
        (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D), ENNReal.ofReal (carathLength D γ) :=
  rfl

/-- The real-valued **Carathéodory--Reiffen integrated distance** between `x` and `y` in `D`. -/
def carathDist (D : Set E) (x y : E) : ℝ :=
  (carathEDist D x y).toReal

/-- Definitional formula for `Complex.carathDist`. -/
theorem carathDist_def (D : Set E) (x y : E) :
    carathDist D x y = (carathEDist D x y).toReal :=
  rfl

/-- Any admissible `C¹` curve in `D` from `x` to `y` bounds `carathEDist D x y` from above. -/
theorem carathEDist_le_carathLength {D : Set E} {x y : E} {γ : ℝ → E}
    (h0 : γ 0 = x) (h1 : γ 1 = y) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) :
    carathEDist D x y ≤ ENNReal.ofReal (carathLength D γ) := by
  rw [carathEDist_def]
  exact iInf_le_of_le γ (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le hγ (iInf_le _ hmem))))

/-- Any admissible `C¹` curve in `D` from `x` to `y` bounds `carathDist D x y` from above. -/
theorem carathDist_le_carathLength {D : Set E} {x y : E} {γ : ℝ → E}
    (h0 : γ 0 = x) (h1 : γ 1 = y) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) :
    carathDist D x y ≤ carathLength D γ := by
  rw [carathDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (carathLength_nonneg D γ)
    (carathEDist_le_carathLength h0 h1 hγ hmem)

/-- Nonnegativity of `Complex.carathDist`. -/
theorem carathDist_nonneg (D : Set E) (x y : E) : 0 ≤ carathDist D x y :=
  ENNReal.toReal_nonneg

/-- Reflexivity of `Complex.carathEDist` on `D`. -/
@[simp, grind =]
theorem carathEDist_self {D : Set E} {x : E} (hx : x ∈ D) : carathEDist D x x = 0 := by
  refine le_antisymm ?_ bot_le
  have h := carathEDist_le_carathLength (D := D) (γ := fun _ ↦ x) rfl rfl contDiffOn_const
    (fun _ _ ↦ hx)
  simpa using h

/-- Reflexivity of `Complex.carathDist`. -/
@[simp, grind =]
theorem carathDist_self (D : Set E) (x : E) : carathDist D x x = 0 := by
  by_cases hx : x ∈ D
  · simp [carathDist_def, carathEDist_self hx]
  · rw [carathDist_def, carathEDist_def]
    have htop : (⨅ (γ : ℝ → E) (_ : γ 0 = x) (_ : γ 1 = x)
        (_ : ContDiffOn ℝ 1 γ (Icc 0 1)) (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D),
        ENNReal.ofReal (carathLength D γ)) = ⊤ := by
      simp only [iInf_eq_top]
      intro γ h0 _ _ hmem
      exact absurd (h0 ▸ hmem 0 (left_mem_Icc.mpr zero_le_one)) hx
    rw [htop, ENNReal.toReal_top]

/-- Symmetry of `Complex.carathEDist`. -/
theorem carathEDist_comm (D : Set E) (x y : E) :
    carathEDist D x y = carathEDist D y x := by
  suffices h : ∀ a b : E, carathEDist D a b ≤ carathEDist D b a from le_antisymm (h x y) (h y x)
  intro a b
  rw [carathEDist_def, carathEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  let γr : ℝ → E := fun t ↦ γ (1 - t)
  have hγr : ContDiffOn ℝ 1 γr (Icc 0 1) := by
    refine hγ.comp (contDiff_const.sub contDiff_id).contDiffOn fun t ht ↦ ?_
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmemr : ∀ t ∈ Icc (0 : ℝ) 1, γr t ∈ D := fun t ht ↦
    hmem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlen : carathLength D γr = carathLength D γ := by
    rw [carathLength_def, carathLength_def]
    have hcongr : (∫ t in (0 : ℝ)..1, carathFinsler D (γr t) (deriv γr t)) =
        ∫ t in (0 : ℝ)..1, carathFinsler D (γ (1 - t)) (deriv γ (1 - t)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hγ_diff : DifferentiableAt ℝ γ (1 - t) :=
        (hγ.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
      have hline : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have hcomp : HasDerivAt γr (-deriv γ (1 - t)) t := by
        simpa [γr, Function.comp_def, neg_smul] using hγ_diff.hasDerivAt.scomp t hline
      rw [hcomp.deriv, carathFinsler_neg]
    rw [hcongr,
      intervalIntegral.integral_comp_sub_left (fun u ↦ carathFinsler D (γ u) (deriv γ u)) 1]
    norm_num
  rw [← hlen]
  exact carathEDist_le_carathLength (by simp [γr, h1]) (by simp [γr, h0]) hγr hmemr

/-- Symmetry of `Complex.carathDist`. -/
theorem carathDist_comm (D : Set E) (x y : E) : carathDist D x y = carathDist D y x := by
  simp only [carathDist_def, carathEDist_comm]

/-- Triangle inequality for `Complex.carathEDist` on an open set `D`. -/
theorem carathEDist_triangle {D : Set E} (hD : IsOpen D) (x y z : E) :
    carathEDist D x z ≤ carathEDist D x y + carathEDist D y z := by
  conv_rhs => rw [carathEDist_def, carathEDist_def]
  simp only [ENNReal.iInf_add]
  refine le_iInf fun γ₁ ↦ le_iInf fun h₁0 ↦ le_iInf fun h₁1 ↦ le_iInf fun hγ₁ ↦
    le_iInf fun hmem₁ ↦ ?_
  simp only [ENNReal.add_iInf]
  refine le_iInf fun γ₂ ↦ le_iInf fun h₂0 ↦ le_iInf fun h₂1 ↦ le_iInf fun hγ₂ ↦
    le_iInf fun hmem₂ ↦ ?_
  have hmeet : γ₁ 1 = γ₂ 0 := h₁1.trans h₂0.symm
  have hγ : ContDiffOn ℝ 1 (glueCubic γ₁ γ₂) (Icc 0 1) := contDiffOn_glueCubic hγ₁ hγ₂ hmeet
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, glueCubic γ₁ γ₂ t ∈ D := fun t _ ↦ by
    dsimp [glueCubic]
    split_ifs
    · exact hmem₁ _ (cubicPlateau_mem_Icc _)
    · exact hmem₂ _ (cubicPlateau_mem_Icc _)
  have h0 : glueCubic γ₁ γ₂ 0 = x := by
    simp [glueCubic, cubicPlateau_of_nonpos le_rfl, h₁0]
  have h1 : glueCubic γ₁ γ₂ 1 = z := by
    dsimp [glueCubic]
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (by norm_num),
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, cubicPlateau_of_one_le le_rfl, h₂1]
  have hlen := carathLength_glueCubic hD hγ₁ hγ₂ hmem₁ hmem₂ hmeet
  calc carathEDist D x z ≤ ENNReal.ofReal (carathLength D (glueCubic γ₁ γ₂)) :=
        carathEDist_le_carathLength h0 h1 hγ hmem
    _ = ENNReal.ofReal (carathLength D γ₁ + carathLength D γ₂) := by rw [hlen]
    _ = ENNReal.ofReal (carathLength D γ₁) + ENNReal.ofReal (carathLength D γ₂) :=
        ENNReal.ofReal_add (carathLength_nonneg D γ₁) (carathLength_nonneg D γ₂)

/-- Local ball upper bound for `carathEDist`: if `D` is open, `Metric.ball x r ⊆ D` (`0 < r`), and
`y ∈ Metric.ball x (r / 2)`, then `carathEDist D x y ≤ ENNReal.ofReal ((2 / r) * dist x y)`. -/
theorem carathEDist_le_of_ball_subset {D : Set E} (hD : IsOpen D) {x y : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ D) (hy : y ∈ Metric.ball x (r / 2)) :
    carathEDist D x y ≤ ENNReal.ofReal ((2 / r) * dist x y) := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cd : ContDiffOn ℝ 1 γ (Icc 0 1) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
      (contDiff_id.smul contDiff_const)).contDiffOn
  have hmem_half : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x (r / 2) := fun t ht ↦ by
    have hdist : dist (γ t) x = t * dist y x := by
      have hsub : γ t - x = t • (y - x) := by
        dsimp [γ]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_eq_norm]
    rw [Metric.mem_ball, hdist]
    have hy' : dist y x < r / 2 := Metric.mem_ball.mp hy
    calc t * dist y x ≤ 1 * dist y x := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
      _ = dist y x := one_mul _
      _ < r / 2 := hy'
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦
    hball (Metric.ball_subset_ball (by linarith) (hmem_half t ht))
  have hderiv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ x + s • (y - x) := funext fun s ↦ by
      dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, carathFinsler D (γ t) (deriv γ t) ≤ (2 / r) * dist x y :=
    fun t ht ↦ by
      have hball_t : Metric.ball (γ t) (r / 2) ⊆ D := fun w hw ↦ by
        apply hball
        have h1 : dist (γ t) x < r / 2 := Metric.mem_ball.mp (hmem_half t ht)
        rw [Metric.mem_ball] at hw ⊢
        linarith [dist_triangle w (γ t) x]
      rw [(hderiv t).deriv]
      have hcf := carathFinsler_le_of_ball_subset (half_pos hr) hball_t (y - x)
      rw [show (r / 2)⁻¹ = 2 / r by field_simp [hr.ne'], ← dist_eq_norm, dist_comm y x] at hcf
      exact hcf
  have hint := intervalIntegrable_carathFinsler_deriv hD hγ_cd hmem
  have hlen : carathLength D γ ≤ (2 / r) * dist x y := by
    rw [carathLength_def]
    have hconst : ∫ t in (0 : ℝ)..1, (2 / r) * dist x y = (2 / r) * dist x y := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hbound
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ]
  exact (carathEDist_le_carathLength h0 h1 hγ_cd hmem).trans (ENNReal.ofReal_le_ofReal hlen)

/-- On an open connected set `D`, `carathEDist D x y < ⊤` for all `x, y ∈ D`. -/
theorem carathEDist_lt_top {D : Set E} (hD : IsOpen D) (hconn : IsConnected D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) : carathEDist D x y < ⊤ := by
  let U : Set E := {z ∈ D | carathEDist D x z < ⊤}
  let V : Set E := {z ∈ D | carathEDist D x z = ⊤}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzD, hz_fin⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z hzD
    refine ⟨r / 2, half_pos hr, fun w hw ↦ ?_⟩
    have hwD : w ∈ D := hball (Metric.ball_subset_ball (by linarith) hw)
    have hzw : carathEDist D z w < ⊤ :=
      (carathEDist_le_of_ball_subset hD hr hball hw).trans_lt ENNReal.ofReal_lt_top
    exact ⟨hwD, (carathEDist_triangle hD x z w).trans_lt (ENNReal.add_lt_top.mpr ⟨hz_fin, hzw⟩)⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzD, hz_top⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z hzD
    refine ⟨r / 2, half_pos hr, fun w hw ↦ ?_⟩
    have hwD : w ∈ D := hball (Metric.ball_subset_ball (by linarith) hw)
    refine ⟨hwD, ?_⟩
    by_contra hw_ne
    have hw_fin : carathEDist D x w < ⊤ := lt_top_iff_ne_top.mpr hw_ne
    have hwz : carathEDist D w z < ⊤ := by
      rw [carathEDist_comm]
      exact (carathEDist_le_of_ball_subset hD hr hball hw).trans_lt ENNReal.ofReal_lt_top
    have hxz : carathEDist D x z < ⊤ :=
      (carathEDist_triangle hD x w z).trans_lt (ENNReal.add_lt_top.mpr ⟨hw_fin, hwz⟩)
    exact absurd hz_top hxz.ne
  have hsub : D ⊆ U ∪ V := fun z hz ↦ by
    rcases lt_or_eq_of_le (le_top : carathEDist D x z ≤ ⊤) with hlt | heq
    · exact Or.inl ⟨hz, hlt⟩
    · exact Or.inr ⟨hz, heq⟩
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hlt⟩ ⟨_, heq⟩
    exact hlt.ne heq
  have hneU : (D ∩ U).Nonempty := ⟨x, hx, hx, by simp [carathEDist_self hx]⟩
  exact (hconn.isPreconnected.subset_left_of_subset_union hU_open hV_open hdisj hsub hneU hy).2

/-- Triangle inequality for `Complex.carathDist` on an open connected set `D`. -/
theorem carathDist_triangle {D : Set E} (hD : IsOpen D) (hconn : IsConnected D)
    {x y z : E} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    carathDist D x z ≤ carathDist D x y + carathDist D y z := by
  rw [carathDist_def, carathDist_def, carathDist_def,
    ← ENNReal.toReal_add (carathEDist_lt_top hD hconn hx hy).ne
      (carathEDist_lt_top hD hconn hy hz).ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨carathEDist_lt_top hD hconn hx hy,
      carathEDist_lt_top hD hconn hy hz⟩).ne
    (carathEDist_triangle hD x y z)

/-- Local Euclidean upper bound for `carathDist`: if `D` is open, `Metric.ball x r ⊆ D` (`0 < r`),
and `y ∈ Metric.ball x (r / 2)`, then `carathDist D x y ≤ (2 / r) * dist x y`. -/
theorem carathDist_le_two_div_mul_dist_of_ball_subset {D : Set E} (hD : IsOpen D) {x y : E}
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball x r ⊆ D) (hy : y ∈ Metric.ball x (r / 2)) :
    carathDist D x y ≤ (2 / r) * dist x y := by
  rw [carathDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (carathEDist_le_of_ball_subset hD hr hball hy)

/-- **Euclidean lower bound for the Carathéodory--Reiffen distance**: on an open bounded
connected set `D`, `dist x y ≤ (Metric.diam D + 1) * carathDist D x y` for all `x, y ∈ D`. -/
theorem dist_le_diam_add_one_mul_carathDist {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) (hconn : IsConnected D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    dist x y ≤ (Metric.diam D + 1) * carathDist D x y := by
  have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
  have hden_pos : 0 < Metric.diam D + 1 := by linarith
  have hfin : carathEDist D x y ≠ ⊤ := (carathEDist_lt_top hD hconn hx hy).ne
  suffices h : ENNReal.ofReal (dist x y) ≤
      ENNReal.ofReal (Metric.diam D + 1) * carathEDist D x y by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    rwa [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hden_pos.le, ← carathDist_def] at hto
  have hc0 : ENNReal.ofReal (Metric.diam D + 1) ≠ 0 := by simp [hden_pos]
  have hct : ENNReal.ofReal (Metric.diam D + 1) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [carathEDist_def, mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct)]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct), mul_comm,
    ← ENNReal.ofReal_mul hden_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint := intervalIntegrable_carathFinsler_deriv hD hγ hmem
  have hint_scaled : IntervalIntegrable
      (fun t ↦ (Metric.diam D + 1) * carathFinsler D (γ t) (deriv γ t))
      MeasureTheory.volume 0 1 := hint.const_mul _
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖deriv γ t‖ ≤ (Metric.diam D + 1) * carathFinsler D (γ t) (deriv γ t) := fun t ht ↦ by
    have hlow := le_carathFinsler_of_isBounded hD hDbdd
      (hmem t (Ioo_subset_Icc_self ht)) (deriv γ t)
    have hmul := mul_le_mul_of_nonneg_left hlow hden_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul] at hmul
  have hmvi := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    hγ.continuousOn ((hγ.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall hbound) hint_scaled
  rw [h0, h1] at hmvi
  rw [dist_comm, dist_eq_norm]
  refine hmvi.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, carathLength_def]

/-- **Schwarz--Pick non-expansiveness of `carathEDist`**: if `f : E → F` is holomorphic on an
open set `D` and maps `D` into an open set `D'`, then
`carathEDist D' (f x) (f y) ≤ carathEDist D x y` for all `x, y ∈ D`. -/
theorem carathEDist_comp_le [CompleteSpace F] {D : Set E} {D' : Set F} (hD : IsOpen D)
    (hD' : IsOpen D') {f : E → F} (hf_diff : DifferentiableOn ℂ f D)
    (hf_maps : Set.MapsTo f D D') (x y : E) :
    carathEDist D' (f x) (f y) ≤ carathEDist D x y := by
  rw [carathEDist_def, carathEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  have hf_cd : ContDiffOn ℝ 1 f D :=
    ((hf_diff.contDiffOn_of_completeSpace hD).of_le le_top).restrict_scalars ℝ
  have hfγ_cd : ContDiffOn ℝ 1 (f ∘ γ) (Icc 0 1) := hf_cd.comp hγ hmem
  have hfγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (f ∘ γ) t ∈ D' := fun t ht ↦ hf_maps (hmem t ht)
  have hlen_le : carathLength D' (f ∘ γ) ≤ carathLength D γ := by
    rw [carathLength_def, carathLength_def]
    have hint₁ := intervalIntegrable_carathFinsler_deriv hD' hfγ_cd hfγ_mem
    have hint₂ := intervalIntegrable_carathFinsler_deriv hD hγ hmem
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun t ht ↦ ?_
    · exact hint₁.1.mono_set Ioo_subset_Ioc_self
    · exact hint₂.1.mono_set Ioo_subset_Ioc_self
    · have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hγ_at : DifferentiableAt ℝ γ t :=
        (hγ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
      have hf_at : DifferentiableAt ℂ f (γ t) :=
        hf_diff.differentiableAt (hD.mem_nhds (hmem t ht_icc))
      have hcomp : HasDerivAt (f ∘ γ) (fderiv ℂ f (γ t) (deriv γ t)) t :=
        (hf_at.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hγ_at.hasDerivAt |> fun h ↦ by
          simpa [(hf_at.hasFDerivAt.restrictScalars ℝ).fderiv] using h
      rw [Function.comp_apply, hcomp.deriv]
      exact carathFinsler_comp_le hD hD' hf_diff hf_maps (hmem t ht_icc) (deriv γ t)
  exact (carathEDist_le_carathLength (by simp [h0]) (by simp [h1]) hfγ_cd hfγ_mem).trans
    (ENNReal.ofReal_le_ofReal hlen_le)

/-- **Schwarz--Pick non-expansiveness of `carathDist`**: if `f : E → F` is holomorphic on an open
connected set `D` and maps `D` into an open connected set `D'`, then
`carathDist D' (f x) (f y) ≤ carathDist D x y` for all `x, y ∈ D`. -/
theorem carathDist_comp_le [CompleteSpace F] {D : Set E} {D' : Set F} (hD : IsOpen D)
    (hD' : IsOpen D') (hconn : IsConnected D) {f : E → F} (hf_diff : DifferentiableOn ℂ f D)
    (hf_maps : Set.MapsTo f D D') {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    carathDist D' (f x) (f y) ≤ carathDist D x y := by
  rw [carathDist_def, carathDist_def]
  exact ENNReal.toReal_mono (carathEDist_lt_top hD hconn hx hy).ne
    (carathEDist_comp_le hD hD' hf_diff hf_maps x y)

/-- **Earle--Hamilton global contraction in `carathEDist`**: if `D` is open and bounded,
`f : E → E` is holomorphic on `D`, and `∀ x ∈ D, Metric.ball (f x) δ ⊆ D` for some `δ > 0`, then
`carathEDist D (f x) (f y) ≤ ENNReal.ofReal (1 + δ / (2 * (Metric.diam D + 1)))⁻¹ *`
`carathEDist D x y` for all `x, y ∈ D`. -/
theorem carathEDist_le_of_ball_subset' [CompleteSpace E] {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} (hf_diff : DifferentiableOn ℂ f D)
    (hball : ∀ x ∈ D, Metric.ball (f x) δ ⊆ D) (x y : E) :
    carathEDist D (f x) (f y) ≤
      ENNReal.ofReal ((1 + δ / (2 * (Metric.diam D + 1)))⁻¹) * carathEDist D x y := by
  set κ : ℝ := (1 + δ / (2 * (Metric.diam D + 1)))⁻¹
  have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hf_maps : Set.MapsTo f D D := fun z hz ↦ hball z hz (Metric.mem_ball_self hδ)
  have hc0 : ENNReal.ofReal κ ≠ 0 := by simp [hκ_pos]
  have hct : ENNReal.ofReal κ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [carathEDist_def, carathEDist_def, mul_comm,
    ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct)]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct), mul_comm,
    ← ENNReal.ofReal_mul hκ_pos.le]
  have hf_cd : ContDiffOn ℝ 1 f D :=
    ((hf_diff.contDiffOn_of_completeSpace hD).of_le le_top).restrict_scalars ℝ
  have hfγ_cd : ContDiffOn ℝ 1 (f ∘ γ) (Icc 0 1) := hf_cd.comp hγ hmem
  have hfγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (f ∘ γ) t ∈ D := fun t ht ↦ hf_maps (hmem t ht)
  have hlen_le : carathLength D (f ∘ γ) ≤ κ * carathLength D γ := by
    rw [carathLength_def, carathLength_def, ← intervalIntegral.integral_const_mul]
    have hint₁ := intervalIntegrable_carathFinsler_deriv hD hfγ_cd hfγ_mem
    have hint₂ := (intervalIntegrable_carathFinsler_deriv hD hγ hmem).const_mul κ
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun t ht ↦ ?_
    · exact hint₁.1.mono_set Ioo_subset_Ioc_self
    · exact hint₂.1.mono_set Ioo_subset_Ioc_self
    · have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hγ_at : DifferentiableAt ℝ γ t :=
        (hγ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
      have hf_at : DifferentiableAt ℂ f (γ t) :=
        hf_diff.differentiableAt (hD.mem_nhds (hmem t ht_icc))
      have hcomp : HasDerivAt (f ∘ γ) (fderiv ℂ f (γ t) (deriv γ t)) t :=
        (hf_at.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hγ_at.hasDerivAt |> fun h ↦ by
          simpa [(hf_at.hasFDerivAt.restrictScalars ℝ).fderiv] using h
      rw [Function.comp_apply, hcomp.deriv]
      exact carathFinsler_fderiv_le_of_ball_subset hD hDbdd hδ hf_diff hball
        (hmem t ht_icc) (deriv γ t)
  exact (carathEDist_le_carathLength (by simp [h0]) (by simp [h1]) hfγ_cd hfγ_mem).trans
    (ENNReal.ofReal_le_ofReal hlen_le)

/-- **Earle--Hamilton global contraction in `carathDist`**: if `D` is open, bounded, and
connected, `f : E → E` is holomorphic on `D`, and `∀ x ∈ D, Metric.ball (f x) δ ⊆ D` for some
`δ > 0`, then `carathDist D (f x) (f y) ≤ (1 + δ / (2 * (Metric.diam D + 1)))⁻¹ * carathDist D x y`
for all `x, y ∈ D`. -/
theorem carathDist_le_of_ball_subset [CompleteSpace E] {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) (hconn : IsConnected D) {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} (hf_diff : DifferentiableOn ℂ f D)
    (hball : ∀ x ∈ D, Metric.ball (f x) δ ⊆ D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    carathDist D (f x) (f y) ≤
      (1 + δ / (2 * (Metric.diam D + 1)))⁻¹ * carathDist D x y := by
  have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
  have hκ_nn : 0 ≤ (1 + δ / (2 * (Metric.diam D + 1)))⁻¹ := by positivity
  have hfin : carathEDist D x y ≠ ⊤ := (carathEDist_lt_top hD hconn hx hy).ne
  have he := carathEDist_le_of_ball_subset' hD hDbdd hδ hf_diff hball x y
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he
  rwa [← carathDist_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ_nn, ← carathDist_def] at hto

end Complex

end CarathDist

/-! ### Part 2: The Earle--Hamilton fixed-point theorem -/

section EarleHamiltonTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

namespace Complex

/-- **Earle--Hamilton quantitative convergence and fixed-point theorem**: let `D` be a nonempty
open bounded connected subset of a complex Banach space `E`, and let `f : E → E` be complex
differentiable on `D` with `∃ δ > 0, ∀ x ∈ D, Metric.ball (f x) δ ⊆ D`. Then `f` has a unique
fixed point `x_* ∈ D`, and for every `y₀ ∈ D`, `f^[n] y₀ → x_*` at geometric rate
`κ = (1 + δ / (2 * (Metric.diam D + 1)))⁻¹ < 1` with respect to `carathDist D` and Euclidean
distance. -/
theorem existsUnique_fixedPoint_and_tendsto_earleHamilton {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) (hconn : IsConnected D) {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} (hf_diff : DifferentiableOn ℂ f D)
    (hball : ∀ x ∈ D, Metric.ball (f x) δ ⊆ D) :
    ∃ x_star ∈ D, f x_star = x_star ∧
      (∀ y ∈ D, f y = y → y = x_star) ∧
      (∀ y₀ ∈ D, Tendsto (fun n ↦ f^[n] y₀) atTop (𝓝 x_star)) ∧
      (∀ y₀ ∈ D, ∀ n : ℕ,
        dist (f^[n] y₀) x_star ≤
          (Metric.diam D + 1) *
            ((1 + δ / (2 * (Metric.diam D + 1)))⁻¹ ^ n * carathDist D y₀ x_star)) := by
  have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
  set κ : ℝ := (1 + δ / (2 * (Metric.diam D + 1)))⁻¹
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_lt : κ < 1 := by
    dsimp [κ]
    refine inv_lt_one_of_one_lt₀ ?_
    have ht : 0 < δ / (2 * (Metric.diam D + 1)) := by positivity
    linarith
  have hf_maps : Set.MapsTo f D D := fun x hx ↦ hball x hx (Metric.mem_ball_self hδ)
  have hiter_mem : ∀ y ∈ D, ∀ n : ℕ, f^[n] y ∈ D := fun y hy n ↦ by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hf_maps ih
  have hiter_carath : ∀ x ∈ D, ∀ y ∈ D, ∀ n : ℕ,
      carathDist D (f^[n] x) (f^[n] y) ≤ κ ^ n * carathDist D x y := fun x hx y hy n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      have hc := carathDist_le_of_ball_subset hD hDbdd hconn hδ hf_diff hball
        (hiter_mem x hx n) (hiter_mem y hy n)
      change carathDist D (f (f^[n] x)) (f (f^[n] y)) ≤ κ * carathDist D (f^[n] x) (f^[n] y) at hc
      exact hc.trans ((mul_le_mul_of_nonneg_left ih hκ_pos.le).trans_eq (mul_assoc _ _ _).symm)
  have hstep_carath : ∀ x₀ ∈ D, ∀ n : ℕ,
      carathDist D (f^[n] x₀) (f^[n + 1] x₀) ≤ κ ^ n * carathDist D x₀ (f x₀) :=
    fun x₀ hx₀ n ↦ by
      rw [Function.iterate_succ_apply f n x₀]
      exact hiter_carath x₀ hx₀ (f x₀) (hf_maps hx₀) n
  have hcauchy_of : ∀ x₀ ∈ D, CauchySeq (fun n ↦ f^[n] x₀) := fun x₀ hx₀ ↦ by
    have hdist_step : ∀ n : ℕ,
        dist (f^[n] x₀) (f^[n + 1] x₀) ≤
          ((Metric.diam D + 1) * carathDist D x₀ (f x₀)) * κ ^ n := fun n ↦ by
      have hlow := dist_le_diam_add_one_mul_carathDist hD hDbdd hconn
        (hiter_mem x₀ hx₀ n) (hiter_mem x₀ hx₀ (n + 1))
      have hst := hstep_carath x₀ hx₀ n
      have hmul := mul_le_mul_of_nonneg_left hst (by linarith : 0 ≤ Metric.diam D + 1)
      refine hlow.trans (hmul.trans_eq ?_)
      ring
    exact cauchySeq_of_le_geometric κ ((Metric.diam D + 1) * carathDist D x₀ (f x₀))
      hκ_lt hdist_step
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete (hcauchy_of x₀ hx₀)
  have hx_star_mem : x_star ∈ D := by
    have h_ev := Metric.tendsto_atTop.mp hx_lim (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := h_ev
    have hdist : dist (f^[N + 1] x₀) x_star < δ / 2 := by
      simpa [dist_comm] using hN (N + 1) (Nat.le_succ N)
    have hsub : Metric.ball (f (f^[N] x₀)) δ ⊆ D := hball (f^[N] x₀) (hiter_mem x₀ hx₀ N)
    apply hsub
    rw [← Function.iterate_succ_apply' f N x₀, Metric.mem_ball, dist_comm]
    exact hdist.trans (half_lt_self hδ)
  have hf_cont : ContinuousAt f x_star :=
    hf_diff.continuousOn.continuousAt (hD.mem_nhds hx_star_mem)
  have hx_fix : f x_star = x_star := by
    have h1 : Tendsto (fun n ↦ f (f^[n] x₀)) atTop (𝓝 (f x_star)) :=
      hf_cont.tendsto.comp hx_lim
    have h2 : Tendsto (fun n ↦ f (f^[n] x₀)) atTop (𝓝 x_star) := by
      have hshift : Tendsto (fun n ↦ f^[n + 1] x₀) atTop (𝓝 x_star) :=
        hx_lim.comp (tendsto_add_atTop_nat 1)
      simpa [Function.iterate_succ_apply'] using hshift
    exact tendsto_nhds_unique h1 h2
  have h_uniq : ∀ y ∈ D, f y = y → y = x_star := fun y hy hfy ↦ by
    have hle := carathDist_le_of_ball_subset hD hDbdd hconn hδ hf_diff hball hy hx_star_mem
    rw [hfy, hx_fix] at hle
    have h0 : carathDist D y x_star = 0 := by
      apply le_antisymm _ (carathDist_nonneg D y x_star)
      nlinarith [carathDist_nonneg D y x_star]
    have hdist := dist_le_diam_add_one_mul_carathDist hD hDbdd hconn hy hx_star_mem
    rw [h0, mul_zero] at hdist
    exact dist_le_zero.mp hdist
  have h_rate : ∀ y₀ ∈ D, ∀ n : ℕ,
      dist (f^[n] y₀) x_star ≤
        (Metric.diam D + 1) * (κ ^ n * carathDist D y₀ x_star) := fun y₀ hy₀ n ↦ by
    have hfix_n : f^[n] x_star = x_star := Function.iterate_fixed hx_fix n
    have hlow := dist_le_diam_add_one_mul_carathDist hD hDbdd hconn
      (hiter_mem y₀ hy₀ n) hx_star_mem
    have hcar := hiter_carath y₀ hy₀ x_star hx_star_mem n
    rw [hfix_n] at hcar
    exact hlow.trans (mul_le_mul_of_nonneg_left hcar (by linarith))
  have h_tend : ∀ y₀ ∈ D, Tendsto (fun n ↦ f^[n] y₀) atTop (𝓝 x_star) := fun y₀ hy₀ ↦ by
    have hzero : Tendsto (fun n : ℕ ↦ (Metric.diam D + 1) * (κ ^ n * carathDist D y₀ x_star))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ κ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hκ_pos.le hκ_lt
      simpa using tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun n ↦ dist_nonneg) (Eventually.of_forall (h_rate y₀ hy₀))
      |> tendsto_iff_dist_tendsto_zero.mpr
  exact ⟨x_star, hx_star_mem, hx_fix, h_uniq, h_tend, h_rate⟩

/-- **Earle--Hamilton fixed-point theorem**: if `D` is a nonempty open bounded connected subset of
a complex Banach space `E` and `f : E → E` is holomorphic on `D` with
`∃ δ > 0, ∀ x ∈ D, Metric.ball (f x) δ ⊆ D`, then `f` has a unique fixed point in `D`. -/
theorem existsUnique_fixedPoint_earleHamilton {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) (hconn : IsConnected D) {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} (hf_diff : DifferentiableOn ℂ f D)
    (hball : ∀ x ∈ D, Metric.ball (f x) δ ⊆ D) :
    ∃! x_star ∈ D, f x_star = x_star := by
  obtain ⟨x_star, hx_star, hx_fix, huniq, -, -⟩ :=
    existsUnique_fixedPoint_and_tendsto_earleHamilton hD hDbdd hconn hδ hf_diff hball
  exact ⟨x_star, ⟨hx_star, hx_fix⟩, fun y ⟨hyD, hyf⟩ ↦ huniq y hyD hyf⟩

/-- **Earle--Hamilton iteration convergence**: under the hypotheses of the Earle--Hamilton
theorem, the iterates `f^[n] y₀` converge to the unique fixed point `x_* ∈ D` from every starting
point `y₀ ∈ D`. -/
theorem tendsto_iterate_earleHamilton {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) (hconn : IsConnected D) {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} (hf_diff : DifferentiableOn ℂ f D)
    (hball : ∀ x ∈ D, Metric.ball (f x) δ ⊆ D) {x_star : E}
    (hx_star : x_star ∈ D) (hx_fix : f x_star = x_star) {y₀ : E} (hy₀ : y₀ ∈ D) :
    Tendsto (fun n ↦ f^[n] y₀) atTop (𝓝 x_star) := by
  obtain ⟨x₁, -, hx₁_fix, huniq, htend, -⟩ :=
    existsUnique_fixedPoint_and_tendsto_earleHamilton hD hDbdd hconn hδ hf_diff hball
  have heq : x_star = x₁ := huniq x_star hx_star hx_fix
  simpa [heq] using htend y₀ hy₀

/-- **Earle--Hamilton geometric convergence bound**: quantitative Euclidean decay rate for the
iterates `f^[n] y₀` converging to `x_* ∈ D`. -/
theorem dist_iterate_fixedPoint_le_earleHamilton {D : Set E} (hD : IsOpen D)
    (hDbdd : Bornology.IsBounded D) (hconn : IsConnected D) {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} (hf_diff : DifferentiableOn ℂ f D)
    (hball : ∀ x ∈ D, Metric.ball (f x) δ ⊆ D) {x_star : E}
    (hx_star : x_star ∈ D) (hx_fix : f x_star = x_star) {y₀ : E} (hy₀ : y₀ ∈ D) (n : ℕ) :
    dist (f^[n] y₀) x_star ≤
      (Metric.diam D + 1) *
        ((1 + δ / (2 * (Metric.diam D + 1)))⁻¹ ^ n * carathDist D y₀ x_star) := by
  obtain ⟨x₁, -, -, huniq, -, hrate⟩ :=
    existsUnique_fixedPoint_and_tendsto_earleHamilton hD hDbdd hconn hδ hf_diff hball
  have heq : x_star = x₁ := huniq x_star hx_star hx_fix
  simpa [heq] using hrate y₀ hy₀ n

end Complex

end EarleHamiltonTheorem

/-! ### Part 3: Active examples and sharpness witnesses -/

section Witnesses

namespace Complex

/-- **Active nonlinear Banach-space witness for the Earle--Hamilton theorem**: on any nontrivial
complex Banach space `E`, there exist a unit vector `u` and a quadratic holomorphic map `f : E → E`
sending `Metric.ball (0 : E) 1` into `Metric.ball (0 : E) (1 / 2)` (hence strict-inclusion radius
`δ = 1 / 2`), whose unique fixed point in `Metric.ball (0 : E) 1` is `((2 - √3 : ℝ) : ℂ) • u`,
to which `f^[n] y₀` converges for every `y₀ ∈ Metric.ball (0 : E) 1`. -/
theorem exists_earleHamilton_quadratic_ball_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (u : E) (f : E → E), ‖u‖ = 1 ∧ DifferentiableOn ℂ f (Metric.ball (0 : E) 1) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, Metric.ball (f x) (1 / 2) ⊆ Metric.ball (0 : E) 1) ∧
      ((2 - Real.sqrt 3 : ℝ) : ℂ) • u ∈ Metric.ball (0 : E) 1 ∧
      f (((2 - Real.sqrt 3 : ℝ) : ℂ) • u) = ((2 - Real.sqrt 3 : ℝ) : ℂ) • u ∧
      (∀ y₀ ∈ Metric.ball (0 : E) 1,
        Tendsto (fun n ↦ f^[n] y₀) atTop (𝓝 (((2 - Real.sqrt 3 : ℝ) : ℂ) • u))) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  let u : E := (‖u₀‖ : ℂ)⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu₀_pos.le,
      inv_mul_cancel₀ hu₀_pos.ne']
  obtain ⟨φ, hφ_norm, hφu⟩ := exists_dual_vector ℂ u (by simp [hu_norm])
  have hφu1 : φ u = 1 := by simpa [hu_norm] using hφu
  let f : E → E := fun x ↦ ((1 / 4 : ℂ) + (1 / 4 : ℂ) * φ x ^ 2) • u
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : E) 1) := by
    have hs : Differentiable ℂ (fun x : E ↦ (1 / 4 : ℂ) + (1 / 4 : ℂ) * φ x ^ 2) :=
      (differentiable_const _).add ((differentiable_const _).mul (φ.differentiable.pow 2))
    exact (hs.smul_const u).differentiableOn
  have hf_ball : ∀ x ∈ Metric.ball (0 : E) 1,
      Metric.ball (f x) (1 / 2) ⊆ Metric.ball (0 : E) 1 := by
    intro x hx y hy
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hφx : ‖φ x‖ < 1 := (φ.le_opNorm x).trans_lt (by simpa [hφ_norm] using hx1)
    have hfx : ‖f x‖ < 1 / 2 := by
      dsimp [f]
      rw [norm_smul, hu_norm, mul_one]
      have htri : ‖(1 / 4 : ℂ) + (1 / 4 : ℂ) * φ x ^ 2‖ ≤
          ‖(1 / 4 : ℂ)‖ + ‖(1 / 4 : ℂ) * φ x ^ 2‖ := norm_add_le _ _
      have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      have hsq : ‖φ x ^ 2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hφx (by decide)
      calc ‖(1 / 4 : ℂ) + (1 / 4 : ℂ) * φ x ^ 2‖
          ≤ 1 / 4 + (1 / 4) * ‖φ x ^ 2‖ := by
            simpa [h14, norm_mul] using htri
        _ < 1 / 4 + (1 / 4) * 1 := by linarith
        _ = 1 / 2 := by norm_num
    rw [mem_ball_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - f x) + f x‖ := by simp
      _ ≤ ‖y - f x‖ + ‖f x‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hy hfx
      _ = 1 := by norm_num
  let c : ℝ := 2 - Real.sqrt 3
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_pos : 0 < c := sub_pos.mpr hsqrt_lt
  have hc_lt : c < 1 := by dsimp [c]; linarith
  let x_star : E := (c : ℂ) • u
  have hx_star_mem : x_star ∈ Metric.ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
    exact hc_lt
  have hx_star_fix : f x_star = x_star := by
    have hφx : φ x_star = (c : ℂ) := by
      simp [x_star, hφu1]
    have hquad : (1 / 4 : ℂ) + (1 / 4 : ℂ) * (c : ℂ) ^ 2 = (c : ℂ) := by
      have hreal : (1 / 4 : ℝ) + (1 / 4 : ℝ) * c ^ 2 = c := by
        dsimp [c]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hcast : ((1 / 4 : ℝ) + (1 / 4 : ℝ) * c ^ 2 : ℂ) = (c : ℂ) := by exact_mod_cast hreal
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] using hcast
    dsimp [f]
    rw [hφx, hquad]
  have hconv : ∀ y₀ ∈ Metric.ball (0 : E) 1,
      Tendsto (fun n ↦ f^[n] y₀) atTop (𝓝 x_star) := fun y₀ hy₀ ↦ by
    have hD : IsOpen (Metric.ball (0 : E) 1) := Metric.isOpen_ball
    have hDbdd : Bornology.IsBounded (Metric.ball (0 : E) 1) := Metric.isBounded_ball
    have hconn : IsConnected (Metric.ball (0 : E) 1) :=
      (convex_ball (0 : E) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact tendsto_iterate_earleHamilton hD hDbdd hconn (by norm_num) hf_diff hf_ball
      hx_star_mem hx_star_fix hy₀
  exact ⟨u, f, hu_norm, hf_diff, hf_ball, hx_star_mem, hx_star_fix, hconv⟩

/-- **Sharpness witness 1**: without the strict-inclusion radius `δ > 0`, a holomorphic self-map
of the open unit ball (`id`) need not have a unique fixed point. -/
theorem not_existsUnique_fixedPoint_id_unitBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] :
    ¬ ∃! x ∈ Metric.ball (0 : E) 1, (id : E → E) x = x := by
  rintro ⟨x, ⟨hx, _⟩, huniq⟩
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  let u : E := ((2 * ‖u₀‖ : ℝ)⁻¹ : ℂ) • u₀
  have hu_norm : ‖u‖ = 1 / 2 := by
    dsimp [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖u₀‖)]
    have hne : ‖u₀‖ ≠ 0 := hu₀_pos.ne'
    field_simp [hne]
  have h0_mem : (0 : E) ∈ Metric.ball (0 : E) 1 := Metric.mem_ball_self zero_lt_one
  have hu_mem : u ∈ Metric.ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, hu_norm]
    norm_num
  have h0_eq : (0 : E) = x := huniq 0 ⟨h0_mem, rfl⟩
  have hu_eq : u = x := huniq u ⟨hu_mem, rfl⟩
  have hu0 : u = 0 := hu_eq.trans h0_eq.symm
  rw [hu0, norm_zero] at hu_norm
  norm_num at hu_norm

/-- **Sharpness witness 2**: the Möbius automorphism `z ↦ (z + 1/2) / (1 + z/2)` maps the open
unit disc holomorphically onto itself (`MapsTo`), yet has no fixed point in `Metric.ball 0 1`
(nor does any strict-inclusion radius `δ > 0` exist). -/
theorem moebiusUnitDiscShift_mapsTo_and_no_fixedPoint :
    let f : ℂ → ℂ := fun z ↦ (z + 1 / 2) / (1 + 1 / 2 * z)
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      (¬ ∃ z ∈ Metric.ball (0 : ℂ) 1, f z = z) := by
  intro f
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) + 1 / 2 * z ≠ 0 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    intro heq
    have h1 : (1 : ℂ) = -(1 / 2 * z) := eq_neg_of_add_eq_zero_left heq
    have hn : ‖(1 : ℂ)‖ = ‖-(1 / 2 * z)‖ := congrArg norm h1
    rw [norm_one, norm_neg, norm_mul] at hn
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at hn
    linarith
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    DifferentiableWithinAt.div
      (differentiableWithinAt_id.add (differentiableWithinAt_const _))
      ((differentiableWithinAt_const _).add
        ((differentiableWithinAt_const _).mul differentiableWithinAt_id))
      (hden_ne z hz)
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff]
    dsimp [f]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne z hz)), ← sq_lt_sq₀ (norm_nonneg _)
      (norm_nonneg _)]
    have hdiff : ‖(1 : ℂ) + 1 / 2 * z‖ ^ 2 - ‖z + 1 / 2‖ ^ 2 =
        (3 / 4 : ℝ) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      norm_num
      ring
    have hsq1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hpos : 0 < (3 / 4 : ℝ) * (1 - ‖z‖ ^ 2) := by linarith
    linarith [hdiff, hpos]
  have hno_fix : ¬ ∃ z ∈ Metric.ball (0 : ℂ) 1, f z = z := by
    rintro ⟨z, hz, hfz⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hne := hden_ne z hz
    dsimp [f] at hfz
    rw [div_eq_iff hne] at hfz
    have hz2 : z ^ 2 = 1 := by linear_combination -2 * hfz
    have hn : ‖z‖ ^ 2 = 1 := by
      rw [← norm_pow z 2, hz2, norm_one]
    nlinarith [norm_nonneg z]
  exact ⟨hf_diff, hf_maps, hno_fix⟩

end Complex

end Witnesses

end
