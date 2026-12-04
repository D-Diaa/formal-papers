module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.ImplicitSurfaceHessian
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.RegulusQuadric

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Asymptotic Ruling and Discriminant Non-Divisibility

This module proves `not_all_quadDivCubicRem_dvd_of_two_le_deg_and_pos_disc` unconditionally
under standard Lean axioms: for any irreducible real polynomial `P : MvPolynomial (Fin 3) ℝ` of
total degree `≥ 3` with a smooth point `x₀` on `{y | eval y P = 0}` where
`0 < eval x₀ (twoLineDiscriminant P)`, `P` cannot divide both components of `quadDivCubicRem P`.

The proof integrates both asymptotic ODEs `y' = lam₁(x, y)` and `y' = lam₂(x, y)` on a local
implicit graph `x₂ = φ(x₀, x₁)`, establishes that all trajectories are straight lines contained in
`{y | eval y P = 0}`, picks three pairwise skew `lam₂`-lines met by a family of `lam₁`-lines, and
traps an open neighborhood of `{y | eval y P = 0}` inside the degree-`≤ 2` regulus quadric.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Metric Set
open scoped ContDiff Topology NNReal

private noncomputable abbrev asympX (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ φ u ![1, 0]

private noncomputable abbrev asympY (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ φ u ![0, 1]

private noncomputable abbrev asympXX (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![1, 0]

private noncomputable abbrev asympXY (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]

private noncomputable abbrev asympYY (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1]

private noncomputable abbrev asympDisc (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  asympXY φ u ^ 2 - asympXX φ u * asympYY φ u

private noncomputable abbrev asympLam1 (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (-asympXY φ u + Real.sqrt (asympDisc φ u)) / asympYY φ u

private noncomputable abbrev asympLam2 (φ : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (-asympXY φ u - Real.sqrt (asympDisc φ u)) / asympYY φ u

private lemma hasDerivAt_fin2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s]) ![d₀, d₁] t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s j ↦ ![f₀, f₁] j s)
      (ContinuousLinearMap.pi ![ContinuousLinearMap.toSpanSingleton ℝ d₀,
        ContinuousLinearMap.toSpanSingleton ℝ d₁]) t :=
    hasFDerivAt_pi.mpr fun j ↦ by
      fin_cases j
      · simpa using h₀.hasFDerivAt
      · simpa using h₁.hasFDerivAt
  convert hpi using 1
  · ext s j; fin_cases j <;> rfl
  · ext x; fin_cases x <;> simp

private lemma hasDerivAt_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s j ↦ ![f₀, f₁, f₂] j s)
      (ContinuousLinearMap.pi ![ContinuousLinearMap.toSpanSingleton ℝ d₀,
        ContinuousLinearMap.toSpanSingleton ℝ d₁,
        ContinuousLinearMap.toSpanSingleton ℝ d₂]) t :=
    hasFDerivAt_pi.mpr fun j ↦ by
      fin_cases j
      · simpa using h₀.hasFDerivAt
      · simpa using h₁.hasFDerivAt
      · simpa using h₂.hasFDerivAt
  convert hpi using 1
  · ext s j; fin_cases j <;> rfl
  · ext x; fin_cases x <;> simp

private lemma fin3_ext {α : Type*} {a b : Fin 3 → α}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext j; fin_cases j <;> assumption

private lemma sum_hessian_eq_tangentQuadForm {P : MvPolynomial (Fin 3) ℝ} {x c' : Fin 3 → ℝ}
    {y' : ℝ}
    (hc' : c' = (1 / MvPolynomial.eval x (MvPolynomial.pderiv 2 P)) •
      ((fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
        y' • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)))) :
    (∑ i : Fin 3, ∑ j : Fin 3,
        c' i * c' j * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) =
      (1 / MvPolynomial.eval x (MvPolynomial.pderiv 2 P) ^ 2) *
        (MvPolynomial.eval x (tangentQuadForm P 0) +
          MvPolynomial.eval x (tangentQuadForm P 1) * y' +
          MvPolynomial.eval x (tangentQuadForm P 2) * y' ^ 2) := by
  have hq := eval_tangentQuadForm x P 1 y'
  simp only [one_pow, mul_one] at hq
  rw [hq]
  simp only [dirDeriv_def, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    zero_mul, zero_add, map_mul, MvPolynomial.eval_C]
  rw [hc']
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma sum_mixed_hessian_eq_tangentQuadForm {P : MvPolynomial (Fin 3) ℝ}
    {x c' c'' : Fin 3 → ℝ} {y' α'' : ℝ}
    (hc' : c' = (1 / MvPolynomial.eval x (MvPolynomial.pderiv 2 P)) •
      ((fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
        y' • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i))))
    (hc'' : c'' = (α'' / MvPolynomial.eval x (MvPolynomial.pderiv 2 P)) •
      (fun i ↦ MvPolynomial.eval x (tanVecTwo P i))) :
    (∑ i : Fin 3, ∑ j : Fin 3, (c'' i * c' j + c' i * c'' j) *
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) =
      (α'' / MvPolynomial.eval x (MvPolynomial.pderiv 2 P) ^ 2) *
        (MvPolynomial.eval x (tangentQuadForm P 1) +
          2 * MvPolynomial.eval x (tangentQuadForm P 2) * y') := by
  have hq1_def : tangentQuadForm P 1 = ∑ i : Fin 3, ∑ j : Fin 3,
      (tanVecOne P i * tanVecTwo P j + tanVecTwo P i * tanVecOne P j) *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j P) := by
    rw [tangentQuadForm_def]; rfl
  have hq2_def : tangentQuadForm P 2 = ∑ i : Fin 3, ∑ j : Fin 3,
      tanVecTwo P i * tanVecTwo P j *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j P) := by
    rw [tangentQuadForm_def]; rfl
  rw [hq1_def, hq2_def]
  simp only [map_sum, map_mul, map_add, hc'', hc', mul_add, Finset.mul_sum, Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma sum_third_deriv_eq_tangentCubicForm {P : MvPolynomial (Fin 3) ℝ}
    {x c' : Fin 3 → ℝ} {y' : ℝ}
    (hc' : c' = (1 / MvPolynomial.eval x (MvPolynomial.pderiv 2 P)) •
      ((fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
        y' • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)))) :
    (∑ i : Fin 3, ∑ j : Fin 3, c' i * c' j * ∑ m : Fin 3, c' m *
        MvPolynomial.eval x
          (MvPolynomial.pderiv m (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)))) =
      (1 / MvPolynomial.eval x (MvPolynomial.pderiv 2 P) ^ 3) *
        (MvPolynomial.eval x (tangentCubicForm P 0) +
          MvPolynomial.eval x (tangentCubicForm P 1) * y' +
          MvPolynomial.eval x (tangentCubicForm P 2) * y' ^ 2 +
          MvPolynomial.eval x (tangentCubicForm P 3) * y' ^ 3) := by
  have hc3 := eval_tangentCubicForm x P 1 y'
  simp only [one_pow, mul_one] at hc3
  rw [hc3]
  simp only [dirDeriv_def, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
    zero_add, map_mul, MvPolynomial.eval_C]
  rw [hc']
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  have hpm : MvPolynomial.pderiv m (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
      MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv m P)) := by
    rw [MvPolynomial.pderiv_comm m i, MvPolynomial.pderiv_comm m j]
  rw [hpm]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma ode_second_deriv_vanish {P : MvPolynomial (Fin 3) ℝ}
    {u₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hφP : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0)
    (hrem : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 0) = 0 ∧
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 1) = 0)
    {tmin tmax : ℝ} {α : ℝ → ℝ} (k : Fin 2) {g : (ℝ × ℝ) → ℝ}
    (hbox_sub : ∀ s ∈ Ioo tmin tmax,
      ![s, α s] ∈ Metric.ball u₀ r ∧
      fderiv ℝ (fderiv ℝ φ) ![s, α s] ![0, 1] ![0, 1] ≠ 0 ∧
      0 < (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![0, 1]) ^ 2 -
        (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![1, 0]) *
          (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![0, 1] ![0, 1]) ∧
      ContDiffAt ℝ 1 g (s, α s) ∧
      g (s, α s) = if k = 0 then
        (-(fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![0, 1]) +
          Real.sqrt ((fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![0, 1]) ^ 2 -
            (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![1, 0]) *
              (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![0, 1] ![0, 1]))) /
          (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![0, 1] ![0, 1])
      else
        (-(fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![0, 1]) -
          Real.sqrt ((fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![0, 1]) ^ 2 -
            (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![1, 0] ![1, 0]) *
              (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![0, 1] ![0, 1]))) /
          (fderiv ℝ (fderiv ℝ φ) ![s, α s] ![0, 1] ![0, 1]))
    (hα_d_all : ∀ s ∈ Ioo tmin tmax, HasDerivAt α (g (s, α s)) s) :
    ∀ t ∈ Ioo tmin tmax,
      HasDerivAt α (g (t, α t)) t ∧
      HasDerivAt (fun s ↦ g (s, α s)) 0 t ∧
      HasDerivAt (fun s ↦ φ ![s, α s])
        (fderiv ℝ φ ![t, α t] ![1, 0] + g (t, α t) * fderiv ℝ φ ![t, α t] ![0, 1]) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ φ ![s, α s] ![1, 0] +
        g (s, α s) * fderiv ℝ φ ![s, α s] ![0, 1]) 0 t := by
  let φ_x (u : Fin 2 → ℝ) := fderiv ℝ φ u ![1, 0]
  let φ_y (u : Fin 2 → ℝ) := fderiv ℝ φ u ![0, 1]
  let φ_xx (u : Fin 2 → ℝ) := fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![1, 0]
  let φ_xy (u : Fin 2 → ℝ) := fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]
  let φ_yy (u : Fin 2 → ℝ) := fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1]
  let Δφ (u : Fin 2 → ℝ) := φ_xy u ^ 2 - φ_xx u * φ_yy u
  let lam₁ (u : Fin 2 → ℝ) := (-φ_xy u + Real.sqrt (Δφ u)) / φ_yy u
  let lam₂ (u : Fin 2 → ℝ) := (-φ_xy u - Real.sqrt (Δφ u)) / φ_yy u
  have hfq := implicit_graph_fderiv_and_quad_formulas hr hφ_cd hφP hφp2
  intro t ht
  obtain ⟨hu_ball, hyy_ne, hΔ_pos, hg_cd, hgt_eq⟩ := hbox_sub t ht
  let y' : ℝ → ℝ := fun s ↦ g (s, α s)
  let z : ℝ → ℝ := fun s ↦ φ ![s, α s]
  let z' : ℝ → ℝ := fun s ↦ φ_x ![s, α s] + y' s * φ_y ![s, α s]
  have hα_d : HasDerivAt α (y' t) t := hα_d_all t ht
  have hy'_diff : DifferentiableAt ℝ y' t :=
    (hg_cd.differentiableAt (by simp)).comp t (differentiableAt_id.prodMk hα_d.differentiableAt)
  let α'' : ℝ := deriv y' t
  have hy'_d : HasDerivAt y' α'' t := hy'_diff.hasDerivAt
  have hγ_d : HasDerivAt (fun s : ℝ ↦ (![s, α s] : Fin 2 → ℝ)) ![1, y' t] t :=
    hasDerivAt_fin2 (hasDerivAt_id t) hα_d
  have hcd4 := (hφ_cd ![t, α t] hu_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hu_ball)
  have hvec : ![1, y' t] = (1 : ℝ) • ![1, 0] + y' t • ![0, 1] := by ext j; fin_cases j <;> simp
  have hz_d : HasDerivAt z (z' t) t := by
    have hcomp := (hcd4.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ_d
    refine hcomp.congr_deriv ?_
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul]
  have hsymm : fderiv ℝ (fderiv ℝ φ) ![t, α t] ![0, 1] ![1, 0] = φ_xy ![t, α t] :=
    (hcd4.isSymmSndFDerivAt (by norm_num)).eq ![0, 1] ![1, 0]
  have hfd3 := hcd4.fderiv_right (m := 3) (by norm_num)
  have hfd_d := ((hfd3.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t hγ_d
  have hφx_d : HasDerivAt (fun s ↦ φ_x ![s, α s]) (φ_xx ![t, α t] + y' t * φ_xy ![t, α t]) t := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ![1, 0]).hasFDerivAt.comp_hasDerivAt t hfd_d
    refine h1.congr_deriv ?_
    change fderiv ℝ (fderiv ℝ φ) ![t, α t] ![1, y' t] ![1, 0] = _
    rw [hvec, map_add, map_smul, map_smul, one_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hsymm]
  have hφy_d : HasDerivAt (fun s ↦ φ_y ![s, α s]) (φ_xy ![t, α t] + y' t * φ_yy ![t, α t]) t := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ![0, 1]).hasFDerivAt.comp_hasDerivAt t hfd_d
    refine h1.congr_deriv ?_
    change fderiv ℝ (fderiv ℝ φ) ![t, α t] ![1, y' t] ![0, 1] = _
    rw [hvec, map_add, map_smul, map_smul, one_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rfl
  have hquad_y' (s : ℝ) (hs : s ∈ Ioo tmin tmax) :
      φ_xx ![s, α s] + 2 * φ_xy ![s, α s] * y' s + φ_yy ![s, α s] * y' s ^ 2 = 0 := by
    obtain ⟨_, hs_yy, hs_Δ, _, hys⟩ := hbox_sub s hs
    have hs_yy' : φ_yy ![s, α s] ≠ 0 := hs_yy
    have hsq : Real.sqrt (Δφ ![s, α s]) ^ 2 =
        φ_xy ![s, α s] ^ 2 - φ_xx ![s, α s] * φ_yy ![s, α s] := Real.sq_sqrt hs_Δ.le
    change y' s = if k = 0 then lam₁ ![s, α s] else lam₂ ![s, α s] at hys
    rw [hys]
    split_ifs <;> dsimp [lam₁, lam₂] <;>
      (field_simp [hs_yy']; ring_nf; rw [hsq]; ring)
  have hz'_d : HasDerivAt z' (α'' * φ_y ![t, α t]) t := by
    refine (hφx_d.add (hy'_d.mul hφy_d)).congr_deriv ?_
    have hqt := hquad_y' t ht
    linear_combination hqt
  let c (s : ℝ) : Fin 3 → ℝ := ![s, α s, z s]
  let c' (s : ℝ) : Fin 3 → ℝ := ![1, y' s, z' s]
  let c'' : Fin 3 → ℝ := ![0, α'', α'' * φ_y ![t, α t]]
  have hc_ev : ∀ᶠ s in 𝓝 t, HasDerivAt c (c' s) s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    obtain ⟨hs_u, _, _, _, _⟩ := hbox_sub s hs
    have hα_s := hα_d_all s hs
    have hφ_s := (hφ_cd ![s, α s] hs_u).contDiffAt (Metric.isOpen_ball.mem_nhds hs_u)
    have hγ_s := hasDerivAt_fin2 (hasDerivAt_id s) hα_s
    have hz_s : HasDerivAt z (z' s) s := by
      have hcomp := (hφ_s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hγ_s
      refine hcomp.congr_deriv ?_
      have hvecs : ![1, y' s] = (1 : ℝ) • ![1, 0] + y' s • ![0, 1] := by ext j; fin_cases j <;> simp
      rw [hvecs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul]
    exact hasDerivAt_fin3 (hasDerivAt_id s) hα_s hz_s
  have hc'i_d (i : Fin 3) : HasDerivAt (fun s ↦ c' s i) (c'' i) t := by
    fin_cases i
    · simpa [c', c''] using hasDerivAt_const t (1 : ℝ)
    · simpa [c', c''] using hy'_d
    · simpa [c', c''] using hz'_d
  have hpeval_d (i j : Fin 3) : HasDerivAt
      (fun s ↦ MvPolynomial.eval (c s) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)))
      (∑ m : Fin 3, c' t m * MvPolynomial.eval (c t)
        (MvPolynomial.pderiv m (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)))) t := by
    refine ((MvPolynomial.hasFDerivAt_eval _ (c t)).comp_hasDerivAt t
      hc_ev.self_of_nhds).congr_deriv ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  let H2 (s : ℝ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
    c' s i * c' s j * MvPolynomial.eval (c s) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))
  have hH2_ev : H2 =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    obtain ⟨hs_u, _, _, _, _⟩ := hbox_sub s hs
    have hfq_s := hfq ![s, α s] hs_u
    have hg2_s : MvPolynomial.eval (c s) (MvPolynomial.pderiv 2 P) ≠ 0 := hφp2 ![s, α s] hs_u
    let g2s := MvPolynomial.eval (c s) (MvPolynomial.pderiv 2 P)
    have hc_vec : c' s = (1 / g2s) •
        ((fun i ↦ MvPolynomial.eval (c s) (tanVecOne P i)) +
          y' s • (fun i ↦ MvPolynomial.eval (c s) (tanVecTwo P i))) := by
      have hf1 := hfq_s.1.1; have hf2 := hfq_s.1.2
      refine fin3_ext ?_ ?_ ?_ <;>
        (dsimp only [c', z', g2s, Pi.smul_apply, Pi.add_apply, smul_eq_mul];
          rw [tanVecOne_def, tanVecTwo_def])
      · change 1 = 1 / g2s * (g2s + y' s * MvPolynomial.eval (c s) 0)
        rw [map_zero, mul_zero, add_zero, one_div_mul_cancel hg2_s]
      · change y' s = 1 / g2s * (MvPolynomial.eval (c s) 0 + y' s * g2s)
        rw [map_zero, zero_add, mul_left_comm, one_div_mul_cancel hg2_s, mul_one]
      · change φ_x ![s, α s] + y' s * φ_y ![s, α s] =
          1 / g2s * (MvPolynomial.eval (c s) (-MvPolynomial.pderiv 0 P) +
            y' s * MvPolynomial.eval (c s) (-MvPolynomial.pderiv 1 P))
        change φ_x ![s, α s] = -MvPolynomial.eval (c s) (MvPolynomial.pderiv 0 P) / g2s at hf1
        change φ_y ![s, α s] = -MvPolynomial.eval (c s) (MvPolynomial.pderiv 1 P) / g2s at hf2
        rw [map_neg, map_neg, hf1, hf2]; ring
    dsimp only [H2]
    rw [sum_hessian_eq_tangentQuadForm hc_vec]
    have hq0 := hfq_s.2.1; have hq1 := hfq_s.2.2.1; have hq2 := hfq_s.2.2.2.1
    change MvPolynomial.eval (c s) (tangentQuadForm P 0) = -g2s ^ 3 * φ_xx ![s, α s] at hq0
    change MvPolynomial.eval (c s) (tangentQuadForm P 1) = -2 * g2s ^ 3 * φ_xy ![s, α s] at hq1
    change MvPolynomial.eval (c s) (tangentQuadForm P 2) = -g2s ^ 3 * φ_yy ![s, α s] at hq2
    rw [hq0, hq1, hq2]
    have hqt := hquad_y' s hs
    calc (1 / g2s ^ 2) * (-g2s ^ 3 * φ_xx ![s, α s] + -2 * g2s ^ 3 * φ_xy ![s, α s] * y' s +
          -g2s ^ 3 * φ_yy ![s, α s] * y' s ^ 2)
        = -g2s * (φ_xx ![s, α s] + 2 * φ_xy ![s, α s] * y' s +
            φ_yy ![s, α s] * y' s ^ 2) := by field_simp [hg2_s]; ring
      _ = 0 := by rw [hqt, mul_zero]
  have hterm (i j : Fin 3) : HasDerivAt
      (fun s ↦ c' s i * c' s j *
        MvPolynomial.eval (c s) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)))
      ((c'' i * c' t j + c' t i * c'' j) *
          MvPolynomial.eval (c t) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) +
        c' t i * c' t j * ∑ m : Fin 3, c' t m *
          MvPolynomial.eval (c t) (MvPolynomial.pderiv m
            (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)))) t :=
    ((hc'i_d i).mul (hc'i_d j)).mul (hpeval_d i j)
  have hH2_d : HasDerivAt H2
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((c'' i * c' t j + c' t i * c'' j) *
            MvPolynomial.eval (c t) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) +
          c' t i * c' t j * ∑ m : Fin 3, c' t m *
            MvPolynomial.eval (c t) (MvPolynomial.pderiv m
              (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  have hH2_zero : (∑ i : Fin 3, ∑ j : Fin 3,
      ((c'' i * c' t j + c' t i * c'' j) *
          MvPolynomial.eval (c t) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) +
        c' t i * c' t j * ∑ m : Fin 3, c' t m *
          MvPolynomial.eval (c t)
            (MvPolynomial.pderiv m (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))))) = 0 :=
    (HasDerivAt.deriv hH2_d).symm.trans (by rw [hH2_ev.deriv_eq, deriv_const])
  have hfq_t := hfq ![t, α t] hu_ball
  have hg2_t : MvPolynomial.eval (c t) (MvPolynomial.pderiv 2 P) ≠ 0 := hφp2 ![t, α t] hu_ball
  let g2t := MvPolynomial.eval (c t) (MvPolynomial.pderiv 2 P)
  have hc'_vec : c' t = (1 / g2t) •
      ((fun i ↦ MvPolynomial.eval (c t) (tanVecOne P i)) +
        y' t • (fun i ↦ MvPolynomial.eval (c t) (tanVecTwo P i))) := by
    have hf1 := hfq_t.1.1; have hf2 := hfq_t.1.2
    refine fin3_ext ?_ ?_ ?_ <;>
      (dsimp only [c', z', g2t, Pi.smul_apply, Pi.add_apply, smul_eq_mul];
        rw [tanVecOne_def, tanVecTwo_def])
    · change 1 = 1 / g2t * (g2t + y' t * MvPolynomial.eval (c t) 0)
      rw [map_zero, mul_zero, add_zero, one_div_mul_cancel hg2_t]
    · change y' t = 1 / g2t * (MvPolynomial.eval (c t) 0 + y' t * g2t)
      rw [map_zero, zero_add, mul_left_comm, one_div_mul_cancel hg2_t, mul_one]
    · change φ_x ![t, α t] + y' t * φ_y ![t, α t] =
        1 / g2t * (MvPolynomial.eval (c t) (-MvPolynomial.pderiv 0 P) +
          y' t * MvPolynomial.eval (c t) (-MvPolynomial.pderiv 1 P))
      change φ_x ![t, α t] = -MvPolynomial.eval (c t) (MvPolynomial.pderiv 0 P) / g2t at hf1
      change φ_y ![t, α t] = -MvPolynomial.eval (c t) (MvPolynomial.pderiv 1 P) / g2t at hf2
      rw [map_neg, map_neg, hf1, hf2]; ring
  have hc''_vec : c'' = (α'' / g2t) • (fun i ↦ MvPolynomial.eval (c t) (tanVecTwo P i)) := by
    have hf2 := hfq_t.1.2
    refine fin3_ext ?_ ?_ ?_ <;>
      (dsimp only [c'', g2t, Pi.smul_apply, smul_eq_mul]; rw [tanVecTwo_def])
    · change 0 = α'' / g2t * MvPolynomial.eval (c t) 0
      rw [map_zero, mul_zero]
    · change α'' = α'' / g2t * g2t
      exact (div_mul_cancel₀ _ hg2_t).symm
    · change α'' * φ_y ![t, α t] = α'' / g2t * MvPolynomial.eval (c t) (-MvPolynomial.pderiv 1 P)
      change φ_y ![t, α t] = -MvPolynomial.eval (c t) (MvPolynomial.pderiv 1 P) / g2t at hf2
      rw [map_neg, hf2]; ring
  have hterm1 := sum_mixed_hessian_eq_tangentQuadForm hc'_vec hc''_vec
  have hterm2 := sum_third_deriv_eq_tangentCubicForm hc'_vec
  have hcubic_zero : MvPolynomial.eval (c t) (tangentCubicForm P 0) +
      MvPolynomial.eval (c t) (tangentCubicForm P 1) * y' t +
      MvPolynomial.eval (c t) (tangentCubicForm P 2) * y' t ^ 2 +
      MvPolynomial.eval (c t) (tangentCubicForm P 3) * y' t ^ 3 = 0 := by
    have hq012 : MvPolynomial.eval (c t) (tangentQuadForm P 0) +
        MvPolynomial.eval (c t) (tangentQuadForm P 1) * y' t +
        MvPolynomial.eval (c t) (tangentQuadForm P 2) * y' t ^ 2 = 0 := by
      have hq0 := hfq_t.2.1; have hq1 := hfq_t.2.2.1; have hq2 := hfq_t.2.2.2.1
      change MvPolynomial.eval (c t) (tangentQuadForm P 0) = -g2t ^ 3 * φ_xx ![t, α t] at hq0
      change MvPolynomial.eval (c t) (tangentQuadForm P 1) = -2 * g2t ^ 3 * φ_xy ![t, α t] at hq1
      change MvPolynomial.eval (c t) (tangentQuadForm P 2) = -g2t ^ 3 * φ_yy ![t, α t] at hq2
      rw [hq0, hq1, hq2]
      have hqt := hquad_y' t ht
      linear_combination -g2t ^ 3 * hqt
    have hq2_ne : MvPolynomial.eval (c t) (tangentQuadForm P 2) ≠ 0 := by
      have hq2 := hfq_t.2.2.2.1
      change MvPolynomial.eval (c t) (tangentQuadForm P 2) = -g2t ^ 3 * φ_yy ![t, α t] at hq2
      rw [hq2]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hg2_t)) hyy_ne
    have hrem_t := hrem ![t, α t] hu_ball
    have he0 := hrem_t.1; have he1 := hrem_t.2
    rw [quadDivCubicRem_zero] at he0; rw [quadDivCubicRem_one] at he1
    simp only [map_add, map_sub, map_mul, map_pow] at he0 he1
    exact quadratic_cubic_root_identity _ _ _ _ _ _ _ (y' t) hq012 he0 he1 hq2_ne
  simp_rw [Finset.sum_add_distrib] at hH2_zero
  rw [hterm1, hterm2, hcubic_zero, mul_zero, add_zero] at hH2_zero
  have hlin_ne : MvPolynomial.eval (c t) (tangentQuadForm P 1) +
      2 * MvPolynomial.eval (c t) (tangentQuadForm P 2) * y' t ≠ 0 := by
    have hq1 := hfq_t.2.2.1; have hq2 := hfq_t.2.2.2.1
    change MvPolynomial.eval (c t) (tangentQuadForm P 1) = -2 * g2t ^ 3 * φ_xy ![t, α t] at hq1
    change MvPolynomial.eval (c t) (tangentQuadForm P 2) = -g2t ^ 3 * φ_yy ![t, α t] at hq2
    rw [hq1, hq2]
    change y' t = if k = 0 then lam₁ ![t, α t] else lam₂ ![t, α t] at hgt_eq
    rw [hgt_eq]
    have hsqrt_ne : Real.sqrt (Δφ ![t, α t]) ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
    have hyy_ne' : φ_yy ![t, α t] ≠ 0 := hyy_ne
    split_ifs
    · have heq : -2 * g2t ^ 3 * φ_xy ![t, α t] +
          2 * (-g2t ^ 3 * φ_yy ![t, α t]) * lam₁ ![t, α t] =
          -2 * g2t ^ 3 * Real.sqrt (Δφ ![t, α t]) := by
        dsimp [lam₁]; field_simp [hyy_ne']; ring
      rw [heq]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hg2_t)) hsqrt_ne
    · have heq : -2 * g2t ^ 3 * φ_xy ![t, α t] +
          2 * (-g2t ^ 3 * φ_yy ![t, α t]) * lam₂ ![t, α t] =
          2 * g2t ^ 3 * Real.sqrt (Δφ ![t, α t]) := by
        dsimp [lam₂]; field_simp [hyy_ne']; ring
      rw [heq]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hg2_t)) hsqrt_ne
  have hα''0 : α'' = 0 := by
    rcases mul_eq_zero.mp hH2_zero with h | h
    · exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hg2_t)
    · exact absurd h hlin_ne
  have hy'_zero : HasDerivAt y' 0 t := hα''0 ▸ hy'_d
  have hz'_zero : HasDerivAt z' 0 t := by
    have := hz'_d; rw [hα''0, zero_mul] at this; exact this
  exact ⟨hα_d, hy'_zero, hz_d, hz'_zero⟩

private lemma asymptotic_ode_single_family {P : MvPolynomial (Fin 3) ℝ}
    {u₀ u₁ : Fin 2 → ℝ} {r ρ ε : ℝ} {aval r₀val Lval Kval : ℝ≥0}
    (hr : 0 < r) (hε : 0 < ε) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hφP : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0)
    (hrem : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 0) = 0 ∧
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 1) = 0)
    (hbox_sub : ∀ t ∈ Icc (u₁ 0 - ε) (u₁ 0 + ε), ∀ y ∈ closedBall (u₁ 1) aval,
      (t, y) ∈ Metric.ball (u₁ 0, u₁ 1) ρ)
    (k : Fin 2) (g : (ℝ × ℝ) → ℝ)
    (hρ_ball : ∀ p ∈ Metric.ball (u₁ 0, u₁ 1) ρ,
      ![p.1, p.2] ∈ Metric.ball u₀ r ∧
      fderiv ℝ (fderiv ℝ φ) ![p.1, p.2] ![0, 1] ![0, 1] ≠ 0 ∧
      0 < (fderiv ℝ (fderiv ℝ φ) ![p.1, p.2] ![1, 0] ![0, 1]) ^ 2 -
        (fderiv ℝ (fderiv ℝ φ) ![p.1, p.2] ![1, 0] ![1, 0]) *
          (fderiv ℝ (fderiv ℝ φ) ![p.1, p.2] ![0, 1] ![0, 1]) ∧
      ContDiffAt ℝ 1 g p)
    (hpl_k : IsPicardLindelof (fun t y ↦ g (t, y)) (tmin := u₁ 0 - ε) (tmax := u₁ 0 + ε)
      ⟨u₁ 0, by simp [hε.le]⟩ (u₁ 1) aval r₀val Lval Kval)
    (hg_eq : ∀ u ∈ Metric.ball u₀ r,
      fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1] ≠ 0 →
      0 < (fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]) ^ 2 -
        (fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![1, 0]) *
          (fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1]) →
      g (u 0, u 1) = if k = 0 then
        (-(fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]) +
          Real.sqrt ((fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]) ^ 2 -
            (fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![1, 0]) *
              (fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1]))) /
          (fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1])
      else
        (-(fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]) -
          Real.sqrt ((fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]) ^ 2 -
            (fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![1, 0]) *
              (fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1]))) /
          (fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1])) :
    ∀ v ∈ closedBall (u₁ 1) r₀val,
      (∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε),
        (t, v + (t - u₁ 0) * g (u₁ 0, v)) ∈ Metric.ball (u₁ 0, u₁ 1) ρ ∧
        ![t, v + (t - u₁ 0) * g (u₁ 0, v)] ∈ Metric.ball u₀ r ∧
        φ ![t, v + (t - u₁ 0) * g (u₁ 0, v)] =
          φ ![u₁ 0, v] + (t - u₁ 0) * (fderiv ℝ φ ![u₁ 0, v] ![1, 0] +
            g (u₁ 0, v) * fderiv ℝ φ ![u₁ 0, v] ![0, 1])) ∧
      (∀ t : ℝ, MvPolynomial.eval
        ![t, v + (t - u₁ 0) * g (u₁ 0, v),
          φ ![u₁ 0, v] + (t - u₁ 0) * (fderiv ℝ φ ![u₁ 0, v] ![1, 0] +
            g (u₁ 0, v) * fderiv ℝ φ ![u₁ 0, v] ![0, 1])] P = 0) := by
  let φ_x (u : Fin 2 → ℝ) := fderiv ℝ φ u ![1, 0]
  let φ_y (u : Fin 2 → ℝ) := fderiv ℝ φ u ![0, 1]
  intro v hv
  obtain ⟨α₀, hα₀⟩ := ODE.FunSpace.exists_isFixedPt_next hpl_k hv
  let α : ℝ → ℝ := α₀.compProj
  have hα_init : α (u₁ 0) = v := by
    have ht₀ : u₁ 0 ∈ Icc (u₁ 0 - ε) (u₁ 0 + ε) := ⟨by linarith [hε.le], by linarith [hε.le]⟩
    change α₀.compProj (u₁ 0) = v
    rw [ODE.FunSpace.compProj_of_mem ht₀, ← hα₀, ODE.FunSpace.next_apply₀]
  have hα_mem (t : ℝ) : α t ∈ closedBall (u₁ 1) aval :=
    α₀.compProj_mem_closedBall hpl_k.mul_max_le
  have hα_deriv (t : ℝ) (ht : t ∈ Icc (u₁ 0 - ε) (u₁ 0 + ε)) :
      HasDerivWithinAt α (g (t, α t)) (Icc (u₁ 0 - ε) (u₁ 0 + ε)) t := by
    have ht₀ : u₁ 0 ∈ Icc (u₁ 0 - ε) (u₁ 0 + ε) := ⟨by linarith [hε.le], by linarith [hε.le]⟩
    have hpic := ODE.hasDerivWithinAt_picard_Icc ht₀ hpl_k.continuousOn_uncurry
      α₀.continuous_compProj.continuousOn (fun _ _ ↦ hα_mem _) v ht
    refine hpic.congr_of_mem (fun t' ht' ↦ ?_) ht
    change α₀.compProj t' = _
    rw [ODE.FunSpace.compProj_of_mem ht']
    nth_rw 1 [← hα₀]
    rw [ODE.FunSpace.next_apply]
  have hderiv_const : ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε),
      HasDerivAt α (g (t, α t)) t ∧
      HasDerivAt (fun s ↦ g (s, α s)) 0 t ∧
      HasDerivAt (fun s ↦ φ ![s, α s])
        (φ_x ![t, α t] + g (t, α t) * φ_y ![t, α t]) t ∧
      HasDerivAt (fun s ↦ φ_x ![s, α s] + g (s, α s) * φ_y ![s, α s]) 0 t := by
    refine ode_second_deriv_vanish hr hφ_cd hφP hφp2 hrem k (fun s hs ↦ ?_) fun s hs ↦
      (hα_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hty := hbox_sub s (Ioo_subset_Icc_self hs) (α s) (hα_mem s)
    have hb := hρ_ball _ hty
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hg_eq ![s, α s] hb.1 hb.2.1 hb.2.2.1⟩
  let y' : ℝ → ℝ := fun t ↦ g (t, α t)
  let z : ℝ → ℝ := fun t ↦ φ ![t, α t]
  let z' : ℝ → ℝ := fun t ↦ φ_x ![t, α t] + y' t * φ_y ![t, α t]
  have hy'_const : ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε), y' t = y' (u₁ 0) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hderiv_const s hs).2.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hderiv_const s hs).2.1.deriv) ht ⟨by linarith [hε], by linarith [hε]⟩
  have hz'_const : ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε), z' t = z' (u₁ 0) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hderiv_const s hs).2.2.2.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hderiv_const s hs).2.2.2.deriv) ht ⟨by linarith [hε], by linarith [hε]⟩
  have hα_lin : ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε), α t = v + (t - u₁ 0) * y' (u₁ 0) := by
    intro t ht
    have hdiff : ∀ s ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε),
        HasDerivAt (fun w ↦ α w - (w - u₁ 0) * y' (u₁ 0)) 0 s := fun s hs ↦ by
      have hid : HasDerivAt (fun w : ℝ ↦ w - u₁ 0) 1 s := (hasDerivAt_id s).sub_const (u₁ 0)
      refine ((hderiv_const s hs).1.sub (hid.mul_const (y' (u₁ 0)))).congr_deriv ?_
      change g (s, α s) - 1 * y' (u₁ 0) = 0
      rw [show g (s, α s) = y' s from rfl, hy'_const s hs]; ring
    have heq : (fun w ↦ α w - (w - u₁ 0) * y' (u₁ 0)) t =
        (fun w ↦ α w - (w - u₁ 0) * y' (u₁ 0)) (u₁ 0) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hdiff s hs).deriv) ht ⟨by linarith [hε], by linarith [hε]⟩
    dsimp only at heq; rw [hα_init] at heq; linarith
  have hz_lin : ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε), z t = z (u₁ 0) + (t - u₁ 0) * z' (u₁ 0) := by
    intro t ht
    have hdiff : ∀ s ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε),
        HasDerivAt (fun w ↦ z w - (w - u₁ 0) * z' (u₁ 0)) 0 s := fun s hs ↦ by
      have hid : HasDerivAt (fun w : ℝ ↦ w - u₁ 0) 1 s := (hasDerivAt_id s).sub_const (u₁ 0)
      refine ((hderiv_const s hs).2.2.1.sub (hid.mul_const (z' (u₁ 0)))).congr_deriv ?_
      change (φ_x ![s, α s] + g (s, α s) * φ_y ![s, α s]) - 1 * z' (u₁ 0) = 0
      rw [show φ_x ![s, α s] + g (s, α s) * φ_y ![s, α s] = z' s from rfl, hz'_const s hs]; ring
    have heq : (fun w ↦ z w - (w - u₁ 0) * z' (u₁ 0)) t =
        (fun w ↦ z w - (w - u₁ 0) * z' (u₁ 0)) (u₁ 0) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hdiff s hs).deriv) ht ⟨by linarith [hε], by linarith [hε]⟩
    dsimp only at heq; linarith
  have hy'_init : y' (u₁ 0) = g (u₁ 0, v) := by simp [y', hα_init]
  have hz'_init : z' (u₁ 0) = φ_x ![u₁ 0, v] + g (u₁ 0, v) * φ_y ![u₁ 0, v] := by
    simp [z', hα_init, hy'_init]
  have hz_init : z (u₁ 0) = φ ![u₁ 0, v] := by simp [z, hα_init]
  have hgraph_seg : ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε),
      (t, v + (t - u₁ 0) * g (u₁ 0, v)) ∈ Metric.ball (u₁ 0, u₁ 1) ρ ∧
      ![t, v + (t - u₁ 0) * g (u₁ 0, v)] ∈ Metric.ball u₀ r ∧
      φ ![t, v + (t - u₁ 0) * g (u₁ 0, v)] =
        φ ![u₁ 0, v] + (t - u₁ 0) * (φ_x ![u₁ 0, v] + g (u₁ 0, v) * φ_y ![u₁ 0, v]) := by
    intro t ht
    have hα_eq : α t = v + (t - u₁ 0) * g (u₁ 0, v) := by rw [hα_lin t ht, hy'_init]
    have hty_ball := hα_eq ▸ hbox_sub t (Ioo_subset_Icc_self ht) (α t) (hα_mem t)
    have hu_ball : ![t, v + (t - u₁ 0) * g (u₁ 0, v)] ∈ Metric.ball u₀ r :=
      (hρ_ball _ hty_ball).1
    have hz_eq : φ ![t, v + (t - u₁ 0) * g (u₁ 0, v)] =
        φ ![u₁ 0, v] + (t - u₁ 0) * (φ_x ![u₁ 0, v] + g (u₁ 0, v) * φ_y ![u₁ 0, v]) := by
      simpa [z, hα_eq, hz_init, hz'_init] using hz_lin t ht
    exact ⟨hty_ball, hu_ball, hz_eq⟩
  refine ⟨hgraph_seg, ?_⟩
  let p_v : Fin 3 → ℝ := ![u₁ 0, v, φ ![u₁ 0, v]]
  let d_v : Fin 3 → ℝ := ![1, g (u₁ 0, v), φ_x ![u₁ 0, v] + g (u₁ 0, v) * φ_y ![u₁ 0, v]]
  have hpoly : lineEvalPoly p_v d_v P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine ((Set.Ioo_infinite (by linarith : (-ε : ℝ) < ε)).mono fun s hs ↦ ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_lineEvalPoly]
    let t := u₁ 0 + s
    have ht : t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨_, hu_ball, hz_eq⟩ := hgraph_seg t ht
    let u_s : Fin 2 → ℝ := ![t, v + (t - u₁ 0) * g (u₁ 0, v)]
    have hu_mem : u_s ∈ Metric.ball u₀ r := hu_ball
    have hpt : (fun i ↦ p_v i + s * d_v i) = ![u_s 0, u_s 1, φ u_s] := by
      ext i
      fin_cases i <;> dsimp only [p_v, d_v, u_s, t]
      · simp
      · simp
      · rw [hz_eq]; simp [t]
    rw [hpt]
    exact hφP u_s hu_mem
  intro t
  have hev := congrArg (Polynomial.eval (t - u₁ 0)) hpoly
  rw [eval_lineEvalPoly, Polynomial.eval_zero] at hev
  have hpt' : (fun i ↦ p_v i + (t - u₁ 0) * d_v i) =
      ![t, v + (t - u₁ 0) * g (u₁ 0, v),
        φ ![u₁ 0, v] + (t - u₁ 0) * (φ_x ![u₁ 0, v] + g (u₁ 0, v) * φ_y ![u₁ 0, v])] := by
    ext i
    fin_cases i <;> dsimp only [p_v, d_v]
    · change u₁ 0 + (t - u₁ 0) * 1 = t; ring
    · rfl
    · rfl
  rwa [hpt'] at hev

private lemma asymptotic_ode_line_family {P : MvPolynomial (Fin 3) ℝ}
    {u₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hφP : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0)
    (hrem : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 0) = 0 ∧
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 1) = 0)
    {u₁ : Fin 2 → ℝ} (hu₁ : u₁ ∈ Metric.ball u₀ r)
    (hyy₁ : fderiv ℝ (fderiv ℝ φ) u₁ ![0, 1] ![0, 1] ≠ 0)
    (hdisc₁ : 0 < MvPolynomial.eval ![u₁ 0, u₁ 1, φ u₁] (twoLineDiscriminant P)) :
    ∃ (ε r₀ : ℝ), 0 < ε ∧ 0 < r₀ ∧
      (∀ t ∈ Icc (u₁ 0 - ε) (u₁ 0 + ε), ∀ y ∈ closedBall (u₁ 1) r₀,
        ![t, y] ∈ Metric.ball u₀ r ∧ asympYY φ ![t, y] ≠ 0 ∧ 0 < asympDisc φ ![t, y]) ∧
      ContinuousOn (fun y ↦ asympLam1 φ ![u₁ 0, y]) (Icc (u₁ 1 - r₀) (u₁ 1 + r₀)) ∧
      ContDiffAt ℝ 1 (fun y ↦ asympLam2 φ ![u₁ 0, y]) (u₁ 1) ∧
      ContDiffAt ℝ 1 (fun y ↦ asympX φ ![u₁ 0, y] +
        asympLam2 φ ![u₁ 0, y] * asympY φ ![u₁ 0, y]) (u₁ 1) ∧
      (∀ v ∈ closedBall (u₁ 1) r₀, ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε),
        (t, v + (t - u₁ 0) * asympLam1 φ ![u₁ 0, v]) ∈ Metric.ball (u₁ 0, u₁ 1) (2 * r₀) ∧
        ![t, v + (t - u₁ 0) * asympLam1 φ ![u₁ 0, v]] ∈ Metric.ball u₀ r ∧
        φ ![t, v + (t - u₁ 0) * asympLam1 φ ![u₁ 0, v]] =
          φ ![u₁ 0, v] + (t - u₁ 0) * (asympX φ ![u₁ 0, v] +
            asympLam1 φ ![u₁ 0, v] * asympY φ ![u₁ 0, v])) ∧
      (∀ v ∈ closedBall (u₁ 1) r₀, ∀ t ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε),
        ![t, v + (t - u₁ 0) * asympLam2 φ ![u₁ 0, v]] ∈ Metric.ball u₀ r ∧
        φ ![t, v + (t - u₁ 0) * asympLam2 φ ![u₁ 0, v]] =
          φ ![u₁ 0, v] + (t - u₁ 0) * (asympX φ ![u₁ 0, v] +
            asympLam2 φ ![u₁ 0, v] * asympY φ ![u₁ 0, v])) ∧
      (∀ v ∈ closedBall (u₁ 1) r₀, ∀ t : ℝ,
        MvPolynomial.eval
          ![t, v + (t - u₁ 0) * asympLam1 φ ![u₁ 0, v],
            φ ![u₁ 0, v] + (t - u₁ 0) * (asympX φ ![u₁ 0, v] +
              asympLam1 φ ![u₁ 0, v] * asympY φ ![u₁ 0, v])] P = 0) ∧
      (∀ v ∈ closedBall (u₁ 1) r₀, ∀ t : ℝ,
        MvPolynomial.eval
          ![t, v + (t - u₁ 0) * asympLam2 φ ![u₁ 0, v],
            φ ![u₁ 0, v] + (t - u₁ 0) * (asympX φ ![u₁ 0, v] +
              asympLam2 φ ![u₁ 0, v] * asympY φ ![u₁ 0, v])] P = 0) := by
  let φ_x := asympX φ
  let φ_y := asympY φ
  let φ_xx := asympXX φ
  let φ_xy := asympXY φ
  let φ_yy := asympYY φ
  let Δφ := asympDisc φ
  let lam₁ := asympLam1 φ
  let lam₂ := asympLam2 φ
  have hfq := implicit_graph_fderiv_and_quad_formulas hr hφ_cd hφP hφp2
  have hΔ₁_pos : 0 < Δφ u₁ := by
    have hd := (hfq u₁ hu₁).2.2.2.2
    have hg2 : MvPolynomial.eval ![u₁ 0, u₁ 1, φ u₁] (MvPolynomial.pderiv 2 P) ≠ 0 := hφp2 u₁ hu₁
    have hg6 : 0 < 4 * MvPolynomial.eval ![u₁ 0, u₁ 1, φ u₁] (MvPolynomial.pderiv 2 P) ^ 6 := by
      positivity
    rw [hd] at hdisc₁
    exact (mul_pos_iff.mp hdisc₁).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hg6.not_gt)
  have hcd_all : ∀ u ∈ Metric.ball u₀ r,
      ContDiffAt ℝ 3 φ_x u ∧ ContDiffAt ℝ 3 φ_y u ∧
      ContDiffAt ℝ 2 φ_xx u ∧ ContDiffAt ℝ 2 φ_xy u ∧ ContDiffAt ℝ 2 φ_yy u := by
    intro u hu
    have hcd4 : ContDiffAt ℝ 4 φ u := (hφ_cd u hu).contDiffAt (Metric.isOpen_ball.mem_nhds hu)
    have hfd3 : ContDiffAt ℝ 3 (fderiv ℝ φ) u := hcd4.fderiv_right (m := 3) (by norm_num)
    have hfd2 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ φ)) u :=
      hfd3.fderiv_right (m := 2) (by norm_num)
    have hx : ContDiffAt ℝ 3 φ_x u := by
      change ContDiffAt ℝ 3 (⇑(ContinuousLinearMap.apply ℝ ℝ ![1, 0]) ∘ fderiv ℝ φ) u
      exact (ContinuousLinearMap.apply ℝ ℝ ![1, 0]).contDiff.contDiffAt.comp u hfd3
    have hy : ContDiffAt ℝ 3 φ_y u := by
      change ContDiffAt ℝ 3 (⇑(ContinuousLinearMap.apply ℝ ℝ ![0, 1]) ∘ fderiv ℝ φ) u
      exact (ContinuousLinearMap.apply ℝ ℝ ![0, 1]).contDiff.contDiffAt.comp u hfd3
    have h2 (v w : Fin 2 → ℝ) :
        ContDiffAt ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ φ) z v w) u := by
      have hv : ContDiffAt ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ φ) z v) u := by
        change ContDiffAt ℝ 2
          (⇑(ContinuousLinearMap.apply ℝ ((Fin 2 → ℝ) →L[ℝ] ℝ) v) ∘ fderiv ℝ (fderiv ℝ φ)) u
        exact (ContinuousLinearMap.apply ℝ ((Fin 2 → ℝ) →L[ℝ] ℝ) v).contDiff.contDiffAt.comp u
          hfd2
      change ContDiffAt ℝ 2
        (⇑(ContinuousLinearMap.apply ℝ ℝ w) ∘ fun z ↦ fderiv ℝ (fderiv ℝ φ) z v) u
      exact (ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp u hv
    exact ⟨hx, hy, h2 ![1, 0] ![1, 0], h2 ![1, 0] ![0, 1], h2 ![0, 1] ![0, 1]⟩
  have hΔ_cd : ContDiffAt ℝ 2 Δφ u₁ :=
    ((hcd_all u₁ hu₁).2.2.2.1.pow 2).sub
      ((hcd_all u₁ hu₁).2.2.1.mul (hcd_all u₁ hu₁).2.2.2.2)
  have hlam₁_cd : ContDiffAt ℝ 2 lam₁ u₁ :=
    ((hcd_all u₁ hu₁).2.2.2.1.neg.add (hΔ_cd.sqrt hΔ₁_pos.ne')).div
      (hcd_all u₁ hu₁).2.2.2.2 hyy₁
  have hlam₂_cd : ContDiffAt ℝ 2 lam₂ u₁ :=
    ((hcd_all u₁ hu₁).2.2.2.1.neg.sub (hΔ_cd.sqrt hΔ₁_pos.ne')).div
      (hcd_all u₁ hu₁).2.2.2.2 hyy₁
  let g₁ : (ℝ × ℝ) → ℝ := fun p ↦ lam₁ ![p.1, p.2]
  let g₂ : (ℝ × ℝ) → ℝ := fun p ↦ lam₂ ![p.1, p.2]
  let toU : (ℝ × ℝ) → Fin 2 → ℝ := fun p ↦ ![p.1, p.2]
  have htoU_cd : ContDiff ℝ 2 toU := contDiff_pi.mpr fun j ↦ by
    fin_cases j <;> [exact contDiff_fst; exact contDiff_snd]
  have hpt_eq : toU (u₁ 0, u₁ 1) = u₁ := by ext j; fin_cases j <;> rfl
  have hlam₁_cd' : ContDiffAt ℝ 2 lam₁ (toU (u₁ 0, u₁ 1)) := hpt_eq.symm ▸ hlam₁_cd
  have hlam₂_cd' : ContDiffAt ℝ 2 lam₂ (toU (u₁ 0, u₁ 1)) := hpt_eq.symm ▸ hlam₂_cd
  have hg₁_cd : ContDiffAt ℝ 2 g₁ (u₁ 0, u₁ 1) :=
    hlam₁_cd'.comp (u₁ 0, u₁ 1) htoU_cd.contDiffAt
  have hg₂_cd : ContDiffAt ℝ 2 g₂ (u₁ 0, u₁ 1) :=
    hlam₂_cd'.comp (u₁ 0, u₁ 1) htoU_cd.contDiffAt
  let KvalR : ℝ := ‖fderiv ℝ g₁ (u₁ 0, u₁ 1)‖ + ‖fderiv ℝ g₂ (u₁ 0, u₁ 1)‖ + 2
  let LvalR : ℝ := ‖g₁ (u₁ 0, u₁ 1)‖ + ‖g₂ (u₁ 0, u₁ 1)‖ + 2
  let Kval : ℝ≥0 := ⟨KvalR, by positivity⟩
  let Lval : ℝ≥0 := ⟨LvalR, by positivity⟩
  have hball_u : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1), toU p ∈ Metric.ball u₀ r :=
    (htoU_cd.continuous.continuousAt.tendsto).eventually
      (by rw [hpt_eq]; exact Metric.isOpen_ball.mem_nhds hu₁)
  have hyy_ev : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1), φ_yy (toU p) ≠ 0 := by
    have hcont := (hcd_all u₁ hu₁).2.2.2.2.continuousAt.comp_of_eq
      htoU_cd.continuous.continuousAt hpt_eq
    exact hcont.eventually_ne (by simpa [Function.comp_def, hpt_eq] using hyy₁)
  have hΔ_ev : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1), 0 < Δφ (toU p) := by
    have hcont := hΔ_cd.continuousAt.comp_of_eq htoU_cd.continuous.continuousAt hpt_eq
    exact hcont.tendsto.eventually
      (Ioi_mem_nhds (by simpa [Function.comp_def, hpt_eq] using hΔ₁_pos))
  have hK1_lt : ‖fderiv ℝ g₁ (u₁ 0, u₁ 1)‖ < Kval := by
    change _ < KvalR; dsimp [KvalR]; linarith [norm_nonneg (fderiv ℝ g₂ (u₁ 0, u₁ 1))]
  have hK2_lt : ‖fderiv ℝ g₂ (u₁ 0, u₁ 1)‖ < Kval := by
    change _ < KvalR; dsimp [KvalR]; linarith [norm_nonneg (fderiv ℝ g₁ (u₁ 0, u₁ 1))]
  have hL1_lt : ‖g₁ (u₁ 0, u₁ 1)‖ < Lval :=
    calc ‖g₁ (u₁ 0, u₁ 1)‖
        ≤ ‖g₁ (u₁ 0, u₁ 1)‖ + ‖g₂ (u₁ 0, u₁ 1)‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ < LvalR := lt_add_of_pos_right _ two_pos
  have hL2_lt : ‖g₂ (u₁ 0, u₁ 1)‖ < Lval :=
    calc ‖g₂ (u₁ 0, u₁ 1)‖
        ≤ ‖g₁ (u₁ 0, u₁ 1)‖ + ‖g₂ (u₁ 0, u₁ 1)‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ < LvalR := lt_add_of_pos_right _ two_pos
  have hg₁_fd_ev : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1),
      ContDiffAt ℝ 1 g₁ p ∧ ‖fderiv ℝ g₁ p‖ ≤ Kval ∧ ‖g₁ p‖ ≤ Lval := by
    have h1 := hg₁_cd.eventually (by simp)
    have h2 : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1), ‖fderiv ℝ g₁ p‖ < Kval :=
      ((hg₁_cd.fderiv_right (m := 1) (by norm_num)).continuousAt.norm.tendsto).eventually
        (gt_mem_nhds hK1_lt)
    have h3 : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1), ‖g₁ p‖ < Lval :=
      (hg₁_cd.continuousAt.norm.tendsto).eventually (gt_mem_nhds hL1_lt)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    exact ⟨hp1.of_le (by norm_num), hp2.le, hp3.le⟩
  have hg₂_fd_ev : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1),
      ContDiffAt ℝ 1 g₂ p ∧ ‖fderiv ℝ g₂ p‖ ≤ Kval ∧ ‖g₂ p‖ ≤ Lval := by
    have h1 := hg₂_cd.eventually (by simp)
    have h2 : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1), ‖fderiv ℝ g₂ p‖ < Kval :=
      ((hg₂_cd.fderiv_right (m := 1) (by norm_num)).continuousAt.norm.tendsto).eventually
        (gt_mem_nhds hK2_lt)
    have h3 : ∀ᶠ p in 𝓝 (u₁ 0, u₁ 1), ‖g₂ p‖ < Lval :=
      (hg₂_cd.continuousAt.norm.tendsto).eventually (gt_mem_nhds hL2_lt)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    exact ⟨hp1.of_le (by norm_num), hp2.le, hp3.le⟩
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hball_u.and (hyy_ev.and (hΔ_ev.and (hg₁_fd_ev.and hg₂_fd_ev))))
  let aval : ℝ≥0 := ⟨ρ / 2, (half_pos hρ).le⟩
  let r₀val : ℝ≥0 := ⟨ρ / 4, (by positivity : (0 : ℝ) < ρ / 4).le⟩
  let ε : ℝ := min (ρ / 2) ((aval - r₀val) / (Lval + 1))
  have har : (0 : ℝ) < (aval : ℝ) - r₀val := by
    change 0 < ρ / 2 - ρ / 4; linarith
  have hε : 0 < ε := lt_min (half_pos hρ) (div_pos har (by positivity))
  have hbox_sub : ∀ t ∈ Icc (u₁ 0 - ε) (u₁ 0 + ε), ∀ y ∈ closedBall (u₁ 1) aval,
      (t, y) ∈ Metric.ball (u₁ 0, u₁ 1) ρ := by
    intro t ht y hy
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    rw [Metric.mem_closedBall, Real.dist_eq] at hy
    have ht_dist : dist t (u₁ 0) ≤ ε := by
      rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2]
    have hε_le : ε ≤ ρ / 2 := min_le_left _ _
    have hy' : |y - u₁ 1| ≤ ρ / 2 := hy
    exact ⟨ht_dist.trans_lt (by linarith), hy'.trans_lt (by linarith)⟩
  have hpic_time : (Lval : ℝ) * max ((u₁ 0 + ε) - u₁ 0) (u₁ 0 - (u₁ 0 - ε)) ≤
      (aval : ℝ) - r₀val := by
    have hmul : (Lval : ℝ) * ε ≤ (aval : ℝ) - r₀val := by
      calc (Lval : ℝ) * ε
          ≤ Lval * ((aval - r₀val) / (Lval + 1)) := by
            gcongr; exact min_le_right _ _
        _ = (Lval / (Lval + 1)) * (aval - r₀val) := by ring
        _ ≤ 1 * (aval - r₀val) := by
            gcongr
            rw [div_le_one (by positivity : (0 : ℝ) < Lval + 1)]; linarith
        _ = aval - r₀val := one_mul _
    have hmax : max ((u₁ 0 + ε) - u₁ 0) (u₁ 0 - (u₁ 0 - ε)) = ε := by
      rw [add_sub_cancel_left, sub_sub_cancel, max_self]
    rw [hmax]
    exact hmul
  have hpl (g : (ℝ × ℝ) → ℝ)
      (hg_prop : ∀ p ∈ Metric.ball (u₁ 0, u₁ 1) ρ,
        ContDiffAt ℝ 1 g p ∧ ‖fderiv ℝ g p‖ ≤ Kval ∧ ‖g p‖ ≤ Lval) :
      IsPicardLindelof (fun t y ↦ g (t, y)) (tmin := u₁ 0 - ε) (tmax := u₁ 0 + ε)
        ⟨u₁ 0, by simp [hε.le]⟩ (u₁ 1) aval r₀val Lval Kval := by
    refine ⟨?_, ?_, ?_, hpic_time⟩
    · intro t ht
      refine (convex_closedBall (u₁ 1) (aval : ℝ)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        ?_ ?_
      · intro y hy
        have hcd := (hg_prop (t, y) (hbox_sub t ht y hy)).1.differentiableAt (by simp)
        exact hcd.comp y ((differentiableAt_const t).prodMk differentiableAt_id)
      · intro y hy
        have hprop := hg_prop (t, y) (hbox_sub t ht y hy)
        have hcd := hprop.1.differentiableAt (by simp)
        have hcomp : fderiv ℝ (fun z ↦ g (t, z)) y =
            (fderiv ℝ g (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
          have h1 := hcd.hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
          exact h1.fderiv
        rw [← NNReal.coe_le_coe, coe_nnNorm, hcomp]
        calc ‖(fderiv ℝ g (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)‖
            ≤ ‖fderiv ℝ g (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ ℝ‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ g (t, y)‖ * 1 := by
              gcongr; exact ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ
          _ ≤ Kval := by rw [mul_one]; exact hprop.2.1
    · intro y hy t ht
      have h1 : ContinuousAt (fun x ↦ (x, y)) t :=
        (continuousAt_id (x := t)).prodMk (continuousAt_const (x := t) (y := y))
      exact (ContinuousAt.comp (f := fun x : ℝ ↦ (x, y)) (g := g)
        (hg_prop (t, y) (hbox_sub t ht y hy)).1.continuousAt h1).continuousWithinAt
    · intro t ht y hy
      exact (hg_prop (t, y) (hbox_sub t ht y hy)).2.2
  have hpl₁ := hpl g₁ fun p hp ↦ (hρ_ball p hp).2.2.2.1
  have hpl₂ := hpl g₂ fun p hp ↦ (hρ_ball p hp).2.2.2.2
  have hL1 := asymptotic_ode_single_family hr hε hφ_cd hφP hφp2 hrem hbox_sub 0 g₁
    (fun p hp ↦ ⟨(hρ_ball p hp).1, (hρ_ball p hp).2.1, (hρ_ball p hp).2.2.1,
      (hρ_ball p hp).2.2.2.1.1⟩)
    hpl₁ (fun u _ _ _ ↦ by
      have hu : (![u 0, u 1] : Fin 2 → ℝ) = u := by ext j; fin_cases j <;> rfl
      change lam₁ ![u 0, u 1] = _; rw [hu]; rfl)
  have hL2 := asymptotic_ode_single_family hr hε hφ_cd hφP hφp2 hrem hbox_sub 1 g₂
    (fun p hp ↦ ⟨(hρ_ball p hp).1, (hρ_ball p hp).2.1, (hρ_ball p hp).2.2.1,
      (hρ_ball p hp).2.2.2.2.1⟩)
    hpl₂ (fun u _ _ _ ↦ by
      have hu : (![u 0, u 1] : Fin 2 → ℝ) = u := by ext j; fin_cases j <;> rfl
      change lam₂ ![u 0, u 1] = _; rw [hu]; rfl)
  have hcont_lam₁ : ContinuousOn (fun y ↦ lam₁ ![u₁ 0, y]) (Icc (u₁ 1 - r₀val) (u₁ 1 + r₀val)) := by
    intro y hy
    have hr₀_eq : (r₀val : ℝ) = ρ / 4 := rfl
    have hpy : (u₁ 0, y) ∈ Metric.ball (u₁ 0, u₁ 1) ρ :=
      hbox_sub (u₁ 0) ⟨by linarith [hε.le], by linarith [hε.le]⟩ y
        (closedBall_subset_closedBall (by change ρ / 4 ≤ ρ / 2; linarith)
          (Metric.mem_closedBall.mpr (by
            rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith [hy.1, hy.2, hr₀_eq])))
    exact ((hρ_ball _ hpy).2.2.2.1.1.continuousAt.comp
      ((continuousAt_const).prodMk continuousAt_id)).continuousWithinAt
  have hcd_lam₂ : ContDiffAt ℝ 1 (fun y ↦ lam₂ ![u₁ 0, y]) (u₁ 1) :=
    (hρ_ball _ (Metric.mem_ball_self hρ)).2.2.2.2.1.comp (u₁ 1)
      ((contDiff_const.prodMk contDiff_id).contDiffAt)
  have hcd_z₂ : ContDiffAt ℝ 1 (fun y ↦ φ_x ![u₁ 0, y] + lam₂ ![u₁ 0, y] * φ_y ![u₁ 0, y])
      (u₁ 1) := by
    have hcd_u := hcd_all u₁ hu₁
    have hto : (![u₁ 0, u₁ 1] : Fin 2 → ℝ) = u₁ := by ext j; fin_cases j <;> rfl
    have hto_cd : ContDiff ℝ 1 (fun y : ℝ ↦ (![u₁ 0, y] : Fin 2 → ℝ)) :=
      contDiff_pi.mpr fun j ↦ by fin_cases j <;> [exact contDiff_const; exact contDiff_id]
    have hcd_x_at : ContDiffAt ℝ 1 φ_x ![u₁ 0, u₁ 1] := by
      rw [hto]; exact hcd_u.1.of_le (by norm_num)
    have hcd_y_at : ContDiffAt ℝ 1 φ_y ![u₁ 0, u₁ 1] := by
      rw [hto]; exact hcd_u.2.1.of_le (by norm_num)
    have hx_cd : ContDiffAt ℝ 1 (fun y ↦ φ_x ![u₁ 0, y]) (u₁ 1) :=
      ContDiffAt.comp (g := φ_x) (f := fun y ↦ ![u₁ 0, y]) (u₁ 1) hcd_x_at hto_cd.contDiffAt
    have hy_cd : ContDiffAt ℝ 1 (fun y ↦ φ_y ![u₁ 0, y]) (u₁ 1) :=
      ContDiffAt.comp (g := φ_y) (f := fun y ↦ ![u₁ 0, y]) (u₁ 1) hcd_y_at hto_cd.contDiffAt
    exact hx_cd.add (hcd_lam₂.mul hy_cd)
  refine ⟨ε, r₀val, hε, by change (0 : ℝ) < ρ / 4; positivity, ?_, hcont_lam₁, hcd_lam₂, hcd_z₂,
    fun v hv t ht ↦ ?_, fun v hv t ht ↦ ?_,
    fun v hv t ↦ (hL1 v hv).2 t, fun v hv t ↦ (hL2 v hv).2 t⟩
  · intro t ht y hy
    have hpy := hbox_sub t ht y (closedBall_subset_closedBall
      (by change ρ / 4 ≤ ρ / 2; linarith) hy)
    exact ⟨(hρ_ball _ hpy).1, (hρ_ball _ hpy).2.1, (hρ_ball _ hpy).2.2.1⟩
  · obtain ⟨hb, hu, hz⟩ := (hL1 v hv).1 t ht
    have hb' : (t, v + (t - u₁ 0) * lam₁ ![u₁ 0, v]) ∈ Metric.ball (u₁ 0, u₁ 1) (2 * r₀val) := by
      have h2r : (2 : ℝ) * r₀val = ρ / 2 := by change 2 * (ρ / 4) = ρ / 2; ring
      rw [h2r, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have ht_d : dist t (u₁ 0) < ε := by
        rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2]
      have hε_rho : ε ≤ ρ / 2 := min_le_left _ _
      have hval_b : ‖g₁ (u₁ 0, v)‖ ≤ Lval := by
        have hpv : (u₁ 0, v) ∈ Metric.ball (u₁ 0, u₁ 1) ρ :=
          hbox_sub (u₁ 0) ⟨by linarith [hε.le], by linarith [hε.le]⟩ v
            (closedBall_subset_closedBall (by change ρ / 4 ≤ ρ / 2; linarith) hv)
        exact (hρ_ball _ hpv).2.2.2.1.2.2
      have hv_d : |v - u₁ 1| ≤ r₀val := by simpa [Metric.mem_closedBall, Real.dist_eq] using hv
      have hprod : |t - u₁ 0| * |g₁ (u₁ 0, v)| ≤ ε * (Lval : ℝ) := by
        refine mul_le_mul (abs_sub_lt_iff.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1,
          ht.2]⟩).le (by simpa [Real.norm_eq_abs] using hval_b) (abs_nonneg _) (by positivity)
      have hmul_le : (Lval : ℝ) * ε < (aval : ℝ) - r₀val := by
        calc (Lval : ℝ) * ε
            ≤ Lval * ((aval - r₀val) / (Lval + 1)) := by
              gcongr; exact min_le_right _ _
          _ < (Lval + 1) * ((aval - r₀val) / (Lval + 1)) := by
              nlinarith [div_pos har (by positivity : (0 : ℝ) < Lval + 1)]
          _ = aval - r₀val := mul_div_cancel₀ _ (by positivity)
      have hy_d : dist (v + (t - u₁ 0) * lam₁ ![u₁ 0, v]) (u₁ 1) < ρ / 2 := by
        rw [Real.dist_eq]
        calc |(v + (t - u₁ 0) * lam₁ ![u₁ 0, v]) - u₁ 1|
            = |(v - u₁ 1) + (t - u₁ 0) * lam₁ ![u₁ 0, v]| := by ring_nf
          _ ≤ |v - u₁ 1| + |(t - u₁ 0) * lam₁ ![u₁ 0, v]| := abs_add_le _ _
          _ = |v - u₁ 1| + |t - u₁ 0| * |g₁ (u₁ 0, v)| := by rw [abs_mul]
          _ < r₀val + (aval - r₀val) := by linarith
          _ = ρ / 2 := by change ρ / 4 + (ρ / 2 - ρ / 4) = ρ / 2; ring
      exact ⟨ht_d.trans_le hε_rho, hy_d⟩
    exact ⟨hb', hu, hz⟩
  · obtain ⟨_, hu, hz⟩ := (hL2 v hv).1 t ht
    exact ⟨hu, hz⟩

private lemma not_all_quadDivCubicRem_dvd_of_pos_disc_yy {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 3 ≤ P.totalDegree)
    {u₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hφP : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0)
    {u₁ : Fin 2 → ℝ} (hu₁ : u₁ ∈ Metric.ball u₀ r)
    (hyy₁ : fderiv ℝ (fderiv ℝ φ) u₁ ![0, 1] ![0, 1] ≠ 0)
    (hdisc₁ : 0 < MvPolynomial.eval ![u₁ 0, u₁ 1, φ u₁] (twoLineDiscriminant P)) :
    ¬ (P ∣ quadDivCubicRem P 0 ∧ P ∣ quadDivCubicRem P 1) := by
  rintro ⟨⟨Q₀, hQ₀⟩, ⟨Q₁, hQ₁⟩⟩
  have hrem : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 0) = 0 ∧
      MvPolynomial.eval ![u 0, u 1, φ u] (quadDivCubicRem P 1) = 0 := fun u hu ↦ by
    rw [hQ₀, hQ₁, map_mul, map_mul, hφP u hu, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
  let φ_x := asympX φ; let φ_y := asympY φ; let φ_xy := asympXY φ
  let φ_yy := asympYY φ; let Δφ := asympDisc φ
  let lam₁ := asympLam1 φ; let lam₂ := asympLam2 φ
  obtain ⟨ε, r₀, hε, hr₀, hbox, hcont_lam₁, hcd_lam₂, hcd_z₂, hseg1, hseg2, hL1, hL2⟩ :=
    asymptotic_ode_line_family hr hφ_cd hφP hφp2 hrem hu₁ hyy₁ hdisc₁
  let f (y : ℝ) : ℝ := φ ![u₁ 0, y]
  let g (y : ℝ) : ℝ := lam₂ ![u₁ 0, y]
  let h (y : ℝ) : ℝ := φ_x ![u₁ 0, y] + g y * φ_y ![u₁ 0, y]
  have hu_eq : (![u₁ 0, u₁ 1] : Fin 2 → ℝ) = u₁ := by ext j; fin_cases j <;> rfl
  have hf_d : HasDerivAt f (φ_y u₁) (u₁ 1) := by
    have hcd := (hφ_cd u₁ hu₁).contDiffAt (Metric.isOpen_ball.mem_nhds hu₁)
    have hγ : HasDerivAt (fun y : ℝ ↦ (![u₁ 0, y] : Fin 2 → ℝ)) ![0, 1] (u₁ 1) :=
      hasDerivAt_fin2 (hasDerivAt_const (u₁ 1) (u₁ 0)) (hasDerivAt_id (u₁ 1))
    have hcd' : ContDiffAt ℝ 4 φ ![u₁ 0, u₁ 1] := by rwa [hu_eq]
    exact (hcd'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (u₁ 1) hγ |>.congr_deriv
      (by rw [hu_eq])
  have hg_d : HasDerivAt g (deriv g (u₁ 1)) (u₁ 1) :=
    (hcd_lam₂.differentiableAt (by simp)).hasDerivAt
  have hh_d : HasDerivAt h (deriv h (u₁ 1)) (u₁ 1) := (hcd_z₂.differentiableAt (by simp)).hasDerivAt
  have hderiv_h_eq : deriv h (u₁ 1) =
      φ_xy u₁ + deriv g (u₁ 1) * φ_y u₁ + g (u₁ 1) * φ_yy u₁ := by
    have hcd4 := (hφ_cd u₁ hu₁).contDiffAt (Metric.isOpen_ball.mem_nhds hu₁)
    have hfd3 := hcd4.fderiv_right (m := 3) (by norm_num)
    have hγ : HasDerivAt (fun y : ℝ ↦ (![u₁ 0, y] : Fin 2 → ℝ)) ![0, 1] (u₁ 1) :=
      hasDerivAt_fin2 (hasDerivAt_const (u₁ 1) (u₁ 0)) (hasDerivAt_id (u₁ 1))
    have hfd3' : ContDiffAt ℝ 3 (fderiv ℝ φ) ![u₁ 0, u₁ 1] := by rwa [hu_eq]
    have hfd_d : HasDerivAt (fun y ↦ fderiv ℝ φ ![u₁ 0, y])
        (fderiv ℝ (fderiv ℝ φ) u₁ ![0, 1]) (u₁ 1) := by
      have h1 := ((hfd3'.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (u₁ 1) hγ
      rwa [hu_eq] at h1
    have hφx_d : HasDerivAt (fun y ↦ φ_x ![u₁ 0, y]) (φ_xy u₁) (u₁ 1) := by
      have h1 := (ContinuousLinearMap.apply ℝ ℝ ![1, 0]).hasFDerivAt.comp_hasDerivAt (u₁ 1) hfd_d
      have hsymm : fderiv ℝ (fderiv ℝ φ) u₁ ![0, 1] ![1, 0] = φ_xy u₁ :=
        (hcd4.isSymmSndFDerivAt (by norm_num)).eq ![0, 1] ![1, 0]
      exact h1.congr_deriv hsymm
    have hφy_d : HasDerivAt (fun y ↦ φ_y ![u₁ 0, y]) (φ_yy u₁) (u₁ 1) := by
      change HasDerivAt (⇑(ContinuousLinearMap.apply ℝ ℝ ![0, 1]) ∘ fun y ↦ fderiv ℝ φ ![u₁ 0, y])
        ((ContinuousLinearMap.apply ℝ ℝ ![0, 1]) (fderiv ℝ (fderiv ℝ φ) u₁ ![0, 1])) (u₁ 1)
      exact (ContinuousLinearMap.apply ℝ ℝ ![0, 1]).hasFDerivAt.comp_hasDerivAt (u₁ 1) hfd_d
    have h_sum : HasDerivAt h (φ_xy u₁ + (deriv g (u₁ 1) * φ_y ![u₁ 0, u₁ 1] +
        g (u₁ 1) * φ_yy u₁)) (u₁ 1) := hφx_d.add (hg_d.mul hφy_d)
    rw [hu_eq] at h_sum
    exact h_sum.deriv.trans (by ring)
  let L0 : ℝ := φ_y u₁ * deriv g (u₁ 1) - deriv h (u₁ 1)
  have hΔ₁ : 0 < Δφ u₁ := by
    have hb := (hbox (u₁ 0) ⟨by linarith [hε.le], by linarith [hε.le]⟩ (u₁ 1)
      (mem_closedBall_self hr₀.le)).2.2
    rwa [hu_eq] at hb
  have hL0_ne : L0 ≠ 0 := by
    have h_eq : L0 = Real.sqrt (Δφ u₁) := by
      rw [show L0 = φ_y u₁ * deriv g (u₁ 1) - deriv h (u₁ 1) from rfl, hderiv_h_eq]
      have hg_eq : g (u₁ 1) = lam₂ u₁ := by dsimp [g]; rw [hu_eq]
      rw [hg_eq]
      dsimp [lam₂]
      rw [div_mul_cancel₀ _ (hyy₁ : φ_yy u₁ ≠ 0)]
      ring
    rw [h_eq]; exact (Real.sqrt_pos.mpr hΔ₁).ne'
  let D (a b : ℝ) : ℝ := (f b - f a) * (g b - g a) - (b - a) * (h b - h a)
  have h_pos {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' (u₁ 1)) :
      Tendsto (fun s : ℝ ↦ (F (u₁ 1 + s) - F (u₁ 1)) / s) (𝓝[≠] 0) (𝓝 F') := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hF
  have h_neg {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' (u₁ 1)) :
      Tendsto (fun s : ℝ ↦ (F (u₁ 1 - s) - F (u₁ 1)) / (-s)) (𝓝[≠] 0) (𝓝 F') := by
    have htend : Tendsto (fun s : ℝ ↦ -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,
        eventually_mem_nhdsWithin.mono fun s hs ↦ neg_ne_zero.mpr hs⟩
      simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, sub_eq_add_neg] using (h_pos hF).comp htend
  have hlim_pos : Tendsto (fun s : ℝ ↦ D (u₁ 1) (u₁ 1 + s) / s ^ 2) (𝓝[≠] 0) (𝓝 L0) := by
    have hmul := ((h_pos hf_d).mul (h_pos hg_d)).sub (h_pos hh_d)
    refine hmul.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    dsimp [D]; field_simp [hs]; ring
  have hlim_neg : Tendsto (fun s : ℝ ↦ D (u₁ 1) (u₁ 1 - s) / s ^ 2) (𝓝[≠] 0) (𝓝 L0) := by
    have hmul := ((h_neg hf_d).mul (h_neg hg_d)).sub (h_neg hh_d)
    refine hmul.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    dsimp [D]; field_simp [hs]; ring
  have hlim_sym : Tendsto (fun s : ℝ ↦ D (u₁ 1 - s) (u₁ 1 + s) / s ^ 2)
      (𝓝[≠] 0) (𝓝 (4 * L0)) := by
    have hf2 := (h_pos hf_d).add (h_neg hf_d)
    have hg2 := (h_pos hg_d).add (h_neg hg_d)
    have hh2 := (h_pos hh_d).add (h_neg hh_d)
    have hmul := ((hf2.mul hg2).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hh2))
    have hlim4 : (φ_y u₁ + φ_y u₁) * (deriv g (u₁ 1) + deriv g (u₁ 1)) -
        2 * (deriv h (u₁ 1) + deriv h (u₁ 1)) = 4 * L0 := by dsimp [L0]; ring
    rw [hlim4] at hmul
    refine hmul.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    dsimp [D]; field_simp [hs]; ring
  have hD_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      D (u₁ 1) (u₁ 1 + s) ≠ 0 ∧ D (u₁ 1) (u₁ 1 - s) ≠ 0 ∧ D (u₁ 1 - s) (u₁ 1 + s) ≠ 0 := by
    have h1 := hlim_pos.eventually (compl_singleton_mem_nhds hL0_ne)
    have h2 := hlim_neg.eventually (compl_singleton_mem_nhds hL0_ne)
    have h3 := hlim_sym.eventually (compl_singleton_mem_nhds (mul_ne_zero (by norm_num) hL0_ne))
    filter_upwards [h1, h2, h3, eventually_mem_nhdsWithin] with s h1s h2s h3s hs0
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
    exact ⟨fun hz ↦ h1s (by simp [hz]), fun hz ↦ h2s (by simp [hz]),
      fun hz ↦ h3s (by simp [hz])⟩
  let m : ℝ := |lam₁ u₁ - lam₂ u₁|
  have hm_pos : 0 < m := abs_pos.mpr (by
    have hne : lam₁ u₁ - lam₂ u₁ = 2 * Real.sqrt (Δφ u₁) / φ_yy u₁ := by
      dsimp [lam₁, lam₂, Δφ, φ_yy, φ_xy]; field_simp [hyy₁]; ring
    rw [hne]
    exact div_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hΔ₁).ne') hyy₁)
  have hdiff_cont : ContinuousAt (fun y : ℝ ↦ lam₁ ![u₁ 0, y]) (u₁ 1) :=
    hcont_lam₁.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hlam₂_cont : ContinuousAt (fun y : ℝ ↦ lam₂ ![u₁ 0, y]) (u₁ 1) :=
    hcd_lam₂.continuousAt
  have hm_ev : ∀ᶠ y in 𝓝 (u₁ 1),
      |lam₁ ![u₁ 0, y] - lam₁ u₁| < m / 4 ∧ |lam₂ ![u₁ 0, y] - lam₂ u₁| < m / 4 := by
    have ht1 : Tendsto (fun y : ℝ ↦ lam₁ ![u₁ 0, y]) (𝓝 (u₁ 1)) (𝓝 (lam₁ u₁)) := by
      simpa [hu_eq] using hdiff_cont.tendsto
    have ht2 : Tendsto (fun y : ℝ ↦ lam₂ ![u₁ 0, y]) (𝓝 (u₁ 1)) (𝓝 (lam₂ u₁)) := by
      simpa [hu_eq] using hlam₂_cont.tendsto
    have h1 : ∀ᶠ y in 𝓝 (u₁ 1), dist (lam₁ ![u₁ 0, y]) (lam₁ u₁) < m / 4 :=
      ht1.eventually (Metric.ball_mem_nhds _ (by positivity))
    have h2 : ∀ᶠ y in 𝓝 (u₁ 1), dist (lam₂ ![u₁ 0, y]) (lam₂ u₁) < m / 4 :=
      ht2.eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨by simpa [Real.dist_eq] using hy1, by simpa [Real.dist_eq] using hy2⟩
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp hm_ev
  obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hD_ev)
  let s_bound := min r₀ (min δ₁ (min (ε * m / 8) δ₂))
  have hs_bound : 0 < s_bound := lt_min hr₀ (lt_min hδ₁ (lt_min (by positivity) hδ₂))
  let s : ℝ := s_bound / 2
  have hs : 0 < s := half_pos hs_bound
  have hs_r₀ : s < r₀ := (half_lt_self hs_bound).trans_le (min_le_left _ _)
  have hs_δ₁ : s < δ₁ :=
    (half_lt_self hs_bound).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_em : s < ε * m / 8 :=
    (half_lt_self hs_bound).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_δ₂ : s < δ₂ :=
    (half_lt_self hs_bound).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hD_s := hδ₂_ball s
    (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs] using hs_δ₂) hs.ne'
  let v₁ : ℝ := u₁ 1 - s
  let v₂ : ℝ := u₁ 1
  let v₃ : ℝ := u₁ 1 + s
  have hv_mem (v : ℝ) (hv : v ∈ Icc v₁ v₃) :
      v ∈ closedBall (u₁ 1) r₀ ∧ v ∈ Metric.ball (u₁ 1) δ₁ := by
    rw [Metric.mem_closedBall, Metric.mem_ball, Real.dist_eq]
    exact ⟨abs_le.mpr ⟨by linarith [hv.1, hs_r₀], by linarith [hv.2, hs_r₀]⟩,
      abs_lt.mpr ⟨by linarith [hv.1, hs_δ₁], by linarith [hv.2, hs_δ₁]⟩⟩
  let p₁ (u : ℝ) : Fin 3 → ℝ := ![u₁ 0, u, φ ![u₁ 0, u]]
  let d₁ (u : ℝ) : Fin 3 → ℝ :=
    ![1, lam₁ ![u₁ 0, u], φ_x ![u₁ 0, u] + lam₁ ![u₁ 0, u] * φ_y ![u₁ 0, u]]
  let p₂ (v : ℝ) : Fin 3 → ℝ := ![u₁ 0, v, f v]
  let d₂ (v : ℝ) : Fin 3 → ℝ := ![1, g v, h v]
  have hdet_D (a b : ℝ) : (Matrix.of ![p₂ b - p₂ a, d₂ a, d₂ b]).det = D a b := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, p₂, d₂, Pi.sub_apply, D]
    ring
  have hD_symm (a b : ℝ) : D a b = D b a := by dsimp [D]; ring
  have h12 : (Matrix.of ![p₂ v₂ - p₂ v₁, d₂ v₁, d₂ v₂]).det ≠ 0 := by
    rw [hdet_D, hD_symm]; exact hD_s.2.1
  have h13 : (Matrix.of ![p₂ v₃ - p₂ v₁, d₂ v₁, d₂ v₃]).det ≠ 0 := by
    rw [hdet_D]; exact hD_s.2.2
  have h23 : (Matrix.of ![p₂ v₃ - p₂ v₂, d₂ v₂, d₂ v₃]).det ≠ 0 := by
    rw [hdet_D]; exact hD_s.1
  let H := regulusQuadric (p₂ v₁) (d₂ v₁) (p₂ v₂) (d₂ v₂) (p₂ v₃) (d₂ v₃)
  have hH_ne : H ≠ 0 := regulusQuadric_ne_zero h12 h13 h23
  have hH_deg : H.totalDegree ≤ 2 := totalDegree_regulusQuadric_le _ _ _ _ _ _
  have hline_on_H : ∀ u ∈ Icc v₁ v₃, ∀ t : ℝ,
      MvPolynomial.eval ![t, u + (t - u₁ 0) * lam₁ ![u₁ 0, u],
        φ ![u₁ 0, u] + (t - u₁ 0) * (φ_x ![u₁ 0, u] + lam₁ ![u₁ 0, u] * φ_y ![u₁ 0, u])] H =
          0 := by
    intro u hu t
    have hpt_eq : ![t, u + (t - u₁ 0) * lam₁ ![u₁ 0, u],
        φ ![u₁ 0, u] + (t - u₁ 0) * (φ_x ![u₁ 0, u] + lam₁ ![u₁ 0, u] * φ_y ![u₁ 0, u])] =
        p₁ u + (t - u₁ 0) • d₁ u := by
      ext j; fin_cases j <;> simp [p₁, d₁]
    rw [hpt_eq]
    have hv_ne : d₁ u ≠ 0 := fun hz ↦ by
      have h0 := congrFun hz 0
      simp [d₁] at h0
    have hmeet (v : ℝ) (hv : v ∈ Icc v₁ v₃) :
        ∃ s₀ t₀ : ℝ, (p₁ u + (t - u₁ 0) • d₁ u) + s₀ • d₁ u = p₂ v + t₀ • d₂ v := by
      have hu_m := hv_mem u hu
      have hv_m := hv_mem v hv
      have h1 := hδ₁_ball u hu_m.2
      have h2 := hδ₁_ball v hv_m.2
      have hdenom_pos : m / 2 < |lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v]| := by
        have hsum : lam₁ u₁ - lam₂ u₁ =
            (lam₁ u₁ - lam₁ ![u₁ 0, u]) + ((lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v]) +
              (lam₂ ![u₁ 0, v] - lam₂ u₁)) := by ring
        have hle := abs_add_le (lam₁ u₁ - lam₁ ![u₁ 0, u])
          ((lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v]) + (lam₂ ![u₁ 0, v] - lam₂ u₁))
        have hle2 := abs_add_le (lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v]) (lam₂ ![u₁ 0, v] - lam₂ u₁)
        rw [← hsum] at hle
        have ha1 : |lam₁ u₁ - lam₁ ![u₁ 0, u]| < m / 4 := by rw [abs_sub_comm]; exact h1.1
        linarith [h2.2]
      have hdenom_ne : lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v] ≠ 0 :=
        abs_pos.mp (by linarith [hm_pos, hdenom_pos])
      let t' : ℝ := u₁ 0 - (u - v) / (lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v])
      have huv_le : |u - v| ≤ 2 * s := abs_le.mpr ⟨by linarith [hu.1, hv.2],
        by linarith [hu.2, hv.1]⟩
      have ht'_dist : |t' - u₁ 0| < ε / 2 := by
        have heq : t' - u₁ 0 = -(u - v) / (lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v]) := by
          dsimp [t']; ring
        rw [heq, abs_div, abs_neg]
        calc |u - v| / |lam₁ ![u₁ 0, u] - lam₂ ![u₁ 0, v]|
            ≤ (2 * s) / (m / 2) := by
              rw [div_le_div_iff₀ (abs_pos.mpr hdenom_ne) (by positivity)]
              nlinarith [huv_le, hdenom_pos]
          _ < (ε * m / 4) / (m / 2) := by
              rw [div_lt_div_iff_of_pos_right (by positivity)]
              linarith
          _ = ε / 2 := by field_simp [hm_pos.ne']; ring
      have ht' : t' ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε) := by
        rw [abs_sub_lt_iff] at ht'_dist
        exact ⟨by linarith, by linarith⟩
      have hy_eq : u + (t' - u₁ 0) * lam₁ ![u₁ 0, u] = v + (t' - u₁ 0) * lam₂ ![u₁ 0, v] := by
        dsimp [t']; field_simp [hdenom_ne]; ring
      have hz1 := (hseg1 u hu_m.1 t' ht').2.2
      have hz2 := (hseg2 v hv_m.1 t' ht').2
      refine ⟨t' - t, t' - u₁ 0, ?_⟩
      ext j
      fin_cases j
      · simp [p₁, d₁, p₂, d₂]
      · simp [p₁, d₁, p₂, d₂, g]; linarith
      · simp [p₁, d₁, p₂, d₂, f, h, g]; linarith [hy_eq ▸ hz1, hz2]
    exact eval_regulusQuadric_eq_zero_of_meet hv_ne
      (hmeet v₁ ⟨le_rfl, by linarith⟩)
      (hmeet v₂ ⟨by linarith, by linarith⟩)
      (hmeet v₃ ⟨by linarith, le_rfl⟩)
  let x₁ : Fin 3 → ℝ := ![u₁ 0, u₁ 1, φ u₁]
  let r₁_u : ℝ := r - dist u₁ u₀
  have hr₁_u : 0 < r₁_u := sub_pos.mpr (Metric.mem_ball.mp hu₁)
  have hsub_u : Metric.ball u₁ r₁_u ⊆ Metric.ball u₀ r := fun u hu ↦ by
    rw [Metric.mem_ball] at hu ⊢
    exact lt_of_le_of_lt (dist_triangle u u₁ u₀) (by linarith)
  have huniq := implicit_graph_uniqueness_near hr₁_u (hφ_cd.continuousOn.mono hsub_u)
    (fun u hu ↦ hφP u (hsub_u hu)) (fun u hu ↦ hφp2 u (hsub_u hu))
  let M₁ : ℝ := |lam₁ u₁| + m / 4
  let δ₃ : ℝ := min (ε / 2) (s / (2 * (M₁ + 1)))
  have hδ₃ : 0 < δ₃ := lt_min (half_pos hε) (by positivity)
  have hbox_x : ∀ᶠ x in 𝓝 x₁, |x 0 - u₁ 0| < δ₃ ∧ |x 1 - u₁ 1| < s / 2 := by
    have h0 : ContinuousAt (fun x : Fin 3 → ℝ ↦ x 0) x₁ := (continuous_apply 0).continuousAt
    have h1 : ContinuousAt (fun x : Fin 3 → ℝ ↦ x 1) x₁ := (continuous_apply 1).continuousAt
    have ha : ∀ᶠ x in 𝓝 x₁, dist (x 0) (u₁ 0) < δ₃ :=
      h0.tendsto (by simpa [x₁] using Metric.ball_mem_nhds (u₁ 0) hδ₃)
    have hb : ∀ᶠ x in 𝓝 x₁, dist (x 1) (u₁ 1) < s / 2 :=
      h1.tendsto (by simpa [x₁] using Metric.ball_mem_nhds (u₁ 1) (half_pos hs))
    filter_upwards [ha, hb] with x hxa hxb
    exact ⟨by simpa [Real.dist_eq] using hxa, by simpa [Real.dist_eq] using hxb⟩
  have hH_ev : ∀ᶠ x in 𝓝 x₁, MvPolynomial.eval x P = 0 → MvPolynomial.eval x H = 0 := by
    have huniq' : ∀ᶠ x in 𝓝 x₁, MvPolynomial.eval x P = 0 → x 2 = φ ![x 0, x 1] := huniq
    filter_upwards [huniq', hbox_x] with x hx_eq ⟨hx0, hx1⟩ hxP
    have hF_cont : ContinuousOn (fun u : ℝ ↦ u + (x 0 - u₁ 0) * lam₁ ![u₁ 0, u]) (Icc v₁ v₃) :=
      continuousOn_id.add (continuousOn_const.mul
        (hcont_lam₁.mono fun u hu ↦ ⟨by linarith [hu.1, hs_r₀], by linarith [hu.2, hs_r₀]⟩))
    have hM_bound (u : ℝ) (hu : u ∈ Icc v₁ v₃) : |lam₁ ![u₁ 0, u]| < M₁ := by
      have h1 := (hδ₁_ball u (hv_mem u hu).2).1
      have htri : |lam₁ ![u₁ 0, u]| ≤ |lam₁ u₁| + |lam₁ ![u₁ 0, u] - lam₁ u₁| := by
        simpa [sub_add_cancel] using abs_add_le (lam₁ u₁) (lam₁ ![u₁ 0, u] - lam₁ u₁)
      dsimp only [M₁]; linarith
    have hshift (u : ℝ) (hu : u ∈ Icc v₁ v₃) : |(x 0 - u₁ 0) * lam₁ ![u₁ 0, u]| < s / 2 := by
      have hm1 : |x 0 - u₁ 0| < s / (2 * (M₁ + 1)) := hx0.trans_le (min_le_right _ _)
      have hm2 : |lam₁ ![u₁ 0, u]| < M₁ := hM_bound u hu
      rw [abs_mul]
      calc |x 0 - u₁ 0| * |lam₁ ![u₁ 0, u]|
          ≤ (s / (2 * (M₁ + 1))) * M₁ := mul_le_mul hm1.le hm2.le (abs_nonneg _) (by positivity)
        _ < (s / (2 * (M₁ + 1))) * (M₁ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one M₁) (by positivity)
        _ = s / 2 := by field_simp [show (M₁ + 1 : ℝ) ≠ 0 by positivity]
    have hFv1 : v₁ + (x 0 - u₁ 0) * lam₁ ![u₁ 0, v₁] ≤ x 1 := by
      have hs1 := hshift v₁ ⟨le_rfl, by linarith⟩
      rw [abs_lt] at hs1 hx1
      dsimp [v₁]; linarith
    have hFv3 : x 1 ≤ v₃ + (x 0 - u₁ 0) * lam₁ ![u₁ 0, v₃] := by
      have hs3 := hshift v₃ ⟨by linarith, le_rfl⟩
      rw [abs_lt] at hs3 hx1
      dsimp [v₃]; linarith
    obtain ⟨u, hu, hu_eq_x1⟩ := intermediate_value_Icc (by linarith [hs] : v₁ ≤ v₃)
      hF_cont ⟨hFv1, hFv3⟩
    have hx0_mem : x 0 ∈ Ioo (u₁ 0 - ε) (u₁ 0 + ε) := by
      have hx0' : |x 0 - u₁ 0| < ε / 2 := hx0.trans_le (min_le_left _ _)
      rw [abs_sub_lt_iff] at hx0'
      exact ⟨by linarith, by linarith⟩
    have hseg_u := (hseg1 u (hv_mem u hu).1 (x 0) hx0_mem).2.2
    have hx_pt : x = ![x 0, u + (x 0 - u₁ 0) * lam₁ ![u₁ 0, u],
        φ ![u₁ 0, u] + (x 0 - u₁ 0) * (φ_x ![u₁ 0, u] + lam₁ ![u₁ 0, u] * φ_y ![u₁ 0, u])] := by
      ext j
      fin_cases j
      · rfl
      · exact hu_eq_x1.symm
      · have hu_eq' : u + (x 0 - u₁ 0) * lam₁ ![u₁ 0, u] = x 1 := hu_eq_x1
        calc x 2 = φ ![x 0, x 1] := hx_eq hxP
          _ = φ ![x 0, u + (x 0 - u₁ 0) * lam₁ ![u₁ 0, u]] := by rw [hu_eq']
          _ = _ := hseg_u
    rw [hx_pt]
    exact hline_on_H u hu (x 0)
  have hx₁P : MvPolynomial.eval x₁ P = 0 := by simpa [x₁, hu_eq] using hφP u₁ hu₁
  have hx₁p2 : MvPolynomial.eval x₁ (MvPolynomial.pderiv 2 P) ≠ 0 := by
    simpa [x₁, hu_eq] using hφp2 u₁ hu₁
  obtain ⟨Q, hQ⟩ := dvd_of_eventually_zero_on_zeroLocus hP hx₁P ⟨2, hx₁p2⟩ hH_ev
  have hd := congrArg MvPolynomial.totalDegree hQ
  rw [MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero (right_ne_zero_of_mul (hQ ▸ hH_ne))]
    at hd
  omega

/-- For an irreducible surface `P : MvPolynomial (Fin 3) ℝ` of degree `≥ 3`, if `{y | eval y P = 0}`
has a smooth point `x₀` where `0 < eval x₀ (twoLineDiscriminant P)`, then `P` cannot divide both
components of `quadDivCubicRem P`. -/
theorem not_all_quadDivCubicRem_dvd_of_two_le_deg_and_pos_disc {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 3 ≤ P.totalDegree)
    {x₀ : Fin 3 → ℝ} (hx₀ : MvPolynomial.eval x₀ P = 0)
    (hdisc₀ : 0 < MvPolynomial.eval x₀ (twoLineDiscriminant P)) :
    ¬ (P ∣ quadDivCubicRem P 0 ∧ P ∣ quadDivCubicRem P 1) := by
  have hp2₀ : MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 P) ≠ 0 := fun hp2 ↦
    hdisc₀.ne' (eval_twoLineDiscriminant_eq_zero_of_pderiv_two_eq_zero hp2)
  obtain ⟨r, hr, φ, hφ0, hφ_cd, hφP, hφp2⟩ :=
    exists_implicitSurfaceGraph_of_pderiv_two_ne_zero hx₀ hp2₀
  let u₀ : Fin 2 → ℝ := ![x₀ 0, x₀ 1]
  have hdisc_cont : ContinuousOn (fun u : Fin 2 → ℝ ↦
      MvPolynomial.eval ![u 0, u 1, φ u] (twoLineDiscriminant P)) (Metric.ball u₀ r) := by
    refine (mvPoly_contDiff_eval (twoLineDiscriminant P) 0).continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact (continuous_apply 0).continuousOn
    · exact (continuous_apply 1).continuousOn
    · exact hφ_cd.continuousOn
  have hu₀_x₀ : (![u₀ 0, u₀ 1, φ u₀] : Fin 3 → ℝ) = x₀ := by
    ext j; fin_cases j <;> simp [u₀, hφ0]
  have hdisc_at : ContinuousAt (fun u : Fin 2 → ℝ ↦
      MvPolynomial.eval ![u 0, u 1, φ u] (twoLineDiscriminant P)) u₀ :=
    hdisc_cont.continuousAt (Metric.ball_mem_nhds u₀ hr)
  have hdisc_ev : ∀ᶠ u in 𝓝 u₀,
      0 < MvPolynomial.eval ![u 0, u 1, φ u] (twoLineDiscriminant P) :=
    hdisc_at.tendsto.eventually (by rw [hu₀_x₀]; exact Ioi_mem_nhds hdisc₀)
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp hdisc_ev
  let r' := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  have hsub_r : Metric.ball u₀ r' ⊆ Metric.ball u₀ r := Metric.ball_subset_ball (min_le_left _ _)
  have hsub_r₁ : Metric.ball u₀ r' ⊆ Metric.ball u₀ r₁ := Metric.ball_subset_ball (min_le_right _ _)
  have hnonflat := not_forall_varphi_xx_yy_zero hP hdeg hr' (hφ_cd.mono hsub_r)
    (fun u hu ↦ hφP u (hsub_r hu)) (fun u hu ↦ hφp2 u (hsub_r hu))
  have hex_u₁ : ∃ u₁ ∈ Metric.ball u₀ r',
      fderiv ℝ (fderiv ℝ φ) u₁ ![1, 0] ![1, 0] ≠ 0 ∨
      fderiv ℝ (fderiv ℝ φ) u₁ ![0, 1] ![0, 1] ≠ 0 := by
    by_contra! hall0
    exact hnonflat fun u hu ↦ ⟨hall0 u hu |>.1, hall0 u hu |>.2⟩
  obtain ⟨u₁, hu₁', hxx_or_yy⟩ := hex_u₁
  have hu₁ : u₁ ∈ Metric.ball u₀ r := hsub_r hu₁'
  have hdisc₁ : 0 < MvPolynomial.eval ![u₁ 0, u₁ 1, φ u₁] (twoLineDiscriminant P) :=
    hr₁_ball u₁ (hsub_r₁ hu₁')
  rcases hxx_or_yy with hxx₁ | hyy₁
  · intro ⟨hdiv0, hdiv1⟩
    let σ := Equiv.swap (0 : Fin 3) 1
    let P' := MvPolynomial.rename σ P
    have hP' : Irreducible P' := hP.map (MvPolynomial.renameEquiv ℝ σ)
    have hdeg' : 3 ≤ P'.totalDegree := by
      have hid : (σ : Fin 3 → Fin 3) ∘ (σ : Fin 3 → Fin 3) = id := by ext i; simp [σ]
      have h1 : P = MvPolynomial.rename σ P' := by
        simp [P', MvPolynomial.rename_rename, hid]
      have h2 := MvPolynomial.totalDegree_rename_le σ P'
      rw [← h1] at h2; omega
    have hswap_rem (k : Fin 2) :
        quadDivCubicRem P' k =
          MvPolynomial.rename σ (quadDivCubicRem P (if k = 0 then 1 else 0)) := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [MvPolynomial.eval_rename]
      have hs := eval_tangentForms_swap01 P (y ∘ σ)
      dsimp only at hs
      have hcomp : (y ∘ Equiv.swap (0 : Fin 3) 1) ∘ Equiv.swap (0 : Fin 3) 1 = y := by
        ext i; simp
      rw [hcomp] at hs
      fin_cases k
      · change MvPolynomial.eval y (quadDivCubicRem P' 0) =
            MvPolynomial.eval (y ∘ σ) (quadDivCubicRem P 1)
        rw [quadDivCubicRem_zero, quadDivCubicRem_one]
        dsimp only [P', σ]
        simp only [map_add, map_sub, map_mul, map_pow, hs.1.1, hs.1.2.1, hs.1.2.2,
          hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
        ring
      · change MvPolynomial.eval y (quadDivCubicRem P' 1) =
            MvPolynomial.eval (y ∘ σ) (quadDivCubicRem P 0)
        rw [quadDivCubicRem_one, quadDivCubicRem_zero]
        dsimp only [P', σ]
        simp only [map_add, map_sub, map_mul, map_pow, hs.1.1, hs.1.2.1, hs.1.2.2,
          hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
        ring
    have hdiv'0 : P' ∣ quadDivCubicRem P' 0 := by
      rw [hswap_rem 0]; simp only [↓reduceIte]
      exact map_dvd (MvPolynomial.rename σ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] _).toRingHom hdiv1
    have hdiv'1 : P' ∣ quadDivCubicRem P' 1 := by
      rw [hswap_rem 1]; simp only [Fin.reduceEq, ↓reduceIte]
      exact map_dvd (MvPolynomial.rename σ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] _).toRingHom hdiv0
    let x₁ : Fin 3 → ℝ := ![u₁ 0, u₁ 1, φ u₁]
    let y₁ : Fin 3 → ℝ := x₁ ∘ σ
    have hy₁P : MvPolynomial.eval y₁ P' = 0 := by
      have hcomp : y₁ ∘ σ = x₁ := by ext i; simp [y₁, σ]
      rw [MvPolynomial.eval_rename, hcomp]; exact hφP u₁ hu₁
    have hy₁p2 : MvPolynomial.eval y₁ (MvPolynomial.pderiv 2 P') ≠ 0 := by
      have hcomp : y₁ ∘ σ = x₁ := by ext i; simp [y₁, σ]
      have hσ2 : σ 2 = 2 := rfl
      have hp : MvPolynomial.pderiv 2 P' = MvPolynomial.rename σ (MvPolynomial.pderiv 2 P) := by
        simpa [P', hσ2] using MvPolynomial.pderiv_rename σ.injective 2 P
      rw [hp, MvPolynomial.eval_rename, hcomp]; exact hφp2 u₁ hu₁
    have hy₁_disc : 0 < MvPolynomial.eval y₁ (twoLineDiscriminant P') := by
      have hs := eval_tangentForms_swap01 P x₁
      rw [eval_twoLineDiscriminant, hs.1.1, hs.1.2.1, hs.1.2.2]
      rw [eval_twoLineDiscriminant] at hdisc₁
      linarith
    obtain ⟨r'', hr'', ψ, hψ0, hψ_cd, hψP, hψp2⟩ :=
      exists_implicitSurfaceGraph_of_pderiv_two_ne_zero hy₁P hy₁p2
    let v₁ : Fin 2 → ℝ := ![y₁ 0, y₁ 1]
    have hv₁_eq : (![v₁ 0, v₁ 1, ψ v₁] : Fin 3 → ℝ) = y₁ := by
      ext j; fin_cases j <;> simp [v₁, hψ0]
    have hyy_ψ : fderiv ℝ (fderiv ℝ ψ) v₁ ![0, 1] ![0, 1] ≠ 0 := by
      have hfq_φ := (implicit_graph_fderiv_and_quad_formulas hr hφ_cd hφP hφp2 u₁ hu₁).2.1
      have hfq_ψ := (implicit_graph_fderiv_and_quad_formulas hr'' hψ_cd hψP hψp2 v₁
        (Metric.mem_ball_self hr'')).2.2.2.1
      have hs := (eval_tangentForms_swap01 P x₁).1.2.2
      rw [hv₁_eq] at hfq_ψ
      have hq_ne : MvPolynomial.eval y₁ (tangentQuadForm P' 2) ≠ 0 := by
        rw [hs, hfq_φ]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hφp2 u₁ hu₁))) hxx₁
      intro hyy0
      rw [hyy0, mul_zero] at hfq_ψ
      exact hq_ne hfq_ψ
    have hy₁_disc' : 0 < MvPolynomial.eval ![v₁ 0, v₁ 1, ψ v₁] (twoLineDiscriminant P') := by
      rwa [hv₁_eq]
    exact not_all_quadDivCubicRem_dvd_of_pos_disc_yy hP' hdeg' hr'' hψ_cd hψP hψp2
      (Metric.mem_ball_self hr'') hyy_ψ hy₁_disc' ⟨hdiv'0, hdiv'1⟩
  · exact not_all_quadDivCubicRem_dvd_of_pos_disc_yy hP hdeg hr hφ_cd hφP hφp2 hu₁ hyy₁ hdisc₁

end PaperLib.PlanarIncidence.PolynomialPartitionCore
