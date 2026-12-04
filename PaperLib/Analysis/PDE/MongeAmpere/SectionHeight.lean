/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.Section.Basic
public import PaperLib.Analysis.PDE.MongeAmpere.DomainGeometry
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.MongeAmpere.Section
import PaperLib.Analysis.PDE.MongeAmpere.GlobalBounds
import PaperLib.Analysis.PDE.MongeAmpere.StrictConvexity
import PaperLib.Analysis.PDE.MongeAmpere.BoundaryBarrier
import PaperLib.Analysis.PDE.MongeAmpere.BoundaryHolder

/-!
# Boundary Separation and Section-Height Lower Bounds for Monge–Ampère

For convex `C²(Ω) ∩ C(closure Ω)` solutions of `lam ≤ det D²u ≤ Lam` on a bounded uniformly
convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) with `C³` boundary datum `φ`, we prove two quantitative
strict-convexity lower bounds in terms of `d(y) = infDist y (frontier Ω)`:

* `boundary_separation_lower_bound`: for every `z₀ ∈ frontier Ω` with canonical maximal
  supporting plane `p₀` and every `y ∈ Ω`, `u y - φ z₀ - ⟪p₀, y - z₀⟫ ≥ c_sep * d(y) ^ 4`,
  proved via the `n`-simplex `conv({z₀, q(r e₁), ..., q(r e_{n-1}), y})` and the Aleksandrov
  volume-height estimate `TauCeti.exists_mul_measure_sq_le_mul_ofReal_pow`.
* `section_height_lower_bound`: for every `y ∈ Ω`, the supporting plane at `y` stays strictly
  below `u` on `frontier Ω` by at least `H = c_h * d(y) ^ (4 * (n + 2))`, whence the section
  `convexSection Ω u y (innerₗ _ (∇ u y)) H` is bounded with closure contained in `Ω`.
-/

@[expose] public section

open Metric Set Filter Topology MeasureTheory
open scoped Gradient InnerProductSpace NNReal ENNReal

namespace TauCeti.PDE

/-! ### Elementary simplex determinant and volume lemmas -/

/-- Determinant of the simplex matrix whose first `n - 1` columns are `r e_j + t_j e_last`
and whose last column is `∑_{i ≠ last} y'_i e_i + t_y e_last`. -/
private lemma det_simplex_matrix {n : ℕ} (hn2 : 2 ≤ n) {r t_y : ℝ} (hr : r ≠ 0)
    (t_col y' : Fin n → ℝ) :
    let last : Fin n := ⟨n - 1, by omega⟩
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if j = last then (if i = last then t_y else y' i)
      else (if i = j then r else if i = last then t_col j else 0)
    M.det = r ^ (n - 1) * (t_y - ∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k) := by
  intro last M
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦
    if i = k then 1 else if i = last then -(t_col k / r) else 0
  have hE_low : E.IsLowerTriangular := by
    intro i k hik
    have hlt : i < k := hik
    have hne : i ≠ k := hlt.ne
    have hne_last : i ≠ last := by
      intro hEq
      have h1 : i.val < k.val := hlt
      have h2 : k.val < n := k.isLt
      have h3 : i.val = n - 1 := congrArg Fin.val hEq
      omega
    simp [E, hne, hne_last]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_low]
    simp [E]
  have hEM_ne : ∀ i j : Fin n, i ≠ last → (E * M) i j = M i j := by
    intro i j hi
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp [E]
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [E, hik, hi]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hEM_last_ne : ∀ j : Fin n, j ≠ last → (E * M) last j = 0 := by
    intro j hj
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hterm_last : E last last * M last j = t_col j := by
      simp [E, M, hj, hj.symm]
    have hsum : ∑ k ∈ Finset.univ.erase last, E last k * M k j = -t_col j := by
      rw [Finset.sum_eq_single j]
      · simp [E, M, hj, hj.symm]
        field_simp
      · intro k hk hkj
        have hkl : k ≠ last := (Finset.mem_erase.mp hk).1
        simp [E, M, hj, hkj, hkl]
      · intro hj'
        exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hj'
    rw [hterm_last, hsum, add_neg_cancel]
  have hEM_last_last :
      (E * M) last last = t_y - ∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hterm_last : E last last * M last last = t_y := by simp [E, M]
    have hsum : ∑ k ∈ Finset.univ.erase last, E last k * M k last =
        -(∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k ≠ last := (Finset.mem_erase.mp hk).1
      simp [E, M, hkl, hkl.symm]
    rw [hterm_last, hsum, sub_eq_add_neg]
  have hEM_up : (E * M).IsUpperTriangular := by
    intro i j hij
    have hlt : j < i := hij
    by_cases hi : i = last
    · subst hi
      exact hEM_last_ne j hlt.ne
    · rw [hEM_ne i j hi]
      have hj : j ≠ last := by
        intro hEq
        have h1 : j.val < i.val := hlt
        have h2 : i.val < n := i.isLt
        have h3 : j.val = n - 1 := congrArg Fin.val hEq
        omega
      simp [M, hj, hlt.ne', hi]
  have hdet_eq : M.det = (E * M).det := by rw [Matrix.det_mul, hE_det, one_mul]
  rw [hdet_eq, Matrix.det_of_isUpperTriangular hEM_up,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ last), hEM_last_last]
  have hprod : ∏ i ∈ Finset.univ.erase last, (E * M) i i = r ^ (n - 1) := by
    have hcongr : ∏ i ∈ Finset.univ.erase last, (E * M) i i =
        ∏ _i ∈ Finset.univ.erase last, r := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hil : i ≠ last := (Finset.mem_erase.mp hi).1
      rw [hEM_ne i i hil]
      simp [M, hil]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ last),
      Finset.card_fin]
  rw [hprod, mul_comm]

/-- Volume lower bound for the unit open simplex in any orthonormal basis `B` of `ℝⁿ`. -/
private lemma measure_open_simplex_ge {n : ℕ} (hn : 0 < n)
    (B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ n) ≤
      volume {w : EuclideanSpace ℝ (Fin n) |
        (∀ j, 0 < ⟪w, B j⟫_ℝ) ∧ ∑ j, ⟪w, B j⟫_ℝ < 1} := by
  let S_B : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | (∀ j, 0 < ⟪w, B j⟫_ℝ) ∧ ∑ j, ⟪w, B j⟫_ℝ < 1}
  let Q_pi : Set (Fin n → ℝ) := Set.univ.pi (fun _ ↦ Ioo (0 : ℝ) (1 / (n + 1 : ℝ)))
  let Q_E : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' Q_pi
  let Q_B : Set (EuclideanSpace ℝ (Fin n)) := B.repr ⁻¹' Q_E
  have hQ_sub : Q_B ⊆ S_B := by
    intro w hw
    have hcoord : ∀ j : Fin n, ⟪w, B j⟫_ℝ ∈ Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) := by
      intro j
      have hj := hw j (Set.mem_univ j)
      have hrepr : B.repr w j = ⟪w, B j⟫_ℝ := by
        rw [B.repr_apply_apply, real_inner_comm]
      simpa only [Q_B, Q_E, Q_pi, hrepr] using hj
    refine ⟨fun j ↦ (hcoord j).1, ?_⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ j : Fin n, ⟪w, B j⟫_ℝ < ∑ _j : Fin n, (1 / (n + 1 : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ (hcoord j).2)
    have hsum_eq : ∑ _j : Fin n, (1 / (n + 1 : ℝ)) = (n : ℝ) / (n + 1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
    have hlt1 : (n : ℝ) / (n + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact hsum_lt.trans (by rw [hsum_eq]; exact hlt1)
  have hQ_pi_meas : MeasurableSet Q_pi :=
    MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo)
  have hQ_E_meas : MeasurableSet Q_E :=
    (PiLp.volume_preserving_ofLp (Fin n)).measurable hQ_pi_meas
  have hvol_pi : volume Q_pi = ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ n) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hvol_E : volume Q_E = volume Q_pi :=
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hQ_pi_meas.nullMeasurableSet
  have hvol_B : volume Q_B = volume Q_E :=
    (B.repr.measurePreserving).measure_preimage hQ_E_meas.nullMeasurableSet
  calc ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ n) = volume Q_B := by rw [hvol_B, hvol_E, hvol_pi]
    _ ≤ volume S_B := measure_mono hQ_sub

/-- Orthogonal-projection norm identity used to express `∇ u y - p₀` as a normal multiple. -/
private lemma eq_inner_smul_of_forall_orth_zero {n : ℕ} {ν v : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (horth : ∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0) :
    v = ⟪v, ν⟫_ℝ • ν := by
  let w : EuclideanSpace ℝ (Fin n) := v - ⟪v, ν⟫_ℝ • ν
  have hν_self : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, hν_self, mul_one, sub_self]
  have hww : ⟪w, w⟫_ℝ = 0 := by
    have h1 := horth w hw_orth
    have h2 : ⟪ν, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_orth
    calc ⟪w, w⟫_ℝ = ⟪v, w⟫_ℝ - ⟪v, ν⟫_ℝ * ⟪ν, w⟫_ℝ := by
          dsimp only [w]; rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [h1, h2, mul_zero, sub_zero]
  have hw0 : w = 0 := inner_self_eq_zero.mp hww
  exact sub_eq_zero.mp hw0

/-! ### Quantitative boundary separation lower bound (`ũ(y) ≥ c_sep * d(y)⁴`) -/

/-- **Quantitative boundary separation lower bound** (`n ≥ 2`): for every boundary point
`z₀ ∈ frontier Ω` with canonical maximal supporting plane `p₀` and every interior point `y ∈ Ω`,
`u y - φ z₀ - ⟪p₀, y - z₀⟫ ≥ c_sep * (infDist y (frontier Ω)) ^ 4`. -/
theorem boundary_separation_lower_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ : ℝ}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ c_sep : ℝ, 0 < c_sep ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
        {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ closure Ω, ‖G x‖ ≤ Mφ) →
        (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
          |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ| ≤ (Mφ / 2) * ‖x - x₀‖ ^ 2) →
        ∀ z₀ ∈ frontier Ω,
          let ν := innerNormal ρ z₀
          let p₀' := G z₀ - ⟪G z₀, ν⟫_ℝ • ν
          let a₀ := sSup {a : ℝ | ∀ x ∈ closure Ω, φ z₀ + ⟪p₀' + a • ν, x - z₀⟫_ℝ ≤ u x}
          let p₀ := p₀' + a₀ • ν
          ∀ y ∈ Ω,
            c_sep * (Metric.infDist y (frontier Ω)) ^ 4 ≤ u y - φ z₀ - ⟪p₀, y - z₀⟫_ℝ := by
  classical
  have hn : 0 < n := by omega
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hgrad_le_fr : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁ := fun x hx ↦
    hgrad_le x (frontier_subset_closure hx)
  obtain ⟨A, _, _, L₀, hA, _, _, hL₀, hgb⟩ :=
    global_barriers_and_gradient_bound hn hopen hbdd hne hconv hW hclW hρ2
      hc hD_Ω hM₁ hLam hMφ hfr hhess hdiam hgrad_le
  obtain ⟨r_Ω, C_Ω_g, _, hr_Ω, hC_Ω_g, _, hgraph⟩ :=
    domain_boundary_graph hopen hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hgrad_ge hgrad_le_fr hderiv_le
  obtain ⟨C_vol, hvol_est⟩ :=
    TauCeti.exists_mul_measure_sq_le_mul_ofReal_pow (E := EuclideanSpace ℝ (Fin n)) volume
  let κ_Ω : ℝ := c / (2 * M₁)
  have hκ_pos : 0 < κ_Ω := by positivity
  let A_sup : ℝ := max (Mφ + (Mφ / 2) * κ_Ω⁻¹ + A * M₁) L₀
  have hA_sup : 0 < A_sup := lt_of_lt_of_le hL₀ (le_max_right _ _)
  let r_g : ℝ := min 1 r_Ω
  have hr_g_pos : 0 < r_g := lt_min one_pos hr_Ω
  let C_Q : ℝ := (Mφ / 2) * (1 + C_Ω_g) ^ 2 + C_Ω_g * (2 * Mφ + A_sup) + 1
  have hC_Q_pos : 0 < C_Q := by positivity
  let c_cap : ℝ := min (r_g / D_Ω) (1 / (2 * (n : ℝ) * C_Ω_g * D_Ω))
  have hc_cap_pos : 0 < c_cap := by positivity
  let c_branch1 : ℝ := C_Q * c_cap ^ 2 * κ_Ω ^ 2
  have hc_b1_pos : 0 < c_branch1 := by positivity
  let denom : ℝ :=
    4 * (n + 1 : ℝ) ^ (2 * n) * C_Q ^ (n - 1) * ((C_vol : ℝ) + 1) * (2 : ℝ) ^ n
  have hdenom_pos : 0 < denom := by positivity
  let c_branch2 : ℝ := lam * κ_Ω ^ 2 / denom
  have hc_b2_pos : 0 < c_branch2 := div_pos (by positivity) hdenom_pos
  let c_sep : ℝ := min c_branch1 c_branch2
  have hc_sep_pos : 0 < c_sep := lt_min hc_b1_pos hc_b2_pos
  refine ⟨c_sep, hc_sep_pos, ?_⟩
  intro u φ G hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry hG_bd hφ_tay2 z₀ hz₀
    ν p₀' a₀ p₀ y hy
  have hgb_u := hgb hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2) hφ_c hφ_cd hφ_b hbdry
  have hplane := exists_maximal_boundary_support_plane hconv hW hclW hρ2 hsign hfr hhess hballW
    hc hδ_W hm_ρ hM₁ hM₂ hMφ hA hgrad_ge hgrad_le_fr
    (fun a ha b hb ↦ (hderiv_le a ha b hb).2.1)
    hG_bd hφ_tay2 (fun x hx ↦ (hgb_u.1 x hx).1) hgb_u.2.2.2 hbdry hz₀
  have hgrad0 : ∇ ρ z₀ ≠ 0 := (hfr z₀ hz₀).2
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal hgrad0
  let util : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - φ z₀ - ⟪p₀, x - z₀⟫_ℝ
  change c_sep * (Metric.infDist y (frontier Ω)) ^ 4 ≤ util y
  have hutil_x₀ : util z₀ = 0 := by simp [util, hbdry hz₀]
  have hutil_nn : ∀ x ∈ closure Ω, 0 ≤ util x := fun x hx ↦ by
    have h0 : φ z₀ + ⟪p₀, x - z₀⟫_ℝ ≤ u x := hplane.2.2.2.1 x hx
    dsimp only [util]; linarith only [h0]
  have hutil_conv : ConvexOn ℝ (closure Ω) util := by
    have hu_cl_conv : ConvexOn ℝ (closure Ω) u :=
      convexOn_closure_of_convexOn_continuousOn hconv hu_conv hu_c
    refine ⟨hconv.closure, fun x hx z hz a b ha hb hab ↦ ?_⟩
    have h1 := hu_cl_conv.2 hx hz ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    dsimp only [util]
    have hlin : a • x + b • z - z₀ = a • (x - z₀) + b • (z - z₀) := by
      calc a • x + b • z - z₀ = a • x + b • z - (a + b) • z₀ := by rw [hab, one_smul]
        _ = a • (x - z₀) + b • (z - z₀) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hφab : (a + b) * φ z₀ = φ z₀ := by rw [hab, one_mul]
    linarith only [h1, hφab]
  have hy_ne : y ≠ z₀ := fun hEq ↦ hz₀.2 (by rw [hopen.interior_eq, ← hEq]; exact hy)
  have hδ_pos : 0 < util y := by
    have hstrict := strict_convexity_at_boundary hn hopen hbdd hne hconv hW hclW hρ3
      hsign hfr hhess hballW hc hδ_W hm_ρ hM₁ hM₂ hM₃ hlam hlamLam hMφ
      hgrad_ge hgrad_le_fr hderiv_le hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
      hz₀ hplane.2.2.2.1 y (subset_closure hy) hy_ne
    dsimp only [util]; linarith only [hstrict]
  let δ : ℝ := util y
  let d : ℝ := Metric.infDist y (frontier Ω)
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hd_le_dist : d ≤ ‖y - z₀‖ := by
    simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem hz₀
  let t_y : ℝ := ⟪y - z₀, ν⟫_ℝ
  have hqc_y := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess
    hgrad_le_fr hz₀ (subset_closure hy)
  have hty_ge_d2 : κ_Ω * d ^ 2 ≤ t_y := by
    have h1 : κ_Ω * ‖y - z₀‖ ^ 2 ≤ t_y := hqc_y.1
    have h2 : d ^ 2 ≤ ‖y - z₀‖ ^ 2 := by nlinarith only [hd_nn, hd_le_dist]
    nlinarith only [h1, h2, hκ_pos]
  have hty_pos : 0 < t_y := by
    have h1 : κ_Ω * ‖y - z₀‖ ^ 2 ≤ t_y := hqc_y.1
    have hyn : 0 < ‖y - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
    nlinarith only [h1, hκ_pos, sq_pos_of_pos hyn]
  have hty_le_D : t_y ≤ D_Ω := by
    have h1 := (le_abs_self t_y).trans (abs_real_inner_le_norm (y - z₀) ν)
    rw [hν_norm, mul_one] at h1
    exact h1.trans (hdiam y (subset_closure hy) z₀ (frontier_subset_closure hz₀))
  -- Quadratic upper bound for `util` on the boundary graph `q(w) = z₀ + w + t_w • ν`.
  have hq_quad : ∀ (w : EuclideanSpace ℝ (Fin n)), ⟪w, ν⟫_ℝ = 0 → ‖w‖ ≤ r_g →
      ∃ t_w : ℝ,
        z₀ + w + t_w • ν ∈ frontier Ω ∧ 0 ≤ t_w ∧ t_w ≤ C_Ω_g * ‖w‖ ^ 2 ∧
        util (z₀ + w + t_w • ν) ≤ C_Q * ‖w‖ ^ 2 := by
    intro w hw_orth hw_rg
    have hw_1 : ‖w‖ ≤ 1 := hw_rg.trans (min_le_left _ _)
    have hw_rΩ : ‖w‖ ≤ r_Ω := hw_rg.trans (min_le_right _ _)
    obtain ⟨t_w, hq_fr, htw_lo, htw_hi, _⟩ := hgraph hz₀ hw_orth hw_rΩ
    have htw_nn : 0 ≤ t_w := le_trans (mul_nonneg hκ_pos.le (sq_nonneg _)) htw_lo
    let q : EuclideanSpace ℝ (Fin n) := z₀ + w + t_w • ν
    have hsub : q - z₀ = w + t_w • ν := by dsimp only [q]; abel
    have hq_norm : ‖q - z₀‖ ≤ (1 + C_Ω_g) * ‖w‖ := by
      have htw_lin : t_w ≤ C_Ω_g * ‖w‖ := by
        calc t_w ≤ C_Ω_g * ‖w‖ ^ 2 := htw_hi
          _ = C_Ω_g * (‖w‖ * ‖w‖) := by ring
          _ ≤ C_Ω_g * (1 * ‖w‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_1 (norm_nonneg _))
                hC_Ω_g.le
          _ = C_Ω_g * ‖w‖ := by ring
      calc ‖q - z₀‖ = ‖w + t_w • ν‖ := by rw [hsub]
        _ ≤ ‖w‖ + ‖t_w • ν‖ := norm_add_le _ _
        _ = ‖w‖ + t_w := by rw [norm_smul, Real.norm_of_nonneg htw_nn, hν_norm, mul_one]
        _ ≤ (1 + C_Ω_g) * ‖w‖ := by linarith only [htw_lin]
    have htay := (abs_le.mp (hφ_tay2 q (frontier_subset_closure hq_fr) z₀
      (frontier_subset_closure hz₀))).2
    have hagree : ⟪p₀, w⟫_ℝ = ⟪G z₀, w⟫_ℝ := hplane.2.2.1 w hw_orth
    have hdiff_in : ⟪G z₀, q - z₀⟫_ℝ - ⟪p₀, q - z₀⟫_ℝ = t_w * ⟪G z₀ - p₀, ν⟫_ℝ := by
      rw [hsub, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hagree, inner_sub_left]
      ring
    have hp₀_norm : ‖p₀‖ ≤ Mφ + A_sup := hplane.2.1
    have hG_norm : ‖G z₀‖ ≤ Mφ := hG_bd z₀ (frontier_subset_closure hz₀)
    have hcoeff_bd : ⟪G z₀ - p₀, ν⟫_ℝ ≤ 2 * Mφ + A_sup := by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (G z₀ - p₀) ν)
      rw [hν_norm, mul_one] at h1
      have h2 : ‖G z₀ - p₀‖ ≤ ‖G z₀‖ + ‖p₀‖ := norm_sub_le _ _
      linarith only [h1, h2, hG_norm, hp₀_norm]
    have hq_sq : ‖q - z₀‖ ^ 2 ≤ (1 + C_Ω_g) ^ 2 * ‖w‖ ^ 2 := by
      have h1 : ‖q - z₀‖ ^ 2 ≤ ((1 + C_Ω_g) * ‖w‖) ^ 2 :=
        by nlinarith only [hq_norm, norm_nonneg (q - z₀)]
      linarith only [h1]
    have hutil_q : util q ≤ C_Q * ‖w‖ ^ 2 := by
      have huq : u q = φ q := hbdry hq_fr
      have h1 : util q = (φ q - φ z₀ - ⟪G z₀, q - z₀⟫_ℝ) + t_w * ⟪G z₀ - p₀, ν⟫_ℝ := by
        dsimp only [util]; rw [huq]; linarith only [hdiff_in]
      have h2 : t_w * ⟪G z₀ - p₀, ν⟫_ℝ ≤ C_Ω_g * (2 * Mφ + A_sup) * ‖w‖ ^ 2 := by
        calc t_w * ⟪G z₀ - p₀, ν⟫_ℝ ≤ t_w * (2 * Mφ + A_sup) :=
              mul_le_mul_of_nonneg_left hcoeff_bd htw_nn
          _ ≤ (C_Ω_g * ‖w‖ ^ 2) * (2 * Mφ + A_sup) :=
              mul_le_mul_of_nonneg_right htw_hi (by positivity)
          _ = C_Ω_g * (2 * Mφ + A_sup) * ‖w‖ ^ 2 := by ring
      have h3 : (Mφ / 2) * ‖q - z₀‖ ^ 2 ≤ (Mφ / 2) * (1 + C_Ω_g) ^ 2 * ‖w‖ ^ 2 := by
        nlinarith only [hq_sq, hMφ]
      have h4 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
      dsimp only [C_Q]
      linarith only [h1, htay, h2, h3, h4]
    exact ⟨t_w, hq_fr, htw_nn, htw_hi, hutil_q⟩
  -- Compare `δ` against the threshold `C_Q * r_cap ^ 2`.
  let r_cap : ℝ := min r_g (t_y / (2 * (n : ℝ) * C_Ω_g * D_Ω))
  have hr_cap_ge : c_cap * t_y ≤ r_cap := by
    refine le_min ?_ ?_
    · calc c_cap * t_y
          ≤ (r_g / D_Ω) * t_y := mul_le_mul_of_nonneg_right (min_le_left _ _) hty_pos.le
        _ ≤ (r_g / D_Ω) * D_Ω := mul_le_mul_of_nonneg_left hty_le_D (by positivity)
        _ = r_g := div_mul_cancel₀ r_g hD_Ω.ne'
    · calc c_cap * t_y ≤ (1 / (2 * (n : ℝ) * C_Ω_g * D_Ω)) * t_y :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hty_pos.le
        _ = t_y / (2 * (n : ℝ) * C_Ω_g * D_Ω) := by ring
  by_cases hbig : C_Q * r_cap ^ 2 ≤ δ
  · have hty2_ge : κ_Ω ^ 2 * d ^ 4 ≤ t_y ^ 2 := by
      have h1 : (κ_Ω * d ^ 2) ^ 2 ≤ t_y ^ 2 := pow_le_pow_left₀ (by positivity) hty_ge_d2 2
      linarith only [h1]
    have hrcap2_ge : c_cap ^ 2 * t_y ^ 2 ≤ r_cap ^ 2 := by
      have h1 : (c_cap * t_y) ^ 2 ≤ r_cap ^ 2 := pow_le_pow_left₀ (by positivity) hr_cap_ge 2
      linarith only [h1]
    calc c_sep * d ^ 4 ≤ c_branch1 * d ^ 4 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = C_Q * (c_cap ^ 2 * (κ_Ω ^ 2 * d ^ 4)) := by dsimp only [c_branch1]; ring
      _ ≤ C_Q * (c_cap ^ 2 * t_y ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hty2_ge (sq_nonneg _)) hC_Q_pos.le
      _ ≤ C_Q * r_cap ^ 2 := mul_le_mul_of_nonneg_left hrcap2_ge hC_Q_pos.le
      _ ≤ δ := hbig
  · push Not at hbig
    -- Small-`δ` regime: build the `n`-simplex with tangential radius `r = √(δ / C_Q) < r_cap`.
    let r : ℝ := Real.sqrt (δ / C_Q)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hδ_pos hC_Q_pos)
    have hr_sq : r ^ 2 = δ / C_Q := Real.sq_sqrt (div_pos hδ_pos hC_Q_pos).le
    have hr_lt_cap : r < r_cap := by
      have hrcap_pos : 0 < r_cap := lt_of_lt_of_le (mul_pos hc_cap_pos hty_pos) hr_cap_ge
      have hsq : r ^ 2 < r_cap ^ 2 := by rw [hr_sq, div_lt_iff₀ hC_Q_pos]; linarith only [hbig]
      nlinarith only [hsq, hr_pos, hrcap_pos]
    have hr_le_rg : r ≤ r_g := hr_lt_cap.le.trans (min_le_left _ _)
    have hr_le_ty : r ≤ t_y / (2 * (n : ℝ) * C_Ω_g * D_Ω) :=
      hr_lt_cap.le.trans (min_le_right _ _)
    -- Extend `{ν}` to an orthonormal basis `B` with `B last = ν`.
    let last : Fin n := ⟨n - 1, by omega⟩
    let s : Set (Fin n) := {last}
    let v0 : Fin n → EuclideanSpace ℝ (Fin n) := fun _ ↦ ν
    have horth : Orthonormal ℝ (s.domRestrict v0) := by
      refine ⟨fun ⟨i, _⟩ ↦ by simpa [v0] using hν_norm, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
      exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp hi).trans
        (Set.mem_singleton_iff.mp hj).symm)) hij
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
    obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
    have hBlast : B last = ν := hB last (Set.mem_singleton last)
    -- Lift `r • B j` (`j ≠ last`) to boundary points `q_j = z₀ + r • B j + t_col j • ν`.
    have hlift : ∀ j : Fin n, ∃ t_j : ℝ,
        j ≠ last →
          z₀ + r • B j + t_j • ν ∈ frontier Ω ∧ 0 ≤ t_j ∧ t_j ≤ C_Ω_g * r ^ 2 ∧
          util (z₀ + r • B j + t_j • ν) ≤ δ := by
      intro j
      by_cases hj : j = last
      · exact ⟨0, fun h ↦ absurd hj h⟩
      · have horth_j : ⟪r • B j, ν⟫_ℝ = 0 := by
          rw [real_inner_smul_left, ← hBlast, B.orthonormal.2 hj, mul_zero]
        have hnorm_j : ‖r • B j‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, B.orthonormal.1 j, mul_one]
        obtain ⟨t_j, hq_fr, ht_nn, ht_hi, hu_bd⟩ := hq_quad (r • B j) horth_j (by rwa [hnorm_j])
        rw [hnorm_j] at ht_hi hu_bd
        have hCQr2 : C_Q * r ^ 2 = δ := by rw [hr_sq]; field_simp
        exact ⟨t_j, fun _ ↦ ⟨hq_fr, ht_nn, ht_hi, by linarith only [hu_bd, hCQr2]⟩⟩
    choose t_col ht_col using hlift
    let q_vert : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
      if j = last then y else z₀ + r • B j + t_col j • ν
    -- Build the linear map `L` sending `B j ↦ q_vert j - z₀`.
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      B.toBasis.constr ℝ (fun j ↦ q_vert j - z₀)
    have hLB : ∀ j, L (B j) = q_vert j - z₀ := fun j ↦ by
      change B.toBasis.constr ℝ (fun k ↦ q_vert k - z₀) (B.toBasis j) = _
      exact Module.Basis.constr_basis B.toBasis ℝ (fun k ↦ q_vert k - z₀) j
    -- Compute `L.det` via `det_simplex_matrix`.
    let y' : Fin n → ℝ := fun i ↦ ⟪y - z₀, B i⟫_ℝ
    have hM_eq : LinearMap.toMatrix B.toBasis B.toBasis L = Matrix.of fun i j ↦
        if j = last then (if i = last then t_y else y' i)
        else (if i = j then r else if i = last then t_col j else 0) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hLB j,
        OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply, real_inner_comm]
      by_cases hj : j = last
      · simp only [hj, ↓reduceIte, q_vert, Matrix.of_apply]
        by_cases hi : i = last
        · simp [hi, hBlast, t_y]
        · simp [hi, y']
      · simp only [hj, ↓reduceIte, q_vert, Matrix.of_apply]
        have hsub : z₀ + r • B j + t_col j • ν - z₀ = r • B j + t_col j • B last := by
          rw [hBlast]; abel
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        by_cases hij : i = j
        · subst hij
          rw [B.orthonormal.2 (Ne.symm hj), mul_zero, add_zero, real_inner_self_eq_norm_sq,
            B.orthonormal.1 i]
          simp
        · by_cases hi : i = last
          · subst hi
            rw [B.orthonormal.2 hj, mul_zero, zero_add, real_inner_self_eq_norm_sq,
              B.orthonormal.1 last]
            simp [hij]
          · rw [B.orthonormal.2 (Ne.symm hij), B.orthonormal.2 (Ne.symm hi)]
            simp [hij, hi]
    have hL_det_eq : L.det =
        r ^ (n - 1) * (t_y - ∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k) := by
      rw [← LinearMap.det_toMatrix B.toBasis L, hM_eq]
      exact det_simplex_matrix hn2 hr_pos.ne' t_col y'
    have hsum_err : ∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k ≤ t_y / 2 := by
      have hterm : ∀ k ∈ Finset.univ.erase last,
          (t_col k / r) * y' k ≤ C_Ω_g * r * D_Ω := by
        intro k hk
        have hkl : k ≠ last := (Finset.mem_erase.mp hk).1
        have htk := ht_col k hkl
        have htr : t_col k / r ≤ C_Ω_g * r := by
          rw [div_le_iff₀ hr_pos]; nlinarith only [htk.2.2.1]
        have htr_nn : 0 ≤ t_col k / r := div_nonneg htk.2.1 hr_pos.le
        have hyk : y' k ≤ D_Ω := by
          have h1 := (le_abs_self (y' k)).trans (abs_real_inner_le_norm (y - z₀) (B k))
          rw [B.orthonormal.1 k, mul_one] at h1
          exact h1.trans (hdiam y (subset_closure hy) z₀ (frontier_subset_closure hz₀))
        calc (t_col k / r) * y' k ≤ (t_col k / r) * D_Ω := mul_le_mul_of_nonneg_left hyk htr_nn
          _ ≤ (C_Ω_g * r) * D_Ω := mul_le_mul_of_nonneg_right htr hD_Ω.le
          _ = C_Ω_g * r * D_Ω := by ring
      calc ∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k
          ≤ ∑ _k ∈ Finset.univ.erase last, (C_Ω_g * r * D_Ω) := Finset.sum_le_sum hterm
        _ = ((n - 1 : ℕ) : ℝ) * (C_Ω_g * r * D_Ω) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
              Finset.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (C_Ω_g * r * D_Ω) := by
            have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ t_y / 2 := by
            have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ) * C_Ω_g * D_Ω)).mp hr_le_ty
            linarith only [h1]
    have hL_det_ge : (1 / 2) * t_y * r ^ (n - 1) ≤ L.det := by
      rw [hL_det_eq]
      have h1 : (1 / 2) * t_y ≤ t_y - ∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k := by
        linarith only [hsum_err]
      calc (1 / 2) * t_y * r ^ (n - 1) = r ^ (n - 1) * ((1 / 2) * t_y) := by ring
        _ ≤ r ^ (n - 1) * (t_y - ∑ k ∈ Finset.univ.erase last, (t_col k / r) * y' k) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hr_pos.le _)
    have hL_det_pos : 0 < L.det := lt_of_lt_of_le (by positivity) hL_det_ge
    -- Define the open sublevel set `G_δ = {x ∈ Ω | util x < 2 * δ}` and verify `z₀ + L(S_B) ⊆ G_δ`.
    let G_δ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | util x < 2 * δ}
    let S_B : Set (EuclideanSpace ℝ (Fin n)) :=
      {w | (∀ j, 0 < ⟪w, B j⟫_ℝ) ∧ ∑ j, ⟪w, B j⟫_ℝ < 1}
    have himg_sub : (fun w ↦ z₀ + w) '' (L '' S_B) ⊆ G_δ := by
      rintro _ ⟨_, ⟨w, ⟨hw_pos, hw_sum⟩, rfl⟩, rfl⟩
      let ξ : Fin n → ℝ := fun j ↦ ⟪w, B j⟫_ℝ
      have hLw : L w = ∑ j : Fin n, ξ j • (q_vert j - z₀) := by
        have hw_repr : w = ∑ j : Fin n, ξ j • B j := by
          have h1 := (B.sum_repr' w).symm
          refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [real_inner_comm]
        conv_lhs => rw [hw_repr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hLB j]
      let ξ₀ : ℝ := 1 - ∑ j : Fin n, ξ j
      have hξ₀_pos : 0 < ξ₀ := sub_pos.mpr hw_sum
      let α : ℝ := ξ last
      have hα_pos : 0 < α := hw_pos last
      have hα_lt1 : α < 1 := by
        have h1 : α ≤ ∑ j : Fin n, ξ j :=
          Finset.single_le_sum (fun j _ ↦ (hw_pos j).le) (Finset.mem_univ last)
        linarith only [h1, hw_sum]
      have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
      have h1mα_eq : ξ₀ + ∑ j ∈ Finset.univ.erase last, ξ j = 1 - α := by
        have h1 := Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ last)
        dsimp only [ξ₀, α]; linarith only [h1]
      let x_cl : EuclideanSpace ℝ (Fin n) :=
        (1 - α)⁻¹ • (ξ₀ • z₀ + ∑ j ∈ Finset.univ.erase last, ξ j • q_vert j)
      have hx_cl_mem : x_cl ∈ closure Ω := by
        have hsum_w : (ξ₀ / (1 - α)) + ∑ j ∈ Finset.univ.erase last, (ξ j / (1 - α)) = 1 := by
          rw [← Finset.sum_div, ← add_div, h1mα_eq, div_self h1mα_pos.ne']
        have hx_cl_eq : x_cl = (ξ₀ / (1 - α)) • z₀ +
            ∑ j ∈ Finset.univ.erase last, (ξ j / (1 - α)) • q_vert j := by
          dsimp only [x_cl]
          rw [smul_add, smul_smul, Finset.smul_sum]
          congr 1
          · rw [div_eq_inv_mul]
          · refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul]
        rw [hx_cl_eq]
        let s_wt : Fin n → ℝ := fun j ↦ if j = last then ξ₀ / (1 - α) else ξ j / (1 - α)
        let pts : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
          if j = last then z₀ else q_vert j
        have hrepr : (ξ₀ / (1 - α)) • z₀ +
            ∑ j ∈ Finset.univ.erase last, (ξ j / (1 - α)) • q_vert j =
            ∑ j : Fin n, s_wt j • pts j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          congr 1
          · simp [s_wt, pts]
          · refine Finset.sum_congr rfl fun j hj ↦ by
              have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
              simp [s_wt, pts, hjl]
        rw [hrepr]
        refine hconv.closure.sum_mem (fun j _ ↦ ?_) ?_ (fun j _ ↦ ?_)
        · by_cases hj : j = last
          · simp only [s_wt, hj, ↓reduceIte]; exact div_nonneg hξ₀_pos.le h1mα_pos.le
          · simp only [s_wt, hj, ↓reduceIte]; exact div_nonneg (hw_pos j).le h1mα_pos.le
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have h1 : s_wt last = ξ₀ / (1 - α) := by simp [s_wt]
          have h2 : ∑ j ∈ Finset.univ.erase last, s_wt j =
              ∑ j ∈ Finset.univ.erase last, (ξ j / (1 - α)) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
              simp [s_wt, hjl]
          rw [h1, h2, hsum_w]
        · by_cases hj : j = last
          · simp only [pts, hj, ↓reduceIte]; exact frontier_subset_closure hz₀
          · simp only [pts, q_vert, hj, ↓reduceIte]
            exact frontier_subset_closure (ht_col j hj).1
      have hcombo : z₀ + L w = (1 - α) • x_cl + α • y := by
        have hsum_split : ∑ j : Fin n, ξ j • (q_vert j - z₀) =
            α • (y - z₀) + ∑ j ∈ Finset.univ.erase last, ξ j • (q_vert j - z₀) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          simp [q_vert, α]
        have hsum_sub : ∑ j ∈ Finset.univ.erase last, ξ j • (q_vert j - z₀) =
            (∑ j ∈ Finset.univ.erase last, ξ j • q_vert j) -
            (∑ j ∈ Finset.univ.erase last, ξ j) • z₀ := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have h1mα_xcl : (1 - α) • x_cl =
            ξ₀ • z₀ + ∑ j ∈ Finset.univ.erase last, ξ j • q_vert j := by
          dsimp only [x_cl]; rw [smul_smul, mul_inv_cancel₀ h1mα_pos.ne', one_smul]
        rw [hLw, hsum_split, hsum_sub, h1mα_xcl]
        have hcoeff_z0 : (1 : ℝ) - α - ∑ j ∈ Finset.univ.erase last, ξ j = ξ₀ := by
          linarith only [h1mα_eq]
        calc z₀ + (α • (y - z₀) + ((∑ j ∈ Finset.univ.erase last, ξ j • q_vert j) -
              (∑ j ∈ Finset.univ.erase last, ξ j) • z₀))
            = (1 - α - ∑ j ∈ Finset.univ.erase last, ξ j) • z₀ +
              (∑ j ∈ Finset.univ.erase last, ξ j • q_vert j) + α • y := by module
          _ = (ξ₀ • z₀ + ∑ j ∈ Finset.univ.erase last, ξ j • q_vert j) + α • y := by
              rw [hcoeff_z0]
      have hzLw_Ω : z₀ + L w ∈ Ω := by
        rw [hcombo]
        exact combo_mem_open_convex_of_mem_closure hopen hconv hx_cl_mem hy hα_pos hα_lt1.le
      have hutil_xcl : util x_cl ≤ ((∑ j ∈ Finset.univ.erase last, ξ j) / (1 - α)) * δ := by
        let s_wt : Fin n → ℝ := fun j ↦ if j = last then ξ₀ / (1 - α) else ξ j / (1 - α)
        let pts : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
          if j = last then z₀ else q_vert j
        have hx_cl_eq : x_cl = ∑ j : Fin n, s_wt j • pts j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          dsimp only [x_cl]
          rw [smul_add, smul_smul, Finset.smul_sum]
          congr 1
          · simp [s_wt, pts, div_eq_inv_mul]
          · refine Finset.sum_congr rfl fun j hj ↦ by
              have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
              simp [s_wt, pts, hjl, smul_smul, div_eq_inv_mul]
        rw [hx_cl_eq]
        have hmap := hutil_conv.map_sum_le (t := Finset.univ) (w := s_wt) (p := pts)
          (fun j _ ↦ by
            by_cases hj : j = last
            · simp only [s_wt, hj, ↓reduceIte]; exact div_nonneg hξ₀_pos.le h1mα_pos.le
            · simp only [s_wt, hj, ↓reduceIte]; exact div_nonneg (hw_pos j).le h1mα_pos.le)
          (by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
            have h1 : s_wt last = ξ₀ / (1 - α) := by simp [s_wt]
            have h2 : ∑ j ∈ Finset.univ.erase last, s_wt j =
                ∑ j ∈ Finset.univ.erase last, (ξ j / (1 - α)) :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
                simp [s_wt, hjl]
            rw [h1, h2, ← Finset.sum_div, ← add_div, h1mα_eq, div_self h1mα_pos.ne'])
          (fun j _ ↦ by
            by_cases hj : j = last
            · simp only [pts, hj, ↓reduceIte]; exact frontier_subset_closure hz₀
            · simp only [pts, q_vert, hj, ↓reduceIte]
              exact frontier_subset_closure (ht_col j hj).1)
        have hsum_bd : ∑ j : Fin n, s_wt j * util (pts j) ≤
            ((∑ j ∈ Finset.univ.erase last, ξ j) / (1 - α)) * δ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have hlast0 : s_wt last * util (pts last) = 0 := by simp [pts, hutil_x₀]
          rw [hlast0, zero_add, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
          simp only [s_wt, pts, q_vert, hjl, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (ht_col j hjl).2.2.2
            (div_nonneg (hw_pos j).le h1mα_pos.le)
        exact hmap.trans hsum_bd
      have hutil_lt : util (z₀ + L w) < 2 * δ := by
        rw [hcombo]
        have h1 := hutil_conv.2 hx_cl_mem (subset_closure hy) h1mα_pos.le hα_pos.le
          (sub_add_cancel 1 α)
        simp only [smul_eq_mul] at h1
        have h2 : (1 - α) * util x_cl ≤ (∑ j ∈ Finset.univ.erase last, ξ j) * δ := by
          calc (1 - α) * util x_cl
              ≤ (1 - α) * (((∑ j ∈ Finset.univ.erase last, ξ j) / (1 - α)) * δ) :=
                mul_le_mul_of_nonneg_left hutil_xcl h1mα_pos.le
            _ = (∑ j ∈ Finset.univ.erase last, ξ j) * δ := by field_simp
        have hsum_all : (∑ j ∈ Finset.univ.erase last, ξ j) + α = ∑ j : Fin n, ξ j := by
          have := Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ last)
          dsimp only [α]; linarith only [this]
        have hutil_y : util y = δ := rfl
        rw [hutil_y] at h1
        nlinarith only [h1, h2, hsum_all, hw_sum, hδ_pos]
      exact ⟨hzLw_Ω, hutil_lt⟩
    -- Volume lower bound for `G_δ`.
    let V : ℝ := (1 / 2) * t_y * r ^ (n - 1) * (1 / (n + 1 : ℝ)) ^ n
    have hV_pos : 0 < V := by positivity
    have hvol_G : ENNReal.ofReal V ≤ volume G_δ := by
      have hS_vol := measure_open_simplex_ge hn B
      have hL_vol : volume ((fun w ↦ z₀ + w) '' (L '' S_B)) =
          ENNReal.ofReal |L.det| * volume S_B := by
        rw [Set.image_add_left, measure_preimage_add volume (-z₀) (L '' S_B),
          MeasureTheory.Measure.addHaar_image_linearMap volume L S_B]
      calc ENNReal.ofReal V
          = ENNReal.ofReal ((1 / 2) * t_y * r ^ (n - 1)) *
              ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ n) := by
            dsimp only [V]; rw [ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal |L.det| * volume S_B := by
            refine mul_le_mul' ?_ hS_vol
            exact ENNReal.ofReal_le_ofReal (hL_det_ge.trans (le_abs_self _))
        _ = volume ((fun w ↦ z₀ + w) '' (L '' S_B)) := hL_vol.symm
        _ ≤ volume G_δ := measure_mono himg_sub
    -- Apply `TauCeti.exists_mul_measure_sq_le_mul_ofReal_pow` to `v = util - 2 * δ` on `G_δ`.
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ util x - 2 * δ
    have hutil_cont : ContinuousOn util (closure Ω) :=
      (hu_c.sub continuousOn_const).sub
        (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
    have hG_open : IsOpen G_δ := by
      have hEq : G_δ = Ω ∩ util ⁻¹' Iio (2 * δ) := rfl
      rw [hEq]
      exact (hutil_cont.mono subset_closure).isOpen_inter_preimage hopen isOpen_Iio
    have hG_bdd : Bornology.IsBounded G_δ := hbdd.subset (fun _ hx ↦ hx.1)
    have hG_conv : Convex ℝ G_δ := by
      intro x hx z hz a b ha hb hab
      refine ⟨hconv hx.1 hz.1 ha hb hab, ?_⟩
      have h1 := hutil_conv.2 (subset_closure hx.1) (subset_closure hz.1) ha hb hab
      simp only [smul_eq_mul] at h1
      have h2 : a * util x + b * util z < 2 * δ := by
        rcases ha.eq_or_lt with rfl | ha'
        · have hb1 : b = 1 := by linarith only [hab]
          subst hb1; linarith only [hz.2]
        · have hax : a * util x < a * (2 * δ) := mul_lt_mul_of_pos_left hx.2 ha'
          have hbz : b * util z ≤ b * (2 * δ) := mul_le_mul_of_nonneg_left hz.2.le hb
          have hsum : (a + b) * (2 * δ) = 2 * δ := by rw [hab, one_mul]
          linarith only [hax, hbz, hsum]
      linarith only [h1, h2]
    have hv_conv : ConvexOn ℝ G_δ v := by
      refine ⟨hG_conv, fun x hx z hz a b ha hb hab ↦ ?_⟩
      have h1 := hutil_conv.2 (subset_closure hx.1) (subset_closure hz.1) ha hb hab
      simp only [smul_eq_mul] at h1 ⊢
      dsimp only [v]
      have hsum : (a + b) * (2 * δ) = 2 * δ := by rw [hab, one_mul]
      linarith only [h1, hsum]
    have hclG_sub : closure G_δ ⊆ closure Ω := closure_mono (fun _ hx ↦ hx.1)
    have hv_cont : ContinuousOn v (closure G_δ) :=
      (hutil_cont.mono hclG_sub).sub continuousOn_const
    have hv_fr : ∀ x ∈ frontier G_δ, v x ≤ 0 := by
      intro x hx
      obtain ⟨seq, hseqG, hlim⟩ := mem_closure_iff_seq_limit.mp hx.1
      have hv_lim : Tendsto (v ∘ seq) atTop (𝓝 (v x)) :=
        (hv_cont x hx.1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (Eventually.of_forall fun k ↦ subset_closure (hseqG k)))
      exact le_of_tendsto hv_lim (Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_apply, v]; linarith only [(hseqG k).2])
    have hv_low : ∀ x ∈ G_δ, -(2 * δ) ≤ v x := fun x hx ↦ by
      have h0 := hutil_nn x (subset_closure hx.1)
      dsimp only [v]; linarith only [h0]
    have hv_cd : ContDiffOn ℝ 2 v G_δ := by
      have hu_cd_G : ContDiffOn ℝ 2 u G_δ := hu_cd.mono (fun _ hx ↦ hx.1)
      have haff : ContDiffOn ℝ 2
          (fun x : EuclideanSpace ℝ (Fin n) ↦ φ z₀ + ⟪p₀, x - z₀⟫_ℝ + 2 * δ) G_δ := by
        have hlin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪p₀, x - z₀⟫_ℝ) :=
          ContDiff.inner ℝ contDiff_const (contDiff_id.sub contDiff_const)
        exact ((contDiff_const.add hlin).add contDiff_const).contDiffOn
      have hEq : v = fun x ↦ u x - (φ z₀ + ⟪p₀, x - z₀⟫_ℝ + 2 * δ) := by
        ext x; dsimp only [v, util]; ring
      rw [hEq]
      exact hu_cd_G.sub haff
    have hv_det : ∀ x ∈ G_δ,
        lam ≤ (fderiv ℝ (∇ v) x).det ∧ (fderiv ℝ (∇ v) x).det ≤ Lam := by
      intro x hx
      let c₀ : ℝ := φ z₀ - ⟪p₀, z₀⟫_ℝ + 2 * δ
      have hv_eq : v = fun z ↦ u z - (c₀ + ⟪p₀, z⟫_ℝ) := by
        ext z; dsimp only [v, util, c₀]; rw [inner_sub_right]; ring
      have hfd : fderiv ℝ (∇ v) x = fderiv ℝ (∇ u) x := by
        rw [hv_eq]
        exact fderiv_gradient_sub_affine hG_open (hu_cd.mono (fun _ h ↦ h.1)) c₀ p₀ hx
      rw [hfd]
      exact hdet x hx.1
    have hMA_v := (mongeAmpereMeasure_bounds_of_det_bounds hG_open hv_conv hv_cd hv_det).1
    let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
    have hlam_ofReal : ENNReal.ofReal lam = (lam_nn : ℝ≥0∞) :=
      ENNReal.ofReal_coe_nnreal (p := lam_nn)
    have hMA_v' : (lam_nn : ℝ≥0∞) • volume.restrict G_δ ≤
        TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ G_δ then (v x : EReal) else ⊤) := by
      rwa [← hlam_ofReal]
    have hvol_ineq := hvol_est G_δ v lam_nn (2 * δ) hG_open hG_bdd hv_conv hv_cont
      hv_fr hv_low hMA_v'
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hfinrank] at hvol_ineq
    -- Convert the `ENNReal` volume-height inequality into `ℝ` and cancel `δ ^ (n - 1)`.
    have hreal_ineq : lam * V ^ 2 ≤ ((C_vol : ℝ) + 1) * (2 * δ) ^ n := by
      have h1 : ENNReal.ofReal (lam * V ^ 2) ≤
          ENNReal.ofReal (((C_vol : ℝ) + 1) * (2 * δ) ^ n) := by
        calc ENNReal.ofReal (lam * V ^ 2)
            = (lam_nn : ℝ≥0∞) * ENNReal.ofReal V ^ 2 := by
              rw [ENNReal.ofReal_mul hlam.le, ENNReal.ofReal_pow hV_pos.le, hlam_ofReal]
          _ ≤ (lam_nn : ℝ≥0∞) * volume G_δ ^ 2 := by gcongr
          _ ≤ (C_vol : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ^ n := hvol_ineq
          _ ≤ ENNReal.ofReal ((C_vol : ℝ) + 1) * ENNReal.ofReal ((2 * δ) ^ n) := by
              rw [ENNReal.ofReal_pow (by positivity)]
              gcongr
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (((C_vol : ℝ) + 1) * (2 * δ) ^ n) := by
              rw [ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hV_sq : lam * V ^ 2 =
        (lam * t_y ^ 2 / (4 * (n + 1 : ℝ) ^ (2 * n) * C_Q ^ (n - 1))) * δ ^ (n - 1) := by
      have hr2pow : (r ^ (n - 1)) ^ 2 = δ ^ (n - 1) / C_Q ^ (n - 1) := by
        calc (r ^ (n - 1)) ^ 2 = (r ^ 2) ^ (n - 1) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (δ / C_Q) ^ (n - 1) := by rw [hr_sq]
          _ = δ ^ (n - 1) / C_Q ^ (n - 1) := div_pow δ C_Q (n - 1)
      have hnpow : ((1 / (n + 1 : ℝ)) ^ n) ^ 2 = 1 / (n + 1 : ℝ) ^ (2 * n) := by
        rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm n 2, one_div]
      dsimp only [V]
      calc lam * ((1 / 2) * t_y * r ^ (n - 1) * (1 / (n + 1 : ℝ)) ^ n) ^ 2
          = lam * ((1 / 4) * t_y ^ 2 * (r ^ (n - 1)) ^ 2 * ((1 / (n + 1 : ℝ)) ^ n) ^ 2) := by
            ring
        _ = lam * ((1 / 4) * t_y ^ 2 * (δ ^ (n - 1) / C_Q ^ (n - 1)) *
              (1 / (n + 1 : ℝ) ^ (2 * n))) := by rw [hr2pow, hnpow]
        _ = (lam * t_y ^ 2 / (4 * (n + 1 : ℝ) ^ (2 * n) * C_Q ^ (n - 1))) * δ ^ (n - 1) := by
            ring
    have hrhs : ((C_vol : ℝ) + 1) * (2 * δ) ^ n =
        (((C_vol : ℝ) + 1) * (2 : ℝ) ^ n * δ) * δ ^ (n - 1) := by
      have hpow : δ ^ n = δ * δ ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      rw [mul_pow, hpow]; ring
    rw [hV_sq, hrhs] at hreal_ineq
    have hcancel : lam * t_y ^ 2 / (4 * (n + 1 : ℝ) ^ (2 * n) * C_Q ^ (n - 1)) ≤
        ((C_vol : ℝ) + 1) * (2 : ℝ) ^ n * δ :=
      le_of_mul_le_mul_right hreal_ineq (pow_pos hδ_pos (n - 1))
    have hδ_ge_ty2 : lam * t_y ^ 2 / denom ≤ δ := by
      have hfac_pos : 0 < ((C_vol : ℝ) + 1) * (2 : ℝ) ^ n := by positivity
      rw [div_le_iff₀ hdenom_pos]
      have h1 := (div_le_iff₀ (by positivity :
        0 < 4 * (n + 1 : ℝ) ^ (2 * n) * C_Q ^ (n - 1))).mp hcancel
      dsimp only [denom]; nlinarith only [h1]
    have hty2_ge : κ_Ω ^ 2 * d ^ 4 ≤ t_y ^ 2 := by
      have h1 : (κ_Ω * d ^ 2) ^ 2 ≤ t_y ^ 2 := pow_le_pow_left₀ (by positivity) hty_ge_d2 2
      linarith only [h1]
    calc c_sep * d ^ 4 ≤ c_branch2 * d ^ 4 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = lam * (κ_Ω ^ 2 * d ^ 4) / denom := by dsimp only [c_branch2]; ring
      _ ≤ lam * t_y ^ 2 / denom :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hty2_ge hlam.le) hdenom_pos.le
      _ ≤ δ := hδ_ge_ty2

/-! ### Quantitative section-height lower bound (`H = c_h * d(y) ^ (4 * (n + 2))`) -/

/-- **Quantitative section-height lower bound** (`n ≥ 2`): for every interior point `y ∈ Ω`
with `d = infDist y (frontier Ω)`, the supporting plane at `y` stays strictly below `u` on
`frontier Ω` by at least `H = c_h * d ^ (4 * (n + 2))`, whence the section
`convexSection Ω u y (innerₗ _ (∇ u y)) H` is bounded with closure contained in `Ω`. -/
theorem section_height_lower_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ : ℝ}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ c_h : ℝ, 0 < c_h ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∀ y ∈ Ω,
          let d := Metric.infDist y (frontier Ω)
          let H := c_h * d ^ (4 * (n + 2))
          (∀ z ∈ frontier Ω, H < u z - u y - ⟪∇ u y, z - y⟫_ℝ) ∧
          Bornology.IsBounded
            (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) H) ∧
          closure
            (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) H) ⊆ Ω := by
  have hn : 0 < n := by omega
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hgrad_le_fr : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁ := fun x hx ↦
    hgrad_le x (frontier_subset_closure hx)
  obtain ⟨c_sep, hc_sep_pos, hsep⟩ :=
    boundary_separation_lower_bound hn2 hopen hbdd hne hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hgrad_ge hgrad_le hderiv_le hdiam
  obtain ⟨_, C_b, _, hC_b_pos, hgrowth⟩ :=
    boundary_pointwise_holder_growth hn2 hopen hbdd hne hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hgrad_ge hgrad_le hderiv_le hdiam
  obtain ⟨r_Ω, C_Ω_g, _, hr_Ω, hC_Ω_g, _, hgraph⟩ :=
    domain_boundary_graph hopen hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hgrad_ge hgrad_le_fr hderiv_le
  let r_in : ℝ := min (δ_W / 2) (m_ρ / (2 * M₂))
  have hr_in_pos : 0 < r_in := by positivity
  let c_γ : ℝ := c_sep / D_Ω
  have hc_γ_pos : 0 < c_γ := div_pos hc_sep_pos hD_Ω
  let c_rγ : ℝ := min ((r_in / 2) / D_Ω ^ (4 * (n + 1))) ((c_γ / (2 * C_b)) ^ (n + 1))
  have hc_rγ_pos : 0 < c_rγ := by positivity
  let c_h : ℝ := (1 / 4) * c_γ * c_rγ
  have hc_h_pos : 0 < c_h := by positivity
  refine ⟨c_h, hc_h_pos, ?_⟩
  intro u φ hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry y hy d H
  obtain ⟨_, G, H_φ, _, hGH_bd, _, hφ_tay2, hφ_tay3⟩ :=
    exists_boundary_taylor_data_of_contDiffOn_three hopen hne hconv hMφ hφ_c hφ_cd hφ_b
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_bounded_open_nonempty hn hopen hbdd hne
  have hd_pos : 0 < d := by
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen y hy
    have hle : ε ≤ d := (Metric.le_infDist hfr_ne).mpr fun z hz ↦ by
      by_contra hlt
      push Not at hlt
      have hzΩ : z ∈ Ω := hball (by rwa [mem_ball, dist_comm])
      exact hz.2 (by rwa [hopen.interior_eq])
    exact lt_of_lt_of_le hε_pos hle
  have hd_le_D : d ≤ D_Ω := by
    obtain ⟨z_any, hz_any⟩ := hfr_ne
    calc d ≤ dist y z_any := Metric.infDist_le_dist_of_mem hz_any
      _ = ‖y - z_any‖ := dist_eq_norm y z_any
      _ ≤ D_Ω := hdiam y (subset_closure hy) z_any (frontier_subset_closure hz_any)
  -- Minimize `g(x) = u x - u y - ⟪∇ u y, x - y⟫` on compact nonempty `frontier Ω`.
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - u y - ⟪∇ u y, x - y⟫_ℝ
  have hg_cont : ContinuousOn g (closure Ω) :=
    (hu_c.sub continuousOn_const).sub
      (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
  have hg_nn : ∀ x ∈ closure Ω, 0 ≤ g x := fun x hx ↦ by
    have hle := le_of_convexOn_continuousOn_gradient hu_conv hu_c hy
      ((hu_cd.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)) hx
    dsimp only [g]; linarith only [hle]
  have hfr_comp : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨z₀, hz₀, hz₀_min⟩ :=
    hfr_comp.exists_isMinOn hfr_ne (hg_cont.mono frontier_subset_closure)
  let h_y : ℝ := g z₀
  have hhy_nn : 0 ≤ h_y := hg_nn z₀ (frontier_subset_closure hz₀)
  let ν : EuclideanSpace ℝ (Fin n) := innerNormal ρ z₀
  have hgrad0 : ∇ ρ z₀ ≠ 0 := (hfr z₀ hz₀).2
  have hν_norm : ‖ν‖ = 1 := norm_innerNormal hgrad0
  -- First-order optimality of `g` at `z₀ ∈ frontier Ω`: `∇ u y - G z₀ ⊥ T_{z₀} ∂Ω`.
  have htan_opt : ∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪G z₀ - ∇ u y, w⟫_ℝ = 0 := by
    have hnonneg : ∀ w, ⟪w, ν⟫_ℝ = 0 → 0 ≤ ⟪G z₀ - ∇ u y, w⟫_ℝ := by
      intro w hw_orth
      by_cases hw0 : w = 0
      · simp [hw0]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let s_max : ℝ := min 1 (r_Ω / ‖w‖)
      have hs_max_pos : 0 < s_max := by positivity
      let C_lin : ℝ := C_Ω_g * ‖w‖ ^ 2 * ‖G z₀ - ∇ u y‖ +
        (Mφ / 2) * ((1 + C_Ω_g * ‖w‖) * ‖w‖) ^ 2
      have hC_lin_nn : 0 ≤ C_lin := by positivity
      have hstep : ∀ s : ℝ, 0 < s → s ≤ s_max → 0 ≤ ⟪G z₀ - ∇ u y, w⟫_ℝ + C_lin * s := by
        intro s hs_pos hs_le
        have hs_le1 : s ≤ 1 := hs_le.trans (min_le_left _ _)
        have hsw_norm : ‖s • w‖ = s * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hsw_rΩ : ‖s • w‖ ≤ r_Ω := by
          rw [hsw_norm]
          exact (le_div_iff₀ hw_pos).mp (hs_le.trans (min_le_right _ _))
        have hsw_orth : ⟪s • w, ν⟫_ℝ = 0 := by rw [real_inner_smul_left, hw_orth, mul_zero]
        obtain ⟨t_s, hqs_fr, hts_lo, hts_hi, _⟩ := hgraph hz₀ hsw_orth hsw_rΩ
        have hts_nn : 0 ≤ t_s := le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hts_lo
        rw [hsw_norm, mul_pow] at hts_hi
        let q_s : EuclideanSpace ℝ (Fin n) := z₀ + s • w + t_s • ν
        have hsub : q_s - z₀ = s • w + t_s • ν := by dsimp only [q_s]; abel
        have hmin_ge : 0 ≤ g q_s - g z₀ := sub_nonneg.mpr (hz₀_min hqs_fr)
        have hdiff_g : g q_s - g z₀ = φ q_s - φ z₀ - ⟪∇ u y, s • w + t_s • ν⟫_ℝ := by
          have h1 : ⟪∇ u y, q_s - y⟫_ℝ - ⟪∇ u y, z₀ - y⟫_ℝ = ⟪∇ u y, q_s - z₀⟫_ℝ := by
            rw [← inner_sub_right]; congr 1; abel
          dsimp only [g]; rw [hbdry hqs_fr, hbdry hz₀, ← hsub]; linarith only [h1]
        have htay := (abs_le.mp (hφ_tay2 q_s (frontier_subset_closure hqs_fr) z₀
          (frontier_subset_closure hz₀))).2
        have hqs_norm : ‖q_s - z₀‖ ≤ s * ((1 + C_Ω_g * ‖w‖) * ‖w‖) := by
          have hts_lin : t_s ≤ s * (C_Ω_g * ‖w‖ ^ 2) := by
            have hsq : s ^ 2 ≤ s := by nlinarith only [hs_pos, hs_le1]
            calc t_s ≤ C_Ω_g * (s ^ 2 * ‖w‖ ^ 2) := hts_hi
              _ = s ^ 2 * (C_Ω_g * ‖w‖ ^ 2) := by ring
              _ ≤ s * (C_Ω_g * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
          calc ‖q_s - z₀‖ = ‖s • w + t_s • ν‖ := by rw [hsub]
            _ ≤ ‖s • w‖ + ‖t_s • ν‖ := norm_add_le _ _
            _ = s * ‖w‖ + t_s := by
                rw [hsw_norm, norm_smul, Real.norm_of_nonneg hts_nn, hν_norm, mul_one]
            _ ≤ s * ‖w‖ + s * (C_Ω_g * ‖w‖ ^ 2) := by linarith only [hts_lin]
            _ = s * ((1 + C_Ω_g * ‖w‖) * ‖w‖) := by ring
        have hqs_sq : ‖q_s - z₀‖ ^ 2 ≤ s ^ 2 * ((1 + C_Ω_g * ‖w‖) * ‖w‖) ^ 2 := by
          have h1 : ‖q_s - z₀‖ ^ 2 ≤ (s * ((1 + C_Ω_g * ‖w‖) * ‖w‖)) ^ 2 :=
            by nlinarith only [hqs_norm, norm_nonneg (q_s - z₀)]
          linarith only [h1]
        have hinner_split : ⟪G z₀, q_s - z₀⟫_ℝ - ⟪∇ u y, s • w + t_s • ν⟫_ℝ =
            s * ⟪G z₀ - ∇ u y, w⟫_ℝ + t_s * ⟪G z₀ - ∇ u y, ν⟫_ℝ := by
          rw [hsub, inner_add_right, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            inner_sub_left, inner_sub_left]
          ring
        have hterm_t : t_s * ⟪G z₀ - ∇ u y, ν⟫_ℝ ≤ s ^ 2 * (C_Ω_g * ‖w‖ ^ 2 * ‖G z₀ - ∇ u y‖) := by
          have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (G z₀ - ∇ u y) ν)
          rw [hν_norm, mul_one] at h1
          calc t_s * ⟪G z₀ - ∇ u y, ν⟫_ℝ ≤ t_s * ‖G z₀ - ∇ u y‖ :=
                mul_le_mul_of_nonneg_left h1 hts_nn
            _ ≤ (C_Ω_g * (s ^ 2 * ‖w‖ ^ 2)) * ‖G z₀ - ∇ u y‖ :=
                mul_le_mul_of_nonneg_right hts_hi (norm_nonneg _)
            _ = s ^ 2 * (C_Ω_g * ‖w‖ ^ 2 * ‖G z₀ - ∇ u y‖) := by ring
        have hcomb : 0 ≤ s * (⟪G z₀ - ∇ u y, w⟫_ℝ + C_lin * s) := by
          have h2 : (Mφ / 2) * ‖q_s - z₀‖ ^ 2 ≤
              s ^ 2 * ((Mφ / 2) * ((1 + C_Ω_g * ‖w‖) * ‖w‖) ^ 2) := by
            nlinarith only [hqs_sq, hMφ]
          dsimp only [C_lin]
          linarith only [hmin_ge, hdiff_g, htay, hinner_split, hterm_t, h2]
        exact nonneg_of_mul_nonneg_right hcomb hs_pos
      by_contra hneg
      push Not at hneg
      let s₀ : ℝ := min s_max (-⟪G z₀ - ∇ u y, w⟫_ℝ / (2 * (C_lin + 1)))
      have hs₀_pos : 0 < s₀ := lt_min hs_max_pos (div_pos (by linarith only [hneg]) (by positivity))
      have hbad := hstep s₀ hs₀_pos (min_le_left _ _)
      have hs₀_le : s₀ ≤ -⟪G z₀ - ∇ u y, w⟫_ℝ / (2 * (C_lin + 1)) := min_le_right _ _
      have h1 : C_lin * s₀ ≤ -⟪G z₀ - ∇ u y, w⟫_ℝ / 2 := by
        calc C_lin * s₀ ≤ (C_lin + 1) * s₀ := by nlinarith only [hs₀_pos]
          _ ≤ (C_lin + 1) * (-⟪G z₀ - ∇ u y, w⟫_ℝ / (2 * (C_lin + 1))) :=
              mul_le_mul_of_nonneg_left hs₀_le (by positivity)
          _ = -⟪G z₀ - ∇ u y, w⟫_ℝ / 2 := by field_simp
      linarith only [hbad, h1, hneg]
    intro w hw_orth
    have h1 := hnonneg w hw_orth
    have h2 := hnonneg (-w) (by rw [inner_neg_left, hw_orth, neg_zero])
    rw [inner_neg_right] at h2
    linarith only [h1, h2]
  -- Canonical maximal support plane `p₀` at `z₀` and normal difference `∇ u y - p₀ = γ • ν`.
  let p₀' : EuclideanSpace ℝ (Fin n) := G z₀ - ⟪G z₀, ν⟫_ℝ • ν
  let a₀ : ℝ := sSup {a : ℝ | ∀ x ∈ closure Ω, φ z₀ + ⟪p₀' + a • ν, x - z₀⟫_ℝ ≤ u x}
  let p₀ : EuclideanSpace ℝ (Fin n) := p₀' + a₀ • ν
  have hgrow_z₀ := hgrowth hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry hGH_bd
    hφ_tay2 hφ_tay3 z₀ hz₀
  have hsep_z₀ : c_sep * d ^ 4 ≤ u y - φ z₀ - ⟪p₀, y - z₀⟫_ℝ :=
    hsep hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry (fun x hx ↦ (hGH_bd x hx).1)
      hφ_tay2 z₀ hz₀ y hy
  let util : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - φ z₀ - ⟪p₀, x - z₀⟫_ℝ
  have hp_agree : ∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪p₀, w⟫_ℝ = ⟪G z₀, w⟫_ℝ := hgrow_z₀.2.1
  let γ : ℝ := ⟪∇ u y - p₀, ν⟫_ℝ
  have hgrad_diff : ∇ u y - p₀ = γ • ν := by
    refine eq_inner_smul_of_forall_orth_zero hν_norm fun w hw_orth ↦ ?_
    have h1 := htan_opt w hw_orth
    have h2 := hp_agree w hw_orth
    rw [inner_sub_left] at h1 ⊢
    linarith only [h1, h2]
  -- Exact algebraic identity: `g x - h_y = util x - γ * ⟪x - z₀, ν⟫`.
  have hg_id : ∀ x, g x - h_y = util x - γ * ⟪x - z₀, ν⟫_ℝ := by
    intro x
    have h1 : ⟪∇ u y, x - y⟫_ℝ - ⟪∇ u y, z₀ - y⟫_ℝ = ⟪∇ u y, x - z₀⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    have h2 : ⟪∇ u y, x - z₀⟫_ℝ - ⟪p₀, x - z₀⟫_ℝ = γ * ⟪x - z₀, ν⟫_ℝ := by
      rw [← inner_sub_left, hgrad_diff, real_inner_smul_left, real_inner_comm]
    dsimp only [g, h_y, util]
    rw [hbdry hz₀]
    linarith only [h1, h2]
  -- Evaluate at `x = y` to get `γ ≥ c_γ * d ^ 4`.
  have hγ_ty : γ * ⟪y - z₀, ν⟫_ℝ = util y + h_y := by
    have h1 := hg_id y
    have hgy : g y = 0 := by simp [g]
    linarith only [h1, hgy]
  have hty_pos : 0 < ⟪y - z₀, ν⟫_ℝ := by
    have hqc := domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess
      hgrad_le_fr hz₀ (subset_closure hy)
    have h1 : (c / (2 * M₁)) * ‖y - z₀‖ ^ 2 ≤ ⟪y - z₀, ν⟫_ℝ := hqc.1
    have hy_ne : y ≠ z₀ := fun hEq ↦ hz₀.2 (by rw [hopen.interior_eq, ← hEq]; exact hy)
    have hyn : 0 < ‖y - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
    have hcM : 0 < c / (2 * M₁) := by positivity
    nlinarith only [h1, hcM, sq_pos_of_pos hyn]
  have hty_le_D : ⟪y - z₀, ν⟫_ℝ ≤ D_Ω := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (y - z₀) ν)
    rw [hν_norm, mul_one] at h1
    exact h1.trans (hdiam y (subset_closure hy) z₀ (frontier_subset_closure hz₀))
  have hγ_ge : c_γ * d ^ 4 ≤ γ := by
    have h1 : c_sep * d ^ 4 ≤ γ * ⟪y - z₀, ν⟫_ℝ := by
      have hsep' : c_sep * d ^ 4 ≤ util y := hsep_z₀
      linarith only [hsep', hγ_ty, hhy_nn]
    have hγ_pos : 0 < γ := by
      have hpos : 0 < c_sep * d ^ 4 := by positivity
      exact pos_of_mul_pos_left (lt_of_lt_of_le hpos h1) hty_pos.le
    have h2 : c_sep * d ^ 4 ≤ γ * D_Ω :=
      h1.trans (mul_le_mul_of_nonneg_left hty_le_D hγ_pos.le)
    dsimp only [c_γ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD_Ω]
    linarith only [h2]
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  -- Evaluate `0 ≤ g(z₀ + r_γ • ν)` along the inner normal ray to lower-bound `h_y`.
  let r_γ : ℝ := min (r_in / 2) ((γ / (2 * C_b)) ^ (n + 1))
  have hr_γ_pos : 0 < r_γ := by positivity
  let x_in : EuclideanSpace ℝ (Fin n) := z₀ + r_γ • ν
  have hx_in_Ω : x_in ∈ Ω := by
    have hball := domain_inner_ball hW hρ2 hsign hfr hballW hm_ρ hM₂ hgrad_ge
      (fun a ha b hb ↦ (hderiv_le a ha b hb).2.1) hz₀ hr_in_pos (min_le_left _ _)
      (min_le_right _ _)
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    have hsub : x_in - (z₀ + r_in • ν) = (r_γ - r_in) • ν := by dsimp only [x_in]; module
    have hr_lt : r_γ < r_in := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_in_pos])
    rw [hsub, norm_smul, Real.norm_eq_abs, hν_norm, mul_one,
      abs_of_neg (by linarith only [hr_lt])]
    linarith only [hr_γ_pos, hr_lt]
  have hxin_t : ⟪x_in - z₀, ν⟫_ℝ = r_γ := by
    rw [show x_in - z₀ = r_γ • ν by dsimp only [x_in]; abel, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν_norm]
    ring
  have hxin_norm : ‖x_in - z₀‖ = r_γ := by
    rw [show x_in - z₀ = r_γ • ν by dsimp only [x_in]; abel, norm_smul,
      Real.norm_of_nonneg hr_γ_pos.le, hν_norm, mul_one]
  have hutil_xin : util x_in ≤ (1 / 2) * γ * r_γ := by
    have h1 : util x_in ≤ C_b * ‖x_in - z₀‖ ^ (1 + 1 / (n + 1 : ℝ)) :=
      (hgrow_z₀.2.2 x_in (subset_closure hx_in_Ω)).2
    rw [hxin_norm, Real.rpow_add hr_γ_pos, Real.rpow_one] at h1
    have hr_rpow : r_γ ^ (1 / (n + 1 : ℝ)) ≤ γ / (2 * C_b) := by
      have hle : r_γ ≤ (γ / (2 * C_b)) ^ (n + 1) := min_le_right _ _
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc r_γ ^ (1 / (n + 1 : ℝ))
          ≤ ((γ / (2 * C_b)) ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
            Real.rpow_le_rpow hr_γ_pos.le hle (by positivity)
        _ = ((γ / (2 * C_b)) ^ ((n + 1 : ℕ) : ℝ)) ^ (1 / (n + 1 : ℝ)) := by
            rw [Real.rpow_natCast]
        _ = (γ / (2 * C_b)) ^ (((n + 1 : ℕ) : ℝ) * (1 / (n + 1 : ℝ))) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = γ / (2 * C_b) := by
            have hmul : ((n + 1 : ℕ) : ℝ) * (1 / (n + 1 : ℝ)) = 1 := by
              push_cast; field_simp
            rw [hmul, Real.rpow_one]
    calc util x_in ≤ C_b * (r_γ * r_γ ^ (1 / (n + 1 : ℝ))) := h1
      _ ≤ C_b * (r_γ * (γ / (2 * C_b))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_rpow hr_γ_pos.le) hC_b_pos.le
      _ = (1 / 2) * γ * r_γ := by field_simp
  have hhy_ge_rγ : (1 / 2) * γ * r_γ ≤ h_y := by
    have h0 := hg_nn x_in (subset_closure hx_in_Ω)
    have hid := hg_id x_in
    rw [hxin_t] at hid
    linarith only [h0, hid, hutil_xin]
  have hr_γ_ge : c_rγ * d ^ (4 * (n + 1)) ≤ r_γ := by
    refine le_min ?_ ?_
    · have hpow : d ^ (4 * (n + 1)) ≤ D_Ω ^ (4 * (n + 1)) :=
        pow_le_pow_left₀ hd_pos.le hd_le_D _
      calc c_rγ * d ^ (4 * (n + 1))
          ≤ ((r_in / 2) / D_Ω ^ (4 * (n + 1))) * d ^ (4 * (n + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ ((r_in / 2) / D_Ω ^ (4 * (n + 1))) * D_Ω ^ (4 * (n + 1)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = r_in / 2 := div_mul_cancel₀ _ (pow_ne_zero _ hD_Ω.ne')
    · have h1 : (c_γ / (2 * C_b)) * d ^ 4 ≤ γ / (2 * C_b) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hγ_ge (by positivity)
      calc c_rγ * d ^ (4 * (n + 1))
          ≤ (c_γ / (2 * C_b)) ^ (n + 1) * d ^ (4 * (n + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ((c_γ / (2 * C_b)) * d ^ 4) ^ (n + 1) := by rw [mul_pow, ← pow_mul]
        _ ≤ (γ / (2 * C_b)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h1 (n + 1)
  have hH_lt_hy : H < h_y := by
    have hpow_eq : d ^ 4 * d ^ (4 * (n + 1)) = d ^ (4 * (n + 2)) := by
      rw [← pow_add]; congr 1; ring
    have h1 : 2 * H ≤ (1 / 2) * γ * r_γ := by
      calc 2 * H = (1 / 2) * (c_γ * d ^ 4) * (c_rγ * d ^ (4 * (n + 1))) := by
            dsimp only [H, c_h]; rw [← hpow_eq]; ring
        _ ≤ (1 / 2) * γ * r_γ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hγ_ge (by norm_num)) hr_γ_ge
              (by positivity) (by positivity)
    have hH_pos : 0 < H := by positivity
    linarith only [h1, hhy_ge_rγ, hH_pos]
  have hfr_gt : ∀ z ∈ frontier Ω, H < g z := fun z hz ↦ lt_of_lt_of_le hH_lt_hy (hz₀_min hz)
  refine ⟨hfr_gt, hbdd.subset TauCeti.convexSection_subset, ?_⟩
  -- Deduce `closure (convexSection Ω u y (innerₗ _ (∇ u y)) H) ⊆ Ω`.
  intro x hx_cl
  let S := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) H
  have hx_clΩ : x ∈ closure Ω := closure_mono TauCeti.convexSection_subset hx_cl
  obtain ⟨seq, hseqS, hlim⟩ := mem_closure_iff_seq_limit.mp hx_cl
  have hg_lim : Tendsto (g ∘ seq) atTop (𝓝 (g x)) :=
    (hg_cont x hx_clΩ).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun k ↦ subset_closure (TauCeti.convexSection_subset (hseqS k))))
  have hgx_le : g x ≤ H := le_of_tendsto hg_lim (Eventually.of_forall fun k ↦ by
    have hlt := (TauCeti.mem_convexSection_iff.mp (hseqS k)).2
    rw [innerₗ_apply_apply] at hlt
    dsimp only [Function.comp_apply, g]; linarith only [hlt])
  by_contra hx_notΩ
  have hx_fr : x ∈ frontier Ω := ⟨hx_clΩ, by rwa [hopen.interior_eq]⟩
  linarith only [hfr_gt x hx_fr, hgx_le]

end TauCeti.PDE
