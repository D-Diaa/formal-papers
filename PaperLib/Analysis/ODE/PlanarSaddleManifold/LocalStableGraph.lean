/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.OpenDomainStability
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local Stable Manifold Graph for Planar Hyperbolic Saddles on Open Domains

Specializes the Lyapunov–Perron local stable graph theorem to a `C¹` planar vector field
`v : ℝ × ℝ → ℝ × ℝ` on an open domain `Ω ⊆ ℝ × ℝ` at an equilibrium `p ∈ Ω` whose Jacobian
matrix `M` satisfies `M.det < 0`, producing a rank-one projection `P` onto the one-dimensional
stable eigenspace `ℝ e₁` (`‖e₁‖ = 1`), radii `r > 0` and `ρ > 0` with `closedBall p r ⊆ Ω`, and a
Lipschitz `C¹` graph map `g` characterizing all local forward trajectories in `closedBall p r`.

## Main declarations

* `ODE.PlanarSaddleManifold.exists_planar_saddle_localStableGraph_in_domain`: constructs the
  rank-one stable projection `P`, unit stable eigenvector `e₁`, domain-contained radius `r > 0`,
  parameter radius `ρ > 0`, and `C¹` graph map `g` at any negative-determinant planar equilibrium.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff NNReal Topology

noncomputable section

namespace ODE.PlanarSaddleManifold

section LocalStableGraph

private lemma exists_diag_cle_of_det_neg_saddle {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0) :
    ∃ (lam₁ lam₂ : ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      0 < lam₁ ∧ lam₂ < 0 ∧
      ∀ p : ℝ × ℝ, e.symm (prodMatrixCLM M (e p)) = (lam₁ * p.1, lam₂ * p.2) := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have hdet_eq : a * d - b * c < 0 := by simpa [a, b, c, d, Matrix.det_fin_two] using hdet
  have hdisc : 0 < (a + d) ^ 2 - 4 * (a * d - b * c) := by nlinarith [sq_nonneg (a + d)]
  let s : ℝ := Real.sqrt ((a + d) ^ 2 - 4 * (a * d - b * c))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := Real.sq_sqrt hdisc.le
  have hs_gt : |a + d| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  let lam₁ : ℝ := (a + d + s) / 2; let lam₂ : ℝ := (a + d - s) / 2
  have hchar₁ : lam₁ ^ 2 - (a + d) * lam₁ + (a * d - b * c) = 0 := by
    dsimp [lam₁]; linear_combination (1 / 4 : ℝ) * hs_sq
  have hchar₂ : lam₂ ^ 2 - (a + d) * lam₂ + (a * d - b * c) = 0 := by
    dsimp [lam₂]; linear_combination (1 / 4 : ℝ) * hs_sq
  have hmk : ∀ v₁ v₂ : ℝ × ℝ, prodMatrixCLM M v₁ = (lam₁ * v₁.1, lam₁ * v₁.2) →
      prodMatrixCLM M v₂ = (lam₂ * v₂.1, lam₂ * v₂.2) → v₁.1 * v₂.2 - v₂.1 * v₁.2 ≠ 0 →
      ∃ (l₁ l₂ : ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)), 0 < l₁ ∧ l₂ < 0 ∧
        ∀ p : ℝ × ℝ, e.symm (prodMatrixCLM M (e p)) = (l₁ * p.1, l₂ * p.2) := by
    intro v₁ v₂ hv₁ hv₂ hD
    let D := v₁.1 * v₂.2 - v₂.1 * v₁.2; have hD' : D ≠ 0 := hD
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then v₁.1 else v₂.1) else (if j = 0 then v₁.2 else v₂.2)
    let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then v₂.2 / D else -v₂.1 / D)
      else (if j = 0 then -v₁.2 / D else v₁.1 / D)
    let e := ContinuousLinearEquiv.equivOfInverse (prodMatrixCLM P) (prodMatrixCLM Pinv)
      (fun p ↦ by simp only [prodMatrixCLM_apply, P, Pinv, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero]; ext <;> (field_simp [hD']; dsimp [D]; ring))
      (fun p ↦ by simp only [prodMatrixCLM_apply, P, Pinv, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero]; ext <;> (field_simp [hD']; dsimp [D]; ring))
    refine ⟨lam₁, lam₂, e, by dsimp [lam₁]; linarith [neg_le_abs (a + d)],
      by dsimp [lam₂]; linarith [le_abs_self (a + d)], fun p ↦ ?_⟩
    have hv₁1 := congrArg Prod.fst hv₁; have hv₁2 := congrArg Prod.snd hv₁
    have hv₂1 := congrArg Prod.fst hv₂; have hv₂2 := congrArg Prod.snd hv₂
    simp only [prodMatrixCLM_apply] at hv₁1 hv₁2 hv₂1 hv₂2
    rw [show prodMatrixCLM M (e p) = e (lam₁ * p.1, lam₂ * p.2) by
      simp only [e, ContinuousLinearEquiv.equivOfInverse_apply, prodMatrixCLM_apply, P,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ext <;> [linear_combination p.1 * hv₁1 + p.2 * hv₂1;
               linear_combination p.1 * hv₁2 + p.2 * hv₂2], e.symm_apply_apply]
  by_cases hb : b ≠ 0
  · exact hmk (b, lam₁ - a) (b, lam₂ - a)
      (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;> [ring; linarith])
      (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;> [ring; linarith])
      (by rw [show b * (lam₂ - a) - b * (lam₁ - a) = -b * s by dsimp [lam₁, lam₂]; ring]
          exact mul_ne_zero (neg_ne_zero.mpr hb) hs_pos.ne')
  · push Not at hb; by_cases hc : c ≠ 0
    · exact hmk (lam₁ - d, c) (lam₂ - d, c)
        (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;>
          [linear_combination -hchar₁; ring])
        (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;>
          [linear_combination -hchar₂; ring])
        (by rw [show (lam₁ - d) * c - (lam₂ - d) * c = s * c by dsimp [lam₁, lam₂]; ring]
            exact mul_ne_zero hs_pos.ne' hc)
    · push Not at hc
      have had : a * d < 0 := by rw [hb, hc] at hdet_eq; linarith
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul had.ne) with ha_neg | ha_pos
      · exact ⟨d, a, ContinuousLinearEquiv.prodComm ℝ ℝ ℝ, by nlinarith, ha_neg, fun p ↦ by
          change (M 1 0 * p.2 + M 1 1 * p.1, M 0 0 * p.2 + M 0 1 * p.1) = (d * p.1, a * p.2)
          dsimp [a, b, c, d] at hb hc ⊢; rw [hb, hc]; ext <;> ring⟩
      · exact ⟨a, d, ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), ha_pos, by nlinarith, fun p ↦ by
          change (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2) = (a * p.1, d * p.2)
          dsimp [a, b, c, d] at hb hc ⊢; rw [hb, hc]; ext <;> ring⟩

private lemma exp_clm_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {v : E} {lam : ℝ} (hv : A v = lam • v) (t : ℝ) :
    NormedSpace.exp (t • A) v = Real.exp (lam * t) • v := by
  have hpow : ∀ k : ℕ, ((t • A) ^ k) v = ((lam * t) ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, smul_apply, map_smul, hv, smul_smul, smul_smul]
      congr 1; ring
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (lam * t) ^ k) • v)
      (NormedSpace.exp (t • A) v) := by
    have hs := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A)).map
      (ContinuousLinearMap.apply ℝ E v) (ContinuousLinearMap.continuous _)
    refine hs.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
      NormedSpace.expSeries_apply_eq, smul_apply, hpow, smul_smul]
  have h2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (lam * t) ^ k) • v)
      (Real.exp (lam * t) • v) := by
    rw [Real.exp_eq_exp_ℝ]
    have hs := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (lam * t)).smul_const v
    refine hs.congr_fun fun k ↦ ?_
    simp only [NormedSpace.expSeries_apply_eq, smul_eq_mul]
  exact h1.unique h2

/-- **Local stable manifold graph on an open domain** (`lem:ode-planar-saddle-local-stable-graph`):
for any `C¹` planar vector field `v : ℝ × ℝ → ℝ × ℝ` on an open set `Ω ⊆ ℝ × ℝ` and any equilibrium
`p ∈ Ω` (`v p = 0`) whose Jacobian matrix `M` has `M.det < 0`, there exist a rank-one projection
`P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` onto a one-dimensional stable subspace `ℝ e₁` (`‖e₁‖ = 1`), radii
`r > 0` and `ρ > 0` with `closedBall p r ⊆ Ω`, a Lipschitz constant `C : ℝ≥0`, and a map
`g : (ℝ × ℝ) → (ℝ × ℝ)` that is `C¹` on `closedBall 0 ρ`, vanishes with zero derivative at `0`,
satisfies `P (g z) = 0` and `g (P z) = g z`, and characterizes all initial offsets `z` with
`‖P z‖ ≤ ρ` admitting forward integral curves of `w ↦ v (p + w)` inside `closedBall 0 r` as the
graph `{z + g z | z ∈ Set.range P ∩ closedBall 0 ρ}`, with all such forward trajectories converging
to `0` as `t → +∞`. -/
theorem exists_planar_saddle_localStableGraph_in_domain
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    {p : ℝ × ℝ} (hpΩ : p ∈ Ω) (hp0 : v p = 0) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hv' : HasFDerivAt v (prodMatrixCLM M) p) (hdet : M.det < 0) :
    ∃ (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (r : ℝ), 0 < r ∧ ∃ (ρ : ℝ), 0 < ρ ∧
      ∃ (g : (ℝ × ℝ) → (ℝ × ℝ)) (C : ℝ≥0) (e₁ : ℝ × ℝ),
        closedBall p r ⊆ Ω ∧
        IsIdempotentElem P ∧
        ‖e₁‖ = 1 ∧
        P e₁ = e₁ ∧
        Set.range P = Set.range (fun u : ℝ ↦ u • e₁) ∧
        LipschitzWith C g ∧
        g 0 = 0 ∧
        HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ 1 g z) ∧
        (∀ z : ℝ × ℝ, P (g z) = 0) ∧
        (∀ z : ℝ × ℝ, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) ∧
        (∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) →
          MapsTo y (Ici 0) (closedBall 0 r) → Tendsto y atTop (𝓝 0)) := by
  obtain ⟨r_Ω, hr_Ω, hball_Ω₀⟩ := Metric.isOpen_iff.mp hΩ p hpΩ
  let r_dom : ℝ := r_Ω / 2
  have hr_dom : 0 < r_dom := half_pos hr_Ω
  have hclosed_dom : closedBall p r_dom ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hr_Ω)).trans hball_Ω₀
  obtain ⟨lam₁, lam₂, e, hlam₁, hlam₂, hdiag⟩ := exists_diag_cle_of_det_neg_saddle hdet
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := prodMatrixCLM M
  let P_diag : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp (P_diag.comp (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
  have hP_apply : ∀ z : ℝ × ℝ, P z = e (0, (e.symm z).2) := fun _ ↦ rfl
  let v₁ : ℝ × ℝ := e (1, 0)
  let v₂ : ℝ × ℝ := e (0, 1)
  have hv₁_eig : A v₁ = lam₁ • v₁ := by
    have hd := congrArg e (hdiag (1, 0))
    rw [e.apply_symm_apply] at hd
    change A v₁ = e (lam₁ * 1, lam₂ * 0) at hd
    rw [hd, show (lam₁ * 1, lam₂ * 0) = lam₁ • (1, 0) by ext <;> simp, map_smul]
  have hv₂_eig : A v₂ = lam₂ • v₂ := by
    have hd := congrArg e (hdiag (0, 1))
    rw [e.apply_symm_apply] at hd
    change A v₂ = e (lam₁ * 0, lam₂ * 1) at hd
    rw [hd, show (lam₁ * 0, lam₂ * 1) = lam₂ • (0, 1) by ext <;> simp, map_smul]
  have hv₂_ne : v₂ ≠ 0 := by
    intro h
    have h0 : (0, 1) = (0 : ℝ × ℝ) := e.injective (h.trans e.map_zero.symm)
    exact one_ne_zero (congrArg Prod.snd h0)
  have hv₂_norm : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
  let e₁ : ℝ × ℝ := (‖v₂‖)⁻¹ • v₂
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₂_norm),
      inv_mul_cancel₀ hv₂_norm.ne']
  have hP : IsIdempotentElem P := by
    apply ContinuousLinearMap.ext
    intro z
    rw [mul_apply_eq_comp, hP_apply, hP_apply, e.symm_apply_apply]
  have hPe₁ : P e₁ = e₁ := by
    dsimp [e₁]
    rw [map_smul, hP_apply]
    have hsymm : e.symm v₂ = (0, 1) := e.symm_apply_apply (0, 1)
    rw [hsymm]
  have hrange_P : Set.range P = Set.range (fun u : ℝ ↦ u • e₁) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(e.symm z).2 * ‖v₂‖, ?_⟩
      dsimp [e₁]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv₂_norm.ne', mul_one, hP_apply]
      have h02 : ((0 : ℝ), (e.symm z).2) = (e.symm z).2 • (0, 1) := by ext <;> simp
      rw [h02, map_smul]
    · rintro ⟨u, rfl⟩
      exact ⟨u • e₁, by rw [map_smul, hPe₁]⟩
  have hAP : Commute A P := by
    apply ContinuousLinearMap.ext
    intro z
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    have hq : e (e.symm z) = z := e.apply_symm_apply z
    have h1 : A (P z) = e (0, lam₂ * (e.symm z).2) := by
      have h02 : ((0 : ℝ), (e.symm z).2) = (e.symm z).2 • (0, 1) := by ext <;> simp
      rw [hP_apply, h02, map_smul, map_smul, hv₂_eig, smul_smul, mul_comm, ← map_smul]
      congr 1; ext <;> simp
    have h2 : P (A z) = e (0, lam₂ * (e.symm z).2) := by
      rw [hP_apply, ← hq, show A (e (e.symm z)) = prodMatrixCLM M (e (e.symm z)) from rfl, hdiag]
      simp [hq]
    rw [h1, h2]
  let α : ℝ≥0 := ⟨min lam₁ (-lam₂), le_min hlam₁.le (neg_nonneg.mpr hlam₂.le)⟩
  have hα : 0 < α := by
    change (0 : ℝ) < min lam₁ (-lam₂)
    exact lt_min hlam₁ (neg_pos.mpr hlam₂)
  let K : ℝ≥0 := ⟨‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖, by positivity⟩
  have hs : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖ := by
    intro t ht z
    have hPz : P z = (e.symm z).2 • v₂ := by
      have h02 : ((0 : ℝ), (e.symm z).2) = (e.symm z).2 • (0, 1) := by ext <;> simp
      rw [hP_apply, h02, map_smul]
    rw [hPz, map_smul, exp_clm_eigenvector A hv₂_eig t, smul_smul, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hv₂_le : ‖v₂‖ ≤ ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
      simpa [v₂] using (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm (0, 1)
    have hcomp2 : |(e.symm z).2| ≤ ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖z‖ :=
      (le_max_right _ _).trans ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm z)
    have hexp_le : Real.exp (lam₂ * t) ≤ Real.exp (-(α : ℝ) * t) := by
      apply Real.exp_le_exp.mpr
      have hα_le : (α : ℝ) ≤ -lam₂ := min_le_right _ _
      nlinarith
    calc |(e.symm z).2| * Real.exp (lam₂ * t) * ‖v₂‖
        ≤ (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖z‖) * Real.exp (-(α : ℝ) * t) *
            ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
          gcongr
      _ = (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖z‖ := by
        change _ = (‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖) *
          Real.exp (-(α : ℝ) * t) * ‖z‖
        ring
  have hu : ∀ t : ℝ, t ≤ 0 → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖ := by
    intro t ht z
    have hQz : z - P z = (e.symm z).1 • v₁ := by
      have hq : e (e.symm z) = z := e.apply_symm_apply z
      have h01 : ((e.symm z).1, (0 : ℝ)) = (e.symm z).1 • (1, 0) := by ext <;> simp
      calc z - P z = e (e.symm z) - e (0, (e.symm z).2) := by rw [hq, hP_apply]
        _ = e (e.symm z - (0, (e.symm z).2)) := (map_sub e _ _).symm
        _ = e ((e.symm z).1, 0) := by congr 1; ext <;> simp
        _ = (e.symm z).1 • v₁ := by rw [h01, map_smul]
    rw [hQz, map_smul, exp_clm_eigenvector A hv₁_eig t, smul_smul, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hv₁_le : ‖v₁‖ ≤ ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
      simpa [v₁] using (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm (1, 0)
    have hcomp1 : |(e.symm z).1| ≤ ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖z‖ :=
      (le_max_left _ _).trans ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm z)
    have hexp_le : Real.exp (lam₁ * t) ≤ Real.exp ((α : ℝ) * t) := by
      apply Real.exp_le_exp.mpr
      have hα_le : (α : ℝ) ≤ lam₁ := min_le_left _ _
      nlinarith
    calc |(e.symm z).1| * Real.exp (lam₁ * t) * ‖v₁‖
        ≤ (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖z‖) * Real.exp ((α : ℝ) * t) *
            ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
          gcongr
      _ = (K : ℝ) * Real.exp ((α : ℝ) * t) * ‖z‖ := by
        change _ = (‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖) *
          Real.exp ((α : ℝ) * t) * ‖z‖
        ring
  let N : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ v (p + z) - A z
  have hN0 : N 0 = 0 := by simp [N, hp0]
  have hV_cd : ContDiffAt ℝ 1 v p := hv.contDiffAt (hΩ.mem_nhds hpΩ)
  have hN_cd : ContDiffAt ℝ 1 N 0 := by
    have hVp : ContDiffAt ℝ 1 v (p + 0) := by simpa using hV_cd
    exact (hVp.comp 0 (contDiffAt_const.add contDiffAt_id)).sub A.contDiff.contDiffAt
  have hVp' : HasFDerivAt (fun z ↦ v (p + z)) A 0 := by
    rw [hasFDerivAt_comp_add_left]
    simpa using hv'
  have hN' : HasFDerivAt N (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    simpa only [N, Pi.sub_def, sub_self] using hVp'.sub A.hasFDerivAt
  let ε : ℝ≥0 := α / (8 * (K + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : 2 * K * (ε * 2) < α := by
    have hαR : (0 : ℝ) < α := hα
    apply NNReal.coe_lt_coe.1
    dsimp [ε]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg α.coe_nonneg K.coe_nonneg]
  obtain ⟨s, hs_nhds, hNs⟩ :=
    (hN_cd.hasStrictFDerivAt hN' one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt
      ε (by simpa using hε)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hs_nhds
  obtain ⟨r₂, hr₂, hNn⟩ := hN_cd.exists_uniformContDiffOn_closedBall
  let r : ℝ := min (min (r₁ / 2) r₂) r_dom
  have hr : 0 < r := lt_min (lt_min (by positivity) hr₂) hr_dom
  have hN_lip : LipschitzOnWith ε N (closedBall 0 r) :=
    hNs.mono ((closedBall_subset_ball
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))).trans hr₁s)
  have hNn_ball : TauCeti.UniformContDiffOn ℝ 1 N (ball 0 r) :=
    hNn.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _))))
  have hsmallR : 2 * (K : ℝ) * ((ε : ℝ) * 2) < α := by exact_mod_cast hsmall
  let M_lp : ℝ := (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α)
  have hM_lp_nn : 0 ≤ M_lp :=
    div_nonneg K.coe_nonneg (by have := (div_lt_one (show (0 : ℝ) < α from hα)).2 hsmallR; linarith)
  let ρ : ℝ := r / (2 * (M_lp + 1))
  have hρ : 0 < ρ := div_pos hr (by positivity)
  have hρ_le : M_lp * ρ ≤ r := by
    dsimp [ρ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hball_lt : ∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, M_lp * ‖z‖ < r := fun z hz ↦ by
    have hz_le : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.1 hz
    calc M_lp * ‖z‖ ≤ M_lp * ρ := mul_le_mul_of_nonneg_left hz_le hM_lp_nn
      _ = r * (M_lp / (2 * (M_lp + 1))) := by dsimp [ρ]; ring
      _ < r * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) hr
      _ = r := mul_one r
  have hfield : (fun (_ : ℝ) z ↦ A z + N z) = fun (_ : ℝ) z ↦ v (p + z) := by
    funext t z
    simp [N]
  let g := ContinuousLinearMap.localStableGraphMap A P N r hs hu hr.le hN_lip hsmall
  refine ⟨P, r, hr, ρ, hρ, g, _, e₁,
    (closedBall_subset_closedBall (min_le_right _ _)).trans hclosed_dom,
    hP, he₁_norm, hPe₁, hrange_P,
    ContinuousLinearMap.lipschitzWith_localStableGraphMap hs hu hr.le hN_lip hsmall,
    ContinuousLinearMap.localStableGraphMap_zero hs hu hr.le hN_lip hsmall hN0,
    ContinuousLinearMap.hasFDerivAt_localStableGraphMap_zero hs hu hr.le hN_lip hsmall hN0 hN',
    fun z hz ↦ ContinuousLinearMap.contDiffAt_localStableGraphMap_of_uniformContDiffOn
      hs hu hr.le hN_lip hsmall hN0 hNn_ball (hball_lt z hz),
    ContinuousLinearMap.apply_localStableGraphMap hs hu hr.le hN_lip hsmall hP hAP,
    ContinuousLinearMap.localStableGraphMap_map hs hu hr.le hN_lip hsmall hP, ?_, ?_⟩
  · have hset := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
      hs hu hr.le hN_lip hsmall hN0 hP hAP hρ_le
    rwa [hfield] at hset
  · intro y hy hmaps
    exact ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall
      hs hu hN_lip hsmall hN0 hP hAP (hfield ▸ hy) hmaps

end LocalStableGraph

end ODE.PlanarSaddleManifold
